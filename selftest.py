#!/usr/bin/env python3
"""Self-test: run leanmutant on selftest/Toy.lean (core Lean only) and check every
theorem's verdict and the needed/not-needed reading of its hypotheses; then run check.py on
selftest/statements.jsonl and check every statement's verdict."""
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import leanmutant  # noqa: E402

# theorem -> (verdict, {hypothesis: "needed" | "not needed" | "unknown"}[, changes that must be refuted
#             [, {change: how it stays undecided ("held" | "never met" | "untested")}]])
EXPECTED = {
    "unused_hyp": ("SLACK", {"h": "not needed"}),
    "used_not_needed": ("SLACK", {"h": "not needed"}),
    "needed": ("OK", {"h": "needed"}),
    "vacuous": ("FLAG", {"h1": "needed", "h2": "needed"}),
    # the counterexample n = 11 is a neighbour of the statement's own 10
    "truncated": ("SLACK", {"h": "needed"}, [], {"drop hypothesis": "refuted-by-decide"}),
    "tight": ("OK", {"h": "needed"}),
    "term_mode": ("SLACK", {"hp": "needed", "hq": "not needed"}),
    "exists_square": ("OK", {}),
    "inst_binders": ("SLACK", {"h": "not needed"}),
    "with_variable": ("SLACK", {"h": "needed"}),
    "Foo.in_namespace": ("OK", {"h": "needed"}),
    "with_option": ("OK", {"h": "needed"}),
    "take_length_le": ("OK", {}),
    "type_var": ("OK", {"h": "needed"}),
    "fin_dep": ("OK", {"h": "needed"}),
    "bool_and_or": ("SLACK", {"a✝": "needed"}),
    "fun_def": ("OK", {"hf": "needed"}, ["conclusion→False"]),
    "sum_def": ("OK", {"ha": "needed", "hb": "needed"}, ["conclusion→False"]),
    # `i.val < n` holds without `[NeZero n]`, so that instance is not needed
    "ne_zero_fin": ("SLACK", {}, ["conclusion→False"]),
    "beyond_small": ("SLACK", {"h": "needed"}, [], {"conclusion→False": "never met"}),
    # 4 → 3 or 5 keeps it true (neither is a square): REVIEW
    "no_other_root": ("REVIEW", {}, ["≠→=", "∧→∨"]),
    # `f 0 < f 3` follows from `hf` too (`grind` proves it): REVIEW
    "strict_mono_step": ("REVIEW", {"hf": "needed"}, [], {"conclusion→False": "refuted-by-decide"}),
    # `h2` is implied by `h1`: the theorem itself, with `omega` for `0 < n`
    "implied_hyp": ("SLACK", {"h1": "needed", "h2": "not needed"}),
    # boundary values: `d < 11` is false at d = 10
    "below_ten": ("OK", {"h": "needed"}, [], {"n→n+1": "refuted-by-decide"}),
    # `n` is built from `a`, assigned first
    "cube_ne_one": ("REVIEW", {"h": "needed", "h2": "needed"}, [], {"conclusion→False": "refuted-by-decide"}),
    # a changed conclusion proved from the original one
    "gg_pos": ("SLACK", {}, ["n→n+1"], {"≤→<": "proved-by-automation"}),
    # a structure with a proof field gets values
    "pt_le": ("OK", {"h": "needed"}, ["conclusion→False"]),
    # values whose proof field failed (`sorry`) are rejected, so a true change holds
    "ordered_le": ("OK", {}, ["≤→="], {"≤→<": "held"}),
}


STATEMENTS = {"truncated_sub": "broken", "contradiction": "broken", "wrong_sum": "broken",
              "true_one": "nothing found", "no_such_name": "not checked", "no_theorem": "not checked"}


def check_statements() -> int:
    """Failures of check.py on the core-Lean statements."""
    with tempfile.TemporaryDirectory() as d:
        results = Path(d) / "r.jsonl"
        p = subprocess.run([sys.executable, str(HERE / "check.py"), str(HERE / "selftest" / "statements.jsonl"),
                            "--project", str(HERE / "selftest"), "--out", str(Path(d) / "report.md"),
                            "--results", str(results)],
                           capture_output=True, text=True, encoding="utf-8", errors="replace",
                           env={**os.environ, "PYTHONIOENCODING": "utf-8"})
        if not results.exists():
            print(p.stdout, p.stderr)
            return len(STATEMENTS)
        got = {r["id"]: r for r in map(json.loads, results.read_text(encoding="utf-8").splitlines())}
    bad = 0
    for name, want in STATEMENTS.items():
        r = got.get(name, {"verdict": "missing", "reasons": []})
        ok = r["verdict"] == want
        print(("ok   " if ok else "FAIL ") + f"check.py {name}" + ("" if ok else f": {r['verdict']}, {r['reasons']}"))
        bad += not ok
    return bad


def reading(drop: dict | None) -> str:
    if drop is None:
        return "not tested"
    if drop["result"] == "refuted-by-bounded-check":
        return "probably needed"
    if drop["result"] in leanmutant.REFUTED:
        return "needed"
    if drop["result"] in leanmutant.PROVED:
        return "not needed"
    return "unknown"


def main() -> int:
    with tempfile.TemporaryDirectory() as d:
        out = Path(d) / "out.json"
        p = subprocess.run([sys.executable, str(HERE / "leanmutant.py"), str(HERE / "selftest" / "Toy.lean"),
                            "--out", str(Path(d) / "report.md"), "--json", str(out), *sys.argv[1:]],
                           capture_output=True, text=True, encoding="utf-8", errors="replace",
                           env={**os.environ, "PYTHONIOENCODING": "utf-8"})
        if not out.exists():
            print(p.stdout, p.stderr)
            return 1
        recs = json.loads(out.read_text(encoding="utf-8"))
    got = {t["theorem"]: t for r in recs for t in r["theorems"]}
    bad = 0
    for name, (verdict, hyps, *rest) in EXPECTED.items():
        t = got.get(name)
        if t is None:
            print(f"FAIL {name}: missing")
            bad += 1
            continue
        c = leanmutant.classify(t)
        problems = []
        if t.get("usesSorry"):
            problems.append("the toy proof itself uses sorry")
        if t["replay"] != "ok":
            problems.append(f"replay {t['replay']}")
        if c["verdict"] != verdict:
            problems.append(f"verdict {c['verdict']}, expected {verdict}")
        seen = {h["name"]: reading(drop) for h, drop in c["hyps"]}
        for h, want in hyps.items():
            if seen.get(h) != want:
                problems.append(f"{h}: {seen.get(h)}, expected {want}")
        for op in (rest[0] if rest else []):
            if not any(m["op"] == op and m["result"] in leanmutant.REFUTED for m in t["mutants"]):
                problems.append(f"`{op}` not refuted")
        for op, kind in (rest[1] if len(rest) > 1 else {}).items():
            got_kinds = {leanmutant.undecided_kind(m) if m["result"] == "unknown" else m["result"]
                         for m in t["mutants"] if m["op"] == op}
            if got_kinds != {kind}:
                problems.append(f"`{op}`: {sorted(got_kinds)}, expected {kind}")
        print(("FAIL " if problems else "ok   ") + name + (": " + "; ".join(problems) if problems else ""))
        bad += bool(problems)
    bad += check_statements()
    total = len(EXPECTED) + len(STATEMENTS)
    print(f"{total - bad}/{total} passed")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
