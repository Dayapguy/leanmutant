#!/usr/bin/env python3
"""Check a file of Lean 4 statements (no proofs needed) for ones that are broken.

    python check.py STATEMENTS... --project DIR [--out report.md] [--jobs N]

STATEMENTS are `.jsonl` or `.json` files (one record per statement, the Lean text in
`formal_statement` or `statement`, or `--field`), `.lean` files, or directories of them.
Each statement gets one verdict:

    broken        Lean proves it false, or its hypotheses contradictory
    suspect       false by numerical evaluation only, which is not a proof
    nothing found NOT a sign that it is right
    not checked   it does not compile, or ran out of time

leanmutant looks for counterexamples at small values and leanaudit runs its statement
checks. There are no LLM calls. It needs leanaudit next to it (`--leanaudit DIR`).

Lean runs code while it reads a file, so only check files you would be willing to run.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from concurrent.futures import ThreadPoolExecutor
from queue import SimpleQueue
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "bench"))
sys.path.insert(0, str(HERE))
import fixes  # noqa: E402
import leanmutant as lm  # noqa: E402

HARD = {"false (leanmutant)", "false (leanaudit)", "contradictory hypotheses"}
VERDICTS = ("broken", "suspect", "nothing found", "not checked")


def cut_proof(text: str) -> tuple[str, str] | None:
    """(header, theorem with `sorry` for its proof) from a text holding one theorem. The
    proof starts at the first `:= by` or `:= sorry` outside brackets and comments."""
    code = re.sub(r"/-.*?-/|--[^\n]*", lambda m: re.sub(r"[^\n]", " ", m.group(0)), text, flags=re.S)
    starts = list(fixes.DECL_START.finditer(code))
    if len(starts) != 1:
        return None
    for m in re.finditer(r":=\s*(?:by\b|sorry\b)", code):
        if m.start() < starts[0].end():
            continue
        head = code[starts[0].start():m.start()]
        if sum(map(head.count, "([{⟨")) == sum(map(head.count, ")]}⟩")):
            at = starts[0].start()
            return text[:at], text[at:m.start()].rstrip() + " := by sorry"
    return None


def theorems(text: str) -> list[tuple[str, str]]:
    """[(header, theorem)] for every theorem in `text`."""
    text = text.replace("\r", "")
    cut = cut_proof(text)
    if cut:
        return [cut]
    header, decls = fixes.split_file(text)
    return [(header, d) for d in decls.values()]


def numerical_only(rec: dict, flags: list[str]) -> bool:
    """Is the only evidence against it interval arithmetic, which the kernel does not check?"""
    return HARD & set(flags) == {"false (leanmutant)"} and "not a kernel proof" in rec["check"].get("method", "")


def reasons(rec: dict, flags: list[str]) -> list[str]:
    c, a, out = rec["check"], rec["audit"], []
    if "false (leanmutant)" in flags:
        at, how = c["counterexample"], c.get("method", "")
        if at == "the negation is proved":
            out.append(f"`{how}` proves its negation")
        elif "not a kernel proof" in how:
            out.append(f"numerical evaluation finds it false at {at}")
        else:
            out.append(f"false at {at} (checked by {how})")
    if "false (leanaudit)" in flags:
        # nothing to add if leanmutant has already proved it false outright
        outright = "false (leanmutant)" in flags and not numerical_only(rec, ["false (leanmutant)"])
        w = (a.get("witness") or {}).get("conclusionFailsAtWitness")
        if w and not outright:
            out.append(f"the hypotheses hold and the conclusion fails at {w}")
        if a.get("refutedBy") and not outright:
            out.append(f"`{a['refutedBy']}` proves the conclusion's negation from the hypotheses: it is false, "
                       "or they contradict each other")
    if "contradictory hypotheses" in flags:
        out.append(f"the hypotheses contradict each other (`{a['vacuousBy']}`)")
    return out


def judge(rec: dict) -> tuple[str, list[str]]:
    flags = fixes.flags(rec)
    if flags is None:
        errors = rec.get("errors") or ["Lean gave no result"]
        timed_out = [e for e in errors if "timed out" in e]
        return "not checked", [(timed_out or errors)[0]]
    if not HARD & set(flags):
        return "nothing found", []
    return ("suspect" if numerical_only(rec, flags) else "broken"), reasons(rec, flags)


def records(path: Path, field: str | None):
    """(id, Lean text) for every record of an input file."""
    if path.suffix == ".lean":
        yield path.stem, path.read_text(encoding="utf-8-sig")
        return
    with path.open(encoding="utf-8-sig") as src:
        rows = json.load(src) if path.suffix == ".json" else (json.loads(x) for x in src if x.strip())
        for n, row in enumerate(rows, 1):
            keys = [field] if field else ["formal_statement", "statement"]
            lean = next((row[k] for k in keys if isinstance(row.get(k), str)), None)
            if lean is None:
                sys.exit(f"error: {path}: record {n} has no field {' or '.join(keys)} (use --field)")
            yield str(next((row[k] for k in ("problem_id", "id", "name") if row.get(k)), f"{path.stem}:{n}")), lean


def load(paths: list[Path], field: str | None) -> list[dict]:
    files = []
    for p in paths:
        if p.is_dir():
            files += sorted(f for f in p.rglob("*.lean")
                            if not any(x.startswith(".") for x in f.relative_to(p).parts))
        elif p.is_file():
            files.append(p)
        else:
            sys.exit(f"error: no such file: {p}")
    items, seen = [], {}
    for f in files:
        for ident, text in records(f, field):
            found = theorems(text) or [("", None)]
            for header, decl in found:
                key = ident if len(found) == 1 else f"{ident}:{fixes.DECL_START.search(decl).group(1)}"
                seen[key] = seen.get(key, 0) + 1
                if seen[key] > 1:
                    key += f"#{seen[key]}"
                items.append({"id": key, "header": header, "decl": decl,
                              "hash": hashlib.sha256(f"{header}\0{decl}".encode("utf-8")).hexdigest()[:16]})
    return items


def render(results: list[dict]) -> str:
    n = {v: sum(r["verdict"] == v for r in results) for v in VERDICTS}
    out = [f"# Statement check: {len(results)} statements", "",
           " · ".join(f"{n[v]} {v}" for v in VERDICTS), "",
           "`broken` is proved by Lean. `suspect` rests on numerical evaluation, which is not a proof. "
           "`nothing found` does not mean right: the checks miss many mistakes."]
    for verdict in ("broken", "suspect", "not checked"):
        got = [r for r in results if r["verdict"] == verdict]
        if not got:
            continue
        out += ["", f"## {verdict.capitalize()} ({len(got)})"]
        for r in got:
            out += ["", f"### {r['id']}", ""]
            out += [f"- {x}" for x in r["reasons"]]
            if verdict != "not checked":
                out += ["", "```lean", r["statement"].strip(), "```"]
    return "\n".join(out) + "\n"


def completed_checks(ex, one, todo, jobs):
    """Bound queued work and release raw Lean reports as verdicts are written."""
    if jobs < 1:
        raise ValueError("jobs must be positive")
    items = iter(todo)
    pending = {}
    ready = SimpleQueue()
    try:
        while True:
            while len(pending) < 2 * jobs:
                item = next(items, None)
                if item is None:
                    break
                future = ex.submit(one, item)
                pending[future] = item
                # Preserve completion notifications, including immediate failures.
                future.add_done_callback(ready.put)
            if not pending:
                return
            future = ready.get()
            yield pending.pop(future), future
    finally:
        for future in pending:
            future.cancel()


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("statements", nargs="+", type=Path)
    ap.add_argument("--project", type=Path, required=True,
                    help="a built Lake project with what the statements import (Mathlib)")
    ap.add_argument("--leanaudit", type=Path, default=HERE.parent / "leanaudit")
    ap.add_argument("--field", help="the record field holding the Lean text")
    ap.add_argument("--out", type=Path, default=Path("check-report.md"))
    ap.add_argument("--results", type=Path, help="one JSON line per statement; a rerun skips what is "
                                                 "already there (default: OUT with .jsonl)")
    ap.add_argument("--jobs", type=int, default=2, help="statements at once (each needs a few GB with Mathlib)")
    ap.add_argument("--timeout", type=int, default=900, help="seconds per statement")
    a = ap.parse_args()
    if a.jobs < 1:
        ap.error('--jobs must be positive')
    for stream in (sys.stdout, sys.stderr):
        stream.reconfigure(encoding="utf-8", errors="replace")
    results_file = a.results or a.out.with_suffix(".jsonl")
    if results_file.resolve() in (p.resolve() for p in a.statements):
        sys.exit(f"error: --results would overwrite the input {results_file}")

    items = load(a.statements, a.field)
    done = {}
    if results_file.exists():
        with results_file.open(encoding="utf-8") as src:
            for line in src:
                r = json.loads(line)
                if r["verdict"] != "not checked":
                    done[r["id"], r["hash"]] = r
    results = {i["id"]: done[i["id"], i["hash"]] for i in items if (i["id"], i["hash"]) in done}
    todo = [i for i in items if i["id"] not in results]
    print(f"{len(items)} statements, {len(results)} already in {results_file}", file=sys.stderr)

    if todo:
        la = lm.load_leanaudit(a.leanaudit.resolve())
        project = a.project.resolve()
        mathlib = (project / ".lake" / "packages" / "mathlib").is_dir() or (project / "Mathlib").is_dir()
        env = lm.compile_cores(la, project, 14, None)

        def one(i: dict) -> dict:
            if i["decl"] is None:
                return {"errors": ["no `theorem` or `lemma` at the start of a line"]}
            header = i["header"]
            if mathlib and not re.search(r"^import\s+Mathlib\s*$", header, re.M):
                header = f"import Mathlib\nimport Aesop\n{header}"
            key = re.sub(r"\W", "_", i["id"])[:80] + "_" + i["hash"]
            return fixes.run_version(la, project, env, key, {"header": header, "decl": i["decl"]},
                                     a.timeout, as_is=True)

        results_file.parent.mkdir(parents=True, exist_ok=True)
        with results_file.open("a", encoding="utf-8") as out, ThreadPoolExecutor(a.jobs) as ex:
            for k, (i, fut) in enumerate(completed_checks(ex, one, todo, a.jobs), 1):
                try:
                    verdict, why = judge(fut.result())
                except Exception as e:  # one bad statement must not end the run
                    verdict, why = "not checked", [repr(e)[:300]]
                r = results[i["id"]] = {"id": i["id"], "verdict": verdict, "reasons": why,
                                        "statement": i["decl"] or "", "hash": i["hash"]}
                out.write(json.dumps(r, ensure_ascii=False) + "\n")
                out.flush()
                print(f"[{k}/{len(todo)}] {i['id']}: {verdict}" + (f" ({why[0][:150]})" if why else ""),
                      file=sys.stderr, flush=True)

    ordered = [results[i["id"]] for i in items]
    a.out.parent.mkdir(parents=True, exist_ok=True)
    a.out.write_text(render(ordered), encoding="utf-8")
    n = {v: sum(r["verdict"] == v for r in ordered) for v in VERDICTS}
    print(", ".join(f"{n[v]} {v}" for v in VERDICTS) + f". Report: {a.out}")
    if ordered and n["not checked"] == len(ordered):
        return 2
    return 1 if n["broken"] else 0


if __name__ == "__main__":
    sys.exit(main())
