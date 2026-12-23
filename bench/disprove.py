#!/usr/bin/env python3
"""Experiment: a model suspects what is wrong with a statement, and only Lean's word counts.

A model sees a statement (for one from a fix commit, the old version, never the fixed one)
and may write a Lean proof that it is false, or that its
hypotheses are contradictory. The harness compiles it against a target built from the
theorem itself, so proving something else doesn't count.

    disprove.py select PAIRS.json RESULTS.jsonl OUT.json [--n 20 --seed N --skip-commit HASH]
    disprove.py current REPO PAIRS.json OUT.json --ssh USER@HOST [--n 50 --seed N]
    disprove.py sample ROWS.json OUT.json (--ssh USER@HOST [--n 50] | --no-compile)
    disprove.py tally OUT.json MECH.jsonl [--n 1000]
    disprove.py run OUT.json --ssh USER@HOST --out DIR [--jobs 3 --attempts 4 --model sonnet]
    disprove.py report DIR

`run` compiles on a machine with a Mathlib project in ~/gp (leanpaper/bench/setup.sh), over
ssh, and calls the model through `claude -p` with no tools.
"""
from __future__ import annotations

import argparse
import json
import random
import re
import secrets
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))
import fixes  # noqa: E402

HARD = {"false (leanmutant)", "false (leanaudit)", "contradictory hypotheses"}

HARNESS = r"""section
open Lean Meta Elab Term Command

/-- The theorem's negation, or its hypotheses implying `False`, at universe 0. -/
def Harness.target (n : Name) (hyps : Bool) : MetaM Expr := do
  let c ← getConstInfo n
  let t := c.type.instantiateLevelParams c.levelParams (c.levelParams.map fun _ => Level.zero)
  if hyps then forallTelescope t fun xs _ => mkForallFVars xs (mkConst ``False)
  else return mkNot t

elab "neg% " n:ident : term => do
  Harness.target (← realizeGlobalConstNoOverloadWithInfo n) false

elab "hyps_false% " n:ident : term => do
  Harness.target (← realizeGlobalConstNoOverloadWithInfo n) true

elab "#check_disproof " n:ident s:str : command => liftTermElabM do
  let name ← realizeGlobalConstNoOverload n
  let p ← getConstInfo (← realizeGlobalConstNoOverload (mkIdent `disproof))
  let kind ← if ← isDefEq p.type (← Harness.target name false) then pure "negation"
    else if ← isDefEq p.type (← Harness.target name true) then pure "contradiction"
    else throwError "`disproof` is neither `neg% {name}` nor `hyps_false% {name}`"
  let bad := (← collectAxioms p.name).filter fun a =>
    !([``propext, ``Classical.choice, ``Quot.sound].contains a)
  unless bad.isEmpty do throwError "`disproof` uses {bad.toList}: not a proof"
  IO.println s!"VERDICT {s.getString} {kind}"
end
"""

TASK = """You are checking a Lean 4 (Mathlib) statement that was formalized from a competition problem. \
Formalizations often contain mistakes: a missing hypothesis, truncated ℕ subtraction or division, \
a junk value (x/0, sqrt of a negative, deriv where not differentiable), a wrong answer value, a wrong \
quantifier scope or bracket, a degenerate case (empty set, n = 0) the problem excludes.

Find out whether the statement below, exactly as Lean reads it, is FALSE, or whether its hypotheses \
CONTRADICT each other. Its proof is `sorry` on purpose.

If you find such a mistake, reply with a short explanation and then exactly one ```lean code block. \
The block is appended after the statement and must end with a theorem named `disproof`, either
  theorem disproof : neg% NAME := by ...          -- the statement is false
or
  theorem disproof : hyps_false% NAME := by ...   -- its hypotheses imply False
`neg% NAME` is the negation of the theorem's full type; `hyps_false% NAME` is its hypotheses \
implying False. `intro` or `intro h` then specialize `h` to your counterexample. No `sorry`, no \
`native_decide`, no new axioms, do not use NAME itself.

If the statement is true and its hypotheses can hold together, reply NO_BUG and nothing else."""

FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|skipKernelTC|implemented_by|unsafe|run_cmd|run_tac|"
                       r"elab|macro|macro_rules|syntax|notation|axiom)\b|#check_disproof")


def bare_header(header: str) -> str:
    return re.sub(r"^import\s+\S+[ \t]*$\n?", "", header, flags=re.M).strip("\n")


def select(a) -> None:
    rs = [json.loads(line) for line in a.results.read_text(encoding="utf-8").splitlines()]
    by: dict[str, dict] = {}
    for r in rs:
        by.setdefault(r["id"], {})[r["version"]] = r
    pairs = {p["id"]: p for p in json.loads(a.pairs.read_text(encoding="utf-8"))}
    pool, why = {}, {"compared": 0, "flagged by a mechanical check": 0, "skipped commit": 0, "answer not filled": 0}
    for i, v in by.items():
        if i not in pairs or len(v) < 2:
            continue
        fo, fn = fixes.flags(v["old"]), fixes.flags(v["new"])
        ident = lambda r: (r["audit"].get("statementExplicit"), r.get("defs"))
        if fo is None or fn is None or ident(v["old"]) == ident(v["new"]):
            continue
        why["compared"] += 1
        p = pairs[i]
        heads = {}
        for ver in ("old", "new"):
            hd = p[ver]["header"]
            heads[ver] = fixes.fill_solutions(hd) if v[ver].get("filled") else hd
        if HARD & set(fo):
            why["flagged by a mechanical check"] += 1
        elif a.skip_commit and i.endswith("@" + a.skip_commit):
            why["skipped commit"] += 1
        elif any(re.search(r"_solution\b[^\n]*:=\s*sorry", h) for h in heads.values()):
            why["answer not filled"] += 1
        else:
            pool[i] = {"id": i, "name": p["name"], "subject": p["subject"], "message": p["message"],
                       **{ver: {"header": heads[ver], "decl": p[ver]["decl"]} for ver in ("old", "new")}}
    ids = random.Random(a.seed).sample(sorted(pool), min(a.n, len(pool)))
    a.out.write_text(json.dumps([pool[i] for i in ids], ensure_ascii=False, indent=1), encoding="utf-8")
    print(f"{why}; {len(pool)} in the pool, {len(ids)} drawn with seed {a.seed}: {a.out}")


def lean(ssh: str, text: str) -> str:
    """Lean's output, ending in `EXIT code`, for a file compiled in ~/gp on `ssh`."""
    remote = ('source ~/.elan/env; cd ~/gp && mkdir -p d && f=$(mktemp -p d --suffix=.lean) && cat > "$f" '
              '&& { timeout 900 lake env lean "$f"; echo "EXIT $?"; rm -f "$f"; }')
    p = subprocess.run(["ssh", "-o", "ServerAliveInterval=30", ssh, remote], input=text.encode("utf-8"),
                       capture_output=True, timeout=1200)
    out = p.stdout.decode("utf-8", "replace")
    if "EXIT " not in out:
        raise RuntimeError("Lean did not run: " + p.stderr.decode("utf-8", "replace")[-500:])
    return out


def statement_file(v: dict) -> str:
    return f"import Mathlib\nimport Aesop\n\n{HARNESS}\n{bare_header(v['header'])}\n\n{v['decl']}\n\n"


def current(a) -> None:
    """Statements as they are now in a PutnamBench clone, among those no fix commit has touched,
    in random order until `--n` of them compile. A disproof here is a bug nobody has fixed."""
    fixed = {p["name"] for p in json.loads(a.pairs.read_text(encoding="utf-8"))}
    files = sorted((a.repo / "lean4" / "src").glob("*.lean"))
    total = len(files)
    files = [f for f in files if f.stem not in fixed]
    print(f"{total} statements, {total - len(files)} with a fix commit left out")
    random.Random(a.seed).shuffle(files)

    def load(f: Path) -> dict | str:
        header, decls = fixes.split_file(f.read_text(encoding="utf-8"))
        if f.stem not in decls:
            return "no theorem of that name"
        filled = fixes.fill_solutions(header)
        header = filled if filled is not None else header
        if re.search(r"_solution\b[^\n]*:=\s*sorry", header):
            return "answer not filled"
        return {"id": f"current:{f.stem}", "kind": "current", "name": f.stem, "subject": f"lean4/src/{f.name}",
                "cur": {"header": header, "decl": decls[f.stem]}}

    draw(a, files, load)
    print(f"seed {a.seed}: {a.out}")


def draw(a, items: list, load) -> None:
    """Writes the first `--n` of `items` that `load` accepts and Lean compiles without error."""
    def check(item) -> dict | str:
        r = load(item)
        if isinstance(r, str):
            return r
        out = lean(a.ssh, statement_file(r["cur"]))
        if re.search(r"^d/\S+?\.lean:\d+:\d+: error", out, re.M) or not out.rstrip().endswith("EXIT 0"):
            return "does not compile"
        return r

    picked, skipped = [], {}
    with ThreadPoolExecutor(a.jobs) as ex:
        while items and len(picked) < a.n:
            batch, items = items[:a.n - len(picked)], items[a.n - len(picked):]
            for r in ex.map(check, batch):
                if isinstance(r, str):
                    skipped[r] = skipped.get(r, 0) + 1
                else:
                    picked.append(r)
            print(f"{len(picked)} drawn, skipped {skipped}", flush=True)
    a.out.write_text(json.dumps(picked, ensure_ascii=False, indent=1), encoding="utf-8")


def cut_proof(text: str) -> tuple[str, str] | None:
    """(header, theorem with `sorry` for its proof) from a whole file holding one theorem. The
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


def sample(a) -> None:
    """Machine-formalized statements (`problem_id`, `formal_statement`), already in random order."""
    def load(row: dict) -> dict | str:
        cut = cut_proof(row["formal_statement"].replace("\r", ""))
        if cut is None:
            return "not one theorem with a proof slot"
        name = fixes.DECL_START.search(cut[1]).group(1)
        return {"id": f"pset:{row['problem_id']}", "kind": "pset", "name": name, "subject": row["problem_id"],
                "cur": {"header": cut[0], "decl": cut[1]}}

    rows = json.loads(a.rows.read_text(encoding="utf-8"))
    if not a.no_compile:
        if not a.ssh:
            sys.exit("sample needs --ssh or --no-compile")
        return draw(a, rows, load)
    # everything with a proof slot, for `fixes.py run` to compile and check; `tally` draws from it
    got = [r for r in map(load, rows) if not isinstance(r, str)]
    a.out.write_text(json.dumps(got, ensure_ascii=False, indent=1), encoding="utf-8")
    print(f"{len(rows)} rows, {len(got)} statements: {a.out}")


def wilson(k: int, n: int) -> tuple[float, float]:
    """95% interval for a share of k in n."""
    z, p = 1.96, k / n
    mid, half = p + z * z / (2 * n), z * (p * (1 - p) / n + z * z / (4 * n * n)) ** 0.5
    return (mid - half) / (1 + z * z / n), (mid + half) / (1 + z * z / n)


def numerical_only(r: dict, flags: list[str]) -> bool:
    """Is the only evidence against it interval arithmetic, which the kernel does not check?"""
    return HARD & set(flags) == {"false (leanmutant)"} and "not a kernel proof" in r["check"].get("method", "")


def tally(a) -> None:
    """The mechanical checks alone, on the first `--n` statements of the selection that compile."""
    mech = {r["id"]: r for r in map(json.loads, a.mech.read_text(encoding="utf-8").splitlines())}
    ids = [p["id"] for p in json.loads(a.selection.read_text(encoding="utf-8"))]
    judged, skipped = [], 0
    for i in ids:
        if len(judged) == a.n:
            break
        if i not in mech:
            sys.exit(f"{i} has not been checked yet")
        f = fixes.flags(mech[i])
        if f is None:
            skipped += 1
        else:
            judged.append((mech[i], f))
    n = len(judged)
    print(f"{n} statements that compile ({skipped} that don't were skipped)")
    bad = [(r, f) for r, f in judged if HARD & set(f)]
    kernel = [(r, f) for r, f in bad if not numerical_only(r, f)]
    false = [(r, f) for r, f in kernel if any(x.startswith("false") for x in f)]
    for label, got in (("false or contradictory hypotheses", bad), ("  of which checked by Lean", kernel),
                       ("    a counterexample", false), ("    contradictory hypotheses only", kernel and
                       [x for x in kernel if x not in false]), ("  interval arithmetic only",
                       [x for x in bad if numerical_only(*x)])):
        lo, hi = wilson(len(got), n)
        print(f"{label}: {len(got)} ({100 * len(got) / n:.1f}%, 95% interval {100 * lo:.1f} to {100 * hi:.1f})")


def compile_disproof(ssh: str, name: str, v: dict, code: str) -> tuple[str | None, str]:
    """(kind of verified disproof or None, Lean's errors, with lines counted in `code`)."""
    nonce = secrets.token_hex(8)
    before = statement_file(v)
    out = lean(ssh, f"{before}{code}\n\n#check_disproof {name} \"{nonce}\"\n")
    offset = before.count("\n")
    lines = code.split("\n")
    errors = []
    for m in re.finditer(r"^d/\S+?\.lean:(\d+):(\d+): error(?:\([^)]*\))?: (.*?)(?=^d/\S+?\.lean:\d+:|^EXIT |^VERDICT |\Z)",
                         out, re.M | re.S):
        n = int(m.group(1)) - offset
        where = f"line {n}: {lines[n - 1].strip()}" if 0 < n <= len(lines) else "outside your block"
        errors.append(f"{where}\n{m.group(3).strip()[:900]}")
    if out.rstrip().endswith("EXIT 124"):
        errors.append("Lean ran out of time (900 s)")
    ok = re.search(rf"^VERDICT {nonce} (\w+)", out, re.M)
    kind = ok.group(1) if ok and not errors and out.rstrip().endswith("EXIT 0") else None
    return kind, "\n\n".join(errors[:4]) or ("" if kind else out[-1500:])


def ask(model: str, prompt: str, cwd: str) -> dict:
    p = subprocess.run(["claude", "-p", "--model", model, "--effort", "medium", "--tools", "", "--strict-mcp-config",
                        "--setting-sources", "", "--disable-slash-commands", "--no-session-persistence",
                        "--system-prompt", "You are an expert in Lean 4 and Mathlib.", "--output-format", "json"],
                       input=prompt.encode("utf-8"), capture_output=True, timeout=1200, cwd=cwd, shell=False)
    r = json.loads(p.stdout.decode("utf-8", "replace") or "{}")
    if r.get("is_error", True):
        raise RuntimeError("model call failed: " + str(r.get("result") or p.stderr[-500:]))
    u = r.get("usage", {})
    return {"reply": r["result"], "cost": r.get("total_cost_usd", 0),
            "in": sum(u.get(k, 0) for k in ("input_tokens", "cache_creation_input_tokens", "cache_read_input_tokens")),
            "out": u.get("output_tokens", 0)}


def attempt(a, name: str, v: dict, cwd: str) -> dict:
    """Up to `--attempts` model replies, each after Lean's errors on the one before."""
    statement = f"{bare_header(v['header'])}\n\n{v['decl']}"
    base = f"{TASK.replace('NAME', name)}\n\n```lean\n{statement}\n```"
    prompt, turns, kind = base, [], None
    for _ in range(a.attempts):
        t = ask(a.model, prompt, cwd)
        turns.append(t)
        blocks = re.findall(r"```lean4?\n(.*?)```", t["reply"], re.S)
        if not blocks:
            if "NO_BUG" in t["reply"]:
                break
            prompt = base + "\n\nReply with one ```lean block, or NO_BUG."
            continue
        code = blocks[-1].strip()
        bad = FORBIDDEN.search(re.sub(r"/-.*?-/|--[^\n]*", " ", code, flags=re.S))
        if bad:
            t["errors"] = f"`{bad.group(0)}` is not allowed"
        else:
            kind, t["errors"] = compile_disproof(a.ssh, name, v, code)
        t["code"] = code
        if kind:
            break
        prompt = (f"{base}\n\nYour previous attempt:\n```lean\n{code}\n```\nLean says:\n{t['errors'][:3500]}\n\n"
                  "Send a corrected block, or NO_BUG if you now think the statement is right.")
    return {"kind": kind, "turns": turns}


def one(a, p: dict, cwd: str) -> None:
    f = a.out / (re.sub(r"\W", "_", p["id"]) + ".json")
    if f.exists():
        return
    if "cur" in p:
        rec = {"id": p["id"], "subject": p["subject"], "cur": attempt(a, p["name"], p["cur"], cwd)}
        f.write_text(json.dumps(rec, ensure_ascii=False, indent=1), encoding="utf-8")
        print(f"{p['id']}: {rec['cur']['kind'] or 'not disproved'} in {len(rec['cur']['turns'])} call(s)", flush=True)
        return
    rec = {"id": p["id"], "subject": p["subject"], "old": attempt(a, p["name"], p["old"], cwd)}
    if rec["old"]["kind"]:
        code = rec["old"]["turns"][-1]["code"]
        # does the same proof go through on the fixed statement? and can the model break that one too?
        rec["same_proof_on_new"] = compile_disproof(a.ssh, p["name"], p["new"], code)[0]
        rec["new"] = ({"kind": rec["same_proof_on_new"], "turns": []} if rec["same_proof_on_new"]
                      else attempt(a, p["name"], p["new"], cwd))
    f.write_text(json.dumps(rec, ensure_ascii=False, indent=1), encoding="utf-8")
    print(f"{p['id']}: old {rec['old']['kind'] or 'not disproved'} in {len(rec['old']['turns'])} call(s)"
          + (f", new {rec['new']['kind'] or 'not disproved'}" if "new" in rec else ""), flush=True)


def run(a) -> None:
    a.out.mkdir(parents=True, exist_ok=True)
    todo = json.loads(a.selection.read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as cwd, ThreadPoolExecutor(a.jobs) as ex:
        failed = 0
        for p, fut in [(p, ex.submit(one, a, p, cwd)) for p in todo]:
            try:
                fut.result()
            except Exception as e:  # not saved: a rerun tries it again
                failed += 1
                print(f"{p['id']}: {e!r}"[:600], file=sys.stderr, flush=True)
    report(a)
    if failed:
        sys.exit(f"{failed} pair(s) did not finish; run again")


def report(a) -> None:
    rs = [json.loads(f.read_text(encoding="utf-8")) for f in sorted(a.out.glob("*.json"))]
    turns = [t for r in rs for v in ("old", "new", "cur") if v in r for t in r[v]["turns"]]
    pairs, cur = [r for r in rs if "old" in r], [r for r in rs if "cur" in r]
    hit = [r for r in pairs if r["old"]["kind"]]
    only = [r for r in hit if not r["new"]["kind"]]
    if pairs:
        print(f"{len(pairs)} statements: {len(hit)} old versions disproved, {len(only)} of them not on the fixed version.")
    if cur:
        print(f"{len(cur)} current statements: {sum(bool(r['cur']['kind']) for r in cur)} disproved.")
    print(f"{len(turns)} model calls, {sum(t['in'] for t in turns)} tokens in, {sum(t['out'] for t in turns)} out "
          f"(${sum(t['cost'] for t in turns):.2f} at list price).")
    for r in hit:
        print(f"- {r['id']}: {r['old']['kind']}; fixed version: {r['new']['kind'] or 'not disproved'}")
    for r in cur:
        if r["cur"]["kind"]:
            print(f"- {r['id']}: {r['cur']['kind']}")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("select")
    s.add_argument("pairs", type=Path)
    s.add_argument("results", type=Path)
    s.add_argument("out", type=Path)
    s.add_argument("--n", type=int, default=20)
    s.add_argument("--seed", type=int, default=20261222)
    s.add_argument("--skip-commit")
    c = sub.add_parser("current")
    c.add_argument("repo", type=Path)
    c.add_argument("pairs", type=Path)
    c.add_argument("out", type=Path)
    c.add_argument("--ssh", required=True)
    c.add_argument("--n", type=int, default=50)
    c.add_argument("--seed", type=int, default=20261223)
    c.add_argument("--jobs", type=int, default=3)
    m = sub.add_parser("sample")
    m.add_argument("rows", type=Path)
    m.add_argument("out", type=Path)
    m.add_argument("--ssh")
    m.add_argument("--no-compile", action="store_true")
    m.add_argument("--n", type=int, default=50)
    m.add_argument("--jobs", type=int, default=3)
    r = sub.add_parser("run")
    r.add_argument("selection", type=Path)
    r.add_argument("--ssh", required=True)
    r.add_argument("--out", type=Path, required=True)
    r.add_argument("--jobs", type=int, default=3)
    r.add_argument("--attempts", type=int, default=4)
    r.add_argument("--model", default="sonnet")
    q = sub.add_parser("report")
    q.add_argument("out", type=Path)
    t = sub.add_parser("tally")
    t.add_argument("selection", type=Path)
    t.add_argument("mech", type=Path)
    t.add_argument("--n", type=int, default=1000)
    a = ap.parse_args()
    for stream in (sys.stdout, sys.stderr):
        stream.reconfigure(encoding="utf-8", errors="replace")
    {"select": select, "current": current, "sample": sample, "run": run, "report": report, "tally": tally}[a.cmd](a)


if __name__ == "__main__":
    main()
