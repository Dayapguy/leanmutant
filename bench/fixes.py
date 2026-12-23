#!/usr/bin/env python3
"""Benchmark: how often do the checks catch a statement that was later fixed?

The labelled data is the git history of two public benchmarks (cloned at run time, not
redistributed here): a commit that fixes a statement gives an old (wrong) and a new version.

    fixes.py pairs REPO KIND OUT.json                 # KIND: putnam | minif2f
    fixes.py scan REPO OUT.json                       # every current miniF2F statement
    fixes.py run OUT.json --project P --results R.jsonl [--jobs N]
    fixes.py report R.jsonl [...]

`run` compiles every version of every pair on the same Mathlib, with two checks appended:
`#leanmut_check T` (leanmutant: is the statement false at small values?) and `#leanaudit T`
(leanaudit's mechanical checks, no LLM). A version that no longer compiles is recorded so.
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import leanmutant as lm  # noqa: E402

# commit subjects that fix a statement, and ones that are only about building or style
GOOD = re.compile(r"fix|wrong|incorrect|erroneous|false|misformal|typo|correct|missing|hypothes|"
                  r"condition|constraint|assumption|exclude|add ", re.I)
BAD = re.compile(r"build|deprecat|style|optParam|docstring|description|syntax highlight|bump|isabelle|"
                 r"coq|elaboration|compil|unknown identifier|inaccurate informal|import|namespace", re.I)

DECL_START = re.compile(r"^(?:theorem|lemma)\s+([^\s:({\[]+)", re.M)


def git(repo: str, *a: str) -> str:
    return subprocess.run(["git", "-C", repo, *a], capture_output=True, text=True, encoding="utf-8",
                          errors="replace", check=False).stdout


def bare(t: str) -> str:
    """Code only, for telling whether two versions differ: no comments, docstrings, layout."""
    t = re.sub(r"/-.*?-/", " ", t, flags=re.S)
    t = re.sub(r"--[^\n]*", " ", t)
    return " ".join(t.split())


def without_proof(decl: str) -> str:
    """The statement with `sorry` for a proof: early versions carry proofs (`by aesop`) that
    have nothing to do with a fix."""
    decl = re.sub(r"^#align\b.*$", "", decl, flags=re.M)
    ends = [m.start() for m in re.finditer(r":=\s*(?:by\b|sorry\b)", decl)]
    return (decl[:ends[-1]].rstrip() + " := by sorry") if ends else decl.rstrip()


def split_file(text: str) -> tuple[str, dict[str, str]]:
    """(header, {theorem name: its text}). The header is everything before the first theorem's
    own commands: imports, `open`s, and definitions the theorems share."""
    lines = text.split("\n")
    starts = []
    for i, line in enumerate(lines):
        m = DECL_START.match(line)
        if not m:
            continue
        j = i
        # pull in the docstring and `set_option … in` / attributes above the theorem
        while j > 0:
            prev = lines[j - 1].strip()
            if prev.endswith("-/"):
                k = j - 1
                while k > 0 and "/-" not in lines[k]:
                    k -= 1
                j = k
            elif prev.startswith(("set_option", "@[", "open ")) and prev.endswith((" in", "]")):
                j -= 1
            else:
                break
        starts.append((j, i, m.group(1)))
    if not starts:
        return text, {}
    header = "\n".join(lines[:starts[0][0]])
    decls = {}
    for k, (j, i, name) in enumerate(starts):
        end = starts[k + 1][0] if k + 1 < len(starts) else len(lines)
        body = "\n".join(lines[j:end])
        body = re.split(r"^end\b", body, flags=re.M)[0]
        decls[name] = without_proof(body)
    return header, decls


def fill_solutions(header: str) -> str | None:
    """PutnamBench writes an answer as `abbrev x_solution : T := sorry` with the value in the
    comment below. With the value in place the statement can be tested. None if there is none."""
    out, n = re.subn(r":=\s*sorry[ \t]*\n((?:--[^\n]*\n?)+)",
                     lambda m: ":= " + "\n".join(x[2:] for x in m.group(1).split("\n") if x) + "\n",
                     header + "\n")
    return out if n else None


def pairs(repo: str, kind: str, out: Path) -> None:
    paths = ["lean4/src"] if kind == "putnam" else ["MiniF2F"]
    log = git(repo, "log", "--diff-filter=M", "--format=@%h%x09%ad%x09%s", "--date=short",
              "--name-only", "--", *paths)
    found, cur = [], None
    for line in log.splitlines():
        if line.startswith("@"):
            cur = line[1:].split("\t", 2)
        elif line.endswith(".lean") and cur and GOOD.search(cur[2]) and not BAD.search(cur[2]):
            h, date, subject = cur
            (oh, od), (nh, nd) = (split_file(git(repo, "show", f"{rev}:{line}")) for rev in (f"{h}^", h))
            for name, new in nd.items():
                old = od.get(name)
                if old is None:
                    continue
                # a changed answer or shared definition changes the statement too
                defs = lambda hd: bare(hd[hd.find("abbrev "):]) if "abbrev " in hd else ""
                if bare(old) == bare(new) and defs(oh) == defs(nh):
                    continue
                found.append({"id": f"{kind}:{name}@{h}", "kind": kind, "name": name, "commit": h,
                              "date": date, "subject": subject,
                              "message": git(repo, "show", "-s", "--format=%B", h).strip(),
                              "old": {"header": oh, "decl": old}, "new": {"header": nh, "decl": new}})
    out.write_text(json.dumps(found, ensure_ascii=False, indent=1), encoding="utf-8")
    print(f"{len(found)} pairs, {len({p['name'] for p in found})} theorems: {out}")


def scan(repo: str, out: Path) -> None:
    """The statements as they are now: a refutation here is a bug nobody has fixed."""
    found = []
    for f in git(repo, "ls-tree", "-r", "--name-only", "HEAD", "--", "MiniF2F").splitlines():
        header, decls = split_file(git(repo, "show", f"HEAD:{f}"))
        found += [{"id": f"scan:{name}", "kind": "scan", "name": name, "subject": f,
                   "cur": {"header": header, "decl": decl}} for name, decl in decls.items()]
    out.write_text(json.dumps(found, ensure_ascii=False, indent=1), encoding="utf-8")
    print(f"{len(found)} statements: {out}")


def compiled_text(header: str, decl: str, as_is: bool = False) -> str:
    """The file both checks are run on. `as_is`: keep the header's own imports."""
    name = DECL_START.search(decl).group(1)
    if not as_is:
        # an old version may import a module path that no longer exists: all of Mathlib covers it
        header = re.sub(r"^import\s+\S+[ \t]*$\n?", "", header, flags=re.M)
        header = f"import Mathlib\nimport Aesop\n{header}"
    return lm.with_header(f"{header}\n\n{decl}\n\n#leanmut_check {name}\n\n#leanaudit {name}\n")


def statement_broken(header: str, decl: str, errors: list[str], as_is: bool = False) -> bool:
    """Did Lean reject part of the statement? It is still added, with placeholders, so it can be
    checked, but what gets checked is not what was written. Errors above the theorem are header
    noise (an old `open`, a removed option) unless they leave a placeholder behind."""
    text = compiled_text(header, decl, as_is)
    start = text[:text.index(decl)].count("\n") + 1
    at = (re.match(r"(\d+):\d+: error", e) for e in errors)
    return any(m and int(m.group(1)) >= start for m in at)


def compile_one(la, project: Path, env: dict, key: str, header: str, decl: str, timeout: int,
                as_is: bool = False) -> dict:
    """Both checks on one version of one statement."""
    name = DECL_START.search(decl).group(1)
    tag = re.sub(r"\W", "_", key)
    work = project / ".leanmutant"
    work.mkdir(exist_ok=True)
    f = work / f"{tag}.lean"
    f.write_text(compiled_text(header, decl, as_is), encoding="utf-8")
    t0 = time.monotonic()
    rec: dict = {"errors": []}
    try:
        p = la.run(la.lean_argv(project, [str(f.relative_to(project))], env), project, timeout, env)
        out = p.stdout
    except subprocess.TimeoutExpired as e:
        out = e.stdout.decode("utf-8", "replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
        rec["errors"].append(f"timed out after {timeout} s")
    for line in out.splitlines():
        if line.startswith("LEANMUT_CHECK "):
            rec["check"] = json.loads(line[len("LEANMUT_CHECK "):])
        elif line.startswith("LEANAUDIT_JSON "):
            rec["audit"] = json.loads(line[len("LEANAUDIT_JSON "):])
        elif ": error" in line and len(rec["errors"]) < 5:
            rec["errors"].append(line.split(".lean:", 1)[-1][:300])
    rec["seconds"] = round(time.monotonic() - t0)
    rec["broken"] = statement_broken(header, decl, rec["errors"], as_is)
    f.unlink()
    return rec


def run_version(la, project: Path, env: dict, key: str, v: dict, timeout: int, as_is: bool = False) -> dict:
    """With the answers filled in where the file has them; as written if that doesn't compile."""
    filled = fill_solutions(v["header"])
    if filled is not None:
        rec = compile_one(la, project, env, key + "_filled", filled, v["decl"], timeout, as_is)
        if not rec["errors"]:
            return {**rec, "filled": True}
    return compile_one(la, project, env, key, v["header"], v["decl"], timeout, as_is)


def run(a) -> None:
    la = lm.load_leanaudit(a.leanaudit.resolve())
    project = a.project.resolve()
    env = lm.compile_cores(la, project, 14, None)
    done = set()
    if a.results.exists():
        done = {(r["id"], r["version"]) for r in map(json.loads, a.results.read_text(encoding="utf-8").splitlines())}
    jobs = []
    for f in a.pairs:
        for p in json.loads(f.read_text(encoding="utf-8")):
            for version in ("old", "new", "cur"):
                if version in p and (p["id"], version) not in done:
                    jobs.append((p, version))
    print(f"{len(jobs)} versions to check", file=sys.stderr)
    with a.results.open("a", encoding="utf-8") as out, ThreadPoolExecutor(a.jobs) as ex:
        futs = {ex.submit(run_version, la, project, env, f"{p['id']}_{v}", p[v], a.timeout): (p, v)
                for p, v in jobs}
        for i, fut in enumerate(as_completed(futs), 1):
            p, v = futs[fut]
            try:
                rec = fut.result()
            except Exception as e:  # one bad file must not end the run
                rec = {"errors": [repr(e)[:300]]}
            hd = p[v]["header"]
            rec.update(id=p["id"], kind=p["kind"], version=v, subject=p["subject"],
                       defs=bare(hd[hd.find("abbrev "):] if "abbrev " in hd else "")
                       + (" " + " ".join(x for x in hd.split("\n") if x.startswith("--") and "abbrev " in hd)))
            out.write(json.dumps(rec, ensure_ascii=False) + "\n")
            out.flush()
            print(f"[{i}/{len(jobs)}] {p['id']} {v} {rec.get('seconds')}s {flags(rec)}", file=sys.stderr)


def flags(r: dict) -> list[str] | None:
    """What the checks say against a statement; None if it did not compile. Hazards (truncating
    subtraction, junk values) are listed apart: they are advice, not a claim that it is wrong."""
    c, a = r.get("check"), r.get("audit")
    if c is None or a is None or not a.get("found", True) or r.get("broken"):
        return None
    if "sorry" in (a.get("statementExplicit") or ""):    # a placeholder from a definition above
        return None
    out = []
    # a counterexample that rests on a `∀ n` checked only for small n is not a claim
    if c.get("counterexample") and "not a proof" not in c.get("method", ""):
        out.append("false (leanmutant)")
    if a.get("refutedBy") or (a.get("witness") or {}).get("conclusionFailsAtWitness"):
        out.append("false (leanaudit)")
    if a.get("vacuousBy"):
        out.append("contradictory hypotheses")
    if a.get("trivialBy"):
        out.append("trivially true")
    if a.get("smuggledConclusion") or a.get("logicRestatement"):
        out.append("assumes the conclusion")
    s = c.get("search") or {}
    if s.get("assignments") and s.get("hypsFalse") == s["assignments"] and s.get("stopped") in ("", "budget"):
        out.append("hypotheses never met")
    return out


def report(files: list[Path]) -> None:
    rs = [json.loads(line) for f in files for line in f.read_text(encoding="utf-8").splitlines()]
    by: dict[str, dict] = {}
    for r in rs:
        by.setdefault(r["id"], {})[r["version"]] = r
    cur = [r for r in rs if r["version"] == "cur"]
    if cur:
        judged = [(r, flags(r)) for r in cur]
        print(f"\n## current miniF2F: {len(cur)} statements, {sum(f is None for _, f in judged)} don't compile")
        for r, f in judged:
            if f:
                print(f"- {r['id']}: {f}. {(r.get('check', {}).get('counterexample') or '')[:150]}")
    for kind in sorted({r["kind"] for r in rs if r["version"] != "cur"}):
        both = []
        total = skipped = same = 0
        for i, v in by.items():
            if len(v) < 2 or v["old"]["kind"] != kind:
                continue
            total += 1
            old, new = v["old"], v["new"]
            fo, fn = flags(old), flags(new)
            if fo is None or fn is None:
                skipped += 1
                continue
            # the statement as Lean reads it, and the answers and definitions it is about
            ident = lambda r: (r["audit"].get("statementExplicit"), r.get("defs"))
            if ident(old) == ident(new):
                same += 1
                continue
            both.append((i, fo, fn, old, new))
        print(f"\n## {kind}: {total} pairs, {skipped} where a version does not compile, "
              f"{same} with the same elaborated statement, {len(both)} compared\n")
        print("| check | flags the old version only | flags both | flags the new version only |")
        print("|---|---|---|---|")
        labels = ["false (leanmutant)", "false (leanaudit)", "contradictory hypotheses", "trivially true",
                  "assumes the conclusion", "hypotheses never met"]
        # a proof or a counterexample that the statement is broken; the rest are only hints
        hard = set(labels[:3])
        for lab in labels + ["refuted or contradictory", "any of these"]:
            has = ((lambda f: bool(f)) if lab == "any of these" else
                   (lambda f: bool(hard & set(f))) if lab == "refuted or contradictory" else (lambda f: lab in f))
            o = sum(has(fo) and not has(fn) for _, fo, fn, _, _ in both)
            b = sum(has(fo) and has(fn) for _, fo, fn, _, _ in both)
            n = sum(has(fn) and not has(fo) for _, fo, fn, _, _ in both)
            print(f"| {lab} | {o} | {b} | {n} |")
        print("\nFlagged:")
        for i, fo, fn, old, new in both:
            if fo or fn:
                ce = old.get("check", {}).get("counterexample") or ""
                print(f"- {i}: old {fo}, new {fn}. {ce[:150]} [{old['subject'][:60]}]")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("pairs")
    p.add_argument("repo")
    p.add_argument("kind", choices=["putnam", "minif2f"])
    p.add_argument("out", type=Path)
    r = sub.add_parser("run")
    r.add_argument("pairs", type=Path, nargs="+")
    r.add_argument("--project", type=Path, required=True)
    r.add_argument("--results", type=Path, required=True)
    r.add_argument("--leanaudit", type=Path, default=HERE.parent.parent / "leanaudit")
    r.add_argument("--jobs", type=int, default=2)
    r.add_argument("--timeout", type=int, default=900)
    c = sub.add_parser("scan")
    c.add_argument("repo")
    c.add_argument("out", type=Path)
    q = sub.add_parser("report")
    q.add_argument("results", type=Path, nargs="+")
    a = ap.parse_args()
    if a.cmd == "pairs":
        pairs(a.repo, a.kind, a.out)
    elif a.cmd == "scan":
        scan(a.repo, a.out)
    elif a.cmd == "run":
        run(a)
    else:
        report(a.results)


if __name__ == "__main__":
    main()
