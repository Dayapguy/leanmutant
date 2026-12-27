#!/usr/bin/env python3
"""leanmutant: mutation testing for the statements of proved Lean 4 theorems.

For each theorem, make small changes to its statement (drop a hypothesis, `≤` → `<`,
change a number, `∃` → `∀`, the conclusion → `False`, …), then ask Lean whether the
original proof, or cheap automation, still proves the changed statement, and if not
whether it is false (`decide` on small values, automation on its negation, Plausible).

    python leanmutant.py FILE.lean [FILE.lean ...] [--theorems A B] [--out report.md] [--json out.json]

It needs leanaudit next to it (`--leanaudit DIR`, default ../leanaudit): its Lean
helpers are compiled together with `LeanMutant.lean`, and its Python helpers run Lean.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
MUT_CORE = HERE / "LeanMutant.lean"
CACHE = Path(os.environ.get("LEANMUTANT_CACHE", Path.home() / ".cache" / "leanmutant" / "core"))

DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*"
                  r"(?:theorem|lemma)\s+([^\s:({\[]+)")
HB_IN = re.compile(r"set_option\s+maxHeartbeats\s+(\d+)\s+in\s*$")

PROVED = ("proved-by-original-proof", "proved-by-automation")
REFUTED = ("refuted-by-decide", "refuted-by-automation", "refuted-by-random-testing",
           "refuted-by-bounded-check", "refuted-numerically")


def load_leanaudit(path: Path):
    f = path / "leanaudit.py"
    if not f.exists():
        sys.exit(f"error: leanaudit not found at {path} (use --leanaudit DIR)")
    spec = importlib.util.spec_from_file_location("leanaudit", f)
    mod = importlib.util.module_from_spec(spec)
    sys.modules["leanaudit"] = mod
    spec.loader.exec_module(mod)
    return mod


def find_project(f: Path) -> Path:
    for d in [f.parent, *f.parent.parents]:
        if (d / "lakefile.toml").exists() or (d / "lakefile.lean").exists():
            return d
    sys.exit(f"error: no lakefile above {f}")


def compile_cores(la, project: Path, max_other: int, tactic_hb: int | None) -> dict:
    """Compile leanaudit's core (cached by leanaudit) and LeanMutant.lean on top of it; return
    the environment whose LEAN_PATH finds both."""
    core = la.core_source(la.DEFAULT_TRUSTED, tactic_hb)
    d = la.precompiled_core(project, core)
    if d is None:
        sys.exit("error: could not compile leanaudit's Lean core for this toolchain")
    src = MUT_CORE.read_text(encoding="utf-8").replace("/-MAX_OTHER-/14", str(max_other))
    tc = project / "lean-toolchain"
    salt = tc.read_text(encoding="utf-8").strip() if tc.exists() else ""
    md = CACHE / hashlib.sha256(f"{salt}\0{core}\0{src}".encode("utf-8")).hexdigest()[:16]
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(x for x in (env.get("LEAN_PATH"), str(d)) if x)
    if not (md / "LeanMutantCore.olean").exists():
        md.mkdir(parents=True, exist_ok=True)
        (md / "LeanMutantCore.lean").write_text("import Lean\nimport LeanAuditCore\n" + src, encoding="utf-8")
        p = la.run([la.lean_bin(), f"--root={md}", "-o", str(md / "LeanMutantCore.olean"),
                    str(md / "LeanMutantCore.lean")], project, 1800, env)
        if p.returncode != 0:
            (md / "LeanMutantCore.olean").unlink(missing_ok=True)
            sys.exit("error: LeanMutant.lean does not compile:\n" + (p.stdout + p.stderr)[-4000:])
    env["LEAN_PATH"] += os.pathsep + str(md)
    return env


def theorems_in(text: str) -> list[tuple[str, int, int | None]]:
    """(name, 0-based line, heartbeats from a preceding `set_option maxHeartbeats N in`)."""
    lines = text.splitlines()
    out = []
    for i, line in enumerate(lines):
        m = DECL.match(line)
        if not m:
            continue
        # `set_option maxHeartbeats N in`, possibly above the docstring
        hb = None
        for k in range(i - 1, max(-1, i - 30), -1):
            if not lines[k].strip() or DECL.match(lines[k]):
                break
            if h := HB_IN.search(lines[k]):
                hb = int(h.group(1))
                break
        out.append((m.group(1), i, hb))
    return out


# a line that starts a new command (PutnamBench puts `:`, `:=` and `by` in column 0, so
# "the next unindented line" is not enough)
COMMAND_START = re.compile(
    r"^(?:/--|/-!|@\[|#|(?:alias|deprecated_alias|assert_not_exists|library_note|theorem|lemma|def|example|end|namespace|section|open|noncomputable|"
    r"private|protected|instance|abbrev|structure|class|inductive|set_option|variable|universe|"
    r"attribute|macro|macro_rules|syntax|notation|infix|infixl|infixr|prefix|postfix|local|"
    r"scoped|elab|mutual|opaque|axiom|deriving|initialize|irreducible_def|include|omit)\b)")


def with_commands(text: str, cmds: dict[int, str]) -> str:
    """Insert `cmds[i]` after the declaration starting on line `i`: before the next line that
    starts a command in column 0."""
    lines = text.splitlines()
    inserts: dict[int, list[str]] = {}
    for i, cmd in cmds.items():
        j = i + 1
        while j < len(lines) and not COMMAND_START.match(lines[j]):
            j += 1
        # don't swallow the comments and blank lines in front of the next command
        while j > i + 1 and (not lines[j - 1].strip() or lines[j - 1].startswith("--")):
            j -= 1
        inserts.setdefault(j, []).append(cmd)
    out = []
    for j, line in enumerate(lines + [""]):
        for cmd in inserts.get(j, []):
            out += ["", cmd, ""]
        if j < len(lines):
            out.append(line)
    return "\n".join(out) + "\n"


MODULE_LINE = re.compile(r"(\s*(?:/-.*?-/\s*|--[^\n]*\n\s*)*)(module\b[^\n]*\n)", re.S)


def without_module_system(text: str) -> str:
    """A `module` file may only import `module` files, which the cores are not: make the copy an
    ordinary file. Visibility and `meta` markers don't change what a statement says."""
    m = MODULE_LINE.match(text)
    if not m:
        return text
    text = text[:m.start(2)] + "\n" + text[m.end():]
    text = re.sub(r"^(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+(?:all[ \t]+)?", "import ", text, flags=re.M)
    text = re.sub(r"^(?:@\[expose\][ \t]+)?(?:public[ \t]+)?(?:meta[ \t]+)?section\b", "section", text, flags=re.M)
    text = re.sub(r"^((?:@\[[^\]\n]*\][ \t]*)?)public[ \t]+", r"\1", text, flags=re.M)
    return re.sub(r"@\[expose\][ \t]*", "", text)


def with_header(text: str) -> str:
    """Load the cores before the file's own imports."""
    return "import LeanAuditCore\nimport LeanMutantCore\n" + without_module_system(text)


def lean_str(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def run_file(la, project: Path, f: Path, wanted: set[str] | None, env: dict, timeout: int,
             random: bool, verbose: bool, cap: int | None = None,
             check: set[str] | bool = False, audit: bool = False) -> dict:
    """Mutate the file's theorems. The names in `check` (or all of them, with `check=True`) have
    no proof to mutate against: their statements are only searched for counterexamples."""
    text = f.read_text(encoding="utf-8")
    thms = [t for t in theorems_in(text) if wanted is None or t[0] in wanted
            or any(t[0].endswith("." + w) or w.endswith("." + t[0]) for w in wanted)]
    rec = {"file": str(f), "theorems": [], "checks": [], "audits": [], "errors": []}
    if not thms:
        return rec
    work = project / ".leanmutant"
    work.mkdir(exist_ok=True)
    tag = re.sub(r"\W", "_", f.stem)
    copy = work / f"{tag}_mut.lean"
    within = f" within {cap}" if cap else ""
    checked = lambda n: check is True or (bool(check) and any(
        c == n or c.endswith("." + n) for c in check))
    cmds = {i: f"#leanmut_check {n}" if checked(n) else f"#leanmut {n}" + (f" {hb}" if hb else "") + within
            for n, i, hb in thms}
    if audit:   # leanaudit's statement checks, in the same process (its core is already imported)
        cmds = {i: cmds[i] + f"\n\n#leanmut_audit {n}" for n, i, _ in thms}
    copy.write_text(with_header(with_commands(text, cmds)), encoding="utf-8")
    t0 = time.monotonic()
    try:
        p = la.run(la.lean_argv(project, [str(copy.relative_to(project))], env), project, timeout, env)
        out = p.stdout
    except subprocess.TimeoutExpired as e:
        out = e.stdout.decode("utf-8", "replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
        rec["errors"].append(f"timed out after {timeout} s")
    first_line = {}
    for name, i, _ in thms:
        first_line.setdefault(name, i + 1)
    longest = max(map(len, first_line))
    for line in out.splitlines():
        if line.startswith("LEANAUDIT_JSON "):
            a = json.loads(line[len("LEANAUDIT_JSON "):])
            a["theoremName"] = display_name(a["theoremName"])
            # leanaudit's own reading of its result, without its kernel replay and source scan
            # (a `sorry` is only expected, and overlooked, with `--statements`)
            v = la.judge(a, {}, [], None, checked(a["theoremName"]))
            rec["audits"].append({"theorem": a["theoremName"], "level": v.level,
                                  "reasons": v.reasons + v.review, "proof": v.proof,
                                  "claim": la.claim_answer(v, None), "raw": a})
        elif line.startswith("LEANMUT_CHECK "):
            c = json.loads(line[len("LEANMUT_CHECK "):])
            c["theorem"] = display_name(c["theorem"])
            rec["checks"].append(c)
        elif line.startswith("LEANMUT_JSON "):
            t = json.loads(line[len("LEANMUT_JSON "):])
            t["theorem"] = display_name(t["theorem"])
            # Lean reports lines of the copy; give the original file's line
            # An earlier short name wins even over an exact match.
            name = t["theorem"]
            orig = first_line.get(name)
            # Skip prefixes that would leave a suffix longer than any declaration.
            start = max(0, len(name) - longest - 1)
            while (dot := name.find(".", start)) != -1:
                candidate = first_line.get(name[dot + 1:])
                if candidate is not None and (orig is None or candidate < orig):
                    orig = candidate
                start = dot + 1
            if orig is not None:
                t["line"] = orig
            rec["theorems"].append(t)
        elif ": error" in line and len(rec["errors"]) < 20:
            rec["errors"].append(line[:400])
    rec["seconds"] = round(time.monotonic() - t0)
    if not rec["errors"]:   # kept only to debug an error: leanaudit's source scan would read it
        copy.unlink(missing_ok=True)
    if verbose:
        print(f"{f.name}: {len(rec['theorems'])} theorems in {rec['seconds']} s", file=sys.stderr)
    if random:
        random_pass(la, project, f, text, thms, rec, env, timeout)
    return rec


def module_of(la, project: Path, f: Path) -> str | None:
    """The file's module name, if it belongs to one of the project's libraries: only then can
    leanaudit import it, replay it through the kernel and scan it."""
    try:
        mod = ".".join(f.relative_to(project).with_suffix("").parts)
    except ValueError:
        return None
    return mod if any(mod == r or mod.startswith(r + ".") for r in la.lib_roots(project)) else None


def full_audit(la, project: Path, recs: list[dict], mods: dict[str, str], a: argparse.Namespace) -> None:
    """Run leanaudit on the theorems just tested (kernel replay, source scan, statement checks
    and, with `--llm-cmd`, a model's reading) and attach its verdicts to the files' records. It
    runs as a separate command, so only its JSON output is relied on."""
    mine = [r for r in recs if r["file"] in mods]
    owner = {t["theorem"]: r for r in mine for t in r["theorems"] + r["checks"]}
    if not owner:
        return
    md = a.out.resolve().with_suffix(".leanaudit.md")
    # what the libraries' root files import, plus the files under test
    imports = [x for x in la.lib_roots(project) if (project / f"{x}.lean").exists()]
    imports += [mods[r["file"]] for r in mine]
    shutil.rmtree(project / ".leanmutant", ignore_errors=True)   # its copies are not project sources
    with tempfile.TemporaryDirectory() as d:
        out = Path(d) / "audit.json"
        cmd = [sys.executable, str(a.leanaudit.resolve() / "leanaudit.py"), str(project), *owner]
        for m in dict.fromkeys(imports):
            cmd += ["--import", m]
        cmd += ["--json", str(out), "--out", str(md), "--timeout", str(a.timeout)]
        cmd += ["--statements-only"] if a.statements else []
        cmd += ["--llm-cmd", a.llm_cmd] if a.llm_cmd else []
        if a.verbose:
            print(f"leanaudit: {len(owner)} theorem(s) ...", file=sys.stderr)
        p = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", errors="replace")
        if not out.exists():
            why = " ".join((p.stdout + p.stderr).strip().splitlines()[-4:])
            for r in mine:
                r["errors"].append(f"leanaudit did not finish: {why[-600:]}")
            return
        data = json.loads(out.read_text(encoding="utf-8"))
    for rep, v in zip(data["reports"], data["verdicts"]):
        name = display_name(rep["theoremName"])
        if name in owner:
            owner[name]["audits"].append({"theorem": name, "level": v.get("level", "?"),
                                          "reasons": v.get("reasons", []) + v.get("review", []),
                                          "proof": v.get("proof", "—"), "claim": v.get("claim", "—"),
                                          "full": True, "details": md.name})
    mine[0]["projectWide"] = data.get("projectWide", [])


def has_plausible(project: Path) -> bool:
    m = project / "lake-manifest.json"
    return m.exists() and "plausible" in m.read_text(encoding="utf-8").lower()


def random_pass(la, project: Path, f: Path, text: str, thms, rec: dict, env: dict, timeout: int) -> None:
    """Random testing (Plausible, through leanaudit's crash-safe runner) of the mutants that are
    still unknown: they are added as `sorry` theorems `T._mut<id>` in a copy of the file."""
    todo: dict[str, list[int]] = {}
    for t in rec["theorems"]:
        ids = [m["id"] for m in t["mutants"] if m["result"] == "unknown"]
        if ids:
            todo[t["theorem"]] = ids
    if not todo:
        return
    cmds = {}
    for n, i, _ in thms:
        full = next((k for k in todo if k == n or k.endswith("." + n)), None)
        if full:
            cmds[i] = f"#leanmut_declare {n} " + " ".join(map(str, todo[full]))
    prefix = with_header(with_commands(text, cmds))
    names = [f"{k}._mut{i}" for k, ids in todo.items() for i in ids]
    tag = "LeanMutRandom_" + re.sub(r"\W", "_", f.stem)
    res = la.random_pass(project, prefix, names, timeout, tag=tag, env=env)
    # private theorems come back under the random-testing file's private prefix
    res = {display_name(k): v for k, v in res.items()}
    for t in rec["theorems"]:
        for m in t["mutants"]:
            r = res.get(f"{t['theorem']}._mut{m['id']}")
            if m["result"] != "unknown" or r is None:
                continue
            if r == la.CRASHED:
                m["method"] = "random testing crashed or timed out"
            else:
                m.update(result="refuted-by-random-testing", method="plausible (not kernel-checked)",
                         counterexample=r)


# ---------------------------------------------------------------- judging and report

def undecided_kind(m: dict) -> str:
    """Why an undecided mutant is undecided, from what the small-value search saw:
    `held` (true at every tested point where the hypotheses hold), `never met` (at every tested
    point some hypothesis is shown false), or `untested` (the search could not evaluate it, or
    could not settle the hypotheses at some points)."""
    s = m.get("search") or {}
    if s.get("held"):
        return "held"
    if s.get("assignments") and s.get("hypsFalse") == s["assignments"] and s.get("stopped") in ("", "budget"):
        return "never met"
    return "untested"


def undecided_note(m: dict) -> str:
    s = m.get("search") or {}
    k = undecided_kind(m)
    if k == "held":
        return f"held at {s['held']} of {s['assignments']} tested points"
    if k == "never met":
        return f"no tested point satisfies the hypotheses ({s['assignments']} tried)"
    if s.get("stopped") == "budget":
        return "not testable: out of time or budget"
    return f"not testable: {s['stopped']}" if s.get("stopped") else ""


def hyps_never_met(t: dict) -> dict | None:
    """The search stats of `conclusion→False` when no small value satisfies the hypotheses."""
    m = next((m for m in t["mutants"] if m["op"] == "conclusion→False"), None)
    return m.get("search") if m and m["result"] == "unknown" and undecided_kind(m) == "never met" else None


def classify(t: dict) -> dict:
    """Theorem-level reading of the mutants: verdict, findings, hypothesis map."""
    ms = t["mutants"]
    findings = []
    verdict = "OK"
    rank = {"OK": 0, "SLACK": 1, "REVIEW": 2, "FLAG": 3}

    def raise_to(v):
        nonlocal verdict
        if rank[v] > rank[verdict]:
            verdict = v

    # a hypothesis that can be dropped: other changes to it say nothing more
    unneeded = {m["site"] for m in ms if m["op"] == "drop hypothesis" and m["result"] in PROVED}
    for m in ms:
        if m["result"] not in PROVED:
            continue
        if m["op"] != "drop hypothesis" and m["site"] in unneeded:
            continue
        how = "the original proof" if m["result"] == "proved-by-original-proof" else f"`{m['method']}`"
        if m["op"] == "conclusion→False":
            raise_to("FLAG")
            findings.append(("FLAG", f"the hypotheses are contradictory: {how} also proves `False`"))
        elif m["site"] == "conclusion" and m["direction"] == "incomparable":
            # proved with the theorem itself as a lemma: it says nothing the theorem doesn't
            # (a sum that gains a zero term), so it is listed in the table only
            if m.get("method", "").startswith("from the original"):
                continue
            raise_to("REVIEW")
            findings.append(("REVIEW", f"the conclusion still holds after `{m['op']}` (proved by {how}): "
                                       f"`{short(m['statement'])}`"))
        elif m["direction"] == "stronger" and m["op"] != "drop hypothesis":
            raise_to("SLACK")
            findings.append(("SLACK", f"a stronger statement is proved by {how} (`{m['op']}` in {m['site']}): "
                                      f"`{short(m['statement'])}`"))
        elif m["op"] == "drop hypothesis":
            raise_to("SLACK")
            findings.append(("SLACK", f"{m['site'].replace('hyp ', 'hypothesis ')} is not needed: "
                                      f"{how} proves the statement without it"))
        # an incomparable change to a hypothesis that still holds says little about the
        # statement (`#P = 2 * n` → `#P = 1 * n`): listed in the table only
    if verdict == "FLAG":
        # with contradictory hypotheses every other change is proved too
        findings = [f for f in findings if f[0] == "FLAG"]
    hyps = []
    for h in t.get("hypotheses", []):
        drop = next((m for m in ms if m["op"] == "drop hypothesis"
                     and m["site"] == h.get("site", f"hyp {h['name']}")), None)
        hyps.append((h, drop))
    judged = [m for m in ms if m["result"] != "error"]
    return {"verdict": verdict, "findings": findings, "hyps": hyps,
            "judged": len(judged),
            "proved": sum(m["result"] in PROVED for m in judged),
            "refuted": sum(m["result"] in REFUTED for m in judged),
            "unknown": sum(m["result"] == "unknown" for m in judged),
            **{k: sum(m["result"] == "unknown" and undecided_kind(m) == k for m in judged)
               for k in ("held", "never met", "untested")}}


def display_name(n: str) -> str:
    """`_private.«.leanmutant».A15_mut.0.foo` → `foo` (private names carry the copy's module)."""
    m = re.match(r"_private\..*?\.0\.(.+)$", n)
    return m.group(1) if m else n


def short(s: str, n: int = 240) -> str:
    s = " ".join(s.split())
    return s if len(s) <= n else s[:n] + " …"


ICON = {"FLAG": "🚩", "REVIEW": "🔎", "SLACK": "➖", "OK": "✅"}
MEANING = {
    "FLAG": "the hypotheses contradict each other: the theorem proves `False` too",
    "REVIEW": "the conclusion can be changed (not made stronger) and is still proved: check that it says "
              "what it should (junk values, truncated subtraction, a wrong constant)",
    "SLACK": "the theorem proves more than it states: a hypothesis is not needed, or a stronger "
             "conclusion holds. Often harmless; for a benchmark statement, check against the English",
    "OK": "every changed statement was refuted or left undecided",
}


# how bad a verdict of either tool is (0: worst)
RANK = {"FAIL": 0, "MISLEADING": 0, "FLAG": 0, "false": 0, "REVIEW": 1, "SLACK": 2}


def check_line(c: dict) -> str:
    """What `#leanmut_check` found about a statement that has no proof."""
    if c.get("counterexample"):
        return f"**the statement is false** ({c['method']}): {c['counterexample']}"
    k = undecided_kind(c)
    note = undecided_note(c)
    return "no counterexample" + (f" ({note})" if note else " (not testable)" if k == "untested" else "")


def audit_lines(r: dict, theorem: str) -> list[str]:
    a = next((a for a in r.get("audits", []) if a["theorem"] == theorem), None)
    if a is None:
        return []
    out = [("leanaudit" if a.get("full") else "leanaudit's statement checks") + f": **{a['level']}**"
           + ("" if a["reasons"] else " (no red flags)")
           + (f". Proof real? {a['proof']}. Says what's claimed? {a['claim']}." if "proof" in a else "") + "\n"]
    out += [f"- {x}" for x in a["reasons"]]
    return out + [""] if a["reasons"] else out


def tight_evidence(t: dict, limit: int = 6) -> list[str]:
    """Refuted mutants that strengthen the statement: where the
    statement is tight. Each is a fact to hold against the English claim: if the claim says
    "strictly", and `<` is refuted at x = 0, the formal statement does not say "strictly".
    Dropped hypotheses are in the hypothesis table; `conclusion→False` says nothing here."""
    out = []
    for m in t["mutants"]:
        if m["result"] not in REFUTED or m["op"] in ("drop hypothesis", "conclusion→False"):
            continue
        # negations (`=→≠`) and `∃→∀` are refuted for almost every true theorem: no information
        if m["direction"] != "stronger" or m["op"] in ("=→≠", "≠→=", "∃→∀"):
            continue
        if m["result"] == "refuted-by-random-testing":
            why = f"random testing, not kernel-checked: {short(m.get('counterexample') or '', 100)}"
        elif m["result"] == "refuted-by-bounded-check":
            why = f"probably false at {m['counterexample']}: a `∀` hypothesis checked only for small n"
        elif m["result"] == "refuted-numerically":
            why = f"false at {m['counterexample']} (numerical evaluation)"
        elif m.get("counterexample"):
            why = f"false at {m['counterexample']}"
        else:
            why = f"`{m['method']}` proves its negation"
        out.append(f"- `{m['op']}` in {m['site']}: `{short(m['statement'], 160)}` ({why})")
    return out[:limit] + ([f"- … and {len(out) - limit} more"] if len(out) > limit else [])


def hyp_line(h: dict, drop: dict | None) -> str:
    name = f"`{h['name']}`: `{short(h['type'], 120)}`"
    if drop is None:
        return f"| {name} | not tested | the conclusion or a later hypothesis depends on it |"
    r = drop["result"]
    if r in REFUTED:
        ce = f" ({drop['counterexample']})" if drop.get("counterexample") else ""
        if r == "refuted-by-bounded-check":
            return f"| {name} | probably needed | {drop['method']}{ce} |"
        return f"| {name} | **needed** | without it the statement is false: {drop['method']}{ce} |"
    if r == "proved-by-original-proof":
        return f"| {name} | not needed | the original proof works without it |"
    if r == "proved-by-automation" and drop["method"].startswith("implied"):
        return f"| {name} | not needed | the other hypotheses imply it |"
    if r == "proved-by-automation":
        return f"| {name} | not needed | `{drop['method']}` proves the statement without it |"
    return f"| {name} | unknown | neither proved nor refuted without it |"


def summary(recs: list[dict]) -> list[str]:
    """One line per theorem with both tools' verdicts, the worst first."""
    rows = []
    for r in recs:
        level = {a["theorem"]: a for a in r.get("audits", [])}
        both = [(t["theorem"], classify(t)) for t in r["theorems"]]
        items = [(n, c["verdict"], [x for _, x in c["findings"]]) for n, c in both]
        items += [(c["theorem"], "false" if c.get("counterexample") else "none found",
                   [check_line(c)] if c.get("counterexample") else []) for c in r.get("checks", [])]
        for name, mine, findings in items:
            a = level.get(name, {})
            rank = min(RANK.get(a.get("level"), 3), RANK.get(mine, 3))
            why = (a.get("reasons") or findings or [""])[0]
            rows.append((rank, f"| `{name}` | {a.get('level', '—')} | {a.get('proof', '—')} | {a.get('claim', '—')} "
                               f"| {mine} | {short(why, 160).replace('|', '¦')} |"))
    return (["| theorem | leanaudit | proof real? | says what's claimed? | leanmutant | main reason |",
             "|---|---|---|---|---|---|"]
            + [row for _, row in sorted(rows, key=lambda x: x[0])] + [""])


def render(recs: list[dict]) -> str:
    out = ["# leanmutant report", ""]
    allc = [(r, t, classify(t)) for r in recs for t in r["theorems"]]
    counts = {v: sum(c["verdict"] == v for _, _, c in allc) for v in ICON}
    if allc:    # nothing is mutated with `--statements`
        out.append(f"{len(allc)} theorems: " + ", ".join(f"{ICON[v]} {v} {n}" for v, n in counts.items()))
    audits = [a for r in recs for a in r.get("audits", [])]
    if audits:
        full = [a for a in audits if a.get("full")]
        out.append("\nleanaudit: " + ", ".join(
            f"{k} {sum(a['level'] == k for a in audits)}" for k in ("FAIL", "MISLEADING", "REVIEW", "PASS"))
            + (f". Details, with the kernel replay and source scan: `{full[0]['details']}`." if full else "."))
        if len(full) < len(audits):
            out.append(f"\n{len(audits) - len(full)} of these got the statement checks only (no kernel replay "
                       "or source scan): their files are not part of the project's libraries.")
        for w in (w for r in recs for w in r.get("projectWide", [])):
            out.append(f"\nleanaudit, about the whole project ({w['theorems']} theorems): {w['item']}")
    if allc:
        tot = {k: sum(c[k] for _, _, c in allc)
               for k in ("judged", "proved", "refuted", "unknown", "held", "never met", "untested")}
        out.append(f"\n{tot['judged']} mutants judged: {tot['proved']} proved, {tot['refuted']} refuted, "
                   f"{tot['unknown']} undecided. Of these, {tot['held']} held at every tested point, "
                   f"{tot['never met']} have hypotheses no tested point satisfies, and {tot['untested']} "
                   f"could not be tested.\n")
    vac = [t["theorem"] for _, t, _ in allc if hyps_never_met(t)]
    if vac:
        out.append(f"No small values satisfy the hypotheses of {len(vac)} theorem(s): "
                   + ", ".join(f"`{n}`" for n in vac) + ". Changes to their conclusions can't be "
                   "refuted by testing.\n")
    if allc:
        out += [f"- {ICON[v]} **{v}**: {MEANING[v]}." for v in ICON] + [""]
    if audits:
        out += ([] if allc else [""]) + summary(recs)
    for r in recs:
        out.append(f"## {Path(r['file']).name}\n")
        for e in r["errors"]:
            out.append(f"> {e}")
        if r["errors"]:
            out.append("")
        for c in r.get("checks", []):
            out.append(f"### `{c['theorem']}`: {check_line(c)}\n")
            out += audit_lines(r, c["theorem"])
        for t in r["theorems"]:
            c = classify(t)
            out.append(f"### {ICON[c['verdict']]} `{t['theorem']}` (line {t['line']}): {c['verdict']}\n")
            out.append(f"```lean\n{t['statement']}\n```\n")
            if t.get("usesSorry"):
                out.append("**The theorem's own proof uses `sorry`** (or the file has an error there): "
                           "nothing below means much.\n")
            if t["replay"] != "ok":
                out.append(f"Re-running the original proof: {t['replay']}.\n")
            nm = hyps_never_met(t)
            if nm:
                out.append(f"No small values satisfy the hypotheses ({nm['assignments']} tried), and nothing "
                           "proves them contradictory. If they can't hold together, the theorem says "
                           "nothing; either way, changes to the conclusion can't be refuted by testing.\n")
            out += audit_lines(r, t["theorem"])
            for _, text in c["findings"]:
                out.append(f"- {text}")
            if c["findings"]:
                out.append("")
            tight = tight_evidence(t)
            if tight:
                out.append("Stronger statements nearby that are **false** (compare them with what the "
                           "theorem is meant to say):\n")
                out += tight
                out.append("")
            if c["hyps"]:
                out += ["| hypothesis | needed? | evidence |", "|---|---|---|"]
                out += [hyp_line(h, d) for h, d in c["hyps"]]
                out.append("")
            out += ["<details><summary>"
                    f"{len(t['mutants'])} mutants: {c['proved']} proved, {c['refuted']} refuted, "
                    f"{c['unknown']} undecided; skipped: {t['weakerSkipped']} weaker, "
                    f"{t.get('equivalentSkipped', 0)} equivalent, {t['illTyped']} ill-typed)</summary>\n",
                    "| # | change | where | direction | result | how |", "|---|---|---|---|---|---|"]
            for m in t["mutants"]:
                how = m.get("method", "")
                if m.get("counterexample"):
                    how += f" ({short(m['counterexample'], 100)})"
                if m["result"] == "unknown" and not how.startswith("not finished"):
                    how = (how + "; " if how else "") + undecided_note(m)
                out.append(f"| {m['id']} | {m['op']} | {m['site']} | {m['direction']} | {m['result']} | "
                           f"{how.replace('|', '/')} |")
            out.append("\n</details>\n")
    return "\n".join(out) + "\n"


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("files", nargs="*", type=Path)
    ap.add_argument("--render", type=Path, metavar="JSON", help="only re-render a report from a saved --json file")
    ap.add_argument("--theorems", nargs="*", help="only these theorems (default: every theorem and lemma)")
    ap.add_argument("--project", type=Path, help="Lake project (default: the nearest lakefile above the file)")
    ap.add_argument("--leanaudit", type=Path, default=HERE.parent / "leanaudit")
    ap.add_argument("--out", type=Path, default=Path("leanmutant-report.md"))
    ap.add_argument("--json", type=Path)
    ap.add_argument("--jobs", type=int, default=1, help="files run at once (each Lean process also "
                    "judges a theorem's mutants in parallel)")
    ap.add_argument("--timeout", type=int, default=3600, help="seconds per file")
    ap.add_argument("--audit", action="store_true",
                    help="also run leanaudit (kernel replay, source scan, statement checks) and report both "
                         "together; a file outside the project's libraries gets its statement checks only")
    ap.add_argument("--llm-cmd", help="with --audit: leanaudit's model reading (e.g. \"claude -p\"); "
                    "this makes model calls")
    ap.add_argument("--statements", action="store_true",
                    help="for theorems with no proof (`sorry`): only look for counterexamples to the statements")
    ap.add_argument("--theorem-timeout", type=int, metavar="S",
                    help="seconds per theorem: mutants not judged by then are left undecided")
    ap.add_argument("--max-mutants", type=int, default=14,
                    help="mutants per theorem besides dropped hypotheses and conclusion→False")
    ap.add_argument("--tactic-heartbeats", type=int, help="heartbeats (thousands) per automation attempt")
    ap.add_argument("--no-random", action="store_true", help="skip random testing (Plausible)")
    ap.add_argument("-v", "--verbose", action="store_true")
    a = ap.parse_args()
    if a.llm_cmd and not a.audit:
        ap.error("--llm-cmd needs --audit")
    if a.render:
        recs = json.loads(a.render.read_text(encoding="utf-8"))
        for r in recs:
            for t in r["theorems"]:
                t["theorem"] = display_name(t["theorem"])
        a.out.write_text(render(recs), encoding="utf-8")
        print(f"report: {a.out}")
        return
    if not a.files:
        ap.error("no files given")

    la = load_leanaudit(a.leanaudit.resolve())
    files = [f.resolve() for f in a.files]
    project = (a.project or find_project(files[0])).resolve()
    env = compile_cores(la, project, a.max_mutants, a.tactic_heartbeats)
    random = not a.no_random and has_plausible(project)
    wanted = set(a.theorems) if a.theorems else None
    mods = {str(f): m for f in files if a.audit and (m := module_of(la, project, f))}
    with ThreadPoolExecutor(max(1, a.jobs)) as ex:
        recs = list(ex.map(lambda f: run_file(la, project, f, wanted, env, a.timeout, random, a.verbose,
                                              a.theorem_timeout, a.statements,
                                              a.audit and str(f) not in mods), files))
    if mods:
        full_audit(la, project, recs, mods, a)
    a.out.write_text(render(recs), encoding="utf-8")
    if a.json:
        a.json.write_text(json.dumps(recs, ensure_ascii=False, indent=1), encoding="utf-8")
    levels = [x["level"] for r in recs for x in r["audits"]]
    # 2: something is wrong; 1: something to look at
    audit_code = 2 if {"FAIL", "MISLEADING"} & set(levels) else 1 if "REVIEW" in levels else 0
    if a.statements:
        checks = [c for r in recs for c in r["checks"]]
        false = sum(bool(c.get("counterexample")) for c in checks)
        print(f"{len(checks)} statements: {false} false; report: {a.out}")
        sys.exit(max(2 if false else 0, audit_code))
    verdicts = [classify(t)["verdict"] for r in recs for t in r["theorems"]]
    print(f"{len(verdicts)} theorems: " + ", ".join(f"{v} {verdicts.count(v)}" for v in ICON) + f"; report: {a.out}")
    sys.exit(max(2 if "FLAG" in verdicts else 1 if "REVIEW" in verdicts else 0, audit_code))


if __name__ == "__main__":
    main()
