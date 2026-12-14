# leanmutant

> [!WARNING]
> **Vibe-coded and not ready.** This was written almost entirely by AI coding
> agents, directed by someone who is not a Lean or math expert. It has not
> been reviewed by Lean experts, its checks are heuristics, and its output can
> be wrong in both directions. Do not rely on it for anything that matters
> yet. Expect breaking changes. Issues and expert review are welcome.

**Mutation testing for the statements of proved Lean 4 theorems.** leanmutant
makes small changes to a theorem's *statement* (drop a hypothesis, `≤` → `<`,
change a number, `∃` → `∀`, replace the conclusion by `False`, …) and asks Lean
about each changed statement (a *mutant*):

1. Does the **original proof** still prove it?
2. If not, does **cheap automation** prove it?
3. If not, is it **false**? A counterexample at small values checked by
   `decide`, a proof of its negation by automation, or (not kernel-checked)
   random testing with Plausible.

That shows which hypotheses a theorem really needs, and whether it says less
than it seems: if the proof also proves `False`, the hypotheses contradict
each other; if it also proves a stronger statement, the theorem has slack.
Everything is decided by Lean. There are no LLM calls.

It is a sibling of [leanaudit](https://github.com/Dayapguy/leanaudit), which
asks the same question ("what does this statement actually say?") with fixed
checks and an LLM reading, and of [leanpaper](https://github.com/Dayapguy/leanpaper),
which turns the proofs into paper proofs.

```
python leanmutant.py FILE.lean [FILE.lean ...] [--theorems A B] [--out report.md] [--json out.json]
```

It needs leanaudit next to it (`--leanaudit DIR`, default `../leanaudit`):
leanmutant's Lean code (`LeanMutant.lean`) is compiled on top of leanaudit's
(`LeanAudit.lean`), whose helpers it uses: the kernel-checked tactic runner,
the small-value search, the Plausible runner and the parallel task pool. Both
are compiled once per toolchain and cached (`~/.cache/leanaudit`,
`~/.cache/leanmutant`). The project is the nearest Lake project above the
first file (`--project DIR`).

With no `--theorems` it tests every `theorem` and `lemma` in the files. It
writes a Markdown report (`--out`, default `leanmutant-report.md`) and, with
`--json`, every mutant's result. Exit code: 2 if some theorem is FLAG, 1 if
some is REVIEW, else 0.

## Verdicts

| Verdict | Meaning |
|---|---|
| 🚩 FLAG | The original proof (or automation) also proves the statement with its conclusion replaced by `False`: the hypotheses contradict each other. |
| 🔎 REVIEW | A different conclusion, neither stronger nor weaker, is also proved (`k ≠ 1` from `k > 2`, where the theorem states `k ≠ 0`). The conclusion is loose; check that it is the one intended. |
| ➖ SLACK | A stronger statement is proved: a hypothesis can be dropped or weakened, or the conclusion strengthened. Often harmless for a proved lemma; for a benchmark statement, compare with the English. |
| ✅ OK | Every mutant was refuted or left undecided. |

Each theorem also gets a **hypothesis table**: for every hypothesis, whether
it is *needed* (without it the statement is false, with the counterexample),
*not needed* (the original proof or automation works without it), *unknown*,
or *not tested* (the conclusion or a later hypothesis mentions it, so it can't
be dropped on its own).

## How it works

`leanmutant.py` copies each file into `.leanmutant/` with `#leanmut T` right
after every theorem `T`, and compiles the copy with `lake env lean`. The
command therefore runs in the same scope as the theorem (`open`s, namespace,
`variable`s, options).

**Mutation operators.** A mutant changes one place in the statement:

- drop a hypothesis (one that nothing later depends on);
- replace the conclusion by `False`;
- `≤` ↔ `<`, `≥` ↔ `>`, `∧` ↔ `∨`, `=` → `≠`, `≠` → `=`;
- a number `n` → `n + 1` and `n` → `n - 1`;
- `∃` → `∀`, and `∀` → `∃` inside the statement;
- `Finset.range n` → `Finset.range (n + 1)`; `Icc` ↔ `Ico`, `Ioc` ↔ `Ioo`.

Only the explicit arguments of functions are changed (never types or
instances), and ill-typed mutants are dropped.

**Direction.** Each mutant is classified as *stronger* (it implies the
original), *weaker* (implied by it) or *incomparable*. The polarity of the
changed place is tracked through `→`, `¬`, `∧`, `∨` and `∃`: `≤` → `<` makes a
conclusion stronger but a hypothesis weaker. For a change inside an atom (the
`5` in `n > 5`), Lean compares the old and the new atom over all values of the
variables (`omega`, `linarith`, `simp_all`): `n > 6` implies `n > 5`, so in a
hypothesis that change makes the statement weaker. Weaker mutants follow from
the theorem itself, so they are skipped; changes that turn out equivalent are
skipped too.

**Which mutants.** Every dropped hypothesis and `conclusion → False`, then up
to 14 others (`--max-mutants`), taking the operators in turn so that numbers,
which are the most common, don't crowd out the rest.

**Judging a mutant**, in order, each with its own heartbeat budget:

1. Re-run the original proof. The declaration is re-read from the source and
   re-parsed; the signature's binders are introduced under their own names
   (section variables and auto-bound implicits first), then the original
   tactic block runs (or the original term is given to `exact`). As a control,
   the same re-run must first prove the unchanged statement; if it doesn't,
   the report says so and this step is skipped for that theorem. The proof
   gets the file's `maxHeartbeats`, or the `set_option maxHeartbeats N in` in
   front of the theorem.
2. Automation: `decide`, `omega`, `grind`, `positivity`, `simp_all`,
   `linarith`, `nlinarith`, `norm_num at *`.
3. Small values: leanaudit's witness search (ℕ/ℤ/Bool variables, up to 3,
   values 0–8 or −4–4), after trying `True`/`False` for each `Prop`
   variable. A counterexample is checked by `decide`, so it is kernel-checked.
4. Automation on the negation: `decide`, `simp`, `norm_num`, `grind`,
   `simp_all`.
5. Random testing with Plausible, for mutants still undecided, when the
   project has Plausible (Mathlib does). It runs in separate Lean processes
   through leanaudit's crash-safe runner. Its counterexamples are not
   kernel-checked and are labelled so.

Every proof found in steps 1, 2 and 4 is checked by the kernel (leanaudit's
`closesBy`), together with any auxiliary lemmas it created.

## Self-test

```
python selftest.py
```

Runs leanmutant on `selftest/Toy.lean`, 12 core-Lean theorems with known
answers (an unused hypothesis, a hypothesis `omega` sees but doesn't need,
contradictory hypotheses, truncated subtraction, term-mode proofs, `Prop`
variables, instance binders, a section variable, a namespace, `set_option …
in`), and checks each verdict and hypothesis reading. Core Lean only: it runs
on a small machine. Currently 12/12.

## Results

See "Goedel-Prover-V3 (milestone 1)" below.

## Limits

- A mutant that is neither proved nor refuted stays *undecided*. Statements
  about reals, limits or large finite objects are often out of reach of both
  automation and small-value search.
- "Not needed" means the original proof or the fixed list of tactics proves
  the statement without that hypothesis. "Needed" means a counterexample was
  found. A hypothesis can be needed without leanmutant finding a counterexample.
- The re-run gives the original proof a goal it was not written for. A proof
  that fails on a mutant only shows that this proof doesn't carry over.
- The proof is re-read from the source. Declarations whose value is not a
  plain `:= proof` (equation-style definitions, `where` clauses) skip the
  re-run, as do proofs whose re-run fails the control.
- The theorem's end is found by the next line that starts in column 0.
  A proof with unindented lines confuses it.
- There is no sandbox yet (leanaudit's `--sandbox` is not wired in): testing a
  project runs its code with your permissions (its lakefile, macros, tactics
  and `initialize` blocks). Use it only on code you trust, or in a throwaway VM.
