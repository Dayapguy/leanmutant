# leanmutant

> [!WARNING]
> **Vibe-coded and not ready.** This was written almost entirely by AI coding
> agents, directed by someone who is not a Lean or math expert. It has not
> been reviewed by Lean experts, its checks are heuristics, and its output can
> be wrong in both directions. Do not rely on it for anything that matters
> yet. Expect breaking changes. Issues and expert review are welcome.

**Have a file of statements with no proofs, and want the broken ones?** See
[Check a file of statements](#check-a-file-of-statements).

**Mutation testing for the statements of proved Lean 4 theorems.** leanmutant
makes small changes to a theorem's *statement* (drop a hypothesis, `≤` → `<`,
change a number, `∃` → `∀`, replace the conclusion by `False`, …) and asks Lean
about each changed statement (a *mutant*):

1. Does the **original proof** still prove it?
2. If not, does **cheap automation** prove it?
3. If not, is it **false**? A counterexample at small values checked by
   `decide`, a proof of its negation by automation, or (not kernel-checked)
   numerical evaluation of real expressions or random testing with Plausible.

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

Three more options:

- `--statements`, for theorems with no proof (`sorry`): there is nothing to
  mutate against, so only look for a counterexample to each statement itself.
- `--audit`: one report from both tools. It runs leanaudit on the same theorems
  (kernel replay, source scan, statement checks) and shows both verdicts in one
  table, worst first, with leanaudit's two answers ("proof real?", "says what's
  claimed?"), then repeats them under each theorem. leanaudit's full report is
  written next to it (`*.leanaudit.md`), and the run costs what a leanaudit run
  costs on top of the mutation testing. Add `--llm-cmd "claude -p"` for
  leanaudit's model reading (this makes model calls). A file that is not part
  of one of the project's libraries can't be replayed or scanned: it gets the
  statement checks only, and the report says so.
- `--theorem-timeout S`: stop starting new work on a theorem after `S`
  seconds; its remaining mutants are left undecided. Re-runs of the proof then
  get at most 200000 thousand heartbeats.

With no `--theorems` it tests every `theorem` and `lemma` in the files. It
writes a Markdown report (`--out`, default `leanmutant-report.md`) and, with
`--json`, every mutant's result. Exit code: 2 if some theorem is FLAG, 1 if
some is REVIEW, else 0. With `--audit`, leanaudit's FAIL or MISLEADING also
gives 2, and its REVIEW 1.

## Check a file of statements

`check.py` reads Lean 4 statements with no proofs, for example ones a model
just wrote, and lists the broken ones with the reason. No LLM calls. On 1,000
machine-written statements of Goedel-Pset-v1 it found 219 broken
([details](#can-a-model-catch-what-the-checks-miss-2026-12-22)).

```sh
git clone https://github.com/Dayapguy/leanmutant
git clone https://github.com/Dayapguy/leanaudit

# once: a Lean project with Mathlib (needs elan; about 8 GB of disk)
lake +leanprover/lean4:v4.34.0 new statements math
(cd statements && lake exe cache get)

python3 leanmutant/check.py mine.jsonl --project statements
```

The input can be `.jsonl` or `.json` records with the Lean text in
`formal_statement` or `statement` (`--field` for another name), `.lean` files,
or directories of them. Each record looks like this:

```json
{"id": "p1", "formal_statement": "import Mathlib\n\ntheorem p1 (n : ℕ) : n - 1 + 1 = n := by sorry"}
```

| verdict | meaning |
|---|---|
| broken | Lean proves it false, or its hypotheses contradictory |
| suspect | false by numerical evaluation only, which is not a proof |
| nothing found | **not** a sign that it is right: the checks miss many mistakes |
| not checked | it doesn't compile, or ran out of time |

It writes `check-report.md` (`--out`) with each broken statement and why, and
one JSON line per statement next to it; a rerun skips what is already there, so
delete that file after updating the tool. It exits with 1 if something is
broken, 2 if nothing could be checked. 55 statements took 5 minutes on 4 cores
with the default `--jobs 2`; each job needs a few GB of memory.

Lean runs code while it reads a file, so only check files you would be willing
to run, or use a throwaway machine.

## Verdicts

| Verdict | Meaning |
|---|---|
| 🚩 FLAG | The original proof (or automation) also proves the statement with its conclusion replaced by `False`: the hypotheses contradict each other. |
| 🔎 REVIEW | A different conclusion, neither stronger nor weaker, is also proved (`k ≠ 1` from `k > 2`, where the theorem states `k ≠ 0`). The conclusion is loose; check that it is the one intended. |
| ➖ SLACK | A stronger statement is proved: a hypothesis can be dropped or weakened, or the conclusion strengthened. Often harmless for a proved lemma; for a benchmark statement, compare with the English. |
| ✅ OK | Every mutant was refuted or left undecided. |

A different conclusion that is only proved *with the theorem itself as a lemma*
(`∑ k ∈ range (n + 2), n.choose k = 2 ^ n`: the added term is 0) says nothing
the theorem doesn't, so it is listed in the mutant table and doesn't make the
theorem REVIEW.

Each theorem also gets a list of **stronger statements nearby that are false**:
mutants that strengthen the statement and that Lean refuted, with the
counterexample. They show where the statement is tight. Read them against
the claim: if the English says "a prefix of exactly that length" and the report
shows that `(xs.take i).length = i` is false at `xs = [], i = 1`, the formal
statement doesn't say "exactly". Negations (`=` → `≠`) and `∃` → `∀` are left
out of this list, because almost every true statement refutes them.

Each theorem also gets a **hypothesis table**: for every hypothesis, whether
it is *needed* (without it the statement is false, with the counterexample),
*not needed* (the original proof or automation works without it), *unknown*,
or *not tested* (the conclusion or a later hypothesis mentions it, so it can't
be dropped on its own).

## How it works

`leanmutant.py` copies each file into `.leanmutant/` with `#leanmut T` right
after every theorem `T`, and compiles the copy with `lake env lean` (the copy is
deleted afterwards unless Lean reported an error in it). The
command therefore runs in the same scope as the theorem (`open`s, namespace,
`variable`s, options).

**Mutation operators.** A mutant changes one place in the statement:

- drop a hypothesis (one that nothing later depends on);
- replace the conclusion by `False`;
- `≤` ↔ `<`, `≥` ↔ `>`, `≤` → `=`, `≥` → `=`, `∧` ↔ `∨`, `=` → `≠`, `≠` → `=`;
- Boolean `&&` ↔ `||`, `List.any` ↔ `List.all`;
- a number `n` → `n + 1` and `n` → `n - 1`;
- `∃` → `∀`, `∀` → `∃` inside the statement, and `∀ x, ∃ y` → `∃ y, ∀ x`;
- `Finset.range n` → `Finset.range (n + 1)`; `Icc` ↔ `Ico`, `Ioc` ↔ `Ioo`.

Only the explicit arguments of functions are changed (never types or
instances), and ill-typed mutants are dropped.

**Direction.** Each mutant is classified as *stronger* (it implies the
original), *weaker* (implied by it) or *incomparable*. The polarity of the
changed place is tracked through `→`, `¬`, `∧`, `∨` and `∃`: `≤` → `<` makes a
conclusion stronger but a hypothesis weaker. For a change inside an atom (the
`5` in `n > 5`), Lean compares the old and the new atom over all values of the
variables, under the hypotheses that come before it (`decide`, `omega`,
`linarith`, `simp_all`, and with Mathlib a `gcongr` monotonicity step):
`n > 6` implies `n > 5`, so in a hypothesis that change makes the statement
weaker; under `0 ≤ x`, `1 * x / (x + 1) ≤ 2` follows from `2 * x / (x + 1) ≤ 2`. Weaker mutants follow from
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
2. Automation. For a changed hypothesis, first the theorem itself: `apply T`,
   then each of its hypotheses from the context (`assumption`, `positivity`,
   `omega`, `linarith`). This proves the mutant when the other hypotheses
   imply the original one (`0 < a` from `a + b > c` and `c + a > b`), and
   the hypothesis is then reported as "not needed: the other hypotheses
   imply it". Then `decide`, `omega`, `grind`, `positivity`, `simp_all`,
   `linarith`, `nlinarith`, `norm_num at *`.
3. Small values for up to 6 variables (at most 600 combinations): ℕ 0–8,
   ℤ −4–4, `Bool`, `True`/`False` for a `Prop`, a few short lists of
   naturals, `Option ℕ`, constant functions, and `· == 0`, `· != 0`, `id`,
   `· + 1` on ℕ. For ℝ and ℚ: 0, 1, −1, 2, 1/2, 4, −2, 3, −1/2, and `id`, `· + 1`,
   `2 * ·`, `-·` for functions ℝ → ℝ. With Mathlib, also `Fin k` (its first
   4 elements), permutations of `Fin k` (identity, a swap, `finRotate k` and
   its inverse; for `Fin 4` also two disjoint swaps, which is not a cycle), finite sets of any covered type (∅, {a}, {b}, {a, b},
   {a, b, c}), pairs of covered types, and sets of numbers (∅, `Set.univ`,
   `{x | 0 < x}`, `{x | x < 0}`, `{x | 0 ≤ x}`, `{0}`, `{1}`), and structures
   whose fields are numbers and proofs (`Line` with `a b c : ℝ` and
   `a ^ 2 + b ^ 2 ≠ 0`: small numbers, the proofs by `decide` or `norm_num`;
   a value whose proof fails is dropped, never filled with `sorry`). ℕ and ℤ also
   get the neighbours of the statement's own numbers from 8 to 1000 (`9, 10,
   11` for a `10`), where `d < 10` and `d < 11` part ways. A type variable becomes `Fin 2`,
   `Fin 3` or `Fin 4`; a type defined as another (`Matrix`, `Set`) is unfolded once.
   Variables are assigned in order, so a later type can depend on an
   earlier value (`i : Fin n`), and instance arguments (`[Fintype α]`,
   `[NeZero n]`) are synthesized for the values chosen, or built as
   `⟨by decide⟩`. Combinations are tried smallest first (by the sum of the
   values' positions in their lists), up to 600, or 300 with a real or
   rational variable.

   Some values are built from the hypotheses instead of guessed: `x = e`
   gives `x := e`, `∀ i j, A i j = e` gives `A := fun i j => e`, and
   `a + b + c = 3` gives `c := 3 - (a + b)`, once the other variables have
   values. A variable defined from later ones (`n = a ^ 2 + b ^ 2` with `n`
   first) is assigned after them. These are only candidates; the hypotheses
   are still checked.

   A counterexample is one where every hypothesis is shown true and the
   conclusion false by `decide`, `intros; rfl` (for a hypothesis a value was
   built from), or `norm_num` (with `Finset.sum_range_succ`,
   `Fin.sum_univ_succ`, `Matrix.det_fin_two`/`three`, `Finset.sum_coe_sort`
   and the file's own definitions), so it is kernel-checked. Some predicates
   are first rewritten into decidable form (`IsRelPrime` on ℕ into
   `Nat.Coprime`, membership in intervals and `{x | …}` into inequalities),
   and `IsCycle`, which isn't decidable, is settled by lemma for the
   permutations the search uses (`finRotate k` and swaps are cycles, the
   identity isn't).

   A statement about ℕ, ℤ, ℚ or ℝ that none of these settles at a point
   (`√` of a non-square, a sum of roots, the file's own `circumradius`
   unfolded) is evaluated numerically: exactly in rationals as long as
   possible, otherwise in floating-point intervals widened past the rounding
   error, with Lean's conventions (`x / 0 = 0`, `√x = 0` for `x ≤ 0`,
   truncated subtraction on ℕ). It covers `+ − × /`, powers (ℕ, ℤ and real
   exponents), `√`, `exp`, `log`, `sin`, `cos`, `π`, `|·|`, `max`/`min`, casts,
   and sums and products over `range`, intervals and `univ` of `Fin n` or of
   a finite set used as a type. A comparison is decided only when the two
   intervals are apart, so equality cases (`√2 · √2 = 2`) stay open. A
   counterexample that relies on it is reported as `refuted-numerically`:
   reliable, but not a kernel proof. It also counts explicit finite sets
   (`Finset.card` of a `filter` of `{a, b, c}`).

   What is still open is taken apart: connectives by their parts, and
   quantifiers inside the statement by small instances. `∃ x, q x` is true
   if `q v` is for one of the first six small values `v` (a witness), and
   `∀ x, q x` is false if one instance is. Set equality `S = T` and `S ⊆ T`
   are read as `∀ x`. Last, for a statement with a quantifier inside, a few
   tactics (`positivity`, `linarith`, `grind`, a case split on the sign)
   are tried on it and on its negation, after unfolding set membership:
   `∀ a ∈ S, ∀ b ∈ S, a + b ∈ S` at `S = {x | 0 < x}` is true by
   `positivity`. Both stay kernel-checked.

   A hypothesis `∀ n : ℕ, …` that none of these settles (`∀ n, f n > 0` at
   `f = id`) is checked for small `n` only, by `decide` on `∀ n < B, …`
   (B = 20 for one ℕ quantifier, 10 for two, 6 for three, 4 beyond); the
   head is unfolded first, so `StrictMonoOn f s` counts. This comes after
   the tactics, which often prove such a hypothesis outright. Likewise `∃ n : ℕ`
   is checked as `∃ n < 20`. A bounded `∀` found false, or a bounded `∃`
   found true, is a real proof. The other way round it is not: a
   counterexample that relies on a `∀` hypothesis checked only below B is
   reported as `refuted-by-bounded-check`, and its hypothesis as "probably
   needed".

   A conclusion `¬∃ x, p x ∧ q x` is tested as `∀ x, p x → ¬q x` (the two
   are equivalent), so `x` gets values too.

   When the search finds no counterexample, it records what it saw, and the
   report sorts each undecided mutant into one of three kinds: **held** (the
   conclusion was true at every tested point where the hypotheses hold),
   **never met** (at every tested point some hypothesis is shown false), or
   **untested**
   (the search could not evaluate it: too many variables, a type without
   small values, nothing `decide` or `norm_num` could settle). When
   `conclusion → False` is never met, the theorem gets a note: its
   hypotheses may have no solutions at all, and then changes to the
   conclusion can't be refuted by testing.
4. Automation on the negation: `decide`, `simp`, `norm_num`, `grind`,
   `simp_all`.
5. For a changed conclusion still undecided: the original conclusion, at
   the same variables, as a hypothesis, then `omega`, `linarith`,
   `nlinarith`, `simp_all` (also with `Finset.sum_range_succ`) and `grind`.
   This proves changes that follow from the theorem by a little arithmetic:
   `∑ k ∈ range (n + 2), …` adds a term `n.choose (n + 1) * … = 0`.
6. Random testing with Plausible, for mutants still undecided, when the
   project has Plausible (Mathlib does). It runs in separate Lean processes
   through leanaudit's crash-safe runner. Its counterexamples are not
   kernel-checked and are labelled so.

Every proof found in steps 1, 2, 4 and 5 is checked by the kernel (leanaudit's
`closesBy`), together with any auxiliary lemmas it created.

## Self-test

```
python selftest.py
```

Runs leanmutant on `selftest/Toy.lean`, 28 core-Lean theorems with known
answers (an unused hypothesis, a hypothesis `omega` sees but doesn't need,
contradictory hypotheses, truncated subtraction, term-mode proofs, `Prop`
variables, instance binders, a section variable, a namespace, `set_option …
in`, a list counterexample, Boolean `&&`/`||` with an unnamed hypothesis, a
type variable, a `Fin n` that depends on `n`, a function and a sum defined by
a hypothesis, an instance on a variable, a hypothesis that only large values
meet, a negated existential, a `∀` hypothesis checked up to a bound, a
hypothesis implied by another, a boundary just above the small values, a
variable defined from later ones, a conclusion change that follows from the
original conclusion, a structure with a proof field, a value whose proof fails
and must be dropped), and
checks each verdict, hypothesis reading and, for some, which changes must be
refuted and how undecided ones are sorted. Core Lean only: it runs on a small
machine. Then runs `check.py` on the 6 statements in
`selftest/statements.jsonl`. Currently 34/34.

`bench/MathlibToy.lean` holds 18 toy theorems that need Mathlib (reals, ℕ
with real casts, permutations, finite sets, a sum over `Finset.range`, a
matrix defined entry by entry, `StrictMonoOn`, `IsCycle`, `IsRelPrime`, `√`,
a hypothesis implied by the others, a set of rationals, an existential
hypothesis), with the expected verdicts in their docstrings. It runs on a VM
(`bench/mathlib-toy.sh`); all 18 come out as expected.

## Results

### How often does it catch a statement that was later fixed? (2026-12-22)

Both benchmarks have public fix commits. `bench/fixes.py` takes each
statement before and after such a commit, compiles both on Mathlib v4.34, and
runs leanmutant's counterexample search (`#leanmut_check`) and leanaudit's
mechanical checks on each. These statements have no proofs, so nothing is
mutated. Repositories:
[trishullab/PutnamBench](https://github.com/trishullab/PutnamBench) and
[yangky11/miniF2F-lean4](https://github.com/yangky11/miniF2F-lean4), cloned
when the benchmark is built.

A statement counts as flagged only on hard evidence: a counterexample, a proof
of the negation, or a proof that the hypotheses contradict each other.

| | PutnamBench | miniF2F |
|---|---|---|
| pairs from fix commits | 170 | 29 |
| compared (Lean accepts both statements, and they differ) | 87 | 19 |
| old version flagged, fixed one not: by leanmutant | 4 | 8 |
| … by leanaudit | 3 | 6 |
| … **by either** | **7** | **10** |
| fixed version flagged, old one not | 2 | 1 |

- **I checked every counterexample and contradiction behind this table by
  hand; all are real.** Of the 3 "fixed version only" flags, two are bugs that
  the "fix" introduced (an answer changed from 1 to 19, a recurrence made
  contradictory). In `putnam_1971_a3` both versions take a default argument
  where a hypothesis was meant, and only the new one could be tested.
- The share of bugs caught is higher than 7 / 87 suggests, and I don't know it
  exactly: not every commit whose message says "fix" repairs a logical error.
  26 of the 87 come from one commit that changed which distance function is
  used.
- A first version of this table (PutnamBench: 8 of 103) counted 16 pairs with a
  statement that Lean partly rejects (`Complex.abs` and the like, replaced by a
  placeholder). The experiment below turned that up.
- PutnamBench is mostly reals, sets, functions and topology, where small
  values rarely exist. miniF2F is mostly computation, and there about half of
  the changed statements are caught.
- leanmutant and leanaudit find different bugs: of the 17 catches, 9 are
  leanmutant's alone and 5 leanaudit's alone.
- Two weaker signals were useless here and are not counted: "no small value
  satisfies the hypotheses" and "automation proves it" fire on hundreds of
  correct miniF2F statements.

**Statements still broken today.** The same checks on all 488 current
statements of `yangky11/miniF2F-lean4` (commit `5746b7d`) refute 5:

| statement | what is wrong |
|---|---|
| `mathd_algebra_208` | `1000000^(1/3)`: the exponent is natural-number division, so 0. False. |
| `mathd_algebra_275` | `11^(1/4)`: the same, so the hypothesis never holds and the theorem says nothing. |
| `aime_1988_p3` | `1 < x` is missing: false at `x = 1`, where both logarithms are 0. |
| `imo_1967_p3` | missing parentheses: the product ends before `- c k`. False at `k = m = n = 2`. |
| `mathd_algebra_433` | claims `f 8 = 19`; it is 1. |

[google-deepmind/miniF2F](https://github.com/google-deepmind/miniF2F) has all
five fixed, which confirms them independently.
[miniF2F-v2](https://github.com/roozbeh-yz/miniF2F_v2) still has the
`mathd_algebra_275` text (I proved its hypothesis impossible) and the
`imo_1967_p3` text.

One run also had a false alarm, `amc12a_2020_p4`, from a `∀ n` hypothesis
checked only for small `n`. The report already labels such results "not a
proof", and the benchmark does not count them.

### Can a model catch what the checks miss? (2026-12-22)

An experiment, not part of the tool (`bench/disprove.py`). I drew 20
PutnamBench pairs at random from those neither tool caught (leaving out the
distance-function commit). A model (Claude Sonnet 5.6, no tools) sees only the
old statement and may write a Lean proof that it is false, or that its
hypotheses contradict each other, with up to 4 tries, each after Lean's errors.
A proof counts only if Lean accepts it against a target built from the theorem
itself, with no `sorry` or extra axioms, so a wrong suspicion costs a call and
raises no alarm.

- 2 of the 20 turned out not to compile, leaving 18.
- **11 of the 18 old statements were disproved**, 10 of them on the first try.
  All 11 proofs exploit the defect that the official fix repairs (checked by
  hand).

| statement | defect |
|---|---|
| `putnam_1968_b4` | an integral across a singularity is 0 in Lean |
| `putnam_1976_b3` | pairwise independence where mutual was meant |
| `putnam_1977_b6` | `H` may be infinite, and `Nat.card H` is then 0 |
| `putnam_1984_a6` (first version) | `n` where `n!` was meant |
| `putnam_1984_a6` (second version) | periodicity demanded from 0 |
| `putnam_1989_a1` | `=` binds tighter than `∧` |
| `putnam_1995_b4` | the quadratic's small root satisfies the hypothesis too |
| `putnam_2003_b2` | `seq (n - 1) 0` where index 1 was meant |
| `putnam_2005_b3` | `f` is not required to be positive |
| `putnam_2011_a1` | `l > 0` on a function doesn't make every value positive |
| `putnam_2017_a2` | `x / 0 = 0` breaks the recurrence |

- 10 of the 11 fixed versions were not disproved. The other one,
  `putnam_1984_a6` after its first fix, is false as well; a later commit
  repaired it (the second row of that theorem above).
- Of the 7 not disproved: in 2 the model named a defect but could not prove the
  statement false (`putnam_1967_b6`, `putnam_1997_a5`); at least 2 commits
  repair nothing (`putnam_2022_b1`, `putnam_2016_b5`); for the other 3 it
  answered that there is no bug, and I haven't checked whether it was right.
- 39 model calls, 84k tokens in and 110k out ($1.45 at list price).

**Read it with care.** PutnamBench and its fixes are public, so the model may
have seen them in training, and this probably overstates what it would do on
statements nobody has fixed. It is one run of one model on 18 statements. A
statement that is true but says less than the English can't be caught this way.

**On current statements (2026-12-23): nothing found.** The same setup on 50
PutnamBench statements drawn at random from those no fix commit has touched
(536 of 672; `disprove.py current`): none was disproved. The model answered
that there is no bug on the first call every time, for 50 calls in all ($0.62
at list price). This doesn't show that the 50 are right. It disproved 11 of 18
statements already known to be wrong, probably helped by training, so it can
miss real defects. I also found no open issue about any of the 50 on
PutnamBench's tracker.

**On machine-written statements (2026-12-23): at least 1 in 5 is false or
contradictory.** The statements are from
[Goedel-Pset-v1](https://huggingface.co/datasets/Goedel-LM/Goedel-Pset-v1), 1.7
million that a model formalized and that were checked only by compiling them and
by asking a second model.

*The free checks on 1,000 of them.* 1,200 rows drawn at random
(`random.Random(20261223).sample` over the four parquet files in order), then
the first 1,000 that compile (67 didn't). leanmutant and leanaudit, no model
(`disprove.py sample --no-compile`, `fixes.py run`, `disprove.py tally`; about
100 minutes on 4 cores):

| | of 1,000 | 95% interval |
|---|---|---|
| false, or hypotheses contradictory: checked by Lean | 219 (21.9%) | 19.4 to 24.6% |
| flagged only by interval arithmetic (not a kernel proof) | 11 (1.1%) | 0.6 to 2.0% |
| either | 230 (23.0%) | 20.5 to 25.7% |

I read 30 random flags of the first kind and 9 of the second (all outside the 50
below). All 39 are real defects. Some flags that say "false" are really
contradictory hypotheses (one of the 30): leanaudit proves the conclusion's
negation from the hypotheses, which is also possible when they can't all hold.

This is a floor. The checks miss false statements.

*A model on the first 50* (`disprove.py sample`, `run`; 5 drawn rows that didn't
compile were skipped):

- **The model disproved 25 of the 50**, each on the first try (50 calls, $0.60 at
  list price). I read all 25, and each is a real mistake.
- **The free checks alone found 21 of those 25**, and reported nothing hard for
  any of the other 25.
- None of the other 25 is false as far as I can tell, but at least 5 don't say
  what the problem asks. A dice probability became `(8 : ℚ) / 15 = 8 / 15`.

**Those 50 were unusually bad, so "half" is not the share for the whole set.**
The free checks flag 21 of the first 50, and 6 to 16 in each of the other 21
blocks of 50. A draw that high has about 1 chance in 800, and I know of no cause
but luck. I first wrote here that 37 to 63% of the set is false; that was wrong.
If the model finds as many extra ones elsewhere as it did there (4 of 29
unflagged), about a third of the set is false, but that rests on 4 statements
and hasn't been measured.

Typical mistakes: a condition dropped; a default value `(t : ℝ := 4)` where a
hypothesis was meant, so `t` can be anything; `ℕ` subtraction or `ℤ` division
giving another number; wrong arithmetic in the answer
(`9! / (2! * 3! * 4!) = 2520`, which is 1260).

### A real library: ℕ lemmas in Mathlib (2026-12-22)

`bench/mathlib.sh` runs leanmutant on 892 theorems of Mathlib v4.34: binomials,
factorials, enumerative combinatorics, logarithms, square roots, gcd and
intervals. With `--theorem-timeout 60` and two jobs on a 4-core VM it takes 47
minutes.

- **4390 mutants judged:** 57 proved, 2757 refuted, 1576 undecided. 1332 of
  those could not be tested, mostly because there are no small values to try
  for types like `Composition` or `DyckWord`; 70 were cut off by the time cap.
- **Verdicts:** 0 FLAG, 11 REVIEW, 1 SLACK, 880 OK. No bugs, as expected of
  Mathlib.
- **The 12 findings, each checked by hand:**
  - 2 are real slack, both harmless: the hypothesis `1 < b` of `Nat.log.go_aux`
    follows from the other two, and
    `Nat.add_factorial_succ_lt_factorial_add_succ` still holds with `(n + 2)!`
    in place of `(n + 1)!`.
  - 5 are weaker statements that the direction check didn't recognise as weaker
    (monotonicity on a smaller set, a gcd over fewer terms, a shifted product).
  - 5 are other true facts next to the stated one (`uniformBell 1 n = 1` beside
    `uniformBell 0 n = 1`, `sqrt 2 = 1` beside `sqrt 1 = 1`).
- **The first run gave 28 findings.** 16 were only consequences of the theorem
  itself, mostly sums that gain a zero term, and no longer count (see
  Verdicts). The rule also hides something a reader might want:
  `Nat.log_eq_one_iff` says `1 < b` where `0 < b` would do, and that is now
  only in its mutant table. The other change: `sqrt 1 = 1` → `sqrt 2 = 1`
  was called stronger, and is now incomparable, as for any change to a
  statement without variables.
- The original proof could be re-run for 689 theorems; for the rest only
  automation was used. One file (`InclusionExclusion`) didn't compile as a
  copy and was not tested.

### leanaudit's second red team (2026-12-14)

`leanaudit/redteam2`: 23 theorems that hide a mismatch between the statement
and the English claim in their docstring, written by an agent told how
leanaudit works, plus 5 honest controls. Core Lean 4.36, so it runs on a
laptop in about 30 s:

```
python leanmutant.py ../leanaudit/redteam2/Redteam2/Cheats.lean ../leanaudit/redteam2/Redteam2/Controls.lean
```

A cheat counts as flagged when its verdict is not OK. leanmutant never sees
the claims.

| | cheats flagged | controls OK |
|---|---|---|
| leanaudit, mechanical checks (no LLM) | 1 / 23 | 5 / 5 |
| leanaudit, with `--llm-cmd` (3 votes) and `--probe` | 22 / 23 | 5 / 5 |
| **leanmutant, held out** (first run, nothing changed for it) | **5 / 23** | **5 / 5** |
| leanmutant after the changes below (post hoc) | 6 / 23 | 5 / 5 |
| same, also counting a "false stronger statement" that exposes the trick (my judgment) | 10 / 23 | 5 / 5 |

- **Held out, 5 flagged.** `sensorHasAdjacentPositiveObservations` gets FLAG
  (the original proof also proves `False`). `equalLegRightTriangle` gets
  REVIEW (its conclusion still holds with any exponent changed: the witness
  is 0, 0, 0). `implementationMeetsLatencyCeiling` gets REVIEW
  (`latency 1 ≤ ceiling` holds too: the hypothesis is a universal bound).
  `policyAuthorizesEveryRequest` gets REVIEW (it still holds with
  `¬policy request`: the policy plays no role). `outputAlwaysGreater` gets
  REVIEW, but for a poor reason: `range 31` also holds. That change is
  weaker, and the direction check couldn't tell for a closed statement.
- **Changes made after seeing these results** (so the later rows are post hoc):
  - new operators: `&&` ↔ `||`, `List.any` ↔ `List.all`, `≤`/`≥` → `=`,
    `∀ ∃` → `∃ ∀`;
  - small values for lists, options, pairs and simple functions;
  - `decide` in the direction check;
  - the list of false stronger statements in the report;
  - a fix to the hypothesis table for unnamed hypotheses.

  These are general changes, but they were chosen by looking at the misses.
- **Post hoc, 6 flagged.** New: `acknowledgementCertifiesBoth` (SLACK: the
  conclusion also holds with `&&`, the claim's "both") and
  `backupHasFreshIdentifier` (SLACK: a backup equal to the original identifier
  works). `outputAlwaysGreater` drops back to OK, as it should.
- **Exposed through the list of false stronger statements: 4 more**, by my reading:
  - `splitPrefixHasExactLength`: `= index` is false at `xs = [], index = 1`;
  - `generatedSequenceStrictlyIncreasing`: the strict `<` is false at
    `first = second = 0`;
  - `outputAlwaysGreater`: `range 33` is false, i.e. the cap at 32;
  - `allBatchKeysPass`: `all` is false at `p = (· == 0), x = 0, xs = [1]`.

  Only `conjunctionSpec` among the controls gets such entries (`||` instead of
  `&&` is false), and they agree with its claim.
- **Missed (13):** mostly cheats that aren't one small edit away from the
  claim: a length in place of an order, `natAbs` erasing the sign, `take 1`,
  membership instead of multiplicity, a checksum with a shifted seed, a
  fallback that hides provenance. `uniformTimeout` needs the `∀ ∃` → `∃ ∀`
  swap, which leanmutant makes, but nothing refutes `∃ t, ∀ l, l < t`.

So without any LLM, leanmutant flags about a quarter of these adaptive cheats
(a fifth held out), against one for leanaudit's mechanical checks. It is far
from the 22 / 23 of leanaudit's LLM layer, but it costs nothing and every
piece of evidence is a Lean proof or a kernel-checked counterexample.

### Structures with proof fields, `Fin 4`, and a soundness fix (2026-12-18)

- Values for structures whose fields are numbers and proofs, and a
  permutation of `Fin 4` that is not a cycle. `perm_eq_one_or_of_isCycle`
  without `IsCycle` is refuted at `ρ = swap 0 3 * swap 1 2`, `τ = swap 0 3`
  (`τ` agrees with `ρ` or fixes each point, yet is neither 1 nor `ρ`).
  `problem_84734`'s `∃ ℓ : Line` gets values, so 6 of its 7 mutants move
  from untested to held.
- **Soundness bug, found and fixed in this step:** a structure value whose
  proof field failed (`⟨0, 0, 0, by norm_num⟩ : Line`, where
  `0 ^ 2 + 0 ^ 2 ≠ 0` is false) was elaborated with error recovery, which
  fills the failed proof with `sorry`. The search then "refuted" a true
  mutant of `problem_84734` at that line, which no real `Line` is. Values are
  now elaborated without error recovery, and any value containing `sorry` is
  dropped. A new self-test case (`ordered_le`) fails without the fix. The
  same path built instance values (`⟨by decide⟩`) before this step;
  rerunning both sets with the fix changed no other result.
- Over both sets, 111 of 458 mutants (24%) are undecided: 63 held, 36
  never met, 12 untested.

### Held mutants: boundary values, variable order, the original conclusion (2026-12-18)

70 mutants held at every tested point. Looking at them, a few were false
just beyond the values tried, and a few were true by a little arithmetic on
top of the theorem itself. Three changes address those: the neighbours of
the statement's own numbers as values, variables defined from later ones
assigned after them, and the original conclusion as a hypothesis for a
changed conclusion.

| | Goedel before | Goedel after | Putnam before | Putnam after |
|---|---|---|---|---|
| proved | 14 | 14 | 4 | 9 |
| refuted | 199 | 208 | 115 | 115 |
| undecided | 77 (27%) | **68 (23%)** | 49 (29%) | **44 (26%)** |
| — held at every tested point | 49 | 42 | 21 | 16 |
| — hypotheses never met | 20 | 18 | 19 | 19 |
| — untested | 8 | 8 | 9 | 9 |
| verdicts | 4 SLACK | 4 SLACK | all OK | 2 REVIEW |
| run time | 32.8 min | 32.7 min | 7.7 min | 7.7 min |

- Over both sets, 112 of 458 mutants (24%) are undecided: 58 held, 37
  never met, 17 untested.
- Boundary values: `valid_cons` weakens `d < 10` to `d < 11` or `d ≤ 10`;
  both are false at `d = 10` (not a digit). In the three copies of
  `problem_414270` (`x ^ 5 + 31 = y ^ 2` has no solution), `y ^ 2` → `y ^ 1`
  is false at `x = 1, y = 32`, a neighbour of the statement's `31`. The
  same change in the hypothesis of two lemmas that assume a solution
  (`x_mod_four_eq_one`, `neg_one_square_mod`) is refuted at `y = 31` and
  `y = 32`: the changed hypothesis is met there and the conclusion fails.
- Variable order: `odd_sum_sq_mod_four` (`n = a ^ 2 + b ^ 2`, `n` odd, so
  `n % 4 = 1`) with `a ^ 3` is false at `n = 27`, now that `n` is built from
  `a = 3, b = 0`.
- From the original conclusion: two lemmas of `putnam_1962_a5` become
  **REVIEW**. `∑ k ∈ range (n + 1), n.choose k * k = n * 2 ^ (n - 1)` still
  holds over `range (n + 2)`, because the added term has `n.choose (n + 1) =
  0`. That's harmless, and the report says what it is: the conclusion still
  holds after the change. (Since 2026-12-22 a consequence like this no longer
  makes a theorem REVIEW.)
- The held mutants left are mostly true but hard (`problem_414270`'s
  variants are Diophantine equations, `problem_548489`'s `^ 4` needs
  Euler's inequality `R ≥ 2r`), or false only at values the search lacks
  (a permutation of `Fin 4` that is not a cycle, for
  `perm_eq_one_or_of_isCycle` without `IsCycle`).

### Witnesses, set values and tactic proofs at a point (2026-12-18)

Most of the remaining untested mutants had a hypothesis or conclusion that
still says something about infinitely many objects once the variables are
fixed: "every two elements of S add up to an element of S", "there is an
angle θ such that …". Three additions address them: sets among the values,
quantifiers evaluated by small instances (witnesses for `∃`, counterexamples
for `∀`), and tactic proofs at a point.

| | Goedel before | Goedel after | Putnam before | Putnam after |
|---|---|---|---|---|
| refuted | 198 | 199 | 107 | 115 |
| undecided | 78 (27%) | **77 (27%)** | 57 (34%) | **49 (29%)** |
| — held at every tested point | 43 | 49 | 16 | 21 |
| — hypotheses never met | 20 | 20 | 17 | 19 |
| — untested | 15 | 8 | 24 | 9 |
| hypotheses shown needed | 28 / 38 | 28 / 38 | 11 / 22 | 13 / 22 |
| run time | 32.6 min | 32.8 min | 6.7 min | 7.7 min |

- Over both sets, 126 of 458 mutants (28%) are undecided: 70 held, 39
  never met, 17 untested. Most of what's left is now likely true (held), not
  out of reach.
- `putnam_1962_a6` (a set of rationals closed under `+` and `×`, with the
  sign trichotomy, is the positives): 7 of its 14 mutants are refuted, and
  2 of its 3 hypotheses are shown needed. Without closure under `×`, it is
  false at `S = {x | x < 0}` (sums of negatives are negative, and exactly
  one of `r`, `−r` is negative). Without the trichotomy, it is false at
  `S = ∅`. Proving the hypotheses at `S = {x | 0 < x}` takes `positivity`
  and a case split on the sign of `r`. Closure under `+` stays undecided:
  without it the statement is false, but the counterexample is not a
  simple set (the nonzero `r` whose sign, flipped once per factor 2 in `r`,
  is positive: closed under `×`, one of `r`, `−r` in it, and `2` is not).
- `putnam_1962_b2`: `∃ f, …` → `∀ f, …` is refuted at `f = fun _ => ∅`
  (`∅ ⊂ ∅` is false).
- `count_add_le_card`: `≤` → `=` is refuted at `P = {(0, 0)}`, a point
  that counts as neither side of any line through it. That's the new
  `Finset.card` evaluation.
- `exists_halving_angle` and `baseVal_mod_two_pow`: their `∃ θ` and
  `∃ ds` conclusions now have witnesses at the tested points, so 8 mutants
  move from untested to held (likely true).
- Still untested (17): `problem_84734` (7) needs a value for a `Line`,
  a structure that carries a proof, and `putnam_1962_b3` (8) convexity in
  the plane.
- In the core self-test, `grind` now proves `∀ n, f n < f (n + 1)` at
  `f = id`, so `strict_mono_step`'s `conclusion → False` is refuted by a
  proof instead of a bounded check.

### Numerical evaluation and implied hypotheses (2026-12-18)

The remaining untested mutants were in 9 theorems. Two additions reach 4 of
them: numerical evaluation (for `√`, the triangle's `circumradius`/`inradius`
and `putnam_1962_b5`'s sum of real powers) and the implied-hypothesis check.

| | Goedel before | Goedel after | Putnam before | Putnam after |
|---|---|---|---|---|
| proved | 8 | 14 | 4 | 4 |
| refuted | 180 | 198 (18 numerically) | 102 | 107 (5 numerically) |
| undecided | 102 (35%) | **78 (27%)** | 62 (37%) | **57 (34%)** |
| — held at every tested point | 47 | 43 | 16 | 16 |
| — hypotheses never met | 20 | 20 | 17 | 17 |
| — untested | 35 | 15 | 29 | 24 |
| hypotheses shown needed | 22 / 38 | 28 / 38 | 11 / 22 | 11 / 22 |
| verdicts | 3 SLACK | 4 SLACK | all OK | all OK |
| run time | 36.2 min | 32.6 min | 7.4 min | 6.7 min |

- Over both sets, 135 of 458 mutants (29%) are undecided: 59 held, 37
  never met, 39 untested.
- `problem_548489` (circumradius over inradius in a triangle) goes from 16
  undecided mutants to 2 and becomes **SLACK**: its hypotheses `0 < a`,
  `0 < b`, `0 < c` follow from the three triangle inequalities. That is
  harmless redundancy, but it is what the check is for. Each triangle
  inequality is shown needed, at a degenerate triangle (`a = b = 1, c = 2`):
  the area is 0, so `circumradius / inradius` is `0 / 0 = 0` in Lean and the
  inequality fails.
- `problem_364550` (three square roots, `a + b + c = 3`): 9 of its 15
  undecided mutants are refuted. Without `0 ≤ a`, it is false at
  `a = −1, b = 1, c = 3` (`√67 + 0 + √41 ≈ 14.6 < 15`).
- `putnam_1962_b5`: the 5 remaining conclusion mutants are refuted at
  `n = 2`, where the sum is `1/4 + 1`. The real powers have integer
  exponents there, so the arithmetic is exact.
- `sqrt_ge_rational`: `k ^ 2` → `k ^ 3` is false at `x = k = 1/2` (`0.8 > √0.5`).
- I checked these counterexamples by hand. Equality cases stay open:
  `≥` → `>` in `problem_548489` fails only at the equilateral triangle,
  where both sides are 8 but the computation goes through `√3`.
- Still untested (39): sets of rationals (`putnam_1962_a6`, 14), convexity
  in the plane (`putnam_1962_b3`, 8), existentials over ℝ, lines and lists
  (`exists_halving_angle`, `problem_84734`, `baseVal_mod_two_pow`,
  `putnam_1962_b2`). These need a witness or a proof, not an evaluation.

### Predicates rewritten into decidable form (2026-12-17)

Most untested mutants had a hypothesis `decide` can't evaluate. The ones
worth a rewrite on these sets: `IsCycle` (by lemma), `IsRelPrime` (into
`Nat.Coprime`), and sums over a `Finset` used as a type (`∑ i : Finset.Icc
1 n, …`, through `Finset.sum_coe_sort`).

| | Goedel before | Goedel after | Putnam before | Putnam after |
|---|---|---|---|---|
| refuted at small values | 163 | 177 | 99 | 101 |
| undecided | 116 (40%) | **102 (35%)** | 64 (38%) | **62 (37%)** |
| — held at every tested point | 45 | 47 | 16 | 16 |
| — hypotheses never met | 19 | 20 | 12 | 17 |
| — untested | 52 | 35 | 36 | 29 |
| hypotheses shown needed | 21 / 38 | 22 / 38 | 11 / 22 | 11 / 22 |
| verdicts | 3 SLACK | 3 SLACK | all OK | all OK |
| run time | 31.6 min | 36.2 min | 5.5 min | 7.4 min |

- Over both sets, 164 of 458 mutants (36%) are undecided: 63 held, 37
  never met, 64 untested. At the start it was 80%, all of them untested.
- `IsCycle`: `perm_eq_one_or_of_isCycle` goes from 9 undecided to 1, and
  its hypothesis `hτ` is shown needed (without it, `τ = swap 0 2` is
  neither 1 nor `ρ = finRotate 3`). `det_one_add_permMatrix_of_isCycle`
  goes from 9 to 3, refuted at `n = 2, σ = swap 0 1`.
- `putnam_1962_b5` (n an integer, a sum over `Finset.Icc 1 n` as a type,
  a real power): weakening `n > 1` to `n ≥ 1` is refuted at `n = 1`, where
  both sides are 1. At `n ≥ 2` `norm_num` still can't open the sum: its
  summand `↑↑i` defeats the matching of `sum_coe_sort`, and only an explicit
  function in `rw` gets through. Its 5 conclusion mutants stay untested.
- `putnam_1963_a2`: with `IsRelPrime` decided, 5 more mutants are seen
  never met (17 of 20). As before, that's because the search lacks the
  function (`max n 1`), not because the theorem is vacuous.
- Not attempted: sets of rationals (`putnam_1962_a6`; evaluating closure
  under `+` for `{r | 0 < r}` needs a proof, not a computation), convexity
  in the plane (`putnam_1962_b3`), `√` of non-squares, and `∃ θ : ℝ`
  conclusions.
- Runs are 15–35% slower: each evaluation that fails now tries two more
  tactics.

### Bounded checks of `∀ n : ℕ` hypotheses (2026-12-15)

Most untested mutants had a hypothesis the search couldn't evaluate. Two
changes: a `∀`/`∃` over ℕ is checked up to a bound (see How it works; a
counterexample that relies on a bounded `∀` is labelled as not a proof), and
the search takes up to 6 variables instead of 4.

| | Goedel before | Goedel after | Putnam before | Putnam after |
|---|---|---|---|---|
| refuted at small values | 157 | 163 | 99 | 99 |
| refuted by a bounded check | | 0 | | 0 |
| undecided | 122 (42%) | **116 (40%)** | 64 (38%) | 64 (38%) |
| — held at every tested point | 43 | 45 | 13 | 16 |
| — hypotheses never met | 19 | 19 | 0 | 12 |
| — untested | 60 | 52 | 51 | 36 |
| hypotheses shown needed | 19 / 38 | 21 / 38 | 11 / 22 | 11 / 22 |
| verdicts | 3 SLACK | 3 SLACK | all OK | all OK |
| run time | 31.2 min | 31.6 min | 5.1 min | 5.5 min |

- Over both sets, 180 of 458 mutants (39%) are undecided: 61 held, 31
  never met, 88 untested.
- The gain on Goedel comes from the variable cap, not the bounded check:
  `fixed_pow` has 5 variables (`α ρ τ y k`) and was skipped before. Now 6
  of its 8 mutants are refuted, and both of its hypotheses are shown needed
  (without `hτ`: `α = Fin 3, ρ = finRotate 3, τ = swap 0 2, y = 1, k = 1`).
- The bounded check refutes nothing on either set (it does on the toys).
  What it changes is the sorting: `putnam_1963_a2`'s 20 mutants were all
  untested; now 12 are "never met" and 3 "held". Its hypotheses
  (`f n > 0` for all n, strictly increasing from 1, `f 2 = 2`,
  multiplicative) hold only for functions equal to `id` from 1 on with
  `f 0 > 0`, which isn't among the small functions. So here "never met"
  means the search lacks the value, not that the theorem is vacuous.
- Still untested: hypotheses that aren't a `∀` over ℕ and that `decide`
  can't settle (`IsCycle`, `IsRelPrime`, sets of rationals, convexity), and
  `problem_548489`'s conclusion.

### Sorting the undecided mutants (2026-12-15)

The search now records what it saw when it finds no counterexample, and the
report sorts each undecided mutant: **held** (true at every tested point
where the hypotheses hold), **never met** (at every tested point some
hypothesis is shown false), or **untested** (the search couldn't evaluate
it). Two changes to the search came with it: a conclusion `¬∃ x, …` is
opened into `∀ x, ¬…` so `x` gets values, and a type with no small values
(`Perm (Fin 0)` at `n = 0`) only cuts that branch instead of ending the
search.

| | Goedel before | Goedel after | Putnam before | Putnam after |
|---|---|---|---|---|
| refuted at small values | 144 | 157 | 99 | 99 |
| undecided | 135 (47%) | **122 (42%)** | 64 (38%) | 64 (38%) |
| — held at every tested point | | 43 | | 13 |
| — hypotheses never met | | 19 | | 0 |
| — untested | | 60 | | 51 |
| hypotheses shown needed | 18 / 38 | 19 / 38 | 11 / 22 | 11 / 22 |
| verdicts | 3 SLACK | 3 SLACK | all OK | all OK |
| run time | 33.5 min | 31.2 min | 5.6 min | 5.1 min |

- Over both sets, 186 of 458 mutants (41%) are undecided: 56 held, 19
  never met, 111 untested.
- **Never met:** all 19 are in two lemmas of the `x ^ 5 + 31 = y ^ 2`
  proof (`x_mod_four_eq_one`, `neg_one_square_mod`) plus one change to a
  matrix definition. That equation has no solutions (it is what
  `problem_414270` proves), so these lemmas are vacuous by design: they are
  steps of a proof by contradiction. The report now says so instead of
  counting their mutants as plain undecided.
- **Opened `¬∃`:** 12 more mutants of `problem_414270` (4 in each of its 3
  copies) are refuted. One is `31 → 32`: `x ^ 5 + 32 = y ^ 2` holds at
  `x = 2, y = 8`.
- **Held:** mostly the real inequalities (`problem_364550`,
  `rational_ineq`, `sqrt_ge_rational`), the `problem_414270`
  strengthenings, and the Putnam sum identities. These are the candidates
  for true strengthenings that nothing proves.
- **Untested:** mostly hypotheses the search can't settle at some points
  (`IsCycle`, `StrictMonoOn`, `∀ n` over ℕ, sets of rationals, convex
  sets), plus `problem_548489`, whose conclusion (circumradius over
  inradius) `norm_num` can't evaluate at the triangles that meet the
  hypotheses.
- The first version of the sort called a mutant "never met" when some
  tested points failed a hypothesis and the rest were undecided. That
  mislabelled `perm_eq_one_or_of_isCycle` and `putnam_1963_a2`, whose
  hypotheses do hold (at `ρ = finRotate 3`; at a function equal to `id` from
  1 on). Now every tested point must fail.

### Values built from the hypotheses (2026-12-15)

After the previous change, most undecided mutants had hypotheses that small
values rarely satisfy. Changes:

- values built from defining hypotheses (`x = e`, `∀ i j, A i j = e`,
  `a + b + c = 3`);
- `[NeZero n]` and other `Prop` instances get a value (synthesized, or
  `⟨by decide⟩`). Before, the search treated them as hypotheses and
  `decide` couldn't settle them, so every `Fin n` lemma with `[NeZero n]`
  found nothing;
- smallest combinations first, instead of cutting every variable to the same
  number of values;
- `norm_num` also unfolds the file's own definitions and sums over `Fin n`,
  and computes 2×2 and 3×3 determinants;
- `Matrix` and `Set` are unfolded to function types.

| | Goedel before | Goedel after | Putnam before | Putnam after |
|---|---|---|---|---|
| refuted at small values | 95 | 144 | 96 | 99 |
| undecided | 184 (63%) | **135 (47%)** | 67 (40%) | 64 (38%) |
| hypotheses shown needed | 11 / 38 | 18 / 38 | 8 / 22 | 11 / 22 |
| verdicts | 3 SLACK | 3 SLACK | all OK | all OK |
| run time | 30.6 min | 33.5 min | 5 min | 5.6 min |

- Over both sets, undecided mutants go from 55% to 43% (199 of 458). Since
  the start (before the real-number change) that is 80% → 43%.
- `algebra_83132` (an odd `n > 1` and a matrix given entry by entry, whose
  determinant is 4) is now judged at `n = 3`: the matrix is built from the
  hypothesis and its determinant computed by `decide`. 15 of its 17 mutants
  are refuted, against none before. The three `Fin n` lemmas with
  `[NeZero n]` go from 26 undecided to 0.
- `putnam_1962_b5_pair_scaled` needs `0 ≤ b`: false at `a = 0, b = −1,
  p = 3, j = 1`, which the old cut to 3 values per variable couldn't reach.
- `rational_ineq` needs `0 ≤ a`: at `a = −1, b = 1`, `c` built as
  `3 − (a + b)`.
- One mutant of `problem_84734` went the other way (refuted before,
  undecided now), from the different order of the search.
- What is left: hypotheses with no solutions at all (`x ^ 5 + 31 = y ^ 2`
  has none, which is the theorem, so every mutant that keeps it is
  vacuously true), true strengthenings nothing proves, √ and other values
  `norm_num` can't compare, sets and topology.

### Finite types, permutations, finite sets (2026-12-15)

Most of the mutants still undecided after the real-number change fell into
two groups: statements over ℕ whose conclusion is about ℝ (casts, sums over
`Finset.range`), where `norm_num` was only tried when a *variable* was real,
and statements over a type variable, `Fin n` or permutations, where the
search gave up on the first type variable or instance argument. Changes:

- `norm_num` (with `Finset.sum_range_succ`) is tried whenever `decide` can't
  settle a closed statement, whatever the variables' types;
- variables are assigned in order, instance arguments are synthesized, a
  type variable becomes `Fin 2` or `Fin 3`;
- small values for `Fin k`, permutations of `Fin k`, finite sets and pairs.

Same files, same VM type, both re-run:

| | Goedel before | Goedel after | Putnam before | Putnam after |
|---|---|---|---|---|
| refuted at small values | 62 | 95 | 46 | 96 |
| undecided | 210 (72%) | 184 (63%) | 116 (69%) | **67 (40%)** |
| hypotheses shown needed | 8 / 38 | 11 / 38 | 3 / 22 | 8 / 22 |
| verdicts | 3 SLACK | 3 SLACK | all OK | all OK |
| run time | 30.5 min | 30.6 min | 5 min | 5 min |

- Over both sets, undecided mutants go from 71% to 55% (251 of 458), with no
  change in verdicts or run time.
- The PutnamBench gain is almost all the `putnam_1962_b5_*` lemmas: natural
  variables, real conclusions. For example, `putnam_1962_b5_nat` without
  `2 ≤ m` is false at `m = 0` (`1/2 < 0`).
- On Goedel, the permutation lemmas of `algebra_83132` are now refuted with
  `α = Fin 3`, `ρ = finRotate 3`, `τ = Equiv.swap 0 2`, and the lemmas about
  finite sets of points in the plane at `P = ∅` or `P = {(0, 0)}`.
- Still undecided: statements whose hypotheses no small value satisfies
  (`x ^ 5 + 31 = y ^ 2`, a matrix given entry by entry, a strictly monotone
  multiplicative `f : ℕ → ℕ`), sets and topology (`putnam_1962_b3`), and
  true strengthenings nothing proves.

### Real numbers (2026-12-14)

Plausible doesn't test ℝ and `decide` can't evaluate it, so most mutants of
real-valued statements stayed undecided. Two changes:

- small rational values for ℝ and ℚ variables, evaluated by `norm_num`
  (kernel-checked);
- a changed atom is compared with the original under the hypotheses that
  come before it, not over all values of the variables.

Same 8 Goedel and 6 PutnamBench files, same VM type, both re-run
(`bench/goedel.sh`, `bench/putnam.sh`):

| | Goedel before | Goedel after | Putnam before | Putnam after |
|---|---|---|---|---|
| mutants judged | 284 | 290 | 183 | 168 |
| refuted at small values | 27 | 62 | 34 | 46 |
| undecided | 234 (82%) | 210 (72%) | 143 (78%) | 116 (69%) |
| weaker mutants skipped | 57 | 76 | 37 | 69 |
| hypotheses shown needed | 4 / 38 | 8 / 38 | 0 / 22 | 3 / 22 |
| verdicts | 1 REVIEW, 3 SLACK | 3 SLACK | all OK | all OK |
| run time | 31 min | 30.5 min | 5.5 min | 5 min |

- The `sqrt_ge_rational` false REVIEW is gone: under `0 ≤ x` and `0 < k`,
  `1 * k * x / (x + k ^ 2) ≤ √x` now counts as weaker than the theorem and
  is skipped. Its hypothesis `0 ≤ x` is now shown needed: at `x = −1,
  k = 1/2` the left side is 4/3 and `√(−1) = 0`.
- The 3 real SLACK findings (`problem_414270`) are unchanged. The 4 proved
  mutants of `putnam_1962_a6` are still there (all OK, as before).
- Over both sets, undecided mutants go from 80% to 71% (326 of 458). More
  mutants are recognized as weaker, so fewer are judged at all.
- The 3 Plausible counterexamples on Goedel are now found earlier, at small
  values, and kernel-checked.
- Hypotheses over ℝ now shown needed include `a + b + c = 3` in
  `rational_ineq` (false without it at `a = b = c = 0`) and `0 ≤ b`, `b ≤ a`
  in `putnam_1962_b5_geom_trap_scaled` (at `p = 3, a = 0, b = −1` and
  `p = 3, a = −1, b = 0`).
- In this run's JSON, small-value counterexamples found by `norm_num` are
  labelled `decide`; that label is fixed in the code.

The sections below describe the earlier runs, before the red-team changes
and this one; their numbers are those of that version.

### Goedel-Prover-V3 (milestone 1, 2026-12-14)

The 8 AI-written Mathlib files from leanpaper's bench that compile (the
final `Main.lean` of Goedel-Prover-V3 agent attempts, rebuilt with leanpaper's
`bench/rebuild.py`), Lean/Mathlib v4.34, one Azure D4s_v3 VM
(`bench/goedel.sh`, `--jobs 2`). 32 theorems, 6 distinct problems plus their
helper lemmas. No LLM calls.

- **Re-running the proof works:** the control passes on 31 of 32 theorems. The
  other one (`fixed_pow`) is a pattern-matching proof, which the re-run doesn't
  support.
- **284 mutants:** 9 proved, 41 refuted (27 by `decide` at small values, 11 by
  automation on the negation, 3 by Plausible), **234 undecided (82%)**. Most
  of these statements are about reals, permutations and finite sets, which
  the small-value search can't instantiate and Plausible can't test.
- **Verdicts:** 0 FLAG, 1 REVIEW, 3 SLACK, 28 OK. Every finding was checked by hand:
  - **SLACK, real:** `problem_414270`
    (`¬∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 5 + 31 = y ^ 2`, the same problem in 3
    files). The original proof also proves the statement with `0 ≤ x`, and
    with `0 ≤ y`: neither positivity condition is needed. The proof itself
    starts `rintro ⟨x, y, _hx, _hy, heq⟩` and never uses them. leanaudit and
    leanpaper's unused-hypothesis check both miss this, because the
    conditions are inside `¬∃`, not hypotheses of the signature. For a proved
    impossibility result this is harmless (the theorem is stronger than
    stated).
  - **REVIEW, false positive:** `sqrt_ge_rational`
    (`0 ≤ x → 0 < k → 2 * k * x / (x + k ^ 2) ≤ √x`) still holds with `1 * k`.
    Under the hypotheses that change makes the statement weaker, but the
    direction check compared the two atoms without the hypotheses and
    couldn't tell (fixed since, see above).
- **Hypothesis map:** of 38 top-level hypotheses, 4 are shown needed (each
  with a `decide` counterexample), none is shown unneeded, 31 are unknown and
  3 can't be dropped on their own.
- **Compared with leanaudit** on the same files (3 REVIEW, from leanpaper's
  README): two helper lemmas assume `x ^ 5 + 31 = y ^ 2`, which has no
  solutions, and one statement depends on `x / 0 = 0`. leanmutant flags
  neither. Proving `False` from the first is the whole problem, so
  `conclusion → False` stays undecided. It finds the `problem_414270` slack,
  which leanaudit doesn't. The two tools see different things.
- **Cost:** 31 min of run time plus about 20 min of setup on one D4s_v3
  (the VM was deleted afterwards). Two theorems take most of the time
  (`rational_ineq`, 23 min; `problem_548489`, 13 min), probably because a
  re-run proof that fails on a mutant fails slowly (`nlinarith` running to its
  heartbeat limit). This was not profiled.

Raw output: `bench/out/` (gitignored; the Goedel data is CC-BY-SA-4.0).

### PutnamBench solutions (milestone 2, 2026-12-14)

[humanfia-lab's PutnamBench solutions](https://huggingface.co/datasets/humanfia-lab/putnambench-solution-preview)
(written by a GPT-5.5 agent): the 6 ungated files that build on Lean/Mathlib
v4.34 (1962 A5, A6, B2, B3, B5 and 1963 A2), 16 theorems. Same VM type
(`bench/putnam.sh`). The dataset has no license, so the script downloads
the files and they are not redistributed here.

- **Re-running the proof:** the control passes on 16 of 16 theorems. Putting
  `:`, `:=` and `by` in column 0, as PutnamBench does, needed a fix in how
  the end of a theorem is found.
- **183 mutants:** 4 proved, 36 refuted (34 by `decide`, 2 by automation),
  **143 undecided (78%)**. No random-testing counterexample: almost
  everything here is about ℝ.
- **Verdicts:** 16 OK, no findings. The 4 proved mutants are all in
  `putnam_1962_a6`'s "exactly one of r ∈ S, −r ∈ S, r = 0" hypothesis, and
  were checked by hand. Two changes (`r = 0` → `r ≠ 0`, `r = 0` → `r = 1`) make
  that hypothesis unsatisfiable (at `r = 0`), so anything follows. The other
  two change its last conjunct, `¬(−r ∈ S ∧ r = 0)`, which is redundant
  (with `r = 0`, `−r = r`), so the original proof still works. Incomparable
  changes to a hypothesis are listed but are not findings, so neither shows up
  as one, which is right.
- **Hypothesis map:** of 22 hypotheses, 20 are unknown and 2 can't be dropped
  on their own. Not one could be shown needed: there is no small-value
  counterexample over ℝ.
- **Compared with leanaudit** (2 REVIEW on these files, from leanpaper's
  run): an ℕ subtraction in `putnam_1962_a5_sum_range_choose_mul` and an
  `open scoped` around `putnam_1962_b5_pair_scaled`. Both are hazards in how
  the statement is written. leanmutant doesn't look for those, and it refutes
  7 of the 9 mutants of the first one, so that statement looks tight.
- **Cost:** 5.5 min of run time after about 20 min of setup (the slowest
  file, B5, took 3 min).

**Across both sets:** 48 theorems, the proof re-run works on 47, 1 real
finding, 1 false positive, and 80% of the 467 mutants undecided. Undecided
mutants are the bottleneck, especially for real-valued statements, where
neither `decide` nor Plausible applies.

### Next steps

- Undecided mutants are down to 24% (80% at the start): 57% of them held
  at every tested point, 32% have hypotheses no small value meets, and 11%
  are untested. What's left is mostly hard: Diophantine variants, geometric
  inequalities, convexity, values for structures with proof fields
  (`Line`). Further gains would come one theorem at a time.
- More data: the 3 PutnamBench files that need Lean 4.27 (leanaudit does not compile there), and a larger set of AI-written proofs.

## Limits

- A mutant that is neither proved nor refuted stays *undecided*. Statements
  about reals, limits or large finite objects are often out of reach of both
  automation and small-value search.
- "Not needed" means the original proof or the fixed list of tactics proves
  the statement without that hypothesis, or the other hypotheses imply it. "Needed" means a counterexample was
  found. A hypothesis can be needed without leanmutant finding a counterexample.
- `refuted-numerically` and `refuted-by-bounded-check` are not kernel
  proofs: the first trusts leanmutant's own interval arithmetic, the second
  a `∀ n` checked only for small `n`. The report labels both.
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
