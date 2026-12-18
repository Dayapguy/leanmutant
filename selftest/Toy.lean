/-! Toy theorems with known answers for `selftest.py` (core Lean only, no Mathlib). -/

/-- `h` is never used. -/
theorem unused_hyp (n : Nat) (h : n > 5) : n + 0 = n := by simp

/-- `omega` sees `h` but doesn't need it. -/
theorem used_not_needed (a b : Nat) (h : a ≤ b) : a ≤ a + b := by omega

/-- Tight: `h` is needed and the conclusion can't be strengthened. -/
theorem needed (n : Nat) (h : 0 < n) : 1 ≤ n := by omega

/-- The hypotheses contradict each other. -/
theorem vacuous (n : Nat) (h1 : n < 2) (h2 : n > 5) : n = 100 := by omega

/-- Truncated subtraction: the constant 10 hardly matters. Without `h`, false at `n = 11`,
which the search reaches as a neighbour of the statement's own `10`. -/
theorem truncated (n : Nat) (h : n ≤ 7) : n - 10 = 0 := by omega

/-- Tight, two variables. -/
theorem tight (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega

/-- A term-mode proof. -/
theorem term_mode (p q : Prop) (hp : p) (hq : q) : p := hp

/-- An existential with an explicit witness. -/
theorem exists_square : ∃ n : Nat, n * n = 16 := ⟨4, rfl⟩

/-- Auto-bound and anonymous instance binders. -/
theorem inst_binders {α : Type} [Inhabited α] (x : α) (h : x = x) : (default : α) = default := rfl

section
variable (k : Nat)

/-- A section variable comes before the signature's binders. `k > 1` would do (SLACK); under
`k > 2`, `k ≠ 1` says the same as `k ≠ 0`, so that change is skipped, not reported. -/
theorem with_variable (h : k > 2) : k ≠ 0 := by omega
end

namespace Foo

/-- Inside a namespace, with a term proof that names the hypothesis. -/
theorem in_namespace (n : Nat) (h : n ≠ 0) : 0 < n := Nat.pos_of_ne_zero h

end Foo

set_option maxHeartbeats 400000 in
/-- Behind `set_option … in`. -/
theorem with_option (a : Nat) (h : a = 3) : a * a = 9 := by subst h; rfl

/-- Lists: the stronger `length = i` is false at `xs = [], i = 1`; tight otherwise. -/
theorem take_length_le (xs : List Nat) (i : Nat) : (xs.take i).length ≤ i := by
  rw [List.length_take]; exact Nat.min_le_left _ _

/-- Booleans, with an unnamed hypothesis: the conclusion could be `&&`. -/
theorem bool_and_or (a b : Bool) : (a && b) = true → (a || b) = true := by
  cases a <;> cases b <;> simp

/-- A type variable with an instance: without `h`, `b = a` is false at `α = Fin 2`,
`a = 0`, `b = 1`, so `h` is needed. -/
theorem type_var {α : Type} [DecidableEq α] (a b : α) (h : a = b) : b = a := h.symm

/-- A dependent type: `i : Fin n`. Without `h`, `i.val < n - 1` is false at `n = 1, i = 0`. -/
theorem fin_dep (n : Nat) (i : Fin n) (h : i.val + 1 < n) : i.val < n - 1 := by omega

/-- A function the hypothesis defines: `f := fun n => 3 * n` satisfies `hf`, so
`conclusion → False` is refuted there. -/
theorem fun_def (f : Nat → Nat) (hf : ∀ n, f n = 3 * n) : f 2 = 6 := by rw [hf]

/-- A sum the hypothesis pins down: `c := 100 - (a + b)`, beyond the small values. Without
`ha`, `c ≤ 100` is false at `a = -1, b = 0, c = 101`. -/
theorem sum_def (a b c : Int) (h : a + b + c = 100) (ha : 0 ≤ a) (hb : 0 ≤ b) : c ≤ 100 := by
  omega

/-- An instance argument on a variable: `[NeZero n]` for each small `n`. -/
theorem ne_zero_fin {n : Nat} [NeZero n] (i : Fin n) : i.val < n := i.isLt


/-- The hypothesis holds only beyond the small values and the statement's own numbers ±1
(`x > 2000`; numbers above 1000 get no neighbours): changes to the conclusion that no
automation settles stay undecided, marked "hypotheses never met". -/
theorem beyond_small (x : Nat) (h : 2000 < x) : 1500 < x := by omega

/-- A negated existential: the search tests it as `∀ x, x * x = 4 → ¬x ≠ 2`, so the change
`x ≠ 2` → `x = 2` is refuted at `x = 2`. Changing `4` to `3` or `5` keeps it true (neither is a
square), and the original proof still works: REVIEW. -/
theorem no_other_root : ¬∃ x : Nat, x * x = 4 ∧ x ≠ 2 := by
  intro ⟨x, h1, h2⟩
  have : x < 3 := Nat.lt_of_not_le fun h => by have := Nat.mul_le_mul h h; omega
  have : x ≠ 0 := by intro h0; rw [h0] at h1; exact absurd h1 (by decide)
  have : x ≠ 1 := by intro h0; rw [h0] at h1; exact absurd h1 (by decide)
  omega

/-- A `∀` hypothesis no value defines: it fails for every constant function (a real
counterexample, at `n = 0`) and holds for `id`, which `grind` proves. So
`conclusion → False` is refuted at `f = id` (without `grind`, by a bounded check labelled
as not a proof); without `hf`, `f 0 < f 2` is false at `f = 0`. `f 0 < f 3` also
follows: REVIEW. -/
theorem strict_mono_step (f : Nat → Nat) (hf : ∀ n, f n < f (n + 1)) : f 0 < f 2 :=
  Nat.lt_trans (hf 0) (hf 1)

def sqr (n : Nat) : Nat := n * n

/-- `h2 : 0 < n` follows from `h1 : 2 < n`. The proof uses `h2` by name, so the re-run
proof fails without it; `apply implied_hyp` with `omega` for `0 < n` proves the mutant.
Weakening `h2` to `0 ≤ n` is proved the same way. -/
theorem implied_hyp (n : Nat) (h1 : 2 < n) (h2 : 0 < n) : 0 < sqr n ∧ 2 < n :=
  ⟨Nat.mul_pos h2 h2, h1⟩

/-- `d < 11` instead of `d < 10` is false at `d = 10`, beyond the usual values 0–8: the
search also tries the statement's own numbers ±1. So `h` is needed too (false at `d = 10`
without it). -/
theorem below_ten (d : Nat) (h : d < 10) : d ≤ 9 := by omega

/-- `n` is defined by `h` from `a`, which comes after it, so the search assigns `a` first and
builds `n`. The hypotheses are first met at `a = 3, n = 27`, where `conclusion → False`
is refuted. REVIEW: the proof also works with `2 ≤ a` (`8 ≠ 1`). -/
theorem cube_ne_one (n a : Nat) (h : n = a * a * a) (h2 : 2 < a) : n ≠ 1 := by
  subst h
  intro h1
  have := Nat.mul_le_mul (Nat.mul_le_mul h2 h2) h2
  rw [h1] at this
  exact absurd this (by decide)

def gg (n : Nat) : Nat := n * n + 1

/-- SLACK: `1 ≤ gg n` (and `0 < gg n`) in place of `0 ≤ gg n` follow from the conclusion's
own `0 < gg n`. No tactic sees it alone (`gg` is opaque to them), and the original proof
doesn't carry over, but with the original conclusion as a hypothesis `omega` does. Changing
the first `0` to `1` is false at `n = 0`. -/
theorem gg_pos (n : Nat) : 0 < gg n ∧ 0 ≤ gg n := ⟨Nat.succ_pos _, Nat.zero_le _⟩

structure Pt where
  x : Nat
  y : Nat
  hxy : x ≤ y

/-- A structure with a proof field: values `⟨x, y, by decide⟩` for small `x ≤ y`. Without `h`,
false at `⟨2, 2, _⟩`. -/
theorem pt_le (p : Pt) (h : p.y ≤ 1) : p.x ≤ 1 := Nat.le_trans p.hxy h

structure Ordered where
  a : Nat
  b : Nat
  h : a < b

/-- `o.a < o.b` (`≤ → <`) is true for every `Ordered`, and no tactic here proves it, so it
holds at every tested value. A value whose proof field failed (`⟨0, 0, sorry⟩`) would
"refute" it: such values must be rejected. -/
theorem ordered_le (o : Ordered) : o.a ≤ o.b := Nat.le_of_lt o.h
