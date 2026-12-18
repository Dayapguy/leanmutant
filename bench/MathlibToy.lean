import Mathlib

/-! Toy theorems that need Mathlib, with known answers: reals, ℕ with real casts,
permutations, finite sets (run on a Mathlib project: `bench/mathlib-toy.sh`). Expected
verdicts are in each docstring. -/

/-- OK. `0 < x ^ 2` is false at `x = 0` (checked by `norm_num`). -/
theorem r_sq_nonneg (x : ℝ) : 0 ≤ x ^ 2 := by positivity

/-- OK, `h` needed: without it `1 ≤ x ^ 2` is false at `x = 0`; with `0 ≤ x` in its place,
at `x = 1/2`. -/
theorem r_needed (x : ℝ) (h : 1 ≤ x) : 1 ≤ x ^ 2 := by nlinarith

/-- OK. `1 * x / (x + 1) ≤ 2` follows from the theorem under `0 ≤ x` (`gcongr`), so it is
skipped rather than reported as REVIEW; `3 * x / (x + 1) ≤ 2` is false at `x = 4`. -/
theorem r_gcongr (x : ℝ) (hx : 0 ≤ x) : 2 * x / (x + 1) ≤ 2 := by
  rw [div_le_iff₀ (by linarith)]; linarith

/-- REVIEW, and `h` not needed (`x ^ 2 + 1 > 0` always). The REVIEW is fair: under `0 < x`,
`0 < x ^ 3 + 1` holds too, so the exponent isn't pinned down. -/
theorem r_unneeded (x : ℝ) (h : 0 < x) : 0 < x ^ 2 + 1 := by positivity

/-- SLACK, two variables: `hab` is needed (without it `a * b ≤ b` fails at `a = 2, b = 1`),
`ha` is not (for `a < 0`, `a * b ≤ 0 ≤ b`). -/
theorem r_two (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ 1) (hb : 0 ≤ b) : a * b ≤ b := by nlinarith

/-- OK, `h` needed: without it `1 ≤ (n : ℝ)` is false at `n = 0` (a natural variable,
a real conclusion: `norm_num` decides it). -/
theorem n_cast (n : ℕ) (h : 1 ≤ n) : (1 : ℝ) ≤ n := by exact_mod_cast h

/-- OK, `h` needed: without it, false at `α = Fin 3`, `σ = finRotate 3`. -/
theorem perm_sq {α : Type} [DecidableEq α] (σ : Equiv.Perm α) (h : σ * σ = 1) (x : α) :
    σ (σ x) = x := by
  rw [← Equiv.Perm.mul_apply, h, Equiv.Perm.one_apply]

/-- OK, `h` needed: without it `0 < s.card - 1` is false at `s = ∅`. -/
theorem card_pred (s : Finset ℕ) (h : 2 ≤ s.card) : 0 < s.card - 1 := by omega

/-- OK. A sum over `Finset.range` with a real cast; stronger versions are false:
`< n ^ 2` at `n = 0`, `≤ n ^ 1` at `n = 4` (`0 + 1 + 2 + 3 = 6`). -/
theorem sum_le_sq (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ≤ (n : ℝ) ^ 2 := by
  have : ∀ i ∈ Finset.range n, (i : ℝ) ≤ n := fun i hi => by
    have := Finset.mem_range.mp hi; exact_mod_cast this.le
  calc ∑ i ∈ Finset.range n, (i : ℝ) ≤ ∑ _i ∈ Finset.range n, (n : ℝ) := Finset.sum_le_sum this
    _ = (n : ℝ) ^ 2 := by simp [sq]

/-- OK, `hA` needed (false at `A = 0` without it). The hypothesis defines the matrix entry
by entry, so `A := fun i j => if i = j then 2 else 1` is built from it and `A.det = 4` is
refuted there. -/
theorem mat_def (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : ∀ i j, A i j = if i = j then 2 else 1) :
    A.det = 3 := by
  rw [Matrix.det_fin_two]; simp only [hA]; decide

/-- REVIEW (`f 1 < f 4` follows too), `hf` needed (false at `f = 0` without it). `StrictMonoOn`
is unfolded to `∀ a ∈ Set.Ici 1, ∀ b ∈ Set.Ici 1, a < b → f a < f b` and checked for
`a, b < 10`. At `f = id` a tactic proves it outright, so `conclusion → False` is refuted by a
proof (before tactic proofs were tried, by a bounded check labelled as not a proof). -/
theorem mono_on (f : ℕ → ℕ) (hf : StrictMonoOn f (Set.Ici 1)) : f 1 < f 3 :=
  hf (by simp) (by simp) (by norm_num)

/-- OK, `h` needed (without it, false at `ρ = 1`). `IsCycle` is not decidable; the search
knows `swap 0 2` and `finRotate 3` are cycles by lemma, so `conclusion → False` is refuted. -/
theorem cycle_ne_one (ρ : Equiv.Perm (Fin 3)) (h : ρ.IsCycle) : ρ ≠ 1 := h.ne_one

/-- OK, `h` needed (without it, false at `m = 2`). `IsRelPrime m 2` is rewritten to
`Nat.Coprime m 2` and decided, so `conclusion → False` is refuted at `m = 1`. -/
theorem rel_prime_two (m : ℕ) (h : IsRelPrime m 2) : m ≠ 2 := by
  rintro rfl; exact absurd (Nat.coprime_iff_isRelPrime.mpr h) (by decide)

/-- OK, `h` needed: without it, false at `x = -2` (`√(-2) = 0 > -1/2`). Changing `x + 1` to
`x + 0` is false at `x = 1`; `norm_num` knows `√1 = 1`, so it settles every mutant here. -/
theorem sqrt_le_half (x : ℝ) (h : 0 ≤ x) : √x ≤ (x + 1) / 2 := by
  nlinarith [Real.sq_sqrt h, Real.sqrt_nonneg x, sq_nonneg (√x - 1)]

/-- SLACK: `ha` follows from the two triangle inequalities. The proof uses `ha` by name, so
the re-run proof fails without it, but `apply tri_pos` with `linarith` for `0 < a` proves
the mutant: `ha` not needed (implied). `hab` and `hca` needed. -/
theorem tri_pos (a b c : ℝ) (ha : 0 < a) (hab : a + b > c) (hca : c + a > b) :
    0 < a ∧ c < a + b ∧ b < c + a :=
  ⟨ha, hab, hca⟩

/-- OK, `h` needed (without it, false at `x = 0`: `0 + 1 < 2`). Changing `2` to `3` is false
at `x = 1` (`1 + √2 ≈ 2.41`). `norm_num` can compare one root with a number but not a sum
of roots, so that mutant is refuted numerically. -/
theorem two_roots (x : ℝ) (h : 1 ≤ x) : 2 ≤ √x + √(x + 1) := by
  have h1 := Real.sqrt_le_sqrt h
  have h2 := Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ x + 1)
  simp at h1 h2
  linarith

/-- REVIEW (`3 ∈ S` follows too: `grind` proves it), `hadd` and `h1` needed. Sets are among
the values (`∅`, `Set.univ`, `{x | 0 < x}`, …). Without `hadd`, false at `S = {1}`; without
`h1`, false at `S = ∅`, where `hadd` holds vacuously. `conclusion → False` is refuted at
`S = Set.univ`. -/
theorem two_mem (S : Set ℚ) (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) (h1 : (1 : ℚ) ∈ S) :
    (2 : ℚ) ∈ S := by
  have := hadd 1 h1 1 h1
  norm_num at this
  exact this

/-- OK, `h` needed (without it, false at `a = 0`). `1 ≤ a` → `1 = a` is false at `a = 2`,
where `h` holds with the witness `x = 1`, found by trying small values for `x`. -/
theorem sq_add_one (a : ℝ) (h : ∃ x : ℝ, x ^ 2 + 1 = a) : 1 ≤ a := by
  obtain ⟨x, rfl⟩ := h
  nlinarith [sq_nonneg x]
