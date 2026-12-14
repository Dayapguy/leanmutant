import Mathlib

/-! Toy theorems over ℝ with known answers, for the real-number small values (run on a
Mathlib project: `bench/reals.sh`). Expected verdicts are in each docstring. -/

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
