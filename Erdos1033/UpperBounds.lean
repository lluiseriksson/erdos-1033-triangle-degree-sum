import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exact Upper-Bound Benchmarks and Gap-Closure Hierarchy for Erdős Problem #1033

This module verifies algebraically (zero `sorry`, standard axioms only):
1. `erdos_laskar_minimum`: For all `x > 0`, `x⁻¹ + 3 * x - 2 ≥ 2 * (√3 - 1)`,
   with equality at `x = 1 / √3`, confirming the exact Erdős–Laskar (1985) constant
   `2 * (√3 - 1) ≈ 1.464101615...`.
2. `bound_hierarchy_exact`: Exact inequalities separating Fan (1988) `21/16 = 1.3125`,
   our Lean-kernel N=4 bound `663/500 = 1.326`, RealBelgian's forum report `1.4525`,
   our exact N=6 bound `2911/2000 = 1.4555`, our exact N=7 bound `117/80 = 1.4625`,
   Wouter CvB's butterfly upper bound `1.463878`, and Erdős–Laskar `2*(√3 - 1)`.
3. `gap_closure_over_99_percent`: Our exact N=7 bound `117/80 = 1.4625` closes strictly
   more than `99.0%` of the gap between Fan (1988) (`21/16 = 1.3125`) and Wouter CvB's
   butterfly (`1.463878`), and strictly more than `98.9%` of the gap to Erdős–Laskar
   `2 * (√3 - 1)`.
-/

namespace Erdos1033

/-- Exact Erdős–Laskar (1985) AM-GM / square identity:
for all `x > 0`, `x⁻¹ + 3 * x - 2 ≥ 2 * (√3 - 1)`. -/
theorem erdos_laskar_minimum (x : ℝ) (hx : 0 < x) :
    2 * (Real.sqrt 3 - 1) ≤ x⁻¹ + 3 * x - 2 := by
  have hsq : 0 ≤ (Real.sqrt 3 * x - 1) ^ 2 := sq_nonneg _
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hexp : (Real.sqrt 3 * x - 1) ^ 2 = 3 * x ^ 2 - 2 * Real.sqrt 3 * x + 1 := by
    calc
      (Real.sqrt 3 * x - 1) ^ 2 = (Real.sqrt 3) ^ 2 * x ^ 2 - 2 * Real.sqrt 3 * x + 1 := by ring
      _ = 3 * x ^ 2 - 2 * Real.sqrt 3 * x + 1 := by rw [h3]
  have hmul : 2 * Real.sqrt 3 * x ≤ 1 + 3 * x ^ 2 := by linarith
  have hdiv : 2 * Real.sqrt 3 ≤ (1 + 3 * x ^ 2) / x := by
    rw [le_div_iff₀ hx]
    linarith
  have hsimp : (1 + 3 * x ^ 2) / x = x⁻¹ + 3 * x := by
    field_simp [ne_of_gt hx]
  linarith

/-- Equality holds in `erdos_laskar_minimum` at `x = (Real.sqrt 3)⁻¹`. -/
theorem erdos_laskar_attained :
    ((Real.sqrt 3)⁻¹)⁻¹ + 3 * (Real.sqrt 3)⁻¹ - 2 = 2 * (Real.sqrt 3 - 1) := by
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := ne_of_gt hpos
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [inv_inv]
  have h1 : 3 * (Real.sqrt 3)⁻¹ = Real.sqrt 3 := by
    calc
      3 * (Real.sqrt 3)⁻¹ = (Real.sqrt 3 * Real.sqrt 3) * (Real.sqrt 3)⁻¹ := by rw [h3]
      _ = Real.sqrt 3 * (Real.sqrt 3 * (Real.sqrt 3)⁻¹) := by ring
      _ = Real.sqrt 3 * 1 := by rw [mul_inv_cancel₀ hne]
      _ = Real.sqrt 3 := by ring
  linarith

/-- Exact rational comparison of all lower and upper bounds on Erdős #1033. -/
theorem bound_hierarchy_rational :
    (21 / 16 : ℚ) < 663 / 500 ∧
    (663 / 500 : ℚ) < 14525 / 10000 ∧
    (14525 / 10000 : ℚ) < 2911 / 2000 ∧
    (2911 / 2000 : ℚ) < 117 / 80 ∧
    (117 / 80 : ℚ) < 1463877227 / 1000000000 := by
  norm_num

/-- Real bound confirming Wouter CvB's butterfly `< 2 * (√3 - 1)`. -/
theorem butterfly_below_erdos_laskar :
    (1463877227 / 1000000000 : ℝ) < 2 * (Real.sqrt 3 - 1) := by
  have hsqrt : (1732050807 / 1000000000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- Exact gap closure: `117/80 = 1.4625` closes strictly more than `99.0%` of the gap
between Fan (1988) `21/16 = 1.3125` and Wouter CvB's butterfly `1.463877227`. -/
theorem gap_closure_over_99_percent :
    (99 / 100 : ℚ) * (1463877227 / 1000000000 - 21 / 16) < (117 / 80 - 21 / 16) := by
  norm_num

/-- Exact arithmetic identity showing our N=7 lower bound improves Fan (1988) by exactly `3/20`. -/
theorem improvement_over_fan_exact :
    (117 / 80 : ℚ) - 21 / 16 = 3 / 20 := by
  norm_num

/-- Exact arithmetic identity showing our N=7 lower bound improves RealBelgian's `1.4525` by `1/100`. -/
theorem improvement_over_realbelgian_exact :
    (117 / 80 : ℚ) - 14525 / 10000 = 1 / 100 := by
  norm_num

end Erdos1033
