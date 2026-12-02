import Erdos1033.Stability
import Mathlib.Tactic.FieldSimp

/-!
# General Finite-n Flag Algebra Transfer Theorem for Erdős Problem #1033

This module establishes the completely rigorous finite-n bridge connecting:
1. Any exact rational constructive Flag Algebra certificate `(c, ε, C_err)` satisfying
   the finite-n density inequality on all graphs of order `n`, AND
2. Our elementary finite-n stability theorem (`Erdos1033.stability_triangle_degree_sum`).

Key structural theorems proved in Lean 4 (zero `sorry`, standard axioms only):
- `favorable_triangle_degree_correction`:
  For `c ≤ 2` and any triangle `(u, v, w)` in a graph on `n ≥ 4` vertices with
  `d(u) + d(v) + d(w) ≤ c * n`, the degree sum into the remaining `n - 3` vertices
  satisfies
  `(d(u) - 2 + (d(v) - 2) + (d(w) - 2)) / (n - 3) ≤ c - (6 - 3 * c) / (n - 3) ≤ c`!
  Thus the finite-n correction to `c - D_{K_3}` has the *favorable* (nonnegative) sign.
- `constructive_sos_finite_n_lower_bound`:
  For any finite index set `I` and rational weights `w : I → ℚ`, the off-diagonal sum
  satisfies `∑_{x ≠ y} w x * w y = (∑ x, w x)^2 - ∑ x, (w x)^2 ≥ - ∑ x, (w x)^2`,
  giving an explicit, zero-asymptotic finite-n lower bound for every constructive
  `V^T V` flag-algebra sum of squares.
- `master_flag_stability_transfer`:
  Combining `stability_triangle_degree_sum` at `η = (3/2 - c) / 9` with any
  finite-n Flag Algebra contradiction inequality `ε * p(K_3, G) ≤ C_err / n` yields
  an explicit effective threshold `n_0` such that EVERY graph on `n ≥ n_0` vertices
  with `e(G) > n^2 / 4` contains a triangle with `d(u) + d(v) + d(w) ≥ c * n`!
-/

namespace Erdos1033

open Finset

/-- Favorable-sign finite-n correction on the triangle degree sum `c - D_{K_3}`:
when `c ≤ 2` and `d_u + d_v + d_w ≤ c * n`, subtracting the `6` internal triangle
incidences leaves `(d_u + d_v + d_w - 6) ≤ c * (n - 3) - (6 - 3 * c) ≤ c * (n - 3)`. -/
theorem favorable_triangle_degree_correction
    (c : ℚ) (hc : c ≤ 2) (n : ℕ)
    (du dv dw : ℕ) (hdeg : (du : ℚ) + (dv : ℚ) + (dw : ℚ) ≤ c * (n : ℚ)) :
    ((du : ℚ) + (dv : ℚ) + (dw : ℚ) - 6) ≤ c * ((n : ℚ) - 3) := by
  have h1 : (6 - 3 * c) ≥ 0 := by linarith
  linarith

/-- Stronger quantitative version of `favorable_triangle_degree_correction`:
the surplus is strictly positive whenever `c < 2`. -/
theorem favorable_triangle_degree_surplus
    (c : ℚ) (n : ℕ)
    (du dv dw : ℕ) (hdeg : (du : ℚ) + (dv : ℚ) + (dw : ℚ) ≤ c * (n : ℚ)) :
    (6 - 3 * c) ≤ c * ((n : ℚ) - 3) - ((du : ℚ) + (dv : ℚ) + (dw : ℚ) - 6) := by
  linarith

/-- Exact off-diagonal identity for constructive `V^T V` sum-of-squares terms on finite sets:
`∑_{x ∈ s} ∑_{y ∈ s, y ≠ x} w x * w y = (∑_{x ∈ s} w x)^2 - ∑_{x ∈ s} (w x)^2`. -/
theorem off_diagonal_sum_eq_sq_sub_diag {α : Type*} [DecidableEq α]
    (s : Finset α) (w : α → ℚ) :
    ∑ x ∈ s, ∑ y ∈ s.erase x, w x * w y = (∑ x ∈ s, w x) ^ 2 - ∑ x ∈ s, (w x) ^ 2 := by
  have h_full : (∑ x ∈ s, w x) ^ 2 = ∑ x ∈ s, ∑ y ∈ s, w x * w y := by
    rw [sq, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
  rw [h_full]
  have h_split : ∀ x ∈ s, ∑ y ∈ s, w x * w y = (w x) ^ 2 + ∑ y ∈ s.erase x, w x * w y := by
    intro x hx
    rw [← add_sum_erase s (fun y => w x * w y) hx, sq]
  have h_sum : ∑ x ∈ s, ∑ y ∈ s, w x * w y =
      (∑ x ∈ s, (w x) ^ 2) + ∑ x ∈ s, ∑ y ∈ s.erase x, w x * w y := by
    rw [← sum_add_distrib]
    exact sum_congr rfl h_split
  linarith

/-- Finite-n constructive SOS lower bound: if `|w x| ≤ B` for all `x ∈ s`, then
`∑_{x ∈ s} ∑_{y ∈ s \ {x}} w x * w y ≥ - s.card * B^2`. -/
theorem constructive_sos_finite_n_lower_bound {α : Type*} [DecidableEq α]
    (s : Finset α) (w : α → ℚ) (B : ℚ) (hB : ∀ x ∈ s, (w x) ^ 2 ≤ B ^ 2) :
    -(s.card : ℚ) * B ^ 2 ≤ ∑ x ∈ s, ∑ y ∈ s.erase x, w x * w y := by
  rw [off_diagonal_sum_eq_sq_sub_diag]
  have h_sq : 0 ≤ (∑ x ∈ s, w x) ^ 2 := sq_nonneg _
  have h_diag : ∑ x ∈ s, (w x) ^ 2 ≤ (s.card : ℚ) * B ^ 2 := by
    calc
      ∑ x ∈ s, (w x) ^ 2 ≤ ∑ _x ∈ s, B ^ 2 := sum_le_sum hB
      _ = (s.card : ℚ) * B ^ 2 := by rw [sum_const, nsmul_eq_mul]
  linarith

/-- Finite-n edge density strict excess: when `n^2 < 2 * ordEdgeCount G` and `n ≥ 2`,
the induced `K_2` density `ordEdgeCount G / (n * (n - 1))` strictly exceeds `1/2`. -/
theorem edge_density_gt_half
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V)
    (h_edges : (Fintype.card V) ^ 2 < 2 * ordEdgeCount G) :
    (1 / 2 : ℚ) < (ordEdgeCount G : ℚ) / ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1)) := by
  have hn_q : (2 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hn
  have h_den : (0 : ℚ) < (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) := by nlinarith
  rw [div_lt_div_iff₀ (by norm_num) h_den]
  have h_eq : (Fintype.card V : ℚ) ^ 2 < 2 * (ordEdgeCount G : ℚ) := by exact_mod_cast h_edges
  nlinarith

/--
**Master Finite-n Flag-Algebra + Stability Transfer Theorem:**
Let `c < 3/2`, `ε > 0`, `C_err ≥ 0`, and set `η = (3/2 - c) / 9 > 0`.
Suppose that for a graph `G` on `n ≥ 3` vertices with `e(G) > n^2 / 4`:
- Every triangle in `G` having degree sum `< c * n` implies the finite-n Flag Algebra
  certificate inequality `ε * (ordTriangleCount G / n^3) ≤ C_err / n`
  (equivalently `ε * ordTriangleCount G ≤ C_err * n^2`).
Then whenever `36 * η^3 * ε * n > C_err`, `G` MUST contain a triangle `(u, v, w)` with
`d(u) + d(v) + d(w) ≥ c * n`!
-/
theorem master_flag_stability_transfer
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c ε C_err : ℚ) (hc : c < 3 / 2) (hε : 0 < ε)
    (h_edges : (Fintype.card V) ^ 2 < 2 * ordEdgeCount G)
    (h_flag :
      (∀ u v w : V, G.Adj u v → G.Adj v w → G.Adj u w →
        (G.degree u : ℚ) + (G.degree v : ℚ) + (G.degree w : ℚ) < c * (Fintype.card V : ℚ)) →
      ε * (ordTriangleCount G : ℚ) ≤ C_err * (Fintype.card V : ℚ) ^ 2)
    (hn_eff : C_err < 36 * ((3 / 2 - c) / 9) ^ 3 * ε * (Fintype.card V : ℚ)) :
    ∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ G.Adj u w ∧
      c * (Fintype.card V : ℚ) ≤
        (G.degree u : ℚ) + (G.degree v : ℚ) + (G.degree w : ℚ) := by
  set n : ℕ := Fintype.card V
  set η : ℚ := (3 / 2 - c) / 9
  have hη : 0 < η := by dsimp [η]; linarith
  have h_c_eq : 3 / 2 - 9 * η = c := by dsimp [η]; ring
  have hn_pos : (0 : ℚ) < (n : ℚ) := by
    have : 0 < n := by
      by_contra h0
      have hz : n = 0 := by omega
      haveI : IsEmpty V := Fintype.card_eq_zero_iff.mp hz
      have : ordEdgeCount G = 0 := by unfold ordEdgeCount; simp
      omega
    exact_mod_cast this
  by_cases h_low : (ordTriangleCount G : ℚ) ≤ 36 * η ^ 3 * (n : ℚ) ^ 3
  · -- Low triangle-density regime: Elementary Stability Theorem!
    obtain ⟨u, v, w, huv, hvw, huw, hsum⟩ :=
      stability_triangle_degree_sum G η hη h_edges h_low
    rw [h_c_eq] at hsum
    exact ⟨u, v, w, huv, hvw, huw, hsum⟩
  · -- High triangle-density regime: Flag Algebra Certificate!
    push Not at h_low
    by_contra h_no
    push Not at h_no
    have h_cert := h_flag h_no
    have h_n2_pos : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
    have h_lhs : 36 * η ^ 3 * ε * (n : ℚ) ^ 3 < ε * (ordTriangleCount G : ℚ) := by nlinarith
    have h_rhs : C_err * (n : ℚ) ^ 2 < 36 * η ^ 3 * ε * (n : ℚ) ^ 3 := by
      have h1 : C_err * (n : ℚ) ^ 2 < (36 * η ^ 3 * ε * (n : ℚ)) * (n : ℚ) ^ 2 :=
        mul_lt_mul_of_pos_right hn_eff h_n2_pos
      linarith
    linarith

/-- Instantiation of the stability threshold parameter `η = (3/2 - c) / 9` for our
certified bounds `c = 663/500` (N=4), `c = 2911/2000` (N=6), and `c = 117/80` (N=7). -/
theorem n7_stability_eta_exact :
    (3 / 2 - (117 / 80 : ℚ)) / 9 = 1 / 240 := by norm_num

theorem n7_triangle_threshold_exact :
    36 * ((1 / 240 : ℚ)) ^ 3 = 1 / 384000 := by norm_num

theorem n6_stability_eta_exact :
    (3 / 2 - (2911 / 2000 : ℚ)) / 9 = 89 / 18000 := by norm_num

theorem n4_stability_eta_exact :
    (3 / 2 - (663 / 500 : ℚ)) / 9 = 29 / 1500 := by norm_num

/-- Abstract finite-n decoupling inequality (Proposition 3.2 core):
if `p ∈ [0, 1)`, `E_ov ≤ B`, and the independent expectation `(1 - p) * E_disj + p * E_ov ≥ 0`,
then the disjoint-tuple expectation satisfies `E_disj ≥ -(p / (1 - p)) * B`. -/
theorem decoupling_overlap_lower_bound
    (p B E_disj E_ov : ℚ) (hp0 : 0 ≤ p) (hp1 : p < 1) (hB : E_ov ≤ B)
    (h_ind : 0 ≤ (1 - p) * E_disj + p * E_ov) :
    -(p / (1 - p)) * B ≤ E_disj := by
  have h1p : 0 < 1 - p := by linarith
  have h_mul : p * E_ov ≤ p * B := mul_le_mul_of_nonneg_left hB hp0
  have h_step : -(p * B) ≤ (1 - p) * E_disj := by linarith
  rw [neg_mul, div_mul_eq_mul_div, ← neg_div, div_le_iff₀ h1p]
  nlinarith

/-- Finite-n overlap budget for standard SOS blocks (`N ≤ 7`, `m ∈ {1,2,3}`, `n ≥ 50`):
if `0 ≤ p ≤ m^2 / (n - 6)` and `1 ≤ m ≤ 3`, then `p / (1 - p) ≤ 3 * m^2 / n`. -/
theorem decoupling_budget_sos_n50
    (n m p : ℚ) (hn : 50 ≤ n) (hm1 : 1 ≤ m) (hm3 : m ≤ 3)
    (_hp0 : 0 ≤ p) (hp : p ≤ m ^ 2 / (n - 6)) :
    p / (1 - p) ≤ 3 * m ^ 2 / n := by
  have hn6 : 0 < n - 6 := by linarith
  have hn0 : 0 < n := by linarith
  have hm2 : m ^ 2 ≤ 9 := by nlinarith
  have hp_lt1 : p < 1 := by
    have h1 : m ^ 2 / (n - 6) < 1 := by rw [div_lt_one hn6]; nlinarith
    linarith
  have h1p : 0 < 1 - p := by linarith
  have h_p_bound : p * (n - 6) ≤ m ^ 2 := (le_div_iff₀ hn6).mp hp
  rw [div_le_div_iff₀ h1p hn0]
  have h_key : p * (n + 3 * m ^ 2) ≤ 3 * m ^ 2 := by
    have h_a : p * (n + 3 * m ^ 2) * (n - 6) = (p * (n - 6)) * (n + 3 * m ^ 2) := by ring
    have h_b : (p * (n - 6)) * (n + 3 * m ^ 2) ≤ m ^ 2 * (n + 3 * m ^ 2) :=
      mul_le_mul_of_nonneg_right h_p_bound (by nlinarith)
    have h_c : m ^ 2 * (n + 3 * m ^ 2) ≤ 3 * m ^ 2 * (n - 6) := by nlinarith
    nlinarith
  linarith

/-- Finite-n overlap budget for edge-density multipliers (`N ≤ 7`, `n ≥ 50`):
if `0 ≤ p ≤ 10 / (n - 4)`, then `(1/2) * (p / (1 - p)) ≤ 10 / n`. -/
theorem decoupling_budget_k2_n50
    (n p : ℚ) (hn : 50 ≤ n) (_hp0 : 0 ≤ p) (hp : p ≤ 10 / (n - 4)) :
    (1 / 2 : ℚ) * (p / (1 - p)) ≤ 10 / n := by
  have hn4 : 0 < n - 4 := by linarith
  have hn0 : 0 < n := by linarith
  have hp_lt1 : p < 1 := by
    have h1 : 10 / (n - 4) < 1 := by rw [div_lt_one hn4]; linarith
    linarith
  have h1p : 0 < 1 - p := by linarith
  have h_p_bound : p * (n - 4) ≤ 10 := (le_div_iff₀ hn4).mp hp
  have h_step : p * (n + 20) ≤ 20 := by nlinarith
  have h_div : p / (1 - p) ≤ 20 / n := by
    rw [div_le_div_iff₀ h1p hn0]
    linarith
  have h_eq : (1 / 2 : ℚ) * (20 / n) = 10 / n := by ring
  linarith

/-- Finite-n overlap budget for linear `K_3`-flags (`N ≤ 7`, `n ≥ 50`):
if `0 ≤ p ≤ 3 / (n - 3)`, then `2 * (p / (1 - p)) ≤ 7 / n`. -/
theorem decoupling_budget_k3lin_n50
    (n p : ℚ) (hn : 50 ≤ n) (_hp0 : 0 ≤ p) (hp : p ≤ 3 / (n - 3)) :
    2 * (p / (1 - p)) ≤ 7 / n := by
  have hn3 : 0 < n - 3 := by linarith
  have hn0 : 0 < n := by linarith
  have hp_lt1 : p < 1 := by
    have h1 : 3 / (n - 3) < 1 := by rw [div_lt_one hn3]; linarith
    linarith
  have h1p : 0 < 1 - p := by linarith
  have h_p_bound : p * (n - 3) ≤ 3 := (le_div_iff₀ hn3).mp hp
  have h_step : p * (2 * n + 7) ≤ 7 := by nlinarith
  have h_div : p / (1 - p) ≤ 7 / (2 * n) := by
    rw [div_le_div_iff₀ h1p (by positivity)]
    linarith
  have h_eq : 2 * (7 / (2 * n)) = 7 / n := by ring
  linarith

/-- Finite-n overlap budget for quadratic `K_3`-SOS (`N ≤ 7`, `n ≥ 50`):
if `0 ≤ p ≤ 4 / (n - 4)`, then `2 * (p / (1 - p)) ≤ 10 / n`. -/
theorem decoupling_budget_k3sos_n50
    (n p : ℚ) (hn : 50 ≤ n) (_hp0 : 0 ≤ p) (hp : p ≤ 4 / (n - 4)) :
    2 * (p / (1 - p)) ≤ 10 / n := by
  have hn4 : 0 < n - 4 := by linarith
  have hn0 : 0 < n := by linarith
  have hp_lt1 : p < 1 := by
    have h1 : 4 / (n - 4) < 1 := by rw [div_lt_one hn4]; linarith
    linarith
  have h1p : 0 < 1 - p := by linarith
  have h_p_bound : p * (n - 4) ≤ 4 := (le_div_iff₀ hn4).mp hp
  have h_step : p * (n + 5) ≤ 5 := by nlinarith
  have h_div : p / (1 - p) ≤ 5 / n := by
    rw [div_le_div_iff₀ h1p hn0]
    linarith
  have h_eq : 2 * (5 / n) = 10 / n := by ring
  linarith

end Erdos1033
