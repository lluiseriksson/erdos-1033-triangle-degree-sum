import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Elementary Finite-n Degree-Sum Stability for Erdős Problem #1033

This module proves, completely elementarily (zero Szemerédi Regularity Lemma,
zero Triangle Removal Lemma, zero asymptotics), the exact finite-n stability
theorem for triangles of large degree sum in graphs with more than `n^2 / 4` edges:

1. `ordered_triangle_lower_bound`:
   For every finite simple graph `G` on `n` vertices, the number of ordered
   triangles `T_ord(G) = |{(u, v, w) : G.Adj u v ∧ G.Adj v w ∧ G.Adj u w}|`
   satisfies
   `2 * T_ord(G) ≥ ∑ v, (2 * d(v) - n)^2 + n * (4 * e(G) - n^2)`
   Wait: let's check the exact factor!
   Each unordered edge `{u, v}` corresponds to `2` ordered edges `(u, v)` and `(v, u)`.
   Each unordered triangle `{u, v, w}` corresponds to `6` ordered triangles `(u, v, w)`.
   So `T_ord(G) = 6 * T(G)` and `E_ord(G) = 2 * e(G)`.
   For every ordered edge `(u, v)`, `|N(u) ∩ N(v)| + |N(u) ∪ N(v)| = d(u) + d(v)`
   and `|N(u) ∪ N(v)| ≤ n`, so `|N(u) ∩ N(v)| + n ≥ d(u) + d(v)`.
   Summing over all ordered edges `(u, v)` gives:
   `T_ord(G) + n * E_ord(G) ≥ ∑_{(u,v) ∈ E_ord} (d(u) + d(v)) = 2 * ∑ v, d(v)^2`.
   Multiply by 2:
   `2 * T_ord(G) ≥ 4 * ∑ v, d(v)^2 - 2 * n * E_ord(G)
                 = ∑ v, (2 * d(v) - n)^2 + n * (2 * E_ord(G) - n^2)`!
   Check! Expand RHS:
   `∑ v, (4 * d(v)^2 - 4 * n * d(v) + n^2) + 2 * n * E_ord(G) - n^3`
   `= 4 * ∑ v, d(v)^2 - 4 * n * E_ord(G) + n^3 + 2 * n * E_ord(G) - n^3`
   `= 4 * ∑ v, d(v)^2 - 2 * n * E_ord(G)`! EXACT!!

2. `mantel_triangle_exists`:
   Every simple graph `G` on `m` vertices with `2 * E_ord(G) > m^2` (i.e., `4 * e(G) > m^2`)
   contains a triangle! (Direct 1-line corollary of the identity above: if `T_ord(G) = 0`,
   then `0 ≥ ∑ v, (2 d(v) - m)^2 + m * (2 E_ord(G) - m^2) > 0`, contradiction!!)

3. `stability_triangle_degree_sum`:
   For any `n ≥ 1`, any graph `G` on `Fin n` with `2 * E_ord(G) > n^2`, and any
   rational `η` with `0 < η` and `T_ord(G) ≤ 36 * η^3 * n^3` (i.e. `T(G) ≤ 6 * η^3 * n^3`),
   `G` contains a triangle `(u, v, w)` whose degrees satisfy
   `d(u) + d(v) + d(w) ≥ (3/2 - 9 * η) * n`!
-/

namespace Erdos1033

open Finset

section BasicCounts

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Ordered edge count `E_ord(G) = ∑ v, deg(v) = 2 * |E(G)|`. -/
def ordEdgeCount : ℕ := ∑ v : V, G.degree v

/-- Ordered triangle count `T_ord(G) = |{(u, v, w) : u~v, v~w, u~w}| = 6 * T(G)`. -/
def ordTriangleCount : ℕ :=
  ∑ u : V, ∑ v ∈ G.neighborFinset u, (G.neighborFinset u ∩ G.neighborFinset v).card

omit [DecidableEq V] in
lemma sum_deg_neighbor_eq_sum_sq :
    ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v = ∑ v : V, (G.degree v) ^ 2 := by
  calc
    ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v
        = ∑ u : V, ∑ v : V, if G.Adj u v then G.degree v else 0 := by
          refine sum_congr rfl fun u _ => ?_
          rw [← sum_filter]
          refine sum_congr ?_ fun _ _ => rfl
          ext v; simp [SimpleGraph.mem_neighborFinset]
    _ = ∑ v : V, ∑ u : V, if G.Adj u v then G.degree v else 0 := sum_comm
    _ = ∑ v : V, ∑ u : V, if G.Adj v u then G.degree v else 0 := by
          refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
          simp only [G.adj_comm]
    _ = ∑ v : V, (G.neighborFinset v).card * G.degree v := by
          refine sum_congr rfl fun v _ => ?_
          rw [← sum_filter, sum_const, smul_eq_mul]
          congr 1; congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
    _ = ∑ v : V, (G.degree v) ^ 2 := by
          refine sum_congr rfl fun v _ => ?_
          rw [SimpleGraph.card_neighborFinset_eq_degree, sq]

omit [DecidableEq V] in
lemma sum_deg_pair_eq_two_sum_sq :
    ∑ u : V, ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v) =
      2 * ∑ v : V, (G.degree v) ^ 2 := by
  have h1 : ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree u = ∑ u : V, (G.degree u) ^ 2 := by
    refine sum_congr rfl fun u _ => ?_
    rw [sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, sq]
  have h2 := sum_deg_neighbor_eq_sum_sq G
  calc
    ∑ u : V, ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v)
        = (∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree u) +
          (∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v) := by
            simp only [sum_add_distrib]
    _ = (∑ v : V, (G.degree v) ^ 2) + (∑ v : V, (G.degree v) ^ 2) := by rw [h1, h2]
    _ = 2 * ∑ v : V, (G.degree v) ^ 2 := by ring

lemma ordTriangle_plus_n_ordEdge_ge :
    2 * ∑ v : V, (G.degree v) ^ 2 ≤
      ordTriangleCount G + Fintype.card V * ordEdgeCount G := by
  rw [← sum_deg_pair_eq_two_sum_sq G]
  have h_edge : Fintype.card V * ordEdgeCount G =
      ∑ u : V, ∑ _v ∈ G.neighborFinset u, Fintype.card V := by
    unfold ordEdgeCount
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
  rw [h_edge, ordTriangleCount, ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have h_iu := card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  have h_u : (G.neighborFinset u ∪ G.neighborFinset v).card ≤ Fintype.card V := card_le_univ _
  rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at h_iu
  omega

/-- Exact integer variance lower bound on ordered triangles (zero division, valid for ALL graphs). -/
theorem ordTriangle_variance_bound :
    (∑ v : V, (2 * (G.degree v : ℤ) - (Fintype.card V : ℤ)) ^ 2) +
      (Fintype.card V : ℤ) * (2 * (ordEdgeCount G : ℤ) - (Fintype.card V : ℤ) ^ 2) ≤
      2 * (ordTriangleCount G : ℤ) := by
  have h_nat := ordTriangle_plus_n_ordEdge_ge G
  have h_int : 2 * ∑ v : V, ((G.degree v : ℤ) ^ 2) ≤
      (ordTriangleCount G : ℤ) + (Fintype.card V : ℤ) * (ordEdgeCount G : ℤ) := by
    exact_mod_cast h_nat
  have h_sum_deg : ∑ v : V, (G.degree v : ℤ) = (ordEdgeCount G : ℤ) := by
    unfold ordEdgeCount; push_cast; rfl
  have h_expand :
      ∑ v : V, (2 * (G.degree v : ℤ) - (Fintype.card V : ℤ)) ^ 2 =
        4 * (∑ v : V, (G.degree v : ℤ) ^ 2) -
        4 * (Fintype.card V : ℤ) * (ordEdgeCount G : ℤ) +
        (Fintype.card V : ℤ) ^ 3 := by
    have h1 : ∀ v : V, (2 * (G.degree v : ℤ) - (Fintype.card V : ℤ)) ^ 2 =
        4 * (G.degree v : ℤ) ^ 2 - 4 * (Fintype.card V : ℤ) * (G.degree v : ℤ) +
        (Fintype.card V : ℤ) ^ 2 := fun v => by ring
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    rw [h_sum_deg]
    ring
  linarith

/-- Mantel's Theorem as a 3-line corollary of `ordTriangle_variance_bound`! -/
theorem mantel_triangle_exists (h_edges : (Fintype.card V) ^ 2 < 2 * ordEdgeCount G) :
    ∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ G.Adj u w := by
  have h_pos : 0 < ordTriangleCount G := by
    by_contra h0
    have h_eq : ordTriangleCount G = 0 := Nat.eq_zero_of_not_pos h0
    have h_var := ordTriangle_variance_bound G
    rw [h_eq] at h_var
    have h_sq_nonneg : 0 ≤ ∑ v : V, (2 * (G.degree v : ℤ) - (Fintype.card V : ℤ)) ^ 2 :=
      sum_nonneg fun v _ => sq_nonneg _
    have h_n_pos : (0 : ℤ) < (Fintype.card V : ℤ) := by
      by_contra h_le
      have h_zero : Fintype.card V = 0 := by omega
      have : ordEdgeCount G = 0 := by
        unfold ordEdgeCount
        haveI : IsEmpty V := Fintype.card_eq_zero_iff.mp h_zero
        simp
      omega
    have h_e_pos : (0 : ℤ) < 2 * (ordEdgeCount G : ℤ) - (Fintype.card V : ℤ) ^ 2 := by
      have : ((Fintype.card V : ℤ) ^ 2) < 2 * (ordEdgeCount G : ℤ) := by exact_mod_cast h_edges
      linarith
    have h_prod_pos : (0 : ℤ) < (Fintype.card V : ℤ) * (2 * (ordEdgeCount G : ℤ) - (Fintype.card V : ℤ) ^ 2) :=
      mul_pos h_n_pos h_e_pos
    simp at h_var
    linarith
  unfold ordTriangleCount at h_pos
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp h_pos)
  obtain ⟨v, hv, huv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero huv)
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw
  rw [SimpleGraph.mem_neighborFinset] at hv
  exact ⟨u, v, w, hv, hw.2, hw.1⟩

end BasicCounts

section Stability

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/--
**Elementary Finite-n Stability Theorem (Zero Regularity Lemma, Explicit Constants):**
Let `G` be a simple graph on `n = Fintype.card V` vertices with `e(G) > n^2 / 4`
(written without fractions as `n^2 < 2 * ordEdgeCount G`).
Let `η : ℚ` satisfy `0 < η`.
If `ordTriangleCount G ≤ 36 * η^3 * n^3` (equivalently `T(G) ≤ 6 * η^3 * n^3`),
then `G` contains a triangle `(u, v, w)` with
`(G.degree u + G.degree v + G.degree w : ℚ) ≥ (3/2 - 9 * η) * n`.
-/
theorem stability_triangle_degree_sum
    (η : ℚ) (hη : 0 < η)
    (h_edges : (Fintype.card V) ^ 2 < 2 * ordEdgeCount G)
    (h_tri : (ordTriangleCount G : ℚ) ≤ 36 * η ^ 3 * (Fintype.card V : ℚ) ^ 3) :
    ∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ G.Adj u w ∧
      (3 / 2 - 9 * η) * (Fintype.card V : ℚ) ≤
        (G.degree u : ℚ) + (G.degree v : ℚ) + (G.degree w : ℚ) := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℚ) < (n : ℚ) := by
    have : 0 < n := by
      by_contra h0
      have hz : n = 0 := by omega
      haveI : IsEmpty V := Fintype.card_eq_zero_iff.mp hz
      have : ordEdgeCount G = 0 := by unfold ordEdgeCount; simp
      omega
    exact_mod_cast this
  -- Define low-degree vertex set S = {v : d(v) < (1/2 - 3*η) * n}
  let S : Finset V := Finset.univ.filter fun v => (G.degree v : ℚ) < (1 / 2 - 3 * η) * (n : ℚ)
  set s : ℕ := S.card
  -- Step 1: Bound s < 2 * η * n via `ordTriangle_variance_bound`!
  have hs_bound : (s : ℚ) < 2 * η * (n : ℚ) := by
    have h_var_int := ordTriangle_variance_bound G
    have h_var_q :
        (∑ v : V, (2 * (G.degree v : ℚ) - (n : ℚ)) ^ 2) +
          (n : ℚ) * (2 * (ordEdgeCount G : ℚ) - (n : ℚ) ^ 2) ≤
          2 * (ordTriangleCount G : ℚ) := by
      exact_mod_cast h_var_int
    have h_e_pos : (0 : ℚ) < (n : ℚ) * (2 * (ordEdgeCount G : ℚ) - (n : ℚ) ^ 2) := by
      have h1 : (n : ℚ) ^ 2 < 2 * (ordEdgeCount G : ℚ) := by exact_mod_cast h_edges
      nlinarith
    have h_sum_sub :
        ∑ v ∈ S, (2 * (G.degree v : ℚ) - (n : ℚ)) ^ 2 ≤
          ∑ v : V, (2 * (G.degree v : ℚ) - (n : ℚ)) ^ 2 :=
      sum_le_univ_sum_of_nonneg fun v => sq_nonneg _
    have h_each : ∀ v ∈ S, (6 * η * (n : ℚ)) ^ 2 < (2 * (G.degree v : ℚ) - (n : ℚ)) ^ 2 := by
      intro v hv
      simp only [S, mem_filter, mem_univ, true_and] at hv
      have h_diff : 6 * η * (n : ℚ) < (n : ℚ) - 2 * (G.degree v : ℚ) := by linarith
      have h_pos6 : 0 < 6 * η * (n : ℚ) := by positivity
      nlinarith
    have h_lower_S : (s : ℚ) * (6 * η * (n : ℚ)) ^ 2 ≤ ∑ v ∈ S, (2 * (G.degree v : ℚ) - (n : ℚ)) ^ 2 := by
      calc
        (s : ℚ) * (6 * η * (n : ℚ)) ^ 2
            = ∑ _v ∈ S, (6 * η * (n : ℚ)) ^ 2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ S, (2 * (G.degree v : ℚ) - (n : ℚ)) ^ 2 :=
            sum_le_sum fun v hv => le_of_lt (h_each v hv)
    -- Strict inequality since h_e_pos > 0:
    have h_strict : (s : ℚ) * (36 * η ^ 2 * (n : ℚ) ^ 2) < 72 * η ^ 3 * (n : ℚ) ^ 3 := by
      nlinarith
    have h_fac_pos : (0 : ℚ) < 36 * η ^ 2 * (n : ℚ) ^ 2 := by positivity
    nlinarith
  -- Step 2: Induce G' on V' = {v : V // v ∉ S}
  let V' := {v : V // v ∉ S}
  let G' : SimpleGraph V' := G.induce {v : V | v ∉ S}
  have h_card_V' : Fintype.card V' = n - s := by
    rw [Fintype.card_subtype_compl]
    simp [Fintype.card_coe, n, s]
  -- Step 3: Show 2 * ordEdgeCount G' > (n - s)^2!
  have h_ord_edges_G' :
      ordEdgeCount G ≤ ordEdgeCount G' + 2 * ∑ u ∈ S, G.degree u := by
    have hG : ordEdgeCount G =
        ∑ u : V, ∑ v : V, if G.Adj u v then 1 else 0 := by
      unfold ordEdgeCount
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
    have hG' : ordEdgeCount G' =
        ∑ u : V, ∑ v : V, if (u ∉ S ∧ v ∉ S ∧ G.Adj u v) then 1 else 0 := by
      unfold ordEdgeCount
      have h_sub : ∀ u : V', G'.degree u =
          ∑ v : V, if (v ∉ S ∧ G.Adj u.1 v) then 1 else 0 := by
        intro u
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have h_bij : (G'.neighborFinset u).card =
            (Finset.univ.filter fun v : V => v ∉ S ∧ G.Adj u.1 v).card := by
          refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
          · intro x hx
            rw [SimpleGraph.mem_neighborFinset] at hx
            exact mem_filter.mpr ⟨mem_univ _, x.2, hx⟩
          · intro x1 _ x2 _ h; exact Subtype.ext h
          · intro v hv
            rw [mem_filter] at hv
            exact ⟨⟨v, hv.2.1⟩, by rw [SimpleGraph.mem_neighborFinset]; exact hv.2.2, rfl⟩
        rw [h_bij, ← sum_filter, sum_const, smul_eq_mul, mul_one]
      simp_rw [h_sub]
      have h_eq_filt :
          ∑ u : V', (∑ v : V, if v ∉ S ∧ G.Adj u.1 v then 1 else 0) =
            ∑ u ∈ Finset.univ.filter (fun u : V => u ∉ S),
              (∑ v : V, if v ∉ S ∧ G.Adj u v then 1 else 0) := by
        refine Finset.sum_bij (fun (u : V') _ => u.1) ?_ ?_ ?_ ?_
        · intro u _; exact mem_filter.mpr ⟨mem_univ _, u.2⟩
        · intro u1 _ u2 _ h; exact Subtype.ext h
        · intro u hu; rw [mem_filter] at hu; exact ⟨⟨u, hu.2⟩, mem_univ _, rfl⟩
        · intro u _; rfl
      rw [h_eq_filt, sum_filter]
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : u ∉ S
      · simp [hu]
      · simp [hu]
    have hS1 : ∑ u ∈ S, G.degree u =
        ∑ u : V, ∑ v : V, if (u ∈ S ∧ G.Adj u v) then 1 else 0 := by
      have h_filt : ∑ u ∈ S, G.degree u = ∑ u : V, if u ∈ S then G.degree u else 0 := by
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext u; simp
      rw [h_filt]
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : u ∈ S
      · simp only [hu, true_and, ↓reduceIte]
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
      · simp [hu]
    have hS2 : ∑ u ∈ S, G.degree u =
        ∑ u : V, ∑ v : V, if (v ∈ S ∧ G.Adj u v) then 1 else 0 := by
      rw [hS1, sum_comm]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      simp only [G.adj_comm]
    rw [two_mul, hG, hG']
    have h_rhs :
        (∑ u : V, ∑ v : V, if u ∉ S ∧ v ∉ S ∧ G.Adj u v then 1 else 0) +
          ((∑ u ∈ S, G.degree u) + (∑ u ∈ S, G.degree u)) =
        ∑ u : V, ∑ v : V,
          ((if u ∉ S ∧ v ∉ S ∧ G.Adj u v then 1 else 0) +
            ((if u ∈ S ∧ G.Adj u v then 1 else 0) + (if v ∈ S ∧ G.Adj u v then 1 else 0))) := by
      calc
        (∑ u : V, ∑ v : V, if u ∉ S ∧ v ∉ S ∧ G.Adj u v then 1 else 0) +
            ((∑ u ∈ S, G.degree u) + (∑ u ∈ S, G.degree u))
            = (∑ u : V, ∑ v : V, if u ∉ S ∧ v ∉ S ∧ G.Adj u v then 1 else 0) +
              ((∑ u : V, ∑ v : V, if u ∈ S ∧ G.Adj u v then 1 else 0) +
               (∑ u : V, ∑ v : V, if v ∈ S ∧ G.Adj u v then 1 else 0)) := by
                 rw [← hS1, ← hS2]
        _ = ∑ u : V, ∑ v : V,
              ((if u ∉ S ∧ v ∉ S ∧ G.Adj u v then 1 else 0) +
                ((if u ∈ S ∧ G.Adj u v then 1 else 0) + (if v ∈ S ∧ G.Adj u v then 1 else 0))) := by
              simp only [← sum_add_distrib]
    rw [h_rhs]
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases hadj : G.Adj u v <;> simp [hu, hv, hadj]
  -- Bound ∑_{u ∈ S} d(u) ≤ s * (1/2 - 3*η) * n
  have h_sum_S_deg : (∑ u ∈ S, (G.degree u : ℚ)) ≤ (s : ℚ) * ((1 / 2 - 3 * η) * (n : ℚ)) := by
    calc
      ∑ u ∈ S, (G.degree u : ℚ)
          ≤ ∑ _u ∈ S, ((1 / 2 - 3 * η) * (n : ℚ)) := by
            refine sum_le_sum fun u hu => ?_
            simp only [S, mem_filter, mem_univ, true_and] at hu
            exact le_of_lt hu
      _ = (s : ℚ) * ((1 / 2 - 3 * η) * (n : ℚ)) := by rw [sum_const, nsmul_eq_mul]
  have hs_le_n : s ≤ n := card_le_univ S
  have h_edges_G' : (Fintype.card V') ^ 2 < 2 * ordEdgeCount G' := by
    rw [h_card_V']
    have h_q : ((n - s : ℕ) : ℚ) ^ 2 < 2 * (ordEdgeCount G' : ℚ) := by
      rw [Nat.cast_sub hs_le_n]
      have h_eG : (n : ℚ) ^ 2 < 2 * (ordEdgeCount G : ℚ) := by exact_mod_cast h_edges
      have h_rel : (ordEdgeCount G : ℚ) ≤ (ordEdgeCount G' : ℚ) + 2 * ∑ u ∈ S, (G.degree u : ℚ) := by
        exact_mod_cast h_ord_edges_G'
      have hs_nonneg : (0 : ℚ) ≤ (s : ℚ) := Nat.cast_nonneg s
      -- 2*E_ord(G') >= 2*E_ord(G) - 4*sum_{S} d(u) > n^2 - 4*s*(1/2 - 3*η)*n
      -- = (n - s)^2 + s*(12*η*n - s) >= (n - s)^2 since s < 2*η*n <= 12*η*n!
      nlinarith
    exact_mod_cast h_q
  -- Step 4: Apply Mantel's Theorem to G'!
  obtain ⟨u', v', w', huv, hvw, huw⟩ := mantel_triangle_exists G' h_edges_G'
  refine ⟨u'.1, v'.1, w'.1, huv, hvw, huw, ?_⟩
  have hu_ge : (1 / 2 - 3 * η) * (n : ℚ) ≤ (G.degree u'.1 : ℚ) := by
    have := u'.2; simp only [S, mem_filter, mem_univ, true_and, not_lt] at this; exact this
  have hv_ge : (1 / 2 - 3 * η) * (n : ℚ) ≤ (G.degree v'.1 : ℚ) := by
    have := v'.2; simp only [S, mem_filter, mem_univ, true_and, not_lt] at this; exact this
  have hw_ge : (1 / 2 - 3 * η) * (n : ℚ) ≤ (G.degree w'.1 : ℚ) := by
    have := w'.2; simp only [S, mem_filter, mem_univ, true_and, not_lt] at this; exact this
  linarith

end Stability

end Erdos1033
