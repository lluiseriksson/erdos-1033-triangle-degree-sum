import Erdos1033.FlagTransfer
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.BigOperators

/-!
# End-to-End In-Kernel Lean 4 Proof of h(n) ≥ (663/500) n for Erdős Problem #1033

This module proves **completely end-to-end inside the Lean 4 kernel** (zero `sorry`,
zero `native_decide`, zero external certificate trust, standard axioms only) that
every finite simple graph `G` on `n ≥ 42,000,000` vertices with `e(G) > n^2 / 4`
contains a triangle `(u, v, w)` whose vertex degrees sum to at least
`(663 / 500) * n = 1.326 * n`, strictly improving Fan's (1988) published lower bound
`(21 / 16) * n = 1.3125 * n`.

The proof uses ONLY four explicit integer squares on 2-vertex flag types (`t = 2, ℓ = 3`):
- Non-edge type `E_2`: `v_NE1 = [-705, 208, 208, 705]`, `v_NE2 = [0, 580, -580, 0]`
- Edge type `K_2`: `v_E1 = [0, -10, 10, 0]`, `v_E2 = [-1257, 0, 0, 1949]`
together with `α = (19881/20000, 1/5000)` and `y = 2372/1000`.
Every single one of the `2^6 = 64` labeled 4-vertex graphs is certified in-kernel by
`decide` (`n4_all_64_graphs_le_zero`), summed over all injective 4-tuples of an
arbitrary finite graph `G : SimpleGraph V`, and combined with
`Erdos1033.master_flag_stability_transfer`.
-/

namespace Erdos1033

open Finset

section KernelCertificateN4

/-- Convert a Boolean to `0` or `1` in `ℤ`. -/
def b2i (b : Bool) : ℤ := if b then 1 else 0

/-- Weight vectors for the 4 explicit integer squares on 2-vertex types (indexed by `a + 2*b ∈ {0,1,2,3}`). -/
def vNE1 (f : Nat) : ℤ :=
  match f with | 0 => -705 | 1 => 208 | 2 => 208 | _ => 705

def vNE2 (f : Nat) : ℤ :=
  match f with | 0 => 0 | 1 => 580 | 2 => -580 | _ => 0

def vE1 (f : Nat) : ℤ :=
  match f with | 0 => 0 | 1 => -10 | 2 => 10 | _ => 0

def vE2 (f : Nat) : ℤ :=
  match f with | 0 => -1257 | 1 => 0 | 2 => 0 | _ => 1949

def flagIdx (ai aj : Bool) : Nat := (if ai then 1 else 0) + 2 * (if aj then 1 else 0)

/-- Single ordered-4-tuple evaluation of the scaled N=4 Flag Algebra identity (scaled by `10^6`). -/
def n4Term (adj : Fin 4 → Fin 4 → Bool) (i j k l : Fin 4) : ℤ :=
  let k2 : ℤ := (if adj i j then 1 else -1) * (if adj k l then 100 else 497025)
  let k3 : ℤ :=
    if adj i j && adj j k && adj i k then
      3145272 - 2372000 * (b2i (adj l i) + b2i (adj l j) + b2i (adj l k))
    else 0
  let f1 := flagIdx (adj k i) (adj k j)
  let f2 := flagIdx (adj l i) (adj l j)
  let sos : ℤ :=
    if adj i j then vE1 f1 * vE1 f2 + vE2 f1 * vE2 f2
    else vNE1 f1 * vNE1 f2 + vNE2 f1 * vNE2 f2
  k2 + k3 + sos

def n4TriIndicator (adj : Fin 4 → Fin 4 → Bool) (i j k : Fin 4) : ℤ :=
  if adj i j && adj j k && adj i k then 1 else 0

/-- Explicit list of all 24 permutations of `Fin 4`. -/
def perms4 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [ (0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1),
    (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0),
    (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0), (2,3,0,1), (2,3,1,0),
    (3,0,1,2), (3,0,2,1), (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0) ]

/-- Symmetric 4-vertex adjacency function built from the 6 upper-triangular edge bits. -/
def mkAdj4 (b01 b02 b03 b12 b13 b23 : Bool) (x y : Fin 4) : Bool :=
  match x.val, y.val with
  | 0, 1 | 1, 0 => b01
  | 0, 2 | 2, 0 => b02
  | 0, 3 | 3, 0 => b03
  | 1, 2 | 2, 1 => b12
  | 1, 3 | 3, 1 => b13
  | 2, 3 | 3, 2 => b23
  | _, _ => false

def n4PermSum (adj : Fin 4 → Fin 4 → Bool) : ℤ :=
  (perms4.map fun p => n4Term adj p.1 p.2.1 p.2.2.1 p.2.2.2).sum

def n4PermTri (adj : Fin 4 → Fin 4 → Bool) : ℤ :=
  (perms4.map fun p => n4TriIndicator adj p.1 p.2.1 p.2.2.1).sum

/-- **In-kernel verification over all 64 labeled 4-vertex graphs** (pure `decide`, zero `native_decide`!). -/
theorem n4_all_64_graphs_le_zero :
    ∀ b01 b02 b03 b12 b13 b23 : Bool,
      3 * n4PermSum (mkAdj4 b01 b02 b03 b12 b13 b23) +
        3233 * n4PermTri (mkAdj4 b01 b02 b03 b12 b13 b23) ≤ 0 := by
  decide

lemma n4_symm_adj_le_zero (adj : Fin 4 → Fin 4 → Bool)
    (h_irrefl : ∀ x : Fin 4, adj x x = false)
    (h_symm : ∀ x y : Fin 4, adj x y = adj y x) :
    3 * n4PermSum adj + 3233 * n4PermTri adj ≤ 0 := by
  have heq : adj = mkAdj4 (adj 0 1) (adj 0 2) (adj 0 3) (adj 1 2) (adj 1 3) (adj 2 3) := by
    funext x y
    fin_cases x <;> fin_cases y <;> simp [mkAdj4, h_irrefl] <;> exact h_symm _ _
  rw [heq]
  exact n4_all_64_graphs_le_zero _ _ _ _ _ _

end KernelCertificateN4

section FiniteGraphLiftN4

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Boolean adjacency predicate of `G`. -/
def gAdjB (u v : V) : Bool := decide (G.Adj u v)

omit [Fintype V] [DecidableEq V] in
lemma gAdjB_irrefl (u : V) : gAdjB G u u = false := by
  simp [gAdjB]

omit [Fintype V] [DecidableEq V] in
lemma gAdjB_symm (u v : V) : gAdjB G u v = gAdjB G v u := by
  simp [gAdjB, G.adj_comm]

/-- Single-tuple terms directly on vertices `u0 u1 u2 u3 : V`. -/
def k2Val (u0 u1 u2 u3 : V) : ℤ :=
  (if gAdjB G u0 u1 then 1 else -1) * (if gAdjB G u2 u3 then 100 else 497025)

def k3Val (u0 u1 u2 u3 : V) : ℤ :=
  if gAdjB G u0 u1 && gAdjB G u1 u2 && gAdjB G u0 u2 then
    3145272 - 2372000 * (b2i (gAdjB G u3 u0) + b2i (gAdjB G u3 u1) + b2i (gAdjB G u3 u2))
  else 0

def sosVal (u0 u1 u2 u3 : V) : ℤ :=
  let f1 := flagIdx (gAdjB G u2 u0) (gAdjB G u2 u1)
  let f2 := flagIdx (gAdjB G u3 u0) (gAdjB G u3 u1)
  if gAdjB G u0 u1 then vE1 f1 * vE1 f2 + vE2 f1 * vE2 f2
  else vNE1 f1 * vNE1 f2 + vNE2 f1 * vNE2 f2

def triVal (u0 u1 u2 : V) : ℤ :=
  if gAdjB G u0 u1 && gAdjB G u1 u2 && gAdjB G u0 u2 then 1 else 0

/-- The finite set of all injective 4-tuples `(u0, u1, u2, u3)` in `V`. -/
def inj4 (V : Type*) [Fintype V] [DecidableEq V] : Finset (V × V × V × V) :=
  Finset.univ.filter fun t =>
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
    t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2

/-- Helper: evaluate a tuple `(u0, u1, u2, u3)` at index `Fin 4`. -/
def get4 (t : V × V × V × V) : Fin 4 → V
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2.1
  | 3 => t.2.2.2

/-- Permuting an injective 4-tuple by any fixed permutation of `Fin 4` is a bijection on `inj4 V`. -/
lemma sum_inj4_perm (f : V → V → V → V → ℤ) (i j k l : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∑ t ∈ inj4 V, f (get4 t i) (get4 t j) (get4 t k) (get4 t l) =
      ∑ t ∈ inj4 V, f t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  -- Build the permutation `σ : Equiv.Perm (Fin 4)` sending `0 ↦ i, 1 ↦ j, 2 ↦ k, 3 ↦ l`
  let mapF : V × V × V × V → V × V × V × V := fun t =>
    (get4 t i, get4 t j, get4 t k, get4 t l)
  -- Since `{i,j,k,l} = Fin 4`, we can find the inverse index for each `0,1,2,3`
  have h_bij : ∀ t ∈ inj4 V, mapF t ∈ inj4 V := by
    intro t ht
    simp only [inj4, mem_filter, mem_univ, true_and] at ht ⊢
    have h_ne : ∀ a b : Fin 4, a ≠ b → get4 t a ≠ get4 t b := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [get4] at hab ⊢ <;>
        first | exact ht.1 | exact ht.1.symm | exact ht.2.1 | exact ht.2.1.symm
              | exact ht.2.2.1 | exact ht.2.2.1.symm | exact ht.2.2.2.1 | exact ht.2.2.2.1.symm
              | exact ht.2.2.2.2.1 | exact ht.2.2.2.2.1.symm | exact ht.2.2.2.2.2 | exact ht.2.2.2.2.2.symm
    exact ⟨h_ne i j hij, h_ne i k hik, h_ne i l hil, h_ne j k hjk, h_ne j l hjl, h_ne k l hkl⟩
  have h_surj_fin4 : ∀ a : Fin 4, a = i ∨ a = j ∨ a = k ∨ a = l := by
    intro a
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      first | contradiction | (fin_cases a <;> decide)
  have h_inj : ∀ t1 ∈ inj4 V, ∀ t2 ∈ inj4 V, mapF t1 = mapF t2 → t1 = t2 := by
    intro t1 _ t2 _ h
    simp only [mapF, Prod.mk.injEq] at h
    have hall : ∀ a : Fin 4, get4 t1 a = get4 t2 a := by
      intro a
      rcases h_surj_fin4 a with rfl | rfl | rfl | rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
    rcases t1 with ⟨a1, b1, c1, d1⟩; rcases t2 with ⟨a2, b2, c2, d2⟩
    simp only [get4] at h0 h1 h2 h3
    subst h0; subst h1; subst h2; subst h3; rfl
  have h_surj : ∀ u ∈ inj4 V, ∃ t ∈ inj4 V, mapF t = u := by
    intro u hu
    -- Define preimage using `a ↦ u_a` via inverse lookup in `(i,j,k,l)`
    let pick (a : Fin 4) : V :=
      if a = i then u.1 else if a = j then u.2.1 else if a = k then u.2.2.1 else u.2.2.2
    let t : V × V × V × V := (pick 0, pick 1, pick 2, pick 3)
    have h_get : ∀ a : Fin 4, get4 t a = pick a := by
      intro a; fin_cases a <;> rfl
    have h_eval : mapF t = u := by
      simp only [mapF, h_get, pick]
      have hji : j ≠ i := hij.symm
      have hki : k ≠ i := hik.symm; have hkj : k ≠ j := hjk.symm
      have hli : l ≠ i := hil.symm; have hlj : l ≠ j := hjl.symm; have hlk : l ≠ k := hkl.symm
      simp [hji, hki, hkj, hli, hlj, hlk]
    have ht_mem : t ∈ inj4 V := by
      simp only [inj4, mem_filter, mem_univ, true_and] at hu ⊢
      have h_pick_ne : ∀ a b : Fin 4, a ≠ b → pick a ≠ pick b := by
        intro a b hab
        rcases h_surj_fin4 a with rfl | rfl | rfl | rfl <;>
          rcases h_surj_fin4 b with rfl | rfl | rfl | rfl <;>
          simp only [pick, ↓reduceIte, hij.symm, hik.symm, hil.symm,
            hjk.symm, hjl.symm, hkl.symm] <;>
          first | exact absurd rfl hab
                | exact hu.1 | exact hu.1.symm | exact hu.2.1 | exact hu.2.1.symm
                | exact hu.2.2.1 | exact hu.2.2.1.symm | exact hu.2.2.2.1 | exact hu.2.2.2.1.symm
                | exact hu.2.2.2.2.1 | exact hu.2.2.2.2.1.symm | exact hu.2.2.2.2.2 | exact hu.2.2.2.2.2.symm
      exact ⟨h_pick_ne 0 1 (by decide), h_pick_ne 0 2 (by decide), h_pick_ne 0 3 (by decide),
             h_pick_ne 1 2 (by decide), h_pick_ne 1 3 (by decide), h_pick_ne 2 3 (by decide)⟩
    exact ⟨t, ht_mem, h_eval⟩
  exact Finset.sum_bij (fun t _ => mapF t) h_bij h_inj (fun b hb => let ⟨a, ha, he⟩ := h_surj b hb; ⟨a, ha, he⟩) (fun _ _ => rfl)

/-- Summing `n4_symm_adj_le_zero` over all injective 4-tuples of `G` and dividing by 24 gives the
exact 4-term finite-`n` master inequality! -/
theorem sum_inj4_n4_le_zero :
    3 * (∑ t ∈ inj4 V, k2Val G t.1 t.2.1 t.2.2.1 t.2.2.2 +
         ∑ t ∈ inj4 V, k3Val G t.1 t.2.1 t.2.2.1 t.2.2.2 +
         ∑ t ∈ inj4 V, sosVal G t.1 t.2.1 t.2.2.1 t.2.2.2) +
      3233 * (∑ t ∈ inj4 V, triVal G t.1 t.2.1 t.2.2.1) ≤ 0 := by
  have h_pt : ∀ t ∈ inj4 V,
      3 * n4PermSum (fun a b => gAdjB G (get4 t a) (get4 t b)) +
        3233 * n4PermTri (fun a b => gAdjB G (get4 t a) (get4 t b)) ≤ 0 := by
    intro t _
    exact n4_symm_adj_le_zero _ (fun a => gAdjB_irrefl G _) (fun a b => gAdjB_symm G _ _)
  have h_sum_le :
      ∑ t ∈ inj4 V, (3 * n4PermSum (fun a b => gAdjB G (get4 t a) (get4 t b)) +
        3233 * n4PermTri (fun a b => gAdjB G (get4 t a) (get4 t b))) ≤ 0 :=
    Finset.sum_nonpos h_pt
  -- Expand the 24-term permutation sum using `sum_inj4_perm`!
  have h_perm_sum :
      ∑ t ∈ inj4 V, n4PermSum (fun a b => gAdjB G (get4 t a) (get4 t b)) =
        24 * (∑ t ∈ inj4 V, k2Val G t.1 t.2.1 t.2.2.1 t.2.2.2 +
              ∑ t ∈ inj4 V, k3Val G t.1 t.2.1 t.2.2.1 t.2.2.2 +
              ∑ t ∈ inj4 V, sosVal G t.1 t.2.1 t.2.2.1 t.2.2.2) := by
    have h_comb : ∀ t ∈ inj4 V,
        n4Term (fun a b => gAdjB G (get4 t a) (get4 t b)) 0 1 2 3 =
          k2Val G t.1 t.2.1 t.2.2.1 t.2.2.2 + k3Val G t.1 t.2.1 t.2.2.1 t.2.2.2 +
          sosVal G t.1 t.2.1 t.2.2.1 t.2.2.2 := fun _ _ => rfl
    have h_step : ∀ (i j k l : Fin 4),
        i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        ∑ t ∈ inj4 V, n4Term (fun a b => gAdjB G (get4 t a) (get4 t b)) i j k l =
          ∑ t ∈ inj4 V, (k2Val G t.1 t.2.1 t.2.2.1 t.2.2.2 +
            k3Val G t.1 t.2.1 t.2.2.1 t.2.2.2 + sosVal G t.1 t.2.1 t.2.2.1 t.2.2.2) := by
      intro i j k l hij hik hil hjk hjl hkl
      exact sum_inj4_perm (fun a b c d => k2Val G a b c d + k3Val G a b c d + sosVal G a b c d)
        i j k l hij hik hil hjk hjl hkl
    unfold n4PermSum perms4
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sum_add_distrib]
    repeat rw [h_step _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [sum_add_distrib]
    ring
  have h_perm_tri :
      ∑ t ∈ inj4 V, n4PermTri (fun a b => gAdjB G (get4 t a) (get4 t b)) =
        24 * ∑ t ∈ inj4 V, triVal G t.1 t.2.1 t.2.2.1 := by
    have h_step : ∀ (i j k : Fin 4), i ≠ j → i ≠ k → j ≠ k →
        ∑ t ∈ inj4 V, n4TriIndicator (fun a b => gAdjB G (get4 t a) (get4 t b)) i j k =
          ∑ t ∈ inj4 V, triVal G t.1 t.2.1 t.2.2.1 := by
      intro i j k hij hik hjk
      have hex : ∃ l : Fin 4, i ≠ l ∧ j ≠ l ∧ k ≠ l := by
        fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | decide
      obtain ⟨l, hil, hjl, hkl⟩ := hex
      exact sum_inj4_perm (fun a b c _ => triVal G a b c) i j k l hij hik hil hjk hjl hkl
    unfold n4PermTri perms4
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sum_add_distrib]
    repeat rw [h_step _ _ _ (by decide) (by decide) (by decide)]
    ring
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, h_perm_sum, h_perm_tri] at h_sum_le
  linarith

/-- Helper: rewrite `∑ t ∈ inj4 V, f t.1 t.2.1 t.2.2.1 t.2.2.2` as a nested sum over distinct vertices. -/
lemma sum_inj4_nested (f : V → V → V → V → ℤ) :
    ∑ t ∈ inj4 V, f t.1 t.2.1 t.2.2.1 t.2.2.2 =
      ∑ u0 : V, ∑ u1 ∈ univ.erase u0,
        ∑ u2 ∈ (univ.erase u0).erase u1,
          ∑ u3 ∈ ((univ.erase u0).erase u1).erase u2, f u0 u1 u2 u3 := by
  have h1 : ∑ t ∈ inj4 V, f t.1 t.2.1 t.2.2.1 t.2.2.2 =
      ∑ u0 : V, ∑ u1 : V, ∑ u2 : V, ∑ u3 : V,
        if (u0 ≠ u1 ∧ u0 ≠ u2 ∧ u0 ≠ u3 ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3) then f u0 u1 u2 u3 else 0 := by
    unfold inj4
    rw [sum_filter]
    simp only [Fintype.sum_prod_type]
  rw [h1]
  refine sum_congr rfl fun u0 _ => ?_
  -- Pull each `erase` filter cleanly
  have he1 : ∀ u1 : V,
      (∑ u2 : V, ∑ u3 : V,
        if u0 ≠ u1 ∧ u0 ≠ u2 ∧ u0 ≠ u3 ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 then f u0 u1 u2 u3 else 0) =
      if u1 ≠ u0 then
        ∑ u2 ∈ (univ.erase u0).erase u1,
          ∑ u3 ∈ ((univ.erase u0).erase u1).erase u2, f u0 u1 u2 u3
      else 0 := by
    intro u1
    by_cases h01 : u1 = u0
    · subst h01; simp
    · have h_ne01 : u0 ≠ u1 := Ne.symm h01
      have h_ne10 : u1 ≠ u0 := h01
      rw [if_pos h_ne10]
      have h_drop01 : ∀ u2 u3 : V,
          (if u0 ≠ u1 ∧ u0 ≠ u2 ∧ u0 ≠ u3 ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 then f u0 u1 u2 u3 else 0) =
          (if u0 ≠ u2 ∧ u0 ≠ u3 ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 then f u0 u1 u2 u3 else 0) :=
        fun u2 u3 => by simp [h_ne01]
      simp_rw [h_drop01]
      have he2 : ∀ u2 : V,
          (∑ u3 : V, if u0 ≠ u2 ∧ u0 ≠ u3 ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 then f u0 u1 u2 u3 else 0) =
          if u2 ∈ (univ.erase u0).erase u1 then
            ∑ u3 ∈ ((univ.erase u0).erase u1).erase u2, f u0 u1 u2 u3
          else 0 := by
        intro u2
        by_cases h2 : u2 ∈ (univ.erase u0).erase u1
        · simp only [h2, ↓reduceIte]
          simp only [mem_erase, mem_univ, and_true] at h2
          have h20 : u0 ≠ u2 := Ne.symm h2.2
          have h21 : u1 ≠ u2 := Ne.symm h2.1
          have h_drop2 : ∀ u3 : V,
              (if u0 ≠ u2 ∧ u0 ≠ u3 ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 then f u0 u1 u2 u3 else 0) =
              (if u0 ≠ u3 ∧ u1 ≠ u3 ∧ u2 ≠ u3 then f u0 u1 u2 u3 else 0) :=
            fun u3 => by simp [h20, h21]
          simp_rw [h_drop2]
          rw [← sum_filter]
          refine sum_congr ?_ fun _ _ => rfl
          ext u3; simp [ne_comm]; tauto
        · simp only [h2, ↓reduceIte]
          simp only [mem_erase, mem_univ, and_true, not_and_or, not_not] at h2
          refine sum_eq_zero fun u3 _ => ?_
          rcases h2 with rfl | rfl <;> simp
      simp_rw [he2]
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext u2; simp
  simp_rw [he1]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext u1; simp

/-- Exact evaluation of the triangle sum over `inj4 V`: equals `(n - 3) * ordTriangleCount G`. -/
lemma sum_inj4_triVal :
    ∑ t ∈ inj4 V, triVal G t.1 t.2.1 t.2.2.1 =
      ((Fintype.card V : ℤ) - 3) * (ordTriangleCount G : ℤ) := by
  rw [sum_inj4_nested (fun u0 u1 u2 _ => triVal G u0 u1 u2)]
  have h_inner : ∀ u0 : V, ∀ u1 ∈ univ.erase u0, ∀ u2 ∈ (univ.erase u0).erase u1,
      ∑ _u3 ∈ ((univ.erase u0).erase u1).erase u2, triVal G u0 u1 u2 =
        ((Fintype.card V : ℤ) - 3) * triVal G u0 u1 u2 := by
    intro u0 u1 hu1 u2 hu2
    rw [sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (((univ.erase u0).erase u1).erase u2).card = Fintype.card V - 3 := by
      rw [card_erase_of_mem hu2, card_erase_of_mem hu1, card_erase_of_mem (mem_univ u0), card_univ]
      omega
    have h3 : 3 ≤ Fintype.card V := by
      have h1 : 1 ≤ (univ.erase u0).card := Finset.card_pos.mpr ⟨u1, hu1⟩
      have h2 : 1 ≤ ((univ.erase u0).erase u1).card := Finset.card_pos.mpr ⟨u2, hu2⟩
      rw [card_erase_of_mem hu1, card_erase_of_mem (mem_univ u0), card_univ] at h2
      omega
    rw [hcard, Int.ofNat_sub h3]; rfl
  have h_pull :
      (∑ u0 : V, ∑ u1 ∈ univ.erase u0, ∑ u2 ∈ (univ.erase u0).erase u1,
        ∑ _u3 ∈ ((univ.erase u0).erase u1).erase u2, triVal G u0 u1 u2) =
      ((Fintype.card V : ℤ) - 3) *
        (∑ u0 : V, ∑ u1 ∈ univ.erase u0, ∑ u2 ∈ (univ.erase u0).erase u1, triVal G u0 u1 u2) := by
    rw [mul_sum]
    refine sum_congr rfl fun u0 _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun u1 hu1 => ?_
    rw [mul_sum]
    exact sum_congr rfl fun u2 hu2 => h_inner u0 u1 hu1 u2 hu2
  rw [h_pull]
  congr 1
  -- Show the 3-vertex sum equals `(ordTriangleCount G : ℤ)`
  unfold ordTriangleCount
  push_cast
  refine sum_congr rfl fun u0 _ => ?_
  have h_u1 :
      (∑ u1 ∈ univ.erase u0, ∑ u2 ∈ (univ.erase u0).erase u1, triVal G u0 u1 u2) =
      ∑ u1 ∈ G.neighborFinset u0, ((G.neighborFinset u0 ∩ G.neighborFinset u1).card : ℤ) := by
    have h_sub : G.neighborFinset u0 ⊆ univ.erase u0 := by
      intro u1 hu1
      rw [SimpleGraph.mem_neighborFinset] at hu1
      exact mem_erase.mpr ⟨(G.ne_of_adj hu1).symm, mem_univ _⟩
    rw [← sum_subset h_sub]
    · refine sum_congr rfl fun u1 hu1 => ?_
      rw [SimpleGraph.mem_neighborFinset] at hu1
      have h_sub2 : G.neighborFinset u0 ∩ G.neighborFinset u1 ⊆ (univ.erase u0).erase u1 := by
        intro u2 hu2
        rw [mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hu2
        exact mem_erase.mpr ⟨(G.ne_of_adj hu2.2).symm, mem_erase.mpr ⟨(G.ne_of_adj hu2.1).symm, mem_univ _⟩⟩
      rw [← sum_subset h_sub2]
      · have h_one : ∀ u2 ∈ G.neighborFinset u0 ∩ G.neighborFinset u1, triVal G u0 u1 u2 = 1 := by
          intro u2 hu2
          rw [mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hu2
          simp [triVal, gAdjB, hu1, hu2.1, hu2.2]
        rw [sum_congr rfl h_one, sum_const, nsmul_eq_mul, mul_one]
      · intro u2 _ hu2
        rw [mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hu2
        by_cases h12 : G.Adj u1 u2
        · by_cases h02 : G.Adj u0 u2
          · exact absurd ⟨h02, h12⟩ hu2
          · simp [triVal, gAdjB, h02]
        · simp [triVal, gAdjB, h12]
    · intro u1 _ hu1
      rw [SimpleGraph.mem_neighborFinset] at hu1
      refine sum_eq_zero fun u2 _ => ?_
      simp [triVal, gAdjB, hu1]
  exact h_u1

/-- Lower bound on the SOS sum over `inj4 V`: `≥ -3798701 * n^3`. -/
lemma sum_inj4_sosVal_ge :
    -3798701 * (Fintype.card V : ℤ) ^ 3 ≤ ∑ t ∈ inj4 V, sosVal G t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  rw [sum_inj4_nested]
  -- Cast to ℚ to invoke `constructive_sos_finite_n_lower_bound` directly!
  suffices hq : (-3798701 : ℚ) * (Fintype.card V : ℚ) ^ 3 ≤
      ∑ u0 : V, ∑ u1 ∈ univ.erase u0,
        ∑ u2 ∈ (univ.erase u0).erase u1,
          ∑ u3 ∈ ((univ.erase u0).erase u1).erase u2, (sosVal G u0 u1 u2 u3 : ℚ) by
    exact_mod_cast hq
  have h_pair : ∀ u0 : V, ∀ u1 ∈ univ.erase u0,
      -(3798701 : ℚ) * (Fintype.card V : ℚ) ≤
        ∑ u2 ∈ (univ.erase u0).erase u1,
          ∑ u3 ∈ ((univ.erase u0).erase u1).erase u2, (sosVal G u0 u1 u2 u3 : ℚ) := by
    intro u0 u1 _
    set S := (univ.erase u0).erase u1
    have hS_le : (S.card : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast card_le_univ S
    unfold sosVal
    by_cases hadj : gAdjB G u0 u1 = true
    · simp only [hadj, ↓reduceIte, Int.cast_add, Int.cast_mul]
      simp_rw [sum_add_distrib]
      have h1 := constructive_sos_finite_n_lower_bound S
        (fun w => (vE1 (flagIdx (gAdjB G w u0) (gAdjB G w u1)) : ℚ)) 10 (by
          intro w _; cases gAdjB G w u0 <;> cases gAdjB G w u1 <;> norm_num [flagIdx, vE1])
      have h2 := constructive_sos_finite_n_lower_bound S
        (fun w => (vE2 (flagIdx (gAdjB G w u0) (gAdjB G w u1)) : ℚ)) 1949 (by
          intro w _; cases gAdjB G w u0 <;> cases gAdjB G w u1 <;> norm_num [flagIdx, vE2])
      nlinarith
    · simp only [hadj, Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_mul]
      simp_rw [sum_add_distrib]
      have h1 := constructive_sos_finite_n_lower_bound S
        (fun w => (vNE1 (flagIdx (gAdjB G w u0) (gAdjB G w u1)) : ℚ)) 705 (by
          intro w _; cases gAdjB G w u0 <;> cases gAdjB G w u1 <;> norm_num [flagIdx, vNE1])
      have h2 := constructive_sos_finite_n_lower_bound S
        (fun w => (vNE2 (flagIdx (gAdjB G w u0) (gAdjB G w u1)) : ℚ)) 580 (by
          intro w _; cases gAdjB G w u0 <;> cases gAdjB G w u1 <;> norm_num [flagIdx, vNE2])
      nlinarith
  calc
    (-3798701 : ℚ) * (Fintype.card V : ℚ) ^ 3
        ≤ ∑ u0 : V, ∑ _u1 ∈ univ.erase u0, (-(3798701 : ℚ) * (Fintype.card V : ℚ)) := by
          simp only [sum_const, nsmul_eq_mul]
          have h_er : ∀ u0 : V, ((univ.erase u0).card : ℚ) ≤ (Fintype.card V : ℚ) := fun u0 => by
            exact_mod_cast card_le_univ (univ.erase u0)
          have h_sum_er : ∑ u0 : V, ((univ.erase u0).card : ℚ) * (-(3798701 : ℚ) * (Fintype.card V : ℚ)) ≥
              ∑ _u0 : V, (Fintype.card V : ℚ) * (-(3798701 : ℚ) * (Fintype.card V : ℚ)) := by
            refine sum_le_sum fun u0 _ => ?_
            have := h_er u0
            nlinarith
          simp only [sum_const, card_univ, nsmul_eq_mul] at h_sum_er
          linarith
    _ ≤ ∑ u0 : V, ∑ u1 ∈ univ.erase u0,
          ∑ u2 ∈ (univ.erase u0).erase u1,
            ∑ u3 ∈ ((univ.erase u0).erase u1).erase u2, (sosVal G u0 u1 u2 u3 : ℚ) :=
        sum_le_sum fun u0 _ => sum_le_sum fun u1 hu1 => h_pair u0 u1 hu1

/-- Lower bound on the `K_3` degree-sum term over `inj4 V`: EXACTLY `≥ 0` (favorable sign!!). -/
lemma sum_inj4_k3Val_nonneg
    (hn : 4 ≤ Fintype.card V)
    (h_no : ∀ u v w : V, G.Adj u v → G.Adj v w → G.Adj u w →
      (G.degree u : ℚ) + (G.degree v : ℚ) + (G.degree w : ℚ) < (663 / 500 : ℚ) * (Fintype.card V : ℚ)) :
    0 ≤ ∑ t ∈ inj4 V, k3Val G t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  rw [sum_inj4_nested]
  refine sum_nonneg fun u0 _ => sum_nonneg fun u1 hu1 => sum_nonneg fun u2 hu2 => ?_
  by_cases htri : G.Adj u0 u1 ∧ G.Adj u1 u2 ∧ G.Adj u0 u2
  · rcases htri with ⟨h01, h12, h02⟩
    have h_cond : (gAdjB G u0 u1 && gAdjB G u1 u2 && gAdjB G u0 u2) = true := by
      simp [gAdjB, h01, h12, h02]
    simp only [k3Val, h_cond, ↓reduceIte, sum_sub_distrib, ← mul_sum, sum_add_distrib]
    set R := ((univ.erase u0).erase u1).erase u2
    have hR_card : (R.card : ℤ) = (Fintype.card V : ℤ) - 3 := by
      have hc : R.card = Fintype.card V - 3 := by
        rw [card_erase_of_mem hu2, card_erase_of_mem hu1, card_erase_of_mem (mem_univ u0), card_univ]
        omega
      rw [hc, Int.ofNat_sub (by omega)]; rfl
    -- For each `a ∈ {u0, u1, u2}`, ∑_{u3 ∈ R} b2i(gAdjB G u3 a) = G.degree a - 2!
    have h_deg_rem : ∀ a b c : V, a ≠ b → a ≠ c → b ≠ c → G.Adj a b → G.Adj a c →
        ∑ u3 ∈ ((univ.erase a).erase b).erase c, b2i (gAdjB G u3 a) = (G.degree a : ℤ) - 2 := by
      intro a b c hab hac hbc h_ab h_ac
      have h_eq_card : ∑ u3 ∈ ((univ.erase a).erase b).erase c, b2i (gAdjB G u3 a) =
          ((((univ.erase a).erase b).erase c).filter (fun u3 => G.Adj u3 a)).card := by
        simp only [b2i, gAdjB, decide_eq_true_eq]
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      rw [h_eq_card]
      have h_filt_eq : (((univ.erase a).erase b).erase c).filter (fun u3 => G.Adj u3 a) =
          ((G.neighborFinset a).erase b).erase c := by
        ext u3
        simp only [mem_filter, mem_erase, mem_univ, and_true, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨⟨hc', hb', _⟩, hadj⟩
          exact ⟨hc', hb', (G.adj_comm _ _).mp hadj⟩
        · rintro ⟨hc', hb', hadj⟩
          exact ⟨⟨hc', hb', (G.ne_of_adj hadj).symm⟩, (G.adj_comm _ _).mp hadj⟩
      rw [h_filt_eq]
      have hb_mem : b ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G a b).mpr h_ab
      have hc_mem : c ∈ (G.neighborFinset a).erase b :=
        mem_erase.mpr ⟨hbc.symm, (SimpleGraph.mem_neighborFinset G a c).mpr h_ac⟩
      have h_d2 : 2 ≤ G.degree a := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub : ({b, c} : Finset V) ⊆ G.neighborFinset a := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with hx | hx
          · rw [hx]; exact hb_mem
          · rw [hx]; exact (SimpleGraph.mem_neighborFinset G a c).mpr h_ac
        calc 2 = ({b, c} : Finset V).card := (card_pair hbc).symm
          _ ≤ (G.neighborFinset a).card := card_le_card hsub
      rw [card_erase_of_mem hc_mem, card_erase_of_mem hb_mem, SimpleGraph.card_neighborFinset_eq_degree]
      omega
    -- Rewrite `R` with symmetry of `erase`
    have hR0 : R = ((univ.erase u0).erase u1).erase u2 := rfl
    have hR1 : R = ((univ.erase u1).erase u0).erase u2 := by ext x; simp [R]; tauto
    have hR2 : R = ((univ.erase u2).erase u0).erase u1 := by ext x; simp [R]; tauto
    have hd0 : ∑ u3 ∈ R, b2i (gAdjB G u3 u0) = (G.degree u0 : ℤ) - 2 := by
      rw [hR0]; exact h_deg_rem u0 u1 u2 (G.ne_of_adj h01) (G.ne_of_adj h02) (G.ne_of_adj h12) h01 h02
    have hd1 : ∑ u3 ∈ R, b2i (gAdjB G u3 u1) = (G.degree u1 : ℤ) - 2 := by
      rw [hR1]; exact h_deg_rem u1 u0 u2 (G.ne_of_adj h01).symm (G.ne_of_adj h12) (G.ne_of_adj h02) ((G.adj_comm _ _).mp h01) h12
    have hd2 : ∑ u3 ∈ R, b2i (gAdjB G u3 u2) = (G.degree u2 : ℤ) - 2 := by
      rw [hR2]; exact h_deg_rem u2 u0 u1 (G.ne_of_adj h02).symm (G.ne_of_adj h12).symm (G.ne_of_adj h01) ((G.adj_comm _ _).mp h02) ((G.adj_comm _ _).mp h12)
    rw [sum_const, nsmul_eq_mul, hR_card, hd0, hd1, hd2]
    have hdeg_q := h_no u0 u1 u2 h01 h12 h02
    have hfav := favorable_triangle_degree_correction (663 / 500) (by norm_num) (Fintype.card V)
      (G.degree u0) (G.degree u1) (G.degree u2) (le_of_lt hdeg_q)
    -- `3145272 = 2372000 * (663 / 500)`!
    suffices hq : (0 : ℚ) ≤ ((Fintype.card V : ℚ) - 3) * 3145272 -
        2372000 * (((G.degree u0 : ℚ) - 2) + ((G.degree u1 : ℚ) - 2) + ((G.degree u2 : ℚ) - 2)) by
      exact_mod_cast hq
    linarith
  · have h_false : (gAdjB G u0 u1 && gAdjB G u1 u2 && gAdjB G u0 u2) = false := by
      unfold gAdjB
      by_cases h01 : G.Adj u0 u1 <;> by_cases h12 : G.Adj u1 u2 <;> by_cases h02 : G.Adj u0 u2 <;> simp_all
    simp [k3Val, h_false]

/-- Lower bound on the `K_2` edge-density multiplier over `inj4 V`: `≥ -1988100 * n^3`. -/
lemma sum_inj4_k2Val_ge
    (h_edges : (Fintype.card V) ^ 2 < 2 * ordEdgeCount G) :
    -1988100 * (Fintype.card V : ℤ) ^ 3 ≤ ∑ t ∈ inj4 V, k2Val G t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  -- Compare `∑_{t ∈ inj4 V}` with the product over ALL distinct pairs `(u0, u1)` and `(u2, u3)`.
  let P2 : Finset (V × V) := Finset.univ.filter fun p => p.1 ≠ p.2
  let fA (p : V × V) : ℤ := if gAdjB G p.1 p.2 then 1 else -1
  let fB (p : V × V) : ℤ := if gAdjB G p.1 p.2 then 100 else 497025
  -- Product of sums is ≥ 0 since ∑ fA = 2 * E_ord - n(n-1) > 0 and every fB ≥ 100 > 0!
  have h_sumA : 0 ≤ ∑ p ∈ P2, fA p := by
    have h_cardP2 : P2.card = Fintype.card V * Fintype.card V - Fintype.card V := by
      have h1 : P2.card = ∑ u : V, (univ.erase u).card := by
        unfold P2
        rw [card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1; ext v; simp [ne_comm]
      rw [h1]
      have h2 : ∑ u : V, (univ.erase u).card = Fintype.card V * (Fintype.card V - 1) := by
        have : ∀ u : V, (univ.erase u).card = Fintype.card V - 1 := fun u => by
          rw [card_erase_of_mem (mem_univ u), card_univ]
        simp_rw [this, sum_const, card_univ, smul_eq_mul]
      rw [h2, Nat.mul_sub_left_distrib, mul_one]
    have h_edgesP2 : (P2.filter fun p => G.Adj p.1 p.2).card = ordEdgeCount G := by
      have h_eqf : P2.filter (fun p => G.Adj p.1 p.2) = univ.filter (fun p : V × V => G.Adj p.1 p.2) := by
        ext p; simp only [P2, mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨G.ne_of_adj h, h⟩⟩
      rw [h_eqf, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
      unfold ordEdgeCount
      refine sum_congr rfl fun u _ => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_sum_ones, ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext v; simp [SimpleGraph.mem_neighborFinset]
    have h_evalA : ∑ p ∈ P2, fA p = 2 * (ordEdgeCount G : ℤ) - (P2.card : ℤ) := by
      have h_split : ∀ p ∈ P2, fA p = 2 * (if G.Adj p.1 p.2 then (1 : ℤ) else 0) - 1 := by
        intro p _; unfold fA gAdjB; by_cases h : G.Adj p.1 p.2 <;> simp [h]
      rw [sum_congr rfl h_split, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
      have h_cnt : ∑ p ∈ P2, (if G.Adj p.1 p.2 then (1 : ℤ) else 0) = (ordEdgeCount G : ℤ) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, h_edgesP2]
      rw [h_cnt]
    rw [h_evalA]
    have h_le : P2.card ≤ (Fintype.card V) ^ 2 := by
      rw [h_cardP2, sq]; exact Nat.sub_le _ _
    omega
  have h_sumB : 0 ≤ ∑ p ∈ P2, fB p :=
    sum_nonneg fun p _ => by unfold fB; split_ifs <;> norm_num
  have h_prod_nonneg : 0 ≤ (∑ p ∈ P2, fA p) * (∑ q ∈ P2, fB q) := mul_nonneg h_sumA h_sumB
  -- Express (∑ fA) * (∑ fB) = (∑ inj4 k2Val) + (∑ overlapping pairs fA*fB)
  let Disj : Finset ((V × V) × (V × V)) :=
    (P2 ×ˢ P2).filter fun pq =>
      pq.1.1 ≠ pq.2.1 ∧ pq.1.1 ≠ pq.2.2 ∧ pq.1.2 ≠ pq.2.1 ∧ pq.1.2 ≠ pq.2.2
  let Over : Finset ((V × V) × (V × V)) :=
    (P2 ×ˢ P2).filter fun pq =>
      ¬(pq.1.1 ≠ pq.2.1 ∧ pq.1.1 ≠ pq.2.2 ∧ pq.1.2 ≠ pq.2.1 ∧ pq.1.2 ≠ pq.2.2)
  have h_split_prod :
      (∑ p ∈ P2, fA p) * (∑ q ∈ P2, fB q) =
        (∑ pq ∈ Disj, fA pq.1 * fB pq.2) + (∑ pq ∈ Over, fA pq.1 * fB pq.2) := by
    rw [sum_mul_sum, ← sum_product']
    exact (sum_filter_add_sum_filter_not (P2 ×ˢ P2) _ _).symm
  have h_disj_eq : ∑ pq ∈ Disj, fA pq.1 * fB pq.2 = ∑ t ∈ inj4 V, k2Val G t.1 t.2.1 t.2.2.1 t.2.2.2 := by
    refine Finset.sum_bij (fun pq _ => (pq.1.1, pq.1.2, pq.2.1, pq.2.2)) ?_ ?_ ?_ ?_
    · intro pq hpq
      simp only [Disj, P2, mem_filter, mem_product, mem_univ, true_and] at hpq
      simp only [inj4, mem_filter, mem_univ, true_and]
      exact ⟨hpq.1.1, hpq.2.1, hpq.2.2.1, hpq.2.2.2.1, hpq.2.2.2.2, hpq.1.2⟩
    · intro pq1 _ pq2 _ h
      rcases pq1 with ⟨⟨a1,b1⟩,⟨c1,d1⟩⟩; rcases pq2 with ⟨⟨a2,b2⟩,⟨c2,d2⟩⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
    · intro t ht
      simp only [inj4, mem_filter, mem_univ, true_and] at ht
      refine ⟨((t.1, t.2.1), (t.2.2.1, t.2.2.2)), ?_, rfl⟩
      simp only [Disj, P2, mem_filter, mem_product, mem_univ, true_and]
      exact ⟨⟨ht.1, ht.2.2.2.2.2⟩, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1⟩
    · intro pq _; rfl
  -- Bound each overlapping term by 497025 and Over.card ≤ 4 * n^3!
  have h_over_bound : ∑ pq ∈ Over, fA pq.1 * fB pq.2 ≤ (Over.card : ℤ) * 497025 := by
    calc
      ∑ pq ∈ Over, fA pq.1 * fB pq.2 ≤ ∑ _pq ∈ Over, (497025 : ℤ) := by
        refine sum_le_sum fun pq _ => ?_
        unfold fA fB; split_ifs <;> norm_num
      _ = (Over.card : ℤ) * 497025 := by rw [sum_const, nsmul_eq_mul]
  have h_over_card : Over.card ≤ 4 * (Fintype.card V) ^ 3 := by
    -- Over is a subset of 4 sets of size ≤ n^3: {p.1=q.1}, {p.1=q.2}, {p.2=q.1}, {p.2=q.2}
    let U1 := (univ : Finset ((V × V) × (V × V))).filter fun pq => pq.1.1 = pq.2.1
    let U2 := (univ : Finset ((V × V) × (V × V))).filter fun pq => pq.1.1 = pq.2.2
    let U3 := (univ : Finset ((V × V) × (V × V))).filter fun pq => pq.1.2 = pq.2.1
    let U4 := (univ : Finset ((V × V) × (V × V))).filter fun pq => pq.1.2 = pq.2.2
    have h_sub : Over ⊆ U1 ∪ U2 ∪ U3 ∪ U4 := by
      intro pq hpq
      simp only [Over, mem_filter, mem_product, not_and_or, not_not] at hpq
      simp only [U1, U2, U3, U4, mem_union, mem_filter, mem_univ, true_and]
      tauto
    have h_c1 : U1.card ≤ (Fintype.card V) ^ 3 := by
      have h_eq : U1.card = Fintype.card (V × V × V) := by
        refine Finset.card_bij (fun pq _ => (pq.1.1, pq.1.2, pq.2.2)) ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro pq1 h1 pq2 h2 heq
          simp only [U1, mem_filter, mem_univ, true_and] at h1 h2
          rcases pq1 with ⟨⟨a1,b1⟩,⟨c1,d1⟩⟩; rcases pq2 with ⟨⟨a2,b2⟩,⟨c2,d2⟩⟩
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl⟩
          simp only at h1 h2; rw [← h1, ← h2]
        · intro t _; exact ⟨((t.1, t.2.1), (t.1, t.2.2)), by simp [U1], rfl⟩
      rw [h_eq, Fintype.card_prod, Fintype.card_prod]; ring_nf; exact le_rfl
    have h_c2 : U2.card ≤ (Fintype.card V) ^ 3 := by
      have h_eq : U2.card = Fintype.card (V × V × V) := by
        refine Finset.card_bij (fun pq _ => (pq.1.1, pq.1.2, pq.2.1)) ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro pq1 h1 pq2 h2 heq
          simp only [U2, mem_filter, mem_univ, true_and] at h1 h2
          rcases pq1 with ⟨⟨a1,b1⟩,⟨c1,d1⟩⟩; rcases pq2 with ⟨⟨a2,b2⟩,⟨c2,d2⟩⟩
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl⟩
          simp only at h1 h2; rw [← h1, ← h2]
        · intro t _; exact ⟨((t.1, t.2.1), (t.2.2, t.1)), by simp [U2], rfl⟩
      rw [h_eq, Fintype.card_prod, Fintype.card_prod]; ring_nf; exact le_rfl
    have h_c3 : U3.card ≤ (Fintype.card V) ^ 3 := by
      have h_eq : U3.card = Fintype.card (V × V × V) := by
        refine Finset.card_bij (fun pq _ => (pq.1.1, pq.1.2, pq.2.2)) ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro pq1 h1 pq2 h2 heq
          simp only [U3, mem_filter, mem_univ, true_and] at h1 h2
          rcases pq1 with ⟨⟨a1,b1⟩,⟨c1,d1⟩⟩; rcases pq2 with ⟨⟨a2,b2⟩,⟨c2,d2⟩⟩
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl⟩
          simp only at h1 h2; rw [← h1, ← h2]
        · intro t _; exact ⟨((t.1, t.2.1), (t.2.1, t.2.2)), by simp [U3], rfl⟩
      rw [h_eq, Fintype.card_prod, Fintype.card_prod]; ring_nf; exact le_rfl
    have h_c4 : U4.card ≤ (Fintype.card V) ^ 3 := by
      have h_eq : U4.card = Fintype.card (V × V × V) := by
        refine Finset.card_bij (fun pq _ => (pq.1.1, pq.1.2, pq.2.1)) ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro pq1 h1 pq2 h2 heq
          simp only [U4, mem_filter, mem_univ, true_and] at h1 h2
          rcases pq1 with ⟨⟨a1,b1⟩,⟨c1,d1⟩⟩; rcases pq2 with ⟨⟨a2,b2⟩,⟨c2,d2⟩⟩
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl⟩
          simp only at h1 h2; rw [← h1, ← h2]
        · intro t _; exact ⟨((t.1, t.2.1), (t.2.2, t.2.1)), by simp [U4], rfl⟩
      rw [h_eq, Fintype.card_prod, Fintype.card_prod]; ring_nf; exact le_rfl
    calc Over.card ≤ (U1 ∪ U2 ∪ U3 ∪ U4).card := card_le_card h_sub
      _ ≤ (U1 ∪ U2 ∪ U3).card + U4.card := card_union_le _ _
      _ ≤ (U1 ∪ U2).card + U3.card + U4.card := by gcongr; exact card_union_le _ _
      _ ≤ U1.card + U2.card + U3.card + U4.card := by gcongr; exact card_union_le _ _
      _ ≤ 4 * (Fintype.card V) ^ 3 := by omega
  have h_over_int : (Over.card : ℤ) ≤ 4 * (Fintype.card V : ℤ) ^ 3 := by exact_mod_cast h_over_card
  linarith

/--
**Main End-to-End Lean 4 Kernel Theorem (`N = 4` Certified Bound Beating Fan 1988):**
Every finite simple graph `G` on `n ≥ 42,000,000` vertices with `e(G) > n^2 / 4`
contains a triangle `(u, v, w)` whose degrees sum to at least `(663 / 500) * n = 1.326 * n`,
strictly beating Fan's (1988) bound `(21 / 16) * n = 1.3125 * n` with ZERO external trust!
-/
theorem erdos_1033_n4_end_to_end
    (hn : 42000000 ≤ Fintype.card V)
    (h_edges : (Fintype.card V) ^ 2 < 2 * ordEdgeCount G) :
    ∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ G.Adj u w ∧
      (663 / 500 : ℚ) * (Fintype.card V : ℚ) ≤
        (G.degree u : ℚ) + (G.degree v : ℚ) + (G.degree w : ℚ) := by
  refine master_flag_stability_transfer G (663 / 500) 3233 34720806
    (by norm_num) (by norm_num) h_edges ?_ ?_
  · intro h_no
    have h_master := sum_inj4_n4_le_zero G
    have h_tri := sum_inj4_triVal G
    have h_sos := sum_inj4_sosVal_ge G
    have h_k3 := sum_inj4_k3Val_nonneg G (by omega) h_no
    have h_k2 := sum_inj4_k2Val_ge G h_edges
    rw [h_tri] at h_master
    have h_int : 3233 * ((Fintype.card V : ℤ) - 3) * (ordTriangleCount G : ℤ) ≤
        17360403 * (Fintype.card V : ℤ) ^ 3 := by linarith
    have h_q : 3233 * ((Fintype.card V : ℚ) - 3) * (ordTriangleCount G : ℚ) ≤
        17360403 * (Fintype.card V : ℚ) ^ 3 := by exact_mod_cast h_int
    have hn_q : (42000000 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hn
    have h_half : (Fintype.card V : ℚ) / 2 ≤ (Fintype.card V : ℚ) - 3 := by linarith
    have h_T_nonneg : (0 : ℚ) ≤ (ordTriangleCount G : ℚ) := Nat.cast_nonneg _
    have h_mul : 3233 * ((Fintype.card V : ℚ) / 2) * (ordTriangleCount G : ℚ) ≤
        17360403 * (Fintype.card V : ℚ) ^ 3 := by nlinarith
    have hn_pos : (0 : ℚ) < (Fintype.card V : ℚ) := by linarith
    nlinarith
  · have hn_q : (42000000 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hn
    nlinarith

end FiniteGraphLiftN4

end Erdos1033
