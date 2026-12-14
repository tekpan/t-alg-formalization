/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.FirstSubconstituent

/-!
# Theorem 35.1 (ii): `dim E*₁TE*₁ ≤ 5`

For a `Q`-polynomial distance-regular graph (`QPolyData`) that is thin with respect to the
base vertex `x`, the algebra `E*₁TE*₁` has dimension at most `5`.

The key step (the quartic `Φ₂` is not identically zero and has the eigenvalues of `Ã` on
`E*₁V ∩ 𝟙^⊥` among its roots) was a gap in the notes until notes commit 8638e9c, whose new
Claim 5 closes it by the same argument.  The proof here follows Gavrilyuk–Koolen
(arXiv:1403.4027, §4) for `i = 2`:

* `E*₁AE*₂AE*₁ = (k-c₂)E*₁ + (a₁-c₂)Ã + (c₂-1)J̃ - Ã²` and
  `E*₁AE*₂A₃E*₁ = b₂(J̃ - Ã - E*₁)` (part A, counting);
* `E*₁A₃E*₂A₃E*₁ ∈ Span(J̃, E*₁, Ã, Ã²)` (part B, a graded form of Lemma 33.4 (i));
* for an eigenvector `w` of `Ã` in `E*₁V ∩ 𝟙^⊥`, `T(x)w` is irreducible, so thinness makes
  `E*₂Aw` and `E*₂A₃w` dependent and the Gram determinant vanishes (part C);
* the quartic is not the zero polynomial, so `Ã` has at most four eigenvalues on
  `E*₁V ∩ 𝟙^⊥`, which gives the bound (part D).
-/

set_option linter.unusedSectionVars false

open scoped Classical
open Matrix
open scoped Pointwise
open scoped ComplexOrder

noncomputable section

namespace Terwilliger

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} {x : X} {D : ℕ}

namespace QPolyData

variable {Y : DRGData G x D} (Q : QPolyData Y)

/-! ### Helpers for Part A -/

/-- `E*₁ A N = E*₁ A E*₀ N + E*₁ A E*₁ N + E*₁ A E*₂ N`. -/
theorem e1_adj_decomp_aux5A (hD : ∀ y, G.dist x y ≤ D) (hD2 : 2 ≤ D) (N : Matrix X X ℂ) :
    subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * N
      = subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 0 * N
        + subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1 * N
        + subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 2 * N := by
  calc subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * N
      = subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G
          * (∑ h ∈ Finset.range (D + 1), subconst (𝕜 := ℂ) G x h) * N := by
        rw [sum_subconst_eq_one G x D hD, Matrix.mul_one]
    _ = ∑ h ∈ Finset.range (D + 1),
          subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x h * N := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ h ∈ Finset.range 3,
          subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x h * N := by
        symm
        apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
        intro h _ hn
        rw [Finset.mem_range, not_lt] at hn
        rw [subconst_mul_adj_mul_subconst_eq_zero (Or.inr (by omega)), Matrix.zero_mul]
    _ = _ := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

/-- `E*₁ A E*₀ A E*₁ = J̃`. -/
theorem e1_adj_e0_adj_e1_aux5A (Y : DRGData G x D) :
    subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 0
        * (adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1) = Y.tildeJ := by
  have hre : subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 0
        * (adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1)
      = subconst (𝕜 := ℂ) G x 1 * (adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 0 * adj (𝕜 := ℂ) G)
        * subconst (𝕜 := ℂ) G x 1 := by
    simp only [Matrix.mul_assoc]
  rw [hre]
  ext u v
  rw [DRGData.subconst_one_mul_mul_subconst_one_apply, DRGData.tildeJ_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single x]
  · rw [mul_subconst_apply, SimpleGraph.dist_self]
    by_cases hu : G.dist x u = 1
    · by_cases hv : G.dist x v = 1
      · have hux : G.Adj u x := (SimpleGraph.dist_eq_one_iff_adj.mp hu).symm
        have hxv : G.Adj x v := SimpleGraph.dist_eq_one_iff_adj.mp hv
        simp [hu, hv, hux, hxv]
      · simp [hv]
    · simp [hu]
  · intro w _ hw
    rw [mul_subconst_apply]
    have : G.dist x w ≠ 0 := by
      intro h0
      exact hw ((Y.connected.dist_eq_zero_iff.mp h0).symm)
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- `E*₁ A E*₁ A E*₁ = Ã²`. -/
theorem e1_adj_e1_adj_e1_aux5A (Y : DRGData G x D) :
    subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1
        * (adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1) = Y.tildeA * Y.tildeA := by
  simp only [DRGData.tildeA, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (subconst (𝕜 := ℂ) G x 1) (subconst (𝕜 := ℂ) G x 1),
    subconst_mul_self]

/-- `E*₁ A₂ E*₁ = J̃ - E*₁ - Ã`. -/
theorem e1_dist2_e1_aux5A (Y : DRGData G x D) :
    subconst (𝕜 := ℂ) G x 1 * distMatrix (𝕜 := ℂ) G 2 * subconst (𝕜 := ℂ) G x 1
      = Y.tildeJ - subconst (𝕜 := ℂ) G x 1 - Y.tildeA := by
  rw [← DRGData.subconst_one_mul_sub_eq_distMatrix_two Y.connected]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, subconst_mul_self]
  rfl

/-- `b₀ = k`. -/
theorem bval_zero_eq_valency_aux5A (Y : DRGData G x D) : bval G x 0 = valency G x := by
  rw [bval_eq_bnum (Y.drg x) (SimpleGraph.dist_self (G := G) (v := x)), bnum, valency,
    SimpleGraph.neighborFinset_eq_filter]
  congr 1
  apply Finset.filter_congr
  intro z _
  rw [zero_add, SimpleGraph.dist_eq_one_iff_adj, and_self]

/-! ### Part A -/

include Q in
/-- `E*₁AE*₂AE*₁ = (k-c₂)E*₁ + (a₁-c₂)Ã + (c₂-1)J̃ - Ã²` (Gavrilyuk–Koolen, Lemma 4.5). -/
theorem e1_adj_e2_adj_e1 :
    subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G
        * subconst (𝕜 := ℂ) G x 1
      = ((valency G x : ℂ) - cval G x 2) • subconst (𝕜 := ℂ) G x 1
        + ((aval G x 1 : ℂ) - cval G x 2) • Y.tildeA + ((cval G x 2 : ℂ) - 1) • Y.tildeJ
        - Y.tildeA * Y.tildeA := by
  have key := e1_adj_decomp_aux5A Y.diam (by have := Y.hD; omega)
    (adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1)
  rw [e1_adj_e0_adj_e1_aux5A Y, e1_adj_e1_adj_e1_aux5A Y] at key
  have hAA := adj_mul_distMatrix (𝕜 := ℂ) (x := x) Y.connected Y.drg Q.hbi (i := 1) le_rfl
  simp only [Nat.sub_self, Nat.reduceAdd, distMatrix_zero G Y.connected, distMatrix_one] at hAA
  have hPA : subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * (adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1)
      = (bval G x 0 : ℂ) • subconst (𝕜 := ℂ) G x 1 + (aval G x 1 : ℂ) • Y.tildeA
        + (cval G x 2 : ℂ) • (Y.tildeJ - subconst (𝕜 := ℂ) G x 1 - Y.tildeA) := by
    rw [← e1_dist2_e1_aux5A Y, DRGData.tildeA]
    rw [show subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * (adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1)
        = subconst (𝕜 := ℂ) G x 1 * (adj (𝕜 := ℂ) G * adj (𝕜 := ℂ) G) * subconst (𝕜 := ℂ) G x 1
        by simp only [Matrix.mul_assoc], hAA]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      subconst_mul_self]
  rw [hPA, bval_zero_eq_valency_aux5A Y] at key
  have hL : subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G
        * subconst (𝕜 := ℂ) G x 1
      = subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 2
        * (adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1) := by
    simp only [Matrix.mul_assoc]
  rw [hL, eq_sub_of_add_eq' key.symm]
  module

include Q in
/-- `E*₁AE*₂A₃E*₁ = b₂(J̃ - Ã - E*₁)` (Gavrilyuk–Koolen, Lemma 4.4 for `i = 2`). -/
theorem e1_adj_e2_dist3_e1 :
    subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 2
        * distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 1
      = (bval G x 2 : ℂ) • (Y.tildeJ - Y.tildeA - subconst (𝕜 := ℂ) G x 1) := by
  have key := e1_adj_decomp_aux5A Y.diam (by have := Y.hD; omega)
    (distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 1)
  have h0 : subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 0
      * (distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 1) = 0 := by
    rw [show subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 0
        * (distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 1)
        = subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G
          * (subconst (𝕜 := ℂ) G x 0 * distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 1)
        by simp only [Matrix.mul_assoc],
      subconst_mul_distMatrix_mul_subconst_eq_zero_tri Y.connected (Or.inr (Or.inr (by norm_num))),
      Matrix.mul_zero]
  have h1 : subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1
      * (distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 1) = 0 := by
    rw [show subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1
        * (distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 1)
        = subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G
          * (subconst (𝕜 := ℂ) G x 1 * distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 1)
        by simp only [Matrix.mul_assoc],
      DRGData.subconst_one_mul_distMatrix_mul_subconst_one_eq_zero Y.connected le_rfl,
      Matrix.mul_zero]
  rw [h0, h1, zero_add, zero_add] at key
  have hA3 := adj_mul_distMatrix (𝕜 := ℂ) (x := x) Y.connected Y.drg Q.hbi (i := 3)
    (by norm_num)
  simp only [Nat.reduceSub, Nat.reduceAdd] at hA3
  have hL : subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 2
        * distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 1
      = subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 2
        * (distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 1) := by
    simp only [Matrix.mul_assoc]
  rw [hL, ← key]
  rw [show subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G
        * (distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 1)
      = subconst (𝕜 := ℂ) G x 1 * (adj (𝕜 := ℂ) G * distMatrix (𝕜 := ℂ) G 3)
        * subconst (𝕜 := ℂ) G x 1 by simp only [Matrix.mul_assoc], hA3]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [e1_dist2_e1_aux5A Y,
    DRGData.subconst_one_mul_distMatrix_mul_subconst_one_eq_zero Y.connected le_rfl,
    DRGData.subconst_one_mul_distMatrix_mul_subconst_one_eq_zero Y.connected (by norm_num)]
  module

include Q in
/-- The transpose of `e1_adj_e2_dist3_e1`. -/
theorem e1_dist3_e2_adj_e1 :
    subconst (𝕜 := ℂ) G x 1 * distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 2
        * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1
      = (bval G x 2 : ℂ) • (Y.tildeJ - Y.tildeA - subconst (𝕜 := ℂ) G x 1) := by
  have hT : subconst (𝕜 := ℂ) G x 1 * distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 2
        * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1
      = (subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 2
        * distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 1)ᵀ := by
    simp only [Matrix.transpose_mul, subconst_transpose, adj_transpose, distMatrix_transpose,
      Matrix.mul_assoc]
  rw [hT, Q.e1_adj_e2_dist3_e1, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_sub, DRGData.tildeJ_transpose, DRGData.tildeA_transpose, subconst_transpose]

include Q in
/-- `b₂ ≠ 0`, since the diameter is at least `3`. -/
theorem bval_two_ne_zero : bval G x 2 ≠ 0 := by
  obtain ⟨a, b, hab⟩ := Y.diamExact
  obtain ⟨z, hz⟩ := exists_dist_eq_of_dist_eq Y.connected hab (i := 3) Y.hD
  have hc := cnum_ne_zero_of_dist Y.connected (by norm_num : 1 ≤ 3) hz
  rw [cnum, Ne, Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty, not_not] at hc
  obtain ⟨y, hy⟩ := hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
  have hb : bnum G a y 2 ≠ 0 := by
    apply Finset.card_ne_zero_of_mem (a := z)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hz, hy.2.symm⟩
  rw [← (Q.hbi a x 2).1, bval_eq_bnum (Y.drg a) (by omega : G.dist a y = 2)]
  exact hb

/-- The graded piece `E*₁JM* + Q₀M + Q₁M + Q₀E₁M*`. -/
def S_aux5B : Submodule ℂ (Matrix X X ℂ) := R1 (Y := Y) ⊔ Q.R2 0 ⊔ Q.R2 1 ⊔ Q.R3 0

theorem R1_le_S_aux5B : R1 (Y := Y) ≤ Q.S_aux5B :=
  le_sup_left.trans (le_sup_left.trans le_sup_left)

theorem R2_zero_le_S_aux5B : Q.R2 0 ≤ Q.S_aux5B :=
  le_sup_right.trans (le_sup_left.trans le_sup_left)

theorem R2_one_le_S_aux5B : Q.R2 1 ≤ Q.S_aux5B :=
  le_sup_right.trans le_sup_left

theorem R3_zero_le_S_aux5B : Q.R3 0 ≤ Q.S_aux5B := le_sup_right

/-- `Q₀ Δ ⊆ S`. -/
theorem Qn_zero_mul_Delta_mem_aux5B : ∀ r ∈ Q.Delta, Q.Qn 0 * r ∈ Q.S_aux5B := by
  intro r hr
  have hle : Q.Delta ≤ mulLeftSub Q.S_aux5B (Q.Qn 0) := by
    refine sup_le (sup_le ?_ ?_) ?_
    · refine leftMulSpan_le (fun b hb => ?_)
      show Q.Qn 0 * (Q.E 1 * b) ∈ Q.S_aux5B
      rw [← mul_assoc]
      exact Q.R3_zero_le_S_aux5B (leftMulSpan_mem hb)
    · refine leftMulSpan_le (fun b hb => ?_)
      show Q.Qn 0 * (Q.E 1 * subconst (𝕜 := ℂ) G x 0 * b) ∈ Q.S_aux5B
      rw [← mul_assoc, ← mul_assoc, Q.Qn_E1_subconst_zero, Matrix.smul_mul]
      exact Q.R1_le_S_aux5B (Submodule.smul_mem _ _
        (R1_mul_M hb _ Fe_allOnes_subconst_zero_mem_R1))
    · refine leftMulSpan_le (fun b hb => ?_)
      show Q.Qn 0 * (Q.E 1 * subconst (𝕜 := ℂ) G x 1 * b) ∈ Q.S_aux5B
      rw [← mul_assoc, ← mul_assoc]
      have h : Q.Qn 0 * Q.E 1 * subconst (𝕜 := ℂ) G x 1 = Q.Qn (0 + 1) := (Q.Qn_succ 0).symm
      rw [h]
      exact Q.R2_one_le_S_aux5B (leftMulSpan_mem hb)
  exact hle hr

/-- `S` is closed under right multiplication by `A`. -/
theorem S_mul_adj_aux5B : ∀ r ∈ Q.S_aux5B, r * adj (𝕜 := ℂ) G ∈ Q.S_aux5B := by
  intro r hr
  have hR2 : ∀ n, Q.R2 n ≤ Q.S_aux5B → Q.R2 n ≤ mulRightSub Q.S_aux5B (adj (𝕜 := ℂ) G) := by
    intro n hn
    refine leftMulSpan_le (fun b hb => ?_)
    show Q.Qn n * b * adj (𝕜 := ℂ) G ∈ Q.S_aux5B
    rw [mul_assoc]
    exact hn (leftMulSpan_mem (MbSub_mul hb (adj_mem_MbSub G)))
  have hle : Q.S_aux5B ≤ mulRightSub Q.S_aux5B (adj (𝕜 := ℂ) G) := by
    refine sup_le (sup_le (sup_le ?_ (hR2 0 Q.R2_zero_le_S_aux5B))
      (hR2 1 Q.R2_one_le_S_aux5B)) ?_
    · intro m hm
      exact Q.R1_le_S_aux5B (R1_mul_adj m hm)
    · refine leftMulSpan_le (fun b hb => ?_)
      show Q.Qn 0 * Q.E 1 * b * adj (𝕜 := ℂ) G ∈ Q.S_aux5B
      have h : Q.Qn 0 * Q.E 1 * b * adj (𝕜 := ℂ) G
          = Q.Qn 0 * (Q.E 1 * b * adj (𝕜 := ℂ) G) := by
        simp only [mul_assoc]
      rw [h]
      exact Q.Qn_zero_mul_Delta_mem_aux5B _ (Q.E_one_mul_mem_Delta hb (adj_mem_MbSub G))
  exact hle hr

/-- `S` is closed under right multiplication by `M`. -/
theorem S_mul_M_aux5B {m : Matrix X X ℂ} (hm : m ∈ MbSub G) :
    ∀ r ∈ Q.S_aux5B, r * m ∈ Q.S_aux5B := by
  have hm' : m ∈ Algebra.adjoin ℂ {adj (𝕜 := ℂ) G} := hm
  clear hm
  induction hm' using Algebra.adjoin_induction with
  | mem z hz =>
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact Q.S_mul_adj_aux5B
  | algebraMap c =>
      intro r hr
      rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one]
      exact Submodule.smul_mem _ _ hr
  | add u v _ _ hu hv =>
      intro r hr; rw [Matrix.mul_add]; exact Submodule.add_mem _ (hu r hr) (hv r hr)
  | mul u v _ _ hu hv =>
      intro r hr; rw [← mul_assoc]; exact hv _ (hu r hr)

/-- `E*₁ m E*_h ∈ S`. -/
theorem Fe_mul_mul_subconst_mem_aux5B {m : Matrix X X ℂ} (hm : m ∈ MbSub G) (h : ℕ) :
    Y.Fe * m * subconst (𝕜 := ℂ) G x h ∈ Q.S_aux5B := by
  have hr := DRGData.eonemmstar Y.connected Q.hbi Q.thetaStar_injective Y.diamAll hm h
  have hle : DRGData.Rspan Y ≤ Q.S_aux5B := by
    refine sup_le (sup_le ?_ ?_) ?_
    · refine leftMulSpan_le (fun b hb => ?_)
      have h0 := Q.R2_zero_le_S_aux5B (leftMulSpan_mem (A₀ := Q.Qn 0) hb)
      rwa [Qn_zero] at h0
    · refine leftMulSpan_le (fun b hb => ?_)
      rw [DRGData.Jm_eq_allOnes Y.diamAll]
      exact Q.R1_le_S_aux5B (leftMulSpan_mem hb)
    · refine leftMulSpan_le (fun b hb => ?_)
      rw [← Q.E_one, Matrix.mul_smul, Matrix.smul_mul]
      refine Submodule.smul_mem _ _ ?_
      have h0 := Q.R3_zero_le_S_aux5B (leftMulSpan_mem (A₀ := Q.Qn 0 * Q.E 1) hb)
      rwa [Qn_zero] at h0
  exact hle hr

/-! ### Products in `Span(J̃, E*₁, Ã)` -/

/-- `Span(J̃, E*₁, Ã, Ã²)`. -/
abbrev L2_aux5B (Y : DRGData G x D) : Submodule ℂ (Matrix X X ℂ) :=
  Submodule.span ℂ ({Y.tildeJ, subconst (𝕜 := ℂ) G x 1, Y.tildeA, Y.tildeA * Y.tildeA} :
    Set (Matrix X X ℂ))

/-- `Span(J̃, E*₁, Ã)`. -/
abbrev L_aux5B (Y : DRGData G x D) : Submodule ℂ (Matrix X X ℂ) :=
  Submodule.span ℂ ({Y.tildeJ, subconst (𝕜 := ℂ) G x 1, Y.tildeA} : Set (Matrix X X ℂ))

theorem L_le_L2_aux5B : L_aux5B Y ≤ L2_aux5B Y := by
  refine Submodule.span_mono ?_
  intro z hz
  rcases hz with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))

theorem tildeJ_mem_L2_aux5B : Y.tildeJ ∈ L2_aux5B Y := Submodule.subset_span (Or.inl rfl)

theorem Fe_mem_L2_aux5B : subconst (𝕜 := ℂ) G x 1 ∈ L2_aux5B Y :=
  Submodule.subset_span (Or.inr (Or.inl rfl))

theorem tildeA_mem_L2_aux5B : Y.tildeA ∈ L2_aux5B Y :=
  Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl)))

theorem tildeA_sq_mem_L2_aux5B : Y.tildeA * Y.tildeA ∈ L2_aux5B Y :=
  Submodule.subset_span (Or.inr (Or.inr (Or.inr rfl)))

include Q in
theorem L_mul_L_aux5B {a b : Matrix X X ℂ} (ha : a ∈ L_aux5B Y) (hb : b ∈ L_aux5B Y) :
    a * b ∈ L2_aux5B Y := by
  obtain ⟨y, hy⟩ := Q.exists_adj
  have hgen : ∀ u ∈ ({Y.tildeJ, subconst (𝕜 := ℂ) G x 1, Y.tildeA} : Set (Matrix X X ℂ)),
      ∀ v ∈ ({Y.tildeJ, subconst (𝕜 := ℂ) G x 1, Y.tildeA} : Set (Matrix X X ℂ)),
      u * v ∈ L2_aux5B Y := by
    intro u hu v hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · rw [DRGData.tildeJ_mul_tildeJ]; exact Submodule.smul_mem _ _ tildeJ_mem_L2_aux5B
    · rw [(DRGData.tildeJ_mul_e1star Y).1]; exact tildeJ_mem_L2_aux5B
    · rw [DRGData.tildeJ_mul_tildeA Y hy]; exact Submodule.smul_mem _ _ tildeJ_mem_L2_aux5B
    · rw [(DRGData.tildeJ_mul_e1star Y).2]; exact tildeJ_mem_L2_aux5B
    · rw [subconst_mul_self]; exact Fe_mem_L2_aux5B
    · rw [(DRGData.tildeA_mul_e1star Y).2]; exact tildeA_mem_L2_aux5B
    · rw [DRGData.tildeA_mul_tildeJ Y hy]; exact Submodule.smul_mem _ _ tildeJ_mem_L2_aux5B
    · rw [(DRGData.tildeA_mul_e1star Y).1]; exact tildeA_mem_L2_aux5B
    · exact tildeA_sq_mem_L2_aux5B
  induction ha using Submodule.span_induction with
  | mem u hu =>
      induction hb using Submodule.span_induction with
      | mem v hv => exact hgen u hu v hv
      | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
      | add v w _ _ hv hw => rw [Matrix.mul_add]; exact Submodule.add_mem _ hv hw
      | smul c v _ hv => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ hv
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add u w _ _ hu hw => rw [Matrix.add_mul]; exact Submodule.add_mem _ hu hw
  | smul c u _ hu => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ hu

include Q in
/-- `E*₁ b E*₁ ∈ Span(J̃, E*₁, Ã)` for `b ∈ M` (Claim 1). -/
theorem Fe_mul_M_mul_Fe_mem_aux5B {b : Matrix X X ℂ} (hb : b ∈ MbSub G) :
    Y.Fe * b * Y.Fe ∈ L_aux5B Y := by
  have hspaneq := boseMesner_eq_span_distMatrix (x := x) Y.connected Y.drg Q.hbi D
    (by have := Y.hD; omega) Y.diamAll
  have hs : b ∈ Submodule.span ℂ (Set.range fun i : Fin (D + 1) => distMatrix (𝕜 := ℂ) G i) := by
    rw [← hspaneq]
    exact hb
  clear hb
  induction hs using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact DRGData.subconst_one_mul_distMatrix_mul_subconst_one_mem (G := G) (x := x) (Y := Y)
        Y.connected i
  | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact Submodule.zero_mem _
  | add u v _ _ hu hv =>
      rw [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu =>
      rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hu

theorem Qn_one_mem_L_aux5B : Q.Qn 1 ∈ L_aux5B Y := by
  have h : Q.Qn 1 = Y.Fe * Q.E 1 * Y.Fe := by
    rw [Qn, pow_one, mul_assoc]
  rw [h]
  exact Q.Fe_mul_M_mul_Fe_mem_aux5B (Q.E_mem 1)

/-- `S E*₁ ⊆ Span(J̃, E*₁, Ã, Ã²)`. -/
theorem S_mul_Fe_aux5B : ∀ r ∈ Q.S_aux5B, r * Y.Fe ∈ L2_aux5B Y := by
  have hspannb : NbSub G x = Submodule.span ℂ (Set.range (subconst (𝕜 := ℂ) G x)) :=
    NbSub_eq_span (G := G) (x := x) (D := D) Y.diam
  intro r hr
  have hle : Q.S_aux5B ≤ mulRightSub (L2_aux5B Y) Y.Fe := by
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · refine leftMulSpan_le (fun b hb => ?_)
      show Y.Fe * allOnes * b * Y.Fe ∈ L2_aux5B Y
      rw [hspannb] at hb
      induction hb using Submodule.span_induction with
      | mem z hz =>
          obtain ⟨h, rfl⟩ := hz
          have h1 := DRGData.Fe_mul_Jm_mul_estar_mul_Fe (Y := Y) Y.diamAll h
          rw [DRGData.Jm_eq_allOnes Y.diamAll] at h1
          rw [h1]
          split_ifs
          · exact tildeJ_mem_L2_aux5B
          · exact Submodule.zero_mem _
      | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact Submodule.zero_mem _
      | add u v _ _ hu hv =>
          rw [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hu hv
      | smul c u _ hu =>
          rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hu
    · refine leftMulSpan_le (fun b hb => ?_)
      show Q.Qn 0 * b * Y.Fe ∈ L2_aux5B Y
      rw [Qn_zero]
      exact L_le_L2_aux5B (Q.Fe_mul_M_mul_Fe_mem_aux5B hb)
    · refine leftMulSpan_le (fun b hb => ?_)
      show Q.Qn 1 * b * Y.Fe ∈ L2_aux5B Y
      have h1 : Q.Qn 1 * b * Y.Fe = Q.Qn 1 * (Y.Fe * b * Y.Fe) := by
        conv_lhs => rw [← Q.Qn_mul_Fe 1]
        simp only [mul_assoc]
      rw [h1]
      exact Q.L_mul_L_aux5B Q.Qn_one_mem_L_aux5B (Q.Fe_mul_M_mul_Fe_mem_aux5B hb)
    · refine leftMulSpan_le (fun b hb => ?_)
      show Q.Qn 0 * Q.E 1 * b * Y.Fe ∈ L2_aux5B Y
      rw [hspannb] at hb
      induction hb using Submodule.span_induction with
      | mem z hz =>
          obtain ⟨h, rfl⟩ := hz
          have h1 : subconst (𝕜 := ℂ) G x h * Y.Fe = if h = 1 then Y.Fe else 0 := by
            show subconst (𝕜 := ℂ) G x h * subconst (𝕜 := ℂ) G x 1 = _
            rw [subconst_mul_subconst]
            split_ifs with hh
            · rw [hh]; rfl
            · rfl
          rw [mul_assoc, h1]
          split_ifs
          · rw [← Q.Qn_succ]; exact L_le_L2_aux5B Q.Qn_one_mem_L_aux5B
          · rw [Matrix.mul_zero]; exact Submodule.zero_mem _
      | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact Submodule.zero_mem _
      | add u v _ _ hu hv =>
          rw [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hu hv
      | smul c u _ hu =>
          rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hu
  exact hle hr

include Q in
/-- **Claim 2** (for one dual idempotent): for `m, m' ∈ M`,
`E*₁ m E*_h m' E*₁ ∈ Span(J̃, E*₁, Ã, Ã²)`. -/
theorem e1_mul_subconst_mul_e1_mem {m m' : Matrix X X ℂ} (hm : m ∈ MbSub G)
    (hm' : m' ∈ MbSub G) (h : ℕ) :
    subconst (𝕜 := ℂ) G x 1 * m * subconst (𝕜 := ℂ) G x h * m' * subconst (𝕜 := ℂ) G x 1 ∈
      Submodule.span ℂ ({Y.tildeJ, subconst (𝕜 := ℂ) G x 1, Y.tildeA, Y.tildeA * Y.tildeA} :
        Set (Matrix X X ℂ)) := by
  have h1 := Q.Fe_mul_mul_subconst_mem_aux5B hm h
  have h2 := Q.S_mul_M_aux5B hm' _ h1
  exact Q.S_mul_Fe_aux5B _ h2

/-! ### Helpers for Part C -/

/-- `Ãⁿ w = ηⁿ w`. -/
theorem tildeA_pow_mulVec_aux5C {w : X → ℂ} {η : ℂ} (hwA : Y.tildeA *ᵥ w = η • w) (n : ℕ) :
    (Y.tildeA ^ n) *ᵥ w = η ^ n • w := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Matrix.one_mulVec, one_smul]
  | succ n ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, hwA, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
      mul_comm]

/-- Every matrix of `Span(Ãⁿ, J̃, E*₁)` maps `w` into `ℂ w`. -/
theorem span_mulVec_mem_aux5C {w : X → ℂ} {η : ℂ}
    (hw1 : subconst (𝕜 := ℂ) G x 1 *ᵥ w = w) (hwJ : Y.tildeJ *ᵥ w = 0)
    (hwA : Y.tildeA *ᵥ w = η • w) {M : Matrix X X ℂ}
    (hM : M ∈ Submodule.span ℂ ((fun n : ℕ => (Y.tildeA) ^ n) '' Set.univ
          ∪ ({Y.tildeJ, subconst (𝕜 := ℂ) G x 1} : Set (Matrix X X ℂ)))) :
    M *ᵥ w ∈ Submodule.span ℂ ({w} : Set (X → ℂ)) := by
  induction hM using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨n, -, rfl⟩ | hu
    · rw [tildeA_pow_mulVec_aux5C hwA n]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
    · rcases hu with rfl | hu
      · rw [hwJ]; exact Submodule.zero_mem _
      · rw [Set.mem_singleton_iff] at hu
        rw [hu, hw1]; exact Submodule.mem_span_singleton_self w
  | zero => rw [Matrix.zero_mulVec]; exact Submodule.zero_mem _
  | add u u' _ _ hu hu' => rw [Matrix.add_mulVec]; exact Submodule.add_mem _ hu hu'
  | smul c u _ hu => rw [Matrix.smul_mulVec]; exact Submodule.smul_mem _ _ hu

include Q in
/-- `E*₁ (T w) ⊆ ℂ w`. -/
theorem e1_mulVec_mem_aux5C {w : X → ℂ} {η : ℂ}
    (hw1 : subconst (𝕜 := ℂ) G x 1 *ᵥ w = w) (hwJ : Y.tildeJ *ᵥ w = 0)
    (hwA : Y.tildeA *ᵥ w = η • w) {v : X → ℂ} (hv : v ∈ cyclicModule G x w) :
    subconst (𝕜 := ℂ) G x 1 *ᵥ v ∈ Submodule.span ℂ ({w} : Set (X → ℂ)) := by
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, ha, rfl⟩ := hu
    have h : subconst (𝕜 := ℂ) G x 1 *ᵥ (a *ᵥ w)
        = (subconst (𝕜 := ℂ) G x 1 * a * subconst (𝕜 := ℂ) G x 1) *ᵥ w := by
      calc subconst (𝕜 := ℂ) G x 1 *ᵥ (a *ᵥ w)
          = subconst (𝕜 := ℂ) G x 1 *ᵥ (a *ᵥ (subconst (𝕜 := ℂ) G x 1 *ᵥ w)) := by rw [hw1]
        _ = (subconst (𝕜 := ℂ) G x 1 * a * subconst (𝕜 := ℂ) G x 1) *ᵥ w := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h]
    exact span_mulVec_mem_aux5C hw1 hwJ hwA (Q.e1star_te1star_span a ha)
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add u u' _ _ hu hu' => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu hu'
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ hu

/-! ### Part C -/

include Q in
/-- For an eigenvector `w` of `Ã` in `E*₁V` with `J̃w = 0`, the cyclic module `T(x)w` is
irreducible. -/
theorem cyclicModule_isIrreducible_of_eigen {w : X → ℂ} {η : ℂ} (hw0 : w ≠ 0)
    (hw1 : subconst (𝕜 := ℂ) G x 1 *ᵥ w = w) (hwJ : Y.tildeJ *ᵥ w = 0)
    (hwA : Y.tildeA *ᵥ w = η • w) :
    IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra (cyclicModule G x w) := by
  have hwW : w ∈ cyclicModule G x w := DRGData.qe_mem_cyclicModule w
  have hstabW := DRGData.qe_isStable_cyclicModule (G := G) (x := x) w
  have hE1 : subconst (𝕜 := ℂ) G x 1 ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
    subconst_mem_subconstituentAlgebra G x 1
  refine ⟨hstabW, ?_, ?_⟩
  · intro h
    rw [h, Submodule.mem_bot] at hwW
    exact hw0 hwW
  · intro U hUW hU hUne
    have hU' := isStable_orthCompl_subconstituent hU
    obtain ⟨u, huU, hu⟩ := cr_exists_orthogonal_decomp (U := U) w
    have hu'U : w - u ∈ orthCompl U := hu
    -- `E*₁ u = u`
    have hdiff : subconst (𝕜 := ℂ) G x 1 *ᵥ u - u
        = (w - u) - subconst (𝕜 := ℂ) G x 1 *ᵥ (w - u) := by
      rw [Matrix.mulVec_sub, hw1]; abel
    have hmem : subconst (𝕜 := ℂ) G x 1 *ᵥ u - u ∈ U ⊓ orthCompl U := by
      refine Submodule.mem_inf.mpr ⟨Submodule.sub_mem _ (hU _ hE1 u huU) huU, ?_⟩
      rw [hdiff]
      exact Submodule.sub_mem _ hu'U (hU' _ hE1 _ hu'U)
    rw [cr_inf_orthCompl_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
    have huspan : u ∈ Submodule.span ℂ ({w} : Set (X → ℂ)) := by
      rw [← hmem]; exact e1_mulVec_mem_aux5C Q hw1 hwJ hwA (hUW huU)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp huspan
    by_cases hc0 : c = 0
    · exfalso
      rw [hc0, zero_smul] at hc
      rw [← hc, sub_zero] at hu'U
      have hle : cyclicModule G x w ≤ orthCompl U :=
        DRGData.qe_cyclicModule_le_of_isStable hU' hu'U
      have hbot : U ≤ U ⊓ orthCompl U := le_inf le_rfl (hUW.trans hle)
      rw [cr_inf_orthCompl_eq_bot] at hbot
      exact hUne (le_bot_iff.mp hbot)
    · have hwU : w ∈ U := by
        have : w = c⁻¹ • u := by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
        rw [this]; exact Submodule.smul_mem _ _ huU
      exact le_antisymm hUW (DRGData.qe_cyclicModule_le_of_isStable hU hwU)

/-- `⟨B w, C w⟩ = ⟨w, (E*₁ B* C E*₁) w⟩` for `w ∈ E*₁V`. -/
theorem star_mulVec_dotProduct_aux5C {w : X → ℂ}
    (hw1 : subconst (𝕜 := ℂ) G x 1 *ᵥ w = w) (B C : Matrix X X ℂ) :
    star (B *ᵥ w) ⬝ᵥ (C *ᵥ w)
      = star w ⬝ᵥ ((subconst (𝕜 := ℂ) G x 1 * star B * C * subconst (𝕜 := ℂ) G x 1) *ᵥ w) := by
  calc star (B *ᵥ w) ⬝ᵥ (C *ᵥ w) = star w ⬝ᵥ (star B *ᵥ (C *ᵥ w)) :=
        star_mulVec_dotProduct_swap B w (C *ᵥ w)
    _ = star (subconst (𝕜 := ℂ) G x 1 *ᵥ w) ⬝ᵥ
          (star B *ᵥ (C *ᵥ (subconst (𝕜 := ℂ) G x 1 *ᵥ w))) := by rw [hw1]
    _ = star w ⬝ᵥ (subconst (𝕜 := ℂ) G x 1 *ᵥ
          (star B *ᵥ (C *ᵥ (subconst (𝕜 := ℂ) G x 1 *ᵥ w)))) := by
        rw [selfAdj_star_dotProduct (star_subconst (𝕜 := ℂ) G x 1)]
    _ = star w ⬝ᵥ ((subconst (𝕜 := ℂ) G x 1 * star B * C * subconst (𝕜 := ℂ) G x 1) *ᵥ w) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- `E*₁ (E*₂P)* (E*₂R) E*₁ = E*₁ P* E*₂ R E*₁`. -/
theorem e1_star_e2_aux5C (P R : Matrix X X ℂ) :
    subconst (𝕜 := ℂ) G x 1 * star (subconst (𝕜 := ℂ) G x 2 * P)
        * (subconst (𝕜 := ℂ) G x 2 * R) * subconst (𝕜 := ℂ) G x 1
      = subconst (𝕜 := ℂ) G x 1 * star P * subconst (𝕜 := ℂ) G x 2 * R
        * subconst (𝕜 := ℂ) G x 1 := by
  rw [star_mul, star_subconst]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (subconst (𝕜 := ℂ) G x 2) (subconst (𝕜 := ℂ) G x 2), subconst_mul_self]

/-- The action of a combination of `J̃, E*₁, Ã, Ã²` on `w`. -/
theorem comb_mulVec_aux5C {w : X → ℂ} {η : ℂ}
    (hw1 : subconst (𝕜 := ℂ) G x 1 *ᵥ w = w) (hwJ : Y.tildeJ *ᵥ w = 0)
    (hwA : Y.tildeA *ᵥ w = η • w) (cJ c0 c1 c2 : ℂ) :
    (cJ • Y.tildeJ + c0 • subconst (𝕜 := ℂ) G x 1 + c1 • Y.tildeA
        + c2 • (Y.tildeA * Y.tildeA)) *ᵥ w = (c0 + c1 * η + c2 * η ^ 2) • w := by
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hwA,
    Matrix.mulVec_smul, hw1, hwJ, smul_zero, zero_add]
  module

include Q in
/-- `‖E*₂A₃w‖² = p⁻⁻(η)‖w‖²`. -/
theorem minus_minus_norm {cJ c0 c1 c2 : ℂ}
    (hc : subconst (𝕜 := ℂ) G x 1 * distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 2
        * distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 1
      = cJ • Y.tildeJ + c0 • subconst (𝕜 := ℂ) G x 1 + c1 • Y.tildeA + c2 • (Y.tildeA * Y.tildeA))
    {w : X → ℂ} {η : ℂ} (hw1 : subconst (𝕜 := ℂ) G x 1 *ᵥ w = w) (hwJ : Y.tildeJ *ᵥ w = 0)
    (hwA : Y.tildeA *ᵥ w = η • w) :
    star ((subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 3) *ᵥ w)
        ⬝ᵥ ((subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 3) *ᵥ w)
      = (c0 + c1 * η + c2 * η ^ 2) * (star w ⬝ᵥ w) := by
  rw [star_mulVec_dotProduct_aux5C hw1, e1_star_e2_aux5C, star_distMatrix, hc,
    comb_mulVec_aux5C hw1 hwJ hwA, dotProduct_smul, smul_eq_mul]

include Q in
/-- `‖E*₂Aw‖² = p⁺⁺(η)‖w‖²`. -/
theorem plus_plus_norm_aux5C {w : X → ℂ} {η : ℂ} (hw1 : subconst (𝕜 := ℂ) G x 1 *ᵥ w = w)
    (hwJ : Y.tildeJ *ᵥ w = 0) (hwA : Y.tildeA *ᵥ w = η • w) :
    star ((subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G) *ᵥ w)
        ⬝ᵥ ((subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G) *ᵥ w)
      = (-η ^ 2 + ((aval G x 1 : ℂ) - cval G x 2) * η + ((valency G x : ℂ) - cval G x 2))
          * (star w ⬝ᵥ w) := by
  rw [star_mulVec_dotProduct_aux5C hw1, e1_star_e2_aux5C, star_adj, Q.e1_adj_e2_adj_e1]
  have h : (((valency G x : ℂ) - cval G x 2) • subconst (𝕜 := ℂ) G x 1
        + ((aval G x 1 : ℂ) - cval G x 2) • Y.tildeA + ((cval G x 2 : ℂ) - 1) • Y.tildeJ
        - Y.tildeA * Y.tildeA) *ᵥ w
      = (-η ^ 2 + ((aval G x 1 : ℂ) - cval G x 2) * η + ((valency G x : ℂ) - cval G x 2))
          • w := by
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, hwA, Matrix.mulVec_smul, hw1, hwJ, smul_zero, add_zero]
    module
  rw [h, dotProduct_smul, smul_eq_mul]

/-- The action of `b₂(J̃ - Ã - E*₁)` on `w`. -/
theorem mixed_mulVec_aux5C {w : X → ℂ} {η : ℂ} (hw1 : subconst (𝕜 := ℂ) G x 1 *ᵥ w = w)
    (hwJ : Y.tildeJ *ᵥ w = 0) (hwA : Y.tildeA *ᵥ w = η • w) :
    ((bval G x 2 : ℂ) • (Y.tildeJ - Y.tildeA - subconst (𝕜 := ℂ) G x 1)) *ᵥ w
      = (-(bval G x 2 : ℂ) * (η + 1)) • w := by
  simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, hwA, hw1, hwJ]
  module

include Q in
/-- `⟨E*₂Aw, E*₂A₃w⟩ = -b₂(η+1)‖w‖²`. -/
theorem plus_minus_aux5C {w : X → ℂ} {η : ℂ} (hw1 : subconst (𝕜 := ℂ) G x 1 *ᵥ w = w)
    (hwJ : Y.tildeJ *ᵥ w = 0) (hwA : Y.tildeA *ᵥ w = η • w) :
    star ((subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G) *ᵥ w)
        ⬝ᵥ ((subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 3) *ᵥ w)
      = (-(bval G x 2 : ℂ) * (η + 1)) * (star w ⬝ᵥ w) := by
  rw [star_mulVec_dotProduct_aux5C hw1, e1_star_e2_aux5C, star_adj, Q.e1_adj_e2_dist3_e1,
    mixed_mulVec_aux5C hw1 hwJ hwA, dotProduct_smul, smul_eq_mul]

include Q in
/-- `⟨E*₂A₃w, E*₂Aw⟩ = -b₂(η+1)‖w‖²`. -/
theorem minus_plus_aux5C {w : X → ℂ} {η : ℂ} (hw1 : subconst (𝕜 := ℂ) G x 1 *ᵥ w = w)
    (hwJ : Y.tildeJ *ᵥ w = 0) (hwA : Y.tildeA *ᵥ w = η • w) :
    star ((subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 3) *ᵥ w)
        ⬝ᵥ ((subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G) *ᵥ w)
      = (-(bval G x 2 : ℂ) * (η + 1)) * (star w ⬝ᵥ w) := by
  rw [star_mulVec_dotProduct_aux5C hw1, e1_star_e2_aux5C, star_distMatrix,
    Q.e1_dist3_e2_adj_e1, mixed_mulVec_aux5C hw1 hwJ hwA, dotProduct_smul, smul_eq_mul]

/-- Two vectors of a line have vanishing Gram determinant. -/
theorem gram_aux5C {p q : X → ℂ} (h : p = 0 ∨ ∃ c : ℂ, q = c • p) :
    (star p ⬝ᵥ p) * (star q ⬝ᵥ q) = (star p ⬝ᵥ q) * (star q ⬝ᵥ p) := by
  rcases h with rfl | ⟨c, rfl⟩
  · simp
  · simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring

include Q in
/-- **The quartic of Theorem 35.1 (i)**, at `i = 2`: thinness forces
`p⁺⁺(η)p⁻⁻(η) = (p⁺⁻(η))²` at every eigenvalue `η` of `Ã` on `E*₁V ∩ 𝟙^⊥`, where
`p⁺⁺(λ) = -λ² + (a₁-c₂)λ + (k-c₂)`, `p⁺⁻(λ) = -b₂(λ+1)` and `p⁻⁻(λ) = c₀ + c₁λ + c₂λ²`. -/
theorem quartic_eq_zero (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {cJ c0 c1 c2 : ℂ}
    (hc : subconst (𝕜 := ℂ) G x 1 * distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 2
        * distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 1
      = cJ • Y.tildeJ + c0 • subconst (𝕜 := ℂ) G x 1 + c1 • Y.tildeA + c2 • (Y.tildeA * Y.tildeA))
    {w : X → ℂ} {η : ℂ} (hw0 : w ≠ 0)
    (hw1 : subconst (𝕜 := ℂ) G x 1 *ᵥ w = w) (hwJ : Y.tildeJ *ᵥ w = 0)
    (hwA : Y.tildeA *ᵥ w = η • w) :
    (-η ^ 2 + ((aval G x 1 : ℂ) - cval G x 2) * η + ((valency G x : ℂ) - cval G x 2))
        * (c0 + c1 * η + c2 * η ^ 2) - (bval G x 2 : ℂ) ^ 2 * (η + 1) ^ 2 = 0 := by
  set W := cyclicModule G x w with hWdef
  have hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W :=
    cyclicModule_isIrreducible_of_eigen Q hw0 hw1 hwJ hwA
  have hfr := hthin W hirr 2
  have hwW : w ∈ W := DRGData.qe_mem_cyclicModule w
  have hstab := DRGData.qe_isStable_cyclicModule (G := G) (x := x) w
  have hA : adj (𝕜 := ℂ) G ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
    adj_mem_subconstituentAlgebra G x
  have hA3 : distMatrix (𝕜 := ℂ) G 3 ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
    boseMesner_le_subconstituentAlgebra G x
      (distMatrix_mem_boseMesner (x := x) Y.connected Y.drg Q.hbi 3)
  set p := (subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G) *ᵥ w with hp
  set q := (subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 3) *ᵥ w with hq
  have hpW : p ∈ subconstImage (𝕜 := ℂ) G x 2 W := by
    refine (mem_matImage).mpr ⟨adj (𝕜 := ℂ) G *ᵥ w, hstab _ hA w hwW, ?_⟩
    rw [hp, Matrix.mulVec_mulVec]
  have hqW : q ∈ subconstImage (𝕜 := ℂ) G x 2 W := by
    refine (mem_matImage).mpr ⟨distMatrix (𝕜 := ℂ) G 3 *ᵥ w, hstab _ hA3 w hwW, ?_⟩
    rw [hq, Matrix.mulVec_mulVec]
  have hdep : p = 0 ∨ ∃ c : ℂ, q = c • p := by
    by_cases hp0 : p = 0
    · exact Or.inl hp0
    · exact Or.inr (exists_smul_of_finrank_le_one_complex hfr hpW hqW hp0)
  have hgram := gram_aux5C hdep
  rw [plus_plus_norm_aux5C Q hw1 hwJ hwA, minus_minus_norm Q hc hw1 hwJ hwA,
    plus_minus_aux5C Q hw1 hwJ hwA, minus_plus_aux5C Q hw1 hwJ hwA] at hgram
  have hn : star w ⬝ᵥ w ≠ 0 := fun h => hw0 (cr_star_dotProduct_self_eq_zero h)
  have hn2 : (star w ⬝ᵥ w) ^ 2 ≠ 0 := pow_ne_zero 2 hn
  have key : ((-η ^ 2 + ((aval G x 1 : ℂ) - cval G x 2) * η + ((valency G x : ℂ) - cval G x 2))
        * (c0 + c1 * η + c2 * η ^ 2) - (bval G x 2 : ℂ) ^ 2 * (η + 1) ^ 2)
        * (star w ⬝ᵥ w) ^ 2 = 0 := by
    linear_combination hgram
  exact (mul_eq_zero.mp key).resolve_right hn2

/-- `E*₁T(x)E*₁` as a subspace of `Mat_X(ℂ)`. -/
def e1TE1 : Submodule ℂ (Matrix X X ℂ) :=
  Submodule.span ℂ ((fun a : Matrix X X ℂ => subconst (𝕜 := ℂ) G x 1 * a * subconst (𝕜 := ℂ) G x 1)
    '' ((subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra : Set (Matrix X X ℂ)))

/-! ### Generic helpers -/

/-- A polynomial in `M` acts on an eigenvector of `M` by its value at the eigenvalue. -/
theorem aeval_mulVec_of_eigen_aux5D {M : Matrix X X ℂ} {w : X → ℂ} {η : ℂ}
    (hw : M *ᵥ w = η • w) (p : Polynomial ℂ) :
    Polynomial.aeval M p *ᵥ w = p.eval η • w := by
  have hpow : ∀ n : ℕ, M ^ n *ᵥ w = η ^ n • w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mulVec_mulVec, hw, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mulVec, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_mulVec, hpow, smul_smul]

/-- A matrix killing an orthonormal eigenbasis of a Hermitian matrix is zero. -/
theorem eq_zero_of_mulVec_eigenvectorBasis_aux5D {A M : Matrix X X ℂ} (hA : A.IsHermitian)
    (h : ∀ j, M *ᵥ ⇑(hA.eigenvectorBasis j) = 0) : M = 0 := by
  set U : Matrix X X ℂ := (hA.eigenvectorUnitary : Matrix X X ℂ) with hU
  have hMU : M * U = 0 := by
    ext i j
    have := congrFun (h j) i
    rw [Matrix.mul_apply, Matrix.zero_apply]
    simpa [U, Matrix.mulVec, dotProduct] using this
  calc M = M * (U * star U) := by
        rw [Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2, mul_one]
    _ = 0 := by rw [← mul_assoc, hMU, zero_mul]

/-- If `p(A) P = 0` with `p ≠ 0` of degree `≤ 4`, every `AⁿP` lies in `Span{AⁱP | i < 4}`. -/
theorem pow_mul_mem_span_aux5D {A P : Matrix X X ℂ} {p : Polynomial ℂ} (hp : p ≠ 0)
    (hdeg : p.natDegree ≤ 4) (hann : Polynomial.aeval A p * P = 0) (n : ℕ) :
    A ^ n * P ∈ Submodule.span ℂ (Set.range fun i : Fin 4 => A ^ (i : ℕ) * P) := by
  classical
  set d := p.natDegree with hd
  have hmono : Submodule.span ℂ (Set.range fun i : Fin d => A ^ (i : ℕ) * P)
      ≤ Submodule.span ℂ (Set.range fun i : Fin 4 => A ^ (i : ℕ) * P) := by
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i, by omega⟩, rfl⟩
  refine hmono ?_
  have hc : p.coeff d ≠ 0 := by
    rw [hd, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
  have hsum : ∑ i ∈ Finset.range (d + 1), p.coeff i • (A ^ i * P) = 0 := by
    rw [← hann, Polynomial.aeval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [smul_mul_assoc]
  have hsum' : (∑ i ∈ Finset.range d, p.coeff i • (A ^ i * P)) + p.coeff d • (A ^ d * P) = 0 := by
    rw [← hsum, Finset.sum_range_succ]
  have hstep : p.coeff d • (A ^ d * P) = -(∑ i ∈ Finset.range d, p.coeff i • (A ^ i * P)) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hsum'
  have hdmem : A ^ d * P ∈ Submodule.span ℂ (Set.range fun i : Fin d => A ^ (i : ℕ) * P) := by
    have h1 : A ^ d * P = (p.coeff d)⁻¹ • (p.coeff d • (A ^ d * P)) := by
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [h1, hstep]
    refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ ?_))
    intro i hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩)
  have hclos : ∀ y ∈ Submodule.span ℂ (Set.range fun i : Fin d => A ^ (i : ℕ) * P),
      A * y ∈ Submodule.span ℂ (Set.range fun i : Fin d => A ^ (i : ℕ) * P) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      show A * (A ^ (i : ℕ) * P) ∈ Submodule.span ℂ (Set.range fun i : Fin d => A ^ (i : ℕ) * P)
      rw [← mul_assoc, ← pow_succ']
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with h | h
      · exact Submodule.subset_span ⟨⟨(i : ℕ) + 1, h⟩, rfl⟩
      · rw [show (i : ℕ) + 1 = d by omega]; exact hdmem
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add u v _ _ hu hv => rw [mul_add]; exact Submodule.add_mem _ hu hv
    | smul c u _ hu => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ hu
  rcases Nat.lt_or_ge n d with hn | hn
  · exact Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = d + k := ⟨n - d, by omega⟩
    clear hn
    induction k with
    | zero => simpa using hdmem
    | succ k ihk =>
      rw [show d + (k + 1) = (d + k) + 1 by omega, pow_succ', mul_assoc]
      exact hclos _ ihk

/-! ### Facts about `Ã`, `J̃` and `P = E*₁ - k⁻¹J̃` -/

/-- `Ã` is Hermitian. -/
theorem tildeA_isHermitian_aux5D (Y : DRGData G x D) : Y.tildeA.IsHermitian := by
  rw [Matrix.isHermitian_iff_isSelfAdjoint]
  show star Y.tildeA = Y.tildeA
  rw [DRGData.tildeA, star_mul, star_mul, star_subconst, star_adj, mul_assoc]

include Q in
theorem valency_ne_zero_aux5D : (valency G x : ℂ) ≠ 0 := by
  obtain ⟨y, hy⟩ := Q.exists_adj
  have : 0 < valency G x := Finset.card_pos.mpr ⟨y, by simpa using hy⟩
  exact_mod_cast this.ne'

include Q in
theorem tildeJA_aux5D :
    Y.tildeJ * Y.tildeA = (aval G x 1 : ℂ) • Y.tildeJ ∧
      Y.tildeA * Y.tildeJ = (aval G x 1 : ℂ) • Y.tildeJ ∧
      ∀ n : ℕ, Y.tildeA ^ n * Y.tildeJ = ((aval G x 1 : ℂ) ^ n) • Y.tildeJ := by
  obtain ⟨y, hy⟩ := Q.exists_adj
  have hd : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hy
  rw [aval_eq_anum (Y.drg x) hd]
  exact ⟨DRGData.tildeJ_mul_tildeA Y hy, DRGData.tildeA_mul_tildeJ Y hy,
    DRGData.tildeA_pow_mul_tildeJ Y hy⟩

/-- `P = E*₁ - k⁻¹J̃`. -/
def Pm_aux5D (Y : DRGData G x D) : Matrix X X ℂ :=
  subconst (𝕜 := ℂ) G x 1 - (valency G x : ℂ)⁻¹ • Y.tildeJ

include Q in
theorem Pm_facts_aux5D :
    Y.tildeJ * Pm_aux5D Y = 0 ∧ subconst (𝕜 := ℂ) G x 1 * Pm_aux5D Y = Pm_aux5D Y ∧
      Y.tildeA * Pm_aux5D Y = Pm_aux5D Y * Y.tildeA := by
  have hk := Q.valency_ne_zero_aux5D
  obtain ⟨hJA, hAJ, -⟩ := Q.tildeJA_aux5D
  have hJJ := DRGData.tildeJ_mul_tildeJ Y
  have hJE := DRGData.tildeJ_mul_e1star Y
  have hAE := DRGData.tildeA_mul_e1star Y
  have hEE := subconst_mul_self (𝕜 := ℂ) G x 1
  refine ⟨?_, ?_, ?_⟩
  · rw [Pm_aux5D, Matrix.mul_sub, Matrix.mul_smul, hJJ, hJE.1, smul_smul, inv_mul_cancel₀ hk,
      one_smul, sub_self]
  · rw [Pm_aux5D, Matrix.mul_sub, Matrix.mul_smul, hEE, hJE.2]
  · rw [Pm_aux5D, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hAE.1,
      hAE.2, hJA, hAJ]

theorem e1_eq_aux5D (Y : DRGData G x D) :
    subconst (𝕜 := ℂ) G x 1 = (valency G x : ℂ)⁻¹ • Y.tildeJ + Pm_aux5D Y := by
  rw [Pm_aux5D, add_sub_cancel]

/-! ### The coefficients of Part B -/

include Q in
theorem exists_coeffs_aux5D : ∃ cJ c0 c1 c2 : ℂ,
    subconst (𝕜 := ℂ) G x 1 * distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 2
        * distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 1
      = cJ • Y.tildeJ + c0 • subconst (𝕜 := ℂ) G x 1 + c1 • Y.tildeA
        + c2 • (Y.tildeA * Y.tildeA) := by
  have h3 : distMatrix (𝕜 := ℂ) G 3 ∈ MbSub G :=
    mem_MbSub.mpr (distMatrix_mem_boseMesner (x := x) Y.connected Y.drg Q.hbi 3)
  have hmem := Q.e1_mul_subconst_mul_e1_mem h3 h3 2
  obtain ⟨cJ, z1, hz1, hz1eq⟩ := Submodule.mem_span_insert.mp hmem
  obtain ⟨c0, z2, hz2, hz2eq⟩ := Submodule.mem_span_insert.mp hz1
  obtain ⟨c1, z3, hz3, hz3eq⟩ := Submodule.mem_span_insert.mp hz2
  obtain ⟨c2, hz3eq'⟩ := Submodule.mem_span_singleton.mp hz3
  refine ⟨cJ, c0, c1, c2, ?_⟩
  rw [hz1eq, hz2eq, hz3eq, ← hz3eq']
  abel

/-! ### The annihilating polynomial -/

/-- The expanded quartic. -/
def quartic_aux5D (s t B c0 c1 c2 : ℂ) : Polynomial ℂ :=
  Polynomial.C (-c2) * Polynomial.X ^ 4 + Polynomial.C (s * c2 - c1) * Polynomial.X ^ 3
    + Polynomial.C (t * c2 + s * c1 - c0 - B) * Polynomial.X ^ 2
    + Polynomial.C (t * c1 + s * c0 - 2 * B) * Polynomial.X ^ 1 + Polynomial.C (t * c0 - B)

theorem quartic_eval_aux5D (s t b c0 c1 c2 η : ℂ) :
    (quartic_aux5D s t (b ^ 2) c0 c1 c2).eval η
      = (-η ^ 2 + s * η + t) * (c0 + c1 * η + c2 * η ^ 2) - b ^ 2 * (η + 1) ^ 2 := by
  simp only [quartic_aux5D, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  ring

theorem quartic_natDegree_aux5D (s t B c0 c1 c2 : ℂ) :
    (quartic_aux5D s t B c0 c1 c2).natDegree ≤ 4 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  have h4 : N ≠ 4 := by omega
  have h3 : N ≠ 3 := by omega
  have h2 : N ≠ 2 := by omega
  have h1 : N ≠ 1 := by omega
  have h0 : N ≠ 0 := by omega
  simp only [quartic_aux5D, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C, h4, h3, h2, h1, h0, ite_false, add_zero]

theorem quartic_eq_zero_coeffs_aux5D {s t B c0 c1 c2 : ℂ}
    (h : quartic_aux5D s t B c0 c1 c2 = 0) : c2 = 0 ∧ c1 = 0 ∧ c0 = -B := by
  have e4 := congrArg (fun q : Polynomial ℂ => q.coeff 4) h
  have e3 := congrArg (fun q : Polynomial ℂ => q.coeff 3) h
  have e2 := congrArg (fun q : Polynomial ℂ => q.coeff 2) h
  simp only [quartic_aux5D, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C, Polynomial.coeff_zero] at e4 e3 e2
  norm_num at e4 e3 e2
  have hc2 : c2 = 0 := e4
  have hc1 : c1 = 0 := by rw [hc2] at e3; linear_combination -e3
  refine ⟨hc2, hc1, ?_⟩
  rw [hc2, hc1] at e2
  linear_combination -e2

include Q in
theorem exists_annihilator_aux5D (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ p.natDegree ≤ 4 ∧
      Polynomial.aeval Y.tildeA p * Pm_aux5D Y = 0 := by
  obtain ⟨cJ, c0, c1, c2, hc⟩ := Q.exists_coeffs_aux5D
  obtain ⟨hJP, hEP, hAP⟩ := Q.Pm_facts_aux5D
  have hA := tildeA_isHermitian_aux5D Y
  set P := Pm_aux5D Y with hPdef
  -- the eigenvector data
  have heig : ∀ j, Y.tildeA *ᵥ (P *ᵥ ⇑(hA.eigenvectorBasis j))
      = ((hA.eigenvalues j : ℝ) : ℂ) • (P *ᵥ ⇑(hA.eigenvectorBasis j)) := by
    intro j
    have hv := hA.mulVec_eigenvectorBasis j
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hv
    rw [mulVec_mulVec, hAP, ← mulVec_mulVec, hv, mulVec_smul]
    rfl
  have he1 : ∀ j, subconst (𝕜 := ℂ) G x 1 *ᵥ (P *ᵥ ⇑(hA.eigenvectorBasis j))
      = P *ᵥ ⇑(hA.eigenvectorBasis j) := by
    intro j
    rw [mulVec_mulVec, hEP]
  have hJ : ∀ j, Y.tildeJ *ᵥ (P *ᵥ ⇑(hA.eigenvectorBasis j)) = 0 := by
    intro j
    rw [mulVec_mulVec, hJP, zero_mulVec]
  set T := quartic_aux5D ((aval G x 1 : ℂ) - cval G x 2) ((valency G x : ℂ) - cval G x 2)
    ((bval G x 2 : ℂ) ^ 2) c0 c1 c2 with hTdef
  by_cases hT : T = 0
  · -- `T = 0` forces `P = 0`
    obtain ⟨hc2, hc1, hc0⟩ := quartic_eq_zero_coeffs_aux5D hT
    refine ⟨1, one_ne_zero, by simp, ?_⟩
    rw [map_one, one_mul]
    apply eq_zero_of_mulVec_eigenvectorBasis_aux5D hA
    intro j
    by_contra hw0
    have hnorm := Q.minus_minus_norm hc (he1 j) (hJ j) (heig j)
    rw [hc2, hc1, hc0] at hnorm
    set w := P *ᵥ ⇑(hA.eigenvectorBasis j)
    set u := (subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 3) *ᵥ w
    have hu : 0 ≤ star u ⬝ᵥ u := dotProduct_star_self_nonneg u
    have hw : 0 < star w ⬝ᵥ w := dotProduct_star_self_pos_iff.mpr hw0
    have hb : (0 : ℝ) < (bval G x 2 : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero Q.bval_two_ne_zero
    rw [Complex.le_def] at hu
    rw [Complex.lt_def] at hw
    have hre := congrArg Complex.re hnorm
    simp only [zero_mul, add_zero, Complex.mul_re, Complex.neg_re, Complex.neg_im] at hre
    have hbre : ((bval G x 2 : ℂ) ^ 2).re = (bval G x 2 : ℝ) ^ 2 := by
      norm_cast
    have hbim : ((bval G x 2 : ℂ) ^ 2).im = 0 := by
      norm_cast
    rw [hbre, hbim] at hre
    simp only [Complex.zero_re] at hu
    nlinarith [hu.1, hw.1, mul_pos (pow_pos hb 2) hw.1]
  · refine ⟨T, hT, quartic_natDegree_aux5D _ _ _ _ _ _, ?_⟩
    apply eq_zero_of_mulVec_eigenvectorBasis_aux5D hA
    intro j
    rw [← mulVec_mulVec, aeval_mulVec_of_eigen_aux5D (heig j)]
    by_cases hw0 : P *ᵥ ⇑(hA.eigenvectorBasis j) = 0
    · rw [hw0, smul_zero]
    · have hq := Q.quartic_eq_zero hthin hc hw0 (he1 j) (hJ j) (heig j)
      rw [hTdef, quartic_eval_aux5D, hq, zero_smul]

/-! ### Part D -/

include Q in
/-- **Theorem 35.1 (ii)**, span form: `dim Span(J̃, E*₁, Ã, Ã², …) ≤ 5` (powers `Ãⁿ`,
`n ≥ 1`; the identity `Ã⁰ = 1` is not in `E*₁TE*₁`). -/
theorem dim_e1star_te1star_le_five (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W) :
    Module.finrank ℂ (Submodule.span ℂ ((fun n : ℕ => (Y.tildeA) ^ (n + 1)) '' Set.univ
      ∪ ({Y.tildeJ, subconst (𝕜 := ℂ) G x 1} : Set (Matrix X X ℂ)))) ≤ 5 := by
  obtain ⟨p, hp, hdeg, hann⟩ := Q.exists_annihilator_aux5D hthin
  obtain ⟨-, -, hpowJ⟩ := Q.tildeJA_aux5D
  set P := Pm_aux5D Y with hPdef
  set f : Option (Fin 4) → Matrix X X ℂ :=
    fun o => o.elim Y.tildeJ (fun i => Y.tildeA ^ (i : ℕ) * P) with hf
  have hJmem : Y.tildeJ ∈ Submodule.span ℂ (Set.range f) :=
    Submodule.subset_span ⟨none, rfl⟩
  have hPmem : ∀ n : ℕ, Y.tildeA ^ n * P ∈ Submodule.span ℂ (Set.range f) := by
    intro n
    refine Submodule.span_mono ?_ (pow_mul_mem_span_aux5D hp hdeg hann n)
    rintro _ ⟨i, rfl⟩
    exact ⟨some i, rfl⟩
  have hle : Submodule.span ℂ ((fun n : ℕ => (Y.tildeA) ^ (n + 1)) '' Set.univ
      ∪ ({Y.tildeJ, subconst (𝕜 := ℂ) G x 1} : Set (Matrix X X ℂ)))
      ≤ Submodule.span ℂ (Set.range f) := by
    rw [Submodule.span_le]
    rintro M (⟨n, -, rfl⟩ | hM)
    · have heq : Y.tildeA ^ (n + 1)
          = ((valency G x : ℂ)⁻¹ * (aval G x 1 : ℂ) ^ (n + 1)) • Y.tildeJ
            + Y.tildeA ^ (n + 1) * P := by
        calc Y.tildeA ^ (n + 1) = Y.tildeA ^ (n + 1) * subconst (𝕜 := ℂ) G x 1 :=
              (DRGData.tildeA_pow_succ_mul_e1star Y n).symm
          _ = Y.tildeA ^ (n + 1) * ((valency G x : ℂ)⁻¹ • Y.tildeJ + P) := by
              rw [← e1_eq_aux5D]
          _ = _ := by
              rw [Matrix.mul_add, Matrix.mul_smul, hpowJ, smul_smul, mul_comm]
      show Y.tildeA ^ (n + 1) ∈ Submodule.span ℂ (Set.range f)
      rw [heq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hJmem) (hPmem (n + 1))
    · rcases hM with rfl | rfl
      · exact hJmem
      · show subconst (𝕜 := ℂ) G x 1 ∈ Submodule.span ℂ (Set.range f)
        rw [e1_eq_aux5D]
        refine Submodule.add_mem _ (Submodule.smul_mem _ _ hJmem) ?_
        simpa using hPmem 0
  calc _ ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range f)) := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Option (Fin 4)) := finrank_range_le_card f
    _ = 5 := by simp

/-- Sandwiching by `E*₁` sends the span of Lemma 33.4 (iii) into the span of Part D. -/
theorem e1_sandwich_mem_aux5D (Y : DRGData G x D) {M : Matrix X X ℂ}
    (hM : M ∈ Submodule.span ℂ ((fun n : ℕ => (Y.tildeA) ^ n) '' Set.univ
      ∪ ({Y.tildeJ, subconst (𝕜 := ℂ) G x 1} : Set (Matrix X X ℂ)))) :
    subconst (𝕜 := ℂ) G x 1 * M * subconst (𝕜 := ℂ) G x 1 ∈
      Submodule.span ℂ ((fun n : ℕ => (Y.tildeA) ^ (n + 1)) '' Set.univ
        ∪ ({Y.tildeJ, subconst (𝕜 := ℂ) G x 1} : Set (Matrix X X ℂ))) := by
  have hEE := subconst_mul_self (𝕜 := ℂ) G x 1
  induction hM using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨n, -, rfl⟩ | hy
    · cases n with
      | zero =>
        simp only [pow_zero, mul_one]
        rw [hEE]
        exact Submodule.subset_span (Or.inr (Set.mem_insert_of_mem _ rfl))
      | succ n =>
        simp only
        rw [DRGData.e1star_mul_tildeA_pow_succ Y n, DRGData.tildeA_pow_succ_mul_e1star Y n]
        exact Submodule.subset_span (Or.inl ⟨n, Set.mem_univ _, rfl⟩)
    · rcases hy with rfl | rfl
      · rw [(DRGData.tildeJ_mul_e1star Y).2, (DRGData.tildeJ_mul_e1star Y).1]
        exact Submodule.subset_span (Or.inr (Set.mem_insert _ _))
      · rw [hEE, hEE]
        exact Submodule.subset_span (Or.inr (Set.mem_insert_of_mem _ rfl))
  | zero => rw [mul_zero, zero_mul]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [mul_add, add_mul]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hu

include Q in
/-- **Theorem 35.1 (ii).**  If `Γ` is `Q`-polynomial and thin with respect to `x`, then
`dim E*₁T(x)E*₁ ≤ 5`. -/
theorem finrank_e1TE1_le_five (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W) :
    Module.finrank ℂ (e1TE1 (G := G) (x := x)) ≤ 5 := by
  refine le_trans (Submodule.finrank_mono ?_) (Q.dim_e1star_te1star_le_five hthin)
  rw [e1TE1, Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩
  have h := e1_sandwich_mem_aux5D Y (Q.e1star_te1star_span a ha)
  have hEE := subconst_mul_self (𝕜 := ℂ) G x 1
  have key : subconst (𝕜 := ℂ) G x 1 * (subconst (𝕜 := ℂ) G x 1 * a * subconst (𝕜 := ℂ) G x 1)
      * subconst (𝕜 := ℂ) G x 1 = subconst (𝕜 := ℂ) G x 1 * a * subconst (𝕜 := ℂ) G x 1 := by
    calc _ = (subconst (𝕜 := ℂ) G x 1 * subconst (𝕜 := ℂ) G x 1) * a
          * (subconst (𝕜 := ℂ) G x 1 * subconst (𝕜 := ℂ) G x 1) := by simp only [mul_assoc]
      _ = _ := by rw [hEE]
  rw [key] at h
  exact h

end QPolyData

end Terwilliger
