/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.TridiagonalRelations
import Terwilliger.CubicRelation

/-!
# Lemma 38.1 from the `Q`-polynomial hypothesis

`DRGData.e11_to_e22_injective` proves Lemma 38.1 (i) from two inputs, thinness at `y` and
the three-term relation `RFLThreeTerm G x y` (the `i = 3` case of Theorem 30.1 (i) moved to
the two-vertex projections `E*_{ij} = E*_i(x)E*_j(y)`).  Here the second input is derived from
`QPolyData` (via `cubic_relation` and `DRGData.rfl_relation_i_transpose`), and part (ii), which
the notes state without proof, is deduced from part (i) applied to `ẑ`.
-/

set_option linter.unusedSectionVars false

open scoped Classical
open Matrix
open scoped Pointwise

noncomputable section

namespace Terwilliger

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} {x : X} {D : ℕ}

namespace QPolyData

variable {Y : DRGData G x D} (Q : QPolyData Y)

/-! ### Level bookkeeping (entrywise) -/

/-- `w` is supported on the vertices at distance `≤ j` from `b`. -/
def LeLev_aux5E (G : SimpleGraph X) (b : X) (j : ℕ) (w : X → ℂ) : Prop :=
  ∀ z, j < G.dist b z → w z = 0

theorem subconst_mulVec_apply_aux5E (G : SimpleGraph X) (b : X) (i : ℕ) (w : X → ℂ) (z : X) :
    (subconst (𝕜 := ℂ) G b i *ᵥ w) z = if G.dist b z = i then w z else 0 := by
  rw [subconst, Matrix.mulVec_diagonal]
  split_ifs <;> simp

theorem adj_mulVec_apply_aux5E (G : SimpleGraph X) (w : X → ℂ) (z : X) :
    (adj (𝕜 := ℂ) G *ᵥ w) z = ∑ z', if G.Adj z z' then w z' else 0 := by
  simp only [Matrix.mulVec, dotProduct, adj_apply, ite_mul, one_mul, zero_mul]

theorem lev_proj_aux5E {b : X} {j : ℕ} {w : X → ℂ} (hw : LeLev_aux5E G b j w) (c : X) (i : ℕ) :
    LeLev_aux5E G b j (subconst (𝕜 := ℂ) G c i *ᵥ w) := fun z hz => by
  rw [subconst_mulVec_apply_aux5E, hw z hz]
  simp

theorem lev_self_aux5E (b : X) (i : ℕ) (w : X → ℂ) :
    LeLev_aux5E G b i (subconst (𝕜 := ℂ) G b i *ᵥ w) := fun z hz => by
  rw [subconst_mulVec_apply_aux5E, ite_eq_right (by omega)]

theorem lev_adj_aux5E {b : X} {j : ℕ} {w : X → ℂ} (hw : LeLev_aux5E G b j w) :
    LeLev_aux5E G b (j + 1) (adj (𝕜 := ℂ) G *ᵥ w) := fun z hz => by
  rw [adj_mulVec_apply_aux5E]
  refine Finset.sum_eq_zero fun z' _ => ?_
  split_ifs with h
  · apply hw
    have := h.diff_dist_adj (u := b)
    omega
  · rfl

theorem lev_kill_aux5E {b : X} {j k : ℕ} {w : X → ℂ} (hw : LeLev_aux5E G b j w) (hk : j < k) :
    subconst (𝕜 := ℂ) G b k *ᵥ w = 0 := by
  funext z
  rw [subconst_mulVec_apply_aux5E, Pi.zero_apply]
  split_ifs with h
  · exact hw z (by omega)
  · rfl

theorem lev_top_aux5E {b : X} {j k : ℕ} {w : X → ℂ} (hw : LeLev_aux5E G b j w) (hk : j + 1 = k) :
    subconst (𝕜 := ℂ) G b k *ᵥ (adj (𝕜 := ℂ) G *ᵥ w)
      = subconst (𝕜 := ℂ) G b k *ᵥ (adj (𝕜 := ℂ) G *ᵥ (subconst (𝕜 := ℂ) G b j *ᵥ w)) := by
  funext z
  rw [subconst_mulVec_apply_aux5E, subconst_mulVec_apply_aux5E]
  split_ifs with hz
  · rw [adj_mulVec_apply_aux5E, adj_mulVec_apply_aux5E]
    refine Finset.sum_congr rfl fun z' _ => ?_
    split_ifs with h
    · rw [subconst_mulVec_apply_aux5E]
      split_ifs with h'
      · rfl
      · apply hw
        have := h.diff_dist_adj (u := b)
        omega
    · rfl
  · rfl

theorem smv_comm_aux5E (c : X) (i : ℕ) (b : X) (k : ℕ) (w : X → ℂ) :
    subconst (𝕜 := ℂ) G c i *ᵥ (subconst (𝕜 := ℂ) G b k *ᵥ w)
      = subconst (𝕜 := ℂ) G b k *ᵥ (subconst (𝕜 := ℂ) G c i *ᵥ w) := by
  funext z
  simp only [subconst_mulVec_apply_aux5E]
  split_ifs <;> rfl

theorem smv_idem_aux5E (b : X) (i : ℕ) (w : X → ℂ) :
    subconst (𝕜 := ℂ) G b i *ᵥ (subconst (𝕜 := ℂ) G b i *ᵥ w) = subconst (𝕜 := ℂ) G b i *ᵥ w := by
  rw [Matrix.mulVec_mulVec, subconst_mul_self]

theorem sij_mulVec_aux5E (x y : X) (i j : ℕ) (w : X → ℂ) :
    subconstij G x y i j *ᵥ w = subconst (𝕜 := ℂ) G x i *ᵥ (subconst (𝕜 := ℂ) G y j *ᵥ w) := by
  rw [subconstij, Matrix.mulVec_mulVec]

/-! ### The four paths -/

section Paths

variable {y : X} {u : X → ℂ}

theorem path1_aux5E (hu : subconstij G x y 1 1 *ᵥ u = u) :
    subconst (𝕜 := ℂ) G y 4 *ᵥ (subconst (𝕜 := ℂ) G x 3 *ᵥ (adj (𝕜 := ℂ) G *ᵥ
      (subconst (𝕜 := ℂ) G x 2 *ᵥ (adj (𝕜 := ℂ) G *ᵥ (subconst (𝕜 := ℂ) G x 1 *ᵥ
        (adj (𝕜 := ℂ) G *ᵥ u))))))
      = (subconstij G x y 3 4 * adj (𝕜 := ℂ) G ^ 2 * subconstij G x y 1 2
              * adj (𝕜 := ℂ) G * subconstij G x y 1 1) *ᵥ u := by
  obtain ⟨hu1, hu2⟩ := subconst_one_mulVec_of_subconstij hu
  have hy1 : LeLev_aux5E G y 1 u := hu2 ▸ lev_self_aux5E y 1 u
  set A := adj (𝕜 := ℂ) G with hA
  have hL : subconst (𝕜 := ℂ) G y 4 *ᵥ (subconst (𝕜 := ℂ) G x 3 *ᵥ (A *ᵥ
      (subconst (𝕜 := ℂ) G x 2 *ᵥ (A *ᵥ (subconst (𝕜 := ℂ) G x 1 *ᵥ (A *ᵥ u))))))
      = subconst (𝕜 := ℂ) G x 3 *ᵥ (subconst (𝕜 := ℂ) G y 4 *ᵥ (A *ᵥ
        (subconst (𝕜 := ℂ) G x 2 *ᵥ (subconst (𝕜 := ℂ) G y 3 *ᵥ (A *ᵥ
          (subconst (𝕜 := ℂ) G x 1 *ᵥ (subconst (𝕜 := ℂ) G y 2 *ᵥ (A *ᵥ u)))))))) := by
    have h1 : LeLev_aux5E G y 2 (subconst (𝕜 := ℂ) G x 1 *ᵥ (A *ᵥ u)) :=
      lev_proj_aux5E (lev_adj_aux5E hy1) x 1
    have h2 : LeLev_aux5E G y 3
        (subconst (𝕜 := ℂ) G x 2 *ᵥ (A *ᵥ (subconst (𝕜 := ℂ) G x 1 *ᵥ (A *ᵥ u)))) :=
      lev_proj_aux5E (lev_adj_aux5E h1) x 2
    rw [smv_comm_aux5E y 4 x 3, lev_top_aux5E h2 rfl, smv_comm_aux5E y 3 x 2,
      lev_top_aux5E h1 rfl, smv_comm_aux5E y 2 x 1]
  have hR : (subconstij G x y 3 4 * A ^ 2 * subconstij G x y 1 2
              * A * subconstij G x y 1 1) *ᵥ u
      = subconst (𝕜 := ℂ) G x 3 *ᵥ (subconst (𝕜 := ℂ) G y 4 *ᵥ (A *ᵥ
        (subconst (𝕜 := ℂ) G x 2 *ᵥ (subconst (𝕜 := ℂ) G y 3 *ᵥ (A *ᵥ
          (subconst (𝕜 := ℂ) G x 1 *ᵥ (subconst (𝕜 := ℂ) G y 2 *ᵥ (A *ᵥ u)))))))) := by
    simp only [← Matrix.mulVec_mulVec]
    rw [hu, sij_mulVec_aux5E, sij_mulVec_aux5E, pow_two, ← Matrix.mulVec_mulVec]
    set w := subconst (𝕜 := ℂ) G x 1 *ᵥ (subconst (𝕜 := ℂ) G y 2 *ᵥ (A *ᵥ u)) with hw
    have hwy : LeLev_aux5E G y 2 w := lev_proj_aux5E (lev_self_aux5E y 2 _) x 1
    have hwx : LeLev_aux5E G x 1 w := lev_self_aux5E x 1 _
    have h3 : LeLev_aux5E G x 2 (subconst (𝕜 := ℂ) G y 3 *ᵥ (A *ᵥ w)) :=
      lev_proj_aux5E (lev_adj_aux5E hwx) y 3
    rw [lev_top_aux5E (lev_adj_aux5E hwy) (rfl : 2 + 1 + 1 = 4), smv_comm_aux5E x 3 y 4,
      lev_top_aux5E h3 rfl, smv_comm_aux5E y 4 x 3]
  rw [hL, hR]

theorem path2_aux5E (hu : subconstij G x y 1 1 *ᵥ u = u) :
    subconst (𝕜 := ℂ) G y 4 *ᵥ (subconst (𝕜 := ℂ) G x 3 *ᵥ (adj (𝕜 := ℂ) G *ᵥ
      (subconst (𝕜 := ℂ) G x 2 *ᵥ (adj (𝕜 := ℂ) G *ᵥ (subconst (𝕜 := ℂ) G x 2 *ᵥ
        (adj (𝕜 := ℂ) G *ᵥ u))))))
      = (subconstij G x y 3 4 * adj (𝕜 := ℂ) G * subconstij G x y 2 3
              * adj (𝕜 := ℂ) G * subconstij G x y 2 2 * adj (𝕜 := ℂ) G
              * subconstij G x y 1 1) *ᵥ u := by
  obtain ⟨hu1, hu2⟩ := subconst_one_mulVec_of_subconstij hu
  have hy1 : LeLev_aux5E G y 1 u := hu2 ▸ lev_self_aux5E y 1 u
  set A := adj (𝕜 := ℂ) G with hA
  have h1 : LeLev_aux5E G y 2 (subconst (𝕜 := ℂ) G x 2 *ᵥ (A *ᵥ u)) :=
    lev_proj_aux5E (lev_adj_aux5E hy1) x 2
  have h2 : LeLev_aux5E G y 3
      (subconst (𝕜 := ℂ) G x 2 *ᵥ (A *ᵥ (subconst (𝕜 := ℂ) G x 2 *ᵥ (A *ᵥ u)))) :=
    lev_proj_aux5E (lev_adj_aux5E h1) x 2
  simp only [← Matrix.mulVec_mulVec]
  rw [hu, sij_mulVec_aux5E, sij_mulVec_aux5E, sij_mulVec_aux5E,
    smv_comm_aux5E y 4 x 3, lev_top_aux5E h2 rfl, smv_comm_aux5E y 3 x 2,
    lev_top_aux5E h1 rfl, smv_comm_aux5E y 2 x 2]

theorem path3_aux5E (hu : subconstij G x y 1 1 *ᵥ u = u) :
    subconst (𝕜 := ℂ) G y 4 *ᵥ (subconst (𝕜 := ℂ) G x 3 *ᵥ (adj (𝕜 := ℂ) G *ᵥ
      (subconst (𝕜 := ℂ) G x 3 *ᵥ (adj (𝕜 := ℂ) G *ᵥ (subconst (𝕜 := ℂ) G x 2 *ᵥ
        (adj (𝕜 := ℂ) G *ᵥ u))))))
      = (subconstij G x y 3 4 * adj (𝕜 := ℂ) G * subconstij G x y 3 3
              * adj (𝕜 := ℂ) G * subconstij G x y 2 2 * adj (𝕜 := ℂ) G
              * subconstij G x y 1 1) *ᵥ u := by
  obtain ⟨hu1, hu2⟩ := subconst_one_mulVec_of_subconstij hu
  have hy1 : LeLev_aux5E G y 1 u := hu2 ▸ lev_self_aux5E y 1 u
  set A := adj (𝕜 := ℂ) G with hA
  have h1 : LeLev_aux5E G y 2 (subconst (𝕜 := ℂ) G x 2 *ᵥ (A *ᵥ u)) :=
    lev_proj_aux5E (lev_adj_aux5E hy1) x 2
  have h2 : LeLev_aux5E G y 3
      (subconst (𝕜 := ℂ) G x 3 *ᵥ (A *ᵥ (subconst (𝕜 := ℂ) G x 2 *ᵥ (A *ᵥ u)))) :=
    lev_proj_aux5E (lev_adj_aux5E h1) x 3
  simp only [← Matrix.mulVec_mulVec]
  rw [hu, sij_mulVec_aux5E, sij_mulVec_aux5E, sij_mulVec_aux5E,
    smv_comm_aux5E y 4 x 3, lev_top_aux5E h2 rfl, smv_comm_aux5E y 3 x 3,
    lev_top_aux5E h1 rfl, smv_comm_aux5E y 2 x 2]

theorem path4_aux5E (hu : subconstij G x y 1 1 *ᵥ u = u) :
    subconst (𝕜 := ℂ) G y 4 *ᵥ (subconst (𝕜 := ℂ) G x 3 *ᵥ (adj (𝕜 := ℂ) G *ᵥ
      (subconst (𝕜 := ℂ) G x 2 *ᵥ (adj (𝕜 := ℂ) G *ᵥ u)))) = 0 := by
  obtain ⟨hu1, hu2⟩ := subconst_one_mulVec_of_subconstij hu
  have hy1 : LeLev_aux5E G y 1 u := hu2 ▸ lev_self_aux5E y 1 u
  exact lev_kill_aux5E
    (lev_proj_aux5E (lev_adj_aux5E (lev_proj_aux5E (lev_adj_aux5E hy1) x 2)) x 3)
    (by norm_num : 1 + 1 + 1 < 4)

end Paths

/-! ### Raising and flat on vectors -/

theorem raise_aux5E {j k : ℕ} (hjD : j < D) {w : X → ℂ}
    (hw : subconst (𝕜 := ℂ) G x j *ᵥ w = w) (hk : j + 1 = k) :
    raising (𝕜 := ℂ) G x D *ᵥ w = subconst (𝕜 := ℂ) G x k *ᵥ (adj (𝕜 := ℂ) G *ᵥ w) := by
  subst hk
  calc raising (𝕜 := ℂ) G x D *ᵥ w
      = raising (𝕜 := ℂ) G x D *ᵥ (subconst (𝕜 := ℂ) G x j *ᵥ w) := by rw [hw]
    _ = (raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j) *ᵥ w := Matrix.mulVec_mulVec ..
    _ = (subconst (𝕜 := ℂ) G x (j + 1) * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x j) *ᵥ w := by
        rw [DRGData.raising_mul_subconst (G := G) (x := x) (D := D) hjD]
    _ = subconst (𝕜 := ℂ) G x (j + 1) *ᵥ (adj (𝕜 := ℂ) G *ᵥ (subconst (𝕜 := ℂ) G x j *ᵥ w)) := by
        simp only [← Matrix.mulVec_mulVec]
    _ = _ := by rw [hw]

theorem flat_aux5E {j : ℕ} (hjD : j ≤ D) {w : X → ℂ}
    (hw : subconst (𝕜 := ℂ) G x j *ᵥ w = w) :
    flat (𝕜 := ℂ) G x D *ᵥ w = subconst (𝕜 := ℂ) G x j *ᵥ (adj (𝕜 := ℂ) G *ᵥ w) := by
  calc flat (𝕜 := ℂ) G x D *ᵥ w
      = flat (𝕜 := ℂ) G x D *ᵥ (subconst (𝕜 := ℂ) G x j *ᵥ w) := by rw [hw]
    _ = (flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j) *ᵥ w := Matrix.mulVec_mulVec ..
    _ = (subconst (𝕜 := ℂ) G x j * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x j) *ᵥ w := by
        rw [DRGData.flat_mul_subconst (G := G) (x := x) (D := D) (Finset.mem_range.mpr (by omega))]
    _ = subconst (𝕜 := ℂ) G x j *ᵥ (adj (𝕜 := ℂ) G *ᵥ (subconst (𝕜 := ℂ) G x j *ᵥ w)) := by
        simp only [← Matrix.mulVec_mulVec]
    _ = _ := by rw [hw]

include Q in
/-- The `i = 3` case of Theorem 30.1 (i) on the two-vertex projections (`eq:g3plus-minus-zero`
of lecture 38), with `g₃⁻ = (θ*₀ - θ*₁)/(θ*₃ - θ*₁) ≠ 0`. -/
theorem rflThreeTerm {y : X} (_hy : G.Adj x y) : RFLThreeTerm G x y := by
  obtain ⟨β, γ, δ, -, hβ, hcub⟩ := Q.cubic_relation
  have hD3 : 3 ≤ D := Y.hD
  have h := DRGData.rfl_relation_i_transpose (Y := Y) β γ δ hcub (i := 3) (by norm_num)
  simp only [Nat.reduceSub] at h
  set θ := Y.thetaNat with hθ
  set c₁ : ℂ := (θ 3 - θ 1) - (β + 1) * (θ 2 - θ 1) with hc₁
  set c₂ : ℂ := θ 3 - θ 1 with hc₂
  set c₃ : ℂ := (θ 3 - θ 1) - (β + 1) * (θ 3 - θ 2) with hc₃
  have hc2 : c₂ ≠ 0 :=
    DRGData.thetaNat_sub_ne_zero (Y := Y) Q.thetaStar_injective (a := 3) (b := 1) (by norm_num)
      hD3 (by omega)
  have hc1 : c₁ ≠ 0 := by
    have h0 := hβ 0 (by omega)
    simp only [zero_add] at h0
    have hc1' : c₁ = θ 0 - θ 1 := by
      rw [hc₁]
      linear_combination h0
    rw [hc1']
    exact DRGData.thetaNat_sub_ne_zero (Y := Y) Q.thetaStar_injective (a := 0) (b := 1)
      (by norm_num) (by omega) (by omega)
  refine ⟨c₁ / c₂, c₃ / c₂, 0, div_ne_zero hc1 hc2, ?_⟩
  intro u hu
  obtain ⟨hu1, hu2⟩ := subconst_one_mulVec_of_subconstij hu
  have hv := congrArg (fun M => M *ᵥ u) h
  simp only [Matrix.zero_mulVec] at hv
  rw [← Matrix.mulVec_mulVec, hu1] at hv
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, pow_two,
    ← Matrix.mulVec_mulVec] at hv
  set A := adj (𝕜 := ℂ) G with hA
  set E : ℕ → Matrix X X ℂ := fun t => subconst (𝕜 := ℂ) G x t with hE
  have hF1 : flat (𝕜 := ℂ) G x D *ᵥ u = E 1 *ᵥ (A *ᵥ u) := flat_aux5E (by omega) hu1
  have hR1 : raising (𝕜 := ℂ) G x D *ᵥ u = E 2 *ᵥ (A *ᵥ u) := raise_aux5E (by omega) hu1 rfl
  have hR1' : raising (𝕜 := ℂ) G x D *ᵥ (E 1 *ᵥ (A *ᵥ u)) = E 2 *ᵥ (A *ᵥ (E 1 *ᵥ (A *ᵥ u))) :=
    raise_aux5E (by omega) (smv_idem_aux5E x 1 _) rfl
  have hR2 : ∀ v : X → ℂ, raising (𝕜 := ℂ) G x D *ᵥ (E 2 *ᵥ v) = E 3 *ᵥ (A *ᵥ (E 2 *ᵥ v)) :=
    fun v => raise_aux5E (by omega) (smv_idem_aux5E x 2 _) rfl
  have hF2 : ∀ v : X → ℂ, flat (𝕜 := ℂ) G x D *ᵥ (E 2 *ᵥ v) = E 2 *ᵥ (A *ᵥ (E 2 *ᵥ v)) :=
    fun v => flat_aux5E (by omega) (smv_idem_aux5E x 2 _)
  have hF3 : ∀ v : X → ℂ, flat (𝕜 := ℂ) G x D *ᵥ (E 3 *ᵥ v) = E 3 *ᵥ (A *ᵥ (E 3 *ᵥ v)) :=
    fun v => flat_aux5E (by omega) (smv_idem_aux5E x 3 _)
  rw [hF1, hR1, hR1', hR2, hF2, hR2, hR2, hF3] at hv
  have hv4 := congrArg (fun v => subconst (𝕜 := ℂ) G y 4 *ᵥ v) hv
  simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero] at hv4
  rw [path1_aux5E hu, path2_aux5E hu, path3_aux5E hu, path4_aux5E hu, smul_zero, sub_zero] at hv4
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [div_eq_inv_mul, div_eq_inv_mul]
  rw [← hA] at hv4
  have h' := congrArg (fun v => c₂⁻¹ • v) hv4
  simp only [smul_add, smul_zero, smul_smul, inv_mul_cancel₀ hc2, one_smul] at h'
  exact h'

include Q in
/-- **Lemma 38.1 (i).**  For `Γ` thin with respect to `y`, `D ≥ 5` and `x ∼ y`,
`E*₂₂AE*₁₁ : E*₁₁V → E*₂₂V` is one-to-one. -/
theorem e11_to_e22_injective (h5 : 5 ≤ D) {y : X} (hy : G.Adj x y)
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G y).toSubalgebra W → ThinModule G y W) :
    Function.Injective fun v : ↥(matImage (subconstij G x y 1 1) ⊤) =>
      subconst (𝕜 := ℂ) G x 2 *ᵥ
        (subconst (𝕜 := ℂ) G y 2 *ᵥ (adj (𝕜 := ℂ) G *ᵥ (v : X → ℂ))) :=
  DRGData.e11_to_e22_injective' Y Q.hbi h5 hy hthin (Q.rflThreeTerm hy)

include Q in
/-- **Lemma 38.1 (ii).**  For every `z` with `∂(x,z) = ∂(y,z) = 1` there is `w` with
`∂(w,x) = ∂(w,y) = 2` and `w ∼ z`.  The proof is part (i) applied to `ẑ`, which is also the
notes' proof, added at notes commit 8638e9c. -/
theorem exists_far_neighbour (h5 : 5 ≤ D) {y z : X} (hy : G.Adj x y)
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G y).toSubalgebra W → ThinModule G y W)
    (hxz : G.dist x z = 1) (hyz : G.dist y z = 1) :
    ∃ w : X, G.dist w x = 2 ∧ G.dist w y = 2 ∧ G.Adj w z := by
  have hmem : (Pi.single z (1 : ℂ) : X → ℂ) ∈ matImage (subconstij G x y 1 1) ⊤ := by
    refine mem_matImage.mpr ⟨Pi.single z 1, Submodule.mem_top, ?_⟩
    funext w
    rw [sij_mulVec_aux5E, subconst_mulVec_apply_aux5E, subconst_mulVec_apply_aux5E]
    by_cases hw : w = z
    · subst hw
      simp [hxz, hyz]
    · simp [hw]
  have hinj := Q.e11_to_e22_injective h5 hy hthin
  set v : ↥(matImage (subconstij G x y 1 1) ⊤) := ⟨Pi.single z 1, hmem⟩ with hv
  have hne : v ≠ 0 := by
    intro h
    have h' := congrArg (fun t : ↥(matImage (subconstij G x y 1 1) ⊤) => (t : X → ℂ) z) h
    simp [hv] at h'
  have himg : subconst (𝕜 := ℂ) G x 2 *ᵥ
        (subconst (𝕜 := ℂ) G y 2 *ᵥ (adj (𝕜 := ℂ) G *ᵥ (Pi.single z (1 : ℂ) : X → ℂ))) ≠ 0 := by
    intro h0
    apply hne
    apply hinj
    simp only [hv, Submodule.coe_zero, Matrix.mulVec_zero]
    exact h0
  obtain ⟨w, hw⟩ := Function.ne_iff.mp himg
  rw [subconst_mulVec_apply_aux5E, subconst_mulVec_apply_aux5E, Pi.zero_apply] at hw
  by_cases h1 : G.dist x w = 2
  · by_cases h2 : G.dist y w = 2
    · rw [ite_eq_left h1, ite_eq_left h2, adj_mulVec_apply_aux5E] at hw
      refine ⟨w, by rw [SimpleGraph.dist_comm]; exact h1, by rw [SimpleGraph.dist_comm]; exact h2,
        ?_⟩
      by_contra hn
      apply hw
      refine Finset.sum_eq_zero fun z' _ => ?_
      by_cases ha : G.Adj w z'
      · rw [ite_eq_left ha, Pi.single_apply, ite_eq_right]
        rintro rfl
        exact hn ha
      · rw [ite_eq_right ha]
    · rw [ite_eq_left h1, ite_eq_right h2] at hw
      exact absurd rfl hw
  · rw [ite_eq_right h1] at hw
    exact absurd rfl hw

end QPolyData

end Terwilliger
