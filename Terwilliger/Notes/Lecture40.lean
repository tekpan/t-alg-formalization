/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.Notes.Fact39
import Terwilliger.LateChapters
import Terwilliger.Notes.Lecture40Local

/-!
# Lecture 40: `zᵢ`, the local multiplicities `m̃(λ)`, and the module `H = T(x)ŷ`

Throughout, `Γ` is `Q`-polynomial (`QPolyData`) with diameter `D ≥ 5` (the hypothesis of
lecture 39) and every irreducible `T(z)`-module thin.  `E*₁TE*₁ = Span(J̃, E*₁, Ã, A⁺, A⁻)` is
the Fact of lecture 39 (`Terwilliger/Notes/Fact39.lean`); the Terwilliger polynomial and
Lemma 40.1 are in `Terwilliger/Notes/Lecture40Local.lean`.

## Main results

* **Theorem 40.1** (`zi`): `ziCount_independent`.  `zᵢ(x,y,z) = |Γ(x) ∩ Γ(y) ∩ Γ_{i-1}(z)|`
  for `x ∼ y`, `∂(y,z) = i-1`, `∂(x,z) = i` depends only on `i` (`i ≥ 2`).  The proof does
  not use Lemma 40.2 (ii), like the notes' full proof added at commit 8638e9c; see its
  docstring.
* **Lemma `five-span`** (added at notes commit 8638e9c): `lemma40_five_span`, the rank of the
  `4 × n` matrix `N` and `E*₁TE*₁ = Span(J̃, E*₁, Ã, A⁺, A⁻)`.
* **Lemma 40.2** (`tilde-mi`): the local multiplicities `m̃(λ) = Y.localMult λ` (dimension of
  the new `λ`-eigenspace `Y.newEigenspace λ` of `Ã` on `E*₁V`), with the spectral projections
  `e_λ = Q.localProj λ`.  (i) `localMult_trace_eqs`, `lemma40_2_i`, and `localSystem_eq_zero`
  for the nonsingularity of the linear system (left as "Computation is not completed" before
  notes commit 8638e9c, now proved in the notes by Lemma `five-span`); (ii) `lemma40_2_ii`;
  (iii) `finrank_e1TE1_eq`, `lemma40_2_iii`.
* **Lemma 40.3** (`h`) for `y ∈ Γ(x)` and `H = T(x)ŷ`: (i) `lemma40_3_i`, (ii) `lemma40_3_ii`,
  (iii) `lemma40_3_iii` (`dim E*ᵢᵢH = ℓ - 2`, stated as `dim E*ᵢᵢH + 2 = ℓ`), and the diagonal
  entries `(e_λ)_{yy} = m̃(λ)/k` (`localProj_diag`).
* The algebra `T(x,y)` (`twoVertexAlgebra`), and `H` is a `T(x,y)`-module
  (`isStable_twoVertexAlgebra_cyclicModule`, using Lemma 39.4).

The sorries `QPolyData.tyx_eq_txy` and `QPolyData.zi_independent` of
`Terwilliger/Lecture39.lean` are closed by `cyclicModule_single_eq` (Fact39) and
`ziCount_independent`.
-/

set_option linter.unusedSectionVars false

open scoped Classical

open Matrix

noncomputable section

namespace Terwilliger

open TwoVertex

variable {X : Type*} [Fintype X] [DecidableEq X]

namespace QPolyData

variable {G : SimpleGraph X} {x : X} {D : ℕ} {Y : DRGData G x D} (Q : QPolyData Y)

include Q in
/-- `E*_{m+1}ME*₁ = R^m N` with `N ∈ E*₁TE*₁`, for `M ∈ T(x)` (thin with respect to `x`):
iterate `RR⁻¹(E*_iME*₁) = E*_iME*₁` (`raising_mul_raisingInv_sandwich`) and
`R⁻¹E*_{i+1} = E*_iR⁻¹`. -/
theorem exists_subconst_mul_e1_eq_raising_pow
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    (m : ℕ) : ∀ M ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra,
      ∃ N ∈ QPolyData.e1TE1 (G := G) (x := x),
        subconst (𝕜 := ℂ) G x (m + 1) * M * subconst (𝕜 := ℂ) G x 1
          = raising (𝕜 := ℂ) G x D ^ m * N := by
  induction m with
  | zero =>
    intro M hM
    exact ⟨_, Submodule.subset_span ⟨M, hM, rfl⟩, by rw [pow_zero, one_mul]⟩
  | succ m ih =>
    intro M hM
    obtain ⟨N, hN, hEq⟩ := ih _ (Subalgebra.mul_mem _ raisingInv_mem hM)
    refine ⟨N, hN, ?_⟩
    rw [← raising_mul_raisingInv_sandwich Y.diam hthin (show 1 < m + 1 + 1 by omega) hM]
    calc raising (𝕜 := ℂ) G x D * raisingInv G x D
          * (subconst (𝕜 := ℂ) G x (m + 1 + 1) * M * subconst (𝕜 := ℂ) G x 1)
        = raising (𝕜 := ℂ) G x D * ((raisingInv G x D * subconst (𝕜 := ℂ) G x (m + 1 + 1))
          * M * subconst (𝕜 := ℂ) G x 1) := by simp only [Matrix.mul_assoc]
      _ = raising (𝕜 := ℂ) G x D * (subconst (𝕜 := ℂ) G x (m + 1) * (raisingInv G x D * M)
          * subconst (𝕜 := ℂ) G x 1) := by
          rw [raisingInv_mul_subconst_succ Y.diam (m + 1)]; simp only [Matrix.mul_assoc]
      _ = raising (𝕜 := ℂ) G x D ^ (m + 1) * N := by
          rw [hEq, pow_succ', Matrix.mul_assoc]

/-- The tail condition propagates along `R`: if `v ∈ E*_mV` equals `α` on
`Γ_m(x) ∩ {w : ∂(y,w) ≥ m+1}` and vanishes on the rest of `{∂(y,w) ≥ m+1}`, then `Rv` equals
`αc_{m+1}` on `Γ_{m+1}(x) ∩ {∂(y,w) ≥ m+2}` and vanishes on the rest of `{∂(y,w) ≥ m+2}`. -/
theorem raising_mulVec_tail (Y : DRGData G x D) {y : X} {m : ℕ} {v : X → ℂ}
    (hv : subconst (𝕜 := ℂ) G x m *ᵥ v = v) {α : ℂ}
    (hα : ∀ w, m + 1 ≤ G.dist y w → v w = α * (if G.dist x w = m then 1 else 0)) :
    (subconst (𝕜 := ℂ) G x (m + 1) *ᵥ (raising (𝕜 := ℂ) G x D *ᵥ v)
        = raising (𝕜 := ℂ) G x D *ᵥ v) ∧
      ∀ w, m + 2 ≤ G.dist y w → (raising (𝕜 := ℂ) G x D *ᵥ v) w
        = (α * cval G x (m + 1)) * (if G.dist x w = m + 1 then 1 else 0) := by
  rw [raising_mulVec_eq Y.diam hv]
  refine ⟨by rw [mulVec_mulVec, subconst_mul_self], fun w hw => ?_⟩
  rw [subconst_mulVec_apply_aux5E]
  split_ifs with hxw
  · rw [adj_mulVec_apply_aux5E, mul_one]
    have hterm : ∀ u, (if G.Adj w u then v u else 0)
        = α * (if G.Adj w u ∧ G.dist x u = m then 1 else 0) := by
      intro u
      by_cases hwu : G.Adj w u
      · have h1 : G.dist u w = 1 := by
          rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_eq_one_iff_adj.mpr hwu
        have htri := Y.connected.dist_triangle (u := y) (v := u) (w := w)
        rw [hα u (by omega)]
        by_cases hxu : G.dist x u = m <;> simp [hwu, hxu]
      · simp [hwu]
    rw [Finset.sum_congr rfl fun u _ => hterm u, ← Finset.mul_sum, Finset.sum_boole]
    congr 1
    rw [cval_eq_cnum (Y.drg x) hxw, cnum_eq_anum, anum]
    norm_cast
    congr 1
    ext u
    simp [and_comm]
  · rw [mul_zero]

/-- Iterating `raising_mulVec_tail`. -/
theorem raising_pow_mulVec_tail (Y : DRGData G x D) {y : X} (m : ℕ) {v : X → ℂ}
    (hv : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v)
    (hα : ∃ α : ℂ, ∀ w, 2 ≤ G.dist y w → v w = α * (if G.dist x w = 1 then 1 else 0)) :
    subconst (𝕜 := ℂ) G x (m + 1) *ᵥ (raising (𝕜 := ℂ) G x D ^ m *ᵥ v)
        = raising (𝕜 := ℂ) G x D ^ m *ᵥ v ∧
      ∃ α : ℂ, ∀ w, m + 2 ≤ G.dist y w → (raising (𝕜 := ℂ) G x D ^ m *ᵥ v) w
        = α * (if G.dist x w = m + 1 then 1 else 0) := by
  induction m with
  | zero =>
    simp only [pow_zero, one_mulVec, zero_add]
    exact ⟨hv, hα⟩
  | succ m ih =>
    obtain ⟨h1, α, h2⟩ := ih
    have h := raising_mulVec_tail Y h1 (y := y) (α := α) h2
    rw [pow_succ', ← mulVec_mulVec]
    exact ⟨h.1, _, h.2⟩

/-- Elements of `E*₁TE*₁` satisfy `E*₁N = N`. -/
theorem e1_mul_of_mem_e1TE1 {N : Matrix X X ℂ} (hN : N ∈ QPolyData.e1TE1 (G := G) (x := x)) :
    subconst (𝕜 := ℂ) G x 1 * N = N := by
  induction hN using Submodule.span_induction with
  | mem N hN =>
    obtain ⟨a, -, rfl⟩ := hN
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, subconst_mul_self]
  | zero => rw [Matrix.mul_zero]
  | add a b _ _ ha hb => rw [Matrix.mul_add, ha, hb]
  | smul c a _ ha => rw [Matrix.mul_smul, ha]

include Q in
/-- For `N ∈ E*₁T(x)E*₁` and `y ∈ Γ(x)`, the vector `Nŷ` is constant on `Γ(x) ∩ Γ₂(y)`:
by the Fact, `Nŷ ∈ Span(J̃ŷ, ŷ, Ãŷ, A⁺ŷ, A⁻ŷ)`, and all but `J̃ŷ = E*₁𝟙` vanish off
`{w : ∂(y,w) ≤ 1}` (they lie in `E*₁₀V + E*₁₁V`). -/
theorem e1TE1_mulVec_single_tail (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) {N : Matrix X X ℂ} (hN : N ∈ QPolyData.e1TE1 (G := G) (x := x)) :
    ∃ α : ℂ, ∀ w, 2 ≤ G.dist y w →
      (N *ᵥ (Pi.single y 1 : X → ℂ)) w = α * (if G.dist x w = 1 then 1 else 0) := by
  have hdy : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hy
  set Ψ := psiXY G x D y with hΨdef
  have hΨ : ∀ v, G.Adj x v → psiXY G x D v = Ψ := fun v hv =>
    Q.psiXY_eq_of_adj_of_adj h5 hthin hv hy
  have hne : ∀ w, 2 ≤ G.dist y w → w ≠ y := by
    rintro w hw rfl; simp at hw
  have hna : ∀ w, 2 ≤ G.dist y w → ¬ G.dist y w = 1 := fun w hw h => by omega
  rw [Q.e1TE1_eq_span_aplus_aminus (hthin x) Ψ] at hN
  induction hN using Submodule.span_induction with
  | mem N hN =>
    rcases hN with rfl | rfl | rfl | rfl | rfl
    · refine ⟨1, fun w hw => ?_⟩
      rw [mulVec_single_one_apply, DRGData.tildeJ_apply, hdy]
      simp
    · refine ⟨0, fun w hw => ?_⟩
      rw [mulVec_single_one_apply, subconst_apply]
      simp [hne w hw]
    · refine ⟨0, fun w hw => ?_⟩
      rw [mulVec_single_one_apply, DRGData.tildeA_apply]
      have : ¬ G.Adj w y := fun h => hna w hw (by
        rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_eq_one_iff_adj.mpr h)
      simp [this]
    · refine ⟨0, fun w hw => ?_⟩
      rw [mulVec_single_one_apply, Q.aplusMat_apply h5 hthin hΨ]
      simp [hdy, deltaPlusComp, hna w hw]
    · refine ⟨0, fun w hw => ?_⟩
      rw [mulVec_single_one_apply, Q.aminusMat_apply h5 hthin hΨ]
      simp [hdy, deltaMinus11, hna w hw]
  | zero => exact ⟨0, fun w _ => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨α, hα⟩ := ha
    obtain ⟨β, hβ⟩ := hb
    exact ⟨α + β, fun w hw => by rw [add_mulVec, Pi.add_apply, hα w hw, hβ w hw]; ring⟩
  | smul c a _ ha =>
    obtain ⟨α, hα⟩ := ha
    exact ⟨c * α, fun w hw => by
      rw [Matrix.smul_mulVec, Pi.smul_apply, hα w hw, smul_eq_mul]; ring⟩

include Q in
/-- The core of **Lemma 40.3 (i)**: every `h ∈ H = T(x)ŷ` is constant on
`Γ_{m+1}(x) ∩ Γ_{m+2}(y)`. -/
theorem exists_const_of_mem_cyclicModule (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) (m : ℕ) {h : X → ℂ}
    (hh : h ∈ cyclicModule G x (Pi.single y 1)) :
    ∃ α : ℂ, ∀ w, G.dist x w = m + 1 → G.dist y w = m + 2 → h w = α := by
  have hdy : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hy
  have hy1 : subconst (𝕜 := ℂ) G x 1 *ᵥ (Pi.single y 1 : X → ℂ) = Pi.single y 1 := by
    rw [DRGData.subconst_mulVec_single]; simp [hdy]
  induction hh using Submodule.span_induction with
  | mem h hh =>
    obtain ⟨M, hM, rfl⟩ := hh
    obtain ⟨N, hN, hEq⟩ := Q.exists_subconst_mul_e1_eq_raising_pow (hthin x) m M hM
    have hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ (N *ᵥ (Pi.single y 1 : X → ℂ))
        = N *ᵥ Pi.single y 1 := by
      rw [mulVec_mulVec, e1_mul_of_mem_e1TE1 hN]
    obtain ⟨-, α, hα⟩ := raising_pow_mulVec_tail Y (y := y) m hv1
      (Q.e1TE1_mulVec_single_tail h5 hthin hy hN)
    refine ⟨α, fun w hxw hyw => ?_⟩
    show (M *ᵥ (Pi.single y 1 : X → ℂ)) w = α
    have e : (M *ᵥ (Pi.single y 1 : X → ℂ)) w
        = (raising (𝕜 := ℂ) G x D ^ m *ᵥ (N *ᵥ (Pi.single y 1 : X → ℂ))) w := by
      rw [mulVec_mulVec, ← hEq, ← mulVec_mulVec, hy1, ← mulVec_mulVec,
        subconst_mulVec_apply_aux5E]
      simp [hxw]
    rw [e, hα w (by omega), hxw]
    simp
  | zero => exact ⟨0, fun w _ _ => rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨α, hα⟩ := ha
    obtain ⟨β, hβ⟩ := hb
    exact ⟨α + β, fun w h1 h2 => by rw [Pi.add_apply, hα w h1 h2, hβ w h1 h2]⟩
  | smul c a _ ha =>
    obtain ⟨α, hα⟩ := ha
    exact ⟨c * α, fun w h1 h2 => by rw [Pi.smul_apply, hα w h1 h2, smul_eq_mul]⟩

include Q in
/-- By the Fact, every element of `E*₁T(x)E*₁` has constant diagonal on `Γ(x)`: the diagonals
of `J̃`, `E*₁`, `Ã`, `A⁺`, `A⁻` there are `1, 1, 0, 0, 0` (Lemma 39.3). -/
theorem exists_diag_const_of_mem_e1TE1 (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {C : Matrix X X ℂ} (hC : C ∈ QPolyData.e1TE1 (G := G) (x := x)) :
    ∃ κ : ℂ, ∀ u, G.dist x u = 1 → C u u = κ := by
  obtain ⟨y0, hy0⟩ := Q.exists_adj
  set Ψ := psiXY G x D y0 with hΨdef
  have hΨ : ∀ v, G.Adj x v → psiXY G x D v = Ψ := fun v hv =>
    Q.psiXY_eq_of_adj_of_adj h5 hthin hv hy0
  rw [Q.e1TE1_eq_span_aplus_aminus (hthin x) Ψ] at hC
  induction hC using Submodule.span_induction with
  | mem C hC =>
    rcases hC with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, fun u hu => by rw [DRGData.tildeJ_apply]; simp [hu]⟩
    · exact ⟨1, fun u hu => by rw [subconst_apply]; simp [hu]⟩
    · exact ⟨0, fun u hu => by rw [DRGData.tildeA_apply]; simp⟩
    · exact ⟨0, fun u hu => by rw [Q.aplusMat_apply h5 hthin hΨ]; simp [deltaPlusComp]⟩
    · exact ⟨0, fun u hu => by rw [Q.aminusMat_apply h5 hthin hΨ]; simp [deltaMinus11]⟩
  | zero => exact ⟨0, fun u _ => rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨α, hα⟩ := ha
    obtain ⟨β, hβ⟩ := hb
    exact ⟨α + β, fun u hu => by rw [Matrix.add_apply, hα u hu, hβ u hu]⟩
  | smul c a _ ha =>
    obtain ⟨α, hα⟩ := ha
    exact ⟨c * α, fun u hu => by rw [Matrix.smul_apply, hα u hu, smul_eq_mul]⟩

end QPolyData

/-! ## Counting for Theorem 40.1 -/

section Counting

variable {G : SimpleGraph X}

/-- `zᵢ(x,y,z) = |{w : w ∼ x, w ∼ y, ∂(z,w) = i-1}|` (Theorem 40.1). -/
def ziCount (G : SimpleGraph X) (x y z : X) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun w => G.Adj x w ∧ G.Adj y w ∧ G.dist z w = i - 1).card

/-- `Σ_{z ∈ Γᵢ(x) ∩ Γ_{i-1}(y)} zᵢ(x,y,z)`. -/
def ziSum (G : SimpleGraph X) (x y : X) (i : ℕ) : ℂ :=
  ∑ z, if G.dist x z = i ∧ G.dist y z = i - 1 then (ziCount G x y z i : ℂ) else 0

/-- `ziSum` (sum of `zᵢ(x,y,z)` over `z ∈ Γᵢ(x) ∩ Γ_{i-1}(y)`) written as a double sum over
`w ∈ Γ(x) ∩ Γ(y)` and `z`. Helper for Theorem 40.1. -/
theorem ziSum_eq_double_sum (x y : X) (i : ℕ) :
    ziSum G x y i = ∑ w, ∑ z, if G.Adj x w ∧ G.Adj y w ∧ G.dist w z = i - 1 ∧
      G.dist y z = i - 1 ∧ G.dist x z = i then (1 : ℂ) else 0 := by
  rw [ziSum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [ziCount, Finset.card_filter, Nat.cast_sum]
  split_ifs with hz
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [SimpleGraph.dist_comm (u := z)]
    by_cases h : G.Adj x w ∧ G.Adj y w ∧ G.dist w z = i - 1 <;> simp [h, hz]
  · refine (Finset.sum_eq_zero fun w _ => ?_).symm
    split_ifs with h'
    · exact absurd ⟨h'.2.2.2.2, h'.2.2.2.1⟩ hz
    · rfl

/-- The diagonal entries of `E*₁(b)(AE*₁(b)A_pE*_q(b)A_r)E*₁(b)`. -/
theorem sandwich_entry (b u : X) (p q r : ℕ) :
    (subconst (𝕜 := ℂ) G b 1 * (adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G b 1
        * distMatrix (𝕜 := ℂ) G p * subconst (𝕜 := ℂ) G b q * distMatrix (𝕜 := ℂ) G r)
        * subconst (𝕜 := ℂ) G b 1) u u
      = if G.dist b u = 1 then ∑ w, ∑ z, if G.Adj u w ∧ G.dist b w = 1 ∧ G.dist w z = p ∧
          G.dist b z = q ∧ G.dist z u = r then (1 : ℂ) else 0 else 0 := by
  rw [mul_subconst_apply, subconst_mul_apply]
  have hN : adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G b 1 * distMatrix (𝕜 := ℂ) G p
      * subconst (𝕜 := ℂ) G b q * distMatrix (𝕜 := ℂ) G r
      = adj (𝕜 := ℂ) G * (subconst (𝕜 := ℂ) G b 1 * (distMatrix (𝕜 := ℂ) G p
        * (subconst (𝕜 := ℂ) G b q * distMatrix (𝕜 := ℂ) G r))) := by
    simp only [Matrix.mul_assoc]
  rw [hN, Matrix.mul_apply]
  split_ifs with hu
  · simp only [one_mul, mul_one]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [subconst_mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [subconst_mul_apply, adj_apply, distMatrix_apply, distMatrix_apply]
    split_ifs <;> simp_all
  · simp

/-- `ziSum` is the diagonal entry of `E*₁(y)(AE*₁(y)A_{i-1}E*_{i-1}(y)A_i)E*₁(y)` at `x`. -/
theorem ziSum_eq_entry_left {x y : X} (hxy : G.Adj x y) (i : ℕ) :
    ziSum G x y i = (subconst (𝕜 := ℂ) G y 1 * (adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G y 1
        * distMatrix (𝕜 := ℂ) G (i - 1) * subconst (𝕜 := ℂ) G y (i - 1)
        * distMatrix (𝕜 := ℂ) G i) * subconst (𝕜 := ℂ) G y 1) x x := by
  have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy.symm
  rw [sandwich_entry, ziSum_eq_double_sum]
  simp only [h1, ↓reduceIte]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => if_congr ?_ rfl rfl
  rw [SimpleGraph.dist_comm (u := z)]
  simp only [SimpleGraph.dist_eq_one_iff_adj]

/-- `ziSum` is the diagonal entry of `E*₁(x)(AE*₁(x)A_{i-1}E*_i(x)A_{i-1})E*₁(x)` at `y`. -/
theorem ziSum_eq_entry_right {x y : X} (hxy : G.Adj x y) (i : ℕ) :
    ziSum G x y i = (subconst (𝕜 := ℂ) G x 1 * (adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1
        * distMatrix (𝕜 := ℂ) G (i - 1) * subconst (𝕜 := ℂ) G x i
        * distMatrix (𝕜 := ℂ) G (i - 1)) * subconst (𝕜 := ℂ) G x 1) y y := by
  have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
  rw [sandwich_entry, ziSum_eq_double_sum]
  simp only [h1, ↓reduceIte]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => if_congr ?_ rfl rfl
  rw [SimpleGraph.dist_comm (u := z)]
  simp only [SimpleGraph.dist_eq_one_iff_adj]
  tauto

/-- `|Γᵢ(x) ∩ Γ_{i-1}(y)|`. -/
def ziSet (G : SimpleGraph X) (x y : X) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun z => G.dist x z = i ∧ G.dist y z = i - 1).card

/-- `|Γᵢ(x) ∩ Γ_{i-1}(y)| = (AᵢA_{i-1})_{xy}`. Helper for Theorem 40.1. -/
theorem ziSet_eq_entry (x y : X) (i : ℕ) :
    (ziSet G x y i : ℂ) = (distMatrix (𝕜 := ℂ) G i * distMatrix (𝕜 := ℂ) G (i - 1)) x y := by
  rw [ziSet, Matrix.mul_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [distMatrix_apply, distMatrix_apply, SimpleGraph.dist_comm (u := z)]
  by_cases h1 : G.dist x z = i <;> by_cases h2 : G.dist y z = i - 1 <;> simp [h1, h2]

/-- If `zᵢ(x,y,·)` is constant on `Γᵢ(x) ∩ Γ_{i-1}(y)`, then `ziSum` is that constant times
`|Γᵢ(x) ∩ Γ_{i-1}(y)|`. -/
theorem ziSum_eq_mul {x y z₀ : X} {i : ℕ}
    (hc : ∀ z, G.dist x z = i → G.dist y z = i - 1 → ziCount G x y z i = ziCount G x y z₀ i) :
    ziSum G x y i = (ziSet G x y i : ℂ) * ziCount G x y z₀ i := by
  rw [ziSum, ziSet, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs with h
  · rw [hc z h.1 h.2]; simp
  · simp

/-- A purely combinatorial step of **Theorem 40.1**: if a function `F` of oriented edges is
unchanged when either end is moved to another neighbour of the other end, and `Γ` is connected
and contains a triangle, then `F` is constant on edges. -/
theorem exists_edge_const (hG : G.Connected) (F : X → X → ℂ)
    (h1 : ∀ x x' y, G.Adj x y → G.Adj x' y → F x y = F x' y)
    (h2 : ∀ x y y', G.Adj x y → G.Adj x y' → F x y = F x y')
    {a b c : X} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    ∀ x y, G.Adj x y → F x y = F a b := by
  let P : X → Prop := fun u =>
    (∀ y, G.Adj u y → F u y = F a b) ∧ (∀ x, G.Adj x u → F x u = F a b)
  have hPa : P a := by
    refine ⟨fun y hy => h2 a y b hy hab, fun x hx => ?_⟩
    rw [h1 x b a hx hab.symm, h2 b a c hab.symm hbc, h1 b a c hbc hac, h2 a c b hac hab]
  have hstep : ∀ s v, G.Adj s v → P s → P v := by
    intro s v hsv hs
    exact ⟨fun y hy => (h2 v y s hy hsv.symm).trans (hs.2 v hsv.symm),
      fun x hx => (h1 x s v hx hsv).trans (hs.1 v hsv)⟩
  have hwalk : ∀ s t (p : G.Walk s t), P s → P t := by
    intro s t p
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hs => ih (hstep _ _ h hs)
  intro x y hxy
  obtain ⟨p⟩ := hG.preconnected a x
  exact (hwalk a x p hPa).1 y hxy

end Counting

namespace QPolyData

variable {G : SimpleGraph X} {x : X} {D : ℕ} {Y : DRGData G x D} (Q : QPolyData Y)

include Q in
/-- First step of **Theorem 40.1** (`zi`): for fixed adjacent `x, y`, the count `zᵢ(x,y,z)` does
not depend on `z ∈ Γ_{i-1}(y) ∩ Γᵢ(x)`.  This is Lemma 40.3(i) at base `y` applied to
`E*_{i-1}(y)A_{i-1}E*₁(y)AE*₁(y) x̂ ∈ T(y)x̂`. -/
theorem ziCount_eq_of_adj (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hxy : G.Adj x y) {i : ℕ} (hi : 2 ≤ i) {z z' : X}
    (hyz : G.dist y z = i - 1) (hxz : G.dist x z = i)
    (hyz' : G.dist y z' = i - 1) (hxz' : G.dist x z' = i) :
    ziCount G x y z i = ziCount G x y z' i := by
  have hmem : DRGData.ziDelta G y i ∈ (subconstituentAlgebra (𝕜 := ℂ) G y).toSubalgebra := by
    unfold DRGData.ziDelta
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
      (Subalgebra.mul_mem _ ?_ ?_) ?_) ?_) ?_
    · exact subconst_mem_T (G := G) (x := y) _
    · exact (Q.rebase y).distMatrix_mem_T _
    · exact subconst_mem_T (G := G) (x := y) _
    · exact adj_mem_T (G := G) (x := y)
    · exact subconst_mem_T (G := G) (x := y) _
  have hh : DRGData.ziDelta G y i *ᵥ (Pi.single x 1 : X → ℂ) ∈ cyclicModule G y (Pi.single x 1) :=
    Submodule.subset_span ⟨_, hmem, rfl⟩
  obtain ⟨α, hα⟩ := (Q.rebase y).exists_const_of_mem_cyclicModule h5 hthin hxy.symm (i - 2) hh
  have key : ∀ u, G.dist y u = i - 1 → G.dist x u = i → (ziCount G x y u i : ℂ) = α := by
    intro u hyu hxu
    rw [ziCount, ← DRGData.ziDelta_apply hxy hyu, ← hα u (by omega) (by omega),
      TwoVertex.mulVec_single_one_apply]
  exact_mod_cast (key z hyz hxz).trans (key z' hyz' hxz').symm

include Q in
/-- Moving the first vertex: `ziSum G x y i = ziSum G x' y i` for `x, x' ∈ Γ(y)`.  The
diagonal of `E*₁(y)AE*₁(y)A_{i-1}E*_{i-1}(y)A_iE*₁(y) ∈ E*₁(y)T(y)E*₁(y)` is constant on
`Γ(y)` by the Fact. -/
theorem ziSum_eq_of_adj_left (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    (i : ℕ) {x₁ x₂ y : X} (h₁ : G.Adj x₁ y) (h₂ : G.Adj x₂ y) :
    ziSum G x₁ y i = ziSum G x₂ y i := by
  have hN : adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G y 1 * distMatrix (𝕜 := ℂ) G (i - 1)
      * subconst (𝕜 := ℂ) G y (i - 1) * distMatrix (𝕜 := ℂ) G i
      ∈ (subconstituentAlgebra (𝕜 := ℂ) G y).toSubalgebra :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
      (adj_mem_T (G := G) (x := y)) (subconst_mem_T (G := G) (x := y) _))
      ((Q.rebase y).distMatrix_mem_T _)) (subconst_mem_T (G := G) (x := y) _))
      ((Q.rebase y).distMatrix_mem_T _)
  obtain ⟨κ, hκ⟩ := (Q.rebase y).exists_diag_const_of_mem_e1TE1 h5 hthin
    (Submodule.subset_span ⟨_, hN, rfl⟩)
  rw [ziSum_eq_entry_left h₁, ziSum_eq_entry_left h₂]
  exact (hκ x₁ (SimpleGraph.dist_eq_one_iff_adj.mpr h₁.symm)).trans
    (hκ x₂ (SimpleGraph.dist_eq_one_iff_adj.mpr h₂.symm)).symm

include Q in
/-- Moving the second vertex: `ziSum G x y i = ziSum G x y' i` for `y, y' ∈ Γ(x)`.  The
diagonal of `E*₁(x)AE*₁(x)A_{i-1}E*_i(x)A_{i-1}E*₁(x) ∈ E*₁(x)T(x)E*₁(x)` is constant on
`Γ(x)` by the Fact. -/
theorem ziSum_eq_of_adj_right (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    (i : ℕ) {x₀ y₁ y₂ : X} (h₁ : G.Adj x₀ y₁) (h₂ : G.Adj x₀ y₂) :
    ziSum G x₀ y₁ i = ziSum G x₀ y₂ i := by
  have hN : adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x₀ 1 * distMatrix (𝕜 := ℂ) G (i - 1)
      * subconst (𝕜 := ℂ) G x₀ i * distMatrix (𝕜 := ℂ) G (i - 1)
      ∈ (subconstituentAlgebra (𝕜 := ℂ) G x₀).toSubalgebra :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
      (adj_mem_T (G := G) (x := x₀)) (subconst_mem_T (G := G) (x := x₀) _))
      ((Q.rebase x₀).distMatrix_mem_T _)) (subconst_mem_T (G := G) (x := x₀) _))
      ((Q.rebase x₀).distMatrix_mem_T _)
  obtain ⟨κ, hκ⟩ := (Q.rebase x₀).exists_diag_const_of_mem_e1TE1 h5 hthin
    (Submodule.subset_span ⟨_, hN, rfl⟩)
  rw [ziSum_eq_entry_right h₁, ziSum_eq_entry_right h₂]
  exact (hκ y₁ (SimpleGraph.dist_eq_one_iff_adj.mpr h₁)).trans
    (hκ y₂ (SimpleGraph.dist_eq_one_iff_adj.mpr h₂)).symm

include Q in
/-- **Theorem 40.1** (`zi`).  Let `Γ` be `Q`-polynomial with every irreducible `T(z)`-module
thin for every base vertex `z`, and `D ≥ 5`.  Fix `2 ≤ i ≤ D`.  For `x, y, z` with `∂(x,y) = 1`,
`∂(y,z) = i - 1`, `∂(x,z) = i`, the number `zᵢ(x,y,z)` of `w` with `∂(x,w) = ∂(y,w) = 1` and
`∂(z,w) = i - 1` is independent of `x, y, z`.

Before notes commit 8638e9c the notes' proof used the local eigenvalues `m̃_j` (Lemma 40.2 (ii)).
Since 8638e9c the notes give a full proof that does not use Lemma 40.2 (ii), in four steps that
this proof follows: (1) with `x, y` fixed, independence of `z` is Lemma 40.3 at base `y`
(`ziCount_eq_of_adj`); (2)–(3) the sum
`Σ_z zᵢ(x,y,z)` over `Γᵢ(x) ∩ Γ_{i-1}(y)` is a diagonal entry both of an element of
`E*₁(y)T(y)E*₁(y)` and of an element of `E*₁(x)T(x)E*₁(x)`, and these diagonals are constant on
the first subconstituent by the Fact / Lemma `five-span` (`exists_diag_const_of_mem_e1TE1`), so
the sum is unchanged when either end of the edge moves; (4) connectivity and a triangle make it
constant (`exists_edge_const`), and the triangle-free case (`a₁ = 0`) is
`zi_independent_of_triangleFree` (all counts are `0`).  Dividing by `|Γᵢ(x) ∩ Γ_{i-1}(y)| = (A_iA_{i-1})_{xy}` (a constant, nonzero)
gives the claim.  The hypothesis `i ≤ D` of the notes is not needed. -/
theorem ziCount_independent (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {i : ℕ} (hi : 2 ≤ i) {x' y' z' x'' y'' z'' : X}
    (hx'y' : G.Adj x' y') (hy'z' : G.dist y' z' = i - 1) (hx'z' : G.dist x' z' = i)
    (hx''y'' : G.Adj x'' y'') (hy''z'' : G.dist y'' z'' = i - 1)
    (hx''z'' : G.dist x'' z'' = i) :
    ziCount G x' y' z' i = ziCount G x'' y'' z'' i := by
  by_cases htri : ∃ a b c : X, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c
  swap
  · exact DRGData.zi_independent_of_triangleFree (fun a b c hab hac hbc => htri ⟨a, b, c, hab, hac, hbc⟩)
      i x' y' z' x'' y'' z'' hx'y' hx''y''
  obtain ⟨a, b, c, hab, hac, hbc⟩ := htri
  have hK := exists_edge_const Y.connected (fun u v => ziSum G u v i)
    (fun _ _ _ h₁ h₂ => Q.ziSum_eq_of_adj_left h5 hthin i h₁ h₂)
    (fun _ _ _ h₁ h₂ => Q.ziSum_eq_of_adj_right h5 hthin i h₁ h₂) hab hac hbc
  have hsum : ∀ {u v w : X}, G.Adj u v → G.dist v w = i - 1 → G.dist u w = i →
      ziSum G u v i = (ziSet G u v i : ℂ) * ziCount G u v w i := fun huv hvw huw =>
    ziSum_eq_mul fun z h₁ h₂ => (Q.rebase _).ziCount_eq_of_adj h5 hthin huv hi h₂ h₁ hvw huw
  have hS : (ziSet G x' y' i : ℂ) = ziSet G x'' y'' i := by
    rw [ziSet_eq_entry, ziSet_eq_entry]
    exact DRGData.distMatrix_mul_apply_eq_of_dist (x := x) Y.connected Y.drg Q.hbi (by have := Y.hD; omega)
      Y.diamAll _ _ _ _ (by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hx'y',
        SimpleGraph.dist_eq_one_iff_adj.mpr hx''y''])
  have hS0 : (ziSet G x' y' i : ℂ) ≠ 0 := by
    rw [Nat.cast_ne_zero, ziSet]
    exact Finset.card_ne_zero.mpr ⟨z', by simp [hx'z', hy'z']⟩
  have key := (hsum hx'y' hy'z' hx'z').symm.trans ((hK _ _ hx'y').trans
    ((hK _ _ hx''y'').symm.trans (hsum hx''y'' hy''z'' hx''z'')))
  rw [← hS] at key
  exact_mod_cast mul_left_cancel₀ hS0 key

/-! ## `H = T(x)ŷ = T(y)x̂` and Lemma 40.3 -/

include Q in
/-- The value of an element of `H = T(x)ŷ` (`x ∼ y`) is constant on `Γⱼ(x) ∩ Γ_{j+1}(y)`, for
every `j` (for `j = 0` this set is `{x}`). -/
theorem exists_const_of_mem_cyclicModule' (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) (j : ℕ) {h : X → ℂ}
    (hh : h ∈ cyclicModule G x (Pi.single y 1)) :
    ∃ α : ℂ, ∀ w, G.dist x w = j → G.dist y w = j + 1 → h w = α := by
  rcases j with _ | m
  · refine ⟨h x, fun w hw _ => ?_⟩
    rw [(SimpleGraph.Reachable.dist_eq_zero_iff (Y.connected.preconnected x w)).mp hw]
  · obtain ⟨α, hα⟩ := Q.exists_const_of_mem_cyclicModule h5 hthin hy m hh
    exact ⟨α, fun w h1 h2 => hα w h1 h2⟩

include Q in
/-- **Lemma 40.3 (i)** (`h`).  For `x ∼ y` and `H = T(x)ŷ`,
`E*_{j,j+1}H = Span(δ_{j,j+1})`, where `E*_{ij} = E*_i(x)E*_j(y)` (`subconstij`) and
`δ_{ij} = E*_{ij}δ` (`deltaij`).  The notes state it for `0 ≤ j ≤ D - 1`; it holds for every
`j` (both sides are `0` for `j ≥ D`).  `⊇` is `δ_{j,j+1} = E*_{j,j+1}A_{j+1}ŷ`; `⊆` is
`exists_const_of_mem_cyclicModule'`, whose proof follows the notes (pull back to `E*₁H` with
`R⁻¹`, use `E*₁H = E*₁T(x)E*₁ŷ` and the Fact). -/
theorem lemma40_3_i (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) (j : ℕ) :
    matImage (subconstij G x y j (j + 1)) (cyclicModule G x (Pi.single y 1))
      = Submodule.span ℂ {deltaij G x y j (j + 1)} := by
  apply le_antisymm
  · rintro _ ⟨h, hh, rfl⟩
    obtain ⟨α, hα⟩ := Q.exists_const_of_mem_cyclicModule' h5 hthin hy j hh
    refine Submodule.mem_span_singleton.mpr ⟨α, funext fun u => ?_⟩
    show α * deltaij G x y j (j + 1) u = (subconstij G x y j (j + 1) *ᵥ h) u
    rw [subconstij_mulVec_apply]
    unfold deltaij
    by_cases h12 : G.dist x u = j ∧ G.dist y u = j + 1
    · simp [h12.1, h12.2, hα u h12.1 h12.2]
    · rcases not_and_or.mp h12 with h | h <;> simp [h]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine ⟨distMatrix (𝕜 := ℂ) G (j + 1) *ᵥ Pi.single y 1,
      Submodule.subset_span ⟨_, Q.distMatrix_mem_T _, rfl⟩, funext fun u => ?_⟩
    show (subconstij G x y j (j + 1) *ᵥ _) u = deltaij G x y j (j + 1) u
    rw [subconstij_mulVec_apply, TwoVertex.mulVec_single_one_apply, distMatrix_apply,
      SimpleGraph.dist_comm (u := u)]
    unfold deltaij
    by_cases h1 : G.dist x u = j <;> by_cases h2 : G.dist y u = j + 1 <;> simp [h1, h2]

include Q in
/-- **Lemma 40.3 (ii)** (`h`).  For `x ∼ y` and `H = T(x)ŷ`,
`E*_{j+1,j}H = Span(δ_{j+1,j})` (every `j`).  "By symmetry": Lemma 40.3 (i) at base `y`,
transported by Lemma 39.4 (`H = T(y)x̂`). -/
theorem lemma40_3_ii (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) (j : ℕ) :
    matImage (subconstij G x y (j + 1) j) (cyclicModule G x (Pi.single y 1))
      = Submodule.span ℂ {deltaij G x y (j + 1) j} := by
  have h := (Q.rebase y).lemma40_3_i h5 hthin hy.symm j
  rw [Q.cyclicModule_single_eq h5 hthin hy, deltaij_swap] at h
  rw [subconstij, ← subconst_mul_subconst_comm]
  exact h

end QPolyData

/-- The algebra `T(x,y)` generated by `M`, `M*(x)` and `M*(y)` (lecture 40). -/
def twoVertexAlgebra (G : SimpleGraph X) (x y : X) : Subalgebra ℂ (Matrix X X ℂ) :=
  Algebra.adjoin ℂ ((boseMesner (𝕜 := ℂ) G : Set (Matrix X X ℂ))
    ∪ (dualBoseMesner (𝕜 := ℂ) G x : Set (Matrix X X ℂ))
    ∪ (dualBoseMesner (𝕜 := ℂ) G y : Set (Matrix X X ℂ)))

/-- A submodule stable under `T(x)` and under `T(y)` is stable under `T(x,y)`. -/
theorem isStable_twoVertexAlgebra {G : SimpleGraph X} {x y : X} {W : Submodule ℂ (X → ℂ)}
    (hx : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hy : IsStable (subconstituentAlgebra (𝕜 := ℂ) G y).toSubalgebra W) :
    IsStable (twoVertexAlgebra G x y) W := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with (ha | ha) | ha
    · exact hx a (boseMesner_le_subconstituentAlgebra G x ha)
    · exact hx a (dualBoseMesner_le_subconstituentAlgebra G x ha)
    · exact hy a (dualBoseMesner_le_subconstituentAlgebra G y ha)
  | algebraMap r =>
    intro w hw
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact W.smul_mem r hw
  | add a b _ _ ha hb =>
    intro w hw
    rw [Matrix.add_mulVec]
    exact W.add_mem (ha w hw) (hb w hw)
  | mul a b _ _ ha hb =>
    intro w hw
    rw [← Matrix.mulVec_mulVec]
    exact ha _ (hb w hw)

namespace QPolyData

variable {G : SimpleGraph X} {x : X} {D : ℕ} {Y : DRGData G x D} (Q : QPolyData Y)

include Q in
/-- Lecture 40: `H := T(x)ŷ = T(y)x̂` (Lemma 39.4) is a `T(x,y)`-module. -/
theorem isStable_twoVertexAlgebra_cyclicModule (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) :
    IsStable (twoVertexAlgebra G x y) (cyclicModule G x (Pi.single y 1)) := by
  refine isStable_twoVertexAlgebra (DRGData.qe_isStable_cyclicModule _) ?_
  rw [← Q.cyclicModule_single_eq h5 hthin hy]
  exact DRGData.qe_isStable_cyclicModule _

end QPolyData

/-! ## Lemma 40.2: the local multiplicities `m̃(λ)` -/

/-- Nonzero pairwise orthogonal idempotent matrices are linearly independent. -/
theorem linearIndepOn_of_orthogonal_idempotents {S : Set (Matrix X X ℂ)}
    (hid : ∀ p ∈ S, p * p = p) (hne : ∀ p ∈ S, p ≠ 0)
    (horth : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p * q = 0) : LinearIndepOn ℂ id S := by
  by_contra h
  obtain ⟨f, hfS, hsum, hf0⟩ := linearDepOn_iff.mp h
  rw [Finsupp.mem_supported] at hfS
  obtain ⟨j, hj⟩ : ∃ j, f j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hf0 (Finsupp.ext hc)
  have hjS : j ∈ S := hfS (Finsupp.mem_support_iff.mpr hj)
  have h2 := congrArg (fun M => j * M) hsum
  simp only [Matrix.mul_zero, Finset.mul_sum, Matrix.mul_smul, id] at h2
  rw [Finset.sum_eq_single j] at h2
  · rw [hid j hjS] at h2
    exact hne j hjS ((smul_eq_zero.mp h2).resolve_left hj)
  · intro i hi hij
    rw [horth j hjS i (hfS hi) (Ne.symm hij), smul_zero]
  · intro hj'
    exact absurd (Finsupp.notMem_support_iff.mp hj') hj


/-- The nonsingularity claim in the proof of **Lemma 40.2 (i)** (`tilde-mi`), which the notes
left open ("Computation is not completed") until commit 8638e9c, where it became Lemma
`five-span` (`QPolyData.lemma40_five_span`, which uses this lemma).  With `g(λ) = b₂(λ+1)/den(λ)`,
`den(λ) = b₁ + (λ+1)e - (λ+1)²` (`factDen`), the vectors `(1, λ, g(λ), λg(λ))`, `λ ∈ Λ`, are
linearly independent whenever `|Λ| ≤ 4`, `b₁ ≠ 0`, `b₂ ≠ 0` and `den ≠ 0` on `Λ`: a homogeneous
solution `m` of the four equations vanishes.  The proof is the interpolation
`exists_fact_interp` (a polynomial of degree `≤ 3` vanishing at four points is zero, and
`den(-1) = b₁ ≠ 0`, `den` has degree `2`). -/
theorem localSystem_eq_zero {Λ : Finset ℂ} (hΛ : Λ.card ≤ 4) {b₁ e b₂ : ℂ} (hb₁ : b₁ ≠ 0)
    (hb₂ : b₂ ≠ 0) (hden : ∀ η ∈ Λ, factDen b₁ e η ≠ 0) {m : ℂ → ℂ}
    (h1 : ∑ η ∈ Λ, m η = 0) (h2 : ∑ η ∈ Λ, η * m η = 0)
    (h3 : ∑ η ∈ Λ, b₂ * (η + 1) / factDen b₁ e η * m η = 0)
    (h4 : ∑ η ∈ Λ, η * (b₂ * (η + 1) / factDen b₁ e η) * m η = 0) :
    ∀ η ∈ Λ, m η = 0 := by
  intro η₀ hη₀
  obtain ⟨c₀, c₁, c₂, c₃, hc⟩ :=
    exists_fact_interp (e := e) hΛ hb₁ hb₂ (fun η => if η = η₀ then (1 : ℂ) else 0)
  have hf : ∀ η ∈ Λ, (if η = η₀ then (1 : ℂ) else 0)
      = c₀ + c₁ * η + c₂ * (b₂ * (η + 1) / factDen b₁ e η)
        + c₃ * (η * (b₂ * (η + 1) / factDen b₁ e η)) := by
    intro η hη
    have hd := hden η hη
    have h := hc η hη
    generalize (if η = η₀ then (1 : ℂ) else 0) = t at h ⊢
    field_simp
    linear_combination h
  calc m η₀ = ∑ η ∈ Λ, (if η = η₀ then (1 : ℂ) else 0) * m η := by
        simp [Finset.sum_ite_eq', hη₀]
    _ = ∑ η ∈ Λ, (c₀ + c₁ * η + c₂ * (b₂ * (η + 1) / factDen b₁ e η)
          + c₃ * (η * (b₂ * (η + 1) / factDen b₁ e η))) * m η :=
        Finset.sum_congr rfl fun η hη => by rw [hf η hη]
    _ = c₀ * ∑ η ∈ Λ, m η + c₁ * ∑ η ∈ Λ, η * m η
          + c₂ * ∑ η ∈ Λ, b₂ * (η + 1) / factDen b₁ e η * m η
          + c₃ * ∑ η ∈ Λ, η * (b₂ * (η + 1) / factDen b₁ e η) * m η := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun η _ => by ring
    _ = 0 := by rw [h1, h2, h3, h4]; ring


namespace DRGData

variable {G : SimpleGraph X} {x : X} {D : ℕ}

/-- The `η`-eigenspace of `Ã` on `(E*₁V)_{new} = E*₁V ∩ ker J̃`:
`{v | E*₁v = v, J̃v = 0, Ãv = ηv}` (lecture 40, before Lemma 40.2). -/
def newEigenspace (Y : DRGData G x D) (η : ℂ) : Submodule ℂ (X → ℂ) where
  carrier := {v | subconst (𝕜 := ℂ) G x 1 *ᵥ v = v ∧ Y.tildeJ *ᵥ v = 0 ∧ Y.tildeA *ᵥ v = η • v}
  add_mem' := by
    rintro v w ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    exact ⟨by rw [Matrix.mulVec_add, h1, h1'], by rw [Matrix.mulVec_add, h2, h2', add_zero],
      by rw [Matrix.mulVec_add, h3, h3', smul_add]⟩
  zero_mem' := ⟨Matrix.mulVec_zero _, Matrix.mulVec_zero _, by rw [Matrix.mulVec_zero, smul_zero]⟩
  smul_mem' := by
    rintro c v ⟨h1, h2, h3⟩
    exact ⟨by rw [Matrix.mulVec_smul, h1], by rw [Matrix.mulVec_smul, h2, smul_zero],
      by rw [Matrix.mulVec_smul, h3, smul_comm]⟩

/-- Membership in the new eigenspace: `E*₁v = v`, `J̃v = 0` and `Ãv = ηv`. -/
theorem mem_newEigenspace {Y : DRGData G x D} {η : ℂ} {v : X → ℂ} :
    v ∈ Y.newEigenspace η ↔ subconst (𝕜 := ℂ) G x 1 *ᵥ v = v ∧ Y.tildeJ *ᵥ v = 0 ∧
      Y.tildeA *ᵥ v = η • v :=
  Iff.rfl

/-- The local multiplicity `m̃(η)`: the multiplicity of `η` as an eigenvalue of `Ã` on
`(E*₁V)_{new}` (the notes' `m̃_i` for `η = a₀(Wᵢ)`, Lemma 40.2). -/
def localMult (Y : DRGData G x D) (η : ℂ) : ℕ := Module.finrank ℂ (Y.newEigenspace η)

end DRGData

/-- `a⁺(λ) = γ₁/c₂ - 1 - Ψ`, the eigenvalue of `A⁺` on `E*₁W` for a thin irreducible module
`W` of endpoint `1` with local eigenvalue `a₀(W) = λ` (**Lemma 40.1 (iv)**,
`QPolyData.lemma40_1_endpoint1`). -/
def localAplus (G : SimpleGraph X) (x : X) (η Ψ : ℂ) : ℂ :=
  QPolyData.lemma40Gamma1 G x η / cval G x 2 - 1 - Ψ

/-- `a⁻(λ) = λ(γ₁/c₂ - 1 - 2Ψ) - a₂/c₂` (**Lemma 40.1 (v)**). -/
def localAminus (G : SimpleGraph X) (x : X) (η Ψ : ℂ) : ℂ :=
  η * (QPolyData.lemma40Gamma1 G x η / cval G x 2 - 1 - 2 * Ψ) - (aval G x 2 : ℂ) / cval G x 2

/-- The eigenvalue of `A⁻` on the primary component `Span(S₁)` (the notes' `⋆`, computed in the
HS memo of Lemma 40.1). -/
def primaryAminus (G : SimpleGraph X) (x : X) (Ψ : ℂ) : ℂ :=
  ((aval G x 1 : ℂ) - 1) * ((aval G x 2 : ℂ) / cval G x 2)
    + ((valency G x : ℂ) - 2 * aval G x 1) * Ψ

/-- If `A` commutes with `P`, so does every polynomial in `A`. -/
theorem aeval_mul_comm_of_mul_comm {A P : Matrix X X ℂ} (h : A * P = P * A)
    (p : Polynomial ℂ) : Polynomial.aeval A p * P = P * Polynomial.aeval A p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, (Commute.pow_left h n).eq]

namespace QPolyData

variable {G : SimpleGraph X} {x : X} {D : ℕ} {Y : DRGData G x D} (Q : QPolyData Y)

/-- `Λ`: the roots of the Terwilliger polynomial (`QPolyData.terwilligerPoly`).  It contains the
local eigenvalue `a₀(W)` of every thin irreducible module of endpoint `1`, for every base vertex
(`QPolyData.endpoint1_mem_roots_at`), and it does not depend on the base vertex
(`QPolyData.terwilligerPoly_rebase`).  These are the notes' `a₀(W₁), …, a₀(W₄)`. -/
def localEigenvalues : Finset ℂ := Q.terwilligerPoly.roots.toFinset

/-- There are at most four local eigenvalues (roots of the quartic of Lemma 40.1). -/
theorem localEigenvalues_card_le : Q.localEigenvalues.card ≤ 4 :=
  (Multiset.toFinset_card_le _).trans Q.terwilligerPoly_roots_card_le

/-- `η` is a local eigenvalue iff it is a root of the Terwilliger polynomial of Lemma 40.1. -/
theorem mem_localEigenvalues {η : ℂ} :
    η ∈ Q.localEigenvalues ↔ Q.terwilligerPoly.eval η = 0 := by
  rw [localEigenvalues, Multiset.mem_toFinset, Polynomial.mem_roots Q.terwilligerPoly_ne_zero,
    Polynomial.IsRoot.def]

/-- The set of local eigenvalues does not depend on the base vertex. -/
theorem localEigenvalues_rebase (z : X) : (Q.rebase z).localEigenvalues = Q.localEigenvalues := by
  rw [localEigenvalues, localEigenvalues, Q.terwilligerPoly_rebase]

include Q in
/-- WE1's `p⁺⁺(η)` is the denominator `factDen` used in the Fact. -/
theorem pPlusPlus_eq_factDen (η : ℂ) :
    pPlusPlus G x η = factDen (bval G x 1) ((aval G x 1 : ℂ) + 2 - cval G x 2) η := by
  rw [pPlusPlus, factDen, Q.valency_eq_L40]; ring

/-- The denominator `b₁ + (η+1)(a₁+2-c₂) - (η+1)²` does not vanish at a local eigenvalue. -/
theorem factDen_ne_zero_of_mem {η : ℂ} (hη : η ∈ Q.localEigenvalues) :
    factDen (bval G x 1) ((aval G x 1 : ℂ) + 2 - cval G x 2) η ≠ 0 := by
  rw [← Q.pPlusPlus_eq_factDen]
  exact Q.pPlusPlus_ne_zero_of_root ((Q.mem_localEigenvalues).mp hη)

include Q in
/-- `γ₁(η)/c₂ = b₂(η+1)/(b₁ + (η+1)(a₁+2-c₂) - (η+1)²)` (formula of Lemma 40.1). -/
theorem lemma40Gamma1_div_eq (η : ℂ) :
    lemma40Gamma1 G x η / cval G x 2
      = (bval G x 2 : ℂ) * (η + 1) / factDen (bval G x 1) ((aval G x 1 : ℂ) + 2 - cval G x 2) η := by
  have hc2 : (cval G x 2 : ℂ) ≠ 0 := by exact_mod_cast Q.bval_one_cval_two_ne_zero.2
  rw [lemma40Gamma1, factDen]
  field_simp

/-- A vector of a new eigenspace of `Ã` is `0` unless its eigenvalue is a root of the
Terwilliger polynomial (the module it generates is thin irreducible of endpoint `1`). -/
theorem eq_zero_of_mem_newEigenspace
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {η : ℂ} {v : X → ℂ} (hv : v ∈ Y.newEigenspace η) (hη : η ∉ Q.localEigenvalues) : v = 0 := by
  by_contra hv0
  obtain ⟨h1, hJ, hA⟩ := hv
  apply hη
  rw [Q.mem_localEigenvalues]
  have hirr := Q.cyclicModule_isIrreducible_of_eigen hv0 h1 hJ hA
  exact Q.terwilligerPoly_eval_eq_zero_of_mem (DRGData.qe_isStable_cyclicModule v) (hthin _ hirr)
    (DRGData.qe_mem_cyclicModule v) hv0 h1 hJ hA

include Q in
/-- **Lemma 40.1 (iv)** on `(E*₁V)_{new}`: `A⁺v = a⁺(λ)v` for `v` in the `λ`-eigenspace. -/
theorem aplusMat_mulVec_of_mem_newEigenspace
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {η : ℂ} {v : X → ℂ} (hv : v ∈ Y.newEigenspace η) (Ψ : ℂ) :
    aplusMat G x D Ψ *ᵥ v = localAplus G x η Ψ • v := by
  by_cases hv0 : v = 0
  · simp [hv0]
  obtain ⟨h1, hJ, hA⟩ := hv
  obtain ⟨hden, hrel⟩ := Q.aplusMat_neg_one_mulVec_of_eigen hthin hv0 h1 hJ hA
  have hAm : aplusMat G x D (-1) *ᵥ v = ((bval G x 2 : ℂ) * (η + 1)
      / factDen (bval G x 1) ((aval G x 1 : ℂ) + 2 - cval G x 2) η) • v := by
    rw [div_eq_inv_mul, ← smul_smul, ← hrel, smul_smul, inv_mul_cancel₀ hden, one_smul]
  have hP : aplusMat G x D Ψ = aplusMat G x D (-1) - (Ψ + 1) • subconst (𝕜 := ℂ) G x 1 := by
    rw [aplusMat_neg_one_eq (G := G) (x := x) (D := D) Ψ, add_sub_cancel_right]
  rw [hP, Matrix.sub_mulVec, hAm, Matrix.smul_mulVec, h1, ← sub_smul, localAplus,
    Q.lemma40Gamma1_div_eq]
  congr 1
  ring

include Q in
/-- **Lemma 40.1 (v)** on `(E*₁V)_{new}`: `A⁻v = a⁻(λ)v` for `v` in the `λ`-eigenspace. -/
theorem aminusMat_mulVec_of_mem_newEigenspace
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {η : ℂ} {v : X → ℂ} (hv : v ∈ Y.newEigenspace η) (Ψ : ℂ) :
    aminusMat Y Ψ *ᵥ v = localAminus G x η Ψ • v := by
  have hAp := Q.aplusMat_mulVec_of_mem_newEigenspace hthin hv Ψ
  obtain ⟨h1, hJ, hA⟩ := hv
  rw [aminusMat, Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hAp,
    Matrix.mulVec_smul, hA, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Matrix.sub_mulVec, hJ, hA, h1, localAminus, localAplus]
  module

/-! ### The spectral projections `e_λ` -/

include Q in
/-- `P = E*₁ - k⁻¹J̃` is an idempotent with `PE*₁ = P` and `PJ̃ = 0`. -/
theorem Pm_mul_facts : Pm_aux5D Y * Pm_aux5D Y = Pm_aux5D Y ∧
    Pm_aux5D Y * subconst (𝕜 := ℂ) G x 1 = Pm_aux5D Y ∧ Pm_aux5D Y * Y.tildeJ = 0 := by
  obtain ⟨hJP, hEP, -⟩ := Q.Pm_facts_aux5D
  have hk := Q.valency_ne_zero_aux5D
  refine ⟨?_, ?_, ?_⟩
  · calc Pm_aux5D Y * Pm_aux5D Y
        = (subconst (𝕜 := ℂ) G x 1 - (valency G x : ℂ)⁻¹ • Y.tildeJ) * Pm_aux5D Y := rfl
      _ = Pm_aux5D Y := by rw [Matrix.sub_mul, Matrix.smul_mul, hEP, hJP, smul_zero, sub_zero]
  · rw [Pm_aux5D, Matrix.sub_mul, Matrix.smul_mul, subconst_mul_self,
      (DRGData.tildeJ_mul_e1star Y).1]
  · rw [Pm_aux5D, Matrix.sub_mul, Matrix.smul_mul, (DRGData.tildeJ_mul_e1star Y).2,
      DRGData.tildeJ_mul_tildeJ, smul_smul, inv_mul_cancel₀ hk, one_smul, sub_self]

/-- `P` fixes the new eigenspaces. -/
theorem Pm_mulVec_of_mem {η : ℂ} {v : X → ℂ} (hv : v ∈ Y.newEigenspace η) :
    Pm_aux5D Y *ᵥ v = v := by
  rw [Pm_aux5D, Matrix.sub_mulVec, Matrix.smul_mulVec, hv.1, hv.2.1, smul_zero, sub_zero]

include Q in
/-- `E*₁V` splits as `Span(S₁) ⊕ (E*₁V)_{new}`, and `P = E*₁ - k⁻¹J̃` projects an eigenvector
of `Ã` onto a new eigenspace. -/
theorem Pm_mulVec_eigenvectorBasis_mem (j : X) :
    Pm_aux5D Y *ᵥ ⇑((tildeA_isHermitian_aux5D Y).eigenvectorBasis j)
      ∈ Y.newEigenspace (((tildeA_isHermitian_aux5D Y).eigenvalues j : ℝ) : ℂ) := by
  obtain ⟨hJP, hEP, hAP⟩ := Q.Pm_facts_aux5D
  have hA := tildeA_isHermitian_aux5D Y
  have hv := hA.mulVec_eigenvectorBasis j
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hv
  refine ⟨by rw [Matrix.mulVec_mulVec, hEP], by rw [Matrix.mulVec_mulVec, hJP, Matrix.zero_mulVec],
    ?_⟩
  rw [Matrix.mulVec_mulVec, hAP, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rfl

/-- The orthogonal projection `e_λ` of the notes' proof of Lemma 40.2 onto the `λ`-eigenspace of
`Ã` on `(E*₁V)_{new}`: `e_λ = P·L_λ(Ã)` with `P = E*₁ - k⁻¹J̃` and `L_λ` the Lagrange basis
polynomial of `λ` for the node set `Λ` (`localEigenvalues`). -/
def localProj (η : ℂ) : Matrix X X ℂ :=
  Pm_aux5D Y * Polynomial.aeval Y.tildeA (Lagrange.basis Q.localEigenvalues id η)

/-- `e_μ` acts on the new eigenspace for `η` as `1` if `μ = η` and `0` otherwise. -/
theorem localProj_mulVec_of_mem
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {μ η : ℂ} (hμ : μ ∈ Q.localEigenvalues) {v : X → ℂ} (hv : v ∈ Y.newEigenspace η) :
    Q.localProj μ *ᵥ v = if η = μ then v else 0 := by
  rw [localProj, ← Matrix.mulVec_mulVec, aeval_mulVec_of_eigen_aux5D hv.2.2, Matrix.mulVec_smul,
    Pm_mulVec_of_mem hv]
  by_cases hv0 : v = 0
  · simp [hv0]
  have hη : η ∈ Q.localEigenvalues := by
    by_contra h
    exact hv0 (Q.eq_zero_of_mem_newEigenspace hthin hv h)
  split_ifs with h
  · subst h
    have := Lagrange.eval_basis_self (v := id) (Set.injOn_id (Q.localEigenvalues : Set ℂ)) hμ
    rw [id] at this
    rw [this, one_smul]
  · have := Lagrange.eval_basis_of_ne (v := id) (s := Q.localEigenvalues) (Ne.symm h) hη
    rw [id] at this
    rw [this, zero_smul]

/-- `e_η P = e_η`. -/
theorem localProj_mul_Pm (η : ℂ) : Q.localProj η * Pm_aux5D Y = Q.localProj η := by
  obtain ⟨-, -, hAP⟩ := Q.Pm_facts_aux5D
  rw [localProj, Matrix.mul_assoc, aeval_mul_comm_of_mul_comm hAP, ← Matrix.mul_assoc,
    Q.Pm_mul_facts.1]

/-- Action of `e_μ` on an eigenvector basis of the Hermitian matrix `Ã`. -/
theorem localProj_mulVec_eigenvectorBasis
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {μ : ℂ} (hμ : μ ∈ Q.localEigenvalues) (j : X) :
    Q.localProj μ *ᵥ ⇑((tildeA_isHermitian_aux5D Y).eigenvectorBasis j)
      = if (((tildeA_isHermitian_aux5D Y).eigenvalues j : ℝ) : ℂ) = μ then
          Pm_aux5D Y *ᵥ ⇑((tildeA_isHermitian_aux5D Y).eigenvectorBasis j) else 0 := by
  rw [← Q.localProj_mul_Pm, ← Matrix.mulVec_mulVec,
    Q.localProj_mulVec_of_mem hthin hμ (Q.Pm_mulVec_eigenvectorBasis_mem j)]

/-- If `M` acts on each new eigenspace of `Ã` as a scalar `μ(η)`, then `MP = Σ_λ μ(λ)e_λ`. -/
theorem mul_Pm_eq_sum
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {M : Matrix X X ℂ} (μf : ℂ → ℂ)
    (hM : ∀ η v, v ∈ Y.newEigenspace η → M *ᵥ v = μf η • v) :
    M * Pm_aux5D Y = ∑ η ∈ Q.localEigenvalues, μf η • Q.localProj η := by
  have hA := tildeA_isHermitian_aux5D Y
  rw [← sub_eq_zero]
  apply eq_zero_of_mulVec_eigenvectorBasis_aux5D hA
  intro j
  have hw := Q.Pm_mulVec_eigenvectorBasis_mem j
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hM _ _ hw, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]
  rw [Finset.sum_congr rfl fun μ hμ => by rw [Q.localProj_mulVec_eigenvectorBasis hthin hμ j]]
  simp only [smul_ite, smul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · exact sub_self _
  · rw [Q.eq_zero_of_mem_newEigenspace hthin hw h, smul_zero, sub_zero]

/-- Two matrices that agree on an eigenvector basis of `Ã` are equal. -/
theorem ext_eigenvectorBasis {M N : Matrix X X ℂ}
    (h : ∀ j, M *ᵥ ⇑((tildeA_isHermitian_aux5D Y).eigenvectorBasis j)
      = N *ᵥ ⇑((tildeA_isHermitian_aux5D Y).eigenvectorBasis j)) : M = N := by
  rw [← sub_eq_zero]
  exact eq_zero_of_mulVec_eigenvectorBasis_aux5D (tildeA_isHermitian_aux5D Y)
    fun j => by rw [Matrix.sub_mulVec, h j, sub_self]

/-- `e_λe_μ = δ_{λμ}e_λ`. -/
theorem localProj_mul_localProj
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {μ ν : ℂ} (hμ : μ ∈ Q.localEigenvalues) (hν : ν ∈ Q.localEigenvalues) :
    Q.localProj μ * Q.localProj ν = if μ = ν then Q.localProj μ else 0 := by
  apply ext_eigenvectorBasis
  intro j
  have hw := Q.Pm_mulVec_eigenvectorBasis_mem j
  rw [← Matrix.mulVec_mulVec, Q.localProj_mulVec_eigenvectorBasis hthin hν j]
  have hμ' := Q.localProj_mulVec_of_mem hthin hμ hw
  by_cases hμν : μ = ν
  · subst hμν
    simp only [↓reduceIte]
    rw [Q.localProj_mulVec_eigenvectorBasis hthin hμ j]
    by_cases h : (((tildeA_isHermitian_aux5D Y).eigenvalues j : ℝ) : ℂ) = μ
    · simp only [h, ↓reduceIte] at hμ' ⊢
      exact hμ'
    · simp [h]
  · have hνμ : ν ≠ μ := fun h => hμν h.symm
    by_cases h : (((tildeA_isHermitian_aux5D Y).eigenvalues j : ℝ) : ℂ) = ν
    · simp only [h, hνμ, hμν, ↓reduceIte] at hμ' ⊢
      rw [hμ', Matrix.zero_mulVec]
    · simp [h, hμν]

/-- `e_λ` maps into the `λ`-eigenspace of `Ã` on `(E*₁V)_{new}`. -/
theorem localProj_mulVec_mem
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {μ : ℂ} (hμ : μ ∈ Q.localEigenvalues) (v : X → ℂ) :
    Q.localProj μ *ᵥ v ∈ Y.newEigenspace μ := by
  obtain ⟨hJP, hEP, -⟩ := Q.Pm_facts_aux5D
  have hE : subconst (𝕜 := ℂ) G x 1 * Q.localProj μ = Q.localProj μ := by
    rw [localProj, ← Matrix.mul_assoc, hEP]
  have hJ : Y.tildeJ * Q.localProj μ = 0 := by
    rw [localProj, ← Matrix.mul_assoc, hJP, Matrix.zero_mul]
  have hA : Y.tildeA * Q.localProj μ = μ • Q.localProj μ := by
    apply ext_eigenvectorBasis
    intro j
    have hw := Q.Pm_mulVec_eigenvectorBasis_mem j
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Q.localProj_mulVec_eigenvectorBasis hthin hμ j]
    by_cases h : (((tildeA_isHermitian_aux5D Y).eigenvalues j : ℝ) : ℂ) = μ
    · simp only [h, ↓reduceIte]
      rw [hw.2.2, h]
    · simp [h]
  exact ⟨by rw [Matrix.mulVec_mulVec, hE], by rw [Matrix.mulVec_mulVec, hJ, Matrix.zero_mulVec],
    by rw [Matrix.mulVec_mulVec, hA, Matrix.smul_mulVec]⟩

/-- `tr e_λ = rank e_λ = m̃(λ)` (proof of Lemma 40.2 (i)). -/
theorem trace_localProj
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {μ : ℂ} (hμ : μ ∈ Q.localEigenvalues) :
    (Q.localProj μ).trace = (Y.localMult μ : ℂ) := by
  rw [← Matrix.trace_toLin'_eq]
  have hP : LinearMap.IsProj (Y.newEigenspace μ) (Matrix.toLin' (Q.localProj μ)) :=
    ⟨fun v => by rw [Matrix.toLin'_apply]; exact Q.localProj_mulVec_mem hthin hμ v,
      fun v hv => by
        rw [Matrix.toLin'_apply, Q.localProj_mulVec_of_mem hthin hμ hv]
        simp⟩
  rw [hP.trace]
  rfl

/-- `m̃(λ) = 0` unless `λ ∈ Λ`. -/
theorem localMult_eq_zero_of_not_mem
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {μ : ℂ} (hμ : μ ∉ Q.localEigenvalues) : Y.localMult μ = 0 := by
  rw [DRGData.localMult, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  exact fun v hv => Q.eq_zero_of_mem_newEigenspace hthin hv hμ

/-- `tr E*₁ = k`. -/
theorem trace_subconst_one : (subconst (𝕜 := ℂ) G x 1).trace = (valency G x : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, subconst_apply, ↓reduceIte]
  rw [Finset.sum_boole, valency, SimpleGraph.neighborFinset_eq_filter]
  congr 2
  ext u
  simp [SimpleGraph.dist_eq_one_iff_adj]

/-- `tr J̃ = k`. -/
theorem trace_tildeJ : Y.tildeJ.trace = (valency G x : ℂ) := by
  rw [← trace_subconst_one (G := G) (x := x)]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Matrix.diag, DRGData.tildeJ_apply, subconst_apply, ↓reduceIte]
  split_ifs <;> simp

/-- If `M` acts on `1₁ = E*₁𝟙` as the scalar `c`, then `MJ̃ = cJ̃`. -/
theorem mul_tildeJ_of_mulVec_sphereSum {M : Matrix X X ℂ} {c : ℂ}
    (h : M *ᵥ sphereSum G x 1 = c • sphereSum G x 1) : M * Y.tildeJ = c • Y.tildeJ := by
  ext u v
  have hu := congrFun h u
  simp only [Matrix.mulVec, dotProduct, sphereSum, Pi.smul_apply, smul_eq_mul] at hu
  rw [Matrix.mul_apply, Matrix.smul_apply, DRGData.tildeJ_apply, smul_eq_mul]
  simp_rw [DRGData.tildeJ_apply]
  by_cases hv : G.dist x v = 1
  · simp only [hv, ↓reduceIte, mul_one]
    exact hu
  · simp [hv]

/-- The expansion `M = μ₀e₀ + Σ_λ μ(λ)e_λ` (`e₀ = k⁻¹J̃`) of an `M` with `ME*₁ = M` acting as
scalars on `Span(S₁)` and on the new eigenspaces. -/
theorem eq_expansion
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {M : Matrix X X ℂ} (μ₀ : ℂ) (μf : ℂ → ℂ) (hME : M * subconst (𝕜 := ℂ) G x 1 = M)
    (hMS : M *ᵥ sphereSum G x 1 = μ₀ • sphereSum G x 1)
    (hM : ∀ η v, v ∈ Y.newEigenspace η → M *ᵥ v = μf η • v) :
    M = μ₀ • ((valency G x : ℂ)⁻¹ • Y.tildeJ)
      + ∑ η ∈ Q.localEigenvalues, μf η • Q.localProj η := by
  conv_lhs => rw [← hME, e1_eq_aux5D Y, Matrix.mul_add, Matrix.mul_smul,
    mul_tildeJ_of_mulVec_sphereSum hMS, Q.mul_Pm_eq_sum hthin μf hM]
  rw [smul_comm]

/-- Taking traces in `eq_expansion`. -/
theorem trace_of_expansion
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {M : Matrix X X ℂ} {μ₀ : ℂ} {μf : ℂ → ℂ}
    (h : M = μ₀ • ((valency G x : ℂ)⁻¹ • Y.tildeJ)
      + ∑ η ∈ Q.localEigenvalues, μf η • Q.localProj η) :
    M.trace = μ₀ + ∑ η ∈ Q.localEigenvalues, μf η * (Y.localMult η : ℂ) := by
  rw [h, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_tildeJ, Matrix.trace_sum]
  simp only [Matrix.trace_smul, smul_eq_mul]
  rw [inv_mul_cancel₀ Q.valency_ne_zero_aux5D, mul_one]
  exact congrArg _ (Finset.sum_congr rfl fun η hη => by rw [Q.trace_localProj hthin hη])


/-- `E*₁ = e₀ + Σ_λ e_λ`. -/
theorem expansion_e1
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W) :
    subconst (𝕜 := ℂ) G x 1 = (1 : ℂ) • ((valency G x : ℂ)⁻¹ • Y.tildeJ)
      + ∑ η ∈ Q.localEigenvalues, (fun _ => (1 : ℂ)) η • Q.localProj η :=
  Q.eq_expansion hthin 1 (fun _ => 1) (subconst_mul_self _ _ _)
    (by rw [e1_sphereSum_one, one_smul]) (fun _ _ hv => by rw [hv.1, one_smul])

/-- `Ã = a₁e₀ + Σ_λ λe_λ`. -/
theorem expansion_tildeA
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W) :
    Y.tildeA = (aval G x 1 : ℂ) • ((valency G x : ℂ)⁻¹ • Y.tildeJ)
      + ∑ η ∈ Q.localEigenvalues, id η • Q.localProj η :=
  Q.eq_expansion hthin _ id (DRGData.tildeA_mul_e1star Y).1 tildeA_mulVec_sphereSum_one
    (fun _ _ hv => hv.2.2)

/-- `A⁺ = (a₂/c₂ - Ψ)e₀ + Σ_λ a⁺(λ)e_λ` (the table in the proof of Lemma 40.2). -/
theorem expansion_aplus
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    (Ψ : ℂ) :
    aplusMat G x D Ψ = ((aval G x 2 : ℂ) / cval G x 2 - Ψ) • ((valency G x : ℂ)⁻¹ • Y.tildeJ)
      + ∑ η ∈ Q.localEigenvalues, (fun η => localAplus G x η Ψ) η • Q.localProj η :=
  Q.eq_expansion hthin _ _ (Q.mul_e1_mul_tildeJ_of_mem (Q.aplusMat_mem Ψ)).1
    (Q.aplusMat_sphereSum_one Ψ) (fun _ _ hv => Q.aplusMat_mulVec_of_mem_newEigenspace hthin hv Ψ)

/-- `A⁻ = ⋆e₀ + Σ_λ a⁻(λ)e_λ`. -/
theorem expansion_aminus
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    (Ψ : ℂ) :
    aminusMat Y Ψ = primaryAminus G x Ψ • ((valency G x : ℂ)⁻¹ • Y.tildeJ)
      + ∑ η ∈ Q.localEigenvalues, (fun η => localAminus G x η Ψ) η • Q.localProj η :=
  Q.eq_expansion hthin _ _ (Q.mul_e1_mul_tildeJ_of_mem (Q.aminusMat_mem Ψ)).1
    (Q.aminusMat_sphereSum_one Ψ)
    (fun _ _ hv => Q.aminusMat_mulVec_of_mem_newEigenspace hthin hv Ψ)

/-- `tr Ã = 0`. -/
theorem trace_tildeA : Y.tildeA.trace = 0 := by
  refine Finset.sum_eq_zero fun u _ => ?_
  simp [Matrix.diag, DRGData.tildeA_apply]

include Q in
/-- **Lemma 40.2 (i)**, the trace equations.  With `Ψ = Ψ(x,y)` for an edge `xy` and `Λ` the
roots of the Terwilliger polynomial (which contains every local eigenvalue `a₀(W)`), taking the
trace of `E*₁, Ã, A⁺, A⁻` written in the projections `e₀ = k⁻¹J̃, e_λ` gives
`k = 1 + Σ m̃(λ)`, `0 = a₁ + Σ λm̃(λ)`, `0 = (a₂/c₂ - Ψ) + Σ a⁺(λ)m̃(λ)` and
`0 = ⋆ + Σ a⁻(λ)m̃(λ)` (the trace of `J̃` gives `k = k`).  The eigenvalues are those of
Lemma 40.1 (`localAplus`, `localAminus`, `primaryAminus`). -/
theorem localMult_trace_eqs (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) :
    (valency G x : ℂ) = 1 + ∑ η ∈ Q.localEigenvalues, (Y.localMult η : ℂ)
    ∧ 0 = (aval G x 1 : ℂ) + ∑ η ∈ Q.localEigenvalues, η * (Y.localMult η : ℂ)
    ∧ 0 = ((aval G x 2 : ℂ) / cval G x 2 - psiXY G x D y)
        + ∑ η ∈ Q.localEigenvalues, localAplus G x η (psiXY G x D y) * (Y.localMult η : ℂ)
    ∧ 0 = primaryAminus G x (psiXY G x D y)
        + ∑ η ∈ Q.localEigenvalues, localAminus G x η (psiXY G x D y) * (Y.localMult η : ℂ) := by
  set Ψ := psiXY G x D y
  have hΨ : ∀ v, G.Adj x v → psiXY G x D v = Ψ := fun v hv =>
    Q.psiXY_eq_of_adj_of_adj h5 hthin hv hy
  have ht := hthin x
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Q.trace_of_expansion ht (Q.expansion_e1 ht)
    rw [trace_subconst_one] at h
    simpa using h
  · have h := Q.trace_of_expansion ht (Q.expansion_tildeA ht)
    rw [trace_tildeA] at h
    simpa using h
  · have h := Q.trace_of_expansion ht (Q.expansion_aplus ht Ψ)
    rw [← h]
    refine (Finset.sum_eq_zero fun u _ => ?_).symm
    simp [Matrix.diag, Q.aplusMat_apply h5 hthin hΨ, deltaPlusComp]
  · have h := Q.trace_of_expansion ht (Q.expansion_aminus ht Ψ)
    rw [← h]
    refine (Finset.sum_eq_zero fun u _ => ?_).symm
    simp [Matrix.diag, Q.aminusMat_apply h5 hthin hΨ, deltaMinus11]


include Q in
/-- `localAplus` in terms of the intersection numbers (Lemma 40.1). -/
theorem localAplus_eq (η Ψ : ℂ) :
    localAplus G x η Ψ = (bval G x 2 : ℂ) * (η + 1)
      / factDen (bval G x 1) ((aval G x 1 : ℂ) + 2 - cval G x 2) η - 1 - Ψ := by
  rw [localAplus, Q.lemma40Gamma1_div_eq]

include Q in
/-- `localAminus` in terms of the intersection numbers (Lemma 40.1). -/
theorem localAminus_eq (η Ψ : ℂ) :
    localAminus G x η Ψ = η * ((bval G x 2 : ℂ) * (η + 1)
      / factDen (bval G x 1) ((aval G x 1 : ℂ) + 2 - cval G x 2) η) - (1 + 2 * Ψ) * η
        - (aval G x 2 : ℂ) / cval G x 2 := by
  rw [localAminus, Q.lemma40Gamma1_div_eq]; ring

include Q in
/-- **Lemma 40.2 (i)** (`tilde-mi`).  The local multiplicities `m̃(λ)`, `λ ∈ Λ`, are the unique
solution of the trace equations `localMult_trace_eqs`, whose coefficients are intersection
numbers, `Ψ` and the roots `Λ` of the Terwilliger polynomial: any `m` satisfying the same four
equations agrees with `m̃` on `Λ` (and `m̃ = 0` off `Λ`, `localMult_eq_zero_of_not_mem`).  The
`e₀` entry of `A⁻` is `primaryAminus` `= (a₁-1)a₂/c₂ + (k-2a₁)Ψ`, the value the notes fill in
at commit 8638e9c.  The nonsingularity of the coefficient matrix, which the notes now derive
from Lemma `five-span` (`lemma40_five_span`) on the columns of the eigenvalues that occur, is
`localSystem_eq_zero`; here it is applied on all of `Λ` (where `m̃` may vanish), which is
slightly stronger. -/
theorem lemma40_2_i (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) {m : ℂ → ℂ}
    (h1 : (valency G x : ℂ) = 1 + ∑ η ∈ Q.localEigenvalues, m η)
    (h2 : 0 = (aval G x 1 : ℂ) + ∑ η ∈ Q.localEigenvalues, η * m η)
    (h3 : 0 = ((aval G x 2 : ℂ) / cval G x 2 - psiXY G x D y)
        + ∑ η ∈ Q.localEigenvalues, localAplus G x η (psiXY G x D y) * m η)
    (h4 : 0 = primaryAminus G x (psiXY G x D y)
        + ∑ η ∈ Q.localEigenvalues, localAminus G x η (psiXY G x D y) * m η) :
    ∀ η ∈ Q.localEigenvalues, m η = (Y.localMult η : ℂ) := by
  obtain ⟨t1, t2, t3, t4⟩ := Q.localMult_trace_eqs h5 hthin hy
  set Ψ := psiXY G x D y
  set Λ := Q.localEigenvalues
  set d : ℂ → ℂ := fun η => m η - (Y.localMult η : ℂ) with hd
  have hb₁ : (bval G x 1 : ℂ) ≠ 0 := by exact_mod_cast Q.bval_one_cval_two_ne_zero.1
  have hb₂ : (bval G x 2 : ℂ) ≠ 0 := by exact_mod_cast Q.bval_two_ne_zero
  have s1 : ∑ η ∈ Λ, d η = 0 := by
    simp only [hd, Finset.sum_sub_distrib]; linear_combination t1 - h1
  have s2 : ∑ η ∈ Λ, η * d η = 0 := by
    simp only [hd, mul_sub, Finset.sum_sub_distrib]; linear_combination t2 - h2
  have s3' : ∑ η ∈ Λ, localAplus G x η Ψ * d η = 0 := by
    simp only [hd, mul_sub, Finset.sum_sub_distrib]; linear_combination t3 - h3
  have s4' : ∑ η ∈ Λ, localAminus G x η Ψ * d η = 0 := by
    simp only [hd, mul_sub, Finset.sum_sub_distrib]; linear_combination t4 - h4
  set den := fun η => factDen (bval G x 1) ((aval G x 1 : ℂ) + 2 - cval G x 2) η
  have s3 : ∑ η ∈ Λ, (bval G x 2 : ℂ) * (η + 1) / den η * d η = 0 := by
    have : ∑ η ∈ Λ, (bval G x 2 : ℂ) * (η + 1) / den η * d η
        = ∑ η ∈ Λ, localAplus G x η Ψ * d η + (1 + Ψ) * ∑ η ∈ Λ, d η := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun η _ => by rw [Q.localAplus_eq]; ring
    rw [this, s3', s1]; ring
  have s4 : ∑ η ∈ Λ, η * ((bval G x 2 : ℂ) * (η + 1) / den η) * d η = 0 := by
    have : ∑ η ∈ Λ, η * ((bval G x 2 : ℂ) * (η + 1) / den η) * d η
        = ∑ η ∈ Λ, localAminus G x η Ψ * d η + (1 + 2 * Ψ) * ∑ η ∈ Λ, η * d η
          + (aval G x 2 : ℂ) / cval G x 2 * ∑ η ∈ Λ, d η := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun η _ => by rw [Q.localAminus_eq]; ring
    rw [this, s4', s2, s1]; ring
  intro η hη
  have := localSystem_eq_zero Q.localEigenvalues_card_le hb₁ hb₂
    (fun η hη => Q.factDen_ne_zero_of_mem hη) s1 s2 s3 s4 η hη
  simp only [hd] at this
  exact sub_eq_zero.mp this


include Q in
/-- **Lemma `five-span`**, added to the notes at commit 8638e9c.  (In the source it is the second
lemma of lecture 40, so once the book is rebuilt it is Lemma 40.2 and `tilde-mi`, `h` become
Lemmas 40.3, 40.4; this library still uses the numbers of the rendered book, where `tilde-mi`
is 40.2 and `h` is 40.3.)  Let `λ₁, …, λₙ` be
distinct eigenvalues of `Ã` on `(E*₁V)_{new}` (the finset `S`, each with a nonzero eigenspace
`Y.newEigenspace λ`), and let `a⁺(λ) = γ₁/c₂ - 1 - Ψ`, `a⁻(λ) = λ(γ₁/c₂ - 1 - 2Ψ) - a₂/c₂` be the
eigenvalues of `A⁺`, `A⁻` on `E*₁W` for a thin irreducible module `W` of endpoint `1` with
`a₀(W) = λ` (Lemma 40.1, `localAplus`, `localAminus`).  Then the `4 × n` matrix
`N = (1; λⱼ; a⁺(Wⱼ); a⁻(Wⱼ))` has rank `n`, and consequently
`E*₁TE*₁ = Span(J̃, E*₁, Ã, A⁺, A⁻)`.

The rank is proved as in the notes: row operations turn the rows into
`1, λ, γ₁/c₂, λγ₁/c₂`, and `localSystem_eq_zero` (interpolation through a polynomial of degree
`≤ 3`) shows that the columns are independent; the eigenvalues lie among the at most four roots
of the Terwilliger polynomial (`localMult_eq_zero_of_not_mem`), where `x₁(λ) ≠ 0`
(`factDen_ne_zero_of_mem`).  The rank statement holds for every scalar `Ψ`.  The span is
`e1TE1_eq_span_aplus_aminus` (the Fact of lecture 39), whose proof is a different interpolation
argument rather than the notes' coordinate table; like the notes' proof, it does not use
Lemma 39.4. -/
theorem lemma40_five_span
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    (Ψ : ℂ) {S : Finset ℂ} (hS : ∀ η ∈ S, Y.newEigenspace η ≠ ⊥) :
    (Matrix.of fun (i : Fin 4) (η : S) =>
        ![1, (η : ℂ), localAplus G x η Ψ, localAminus G x η Ψ] i).rank = S.card ∧
      QPolyData.e1TE1 (G := G) (x := x) = Submodule.span ℂ ({Y.tildeJ,
        subconst (𝕜 := ℂ) G x 1, Y.tildeA, aplusMat G x D Ψ, aminusMat Y Ψ} :
          Set (Matrix X X ℂ)) := by
  have hSΛ : S ⊆ Q.localEigenvalues := by
    intro η hη
    by_contra h
    apply hS η hη
    have := Q.localMult_eq_zero_of_not_mem hthin h
    rwa [DRGData.localMult, Submodule.finrank_eq_zero] at this
  refine ⟨?_, Q.e1TE1_eq_span_aplus_aminus hthin Ψ⟩
  set N : Matrix (Fin 4) S ℂ := Matrix.of fun (i : Fin 4) (η : S) =>
    ![1, (η : ℂ), localAplus G x η Ψ, localAminus G x η Ψ] i with hN
  have hb₁ : (bval G x 1 : ℂ) ≠ 0 := by exact_mod_cast Q.bval_one_cval_two_ne_zero.1
  have hb₂ : (bval G x 2 : ℂ) ≠ 0 := by exact_mod_cast Q.bval_two_ne_zero
  have hli : LinearIndependent ℂ N.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    set m : ℂ → ℂ := fun η => if h : η ∈ S then g ⟨η, h⟩ else 0 with hm
    have hconv : ∀ f : ℂ → ℂ, ∑ η ∈ S, f η * m η = ∑ i : S, g i * f i := by
      intro f
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hm, dif_pos i.2, Subtype.coe_eta]
      ring
    have hcoord : ∀ k : Fin 4, ∑ i : S, g i * N k i = 0 := by
      intro k
      have := congrFun hg k
      simpa [Finset.sum_apply, Matrix.col_apply] using this
    have s1 : ∑ η ∈ S, m η = 0 := by
      have := hconv (fun _ => 1)
      simp only [one_mul, mul_one] at this
      rw [this]
      simpa [hN] using hcoord 0
    have s2 : ∑ η ∈ S, η * m η = 0 := by
      rw [hconv (fun η => η)]
      simpa [hN] using hcoord 1
    have s3' : ∑ η ∈ S, localAplus G x η Ψ * m η = 0 := by
      rw [hconv (fun η => localAplus G x η Ψ)]
      simpa [hN] using hcoord 2
    have s4' : ∑ η ∈ S, localAminus G x η Ψ * m η = 0 := by
      rw [hconv (fun η => localAminus G x η Ψ)]
      simpa [hN] using hcoord 3
    set den := fun η => factDen (bval G x 1) ((aval G x 1 : ℂ) + 2 - cval G x 2) η
    have s3 : ∑ η ∈ S, (bval G x 2 : ℂ) * (η + 1) / den η * m η = 0 := by
      have : ∑ η ∈ S, (bval G x 2 : ℂ) * (η + 1) / den η * m η
          = ∑ η ∈ S, localAplus G x η Ψ * m η + (1 + Ψ) * ∑ η ∈ S, m η := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun η _ => by rw [Q.localAplus_eq]; ring
      rw [this, s3', s1]; ring
    have s4 : ∑ η ∈ S, η * ((bval G x 2 : ℂ) * (η + 1) / den η) * m η = 0 := by
      have : ∑ η ∈ S, η * ((bval G x 2 : ℂ) * (η + 1) / den η) * m η
          = ∑ η ∈ S, localAminus G x η Ψ * m η + (1 + 2 * Ψ) * ∑ η ∈ S, η * m η
            + (aval G x 2 : ℂ) / cval G x 2 * ∑ η ∈ S, m η := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun η _ => by rw [Q.localAminus_eq]; ring
      rw [this, s4', s2, s1]; ring
    intro i
    have h0 := localSystem_eq_zero ((Finset.card_le_card hSΛ).trans Q.localEigenvalues_card_le)
      hb₁ hb₂ (fun η hη => Q.factDen_ne_zero_of_mem (hSΛ hη)) s1 s2 s3 s4 i i.2
    simpa [hm, dif_pos i.2] using h0
  rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli, Fintype.card_coe]

include Q in
/-- **Lemma 40.2 (ii)** (`tilde-mi`).  `m̃(λ)` does not depend on the base vertex: for every
vertex `z` and every `λ`, the multiplicity of `λ` as an eigenvalue of `Ã(z)` on
`(E*₁(z)V)_{new}` equals that at `x`.  The notes' proof: the coefficients of the system of
Lemma 40.2 (i) are intersection numbers, `Ψ` (independent of the edge, Lemma 39.2,
`QPolyData.psiXY_eq_psiXY`) and the roots `Λ` of the Terwilliger polynomial, which is
independent of the base vertex (`terwilligerPoly_rebase`); the system has a unique solution. -/
theorem lemma40_2_ii (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    (z : X) (η : ℂ) : (Y.rebase z).localMult η = Y.localMult η := by
  by_cases hη : η ∈ Q.localEigenvalues
  · obtain ⟨y, hy⟩ := Q.exists_adj
    obtain ⟨y', hy'⟩ := (Q.rebase z).exists_adj
    have hΨ : psiXY G z D y' = psiXY G x D y := Q.psiXY_eq_psiXY h5 hthin hy' hy
    have hb : ∀ j, bval G z j = bval G x j := fun j => (Q.hbi z x j).1
    have ha : ∀ j, aval G z j = aval G x j := fun j => (Q.hbi z x j).2.1
    have hc : ∀ j, cval G z j = cval G x j := fun j => (Q.hbi z x j).2.2
    have hk : valency G z = valency G x := by
      rw [← bval_zero (Y.drg z), hb 0, bval_zero (Y.drg x)]
    obtain ⟨t1, t2, t3, t4⟩ := (Q.rebase z).localMult_trace_eqs h5 hthin hy'
    simp only [localEigenvalues_rebase, hΨ, hb, ha, hc, hk, localAplus, localAminus,
      primaryAminus, lemma40Gamma1] at t1 t2 t3 t4
    exact_mod_cast Q.lemma40_2_i h5 hthin hy (m := fun η => ((Y.rebase z).localMult η : ℂ))
      t1 t2 t3 t4 η hη
  · rw [Q.localMult_eq_zero_of_not_mem (hthin x) hη,
      (Q.rebase z).localMult_eq_zero_of_not_mem (hthin z) (by rwa [localEigenvalues_rebase])]

/-- `E*₁ e_η = e_η`. -/
theorem e1_mul_localProj (η : ℂ) :
    subconst (𝕜 := ℂ) G x 1 * Q.localProj η = Q.localProj η := by
  rw [localProj, ← Matrix.mul_assoc, Q.Pm_facts_aux5D.2.1]

/-- `e_η E*₁ = e_η`. -/
theorem localProj_mul_e1 (η : ℂ) :
    Q.localProj η * subconst (𝕜 := ℂ) G x 1 = Q.localProj η := by
  rw [← Q.localProj_mul_Pm, Matrix.mul_assoc, Q.Pm_mul_facts.2.1]

/-- `e_η ∈ T(x)`. -/
theorem localProj_mem_T (η : ℂ) :
    Q.localProj η ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra := by
  have hE := subconst_mem_T (G := G) (x := x) 1
  have hJ : Y.tildeJ ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hE Q.allOnes_mem_T) hE
  have hA : Y.tildeA ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hE (adj_mem_T (G := G) (x := x))) hE
  refine Subalgebra.mul_mem _ (Subalgebra.sub_mem _ hE (Subalgebra.smul_mem _ hJ _)) ?_
  rw [Polynomial.aeval_eq_sum_range]
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hA _) _

/-- `e_η ∈ E*₁TE*₁`. -/
theorem localProj_mem_e1TE1 (η : ℂ) :
    Q.localProj η ∈ QPolyData.e1TE1 (G := G) (x := x) :=
  Submodule.subset_span ⟨Q.localProj η, Q.localProj_mem_T η, by
    show subconst (𝕜 := ℂ) G x 1 * Q.localProj η * subconst (𝕜 := ℂ) G x 1 = Q.localProj η
    rw [Q.e1_mul_localProj, Q.localProj_mul_e1]⟩

/-- `e_η = 0` when `m̃_η = 0`. -/
theorem localProj_eq_zero
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {η : ℂ} (hη : η ∈ Q.localEigenvalues) (h0 : Y.localMult η = 0) : Q.localProj η = 0 := by
  have hbot : Y.newEigenspace η = ⊥ := Submodule.finrank_eq_zero.mp h0
  apply ext_eigenvectorBasis
  intro j
  have := Q.localProj_mulVec_mem hthin hη ⇑((tildeA_isHermitian_aux5D Y).eigenvectorBasis j)
  rw [hbot, Submodule.mem_bot] at this
  rw [this, Matrix.zero_mulVec]

/-- `e_η ≠ 0` when `m̃_η ≠ 0`. -/
theorem localProj_ne_zero
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {η : ℂ} (hη : η ∈ Q.localEigenvalues) (h0 : Y.localMult η ≠ 0) : Q.localProj η ≠ 0 := by
  intro h
  have := Q.trace_localProj hthin hη
  rw [h, Matrix.trace_zero] at this
  exact h0 (by exact_mod_cast this.symm)

/-- `J̃ e_η = 0`. -/
theorem tildeJ_mul_localProj (η : ℂ) : Y.tildeJ * Q.localProj η = 0 := by
  rw [localProj, ← Matrix.mul_assoc, Q.Pm_facts_aux5D.1, Matrix.zero_mul]

/-- `e_η J̃ = 0`. -/
theorem localProj_mul_tildeJ (η : ℂ) : Q.localProj η * Y.tildeJ = 0 := by
  rw [← Q.localProj_mul_Pm, Matrix.mul_assoc, Q.Pm_mul_facts.2.2, Matrix.mul_zero]

include Q in
/-- **Lemma 40.2 (iii)** (`tilde-mi`), first part:
`ℓ = dim E*₁TE*₁ = 1 + |{λ ∈ Λ : m̃(λ) ≠ 0}|`.  As in the notes, `E*₁TE*₁` has the basis
`e₀ = k⁻¹J̃` and the nonzero `e_λ`: the Fact writes `E*₁TE*₁` as the span of
`J̃, E*₁, Ã, A⁺, A⁻`, each of which is a combination of `e₀` and the `e_λ`
(`expansion_e1`, …), and the `e_λ` lie in `E*₁TE*₁`; nonzero orthogonal idempotents are
independent, and `e_λ ≠ 0` iff `m̃(λ) = tr e_λ ≠ 0`. -/
theorem finrank_e1TE1_eq
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W) :
    Module.finrank ℂ (QPolyData.e1TE1 (G := G) (x := x))
      = 1 + (Q.localEigenvalues.filter fun η => Y.localMult η ≠ 0).card := by
  set Λ' := Q.localEigenvalues.filter fun η => Y.localMult η ≠ 0 with hΛ'
  set e₀ : Matrix X X ℂ := (valency G x : ℂ)⁻¹ • Y.tildeJ with he₀
  set S : Finset (Matrix X X ℂ) := insert e₀ (Λ'.image Q.localProj) with hS
  have hk := Q.valency_ne_zero_aux5D
  have he₀e₀ : e₀ * e₀ = e₀ := by
    rw [he₀, Matrix.smul_mul, Matrix.mul_smul, DRGData.tildeJ_mul_tildeJ, smul_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ hk, mul_one]
  have he₀ne : e₀ ≠ 0 := by
    intro h
    have : e₀.trace = 1 := by rw [he₀, Matrix.trace_smul, trace_tildeJ, smul_eq_mul,
      inv_mul_cancel₀ hk]
    rw [h, Matrix.trace_zero] at this
    exact zero_ne_one this
  have hmemΛ' : ∀ η ∈ Λ', η ∈ Q.localEigenvalues ∧ Y.localMult η ≠ 0 := fun η hη =>
    Finset.mem_filter.mp hη
  have he₀e : ∀ η, e₀ * Q.localProj η = 0 := fun η => by
    rw [he₀, Matrix.smul_mul, Q.tildeJ_mul_localProj, smul_zero]
  have hee₀ : ∀ η, Q.localProj η * e₀ = 0 := fun η => by
    rw [he₀, Matrix.mul_smul, Q.localProj_mul_tildeJ, smul_zero]
  have himg : ∀ p ∈ Λ'.image Q.localProj, ∃ η ∈ Λ', p = Q.localProj η := by
    intro p hp
    obtain ⟨η, hη, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨η, hη, rfl⟩
  -- the elements of `S` are nonzero orthogonal idempotents
  have hSprop : ∀ p ∈ S, p * p = p ∧ p ≠ 0 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨he₀e₀, he₀ne⟩
    · obtain ⟨η, hη, rfl⟩ := himg p hp
      obtain ⟨hηΛ, hη0⟩ := hmemΛ' η hη
      refine ⟨?_, Q.localProj_ne_zero hthin hηΛ hη0⟩
      simp [Q.localProj_mul_localProj hthin hηΛ hηΛ]
  have hSorth : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p * q = 0 := by
    intro p hp q hq hpq
    rcases Finset.mem_insert.mp hp with rfl | hp <;>
      rcases Finset.mem_insert.mp hq with rfl | hq
    · exact absurd rfl hpq
    · obtain ⟨η, -, rfl⟩ := himg q hq
      exact he₀e η
    · obtain ⟨η, -, rfl⟩ := himg p hp
      exact hee₀ η
    · obtain ⟨η, hη, rfl⟩ := himg p hp
      obtain ⟨ν, hν, rfl⟩ := himg q hq
      rw [Q.localProj_mul_localProj hthin (hmemΛ' η hη).1 (hmemΛ' ν hν).1]
      split_ifs with h
      · exact absurd (h ▸ rfl) hpq
      · rfl
  have hind : LinearIndepOn ℂ id (S : Set (Matrix X X ℂ)) :=
    linearIndepOn_of_orthogonal_idempotents (fun p hp => (hSprop p hp).1)
      (fun p hp => (hSprop p hp).2) hSorth
  -- `E*₁TE*₁ = span S`
  have hspan : QPolyData.e1TE1 (G := G) (x := x) = Submodule.span ℂ (S : Set (Matrix X X ℂ)) := by
    apply le_antisymm
    · obtain ⟨y, hy⟩ := Q.exists_adj
      rw [Q.e1TE1_eq_span_aplus_aminus hthin (psiXY G x D y), Submodule.span_le]
      have he₀S : e₀ ∈ Submodule.span ℂ (S : Set (Matrix X X ℂ)) :=
        Submodule.subset_span (Finset.mem_insert_self _ _)
      have heS : ∀ η ∈ Q.localEigenvalues,
          Q.localProj η ∈ Submodule.span ℂ (S : Set (Matrix X X ℂ)) := by
        intro η hη
        by_cases h0 : Y.localMult η = 0
        · rw [Q.localProj_eq_zero hthin hη h0]; exact Submodule.zero_mem _
        · exact Submodule.subset_span (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨η, Finset.mem_filter.mpr ⟨hη, h0⟩, rfl⟩))
      have hexp : ∀ (M : Matrix X X ℂ) (μ₀ : ℂ) (μf : ℂ → ℂ),
          M = μ₀ • e₀ + ∑ η ∈ Q.localEigenvalues, μf η • Q.localProj η →
          M ∈ Submodule.span ℂ (S : Set (Matrix X X ℂ)) := by
        intro M μ₀ μf hM
        rw [hM]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ he₀S)
          (Submodule.sum_mem _ fun η hη => Submodule.smul_mem _ _ (heS η hη))
      intro M hM
      rcases hM with rfl | rfl | rfl | rfl | rfl
      · have : Y.tildeJ = (valency G x : ℂ) • e₀ := by
          rw [he₀, smul_smul, mul_inv_cancel₀ hk, one_smul]
        rw [this]
        exact Submodule.smul_mem _ _ he₀S
      · exact hexp _ _ _ (Q.expansion_e1 hthin)
      · exact hexp _ _ _ (Q.expansion_tildeA hthin)
      · exact hexp _ _ _ (Q.expansion_aplus hthin _)
      · exact hexp _ _ _ (Q.expansion_aminus hthin _)
    · rw [Submodule.span_le]
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨allOnes, Q.allOnes_mem_T, rfl⟩)
      · obtain ⟨η, -, rfl⟩ := himg p hp
        exact Q.localProj_mem_e1TE1 η
  have hcard : S.card = 1 + Λ'.card := by
    rw [hS, Finset.card_insert_of_notMem, Finset.card_image_of_injOn, add_comm]
    · intro η hη ν hν hην
      by_contra hne
      have h1 := Q.localProj_mul_localProj hthin (hmemΛ' η hη).1 (hmemΛ' ν hν).1
      simp only [hne, ↓reduceIte] at h1
      rw [hην, Q.localProj_mul_localProj hthin (hmemΛ' ν hν).1 (hmemΛ' ν hν).1] at h1
      simp only [↓reduceIte] at h1
      exact Q.localProj_ne_zero hthin (hmemΛ' ν hν).1 (hmemΛ' ν hν).2 h1
    · intro h
      obtain ⟨η, hη, hη'⟩ := himg e₀ h
      have := he₀e η
      rw [← hη', he₀e₀] at this
      exact he₀ne this
  rw [hspan, finrank_span_finset_eq_card hind, hcard]

include Q in
/-- **Lemma 40.2 (iii)** (`tilde-mi`): `ℓ = dim E*₁TE*₁` does not depend on the base vertex
(`finrank_e1TE1_eq` with Lemma 40.2 (ii) and the base-independence of `Λ`). -/
theorem lemma40_2_iii (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    (z : X) :
    Module.finrank ℂ (QPolyData.e1TE1 (G := G) (x := z))
      = Module.finrank ℂ (QPolyData.e1TE1 (G := G) (x := x)) := by
  rw [(Q.rebase z).finrank_e1TE1_eq (hthin z), Q.finrank_e1TE1_eq (hthin x),
    localEigenvalues_rebase]
  simp only [Q.lemma40_2_ii h5 hthin z]


/-! ### Every element of `E*₁TE*₁` in the basis `e₀, e_λ`; the diagonal of `e_λ` -/

/-- `E*₁TE*₁ ⊆ T(x)`. -/
theorem e1TE1_le_T :
    QPolyData.e1TE1 (G := G) (x := x)
      ≤ Subalgebra.toSubmodule (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra := by
  rw [QPolyData.e1TE1, Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩
  have hE := subconst_mem_T (G := G) (x := x) 1
  exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hE ha) hE

include Q in
/-- Every `C ∈ E*₁TE*₁` is `μ₀e₀ + Σ_λ μ(λ)e_λ` (by the Fact and the expansions of its
generators). -/
theorem exists_expansion_of_mem_e1TE1
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {C : Matrix X X ℂ} (hC : C ∈ QPolyData.e1TE1 (G := G) (x := x)) :
    ∃ (μ₀ : ℂ) (μf : ℂ → ℂ), C = μ₀ • ((valency G x : ℂ)⁻¹ • Y.tildeJ)
      + ∑ η ∈ Q.localEigenvalues, μf η • Q.localProj η := by
  rw [Q.e1TE1_eq_span_aplus_aminus hthin 0] at hC
  induction hC using Submodule.span_induction with
  | mem C hC =>
    rcases hC with rfl | rfl | rfl | rfl | rfl
    · refine ⟨valency G x, fun _ => 0, ?_⟩
      rw [smul_smul, mul_inv_cancel₀ Q.valency_ne_zero_aux5D, one_smul]
      simp
    · exact ⟨_, _, Q.expansion_e1 hthin⟩
    · exact ⟨_, _, Q.expansion_tildeA hthin⟩
    · exact ⟨_, _, Q.expansion_aplus hthin 0⟩
    · exact ⟨_, _, Q.expansion_aminus hthin 0⟩
  | zero => exact ⟨0, fun _ => 0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨α, f, rfl⟩ := ha
    obtain ⟨β, g, rfl⟩ := hb
    refine ⟨α + β, f + g, ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  | smul c a _ ha =>
    obtain ⟨α, f, rfl⟩ := ha
    refine ⟨c * α, fun η => c * f η, ?_⟩
    simp only [smul_add, Finset.smul_sum, smul_smul, mul_assoc]

include Q in
/-- `(e_λ)_{yy} = m̃(λ)/k` for `y ∈ Γ(x)`: the diagonal of `e_λ ∈ E*₁TE*₁` is constant on `Γ(x)`
(`exists_diag_const_of_mem_e1TE1`) and its trace is `m̃(λ)`. -/
theorem localProj_diag (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) {η : ℂ} (hη : η ∈ Q.localEigenvalues) :
    Q.localProj η y y = (Y.localMult η : ℂ) / valency G x := by
  obtain ⟨κ, hκ⟩ := Q.exists_diag_const_of_mem_e1TE1 h5 hthin (Q.localProj_mem_e1TE1 η)
  have htr := Q.trace_localProj (hthin x) hη
  have hdiag : ∀ u, Q.localProj η u u = κ * (if G.dist x u = 1 then 1 else 0) := by
    intro u
    by_cases hu : G.dist x u = 1
    · rw [hκ u hu]; simp [hu]
    · rw [← Q.e1_mul_localProj, subconst_mul_apply]; simp [hu]
  have : (Q.localProj η).trace = κ * valency G x := by
    rw [Matrix.trace]
    simp only [Matrix.diag, hdiag, ← Finset.mul_sum]
    rw [← trace_subconst_one (G := G) (x := x), Matrix.trace]
    simp [Matrix.diag, subconst_apply]
  rw [hκ y (SimpleGraph.dist_eq_one_iff_adj.mpr hy), ← htr, this,
    mul_div_cancel_right₀ _ Q.valency_ne_zero_aux5D]

include Q in
/-- `C ↦ Cŷ` is injective on `E*₁TE*₁` (`y ∈ Γ(x)`): this gives `dim E*₁H = ℓ`. -/
theorem eq_zero_of_mem_e1TE1_of_mulVec_single (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) {C : Matrix X X ℂ} (hC : C ∈ QPolyData.e1TE1 (G := G) (x := x))
    (h0 : C *ᵥ (Pi.single y 1 : X → ℂ) = 0) : C = 0 := by
  have ht := hthin x
  have hk := Q.valency_ne_zero_aux5D
  obtain ⟨μ₀, μf, rfl⟩ := Q.exists_expansion_of_mem_e1TE1 ht hC
  set e₀ : Matrix X X ℂ := (valency G x : ℂ)⁻¹ • Y.tildeJ with he₀
  have hy1 : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hy
  have he₀e₀ : e₀ * e₀ = e₀ := by
    rw [he₀, Matrix.smul_mul, Matrix.mul_smul, DRGData.tildeJ_mul_tildeJ, smul_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ hk, mul_one]
  have he₀e : ∀ η, e₀ * Q.localProj η = 0 := fun η => by
    rw [he₀, Matrix.smul_mul, Q.tildeJ_mul_localProj, smul_zero]
  have hee₀ : ∀ η, Q.localProj η * e₀ = 0 := fun η => by
    rw [he₀, Matrix.mul_smul, Q.localProj_mul_tildeJ, smul_zero]
  have hentry : ∀ M : Matrix X X ℂ, (M * (μ₀ • e₀ + ∑ η ∈ Q.localEigenvalues,
      μf η • Q.localProj η)) y y = 0 := by
    intro M
    rw [← TwoVertex.mulVec_single_one_apply (M * _) y y, ← Matrix.mulVec_mulVec, h0,
      Matrix.mulVec_zero, Pi.zero_apply]
  have hμ₀ : μ₀ = 0 := by
    have h := hentry e₀
    rw [Matrix.mul_add, Matrix.mul_smul, he₀e₀, Finset.mul_sum] at h
    simp only [Matrix.mul_smul, he₀e, smul_zero, Finset.sum_const_zero, add_zero] at h
    rw [Matrix.smul_apply, he₀, Matrix.smul_apply, DRGData.tildeJ_apply] at h
    simp only [hy1, ↓reduceIte, mul_one, smul_eq_mul] at h
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact absurd h (inv_ne_zero hk)
  have hμ : ∀ ν ∈ Q.localEigenvalues, μf ν • Q.localProj ν = 0 := by
    intro ν hν
    have h := hentry (Q.localProj ν)
    rw [Matrix.mul_add, Matrix.mul_smul, hee₀, smul_zero, zero_add, Finset.mul_sum] at h
    simp only [Matrix.mul_smul] at h
    rw [Finset.sum_congr rfl fun η hη => by rw [Q.localProj_mul_localProj ht hν hη]] at h
    simp only [smul_ite, smul_zero, Finset.sum_ite_eq, hν, ↓reduceIte, Matrix.smul_apply,
      smul_eq_mul] at h
    rw [Q.localProj_diag h5 hthin hy hν] at h
    rcases mul_eq_zero.mp h with h | h
    · rw [h, zero_smul]
    · rw [div_eq_zero_iff] at h
      rcases h with h | h
      · rw [Q.localProj_eq_zero ht hν (by exact_mod_cast h), smul_zero]
      · exact absurd h hk
  rw [hμ₀, zero_smul, zero_add]
  exact Finset.sum_eq_zero hμ

/-! ### `dim E*ᵢH = ℓ` for `1 ≤ i ≤ D - 1` -/

include Q in
/-- `dim E*₁H = ℓ` (`H = T(x)ŷ`, `y ∈ Γ(x)`): `E*₁H = E*₁TE*₁ŷ` and `C ↦ Cŷ` is injective. -/
theorem finrank_subconstImage_one_cyclicModule (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) :
    Module.finrank ℂ (subconstImage (𝕜 := ℂ) G x 1 (cyclicModule G x (Pi.single y 1)))
      = Module.finrank ℂ (QPolyData.e1TE1 (G := G) (x := x)) := by
  let φ : QPolyData.e1TE1 (G := G) (x := x) →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun C => (C : Matrix X X ℂ) *ᵥ (Pi.single y 1 : X → ℂ)
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro C hC
    exact Subtype.ext (Q.eq_zero_of_mem_e1TE1_of_mulVec_single h5 hthin hy C.2 hC)
  have hrange : LinearMap.range φ
      = subconstImage (𝕜 := ℂ) G x 1 (cyclicModule G x (Pi.single y 1)) := by
    ext v
    constructor
    · rintro ⟨C, rfl⟩
      refine mem_matImage.2 ⟨(C : Matrix X X ℂ) *ᵥ (Pi.single y 1 : X → ℂ),
        Submodule.subset_span ⟨C, e1TE1_le_T C.2, rfl⟩, ?_⟩
      show subconst (𝕜 := ℂ) G x 1 *ᵥ ((C : Matrix X X ℂ) *ᵥ _) = (C : Matrix X X ℂ) *ᵥ _
      rw [Matrix.mulVec_mulVec, e1_mul_of_mem_e1TE1 C.2]
    · rintro ⟨h, hh, rfl⟩
      obtain ⟨C, hC, hEC⟩ :=
        exists_e1TE1_of_mem_cyclicModule (SimpleGraph.dist_eq_one_iff_adj.mpr hy) hh
      exact ⟨⟨C, hC⟩, hEC.symm⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hinj]

/-- `R^m E*₁ = E*_{m+1} R^m`. -/
theorem raising_pow_mul_e1 (m : ℕ) :
    raising (𝕜 := ℂ) G x D ^ m * subconst (𝕜 := ℂ) G x 1
      = subconst (𝕜 := ℂ) G x (m + 1) * raising (𝕜 := ℂ) G x D ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, raising_mul_subconst,
      Matrix.mul_assoc]

include Q in
/-- `E*_{m+1}H = R^m E*₁H`. -/
theorem subconstImage_succ_cyclicModule_eq_map
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {y : X} (hy : G.Adj x y) (m : ℕ) :
    subconstImage (𝕜 := ℂ) G x (m + 1) (cyclicModule G x (Pi.single y 1))
      = (subconstImage (𝕜 := ℂ) G x 1 (cyclicModule G x (Pi.single y 1))).map
          (Matrix.mulVecLin (raising (𝕜 := ℂ) G x D ^ m)) := by
  have hRT : raising (𝕜 := ℂ) G x D ^ m ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
    Subalgebra.pow_mem _ (raising_mem_subconstituentAlgebra D) m
  have hy1 : subconst (𝕜 := ℂ) G x 1 *ᵥ (Pi.single y 1 : X → ℂ) = Pi.single y 1 := by
    rw [DRGData.subconst_mulVec_single]; simp [SimpleGraph.dist_eq_one_iff_adj.mpr hy]
  apply le_antisymm
  · rintro _ ⟨h, hh, rfl⟩
    induction hh using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨a, ha, rfl⟩ := hv
      obtain ⟨N, hN, hNe⟩ := Q.exists_subconst_mul_e1_eq_raising_pow hthin m a ha
      refine ⟨N *ᵥ (Pi.single y 1 : X → ℂ), mem_matImage.2 ⟨N *ᵥ (Pi.single y 1 : X → ℂ),
        Submodule.subset_span ⟨N, e1TE1_le_T hN, rfl⟩, ?_⟩, ?_⟩
      · rw [Matrix.mulVec_mulVec, e1_mul_of_mem_e1TE1 hN]
      · show raising (𝕜 := ℂ) G x D ^ m *ᵥ (N *ᵥ (Pi.single y 1 : X → ℂ))
          = subconst (𝕜 := ℂ) G x (m + 1) *ᵥ (a *ᵥ (Pi.single y 1 : X → ℂ))
        rw [Matrix.mulVec_mulVec, ← hNe, ← Matrix.mulVec_mulVec, hy1, Matrix.mulVec_mulVec]
    | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨u, hu, hu'⟩ := ha
      obtain ⟨w, hw, hw'⟩ := hb
      refine ⟨u + w, Submodule.add_mem _ hu hw, ?_⟩
      simp only [map_add] at hu' hw' ⊢
      rw [hu', hw']
    | smul c a _ ha =>
      obtain ⟨u, hu, hu'⟩ := ha
      refine ⟨c • u, Submodule.smul_mem _ c hu, ?_⟩
      simp only [map_smul] at hu' ⊢
      rw [hu']
  · rintro _ ⟨v, ⟨h, hh, rfl⟩, rfl⟩
    refine mem_matImage.2 ⟨raising (𝕜 := ℂ) G x D ^ m *ᵥ h,
      DRGData.qe_isStable_cyclicModule _ _ hRT h hh, ?_⟩
    show _ = raising (𝕜 := ℂ) G x D ^ m *ᵥ (subconst (𝕜 := ℂ) G x 1 *ᵥ h)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, raising_pow_mul_e1]

include Q in
/-- On `H = T(x)ŷ` (`y ∈ Γ(x)`), `R⁻¹R` is the identity on `E*ⱼH` for `1 ≤ j ≤ D - 2`: every
irreducible `T(x)`-module `U ≤ H` has endpoint `r ≤ 1` and `D ≤ 2r + d(U)`. -/
theorem raisingInv_raising_subconst_cyclicModule
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {y : X} (hy : G.Adj x y) {v : X → ℂ} (hv : v ∈ cyclicModule G x (Pi.single y 1))
    {j : ℕ} (hj1 : 1 ≤ j) (hjD : j + 2 ≤ D) :
    raisingInv G x D *ᵥ (raising (𝕜 := ℂ) G x D *ᵥ (subconst (𝕜 := ℂ) G x j *ᵥ v))
      = subconst (𝕜 := ℂ) G x j *ᵥ v := by
  have hy1 : subconst (𝕜 := ℂ) G x 1 *ᵥ (Pi.single y 1 : X → ℂ) = Pi.single y 1 := by
    rw [DRGData.subconst_mulVec_single]; simp [SimpleGraph.dist_eq_one_iff_adj.mpr hy]
  refine forall_mem_of_irreducible_le
    (P := fun v => ∀ j, 1 ≤ j → j + 2 ≤ D →
      raisingInv G x D *ᵥ (raising (𝕜 := ℂ) G x D *ᵥ (subconst (𝕜 := ℂ) G x j *ᵥ v))
        = subconst (𝕜 := ℂ) G x j *ᵥ v)
    (by intro j _ _; simp) ?_ _ _ le_rfl (DRGData.qe_isStable_cyclicModule _) ?_ v hv j hj1 hjD
  · intro a b ha hb j h1 h2
    simp only [Matrix.mulVec_add, ha j h1 h2, hb j h1 h2]
  · intro U hU hUle u hu j h1 h2
    obtain ⟨r, hend⟩ := exists_isEndpoint_of_irreducible hU
    obtain ⟨d, hdiam⟩ := exists_isDiameter_of_irreducible hU.1 hU hend
    have hne1 := subconstImage_ne_bot_of_le_cyclicModule hy1 hU hUle
    have hr1 : r ≤ 1 := by
      by_contra h
      exact hne1 (hend.2 1 (by omega))
    have hDd : D ≤ 2 * r + d :=
      basic_data_diam_bound Y.connected Y.drg Q.hbi (by have := Y.hD; omega) Y.diamAll
        Y.diamExact hU.1 hU (hthin U hU) hend hdiam
    have hmem : subconst (𝕜 := ℂ) G x j *ᵥ u ∈ subconstImage (𝕜 := ℂ) G x j U :=
      mem_matImage.2 ⟨u, hu, rfl⟩
    by_cases hjd : j ≤ r + d
    · have hrj : r ≤ j := by omega
      have hmem' : subconst (𝕜 := ℂ) G x j *ᵥ u ∈ subconstImage (𝕜 := ℂ) G x (r + (j - r)) U := by
        rwa [Nat.add_sub_cancel' hrj]
      rw [raisingInv_raising_of_thin Y.diam hU (hthin U hU) hend hdiam (by omega) hmem']
      simp only [show j - r < d by omega, ↓reduceIte]
    · have hbot : subconstImage (𝕜 := ℂ) G x j U = ⊥ := by
        by_contra hne
        have := (hdiam.2 j hne).2
        omega
      rw [hbot, Submodule.mem_bot] at hmem
      simp [hmem]

include Q in
/-- `R^m` is injective on `E*₁H` for `m ≤ D - 2`. -/
theorem raising_pow_injective_on_subconstImage_one
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {y : X} (hy : G.Adj x y) (m : ℕ) (hm : m + 2 ≤ D) {v : X → ℂ}
    (hv : v ∈ subconstImage (𝕜 := ℂ) G x 1 (cyclicModule G x (Pi.single y 1)))
    (h0 : raising (𝕜 := ℂ) G x D ^ m *ᵥ v = 0) : v = 0 := by
  obtain ⟨h, hh, rfl⟩ := hv
  change raising (𝕜 := ℂ) G x D ^ m *ᵥ (subconst (𝕜 := ℂ) G x 1 *ᵥ h) = 0 at h0
  change subconst (𝕜 := ℂ) G x 1 *ᵥ h = 0
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    apply ih (by omega)
    have hRT : raising (𝕜 := ℂ) G x D ^ m ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
      Subalgebra.pow_mem _ (raising_mem_subconstituentAlgebra D) m
    have hw : raising (𝕜 := ℂ) G x D ^ m *ᵥ (subconst (𝕜 := ℂ) G x 1 *ᵥ h)
        = subconst (𝕜 := ℂ) G x (m + 1) *ᵥ (raising (𝕜 := ℂ) G x D ^ m *ᵥ h) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, raising_pow_mul_e1]
    have hinv := Q.raisingInv_raising_subconst_cyclicModule hthin hy
      (DRGData.qe_isStable_cyclicModule _ _ hRT h hh) (j := m + 1) (by omega) (by omega)
    rw [← hw] at hinv
    rw [← hinv]
    have : raising (𝕜 := ℂ) G x D *ᵥ (raising (𝕜 := ℂ) G x D ^ m *ᵥ
        (subconst (𝕜 := ℂ) G x 1 *ᵥ h)) = 0 := by
      rw [Matrix.mulVec_mulVec, ← pow_succ']; exact h0
    rw [this, Matrix.mulVec_zero]

include Q in
/-- `dim E*ᵢH = ℓ = dim E*₁TE*₁` for `1 ≤ i ≤ D - 1` (`H = T(x)ŷ`, `y ∈ Γ(x)`). -/
theorem finrank_subconstImage_cyclicModule (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) {i : ℕ} (hi1 : 1 ≤ i) (hiD : i + 1 ≤ D) :
    Module.finrank ℂ (subconstImage (𝕜 := ℂ) G x i (cyclicModule G x (Pi.single y 1)))
      = Module.finrank ℂ (QPolyData.e1TE1 (G := G) (x := x)) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  rw [Q.subconstImage_succ_cyclicModule_eq_map (hthin x) hy m,
    ← Q.finrank_subconstImage_one_cyclicModule h5 hthin hy]
  set V := subconstImage (𝕜 := ℂ) G x 1 (cyclicModule G x (Pi.single y 1))
  set f := Matrix.mulVecLin (raising (𝕜 := ℂ) G x D ^ m)
  have hinj : Function.Injective (f.domRestrict V) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    exact Subtype.ext (Q.raising_pow_injective_on_subconstImage_one (hthin x) hy m (by omega)
      w.2 hw)
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj]

/-- For `x ∼ y` and a subspace `H` stable under every `E*ⱼ(y)`, `E*ᵢ(x)H` is the direct sum of
`E*_{i,i-1}H`, `E*_{i,i}H` and `E*_{i,i+1}H` (`1 ≤ i`); here `E*_{ij} = E*ᵢ(x)E*ⱼ(y)`. -/
theorem finrank_subconstImage_eq_add_subconstij (hG : G.Connected) {x y : X} (hxy : G.Adj x y)
    {H : Submodule ℂ (X → ℂ)}
    (hH : ∀ j, ∀ h ∈ H, subconst (𝕜 := ℂ) G y j *ᵥ h ∈ H) {i : ℕ} (hi : 1 ≤ i) :
    Module.finrank ℂ (subconstImage (𝕜 := ℂ) G x i H)
      = Module.finrank ℂ (matImage (subconstij G x y i (i - 1)) H)
        + Module.finrank ℂ (matImage (subconstij G x y i i) H)
        + Module.finrank ℂ (matImage (subconstij G x y i (i + 1)) H) := by
  have hyx : G.dist y x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy.symm
  have hxy1 : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
  have hdist : ∀ u, G.dist x u = i →
      G.dist y u = i - 1 ∨ G.dist y u = i ∨ G.dist y u = i + 1 := by
    intro u hu
    have h1 : G.dist y u ≤ G.dist y x + G.dist x u := hG.dist_triangle
    have h2 : G.dist x u ≤ G.dist x y + G.dist y u := hG.dist_triangle
    omega
  have n1 : i - 1 ≠ i := by omega
  have n2 : i ≠ i + 1 := by omega
  have n3 : i - 1 ≠ i + 1 := by omega
  have hproj : ∀ j j', ∀ w ∈ matImage (subconstij G x y i j) H,
      subconst (𝕜 := ℂ) G y j' *ᵥ w = if j' = j then w else 0 := by
    rintro j j' _ ⟨h, -, rfl⟩
    funext u
    change (subconst (𝕜 := ℂ) G y j' *ᵥ (subconstij G x y i j *ᵥ h)) u
      = (if j' = j then subconstij G x y i j *ᵥ h else 0) u
    rw [subconst_mulVec_apply_aux5E]
    by_cases hj : j' = j
    · subst hj
      simp only [↓reduceIte, subconstij_mulVec_apply]
      by_cases h1 : G.dist y u = j' <;> simp [h1]
    · simp only [hj, ↓reduceIte, Pi.zero_apply]
      rw [subconstij_mulVec_apply]
      by_cases h1 : G.dist y u = j' <;> simp [h1, hj]
  have hle : ∀ j, ∀ w ∈ matImage (subconstij G x y i j) H,
      w ∈ subconstImage (𝕜 := ℂ) G x i H := by
    rintro j _ ⟨h, hh, rfl⟩
    exact ⟨_, hH j h hh, by
      simp only [Matrix.mulVecLin_apply, subconstij, Matrix.mulVec_mulVec]⟩
  have hdecomp : ∀ h : X → ℂ, subconst (𝕜 := ℂ) G x i *ᵥ h
      = subconstij G x y i (i - 1) *ᵥ h + (subconstij G x y i i *ᵥ h
        + subconstij G x y i (i + 1) *ᵥ h) := by
    intro h
    funext u
    simp only [Pi.add_apply, subconst_mulVec_apply_aux5E, subconstij_mulVec_apply]
    by_cases hx : G.dist x u = i
    · rcases hdist u hx with h1 | h1 | h1 <;> simp [hx, h1, n1, n3, n1.symm, n3.symm]
    · simp [hx]
  set W1 := matImage (subconstij G x y i (i - 1)) H
  set W2 := matImage (subconstij G x y i i) H
  set W3 := matImage (subconstij G x y i (i + 1)) H
  let f : (W1 × W2 × W3) →ₗ[ℂ] (X → ℂ) := W1.subtype.coprod (W2.subtype.coprod W3.subtype)
  have hf : ∀ p : W1 × W2 × W3, f p = (p.1 : X → ℂ) + ((p.2.1 : X → ℂ) + p.2.2) :=
    fun p => rfl
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, b, c⟩ h0
    rw [hf] at h0
    have e1 := congrArg (subconst (𝕜 := ℂ) G y (i - 1) *ᵥ ·) h0
    have e2 := congrArg (subconst (𝕜 := ℂ) G y i *ᵥ ·) h0
    have e3 := congrArg (subconst (𝕜 := ℂ) G y (i + 1) *ᵥ ·) h0
    simp only [Matrix.mulVec_add, Matrix.mulVec_zero, hproj _ _ _ a.2, hproj _ _ _ b.2,
      hproj _ _ _ c.2, n1, n2, n3, n1.symm, n2.symm, n3.symm, ↓reduceIte, add_zero,
      zero_add] at e1 e2 e3
    exact Prod.ext (Subtype.ext e1) (Prod.ext (Subtype.ext e2) (Subtype.ext e3))
  have hrange : LinearMap.range f = subconstImage (𝕜 := ℂ) G x i H := by
    apply le_antisymm
    · rintro _ ⟨⟨a, b, c⟩, rfl⟩
      rw [hf]
      exact add_mem (hle _ _ a.2) (add_mem (hle _ _ b.2) (hle _ _ c.2))
    · rintro _ ⟨h, hh, rfl⟩
      exact ⟨⟨⟨_, h, hh, rfl⟩, ⟨_, h, hh, rfl⟩, ⟨_, h, hh, rfl⟩⟩, (hdecomp h).symm⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_prod,
    add_assoc]

include Q in
/-- `|Γᵢ(a) ∩ Γ_{i-1}(b)| > 0` for `a ∼ b` and `1 ≤ i ≤ D` (this is `p¹_{i,i-1} ≠ 0`). -/
theorem ziSet_pos {a b : X} (hab : G.Adj a b) {i : ℕ} (hi1 : 1 ≤ i) (hiD : i ≤ D) :
    0 < ziSet G a b i := by
  obtain ⟨a', b', hab'⟩ := Y.diamExact
  obtain ⟨u, hu⟩ := exists_dist_eq_of_indep Y.connected Y.drg Q.hbi
    (x' := a) (exists_dist_eq_of_dist_eq Y.connected hab' hiD)
  have hc := cnum_ne_zero_of_dist Y.connected hi1 ((SimpleGraph.dist_comm).trans hu)
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hc)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  have hpos : 0 < ziSet G a w i :=
    Finset.card_pos.2 ⟨u, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hu, by rw [SimpleGraph.dist_comm]; omega⟩⟩
  have heq : (ziSet G a b i : ℂ) = ziSet G a w i := by
    rw [ziSet_eq_entry, ziSet_eq_entry]
    exact DRGData.distMatrix_mul_apply_eq_of_dist (x := x) Y.connected Y.drg Q.hbi
      (by have := Y.hD; omega) Y.diamAll a b a w
      (by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hab, SimpleGraph.dist_eq_one_iff_adj.mpr hw.2])
  rw [Nat.cast_inj] at heq
  omega

include Q in
/-- `δ_{i,i-1} ≠ 0` for `x ∼ y` and `1 ≤ i ≤ D`. -/
theorem deltaij_pred_ne_zero {y : X} (hy : G.Adj x y) {i : ℕ} (hi1 : 1 ≤ i) (hiD : i ≤ D) :
    deltaij G x y i (i - 1) ≠ 0 := by
  obtain ⟨z, hz⟩ := Finset.card_pos.1 (Q.ziSet_pos hy hi1 hiD)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
  intro h
  have := congrFun h z
  simp [deltaij, hz.1, hz.2] at this

include Q in
/-- `δ_{i,i+1} ≠ 0` for `x ∼ y` and `i + 1 ≤ D`. -/
theorem deltaij_succ_ne_zero {y : X} (hy : G.Adj x y) {i : ℕ} (hiD : i + 1 ≤ D) :
    deltaij G x y i (i + 1) ≠ 0 := by
  obtain ⟨z, hz⟩ := Finset.card_pos.1 (Q.ziSet_pos hy.symm (i := i + 1) (by omega) hiD)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.add_sub_cancel] at hz
  intro h
  have := congrFun h z
  simp [deltaij, hz.1, hz.2] at this

include Q in
/-- **Lemma 40.3 (iii)** (`h`): for `y ∈ Γ(x)`, `H = T(x)ŷ` and `1 ≤ i ≤ D - 1`,
`dim E*ᵢᵢH = ℓ - 2`, where `E*ᵢⱼ = E*ᵢ(x)E*ⱼ(y)` and `ℓ = dim E*₁TE*₁`.  Stated additively
as `dim E*ᵢᵢH + 2 = ℓ`.  Proof: `dim E*ᵢ(x)H = ℓ`
(`finrank_subconstImage_cyclicModule`), `E*ᵢ(x)H = E*_{i,i-1}H ⊕ E*ᵢᵢH ⊕ E*_{i,i+1}H`
(`H` is a `T(y)`-module by Lemma 39.4), and the outer two summands are the lines spanned by the
nonzero vectors `δ_{i,i-1}`, `δ_{i,i+1}` (Lemma 40.3 (i), (ii)). -/
theorem lemma40_3_iii (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) {i : ℕ} (hi1 : 1 ≤ i) (hiD : i + 1 ≤ D) :
    Module.finrank ℂ (matImage (subconstij G x y i i) (cyclicModule G x (Pi.single y 1))) + 2
      = Module.finrank ℂ (QPolyData.e1TE1 (G := G) (x := x)) := by
  have hH : ∀ j, ∀ h ∈ cyclicModule G x (Pi.single y 1),
      subconst (𝕜 := ℂ) G y j *ᵥ h ∈ cyclicModule G x (Pi.single y 1) := by
    intro j h hh
    rw [← Q.cyclicModule_single_eq h5 hthin hy] at hh ⊢
    exact DRGData.qe_isStable_cyclicModule (G := G) (x := y) _ _
      (subconst_mem_T (G := G) (x := y) j) h hh
  have hsum := finrank_subconstImage_eq_add_subconstij Y.connected hy hH hi1
  rw [Q.finrank_subconstImage_cyclicModule h5 hthin hy hi1 hiD] at hsum
  have h1 : matImage (subconstij G x y i (i - 1)) (cyclicModule G x (Pi.single y 1))
      = Submodule.span ℂ {deltaij G x y i (i - 1)} := by
    have := Q.lemma40_3_ii h5 hthin hy (i - 1)
    rwa [Nat.sub_add_cancel hi1] at this
  have h3 := Q.lemma40_3_i h5 hthin hy i
  rw [h1, h3, finrank_span_singleton (Q.deltaij_pred_ne_zero hy hi1 (by omega)),
    finrank_span_singleton (Q.deltaij_succ_ne_zero hy hiD)] at hsum
  omega

end QPolyData

end Terwilliger
