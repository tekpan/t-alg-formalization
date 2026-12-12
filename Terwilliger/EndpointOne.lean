import Mathlib
import Terwilliger.FirstSubconstituent

set_option linter.unusedSectionVars false

open scoped Classical
open Matrix
open scoped Pointwise

noncomputable section

namespace Terwilliger

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} {x : X} {D : ℕ}

/-! ### Generic helpers -/

/-- `m ↦ m *ᵥ u` as a linear map in the matrix. -/
def appL_aux (u : X → ℂ) : Matrix X X ℂ →ₗ[ℂ] (X → ℂ) where
  toFun m := m *ᵥ u
  map_add' a b := Matrix.add_mulVec a b u
  map_smul' c a := Matrix.smul_mulVec c a u

/-- `m ↦ mᵀ *ᵥ u` as a linear map in the matrix. -/
def appTL_aux (u : X → ℂ) : Matrix X X ℂ →ₗ[ℂ] (X → ℂ) where
  toFun m := mᵀ *ᵥ u
  map_add' a b := by
    show (a + b)ᵀ *ᵥ u = aᵀ *ᵥ u + bᵀ *ᵥ u
    rw [Matrix.transpose_add, Matrix.add_mulVec]
  map_smul' c a := by
    show (c • a)ᵀ *ᵥ u = c • (aᵀ *ᵥ u)
    rw [Matrix.transpose_smul, Matrix.smul_mulVec]

theorem transpose_mem_MbSub_aux {m : Matrix X X ℂ} (hm : m ∈ MbSub G) : mᵀ ∈ MbSub G := by
  have hm' : m ∈ Algebra.adjoin ℂ {adj (𝕜 := ℂ) G} := hm
  clear hm
  induction hm' using Algebra.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff] at hz
    subst hz
    rw [adj_transpose]
    exact adj_mem_MbSub G
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul, Matrix.transpose_one]
    exact Submodule.smul_mem _ _ (Subalgebra.one_mem (boseMesner (𝕜 := ℂ) G))
  | add u w _ _ hu hw => rw [Matrix.transpose_add]; exact Submodule.add_mem _ hu hw
  | mul u w _ _ hu hw => rw [Matrix.transpose_mul]; exact MbSub_mul hw hu

theorem transpose_mem_NbSub_aux {n : Matrix X X ℂ} (hn : n ∈ NbSub G x) : nᵀ ∈ NbSub G x := by
  have hn' : n ∈ Algebra.adjoin ℂ (Set.range (subconst (𝕜 := ℂ) G x)) := hn
  clear hn
  induction hn' using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨h, rfl⟩ := hz
    rw [subconst_transpose]
    exact subconst_mem_NbSub G x h
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul, Matrix.transpose_one]
    exact Submodule.smul_mem _ _ (Subalgebra.one_mem (dualBoseMesner (𝕜 := ℂ) G x))
  | add u w _ _ hu hw => rw [Matrix.transpose_add]; exact Submodule.add_mem _ hu hw
  | mul u w _ _ hu hw => rw [Matrix.transpose_mul]; exact NbSub_mul hw hu

/-- The spanning subspace `Mv + M*(|X|E₁v)` of Lemma 34.1 (v). -/
def Usp_aux (Y : DRGData G x D) (v : X → ℂ) : Submodule ℂ (X → ℂ) :=
  Submodule.span ℂ ({u | ∃ m ∈ MbSub G, u = m *ᵥ v} ∪
    {u | ∃ n ∈ NbSub G x, u = n *ᵥ (Y.E1m *ᵥ v)})

theorem mem_Usp_M_aux (Y : DRGData G x D) {v : X → ℂ} {m : Matrix X X ℂ} (hm : m ∈ MbSub G) :
    m *ᵥ v ∈ Usp_aux Y v :=
  Submodule.subset_span (Or.inl ⟨m, hm, rfl⟩)

theorem mem_Usp_N_aux (Y : DRGData G x D) {v : X → ℂ} {n : Matrix X X ℂ} (hn : n ∈ NbSub G x) :
    n *ᵥ (Y.E1m *ᵥ v) ∈ Usp_aux Y v :=
  Submodule.subset_span (Or.inr ⟨n, hn, rfl⟩)

/-- `Span{v⁺ᵢ, v⁻ᵢ}` is stable under every `E*_j`. -/
theorem qe_span_subconst_mem_aux {v : X → ℂ} (j : ℕ) :
    ∀ u ∈ DRGData.qe_span (G := G) (x := x) v,
      subconst (𝕜 := ℂ) G x j *ᵥ u ∈ DRGData.qe_span (G := G) (x := x) v := by
  intro u hu
  have hle : DRGData.qe_span (G := G) (x := x) v ≤
      (DRGData.qe_span (G := G) (x := x) v).comap (subconst (𝕜 := ℂ) G x j).mulVecLin := by
    refine Submodule.span_le.mpr ?_
    rintro w (⟨i, rfl⟩ | ⟨i, hi, rfl⟩)
    · show subconst (𝕜 := ℂ) G x j *ᵥ DRGData.qe_vplus (G := G) (x := x) v i
        ∈ DRGData.qe_span (G := G) (x := x) v
      rw [DRGData.qe_subconst_mulVec_vplus]
      split_ifs
      · exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)
      · exact Submodule.zero_mem _
    · show subconst (𝕜 := ℂ) G x j *ᵥ DRGData.qe_vminus (G := G) (x := x) v i
        ∈ DRGData.qe_span (G := G) (x := x) v
      rw [DRGData.qe_subconst_mulVec_vminus]
      split_ifs
      · exact Submodule.subset_span (Or.inr ⟨i, hi, rfl⟩)
      · exact Submodule.zero_mem _
  exact hle hu


/-- A vector of `E*₁W`, for a `T(x)`-stable `W` with `E*₀W = 0`, sums to zero: its sum is
`(E*₀ A u)(x)` and `E*₀ A u ∈ E*₀W`. -/
theorem sum_eq_zero_of_mem_subconstImage_one_aux {W : Submodule ℂ (X → ℂ)}
    (hW : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (h0 : subconstImage (𝕜 := ℂ) G x 0 W = ⊥) {u : X → ℂ}
    (hu : u ∈ subconstImage (𝕜 := ℂ) G x 1 W) : ∑ z, u z = 0 := by
  obtain ⟨w, hw, rfl⟩ := mem_matImage.1 hu
  have hE1 := subconst_mem_subconstituentAlgebra (𝕜 := ℂ) G x 1
  have huW : subconst (𝕜 := ℂ) G x 1 *ᵥ w ∈ W := hW _ hE1 w hw
  have hAu : adj (𝕜 := ℂ) G *ᵥ (subconst (𝕜 := ℂ) G x 1 *ᵥ w) ∈ W :=
    hW _ (adj_mem_subconstituentAlgebra G x) _ huW
  have hz : subconst (𝕜 := ℂ) G x 0 *ᵥ (adj (𝕜 := ℂ) G *ᵥ (subconst (𝕜 := ℂ) G x 1 *ᵥ w)) = 0 := by
    have hmem : subconst (𝕜 := ℂ) G x 0 *ᵥ (adj (𝕜 := ℂ) G *ᵥ (subconst (𝕜 := ℂ) G x 1 *ᵥ w))
        ∈ subconstImage (𝕜 := ℂ) G x 0 W := mem_matImage.2 ⟨_, hAu, rfl⟩
    rw [h0] at hmem
    exact (Submodule.mem_bot ℂ).mp hmem
  have hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ (subconst (𝕜 := ℂ) G x 1 *ᵥ w)
      = subconst (𝕜 := ℂ) G x 1 *ᵥ w := by
    rw [Matrix.mulVec_mulVec, subconst_mul_self]
  have hx := congrFun hz x
  rw [DRGData.qe_subconst_mulVec_apply, SimpleGraph.dist_self, ite_eq_left rfl, one_mul,
    Pi.zero_apply, Matrix.mulVec, dotProduct] at hx
  rw [← hx]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [adj_apply]
  by_cases hd : G.dist x z = 1
  · rw [ite_eq_left (SimpleGraph.dist_eq_one_iff_adj.mp hd), one_mul]
  · rw [ite_eq_right (fun h => hd (SimpleGraph.dist_eq_one_iff_adj.mpr h)), zero_mul]
    exact DRGData.qe_support_of_fixed_by_e1star hv1 hd

/-- The span of the vectors of `E*₁W`, `W` stable with `E*₀W = 0`, consists of vectors fixed
by `E*₁` with coordinate sum zero.  (With `IsIrreducible` including stability, this span
contains `(E*₁V)_new = newSubconst 1`.) -/
theorem fixed_and_sum_eq_zero_of_mem_span_aux {v : X → ℂ}
    (hv : v ∈ Submodule.span ℂ {u | ∃ W : Submodule ℂ (X → ℂ),
      IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W ∧
        subconstImage (𝕜 := ℂ) G x 0 W = ⊥ ∧ u ∈ subconstImage (𝕜 := ℂ) G x 1 W}) :
    subconst (𝕜 := ℂ) G x 1 *ᵥ v = v ∧ ∑ z, v z = 0 := by
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨W, hW, h0, huW⟩ := hu
    refine ⟨?_, sum_eq_zero_of_mem_subconstImage_one_aux hW h0 huW⟩
    obtain ⟨w, -, rfl⟩ := mem_matImage.1 huW
    rw [Matrix.mulVec_mulVec, subconst_mul_self]
  | zero => exact ⟨Matrix.mulVec_zero _, by simp⟩
  | add u u' _ _ hu hu' =>
    refine ⟨by rw [Matrix.mulVec_add, hu.1, hu'.1], ?_⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, hu.2, hu'.2, add_zero]
  | smul c u _ hu =>
    refine ⟨by rw [Matrix.mulVec_smul, hu.1], ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu.2, mul_zero]

namespace QPolyData

variable {Y : DRGData G x D} (Q : QPolyData Y)

include Q in
theorem E1m_transpose_aux : (Y.E1m)ᵀ = Y.E1m := by
  rw [← Q.E_one, Matrix.transpose_smul, Q.E_transpose]

include Q in
theorem E1m_mem_MbSub_aux : Y.E1m ∈ MbSub G := by
  rw [DRGData.E1m]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (distMatrix_mem_boseMesner (x := x) Y.connected Y.drg Q.hbi i)

/-- `E*₁ (|X|E₁) v = c v` for `v ∈ E*₁V` with `∑ v = 0` and `Ãv = av`. -/
theorem subconst_one_E1m_mulVec_aux {v : X → ℂ}
    (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) (horth : ∑ z, v z = 0) (a : ℂ)
    (hva : Y.tildeA *ᵥ v = a • v) :
    subconst (𝕜 := ℂ) G x 1 *ᵥ (Y.E1m *ᵥ v)
      = (Y.thetaNat 0 + Y.thetaNat 1 * a - Y.thetaNat 2 * (1 + a)) • v := by
  have h3 := DRGData.Fe_mul_E1m_eq_three (Y := Y) Y.connected Y.diamAll (j := 1) le_rfl
    (by have := Y.hD; omega)
  have hL : subconst (𝕜 := ℂ) G x 1 *ᵥ (Y.E1m *ᵥ v)
      = (Y.Fe * Y.E1m * subconst (𝕜 := ℂ) G x 1) *ᵥ v := by
    rw [← Matrix.mulVec_mulVec, hv1, ← Matrix.mulVec_mulVec]; rfl
  have hterm : ∀ i : ℕ, (Y.Fe * distMatrix (𝕜 := ℂ) G i * subconst (𝕜 := ℂ) G x 1) *ᵥ v
      = subconst (𝕜 := ℂ) G x 1 *ᵥ (distMatrix (𝕜 := ℂ) G i *ᵥ v) := by
    intro i
    rw [← Matrix.mulVec_mulVec, hv1, ← Matrix.mulVec_mulVec]; rfl
  have h0 : subconst (𝕜 := ℂ) G x 1 *ᵥ (distMatrix (𝕜 := ℂ) G 0 *ᵥ v) = v := by
    rw [distMatrix_zero G Y.connected, Matrix.one_mulVec, hv1]
  have h1 : subconst (𝕜 := ℂ) G x 1 *ᵥ (distMatrix (𝕜 := ℂ) G 1 *ᵥ v) = a • v := by
    rw [distMatrix_one, ← hva, DRGData.tildeA, ← Matrix.mulVec_mulVec, hv1,
      Matrix.mulVec_mulVec]
  have h2 : subconst (𝕜 := ℂ) G x 1 *ᵥ (distMatrix (𝕜 := ℂ) G 2 *ᵥ v) = -(1 + a) • v :=
    DRGData.qe_vminus_one_eq Y hv1 horth a hva
  rw [hL, h3, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, hterm, hterm, hterm]
  rw [show (1 : ℕ) - 1 = 0 from rfl, show (1 : ℕ) + 1 = 2 from rfl, h0, h1, h2]
  rw [smul_smul, smul_smul, ← add_smul, ← add_smul]
  congr 1
  ring

/-- `E*₀ E₁ v = 0` for `v ∈ E*₁V` with `J v = 0`. -/
theorem subconst_zero_E_one_mulVec_aux {v : X → ℂ}
    (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) (hJ : allOnes (𝕜 := ℂ) *ᵥ v = 0) :
    subconst (𝕜 := ℂ) G x 0 *ᵥ (Q.E 1 *ᵥ v) = 0 := by
  have h := congrArg Matrix.transpose Q.Fe_E1_subconst_zero
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, subconst_transpose, Q.E_transpose, DRGData.Fe, subconst_transpose,
    DRGData.allOnes_transpose] at h
  rw [← hv1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, h, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv1, hJ, Matrix.mulVec_zero, smul_zero]

include Q in
/-- `rᵀ v ∈ U` for `r ∈ E*₁M + E*₁JM* + E*₁E₁M*`. -/
theorem Rspan_transpose_mulVec_mem_aux {v : X → ℂ}
    (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) (hJ : allOnes (𝕜 := ℂ) *ᵥ v = 0) :
    ∀ r ∈ DRGData.Rspan Y, rᵀ *ᵥ v ∈ Usp_aux Y v := by
  intro r hr
  have hle : DRGData.Rspan Y ≤ (Usp_aux Y v).comap (appTL_aux v) := by
    refine sup_le (sup_le ?_ ?_) ?_
    · refine leftMulSpan_le (fun b hb => ?_)
      show (Y.Fe * b)ᵀ *ᵥ v ∈ Usp_aux Y v
      rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, DRGData.Fe, subconst_transpose, hv1]
      exact mem_Usp_M_aux Y (transpose_mem_MbSub_aux hb)
    · refine leftMulSpan_le (fun b hb => ?_)
      show (Y.Fe * Y.Jm * b)ᵀ *ᵥ v ∈ Usp_aux Y v
      rw [Matrix.transpose_mul, Matrix.transpose_mul, DRGData.Jm_eq_allOnes Y.diamAll,
        DRGData.allOnes_transpose, DRGData.Fe, subconst_transpose, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hv1, hJ, Matrix.mulVec_zero]
      exact Submodule.zero_mem _
    · refine leftMulSpan_le (fun b hb => ?_)
      show (Y.Fe * Y.E1m * b)ᵀ *ᵥ v ∈ Usp_aux Y v
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Q.E1m_transpose_aux, DRGData.Fe,
        subconst_transpose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv1]
      exact mem_Usp_N_aux Y (transpose_mem_NbSub_aux hb)
  exact hle hr

/-- `rᵀ v ∈ U` for `r ∈ E₁M* + E₁E*₀M + E₁E*₁M`. -/
theorem Delta_transpose_mulVec_mem_aux {v : X → ℂ}
    (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) (horth : ∑ z, v z = 0) (a : ℂ)
    (hva : Y.tildeA *ᵥ v = a • v) :
    ∀ r ∈ Q.Delta, rᵀ *ᵥ v ∈ Usp_aux Y v := by
  have hJ : allOnes (𝕜 := ℂ) *ᵥ v = 0 := DRGData.qe_allOnes_mulVec_eq_zero horth
  have hE1 : Q.E 1 = (Fintype.card X : ℂ)⁻¹ • Y.E1m := Q.E_one_eq
  intro r hr
  have hle : Q.Delta ≤ (Usp_aux Y v).comap (appTL_aux v) := by
    refine sup_le (sup_le ?_ ?_) ?_
    · refine leftMulSpan_le (fun b hb => ?_)
      show (Q.E 1 * b)ᵀ *ᵥ v ∈ Usp_aux Y v
      rw [Matrix.transpose_mul, Q.E_transpose, ← Matrix.mulVec_mulVec, hE1, Matrix.smul_mulVec,
        Matrix.mulVec_smul]
      exact Submodule.smul_mem _ _ (mem_Usp_N_aux Y (transpose_mem_NbSub_aux hb))
    · refine leftMulSpan_le (fun b hb => ?_)
      show (Q.E 1 * subconst (𝕜 := ℂ) G x 0 * b)ᵀ *ᵥ v ∈ Usp_aux Y v
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Q.E_transpose, subconst_transpose,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Q.subconst_zero_E_one_mulVec_aux hv1 hJ,
        Matrix.mulVec_zero]
      exact Submodule.zero_mem _
    · refine leftMulSpan_le (fun b hb => ?_)
      show (Q.E 1 * subconst (𝕜 := ℂ) G x 1 * b)ᵀ *ᵥ v ∈ Usp_aux Y v
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Q.E_transpose, subconst_transpose,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hE1, Matrix.smul_mulVec,
        Matrix.mulVec_smul, subconst_one_E1m_mulVec_aux (Y := Y) hv1 horth a hva, Matrix.mulVec_smul,
        Matrix.mulVec_smul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (mem_Usp_M_aux Y (transpose_mem_MbSub_aux hb)))
  exact hle hr

include Q in
/-- **Lemma 34.1 (v)**: `U = Mv + M*(|X|E₁v)` is `T(x)`-stable. -/
theorem isStable_Usp_aux {v : X → ℂ}
    (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) (horth : ∑ z, v z = 0) (a : ℂ)
    (hva : Y.tildeA *ᵥ v = a • v) :
    IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra (Usp_aux Y v) := by
  have hJ : allOnes (𝕜 := ℂ) *ᵥ v = 0 := DRGData.qe_allOnes_mulVec_eq_zero horth
  have hgen : ∀ g ∈ ({adj (𝕜 := ℂ) G} ∪ Set.range (subconst (𝕜 := ℂ) G x)),
      ∀ u ∈ Usp_aux Y v, g *ᵥ u ∈ Usp_aux Y v := by
    intro g hg u hu
    have hle : Usp_aux Y v ≤ (Usp_aux Y v).comap g.mulVecLin := by
      refine Submodule.span_le.mpr ?_
      rintro w (⟨m, hm, rfl⟩ | ⟨n, hn, rfl⟩)
      · show g *ᵥ (m *ᵥ v) ∈ Usp_aux Y v
        rcases hg with rfl | ⟨h, rfl⟩
        · rw [Matrix.mulVec_mulVec]
          exact mem_Usp_M_aux Y (MbSub_mul (adj_mem_MbSub G) hm)
        · have hr := DRGData.eonemmstar Y.connected Q.hbi Q.thetaStar_injective Y.diamAll
            (transpose_mem_MbSub_aux hm) h
          have hT := Q.Rspan_transpose_mulVec_mem_aux hv1 hJ _ hr
          have heq : (Y.Fe * mᵀ * subconst (𝕜 := ℂ) G x h)ᵀ
              = subconst (𝕜 := ℂ) G x h * (m * subconst (𝕜 := ℂ) G x 1) := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, subconst_transpose,
              Matrix.transpose_transpose, DRGData.Fe, subconst_transpose]
          rw [heq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv1] at hT
          exact hT
      · show g *ᵥ (n *ᵥ (Y.E1m *ᵥ v)) ∈ Usp_aux Y v
        rcases hg with rfl | ⟨h, rfl⟩
        · have hr := Q.Delta_transpose_mulVec_mem_aux hv1 horth a hva _
            (Q.E_one_mul_mem_Delta (transpose_mem_NbSub_aux hn) (adj_mem_MbSub G))
          have heq : (Q.E 1 * nᵀ * adj (𝕜 := ℂ) G)ᵀ = adj (𝕜 := ℂ) G * n * Q.E 1 := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, adj_transpose,
              Matrix.transpose_transpose, Q.E_transpose, mul_assoc]
          rw [heq] at hr
          rw [← Q.E_one, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          exact Submodule.smul_mem _ _ hr
        · rw [Matrix.mulVec_mulVec]
          exact mem_Usp_N_aux Y (NbSub_mul (subconst_mem_NbSub G x h) hn)
    exact hle hu
  have key : ∀ b ∈ Algebra.adjoin ℂ ({adj (𝕜 := ℂ) G} ∪ Set.range (subconst (𝕜 := ℂ) G x)),
      ∀ u ∈ Usp_aux Y v, b *ᵥ u ∈ Usp_aux Y v := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem z hz => exact hgen z hz
    | algebraMap c =>
      intro u hu
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact Submodule.smul_mem _ _ hu
    | add z w _ _ hz hw =>
      intro u hu
      rw [Matrix.add_mulVec]
      exact Submodule.add_mem _ (hz u hu) (hw u hu)
    | mul z w _ _ hz hw =>
      intro u hu
      rw [← Matrix.mulVec_mulVec]
      exact hz _ (hw u hu)
  intro b hb u hu
  exact key b (subconstituentAlgebra_toSubalgebra_le_adjoin G x hb) u hu

include Q in
/-- `U ≤ Span{v⁺ᵢ, v⁻ᵢ}`. -/
theorem Usp_le_qe_span_aux {v : X → ℂ}
    (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) (horth : ∑ z, v z = 0) (a : ℂ)
    (hva : Y.tildeA *ᵥ v = a • v) :
    Usp_aux Y v ≤ DRGData.qe_span (G := G) (x := x) v := by
  set S := DRGData.qe_span (G := G) (x := x) v with hS
  have hM : ∀ m ∈ MbSub G, m *ᵥ v ∈ S := by
    intro m hm
    have hle : MbSub G ≤ S.comap (appL_aux v) := by
      rw [MbSub, boseMesner_eq_span_distMatrix (x := x) Y.connected Y.drg Q.hbi D
        (by have := Y.hD; omega) Y.diamAll]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact DRGData.qe_distMatrix_mulVec_mem_qe_span Y hv1 horth a hva i
    exact hle hm
  have hw : Y.E1m *ᵥ v ∈ S := hM _ Q.E1m_mem_MbSub_aux
  have hN : ∀ n ∈ NbSub G x, n *ᵥ (Y.E1m *ᵥ v) ∈ S := by
    intro n hn
    have hle : NbSub G x ≤ S.comap (appL_aux (Y.E1m *ᵥ v)) := by
      rw [NbSub_eq_span (D := D) Y.diam]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨h, rfl⟩
      exact qe_span_subconst_mem_aux h _ hw
    exact hle hn
  refine Submodule.span_le.mpr ?_
  rintro w (⟨m, hm, rfl⟩ | ⟨n, hn, rfl⟩)
  · exact hM m hm
  · exact hN n hn

include Q in
/-- **Lemma 34.2** (the real statement, `W = Tv`).  For `0 ≠ v ∈ E*₁V` with `∑ v = 0`
(i.e. `v ⟂` the all-ones vector of `Γ(x)`) and `Ãv = av`, the cyclic module `Tv` is
`T(x)`-stable and irreducible (no proper nonzero stable subspace), with
`dim E*₁Tv = 1` and `dim E*ᵢTv ≤ 2` for all `i ≥ 2`. -/
theorem cyclicModule_of_endpoint_one {v : X → ℂ} (hv : v ≠ 0)
    (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) (horth : ∑ z, v z = 0) (a : ℂ)
    (hva : Y.tildeA *ᵥ v = a • v) :
    IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra (cyclicModule G x v) ∧
      cyclicModule G x v ≠ ⊥ ∧
      (∀ U : Submodule ℂ (X → ℂ), U ≤ cyclicModule G x v →
        IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra U → U ≠ ⊥ →
          U = cyclicModule G x v) ∧
      v ∈ cyclicModule G x v ∧
      Module.finrank ℂ (subconstImage (𝕜 := ℂ) G x 1 (cyclicModule G x v)) = 1 ∧
      ∀ i : ℕ, 2 ≤ i →
        Module.finrank ℂ (subconstImage (𝕜 := ℂ) G x i (cyclicModule G x v)) ≤ 2 := by
  have hvT : v ∈ cyclicModule G x v := DRGData.qe_mem_cyclicModule v
  have hstabT : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra
      (cyclicModule G x v) := DRGData.qe_isStable_cyclicModule v
  have hvU : v ∈ Usp_aux Y v := by
    have h := mem_Usp_M_aux Y (v := v) (Subalgebra.one_mem (boseMesner (𝕜 := ℂ) G))
    rwa [Matrix.one_mulVec] at h
  have hTv : cyclicModule G x v ≤ DRGData.qe_span (G := G) (x := x) v :=
    (DRGData.qe_cyclicModule_le_of_isStable (Q.isStable_Usp_aux hv1 horth a hva) hvU).trans
      (Q.Usp_le_qe_span_aux hv1 horth a hva)
  have hle1 : Module.finrank ℂ (subconstImage (𝕜 := ℂ) G x 1 (cyclicModule G x v)) ≤ 1 :=
    le_trans (Submodule.finrank_mono (Submodule.map_mono hTv))
      (le_trans (Submodule.finrank_mono
        (DRGData.qe_subconstImage_one_qe_span_le (G := G) (x := x) Y.connected hv1))
        (DRGData.qe_finrank_span_singleton_le_one v))
  obtain ⟨W, hWT, hvW, hWstab, hWirr⟩ :=
    DRGData.qe_exists_irreducible_mem_of_finrank_le_one hstabT hvT hv1 hv hle1
  have hWeq : W = cyclicModule G x v :=
    le_antisymm hWT (DRGData.qe_cyclicModule_le_of_isStable hWstab hvW)
  subst hWeq
  refine ⟨hstabT, hWirr.2.1, hWirr.2.2, hvT, ?_, ?_⟩
  · have hvmem : v ∈ subconstImage (𝕜 := ℂ) G x 1 (cyclicModule G x v) :=
      mem_matImage.2 ⟨v, hvT, hv1⟩
    have hle : Submodule.span ℂ ({v} : Set (X → ℂ))
        ≤ subconstImage (𝕜 := ℂ) G x 1 (cyclicModule G x v) := by
      rw [Submodule.span_le]
      simpa using hvmem
    have hpos : 1 ≤ Module.finrank ℂ ↥(subconstImage (𝕜 := ℂ) G x 1 (cyclicModule G x v)) :=
      calc 1 = Module.finrank ℂ ↥(Submodule.span ℂ ({v} : Set (X → ℂ))) :=
            (finrank_span_singleton (K := ℂ) (V := X → ℂ) hv).symm
        _ ≤ _ := Submodule.finrank_mono hle
    omega
  · intro i hi2
    exact le_trans (Submodule.finrank_mono (Submodule.map_mono hTv))
      (le_trans (Submodule.finrank_mono
        (DRGData.qe_subconstImage_qe_span_le (G := G) (x := x) hi2))
        (DRGData.qe_finrank_span_pair_le_two _ _))

include Q in
/-- **Lemma 34.2** from the hypothesis that `v` lies in the span of the `E*₁W`, `W` stable
with `E*₀W = 0` (which contains `newSubconst 1` once `IsIrreducible` includes stability). -/
theorem cyclicModule_of_endpoint_one_of_mem_span {v : X → ℂ} (hv : v ≠ 0)
    (hvnew : v ∈ Submodule.span ℂ {u | ∃ W : Submodule ℂ (X → ℂ),
      IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W ∧
        subconstImage (𝕜 := ℂ) G x 0 W = ⊥ ∧ u ∈ subconstImage (𝕜 := ℂ) G x 1 W})
    (a : ℂ) (hva : Y.tildeA *ᵥ v = a • v) :
    IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra (cyclicModule G x v) ∧
      cyclicModule G x v ≠ ⊥ ∧
      (∀ U : Submodule ℂ (X → ℂ), U ≤ cyclicModule G x v →
        IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra U → U ≠ ⊥ →
          U = cyclicModule G x v) ∧
      v ∈ cyclicModule G x v ∧
      Module.finrank ℂ (subconstImage (𝕜 := ℂ) G x 1 (cyclicModule G x v)) = 1 ∧
      ∀ i : ℕ, 2 ≤ i →
        Module.finrank ℂ (subconstImage (𝕜 := ℂ) G x i (cyclicModule G x v)) ≤ 2 :=
  let h := fixed_and_sum_eq_zero_of_mem_span_aux hvnew
  Q.cyclicModule_of_endpoint_one hv h.1 h.2 a hva

end QPolyData

end Terwilliger
