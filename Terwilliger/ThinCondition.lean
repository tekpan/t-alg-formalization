import Mathlib
import Terwilliger.EndpointOne
import Terwilliger.CubicRelation
import Terwilliger.TridiagonalRelations

set_option linter.unusedSectionVars false

open scoped Classical
open Matrix
open scoped Pointwise
open scoped ComplexOrder

noncomputable section

namespace Terwilliger

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} {x : X} {D : ℕ}

set_option hygiene false in
local notation "𝐑" => raising (𝕜 := ℂ) G x D
set_option hygiene false in
local notation "𝐅" => flat (𝕜 := ℂ) G x D
set_option hygiene false in
local notation "𝐋" => lowering (𝕜 := ℂ) G x D
set_option hygiene false in
local notation "𝐀" => adj (𝕜 := ℂ) G
set_option hygiene false in
local notation "𝐄" => subconst (𝕜 := ℂ) G x
set_option hygiene false in
local notation "𝐓" => (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra

/-! ### Generic helpers (Lemma 37.1) -/

/-- The flat matrix applied to a vector fixed by `E*_j` is `E*_j A`. -/
theorem flat_mulVec_eq_thin {j : ℕ} (hjD : j ≤ D) {w : X → ℂ} (hw : 𝐄 j *ᵥ w = w) :
    𝐅 *ᵥ w = 𝐄 j *ᵥ (𝐀 *ᵥ w) := by
  rw [flat, Matrix.sum_mulVec, Finset.sum_eq_single j]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw]
  · intro k _ hne
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      subconst_mulVec_eq_zero_of_ne hw hne, Matrix.mulVec_zero, Matrix.mulVec_zero]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega)) hmem

theorem flat_mem_T_thin : 𝐅 ∈ 𝐓 := by
  rw [flat]
  refine Subalgebra.sum_mem _ ?_
  intro i _
  exact mul_mem (mul_mem
    (StarSubalgebra.mem_toSubalgebra.mpr (subconst_mem_subconstituentAlgebra G x i))
    (StarSubalgebra.mem_toSubalgebra.mpr (adj_mem_subconstituentAlgebra G x)))
    (StarSubalgebra.mem_toSubalgebra.mpr (subconst_mem_subconstituentAlgebra G x i))

theorem raising_fix_thin (hD : ∀ y, G.dist x y ≤ D) {j : ℕ} {w : X → ℂ} (hw : 𝐄 j *ᵥ w = w) :
    𝐄 (j + 1) *ᵥ (𝐑 *ᵥ w) = 𝐑 *ᵥ w := by
  rw [raising_mulVec_eq hD hw, Matrix.mulVec_mulVec, subconst_mul_self]

theorem flat_fix_thin {j : ℕ} (hjD : j ≤ D) {w : X → ℂ} (hw : 𝐄 j *ᵥ w = w) :
    𝐄 j *ᵥ (𝐅 *ᵥ w) = 𝐅 *ᵥ w := by
  rw [flat_mulVec_eq_thin hjD hw, Matrix.mulVec_mulVec, subconst_mul_self]

theorem lowering_fix_thin {j : ℕ} (hj : 1 ≤ j) (hjD : j ≤ D) {w : X → ℂ} (hw : 𝐄 j *ᵥ w = w) :
    𝐄 (j - 1) *ᵥ (𝐋 *ᵥ w) = 𝐋 *ᵥ w := by
  rw [lowering_mulVec_eq hj hjD hw, Matrix.mulVec_mulVec, subconst_mul_self]

theorem raising_pow_fix_thin (hD : ∀ y, G.dist x y ≤ D) {v : X → ℂ} (hv1 : 𝐄 1 *ᵥ v = v)
    (i : ℕ) : 𝐄 (i + 1) *ᵥ (𝐑 ^ i *ᵥ v) = 𝐑 ^ i *ᵥ v := by
  induction i with
  | zero => rw [pow_zero, Matrix.one_mulVec]; exact hv1
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact raising_fix_thin hD ih

theorem mulVec_mem_span_singleton_thin (M : Matrix X X ℂ) {u w : X → ℂ}
    (hu : u ∈ Submodule.span ℂ ({w} : Set (X → ℂ))) :
    M *ᵥ u ∈ Submodule.span ℂ ({M *ᵥ w} : Set (X → ℂ)) := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [Matrix.mulVec_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem mulVec_mem_of_span_singleton_thin (M : Matrix X X ℂ) {u w : X → ℂ}
    {P : Submodule ℂ (X → ℂ)} (hu : u ∈ Submodule.span ℂ ({w} : Set (X → ℂ)))
    (hw : M *ᵥ w ∈ P) : M *ᵥ u ∈ P := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [Matrix.mulVec_smul]
  exact Submodule.smul_mem _ _ hw

theorem mulVec_mem_of_mem_span_thin {M : Matrix X X ℂ} {S : Set (Matrix X X ℂ)}
    (hM : M ∈ Submodule.span ℂ S) (u : X → ℂ) {P : Submodule ℂ (X → ℂ)}
    (hS : ∀ N ∈ S, N *ᵥ u ∈ P) : M *ᵥ u ∈ P := by
  have hle : Submodule.span ℂ S ≤ P.comap (appL_aux u) :=
    Submodule.span_le.mpr fun N hN => hS N hN
  exact hle hM

theorem mem_span_of_finrank_eq_one_thin {S : Submodule ℂ (X → ℂ)}
    (h : Module.finrank ℂ S = 1) {v u : X → ℂ} (hv : v ∈ S) (hv0 : v ≠ 0) (hu : u ∈ S) :
    u ∈ Submodule.span ℂ ({v} : Set (X → ℂ)) := by
  have hle : Submodule.span ℂ ({v} : Set (X → ℂ)) ≤ S :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
  have heq : Submodule.span ℂ ({v} : Set (X → ℂ)) = S :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hv0, h])
  rw [heq]
  exact hu

/-- A subspace stable under `A` and every `E*_h` is `T`-stable. -/
theorem isStable_of_gen_thin {U : Submodule ℂ (X → ℂ)}
    (hA : ∀ u ∈ U, 𝐀 *ᵥ u ∈ U) (hE : ∀ h : ℕ, ∀ u ∈ U, 𝐄 h *ᵥ u ∈ U) :
    IsStable 𝐓 U := by
  have key : ∀ b ∈ Algebra.adjoin ℂ ({𝐀} ∪ Set.range 𝐄), ∀ u ∈ U, b *ᵥ u ∈ U := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with hz | ⟨h, rfl⟩
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        exact hA
      · exact hE h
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

/-! ### The span of `v, Rv, …, R^{n-1}v` -/

/-- `Span{R^j v | j < n}`. -/
def rspan_thin (G : SimpleGraph X) (x : X) (D : ℕ) (v : X → ℂ) (n : ℕ) :
    Submodule ℂ (X → ℂ) :=
  Submodule.span ℂ {u | ∃ j < n, u = raising (𝕜 := ℂ) G x D ^ j *ᵥ v}

theorem mem_rspan_thin {v : X → ℂ} {j n : ℕ} (h : j < n) : 𝐑 ^ j *ᵥ v ∈ rspan_thin G x D v n :=
  Submodule.subset_span ⟨j, h, rfl⟩

theorem rspan_mono_thin {v : X → ℂ} {n m : ℕ} (h : n ≤ m) :
    rspan_thin G x D v n ≤ rspan_thin G x D v m :=
  Submodule.span_mono fun _ ⟨j, hj, hu⟩ => ⟨j, by omega, hu⟩

theorem span_singleton_le_rspan_thin {v : X → ℂ} {j n : ℕ} (h : j < n) :
    Submodule.span ℂ ({𝐑 ^ j *ᵥ v} : Set (X → ℂ)) ≤ rspan_thin G x D v n :=
  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_rspan_thin h))

/-! ### The Claim of Lemma 37.1 -/

/-- **Claim of Lemma 37.1.**  With `0 ≠ v ∈ E*₁V` satisfying `Lv = 0`, `Fv ∈ ⟨v⟩`,
`FRv ∈ ⟨Rv⟩`, `LRv ∈ ⟨v⟩`, Corollary 30.3 (i), (iii) give by induction
(a) `FR^iv ∈ ⟨R^iv⟩` for `i ≤ D-2`, (b) `LR^iv ∈ ⟨R^{i-1}v⟩` for `1 ≤ i ≤ D-2`. -/
theorem claim_thin (hD : ∀ y, G.dist x y ≤ D)
    (hcor1 : ∀ j : ℕ, j + 3 ≤ D →
      𝐅 * 𝐑 ^ 2 * 𝐄 j ∈ Submodule.span ℂ {𝐑 * 𝐅 * 𝐑 * 𝐄 j, 𝐑 ^ 2 * 𝐅 * 𝐄 j, 𝐑 ^ 2 * 𝐄 j})
    (hcor3 : ∀ j : ℕ, j + 3 ≤ D →
      𝐋 * 𝐑 ^ 2 * 𝐄 j ∈ Submodule.span ℂ {𝐑 * 𝐋 * 𝐑 * 𝐄 j, 𝐑 ^ 2 * 𝐋 * 𝐄 j,
        𝐅 ^ 2 * 𝐑 * 𝐄 j, 𝐅 * 𝐑 * 𝐅 * 𝐄 j, 𝐑 * 𝐅 ^ 2 * 𝐄 j, 𝐑 * 𝐅 * 𝐄 j, 𝐅 * 𝐑 * 𝐄 j, 𝐑 * 𝐄 j})
    {v : X → ℂ} (hv1 : 𝐄 1 *ᵥ v = v) (hLv : 𝐋 *ᵥ v = 0)
    (hF0 : 𝐅 *ᵥ v ∈ Submodule.span ℂ ({v} : Set (X → ℂ)))
    (hF1 : 𝐅 *ᵥ (𝐑 *ᵥ v) ∈ Submodule.span ℂ ({𝐑 *ᵥ v} : Set (X → ℂ)))
    (hL1 : 𝐋 *ᵥ (𝐑 *ᵥ v) ∈ Submodule.span ℂ ({v} : Set (X → ℂ))) :
    (∀ i : ℕ, i + 2 ≤ D →
      𝐅 *ᵥ (𝐑 ^ i *ᵥ v) ∈ Submodule.span ℂ ({𝐑 ^ i *ᵥ v} : Set (X → ℂ))) ∧
    (∀ i : ℕ, 1 ≤ i → i + 2 ≤ D →
      𝐋 *ᵥ (𝐑 ^ i *ᵥ v) ∈ Submodule.span ℂ ({𝐑 ^ (i - 1) *ᵥ v} : Set (X → ℂ))) := by
  have hfix : ∀ k : ℕ, 𝐄 (k + 1) *ᵥ (𝐑 ^ k *ᵥ v) = 𝐑 ^ k *ᵥ v := raising_pow_fix_thin hD hv1
  have hpow : ∀ a b : ℕ, 𝐑 ^ a *ᵥ (𝐑 ^ b *ᵥ v) = 𝐑 ^ (a + b) *ᵥ v := fun a b => by
    rw [Matrix.mulVec_mulVec, ← pow_add]
  have hRk : ∀ k : ℕ, 𝐑 *ᵥ (𝐑 ^ k *ᵥ v) = 𝐑 ^ (k + 1) *ᵥ v := fun k => by
    rw [Matrix.mulVec_mulVec, ← pow_succ']
  have hRs : ∀ (k : ℕ) (u : X → ℂ), u ∈ Submodule.span ℂ ({𝐑 ^ k *ᵥ v} : Set (X → ℂ)) →
      𝐑 *ᵥ u ∈ Submodule.span ℂ ({𝐑 ^ (k + 1) *ᵥ v} : Set (X → ℂ)) := fun k u hu => by
    rw [← hRk]
    exact mulVec_mem_span_singleton_thin _ hu
  have hR2s : ∀ (k : ℕ) (u : X → ℂ), u ∈ Submodule.span ℂ ({𝐑 ^ k *ᵥ v} : Set (X → ℂ)) →
      𝐑 ^ 2 *ᵥ u ∈ Submodule.span ℂ ({𝐑 ^ (k + 2) *ᵥ v} : Set (X → ℂ)) := fun k u hu => by
    rw [show k + 2 = 2 + k from Nat.add_comm k 2, ← hpow]
    exact mulVec_mem_span_singleton_thin _ hu
  -- (a)
  have ha : ∀ i : ℕ, i + 2 ≤ D →
      𝐅 *ᵥ (𝐑 ^ i *ᵥ v) ∈ Submodule.span ℂ ({𝐑 ^ i *ᵥ v} : Set (X → ℂ)) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      match i, ih with
      | 0, _ =>
        intro _
        rw [pow_zero, Matrix.one_mulVec]
        exact hF0
      | 1, _ =>
        intro _
        rw [pow_one]
        exact hF1
      | k + 2, ih =>
        intro hi
        have hu := hfix k
        have hM := hcor1 (k + 1) (by omega)
        have heq : 𝐅 *ᵥ (𝐑 ^ (k + 2) *ᵥ v) = (𝐅 * 𝐑 ^ 2 * 𝐄 (k + 1)) *ᵥ (𝐑 ^ k *ᵥ v) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu, hpow, Nat.add_comm 2 k]
        rw [heq]
        refine mulVec_mem_of_mem_span_thin hM _ ?_
        intro N hN
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hN
        rcases hN with rfl | rfl | rfl
        · rw [← Matrix.mulVec_mulVec, hu, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRk]
          exact hRs _ _ (ih (k + 1) (by omega) (by omega))
        · rw [← Matrix.mulVec_mulVec, hu, ← Matrix.mulVec_mulVec]
          exact hR2s _ _ (ih k (by omega) (by omega))
        · rw [← Matrix.mulVec_mulVec, hu]
          exact hR2s _ _ (Submodule.mem_span_singleton_self _)
  have hFs : ∀ (k : ℕ) (u : X → ℂ), k + 2 ≤ D →
      u ∈ Submodule.span ℂ ({𝐑 ^ k *ᵥ v} : Set (X → ℂ)) →
      𝐅 *ᵥ u ∈ Submodule.span ℂ ({𝐑 ^ k *ᵥ v} : Set (X → ℂ)) := fun k u hk hu =>
    mulVec_mem_of_span_singleton_thin _ hu (ha k hk)
  refine ⟨ha, ?_⟩
  -- (b)
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i, ih with
    | 0, _ =>
      intro h0
      omega
    | 1, _ =>
      intro _ _
      rw [pow_one, Nat.sub_self, pow_zero, Matrix.one_mulVec]
      exact hL1
    | k + 2, ih =>
      intro _ hi
      rw [show k + 2 - 1 = k + 1 by omega]
      have hu := hfix k
      have hM := hcor3 (k + 1) (by omega)
      have heq : 𝐋 *ᵥ (𝐑 ^ (k + 2) *ᵥ v) = (𝐋 * 𝐑 ^ 2 * 𝐄 (k + 1)) *ᵥ (𝐑 ^ k *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu, hpow, Nat.add_comm 2 k]
      have hak := ha k (by omega)
      have hak1 := ha (k + 1) (by omega)
      rw [heq]
      refine mulVec_mem_of_mem_span_thin hM _ ?_
      intro N hN
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hN
      rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- R L R
        rw [← Matrix.mulVec_mulVec, hu, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRk]
        have h := ih (k + 1) (by omega) (by omega) (by omega)
        rw [Nat.add_sub_cancel] at h
        exact hRs _ _ h
      · -- R² L
        rw [← Matrix.mulVec_mulVec, hu, ← Matrix.mulVec_mulVec]
        match k, ih with
        | 0, _ =>
          rw [pow_zero, Matrix.one_mulVec, hLv, Matrix.mulVec_zero]
          exact Submodule.zero_mem _
        | m + 1, ih =>
          have h := ih (m + 1) (by omega) (by omega) (by omega)
          rw [Nat.add_sub_cancel] at h
          exact hR2s _ _ h
      · -- F² R
        rw [← Matrix.mulVec_mulVec, hu, ← Matrix.mulVec_mulVec, hRk, pow_two,
          ← Matrix.mulVec_mulVec]
        exact hFs _ _ (by omega) hak1
      · -- F R F
        rw [← Matrix.mulVec_mulVec, hu, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        exact hFs _ _ (by omega) (hRs _ _ hak)
      · -- R F²
        rw [← Matrix.mulVec_mulVec, hu, ← Matrix.mulVec_mulVec, pow_two,
          ← Matrix.mulVec_mulVec]
        exact hRs _ _ (hFs _ _ (by omega) hak)
      · -- R F
        rw [← Matrix.mulVec_mulVec, hu, ← Matrix.mulVec_mulVec]
        exact hRs _ _ hak
      · -- F R
        rw [← Matrix.mulVec_mulVec, hu, ← Matrix.mulVec_mulVec, hRk]
        exact hak1
      · -- R
        rw [← Matrix.mulVec_mulVec, hu, hRk]
        exact Submodule.mem_span_singleton_self _

/-- `A R^j v ∈ Span{R^i v | i < n}` for `j ≤ D-2`, `j + 1 < n`. -/
theorem adj_mulVec_mem_rspan_thin (hD : ∀ y, G.dist x y ≤ D) {v : X → ℂ} (hLv : 𝐋 *ᵥ v = 0)
    (ha : ∀ i : ℕ, i + 2 ≤ D →
      𝐅 *ᵥ (𝐑 ^ i *ᵥ v) ∈ Submodule.span ℂ ({𝐑 ^ i *ᵥ v} : Set (X → ℂ)))
    (hb : ∀ i : ℕ, 1 ≤ i → i + 2 ≤ D →
      𝐋 *ᵥ (𝐑 ^ i *ᵥ v) ∈ Submodule.span ℂ ({𝐑 ^ (i - 1) *ᵥ v} : Set (X → ℂ)))
    {j n : ℕ} (hj : j + 2 ≤ D) (hjn : j + 1 < n) :
    𝐀 *ᵥ (𝐑 ^ j *ᵥ v) ∈ rspan_thin G x D v n := by
  rw [adj_eq_raising_add_flat_add_lowering (𝕜 := ℂ) G x hD, Matrix.add_mulVec,
    Matrix.add_mulVec]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · rw [Matrix.mulVec_mulVec, ← pow_succ']
    exact mem_rspan_thin hjn
  · exact span_singleton_le_rspan_thin (by omega) (ha j hj)
  · rcases j with _ | j
    · rw [pow_zero, Matrix.one_mulVec, hLv]
      exact Submodule.zero_mem _
    · have h := hb (j + 1) (by omega) hj
      rw [Nat.add_sub_cancel] at h
      exact span_singleton_le_rspan_thin (by omega) h

namespace QPolyData

variable {Y : DRGData G x D} (Q : QPolyData Y)

/-- An eigenvector of `Ã` in `E*₁W`, for `W` stable of endpoint `1`. -/
theorem exists_eigvec_subconstImage_one_thin {W : Submodule ℂ (X → ℂ)}
    (hst : IsStable 𝐓 W) (hend : IsEndpoint G x W 1) :
    ∃ (v : X → ℂ) (a : ℂ), v ∈ subconstImage (𝕜 := ℂ) G x 1 W ∧ v ≠ 0 ∧
      Y.tildeA *ᵥ v = a • v := by
  have hstab : ∀ u ∈ subconstImage (𝕜 := ℂ) G x 1 W,
      Y.tildeA *ᵥ u ∈ subconstImage (𝕜 := ℂ) G x 1 W := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := mem_matImage.1 hu
    refine mem_matImage.2 ⟨𝐀 *ᵥ (𝐄 1 *ᵥ w), ?_, ?_⟩
    · exact hst _ (adj_mem_subconstituentAlgebra G x) _
        (hst _ (subconst_mem_subconstituentAlgebra (𝕜 := ℂ) G x 1) w hw)
    · have hE1w : 𝐄 1 *ᵥ (𝐄 1 *ᵥ w) = 𝐄 1 *ᵥ w := by
        rw [Matrix.mulVec_mulVec, subconst_mul_self]
      rw [DRGData.tildeA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hE1w]
  obtain ⟨b, θ, hb, hb0, hbθ⟩ := exists_eigenvector_mem_of_stable hend.1 hstab
  exact ⟨b, θ, hb, hb0, hbθ⟩

include Q in
/-- **Lemma `tv` step of Lemma 37.1**: an irreducible `T`-module of endpoint `1` has
`dim E*₁W = 1` (it is `Tv` for an `Ã`-eigenvector `v ∈ E*₁W`, Lemma 34.2). -/
theorem finrank_subconstImage_one_eq_one_of_endpoint_one {W : Submodule ℂ (X → ℂ)}
    (hst : IsStable 𝐓 W)
    (hmin : ∀ U, U ≤ W → IsStable 𝐓 U → U ≠ ⊥ → U = W)
    (hend : IsEndpoint G x W 1) :
    Module.finrank ℂ (subconstImage (𝕜 := ℂ) G x 1 W) = 1 := by
  obtain ⟨v, a, hv, hv0, hva⟩ := exists_eigvec_subconstImage_one_thin (Y := Y) hst hend
  have hv1 : 𝐄 1 *ᵥ v = v := subconst_mulVec_self hv
  have horth : ∑ z, v z = 0 :=
    sum_eq_zero_of_mem_subconstImage_one_aux hst (hend.2 0 Nat.one_pos) hv
  obtain ⟨hstabT, hneT, -, -, h1T, -⟩ := Q.cyclicModule_of_endpoint_one hv0 hv1 horth a hva
  have hvW : v ∈ W := by
    obtain ⟨w, hw, rfl⟩ := mem_matImage.1 hv
    exact hst _ (subconst_mem_subconstituentAlgebra (𝕜 := ℂ) G x 1) w hw
  have hle := DRGData.qe_cyclicModule_le_of_isStable hst hvW
  rw [← hmin _ hle hstabT hneT]
  exact h1T

include Q in
/-- **Lemma 37.1** (Lemma `1-thin-condition`).  `Γ` distance-regular of diameter `D ≥ 3`,
`Q`-polynomial; `W` an irreducible `T`-module of endpoint `1` with `dim E*₂W = 1`.  Then
`W` is thin.  Corollary 30.3 (i), (iii) are taken as the hypotheses `hcor1`, `hcor3`. -/
theorem thin_of_dim_two_eq_one_of_relations
    (hcor1 : ∀ j : ℕ, j + 3 ≤ D →
      flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j ∈
        Submodule.span ℂ
          {raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D *
              subconst (𝕜 := ℂ) G x j,
            raising (𝕜 := ℂ) G x D ^ 2 * flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j,
            raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j})
    (hcor3 : ∀ j : ℕ, j + 3 ≤ D →
      lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j ∈
        Submodule.span ℂ
          {raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D *
              subconst (𝕜 := ℂ) G x j,
            raising (𝕜 := ℂ) G x D ^ 2 * lowering (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j,
            flat (𝕜 := ℂ) G x D ^ 2 * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j,
            flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D *
              subconst (𝕜 := ℂ) G x j,
            raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j,
            raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j,
            flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j,
            raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j})
    {W : Submodule ℂ (X → ℂ)}
    (hst : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W) (_hne : W ≠ ⊥)
    (hmin : ∀ U, U ≤ W → IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra U →
      U ≠ ⊥ → U = W)
    (hend : IsEndpoint G x W 1)
    (h2 : Module.finrank ℂ (subconstImage (𝕜 := ℂ) G x 2 W) = 1) :
    ThinModule G x W := by
  have hD : ∀ y, G.dist x y ≤ D := Y.diam
  have hD3 : 3 ≤ D := Y.hD
  obtain ⟨v, a, hvE, hv0, hva⟩ := exists_eigvec_subconstImage_one_thin (Y := Y) hst hend
  have hv1 : 𝐄 1 *ᵥ v = v := subconst_mulVec_self hvE
  have horth : ∑ z, v z = 0 :=
    sum_eq_zero_of_mem_subconstImage_one_aux hst (hend.2 0 Nat.one_pos) hvE
  have h1 := Q.finrank_subconstImage_one_eq_one_of_endpoint_one hst hmin hend
  have hvW : v ∈ W := by
    obtain ⟨w, hw, rfl⟩ := mem_matImage.1 hvE
    exact hst _ (subconst_mem_subconstituentAlgebra (𝕜 := ℂ) G x 1) w hw
  have hRT : 𝐑 ∈ 𝐓 := raising_mem_subconstituentAlgebra D
  have hFT : 𝐅 ∈ 𝐓 := flat_mem_T_thin
  have hLT : 𝐋 ∈ 𝐓 := lowering_mem_subconstituentAlgebra D
  -- `L v = 0`, `F v = a v`
  have hLv : 𝐋 *ᵥ v = 0 := by
    have hmem : 𝐋 *ᵥ v ∈ subconstImage (𝕜 := ℂ) G x 0 W :=
      mem_matImage.2 ⟨𝐋 *ᵥ v, hst _ hLT v hvW, lowering_fix_thin (j := 1) le_rfl (by omega) hv1⟩
    rw [hend.2 0 Nat.one_pos] at hmem
    exact (Submodule.mem_bot ℂ).mp hmem
  have hFv : 𝐅 *ᵥ v = a • v := by
    rw [flat_mulVec_eq_thin (j := 1) (by omega) hv1, ← hva, DRGData.tildeA,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv1]
  have hF0 : 𝐅 *ᵥ v ∈ Submodule.span ℂ ({v} : Set (X → ℂ)) := by
    rw [hFv]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  -- `R v ≠ 0`
  have hRv0 : 𝐑 *ᵥ v ≠ 0 := by
    intro hR0
    have hstab : IsStable 𝐓 (Submodule.span ℂ ({v} : Set (X → ℂ))) := by
      refine isStable_of_gen_thin (fun u hu => ?_) (fun h u hu => ?_)
      · refine mulVec_mem_of_span_singleton_thin _ hu ?_
        rw [adj_eq_raising_add_flat_add_lowering (𝕜 := ℂ) G x hD, Matrix.add_mulVec,
          Matrix.add_mulVec, hR0, hFv, hLv, zero_add, add_zero]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
      · refine mulVec_mem_of_span_singleton_thin _ hu ?_
        by_cases hh : h = 1
        · rw [hh, hv1]
          exact Submodule.mem_span_singleton_self v
        · rw [subconst_mulVec_eq_zero_of_ne hv1 hh]
          exact Submodule.zero_mem _
    have hspne : Submodule.span ℂ ({v} : Set (X → ℂ)) ≠ ⊥ := fun h =>
      hv0 (Submodule.span_singleton_eq_bot.mp h)
    have heq := hmin _ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW)) hstab hspne
    have hbot : subconstImage (𝕜 := ℂ) G x 2 W = ⊥ := by
      rw [← heq, eq_bot_iff]
      intro u hu
      obtain ⟨w, hw, rfl⟩ := mem_matImage.1 hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [Matrix.mulVec_smul, subconst_mulVec_eq_zero_of_ne hv1 (by omega), smul_zero]
      exact Submodule.zero_mem _
    rw [hbot, finrank_bot] at h2
    omega
  -- `E*₂W = ⟨Rv⟩`, `E*₁W = ⟨v⟩`
  have hRvE : 𝐑 *ᵥ v ∈ subconstImage (𝕜 := ℂ) G x 2 W :=
    mem_matImage.2 ⟨_, hst _ hRT v hvW, raising_fix_thin hD hv1⟩
  have hFRvE : 𝐅 *ᵥ (𝐑 *ᵥ v) ∈ subconstImage (𝕜 := ℂ) G x 2 W :=
    mem_matImage.2 ⟨_, hst _ hFT _ (hst _ hRT v hvW),
      flat_fix_thin (j := 2) (by omega) (raising_fix_thin hD hv1)⟩
  have hLRvE : 𝐋 *ᵥ (𝐑 *ᵥ v) ∈ subconstImage (𝕜 := ℂ) G x 1 W :=
    mem_matImage.2 ⟨_, hst _ hLT _ (hst _ hRT v hvW),
      lowering_fix_thin (j := 2) (by omega) (by omega) (raising_fix_thin hD hv1)⟩
  have hF1 := mem_span_of_finrank_eq_one_thin h2 hRvE hRv0 hFRvE
  have hL1 := mem_span_of_finrank_eq_one_thin h1 hvE hv0 hLRvE
  obtain ⟨ha, hb⟩ := claim_thin hD hcor1 hcor3 hv1 hLv hF0 hF1 hL1
  -- `A^k v ∈ Span{R^i v | i ≤ k}` for `k ≤ D-1`
  have hAk : ∀ k : ℕ, k + 1 ≤ D → 𝐀 ^ k *ᵥ v ∈ rspan_thin G x D v (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h := mem_rspan_thin (G := G) (x := x) (D := D) (v := v) (j := 0) (n := 1) Nat.one_pos
      rw [pow_zero, Matrix.one_mulVec] at h
      rw [pow_zero, Matrix.one_mulVec]
      exact h
    | succ k ih =>
      intro hk
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      have hle : rspan_thin G x D v (k + 1) ≤ (rspan_thin G x D v (k + 2)).comap (𝐀).mulVecLin := by
        refine Submodule.span_le.mpr ?_
        rintro u ⟨j, hj, rfl⟩
        exact adj_mulVec_mem_rspan_thin hD hLv ha hb (by omega) (by omega)
      exact hle (ih (by omega))
  -- `A_h v ∈ Span{R^i v | i < D}` for all `h`
  have hAh : ∀ h : ℕ, h + 1 ≤ D → distMatrix (𝕜 := ℂ) G h *ᵥ v ∈ rspan_thin G x D v D := by
    intro h hh
    obtain ⟨p, hpdeg, hp⟩ := distMatrix_eq_polynomial (x := x) Y.connected Y.drg Q.hbi h
    rw [hp, Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [Matrix.smul_mulVec]
    refine Submodule.smul_mem _ _ ?_
    rw [Finset.mem_range, hpdeg] at hi
    exact rspan_mono_thin (by omega) (hAk i (by omega))
  have hJ : allOnes (𝕜 := ℂ) *ᵥ v = 0 := DRGData.qe_allOnes_mulVec_eq_zero horth
  have hADv : distMatrix (𝕜 := ℂ) G D *ᵥ v
      = -(∑ h ∈ Finset.range D, distMatrix (𝕜 := ℂ) G h *ᵥ v) := by
    have h0 : (∑ h ∈ Finset.range (D + 1), distMatrix (𝕜 := ℂ) G h) *ᵥ v = 0 := by
      rw [sum_distMatrix (𝕜 := ℂ) G D Y.diamAll, hJ]
    rw [Matrix.sum_mulVec, Finset.sum_range_succ] at h0
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h0
  have hAall : ∀ h : ℕ, distMatrix (𝕜 := ℂ) G h *ᵥ v ∈ rspan_thin G x D v D := by
    intro h
    by_cases hlt : h + 1 ≤ D
    · exact hAh h hlt
    by_cases heq : h = D
    · rw [heq, hADv]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => hAh i ?_)
      rw [Finset.mem_range] at hi
      omega
    · rw [distMatrix_eq_zero_of_lt Y.diamAll (by omega), Matrix.zero_mulVec]
      exact Submodule.zero_mem _
  -- `Mv = Span{R^i v | i < D}`
  have hMle : ∀ m ∈ MbSub G, m *ᵥ v ∈ rspan_thin G x D v D := by
    intro m hm
    have hle : MbSub G ≤ (rspan_thin G x D v D).comap (appL_aux v) := by
      rw [MbSub, boseMesner_eq_span_distMatrix (x := x) Y.connected Y.drg Q.hbi D
        (by omega) Y.diamAll]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact hAall i
    exact hle hm
  set Mv : Submodule ℂ (X → ℂ) := (MbSub G).map (appL_aux v) with hMv
  have hmemMv : ∀ m ∈ MbSub G, m *ᵥ v ∈ Mv := fun m hm => Submodule.mem_map_of_mem hm
  have hMA : ∀ u ∈ Mv, 𝐀 *ᵥ u ∈ Mv := by
    intro u hu
    obtain ⟨m, hm, rfl⟩ := Submodule.mem_map.mp hu
    have h := hmemMv _ (MbSub_mul (adj_mem_MbSub G) hm)
    rw [← Matrix.mulVec_mulVec] at h
    exact h
  have hvMv : v ∈ Mv := by
    have h := hmemMv 1 (Subalgebra.one_mem (boseMesner (𝕜 := ℂ) G))
    rwa [Matrix.one_mulVec] at h
  have hRMv : ∀ j : ℕ, j + 1 ≤ D → 𝐑 ^ j *ᵥ v ∈ Mv := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      match j, ih with
      | 0, _ =>
        intro _
        rw [pow_zero, Matrix.one_mulVec]
        exact hvMv
      | k + 1, ih =>
        intro hk
        have hdec : 𝐑 ^ (k + 1) *ᵥ v = 𝐀 *ᵥ (𝐑 ^ k *ᵥ v) - 𝐅 *ᵥ (𝐑 ^ k *ᵥ v)
            - 𝐋 *ᵥ (𝐑 ^ k *ᵥ v) := by
          rw [adj_eq_raising_add_flat_add_lowering (𝕜 := ℂ) G x hD, Matrix.add_mulVec,
            Matrix.add_mulVec, Matrix.mulVec_mulVec, ← pow_succ']
          abel
        have hkM := ih k (by omega) (by omega)
        rw [hdec]
        refine Submodule.sub_mem _ (Submodule.sub_mem _ (hMA _ hkM) ?_) ?_
        · exact mulVec_mem_of_span_singleton_thin _ (Submodule.mem_span_singleton_self _)
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hkM) (ha k (by omega)))
        · match k, ih with
          | 0, _ =>
            rw [pow_zero, Matrix.one_mulVec, hLv]
            exact Submodule.zero_mem _
          | m + 1, ih =>
            have h := hb (m + 1) (by omega) (by omega)
            rw [Nat.add_sub_cancel] at h
            exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (ih m (by omega) (by omega))) h
  -- `W' := Span{R^i v | i < D}` is `T`-stable
  have hEfix : ∀ h j : ℕ, 𝐄 h *ᵥ (𝐑 ^ j *ᵥ v) = if h = j + 1 then 𝐑 ^ j *ᵥ v else 0 := by
    intro h j
    split_ifs with hh
    · rw [hh]
      exact raising_pow_fix_thin hD hv1 j
    · exact subconst_mulVec_eq_zero_of_ne (raising_pow_fix_thin hD hv1 j) hh
  have hW'A : ∀ u ∈ rspan_thin G x D v D, 𝐀 *ᵥ u ∈ rspan_thin G x D v D := by
    intro u hu
    have huM : u ∈ Mv := by
      refine Submodule.span_le.mpr ?_ hu
      rintro _ ⟨j, hj, rfl⟩
      exact hRMv j (by omega)
    obtain ⟨m, hm, hmu⟩ := Submodule.mem_map.mp (hMA u huM)
    rw [← hmu]
    exact hMle m hm
  have hW'E : ∀ h : ℕ, ∀ u ∈ rspan_thin G x D v D, 𝐄 h *ᵥ u ∈ rspan_thin G x D v D := by
    intro h u hu
    have hle : rspan_thin G x D v D ≤ (rspan_thin G x D v D).comap (𝐄 h).mulVecLin := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      show 𝐄 h *ᵥ (𝐑 ^ j *ᵥ v) ∈ rspan_thin G x D v D
      rw [hEfix]
      split_ifs
      · exact mem_rspan_thin hj
      · exact Submodule.zero_mem _
    exact hle hu
  have hW'stab : IsStable 𝐓 (rspan_thin G x D v D) := isStable_of_gen_thin hW'A hW'E
  have hW'W : rspan_thin G x D v D ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, -, rfl⟩
    exact hst _ (pow_mem hRT j) v hvW
  have hW'ne : rspan_thin G x D v D ≠ ⊥ := by
    intro h
    have hm := mem_rspan_thin (G := G) (x := x) (D := D) (v := v) (j := 0) (n := D) (by omega)
    rw [pow_zero, Matrix.one_mulVec, h] at hm
    exact hv0 ((Submodule.mem_bot ℂ).mp hm)
  have heqW := hmin _ hW'W hW'stab hW'ne
  -- conclusion: `E*_i W ≤ ⟨R^{i-1} v⟩`
  intro i
  rw [← heqW]
  have hle : subconstImage (𝕜 := ℂ) G x i (rspan_thin G x D v D)
      ≤ Submodule.span ℂ ({𝐑 ^ (i - 1) *ᵥ v} : Set (X → ℂ)) := by
    show (rspan_thin G x D v D).map (𝐄 i).mulVecLin ≤ _
    rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, -, rfl⟩
    show 𝐄 i *ᵥ (𝐑 ^ j *ᵥ v) ∈ Submodule.span ℂ ({𝐑 ^ (i - 1) *ᵥ v} : Set (X → ℂ))
    rw [hEfix]
    split_ifs with hh
    · rw [hh, Nat.add_sub_cancel]
      exact Submodule.mem_span_singleton_self _
    · exact Submodule.zero_mem _
  exact le_trans (Submodule.finrank_mono hle) (DRGData.qe_finrank_span_singleton_le_one _)

include Q in
/-- **Corollary 30.3 (i), (iii)** in the form used by Lemma 37.1, derived from the cubic
relation (Theorem 29.1) for a `Q`-polynomial structure. -/
theorem cor30_3 : (∀ j : ℕ, j + 3 ≤ D →
      flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j ∈
        Submodule.span ℂ
          {raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D *
              subconst (𝕜 := ℂ) G x j,
            raising (𝕜 := ℂ) G x D ^ 2 * flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j,
            raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j}) ∧
    (∀ j : ℕ, j + 3 ≤ D →
      lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j ∈
        Submodule.span ℂ
          {raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D *
              subconst (𝕜 := ℂ) G x j,
            raising (𝕜 := ℂ) G x D ^ 2 * lowering (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j,
            flat (𝕜 := ℂ) G x D ^ 2 * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j,
            flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D *
              subconst (𝕜 := ℂ) G x j,
            raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j,
            raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j,
            flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j,
            raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j}) := by
  obtain ⟨β, γ, δ, -, hβ, hcub⟩ := Q.cubic_relation
  exact ⟨fun j hj => DRGData.flat_mul_raising_sq_mem_span β γ δ hcub hβ Q.thetaStar_injective hj,
    fun j hj => DRGData.lowering_mul_raising_sq_mem_span β γ δ hcub hβ Q.thetaStar_injective hj⟩

include Q in
/-- **Lemma 37.1** (Lemma `1-thin-condition`), unconditional form.  `Γ` distance-regular and
`Q`-polynomial; `W` an irreducible `T`-module of endpoint `1` with `dim E*₂W = 1`.  Then `W`
is thin. -/
theorem thin_of_dim_two_eq_one {W : Submodule ℂ (X → ℂ)}
    (hW : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hend : IsEndpoint G x W 1)
    (h2 : Module.finrank ℂ (subconstImage (𝕜 := ℂ) G x 2 W) = 1) :
    ThinModule G x W :=
  Q.thin_of_dim_two_eq_one_of_relations Q.cor30_3.1 Q.cor30_3.2 hW.1 hW.2.1 hW.2.2 hend h2

end QPolyData

end Terwilliger
