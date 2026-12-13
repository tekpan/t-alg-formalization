/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.Notes.Ch05to08
import Terwilliger.TwoThin
import Terwilliger.LateChapters

/-!
# Terwilliger Algebra

A Lean 4 formalization of results from
*Lecture Note on Terwilliger Algebra*
by P. Terwilliger, edited by H. Suzuki.

Original notes:
https://icu-hsuzuki.github.io/t-algebra/

Original source repository: CC0-1.0.
-/

/-!
# Chapters 9–10: thin modules

This file completes the formalization of Chapters 9 and 10 of the notes.

* Definition 9.1: the scalars `aᵢ(W)`, `xᵢ(W)` exist (`thinScalarA`, `thinScalarX`) and are
  unique in the range where the notes define them, so the library results stated under the
  hypotheses `HasThinA`, `HasThinX` hold unconditionally.
* Lemma 9.1 (iiia): `w₀, …, w_d` is a basis of `W`; (ivb): `p_{d+1}` is the minimal
  polynomial of `A` on `W`.
* Corollary 9.1 (`thin-is-dualthin`).
* Definition 9.2 (`measure`): `thinMeasure`, independent of the choice of `w₀`.
* Lemma 10.1 (`orthogonality`) in terms of the measure, for `0 ≤ i, j ≤ d + 1`, and (ii).
* Lemma 10.2 (`determined-by-m`) and Corollary 10.1 (`isomorphic`).
* For `H(D,2)`: Theorem 5.1 (i), (iii), (iv) (these need the thin-module machinery of this
  file) and the observations after Definition 6.1;
* Theorem 6.1 (i) for `H(D,2)`: the dual basis `w*₀, …, w*_d`, `w*ᵢ ∈ E_{r+i}W`, on which `A*`
  is tridiagonal (`hd2_modules2_dual_basis`, via the Fourier matrix `hdFourier`);
* the characteristic polynomial of `H(D,2)`, `∏ₖ (λ - (D - 2k))^{C(D,k)}` (`hd_charpoly`).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

open scoped Classical
open Matrix

noncomputable section

namespace Terwilliger

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} {x : X} {W : Submodule ℂ (X → ℂ)} {r d : ℕ}

/-! ## Definition 9.1: the scalars `aᵢ(W)` and `xᵢ(W)` -/

/-- A linear map preserving a subspace of dimension at most one acts on it as a scalar. -/
theorem exists_scalar_of_finrank_le_one {p : Submodule ℂ (X → ℂ)}
    (hp : Module.finrank ℂ p ≤ 1) (f : (X → ℂ) →ₗ[ℂ] (X → ℂ)) (hf : ∀ v ∈ p, f v ∈ p) :
    ∃ c : ℂ, ∀ v ∈ p, f v = c • v := by
  by_cases h : ∃ u ∈ p, u ≠ 0
  · obtain ⟨u, hu, hu0⟩ := h
    obtain ⟨c, hc⟩ := exists_smul_of_finrank_le_one_complex hp hu (hf u hu) hu0
    refine ⟨c, fun v hv => ?_⟩
    obtain ⟨t, rfl⟩ := exists_smul_of_finrank_le_one_complex hp hu hv hu0
    rw [map_smul, hc]
    exact smul_comm t c u
  · push_neg at h
    exact ⟨0, fun v hv => by rw [h v hv, map_zero, smul_zero]⟩

/-- `c • v = c' • v` with `v ≠ 0` forces `c = c'`. -/
theorem smul_cancel_of_ne_zero {v : X → ℂ} (hv : v ≠ 0) {c c' : ℂ} (h : c • v = c' • v) :
    c = c' := by
  have h2 : (c - c') • v = 0 := by rw [sub_smul, h, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hv)

/-- A scalar by which a map acts on a nonzero subspace is unique. -/
theorem scalar_unique {p : Submodule ℂ (X → ℂ)} (hp : p ≠ ⊥) (f : (X → ℂ) → (X → ℂ))
    {c c' : ℂ} (hc : ∀ v ∈ p, f v = c • v) (hc' : ∀ v ∈ p, f v = c' • v) : c = c' := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff p).1 hp
  exact smul_cancel_of_ne_zero hv0 ((hc v hv).symm.trans (hc' v hv))

/-- `E*_k A v` lies in the `k`-th subconstituent of a `T(x)`-module containing `v`. -/
theorem subconst_adj_mem
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    {v : X → ℂ} (hv : v ∈ W) (k : ℕ) :
    subconst (𝕜 := ℂ) G x k *ᵥ (adj (𝕜 := ℂ) G *ᵥ v) ∈ subconstImage (𝕜 := ℂ) G x k W :=
  mem_matImage.2 ⟨_, hstable _ (adj_mem_subconstituentAlgebra G x) v hv, rfl⟩

/-- Existence of the scalar `aᵢ(W)` of Definition 9.1. -/
theorem exists_thinScalarA
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (r i : ℕ) :
    ∃ c : ℂ, ∀ v ∈ subconstImage (𝕜 := ℂ) G x (r + i) W,
      subconst (𝕜 := ℂ) G x (r + i) *ᵥ (adj (𝕜 := ℂ) G *ᵥ v) = c • v := by
  obtain ⟨c, hc⟩ := exists_scalar_of_finrank_le_one (hthin (r + i))
    (subconst (𝕜 := ℂ) G x (r + i) * adj (𝕜 := ℂ) G).mulVecLin (fun v hv => by
      rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
      exact subconst_adj_mem hstable (mem_of_mem_subconstImage hstable hv) _)
  refine ⟨c, fun v hv => ?_⟩
  have h := hc v hv
  rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec] at h
  exact h

/-- Existence of the scalar `xᵢ(W)` of Definition 9.1. -/
theorem exists_thinScalarX
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (r i : ℕ) :
    ∃ c : ℂ, ∀ v ∈ subconstImage (𝕜 := ℂ) G x (r + i - 1) W,
      subconst (𝕜 := ℂ) G x (r + i - 1) *ᵥ (adj (𝕜 := ℂ) G *ᵥ
        (subconst (𝕜 := ℂ) G x (r + i) *ᵥ (adj (𝕜 := ℂ) G *ᵥ v))) = c • v := by
  obtain ⟨c, hc⟩ := exists_scalar_of_finrank_le_one (hthin (r + i - 1))
    (subconst (𝕜 := ℂ) G x (r + i - 1) * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x (r + i)
      * adj (𝕜 := ℂ) G).mulVecLin (fun v hv => by
      rw [Matrix.mulVecLin_apply]
      simp only [← Matrix.mulVec_mulVec]
      exact subconst_adj_mem hstable (mem_of_mem_subconstImage hstable
        (subconst_adj_mem hstable (mem_of_mem_subconstImage hstable hv) (r + i))) _)
  refine ⟨c, fun v hv => ?_⟩
  have h := hc v hv
  rw [Matrix.mulVecLin_apply] at h
  simp only [← Matrix.mulVec_mulVec] at h
  exact h

/-- **Definition 9.1** (unlabelled), the scalars `aᵢ = aᵢ(W)`:
`E*_{r+i} A E*_{r+i}` acts on `E*_{r+i}W` as `aᵢ`.  Defined for every `i` by choice (the
value is meaningful for `0 ≤ i ≤ d`, where it is unique by `thinScalarA_unique`; for a thin
module it always exists by `exists_thinScalarA`).  The notes' `E*_{r+i}AE*_{r+i}` restricted to
`E*_{r+i}W` is written `v ↦ E*_{r+i}(A v)`, which agrees on `E*_{r+i}W`. -/
def thinScalarA (G : SimpleGraph X) (x : X) (W : Submodule ℂ (X → ℂ)) (r i : ℕ) : ℂ :=
  if h : ∃ c : ℂ, ∀ v ∈ subconstImage (𝕜 := ℂ) G x (r + i) W,
      subconst (𝕜 := ℂ) G x (r + i) *ᵥ (adj (𝕜 := ℂ) G *ᵥ v) = c • v then h.choose else 0

/-- **Definition 9.1** (unlabelled), the scalars `xᵢ = xᵢ(W)`:
`E*_{r+i-1} A E*_{r+i} A E*_{r+i-1}` acts on `E*_{r+i-1}W` as `xᵢ`.  Defined by choice as
`thinScalarA`; unique for `1 ≤ i ≤ d` (indeed for `1 ≤ i ≤ d + 1`, with `x_{d+1} = 0`, see
`thinScalarX_last`). -/
def thinScalarX (G : SimpleGraph X) (x : X) (W : Submodule ℂ (X → ℂ)) (r i : ℕ) : ℂ :=
  if h : ∃ c : ℂ, ∀ v ∈ subconstImage (𝕜 := ℂ) G x (r + i - 1) W,
      subconst (𝕜 := ℂ) G x (r + i - 1) *ᵥ (adj (𝕜 := ℂ) G *ᵥ
        (subconst (𝕜 := ℂ) G x (r + i) *ᵥ (adj (𝕜 := ℂ) G *ᵥ v))) = c • v then h.choose else 0

/-- **Definition 9.1**: for a thin `T(x)`-module the scalars `aᵢ(W)` exist. -/
theorem hasThinA_thinScalarA
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) : HasThinA G x W r (thinScalarA G x W r) := by
  intro i v hv
  have hex := exists_thinScalarA hstable hthin r i
  rw [thinScalarA, dif_pos hex]
  exact hex.choose_spec v hv

/-- **Definition 9.1**: for a thin `T(x)`-module the scalars `xᵢ(W)` exist. -/
theorem hasThinX_thinScalarX
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) : HasThinX G x W r (thinScalarX G x W r) := by
  intro i v _ hv
  have hex := exists_thinScalarX hstable hthin r i
  rw [thinScalarX, dif_pos hex]
  exact hex.choose_spec v hv

/-- **Definition 9.1**: uniqueness of `aᵢ(W)` for `0 ≤ i ≤ d`. -/
theorem thinScalarA_unique
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hdiam : IsDiameter (𝕜 := ℂ) G x W r d)
    {a : ℕ → ℂ} (ha : HasThinA G x W r a) {i : ℕ} (hi : i ≤ d) :
    a i = thinScalarA G x W r i :=
  scalar_unique (hdiam.1 (r + i) (by omega) (by omega))
    (fun v => subconst (𝕜 := ℂ) G x (r + i) *ᵥ (adj (𝕜 := ℂ) G *ᵥ v))
    (ha i) (hasThinA_thinScalarA hstable hthin i)

/-- **Definition 9.1**: uniqueness of `xᵢ(W)` for `1 ≤ i ≤ d + 1`. -/
theorem thinScalarX_unique
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hdiam : IsDiameter (𝕜 := ℂ) G x W r d)
    {xs : ℕ → ℂ} (hx : HasThinX G x W r xs) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ d + 1) :
    xs i = thinScalarX G x W r i :=
  scalar_unique (hdiam.1 (r + i - 1) (by omega) (by omega))
    (fun v => subconst (𝕜 := ℂ) G x (r + i - 1) *ᵥ (adj (𝕜 := ℂ) G *ᵥ
        (subconst (𝕜 := ℂ) G x (r + i) *ᵥ (adj (𝕜 := ℂ) G *ᵥ v))))
    (fun v hv => hx i v hi1 hv) (fun v hv => hasThinX_thinScalarX hstable hthin i v hi1 hv)

/-- Any family of scalars `xᵢ` satisfying Definition 9.1 has `x_{d+1} = 0` (the convention
`x_{d+1} = 0` of Lemma 10.1 (i) is forced). -/
theorem hasThinX_last
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) {xs : ℕ → ℂ} (hx : HasThinX G x W r xs) :
    xs (d + 1) = 0 := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (hdiam.1 (r + d) (by omega) le_rfl)
  have hidx : r + (d + 1) - 1 = r + d := by omega
  have hbot : subconstImage (𝕜 := ℂ) G x (r + (d + 1)) W = ⊥ := by
    by_contra hne
    have := (hdiam.2 _ hne).2
    omega
  have hmem := subconst_adj_mem hstable (mem_of_mem_subconstImage hstable hv) (r + (d + 1))
  rw [hbot, Submodule.mem_bot] at hmem
  have h := hx (d + 1) v (by omega) (by rw [hidx]; exact hv)
  rw [hmem] at h
  simp only [Matrix.mulVec_zero] at h
  exact (smul_eq_zero.1 h.symm).resolve_right hv0

/-- `x_{d+1}(W) = 0`. -/
theorem thinScalarX_last
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) :
    thinScalarX G x W r (d + 1) = 0 :=
  hasThinX_last hstable hdiam (hasThinX_thinScalarX hstable hthin)

/-- **Definition 9.1** (unlabelled), restated as an existence-and-uniqueness statement: for
a thin `T(x)`-module with endpoint `r` and diameter `d`, the scalars `aᵢ(W)` (`0 ≤ i ≤ d`)
and `xᵢ(W)` (`1 ≤ i ≤ d`) exist and are unique.  Consequently every library result stated
under the hypotheses `HasThinA G x W r a`, `HasThinX G x W r xs` (`thin_module_structure`,
`thinPoly_aeval`, `thin_parameters_real`, `thin_measure_wi`, `thin_orthogonality`) applies
unconditionally with `a := thinScalarA G x W r`, `xs := thinScalarX G x W r`. -/
theorem thin_scalars_exist_unique
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) :
    (HasThinA G x W r (thinScalarA G x W r) ∧ HasThinX G x W r (thinScalarX G x W r)) ∧
    (∀ a : ℕ → ℂ, HasThinA G x W r a → ∀ i, i ≤ d → a i = thinScalarA G x W r i) ∧
    (∀ xs : ℕ → ℂ, HasThinX G x W r xs →
      ∀ i, 1 ≤ i → i ≤ d → xs i = thinScalarX G x W r i) :=
  ⟨⟨hasThinA_thinScalarA hstable hthin, hasThinX_thinScalarX hstable hthin⟩,
    fun _ ha _ hi => thinScalarA_unique hstable hthin hdiam ha hi,
    fun _ hx _ hi1 hi => thinScalarX_unique hstable hthin hdiam hx hi1 (by omega)⟩

/-- **Lemma 9.1** (`thin-module-structure`), (i) and (ii), unconditional form: the scalars
`aᵢ(W)` (`0 ≤ i ≤ d`) are real and the `xᵢ(W)` (`1 ≤ i ≤ d`) are positive reals.  (The
library's `thin_parameters_real` assumes the scalars are given.) -/
theorem thinScalar_real
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) :
    (∀ i, i ≤ d → ∃ c : ℝ, thinScalarA G x W r i = (c : ℂ)) ∧
    (∀ i, 1 ≤ i → i ≤ d → ∃ c : ℝ, 0 < c ∧ thinScalarX G x W r i = (c : ℂ)) := by
  obtain ⟨w₀, hw₀, hw₀ne⟩ := (Submodule.ne_bot_iff _).1 hend.1
  exact thin_parameters_real hstable hirr hthin hend hdiam (hasThinA_thinScalarA hstable hthin)
    (hasThinX_thinScalarX hstable hthin) hw₀ hw₀ne

/-! ## Lemma 9.1 (iiia): `w₀, …, w_d` is a basis of `W` -/

/-- A family of pairwise orthogonal nonzero vectors is linearly independent. -/
theorem linearIndependent_of_orthogonal {ι : Type*} [Fintype ι] {v : ι → X → ℂ}
    (horth : ∀ i j, i ≠ j → star (v i) ⬝ᵥ v j = 0) (hne : ∀ i, v i ≠ 0) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h : star (v i) ⬝ᵥ (∑ j, g j • v j) = 0 := by rw [hg, dotProduct_zero]
  rw [dotProduct_sum, Finset.sum_eq_single i] at h
  · rw [dotProduct_smul, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_right (fun h0 => hne i (star_dotProduct_self_eq_zero h0))
  · intro j _ hji
    rw [dotProduct_smul, horth i j (Ne.symm hji), smul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- **Lemma 9.1** (iiia), linear independence: `w₀, …, w_d` are linearly independent. -/
theorem thinVec_linearIndependent
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) {w₀ : X → ℂ}
    (hw₀ : w₀ ∈ subconstImage (𝕜 := ℂ) G x r W) (hw₀ne : w₀ ≠ 0) :
    LinearIndependent ℂ (fun i : Fin (d + 1) => thinVec G x r w₀ (i : ℕ)) := by
  have hD : ∀ y, G.dist x y ≤ Finset.univ.sup (fun y : X => G.dist x y) :=
    fun y => Finset.le_sup (f := fun y : X => G.dist x y) (Finset.mem_univ y)
  refine linearIndependent_of_orthogonal (fun i j hij => ?_) (fun i => ?_)
  · refine star_dotProduct_subconstImage_zero (W := W) (W' := W) ?_
      (thinVec_mem hstable hw₀ i) (thinVec_mem hstable hw₀ j)
    intro h
    apply hij
    exact Fin.ext (by omega)
  · exact thinVec_ne_zero hstable hirr hthin hend hdiam hD hw₀ hw₀ne i
      (Nat.le_of_lt_succ i.isLt)

/-- **Lemma 9.1** (iiia), dimension: an irreducible thin module of diameter `d` has
dimension `d + 1`. -/
theorem finrank_eq_diam_add_one
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) :
    Module.finrank ℂ W = d + 1 := by
  obtain ⟨w₀, hw₀, hw₀ne⟩ := (Submodule.ne_bot_iff _).1 hend.1
  have hD : ∀ y, G.dist x y ≤ Finset.univ.sup (fun y : X => G.dist x y) :=
    fun y => Finset.le_sup (f := fun y : X => G.dist x y) (Finset.mem_univ y)
  rw [← thinSpan_eq_top hstable hirr hend hdiam (hasThinA_thinScalarA hstable hthin)
    (hasThinX_thinScalarX hstable hthin) hD hw₀ hw₀ne, thinSpan,
    finrank_span_eq_card (thinVec_linearIndependent hstable hirr hthin hend hdiam hw₀ hw₀ne),
    Fintype.card_fin]

/-- **Lemma 9.1** (`thin-module-structure`), (iiia): for `0 ≠ w₀ ∈ E*_r W` the vectors
`wᵢ = E*_{r+i} Aⁱ w₀` (`0 ≤ i ≤ d`) form a basis of `W` (and `w_{d+1} = 0`, see
`thinVec_eq_zero_of_lt`).  Stated as the existence of a basis of `W` indexed by
`Fin (d + 1)` whose `i`-th vector is `wᵢ`. -/
theorem exists_thinBasis
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) {w₀ : X → ℂ}
    (hw₀ : w₀ ∈ subconstImage (𝕜 := ℂ) G x r W) (hw₀ne : w₀ ≠ 0) :
    ∃ b : Module.Basis (Fin (d + 1)) ℂ W, ∀ i, (b i : X → ℂ) = thinVec G x r w₀ (i : ℕ) := by
  have hD : ∀ y, G.dist x y ≤ Finset.univ.sup (fun y : X => G.dist x y) :=
    fun y => Finset.le_sup (f := fun y : X => G.dist x y) (Finset.mem_univ y)
  have hli := thinVec_linearIndependent hstable hirr hthin hend hdiam hw₀ hw₀ne
  have heq : Submodule.span ℂ (Set.range fun i : Fin (d + 1) => thinVec G x r w₀ (i : ℕ)) = W :=
    thinSpan_eq_top hstable hirr hend hdiam (hasThinA_thinScalarA hstable hthin)
      (hasThinX_thinScalarX hstable hthin) hD hw₀ hw₀ne
  refine ⟨(Module.Basis.span hli).map (LinearEquiv.ofEq _ W heq), fun i => ?_⟩
  rw [Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.coe_span_apply]

/-! ## Lemma 9.1 (ivb): `p_{d+1}` is the minimal polynomial of `A` on `W` -/

/-- The `(r+e)`-th subconstituent of `q(A) w₀` for `deg q ≤ e` is `[λᵉ]q · wₑ`. -/
theorem subconst_aeval_mulVec {w₀ : X → ℂ} (hw₀ : w₀ ∈ subconstImage (𝕜 := ℂ) G x r W)
    {q : Polynomial ℂ} {e : ℕ} (hq : q.natDegree ≤ e) :
    subconst (𝕜 := ℂ) G x (r + e) *ᵥ ((Polynomial.aeval (adj (𝕜 := ℂ) G)) q *ᵥ w₀)
      = q.coeff e • thinVec G x r w₀ e := by
  rw [Polynomial.aeval_eq_sum_range' (p := q) (n := e + 1) (by omega), Matrix.sum_mulVec,
    Matrix.mulVec_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · rw [Matrix.smul_mulVec, Matrix.mulVec_smul, thinVec]
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul,
      subconst_mulVec_adj_pow_w0_eq_zero hw₀ (by omega : r + k < r + e), smul_zero]

/-- A nonzero polynomial of degree at most `d` does not kill `w₀`. -/
theorem aeval_mulVec_ne_zero
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) {w₀ : X → ℂ}
    (hw₀ : w₀ ∈ subconstImage (𝕜 := ℂ) G x r W) (hw₀ne : w₀ ≠ 0)
    {q : Polynomial ℂ} (hq0 : q ≠ 0) (hqd : q.natDegree ≤ d) :
    (Polynomial.aeval (adj (𝕜 := ℂ) G)) q *ᵥ w₀ ≠ 0 := by
  have hD : ∀ y, G.dist x y ≤ Finset.univ.sup (fun y : X => G.dist x y) :=
    fun y => Finset.le_sup (f := fun y : X => G.dist x y) (Finset.mem_univ y)
  intro h
  have h1 := subconst_aeval_mulVec (G := G) (x := x) hw₀ (le_refl q.natDegree)
  rw [h, Matrix.mulVec_zero, Polynomial.coeff_natDegree] at h1
  have hne := thinVec_ne_zero hstable hirr hthin hend hdiam hD hw₀ hw₀ne q.natDegree hqd
  exact (smul_eq_zero.1 h1.symm).elim (Polynomial.leadingCoeff_ne_zero.2 hq0) hne

/-- Every vector of `W` is `q(A) w₀` for a polynomial `q` of degree at most `d` (proof of
Lemma 9.1 (ivb) and Corollary 9.1 (i): `W = M w₀`). -/
theorem exists_aeval_of_mem
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) {a xs : ℕ → ℂ} (ha : HasThinA G x W r a)
    (hx : HasThinX G x W r xs) {w₀ : X → ℂ}
    (hw₀ : w₀ ∈ subconstImage (𝕜 := ℂ) G x r W) (hw₀ne : w₀ ≠ 0) {v : X → ℂ} (hv : v ∈ W) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ d ∧ v = (Polynomial.aeval (adj (𝕜 := ℂ) G)) q *ᵥ w₀ := by
  obtain ⟨-, -, -, hspan, -, -⟩ :=
    thin_module_structure hstable hirr hthin hend hdiam ha hx hw₀ hw₀ne
  have hpa := thinPoly_aeval hstable hirr hthin hend hdiam ha hx hw₀ hw₀ne
  obtain ⟨c, rfl⟩ := hspan v hv
  refine ⟨∑ i ∈ Finset.range (d + 1), Polynomial.C (c i) * thinPoly a xs i, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [(thinPoly_monic_degree a xs i).2]
    omega
  · rw [map_sum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    rw [aeval_C_mul, Matrix.smul_mulVec, hpa i (by omega)]

/-- `p_{d+1}(A)` vanishes on `W`. -/
theorem thinPoly_succ_aeval_mulVec_eq_zero
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) {a xs : ℕ → ℂ} (ha : HasThinA G x W r a)
    (hx : HasThinX G x W r xs) {v : X → ℂ} (hv : v ∈ W) :
    (Polynomial.aeval (adj (𝕜 := ℂ) G)) (thinPoly a xs (d + 1)) *ᵥ v = 0 := by
  obtain ⟨w₀, hw₀, hw₀ne⟩ := (Submodule.ne_bot_iff _).1 hend.1
  obtain ⟨-, -, hzero, hspan, -, -⟩ :=
    thin_module_structure hstable hirr hthin hend hdiam ha hx hw₀ hw₀ne
  have hpa := thinPoly_aeval hstable hirr hthin hend hdiam ha hx hw₀ hw₀ne
  obtain ⟨c, rfl⟩ := hspan v hv
  rw [Matrix.mulVec_sum]
  refine Finset.sum_eq_zero (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  rw [Matrix.mulVec_smul, ← hpa i (by omega), Matrix.mulVec_mulVec, ← Polynomial.aeval_mul,
    mul_comm, Polynomial.aeval_mul, ← Matrix.mulVec_mulVec, hpa (d + 1) le_rfl,
    hzero (d + 1) (by omega), Matrix.mulVec_zero, smul_zero]

/-- Every polynomial annihilating `A` on `W` is divisible by `p_{d+1}`. -/
theorem thinPoly_succ_dvd
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) {a xs : ℕ → ℂ} (ha : HasThinA G x W r a)
    (hx : HasThinX G x W r xs) {q : Polynomial ℂ}
    (hq : ∀ v ∈ W, (Polynomial.aeval (adj (𝕜 := ℂ) G)) q *ᵥ v = 0) :
    thinPoly a xs (d + 1) ∣ q := by
  obtain ⟨w₀, hw₀, hw₀ne⟩ := (Submodule.ne_bot_iff _).1 hend.1
  have hw₀W : w₀ ∈ W := mem_of_mem_subconstImage hstable hw₀
  have hAW : ∀ w ∈ W, adj (𝕜 := ℂ) G *ᵥ w ∈ W :=
    fun w hw => hstable _ (adj_mem_subconstituentAlgebra G x) w hw
  obtain ⟨hmon, hdeg⟩ := thinPoly_monic_degree a xs (d + 1)
  have hP1 : thinPoly a xs (d + 1) ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at hdeg
    omega
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hmon]
  by_contra hne
  have hlt := Polynomial.natDegree_modByMonic_lt q hmon hP1
  rw [hdeg] at hlt
  apply aeval_mulVec_ne_zero hstable hirr hthin hend hdiam hw₀ hw₀ne hne (by omega)
  have hrem : q %ₘ thinPoly a xs (d + 1)
      = q - thinPoly a xs (d + 1) * (q /ₘ thinPoly a xs (d + 1)) := by
    rw [eq_sub_iff_add_eq, Polynomial.modByMonic_add_div]
  rw [hrem, map_sub, Matrix.sub_mulVec, hq w₀ hw₀W, Polynomial.aeval_mul, ← Matrix.mulVec_mulVec,
    thinPoly_succ_aeval_mulVec_eq_zero hstable hirr hthin hend hdiam ha hx
      (aeval_mulVec_mem_of_stable hAW _ w₀ hw₀W), sub_zero]

/-- **Lemma 9.1** (`thin-module-structure`), (ivb): `p_{d+1}` is the minimal polynomial of
`A|_W`.  Restated as the characterization of the minimal polynomial: `p_{d+1}` is monic of
degree `d + 1`, `p_{d+1}(A)` vanishes on `W`, and `p_{d+1}` divides every polynomial `q` with
`q(A) W = 0`.  The scalars are any family satisfying Definition 9.1, e.g. `thinScalarA`,
`thinScalarX`. -/
theorem thinPoly_minimal
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) {a xs : ℕ → ℂ} (ha : HasThinA G x W r a)
    (hx : HasThinX G x W r xs) :
    (thinPoly a xs (d + 1)).Monic ∧ (thinPoly a xs (d + 1)).natDegree = d + 1 ∧
    (∀ v ∈ W, (Polynomial.aeval (adj (𝕜 := ℂ) G)) (thinPoly a xs (d + 1)) *ᵥ v = 0) ∧
    (∀ q : Polynomial ℂ, (∀ v ∈ W, (Polynomial.aeval (adj (𝕜 := ℂ) G)) q *ᵥ v = 0) →
      thinPoly a xs (d + 1) ∣ q) :=
  ⟨(thinPoly_monic_degree a xs (d + 1)).1, (thinPoly_monic_degree a xs (d + 1)).2,
    fun _ hv => thinPoly_succ_aeval_mulVec_eq_zero hstable hirr hthin hend hdiam ha hx hv,
    fun _ hq => thinPoly_succ_dvd hstable hirr hthin hend hdiam ha hx hq⟩

/-! ## Corollary 9.1: thin implies dual thin -/

/-- Spectral projections commute with polynomials in `A`. -/
theorem spectralProj_mul_aeval_comm (θ : ℂ) (q : Polynomial ℂ) :
    spectralProj (adj (𝕜 := ℂ) G) θ * (Polynomial.aeval (adj (𝕜 := ℂ) G)) q
      = (Polynomial.aeval (adj (𝕜 := ℂ) G)) q * spectralProj (adj (𝕜 := ℂ) G) θ := by
  rw [spectralProj, ← Polynomial.aeval_mul, ← Polynomial.aeval_mul, mul_comm]

/-- `E_θ q(A) v = q(θ) E_θ v`. -/
theorem spectralProj_aeval_mulVec (θ : ℂ) (q : Polynomial ℂ) (v : X → ℂ) :
    spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ ((Polynomial.aeval (adj (𝕜 := ℂ) G)) q *ᵥ v)
      = q.eval θ • (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ v) := by
  by_cases hθ : θ ∈ eigFinset (adj (𝕜 := ℂ) G)
  · rw [Matrix.mulVec_mulVec, spectralProj_mul_aeval_comm,
      aeval_mul_spectralProj (star_adj G) q hθ, Matrix.smul_mulVec]
  · simp only [spectralProj_eq_zero (star_adj G) hθ, Matrix.zero_mulVec, smul_zero]

/-- A span of one vector has dimension at most one. -/
theorem finrank_span_singleton_le_one (v : X → ℂ) :
    Module.finrank ℂ (Submodule.span ℂ ({v} : Set (X → ℂ))) ≤ 1 := by
  by_cases hv : v = 0
  · rw [hv, Submodule.span_zero_singleton, finrank_bot]
    exact zero_le_one
  · rw [finrank_span_singleton hv]

/-- `E_θ W = span{E_θ w₀}`, inclusion `⊆`. -/
theorem matImage_spectralProj_le
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) {w₀ : X → ℂ}
    (hw₀ : w₀ ∈ subconstImage (𝕜 := ℂ) G x r W) (hw₀ne : w₀ ≠ 0) (θ : ℂ) :
    matImage (spectralProj (adj (𝕜 := ℂ) G) θ) W
      ≤ Submodule.span ℂ {spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀} := by
  intro u hu
  obtain ⟨v, hv, rfl⟩ := mem_matImage.1 hu
  obtain ⟨q, -, rfl⟩ := exists_aeval_of_mem hstable hirr hthin hend hdiam
    (hasThinA_thinScalarA hstable hthin) (hasThinX_thinScalarX hstable hthin) hw₀ hw₀ne hv
  rw [spectralProj_aeval_mulVec]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- **Definition 6.1** (`thin-dualthin`), (iii): an irreducible `T`-module `W` is *dual thin*
if `dim E_θ W ≤ 1` for every primitive idempotent `E_θ` of the Bose–Mesner algebra.  The
primitive idempotents are the spectral projections `spectralProj (adj G) θ`; we quantify over
all `θ : ℂ` (for a non-eigenvalue the projection is `0`).  Irreducibility is not part of the
definition here; it is assumed separately where needed. -/
def DualThinModule (G : SimpleGraph X) (W : Submodule ℂ (X → ℂ)) : Prop :=
  ∀ θ : ℂ, Module.finrank ℂ (matImage (spectralProj (adj (𝕜 := ℂ) G) θ) W) ≤ 1

/-- **Definition 6.1** (`thin-dualthin`), (iv): `Γ` is *dual thin with respect to `x`* if every
irreducible `T(x)`-module is dual thin. -/
def IsDualThinAt (G : SimpleGraph X) (x : X) : Prop :=
  ∀ W : Submodule ℂ (X → ℂ),
    IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → DualThinModule G W

/-- **Corollary 9.1** (`thin-is-dualthin`), (i): an irreducible thin `T(x)`-module is dual
thin, `dim E_θ W ≤ 1` for every eigenvalue `θ` (stated for every `θ ∈ ℂ`; for a
non-eigenvalue `E_θ = 0`). -/
theorem thin_is_dualThin
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) : DualThinModule G W := by
  obtain ⟨w₀, hw₀, hw₀ne⟩ := (Submodule.ne_bot_iff _).1 hend.1
  intro θ
  exact (Submodule.finrank_mono
    (matImage_spectralProj_le hstable hirr hthin hend hdiam hw₀ hw₀ne θ)).trans
    (finrank_span_singleton_le_one _)

/-- **Corollary 9.1** (i) for the whole graph: if `Γ` is thin with respect to `x` then it is
dual thin with respect to `x` (the remark after Definition 6.2: "thin with respect to `x`
implies dual thin with respect to `x`"). -/
theorem isDualThinAt_of_isThinAt (h : IsThinAt G x) : IsDualThinAt G x := by
  intro W hirr
  have hstable := hirr.1
  obtain ⟨r, hend⟩ := exists_isEndpoint_of_irreducible hirr
  obtain ⟨d, hdiam⟩ := exists_isDiameter_of_irreducible hstable hirr hend
  exact thin_is_dualThin hstable hirr (h W hstable hirr) hend hdiam

/-- Distinct spectral projections give orthogonal vectors. -/
theorem star_spectralProj_mulVec_dotProduct {θ ψ : ℂ} (h : θ ≠ ψ)
    (hθ : θ ∈ eigFinset (adj (𝕜 := ℂ) G)) (v : X → ℂ) :
    star (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ v) ⬝ᵥ (spectralProj (adj (𝕜 := ℂ) G) ψ *ᵥ v)
      = 0 := by
  rw [star_mulVec_dotProduct_swap, star_spectralProj (star_adj G) hθ, Matrix.mulVec_mulVec,
    spectralProj_mul_of_ne (star_adj G) h, Matrix.zero_mulVec, dotProduct_zero]

/-- The number of eigenvalues `θ` with `E_θ w₀ ≠ 0` is `d + 1`. -/
theorem card_spectral_support
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) {w₀ : X → ℂ}
    (hw₀ : w₀ ∈ subconstImage (𝕜 := ℂ) G x r W) (hw₀ne : w₀ ≠ 0) :
    ((eigFinset (adj (𝕜 := ℂ) G)).filter
      (fun θ => spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀ ≠ 0)).card = d + 1 := by
  have hw₀W : w₀ ∈ W := mem_of_mem_subconstImage hstable hw₀
  let S := (eigFinset (adj (𝕜 := ℂ) G)).filter
    (fun θ => spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀ ≠ 0)
  let f : S → X → ℂ := fun θ => spectralProj (adj (𝕜 := ℂ) G) (θ : ℂ) *ᵥ w₀
  have hli : LinearIndependent ℂ f := by
    refine linearIndependent_of_orthogonal (fun θ ψ hne => ?_)
      (fun θ => (Finset.mem_filter.1 θ.2).2)
    exact star_spectralProj_mulVec_dotProduct (fun h => hne (Subtype.ext h))
      (Finset.mem_filter.1 θ.2).1 w₀
  have hspan : Submodule.span ℂ (Set.range f) = W := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨θ, rfl⟩
      exact spectralProj_mulVec_mem hstable _ hw₀W
    · intro v hv
      obtain ⟨q, -, rfl⟩ := exists_aeval_of_mem hstable hirr hthin hend hdiam
        (hasThinA_thinScalarA hstable hthin) (hasThinX_thinScalarX hstable hthin) hw₀ hw₀ne hv
      rw [eq_sum_spectralProj_mulVec (star_adj G)
        ((Polynomial.aeval (adj (𝕜 := ℂ) G)) q *ᵥ w₀)]
      refine Submodule.sum_mem _ (fun θ hθ => ?_)
      rw [spectralProj_aeval_mulVec]
      by_cases h0 : spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀ = 0
      · rw [h0, smul_zero]
        exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨⟨θ, Finset.mem_filter.2 ⟨hθ, h0⟩⟩, rfl⟩)
  have h1 := finrank_span_eq_card hli
  rw [hspan, finrank_eq_diam_add_one hstable hirr hthin hend hdiam, Fintype.card_coe] at h1
  exact h1.symm

/-- `E_θ W ≠ 0` if and only if `E_θ w₀ ≠ 0`. -/
theorem matImage_spectralProj_ne_bot_iff
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) {w₀ : X → ℂ}
    (hw₀ : w₀ ∈ subconstImage (𝕜 := ℂ) G x r W) (hw₀ne : w₀ ≠ 0) (θ : ℂ) :
    matImage (spectralProj (adj (𝕜 := ℂ) G) θ) W ≠ ⊥ ↔
      spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀ ≠ 0 := by
  constructor
  · intro h h0
    apply h
    have hle := matImage_spectralProj_le hstable hirr hthin hend hdiam hw₀ hw₀ne θ
    rw [h0, Submodule.span_zero_singleton] at hle
    exact eq_bot_iff.2 hle
  · intro h hbot
    have hmem : spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀
        ∈ matImage (spectralProj (adj (𝕜 := ℂ) G) θ) W :=
      mem_matImage.2 ⟨w₀, mem_of_mem_subconstImage hstable hw₀, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact h hmem

/-- **Corollary 9.1** (`thin-is-dualthin`), (ii): `d = |{i | E_i W ≠ 0}| - 1`, stated without
natural-number subtraction as `d + 1 = |{θ ∈ spec A | E_θ W ≠ 0}|`. -/
theorem diam_add_one_eq_card
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) :
    d + 1 = ((eigFinset (adj (𝕜 := ℂ) G)).filter
      (fun θ => matImage (spectralProj (adj (𝕜 := ℂ) G) θ) W ≠ ⊥)).card := by
  obtain ⟨w₀, hw₀, hw₀ne⟩ := (Submodule.ne_bot_iff _).1 hend.1
  rw [Finset.filter_congr (fun θ _ =>
      matImage_spectralProj_ne_bot_iff hstable hirr hthin hend hdiam hw₀ hw₀ne θ),
    card_spectral_support hstable hirr hthin hend hdiam hw₀ hw₀ne]

/-! ## Definition 9.2: the measure `m_W` -/

/-- The spectral measure of a vector: `θ ↦ ‖E_θ w‖² / ‖w‖²` at eigenvalues `θ` of `A`, and
`0` elsewhere. -/
def vecMeasure (G : SimpleGraph X) (w : X → ℂ) (θ : ℝ) : ℝ :=
  if (θ : ℂ) ∈ eigFinset (adj (𝕜 := ℂ) G) then
    vnorm (spectralProj (adj (𝕜 := ℂ) G) (θ : ℂ) *ᵥ w) ^ 2 / vnorm w ^ 2
  else 0

/-- **Definition 9.2** (`measure`): the measure `m = m_W : ℝ → ℝ` of an irreducible thin
`T(x)`-module with endpoint `r`, `m(θ) = ‖E_θ w‖²/‖w‖²` for an eigenvalue `θ` and any
`0 ≠ w ∈ E*_r W`, and `m(θ) = 0` if `θ` is not an eigenvalue.  The vector `w` is chosen by
`Classical.choose`; the value does not depend on the choice (`thinMeasure_eq`).  (If
`E*_r W = 0`, which does not happen for an endpoint, the definition returns `0`.) -/
def thinMeasure (G : SimpleGraph X) (x : X) (W : Submodule ℂ (X → ℂ)) (r : ℕ) : ℝ → ℝ :=
  if h : ∃ w ∈ subconstImage (𝕜 := ℂ) G x r W, w ≠ 0 then vecMeasure G h.choose
  else fun _ => 0

/-- `vnorm (c • u) = ‖c‖ * vnorm u`. -/
theorem vnorm_smul' (c : ℂ) (u : X → ℂ) : vnorm (c • u) = ‖c‖ * vnorm u := by
  rw [vnorm_eq_norm, vnorm_eq_norm, WithLp.toLp_smul, norm_smul]

/-- The spectral measure of a vector is invariant under nonzero scaling. -/
theorem vecMeasure_smul {c : ℂ} (hc : c ≠ 0) (w : X → ℂ) :
    vecMeasure G (c • w) = vecMeasure G w := by
  funext θ
  unfold vecMeasure
  split_ifs
  · rw [Matrix.mulVec_smul, vnorm_smul', vnorm_smul', mul_pow, mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hc))]
  · rfl

/-- **Definition 9.2** (`measure`): independence of the choice of `w`: for every nonzero
`w ∈ E*_r W` of a thin module, `m_W` is the spectral measure of `w`. -/
theorem thinMeasure_eq (hthin : ThinModule (𝕜 := ℂ) G x W) {w : X → ℂ}
    (hw : w ∈ subconstImage (𝕜 := ℂ) G x r W) (hw0 : w ≠ 0) :
    thinMeasure G x W r = vecMeasure G w := by
  have h : ∃ w ∈ subconstImage (𝕜 := ℂ) G x r W, w ≠ 0 := ⟨w, hw, hw0⟩
  rw [thinMeasure, dif_pos h]
  obtain ⟨c, hc⟩ := exists_smul_of_mem_subconstImage hthin hw h.choose_spec.1 hw0
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact h.choose_spec.2 (by rw [hc, zero_smul])
  rw [hc, vecMeasure_smul hc0]

/-- At an eigenvalue, the spectral measure is the quotient of Hermitian forms
`⟨E_θ w, E_θ w⟩ / ⟨w, w⟩`. -/
theorem ofReal_vecMeasure {w : X → ℂ} {θ : ℂ} (hθ : θ ∈ eigFinset (adj (𝕜 := ℂ) G)) :
    ((vecMeasure G w θ.re : ℝ) : ℂ)
      = (star (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w)
          ⬝ᵥ (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w)) / (star w ⬝ᵥ w) := by
  obtain ⟨t, rfl⟩ := eigenvalue_of_real (star_adj G) hθ
  rw [Complex.ofReal_re, vecMeasure, if_pos hθ, star_dotProduct_self_eq_ofReal,
    star_dotProduct_self_eq_ofReal]
  push_cast
  ring

/-- At an eigenvalue `θ`, `m(θ) ≠ 0` if and only if `E_θ w ≠ 0`. -/
theorem vecMeasure_ne_zero_iff {w : X → ℂ} (hw : w ≠ 0) {θ : ℂ}
    (hθ : θ ∈ eigFinset (adj (𝕜 := ℂ) G)) :
    vecMeasure G w θ.re ≠ 0 ↔ spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w ≠ 0 := by
  rw [ne_eq, ne_eq, ← Complex.ofReal_eq_zero, ofReal_vecMeasure hθ, div_eq_zero_iff, not_or]
  constructor
  · rintro ⟨h1, -⟩ h0
    apply h1
    rw [h0, dotProduct_zero]
  · intro h
    exact ⟨fun h1 => h (star_dotProduct_self_eq_zero h1),
      fun h1 => hw (star_dotProduct_self_eq_zero h1)⟩

/-- `m_W` vanishes off the spectrum of `A`. -/
theorem thinMeasure_eq_zero_of_not_mem (hthin : ThinModule (𝕜 := ℂ) G x W)
    (hend : IsEndpoint (𝕜 := ℂ) G x W r) {θ : ℝ}
    (hθ : (θ : ℂ) ∉ eigFinset (adj (𝕜 := ℂ) G)) : thinMeasure G x W r θ = 0 := by
  obtain ⟨w₀, hw₀, hw₀ne⟩ := (Submodule.ne_bot_iff _).1 hend.1
  rw [thinMeasure_eq hthin hw₀ hw₀ne, vecMeasure, if_neg hθ]

/-- `m_W` is nonnegative. -/
theorem thinMeasure_nonneg (θ : ℝ) : 0 ≤ thinMeasure G x W r θ := by
  unfold thinMeasure
  split_ifs
  · unfold vecMeasure
    split_ifs
    · positivity
    · exact le_rfl
  · exact le_rfl

/-! ## Lemma 10.1 (`orthogonality`) -/

/-- `p_{d+1}(θ) E_θ w₀ = 0`: the polynomial `p_{d+1}` vanishes on the support of `m`. -/
theorem thinPoly_succ_eval_smul_spectralProj
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) {a xs : ℕ → ℂ} (ha : HasThinA G x W r a)
    (hx : HasThinX G x W r xs) {w₀ : X → ℂ}
    (hw₀ : w₀ ∈ subconstImage (𝕜 := ℂ) G x r W) (hw₀ne : w₀ ≠ 0) (θ : ℂ) :
    (thinPoly a xs (d + 1)).eval θ • (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀) = 0 := by
  rw [← spectralProj_aeval_mulVec,
    thinPoly_aeval hstable hirr hthin hend hdiam ha hx hw₀ hw₀ne (d + 1) le_rfl,
    thinVec_eq_zero_of_lt hstable hdiam hw₀ (Nat.lt_succ_self d), Matrix.mulVec_zero]

/-- **Lemma 10.1** (`orthogonality`), (i), with the indices extended to `0 ≤ i, j ≤ d + 1`
(the library's `thin_orthogonality` covers `i, j ≤ d`), in the library's Hermitian-form
notation `m(θ) = ⟨E_θ w₀, E_θ w₀⟩/⟨w₀, w₀⟩`.  The product on the right uses the given `xs`,
which satisfies `x_{d+1} = 0` by `hasThinX_last`. -/
theorem thin_orthogonality_succ
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) {a xs : ℕ → ℂ} (ha : HasThinA G x W r a)
    (hx : HasThinX G x W r xs) {w₀ : X → ℂ}
    (hw₀ : w₀ ∈ subconstImage (𝕜 := ℂ) G x r W) (hw₀ne : w₀ ≠ 0) :
    ∀ i j, i ≤ d + 1 → j ≤ d + 1 →
      (∑ θ ∈ eigFinset (adj (𝕜 := ℂ) G),
          (thinPoly a xs i).eval θ * (thinPoly a xs j).eval θ
            * ((star (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀)
                  ⬝ᵥ (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀))
                / (star w₀ ⬝ᵥ w₀)))
        = if i = j then (∏ l ∈ Finset.Icc 1 i, xs l) else 0 := by
  intro i j hi hj
  by_cases hij : i ≤ d ∧ j ≤ d
  · exact thin_orthogonality hstable hirr hthin hend hdiam ha hx hw₀ hw₀ne i j hij.1 hij.2
  · have hterm : ∀ θ, (thinPoly a xs i).eval θ * (thinPoly a xs j).eval θ
        * ((star (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀)
              ⬝ᵥ (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀)) / (star w₀ ⬝ᵥ w₀)) = 0 := by
      intro θ
      have h0 := thinPoly_succ_eval_smul_spectralProj hstable hirr hthin hend hdiam ha hx
        hw₀ hw₀ne θ
      have h1 : (thinPoly a xs (d + 1)).eval θ
          * (star (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀)
              ⬝ᵥ (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀)) = 0 := by
        rw [← smul_eq_mul, ← dotProduct_smul, h0, dotProduct_zero]
      have hk : i = d + 1 ∨ j = d + 1 := by omega
      rcases hk with rfl | rfl
      · calc _ = (thinPoly a xs j).eval θ * ((thinPoly a xs (d + 1)).eval θ
                * (star (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀)
                    ⬝ᵥ (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀))) / (star w₀ ⬝ᵥ w₀) := by
              ring
          _ = 0 := by rw [h1, mul_zero, zero_div]
      · calc _ = (thinPoly a xs i).eval θ * ((thinPoly a xs (d + 1)).eval θ
                * (star (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀)
                    ⬝ᵥ (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀))) / (star w₀ ⬝ᵥ w₀) := by
              ring
          _ = 0 := by rw [h1, mul_zero, zero_div]
    rw [Finset.sum_eq_zero (fun θ _ => hterm θ)]
    split_ifs with h
    · subst h
      have hi' : i = d + 1 := by omega
      subst hi'
      rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 d), hasThinX_last hstable hdiam hx, mul_zero]
    · rfl

/-- On the spectrum, `m_W(θ)` is `⟨E_θ w₀, E_θ w₀⟩/⟨w₀, w₀⟩`. -/
theorem ofReal_thinMeasure (hthin : ThinModule (𝕜 := ℂ) G x W) {w₀ : X → ℂ}
    (hw₀ : w₀ ∈ subconstImage (𝕜 := ℂ) G x r W) (hw₀ne : w₀ ≠ 0) {θ : ℂ}
    (hθ : θ ∈ eigFinset (adj (𝕜 := ℂ) G)) :
    ((thinMeasure G x W r θ.re : ℝ) : ℂ)
      = (star (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀)
          ⬝ᵥ (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀)) / (star w₀ ⬝ᵥ w₀) := by
  rw [thinMeasure_eq hthin hw₀ hw₀ne, ofReal_vecMeasure hθ]

/-- **Lemma 10.1** (`orthogonality`), (i): `p₀, …, p_{d+1}` are orthogonal with respect to
the measure `m = m_W`:
`∑_θ pᵢ(θ) pⱼ(θ) m(θ) = δᵢⱼ x₁ ⋯ xᵢ` for `0 ≤ i, j ≤ d + 1`, with `x_{d+1} = 0`.
Restated: the notes' sum over `θ ∈ ℝ` (a finitely supported function) is the sum over the
spectrum `eigFinset A`, and the scalars are the canonical `thinScalarA`, `thinScalarX` of
Definition 9.1 (for which `x_{d+1} = 0` holds, `thinScalarX_last`). -/
theorem thin_orthogonality_measure
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) :
    ∀ i j, i ≤ d + 1 → j ≤ d + 1 →
      (∑ θ ∈ eigFinset (adj (𝕜 := ℂ) G),
          (thinPoly (thinScalarA G x W r) (thinScalarX G x W r) i).eval θ
            * (thinPoly (thinScalarA G x W r) (thinScalarX G x W r) j).eval θ
            * ((thinMeasure G x W r θ.re : ℝ) : ℂ))
        = if i = j then (∏ l ∈ Finset.Icc 1 i, thinScalarX G x W r l) else 0 := by
  obtain ⟨w₀, hw₀, hw₀ne⟩ := (Submodule.ne_bot_iff _).1 hend.1
  intro i j hi hj
  rw [← thin_orthogonality_succ hstable hirr hthin hend hdiam
    (hasThinA_thinScalarA hstable hthin) (hasThinX_thinScalarX hstable hthin) hw₀ hw₀ne
    i j hi hj]
  refine Finset.sum_congr rfl (fun θ hθ => ?_)
  rw [ofReal_thinMeasure hthin hw₀ hw₀ne hθ]

/-- **Lemma 10.1** (`orthogonality`), (ia): `∑_θ pᵢ(θ)² m(θ) = x₁ ⋯ xᵢ` for `0 ≤ i ≤ d`. -/
theorem thin_orthogonality_measure_ia
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) :
    ∀ i, i ≤ d →
      (∑ θ ∈ eigFinset (adj (𝕜 := ℂ) G),
          (thinPoly (thinScalarA G x W r) (thinScalarX G x W r) i).eval θ ^ 2
            * ((thinMeasure G x W r θ.re : ℝ) : ℂ))
        = ∏ l ∈ Finset.Icc 1 i, thinScalarX G x W r l := by
  intro i hi
  have h := thin_orthogonality_measure hstable hirr hthin hend hdiam i i (by omega) (by omega)
  rw [if_pos rfl] at h
  rw [← h]
  exact Finset.sum_congr rfl (fun θ _ => by ring)

/-- **Lemma 10.1** (`orthogonality`), (ib): `∑_θ m(θ) = 1` (sum over the spectrum, as real
numbers). -/
theorem thin_orthogonality_measure_ib
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) :
    ∑ θ ∈ eigFinset (adj (𝕜 := ℂ) G), thinMeasure G x W r θ.re = 1 := by
  have h := thin_orthogonality_measure_ia hstable hirr hthin hend hdiam 0 (Nat.zero_le _)
  have he : Finset.Icc 1 0 = (∅ : Finset ℕ) := Finset.Icc_eq_empty (by omega)
  rw [he, Finset.prod_empty] at h
  simp only [thinPoly, Polynomial.eval_one, one_pow, one_mul] at h
  exact_mod_cast h

/-- `⟨Q(A) w, P(A) w⟩ = ∑_θ P(θ) Q(θ) ⟨E_θ w, E_θ w⟩` for a polynomial `Q` with real
coefficients. -/
theorem star_aeval_dotProduct_aeval (P Q : Polynomial ℂ)
    (hQ : Q.map (starRingEnd ℂ) = Q) (w : X → ℂ) :
    star ((Polynomial.aeval (adj (𝕜 := ℂ) G)) Q *ᵥ w)
        ⬝ᵥ ((Polynomial.aeval (adj (𝕜 := ℂ) G)) P *ᵥ w)
      = ∑ θ ∈ eigFinset (adj (𝕜 := ℂ) G), P.eval θ * Q.eval θ
          * (star (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w)
              ⬝ᵥ (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w)) := by
  have hAsa : star (adj (𝕜 := ℂ) G) = adj (𝕜 := ℂ) G := star_adj G
  have hstarQ : star ((Polynomial.aeval (adj (𝕜 := ℂ) G)) Q)
      = (Polynomial.aeval (adj (𝕜 := ℂ) G)) Q := by
    rw [star_aeval hAsa, hQ]
  have h1 : (Polynomial.aeval (adj (𝕜 := ℂ) G)) P *ᵥ w
      = ∑ θ ∈ eigFinset (adj (𝕜 := ℂ) G),
          P.eval θ • (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w) := by
    conv_lhs => rw [eq_sum_spectralProj_mulVec hAsa w]
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl (fun θ hθ => aeval_mulVec_spectralProj_mulVec hAsa _ hθ w)
  rw [star_mulVec_dotProduct_swap, hstarQ, h1, Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl (fun θ hθ => ?_)
  rw [Matrix.mulVec_smul, aeval_mulVec_spectralProj_mulVec hAsa _ hθ w, smul_smul,
    dotProduct_smul, smul_eq_mul]
  congr 1
  rw [star_mulVec_dotProduct_swap, star_spectralProj hAsa hθ, Matrix.mulVec_mulVec,
    spectralProj_mul_self hAsa hθ]

/-- Lemma 10.1 (ii) in the Hermitian-form notation, for any scalars satisfying
Definition 9.1. -/
theorem thin_orthogonality_ii_aux
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) {a xs : ℕ → ℂ} (ha : HasThinA G x W r a)
    (hx : HasThinX G x W r xs) {w₀ : X → ℂ}
    (hw₀ : w₀ ∈ subconstImage (𝕜 := ℂ) G x r W) (hw₀ne : w₀ ≠ 0) :
    ∀ i, i ≤ d →
      (∑ θ ∈ eigFinset (adj (𝕜 := ℂ) G),
          (thinPoly a xs i).eval θ ^ 2 * θ
            * ((star (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀)
                  ⬝ᵥ (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀))
                / (star w₀ ⬝ᵥ w₀)))
        = (∏ l ∈ Finset.Icc 1 i, xs l) * a i := by
  intro i hi
  obtain ⟨haR, hxsR⟩ :=
    thin_parameters_real hstable hirr hthin hend hdiam ha hx hw₀ hw₀ne
  have ha' : ∀ i, i ≤ d → (starRingEnd ℂ) (a i) = a i := by
    intro i hi
    obtain ⟨c, hc⟩ := haR i hi
    rw [hc]
    simp
  have hxs' : ∀ i, 1 ≤ i → i ≤ d → (starRingEnd ℂ) (xs i) = xs i := by
    intro i h1 hi
    obtain ⟨c, _, hc⟩ := hxsR i h1 hi
    rw [hc]
    simp
  have hd0 : star w₀ ⬝ᵥ w₀ ≠ 0 := fun h => hw₀ne (star_dotProduct_self_eq_zero h)
  have hPi : thinVec G x r w₀ i
      = (Polynomial.aeval (adj (𝕜 := ℂ) G)) (thinPoly a xs i) *ᵥ w₀ :=
    (thinPoly_aeval hstable hirr hthin hend hdiam ha hx hw₀ hw₀ne i (by omega)).symm
  have hmem := thinVec_mem (r := r) hstable hw₀ i
  have hleft : star (thinVec G x r w₀ i) ⬝ᵥ (adj (𝕜 := ℂ) G *ᵥ thinVec G x r w₀ i)
      = a i * ((∏ l ∈ Finset.Icc 1 i, xs l) * (star w₀ ⬝ᵥ w₀)) := by
    rw [star_dotProduct_subconst_eq hstable hmem, ha i _ hmem, dotProduct_smul, smul_eq_mul,
      thin_measure_wi hstable hirr hthin hend hdiam ha hx hw₀ hw₀ne i hi]
  have hAp : adj (𝕜 := ℂ) G * (Polynomial.aeval (adj (𝕜 := ℂ) G)) (thinPoly a xs i)
      = (Polynomial.aeval (adj (𝕜 := ℂ) G)) (Polynomial.X * thinPoly a xs i) := by
    rw [Polynomial.aeval_mul, Polynomial.aeval_X]
  have hright : star (thinVec G x r w₀ i) ⬝ᵥ (adj (𝕜 := ℂ) G *ᵥ thinVec G x r w₀ i)
      = ∑ θ ∈ eigFinset (adj (𝕜 := ℂ) G),
          (Polynomial.X * thinPoly a xs i).eval θ * (thinPoly a xs i).eval θ
            * (star (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀)
                ⬝ᵥ (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀)) := by
    rw [hPi, Matrix.mulVec_mulVec, hAp,
      star_aeval_dotProduct_aeval _ _ (thinPoly_map_star ha' hxs' i hi)]
  have hsum : (∑ θ ∈ eigFinset (adj (𝕜 := ℂ) G),
          (thinPoly a xs i).eval θ ^ 2 * θ
            * ((star (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀)
                  ⬝ᵥ (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀))
                / (star w₀ ⬝ᵥ w₀)))
      = (∑ θ ∈ eigFinset (adj (𝕜 := ℂ) G),
          (Polynomial.X * thinPoly a xs i).eval θ * (thinPoly a xs i).eval θ
            * (star (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀)
                ⬝ᵥ (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀))) / (star w₀ ⬝ᵥ w₀) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun θ _ => ?_)
    rw [Polynomial.eval_mul, Polynomial.eval_X]
    ring
  rw [hsum, ← hright, hleft, mul_div_assoc, mul_div_cancel_right₀ _ hd0, mul_comm]

/-- **Lemma 10.1** (`orthogonality`), (ii): `∑_θ pᵢ(θ)² θ m(θ) = x₁ ⋯ xᵢ aᵢ` for
`0 ≤ i ≤ d` (sum over the spectrum; canonical scalars of Definition 9.1). -/
theorem thin_orthogonality_measure_ii
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) :
    ∀ i, i ≤ d →
      (∑ θ ∈ eigFinset (adj (𝕜 := ℂ) G),
          (thinPoly (thinScalarA G x W r) (thinScalarX G x W r) i).eval θ ^ 2 * θ
            * ((thinMeasure G x W r θ.re : ℝ) : ℂ))
        = (∏ l ∈ Finset.Icc 1 i, thinScalarX G x W r l) * thinScalarA G x W r i := by
  obtain ⟨w₀, hw₀, hw₀ne⟩ := (Submodule.ne_bot_iff _).1 hend.1
  intro i hi
  rw [← thin_orthogonality_ii_aux hstable hirr hthin hend hdiam
    (hasThinA_thinScalarA hstable hthin) (hasThinX_thinScalarX hstable hthin) hw₀ hw₀ne i hi]
  refine Finset.sum_congr rfl (fun θ hθ => ?_)
  rw [ofReal_thinMeasure hthin hw₀ hw₀ne hθ]

/-! ## Lemma 10.2 (`determined-by-m`) -/

/-- `pᵢ` depends only on `a₀, …, a_{i-1}` and `x₁, …, x_{i-1}`. -/
theorem thinPoly_congr {a xs a' xs' : ℕ → ℂ} {n : ℕ} (ha : ∀ j, j < n → a j = a' j)
    (hx : ∀ j, 1 ≤ j → j < n → xs j = xs' j) :
    ∀ i, i ≤ n → thinPoly a xs i = thinPoly a' xs' i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    match i with
    | 0 => rfl
    | 1 => simp only [thinPoly, ha 0 (by omega)]
    | (k + 2) =>
        rw [thinPoly, thinPoly, ih (k + 1) (by omega) (by omega), ih k (by omega) (by omega),
          ha (k + 1) (by omega), hx (k + 1) (by omega) (by omega)]

/-- The recursion of Lemma 10.2: the moments `∑ pᵢ² μ` and `∑ pᵢ² θ μ` (`i ≤ d`) of a
weight `μ` on a finite set determine the scalars `aᵢ` and (nonzero) `xᵢ`. -/
theorem thin_params_eq_of_moments {a xs a' xs' : ℕ → ℂ} {d : ℕ} (S : Finset ℂ) (μ : ℂ → ℂ)
    (hI : ∀ i, i ≤ d → ∑ θ ∈ S, (thinPoly a xs i).eval θ ^ 2 * μ θ
      = ∏ l ∈ Finset.Icc 1 i, xs l)
    (hI' : ∀ i, i ≤ d → ∑ θ ∈ S, (thinPoly a' xs' i).eval θ ^ 2 * μ θ
      = ∏ l ∈ Finset.Icc 1 i, xs' l)
    (hII : ∀ i, i ≤ d → ∑ θ ∈ S, (thinPoly a xs i).eval θ ^ 2 * θ * μ θ
      = (∏ l ∈ Finset.Icc 1 i, xs l) * a i)
    (hII' : ∀ i, i ≤ d → ∑ θ ∈ S, (thinPoly a' xs' i).eval θ ^ 2 * θ * μ θ
      = (∏ l ∈ Finset.Icc 1 i, xs' l) * a' i)
    (hne : ∀ i, 1 ≤ i → i ≤ d → xs i ≠ 0) :
    ∀ k, k ≤ d → (∀ j, j ≤ k → a j = a' j) ∧ (∀ j, 1 ≤ j → j ≤ k → xs j = xs' j) := by
  have hprod_ne : ∀ i, i ≤ d → ∏ l ∈ Finset.Icc 1 i, xs l ≠ 0 := by
    intro i hi
    rw [Finset.prod_ne_zero_iff]
    intro l hl
    rw [Finset.mem_Icc] at hl
    exact hne l hl.1 (by omega)
  have step : ∀ k, k ≤ d → thinPoly a xs k = thinPoly a' xs' k →
      (∏ l ∈ Finset.Icc 1 k, xs l = ∏ l ∈ Finset.Icc 1 k, xs' l) ∧ a k = a' k := by
    intro k hk hp
    have h1 : ∏ l ∈ Finset.Icc 1 k, xs l = ∏ l ∈ Finset.Icc 1 k, xs' l := by
      rw [← hI k hk, ← hI' k hk, hp]
    refine ⟨h1, ?_⟩
    have h2 : (∏ l ∈ Finset.Icc 1 k, xs l) * a k = (∏ l ∈ Finset.Icc 1 k, xs' l) * a' k := by
      rw [← hII k hk, ← hII' k hk, hp]
    rw [← h1] at h2
    exact mul_left_cancel₀ (hprod_ne k hk) h2
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun j hj => ?_, fun j hj1 hj => by omega⟩
    have hj0 : j = 0 := by omega
    subst hj0
    exact (step 0 (Nat.zero_le _) rfl).2
  | succ k ih =>
    intro hk
    obtain ⟨iha, ihx⟩ := ih (by omega)
    have hp : thinPoly a xs (k + 1) = thinPoly a' xs' (k + 1) :=
      thinPoly_congr (n := k + 1) (fun j hj => iha j (by omega))
        (fun j hj1 hj => ihx j hj1 (by omega)) (k + 1) le_rfl
    obtain ⟨hprod, hak⟩ := step (k + 1) hk hp
    have hpre : ∏ l ∈ Finset.Icc 1 k, xs l = ∏ l ∈ Finset.Icc 1 k, xs' l :=
      Finset.prod_congr rfl (fun l hl => by
        rw [Finset.mem_Icc] at hl
        exact ihx l hl.1 hl.2)
    have hxk : xs (k + 1) = xs' (k + 1) := by
      rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 k),
        Finset.prod_Icc_succ_top (Nat.le_add_left 1 k), ← hpre] at hprod
      exact mul_left_cancel₀ (hprod_ne k (by omega)) hprod
    refine ⟨fun j hj => ?_, fun j hj1 hj => ?_⟩
    · rcases Nat.lt_or_ge j (k + 1) with h | h
      · exact iha j (by omega)
      · have hj' : j = k + 1 := by omega
        subst hj'
        exact hak
    · rcases Nat.lt_or_ge j (k + 1) with h | h
      · exact ihx j hj1 (by omega)
      · have hj' : j = k + 1 := by omega
        subst hj'
        exact hxk

/-- `d + 1` is the number of `θ` with `m(θ) ≠ 0` (proof of Lemma 10.2). -/
theorem card_support_thinMeasure
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) :
    d + 1 = ((eigFinset (adj (𝕜 := ℂ) G)).filter
      (fun θ => thinMeasure G x W r θ.re ≠ 0)).card := by
  obtain ⟨w₀, hw₀, hw₀ne⟩ := (Submodule.ne_bot_iff _).1 hend.1
  have hfil : (eigFinset (adj (𝕜 := ℂ) G)).filter (fun θ => thinMeasure G x W r θ.re ≠ 0)
      = (eigFinset (adj (𝕜 := ℂ) G)).filter
          (fun θ => spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w₀ ≠ 0) :=
    Finset.filter_congr (fun θ hθ => by
      rw [thinMeasure_eq hthin hw₀ hw₀ne]
      exact vecMeasure_ne_zero_iff hw₀ne hθ)
  rw [hfil, card_spectral_support hstable hirr hthin hend hdiam hw₀ hw₀ne]

/-- **Lemma 10.2** (`determined-by-m`): the measure `m_W` of a thin irreducible module
determines its diameter `d(W)`, the scalars `aᵢ(W)` (`0 ≤ i ≤ d`), `xᵢ(W)` (`1 ≤ i ≤ d`) and
the polynomials `pᵢ(W)` (`0 ≤ i ≤ d + 1`).  Stated for two thin irreducible modules
(possibly for different base vertices `x`, `x'` of the same graph) with equal measures. -/
theorem determined_by_measure {x' : X} {W' : Submodule ℂ (X → ℂ)} {r' d' : ℕ}
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d)
    (hstable' : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x').toSubalgebra W')
    (hirr' : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x').toSubalgebra W')
    (hthin' : ThinModule (𝕜 := ℂ) G x' W') (hend' : IsEndpoint (𝕜 := ℂ) G x' W' r')
    (hdiam' : IsDiameter (𝕜 := ℂ) G x' W' r' d')
    (hm : thinMeasure G x W r = thinMeasure G x' W' r') :
    d = d' ∧ (∀ i, i ≤ d → thinScalarA G x W r i = thinScalarA G x' W' r' i) ∧
    (∀ i, 1 ≤ i → i ≤ d → thinScalarX G x W r i = thinScalarX G x' W' r' i) ∧
    (∀ i, i ≤ d + 1 → thinPoly (thinScalarA G x W r) (thinScalarX G x W r) i
      = thinPoly (thinScalarA G x' W' r') (thinScalarX G x' W' r') i) := by
  have hdd : d = d' := by
    have h1 := card_support_thinMeasure hstable hirr hthin hend hdiam
    have h2 := card_support_thinMeasure hstable' hirr' hthin' hend' hdiam'
    rw [← hm] at h2
    omega
  subst hdd
  have key := thin_params_eq_of_moments (a := thinScalarA G x W r) (xs := thinScalarX G x W r)
    (a' := thinScalarA G x' W' r') (xs' := thinScalarX G x' W' r') (eigFinset (adj (𝕜 := ℂ) G))
    (fun θ => ((thinMeasure G x W r θ.re : ℝ) : ℂ))
    (thin_orthogonality_measure_ia hstable hirr hthin hend hdiam)
    (fun i hi => by
      have h := thin_orthogonality_measure_ia hstable' hirr' hthin' hend' hdiam' i hi
      rw [← hm] at h
      exact h)
    (thin_orthogonality_measure_ii hstable hirr hthin hend hdiam)
    (fun i hi => by
      have h := thin_orthogonality_measure_ii hstable' hirr' hthin' hend' hdiam' i hi
      rw [← hm] at h
      exact h)
    (fun i h1 hi => by
      obtain ⟨c, hc, he⟩ := (thinScalar_real hstable hirr hthin hend hdiam).2 i h1 hi
      rw [he]
      exact_mod_cast hc.ne')
  obtain ⟨ha, hx⟩ := key d le_rfl
  exact ⟨rfl, ha, hx, thinPoly_congr (n := d + 1) (fun j hj => ha j (by omega))
    (fun j hj1 hj => hx j hj1 (by omega))⟩

/-! ## Corollary 10.1 (`isomorphic`) -/

/-- `E*_i ∈ T` (as a subalgebra). -/
theorem subconst_mem_T (i : ℕ) :
    subconst (𝕜 := ℂ) G x i ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
  subconst_mem_subconstituentAlgebra G x i

/-- `A ∈ T` (as a subalgebra). -/
theorem adj_mem_T :
    adj (𝕜 := ℂ) G ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
  adj_mem_subconstituentAlgebra G x

/-- On `E*_r W`, `E*_r E_θ` acts as the scalar `m_W(θ)`: the measure is an invariant of the
`T`-module structure. -/
theorem subconst_spectralProj_mulVec
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (θ : ℝ) {v : X → ℂ}
    (hv : v ∈ subconstImage (𝕜 := ℂ) G x r W) :
    (subconst (𝕜 := ℂ) G x r * spectralProj (adj (𝕜 := ℂ) G) (θ : ℂ)) *ᵥ v
      = ((thinMeasure G x W r θ : ℝ) : ℂ) • v := by
  by_cases hv0 : v = 0
  · rw [hv0, Matrix.mulVec_zero, smul_zero]
  rw [thinMeasure_eq hthin hv hv0]
  by_cases hθ : (θ : ℂ) ∈ eigFinset (adj (𝕜 := ℂ) G)
  · have hmem : subconst (𝕜 := ℂ) G x r *ᵥ (spectralProj (adj (𝕜 := ℂ) G) (θ : ℂ) *ᵥ v)
        ∈ subconstImage (𝕜 := ℂ) G x r W :=
      mem_matImage.2 ⟨_, spectralProj_mulVec_mem hstable _ (mem_of_mem_subconstImage hstable hv),
        rfl⟩
    obtain ⟨c, hc⟩ := exists_smul_of_mem_subconstImage hthin hv hmem hv0
    rw [← Matrix.mulVec_mulVec, hc]
    congr 1
    have hd0 : star v ⬝ᵥ v ≠ 0 := fun h => hv0 (star_dotProduct_self_eq_zero h)
    have h1 : star v ⬝ᵥ (subconst (𝕜 := ℂ) G x r *ᵥ
          (spectralProj (adj (𝕜 := ℂ) G) (θ : ℂ) *ᵥ v))
        = star (spectralProj (adj (𝕜 := ℂ) G) (θ : ℂ) *ᵥ v)
            ⬝ᵥ (spectralProj (adj (𝕜 := ℂ) G) (θ : ℂ) *ᵥ v) := by
      rw [← star_dotProduct_subconst_eq hstable hv, star_mulVec_dotProduct_swap,
        star_spectralProj (star_adj G) hθ, Matrix.mulVec_mulVec,
        spectralProj_mul_self (star_adj G) hθ]
    rw [hc, dotProduct_smul, smul_eq_mul] at h1
    have h2 := ofReal_vecMeasure (G := G) (w := v) hθ
    rw [Complex.ofReal_re] at h2
    rw [h2, ← h1, mul_div_cancel_right₀ _ hd0]
  · rw [spectralProj_eq_zero (star_adj G) hθ, mul_zero, Matrix.zero_mulVec, vecMeasure,
      if_neg hθ, Complex.ofReal_zero, zero_smul]

/-- A `T`-module isomorphism preserves which subconstituents are nonzero. -/
theorem IsModuleIso.subconstImage_ne_bot_iff {W' : Submodule ℂ (X → ℂ)}
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hstable' : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W')
    (h : IsModuleIso (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W W') (i : ℕ) :
    subconstImage (𝕜 := ℂ) G x i W ≠ ⊥ ↔ subconstImage (𝕜 := ℂ) G x i W' ≠ ⊥ :=
  ⟨fun hne => h.matImage_ne_bot hstable (subconst_mem_T i) (subconst_mul_self G x i) hne,
    fun hne => (h.symm hstable).matImage_ne_bot hstable' (subconst_mem_T i)
      (subconst_mul_self G x i) hne⟩

/-- Matrices preserving `W` whose action on `W` commutes with a linear map `F`. -/
def commSubalgebra (W : Submodule ℂ (X → ℂ)) (F : (X → ℂ) →ₗ[ℂ] (X → ℂ)) :
    Subalgebra ℂ (Matrix X X ℂ) where
  carrier := {M | (∀ w ∈ W, M *ᵥ w ∈ W) ∧ ∀ w ∈ W, F (M *ᵥ w) = M *ᵥ F w}
  mul_mem' := by
    intro M N hM hN
    simp only [Set.mem_setOf_eq] at hM hN ⊢
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · rw [← Matrix.mulVec_mulVec]
      exact hM.1 _ (hN.1 w hw)
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hM.2 _ (hN.1 w hw), hN.2 w hw]
  add_mem' := by
    intro M N hM hN
    simp only [Set.mem_setOf_eq] at hM hN ⊢
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · rw [Matrix.add_mulVec]
      exact W.add_mem (hM.1 w hw) (hN.1 w hw)
    · rw [Matrix.add_mulVec, Matrix.add_mulVec, map_add, hM.2 w hw, hN.2 w hw]
  algebraMap_mem' := by
    intro c
    simp only [Set.mem_setOf_eq]
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact W.smul_mem c hw
    · rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, map_smul]

/-- Membership in `commSubalgebra`. -/
theorem mem_commSubalgebra {W : Submodule ℂ (X → ℂ)} {F : (X → ℂ) →ₗ[ℂ] (X → ℂ)}
    {M : Matrix X X ℂ} :
    M ∈ commSubalgebra W F ↔ (∀ w ∈ W, M *ᵥ w ∈ W) ∧ ∀ w ∈ W, F (M *ᵥ w) = M *ᵥ F w :=
  Iff.rfl

/-- A linear map commuting with `M` on a spanning family commutes with `M` on the span. -/
theorem commute_of_span {F : (X → ℂ) →ₗ[ℂ] (X → ℂ)} {M : Matrix X X ℂ} {ι : Type*}
    {v : ι → X → ℂ} (h : ∀ i, F (M *ᵥ v i) = M *ᵥ F (v i)) :
    ∀ w ∈ Submodule.span ℂ (Set.range v), F (M *ᵥ w) = M *ᵥ F w := by
  intro w hw
  have hker : Submodule.span ℂ (Set.range v)
      ≤ LinearMap.ker (F ∘ₗ M.mulVecLin - M.mulVecLin ∘ₗ F) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
      Matrix.mulVecLin_apply, h i, sub_self]
  have h1 := hker hw
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
    Matrix.mulVecLin_apply] at h1
  exact sub_eq_zero.1 h1

/-- (iii) ⇒ (i) of Corollary 10.1: thin irreducible modules with the same endpoint, diameter
and scalars are isomorphic. -/
theorem isModuleIso_of_params {W' : Submodule ℂ (X → ℂ)}
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d)
    (hstable' : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W')
    (hirr' : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W')
    (hthin' : ThinModule (𝕜 := ℂ) G x W') (hend' : IsEndpoint (𝕜 := ℂ) G x W' r)
    (hdiam' : IsDiameter (𝕜 := ℂ) G x W' r d)
    (haeq : ∀ i, i ≤ d → thinScalarA G x W r i = thinScalarA G x W' r i)
    (hxeq : ∀ i, 1 ≤ i → i ≤ d → thinScalarX G x W r i = thinScalarX G x W' r i) :
    IsModuleIso (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W W' := by
  obtain ⟨w₀, hw₀, hw₀ne⟩ := (Submodule.ne_bot_iff _).1 hend.1
  obtain ⟨w₀', hw₀', hw₀ne'⟩ := (Submodule.ne_bot_iff _).1 hend'.1
  have ha := hasThinA_thinScalarA hstable hthin (r := r)
  have hx := hasThinX_thinScalarX hstable hthin (r := r)
  have ha' := hasThinA_thinScalarA hstable' hthin' (r := r)
  have hx' := hasThinX_thinScalarX hstable' hthin' (r := r)
  obtain ⟨-, -, hzero, -, hA0, hAi⟩ :=
    thin_module_structure hstable hirr hthin hend hdiam ha hx hw₀ hw₀ne
  obtain ⟨-, -, hzero', -, hA0', hAi'⟩ :=
    thin_module_structure hstable' hirr' hthin' hend' hdiam' ha' hx' hw₀' hw₀ne'
  obtain ⟨b, hb⟩ := exists_thinBasis hstable hirr hthin hend hdiam hw₀ hw₀ne
  obtain ⟨b', hb'⟩ := exists_thinBasis hstable' hirr' hthin' hend' hdiam' hw₀' hw₀ne'
  set σ : W ≃ₗ[ℂ] W' := b.equiv b' (Equiv.refl (Fin (d + 1))) with hσ
  obtain ⟨F, hF⟩ := LinearMap.exists_extend (W'.subtype ∘ₗ (σ : W →ₗ[ℂ] W'))
  have hFw : ∀ w : W, F (w : X → ℂ) = ((σ w : W') : X → ℂ) := fun w => LinearMap.congr_fun hF w
  have hFv : ∀ j, j ≤ d + 1 → F (thinVec G x r w₀ j) = thinVec G x r w₀' j := by
    intro j hj
    rcases Nat.lt_or_ge j (d + 1) with h | h
    · have e1 : ((b ⟨j, h⟩ : W) : X → ℂ) = thinVec G x r w₀ j := hb ⟨j, h⟩
      have e2 : ((b' ⟨j, h⟩ : W') : X → ℂ) = thinVec G x r w₀' j := hb' ⟨j, h⟩
      rw [← e1, ← e2, hFw, hσ, Module.Basis.equiv_apply, Equiv.refl_apply]
    · have hj' : j = d + 1 := by omega
      subst hj'
      rw [hzero (d + 1) (by omega), hzero' (d + 1) (by omega), map_zero]
  have hspan : Submodule.span ℂ (Set.range fun i : Fin (d + 1) => thinVec G x r w₀ (i : ℕ))
      = W :=
    thinSpan_eq_top hstable hirr hend hdiam ha hx
      (fun y => Finset.le_sup (f := fun y : X => G.dist x y) (Finset.mem_univ y)) hw₀ hw₀ne
  have hAmem : adj (𝕜 := ℂ) G ∈ commSubalgebra W F := by
    refine mem_commSubalgebra.2 ⟨fun w hw => hstable _ adj_mem_T w hw, fun w hw => ?_⟩
    rw [← hspan] at hw
    refine commute_of_span (v := fun i : Fin (d + 1) => thinVec G x r w₀ (i : ℕ))
      (fun i => ?_) w hw
    obtain ⟨i, hi⟩ := i
    show F (adj (𝕜 := ℂ) G *ᵥ thinVec G x r w₀ i)
      = adj (𝕜 := ℂ) G *ᵥ F (thinVec G x r w₀ i)
    rw [hFv i (by omega)]
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      rw [hA0, hA0', map_add, map_smul, hFv 1 (by omega), hFv 0 (by omega),
        haeq 0 (by omega)]
    · rw [hAi i (by omega) (by omega), hAi' i (by omega) (by omega), map_add, map_add,
        map_smul, map_smul, hFv (i + 1) (by omega), hFv i (by omega), hFv (i - 1) (by omega),
        haeq i (by omega), hxeq i (by omega) (by omega)]
  have hEmem : ∀ j, subconst (𝕜 := ℂ) G x j ∈ commSubalgebra W F := by
    intro j
    refine mem_commSubalgebra.2 ⟨fun w hw => hstable _ (subconst_mem_T j) w hw, fun w hw => ?_⟩
    rw [← hspan] at hw
    refine commute_of_span (v := fun i : Fin (d + 1) => thinVec G x r w₀ (i : ℕ))
      (fun i => ?_) w hw
    obtain ⟨i, hi⟩ := i
    show F (subconst (𝕜 := ℂ) G x j *ᵥ thinVec G x r w₀ i)
      = subconst (𝕜 := ℂ) G x j *ᵥ F (thinVec G x r w₀ i)
    rw [subconst_mulVec_thinVec, hFv i (by omega), subconst_mulVec_thinVec]
    split_ifs
    · exact hFv i (by omega)
    · exact map_zero F
  have hle := subconstituentAlgebra_toSubalgebra_le_of (G := G) (x := x) hAmem hEmem
  refine ⟨σ, fun M hM w h => ?_⟩
  rw [← hFw, ← hFw]
  exact (mem_commSubalgebra.1 (hle hM)).2 w w.2

/-- **Corollary 10.1** (`isomorphic`): for thin irreducible `T(x)`-modules `W`, `W'` (with
endpoints `r`, `r'` and diameters `d`, `d'`), the following are equivalent:
(i) `W ≅ W'` as `T`-modules; (ii) `r = r'` and `m_W = m_{W'}`; (iii) `r = r'`, `d = d'`,
`aᵢ(W) = aᵢ(W')` (`0 ≤ i ≤ d`) and `xᵢ(W) = xᵢ(W')` (`1 ≤ i ≤ d`; the notes write
`0 ≤ i ≤ d`, but `x₀` is not defined).  Stated as two equivalences (i) ⇔ (ii), (ii) ⇔ (iii).
The proof of (iii) ⇒ (ii) differs from the notes, which use interlacing: we go through (i),
observing that `m_W(θ)` is the scalar by which `E*_r E_θ ∈ T` acts on `E*_r W`. -/
theorem isomorphic_iff {W' : Submodule ℂ (X → ℂ)} {r' d' : ℕ}
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d)
    (hstable' : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W')
    (hirr' : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W')
    (hthin' : ThinModule (𝕜 := ℂ) G x W') (hend' : IsEndpoint (𝕜 := ℂ) G x W' r')
    (hdiam' : IsDiameter (𝕜 := ℂ) G x W' r' d') :
    (IsModuleIso (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W W' ↔
      r = r' ∧ thinMeasure G x W r = thinMeasure G x W' r') ∧
    (r = r' ∧ thinMeasure G x W r = thinMeasure G x W' r' ↔
      r = r' ∧ d = d' ∧ (∀ i, i ≤ d → thinScalarA G x W r i = thinScalarA G x W' r' i) ∧
        (∀ i, 1 ≤ i → i ≤ d → thinScalarX G x W r i = thinScalarX G x W' r' i)) := by
  -- (ii) ⇒ (iii)
  have h23 : r = r' ∧ thinMeasure G x W r = thinMeasure G x W' r' →
      r = r' ∧ d = d' ∧ (∀ i, i ≤ d → thinScalarA G x W r i = thinScalarA G x W' r' i) ∧
        (∀ i, 1 ≤ i → i ≤ d → thinScalarX G x W r i = thinScalarX G x W' r' i) := by
    rintro ⟨hr, hm⟩
    obtain ⟨hd, ha, hx, -⟩ := determined_by_measure hstable hirr hthin hend hdiam
      hstable' hirr' hthin' hend' hdiam' hm
    exact ⟨hr, hd, ha, hx⟩
  -- (iii) ⇒ (i)
  have h31 : (r = r' ∧ d = d' ∧ (∀ i, i ≤ d → thinScalarA G x W r i = thinScalarA G x W' r' i) ∧
        (∀ i, 1 ≤ i → i ≤ d → thinScalarX G x W r i = thinScalarX G x W' r' i)) →
      IsModuleIso (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W W' := by
    rintro ⟨hr, hd, ha, hx⟩
    subst hr
    subst hd
    exact isModuleIso_of_params hstable hirr hthin hend hdiam hstable' hirr' hthin' hend'
      hdiam' ha hx
  -- (i) ⇒ (ii)
  have h12 : IsModuleIso (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W W' →
      r = r' ∧ thinMeasure G x W r = thinMeasure G x W' r' := by
    intro h
    have hlev := IsModuleIso.subconstImage_ne_bot_iff hstable hstable' h
    have hr : r = r' := by
      have h1 : r' ≤ r := by
        by_contra hlt
        exact (hlev r).1 hend.1 (hend'.2 r (by omega))
      have h2 : r ≤ r' := by
        by_contra hlt
        exact (hlev r').2 hend'.1 (hend.2 r' (by omega))
      omega
    subst hr
    refine ⟨rfl, funext fun θ => ?_⟩
    have hc := h.scalar_eq hstable (subconst_mem_T r) (subconst_mul_self G x r)
      (Subalgebra.mul_mem _ (subconst_mem_T r) (spectralProj_mem_subconstituentAlgebra (θ : ℂ)))
      hend.1 (fun v hv => subconst_spectralProj_mulVec hstable hthin θ hv)
      (fun v hv => subconst_spectralProj_mulVec hstable' hthin' θ hv)
    exact_mod_cast hc
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩

/-- **Corollary 10.1** (`isomorphic`), (i) ⇒ (iii) directly as in the notes: a `T`-module
isomorphism preserves the endpoint, the diameter and the scalars `aᵢ`, `xᵢ`. -/
theorem params_eq_of_isModuleIso {W' : Submodule ℂ (X → ℂ)} {r' d' : ℕ}
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d)
    (hstable' : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W')
    (hirr' : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W')
    (hthin' : ThinModule (𝕜 := ℂ) G x W') (hend' : IsEndpoint (𝕜 := ℂ) G x W' r')
    (hdiam' : IsDiameter (𝕜 := ℂ) G x W' r' d')
    (h : IsModuleIso (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W W') :
    r = r' ∧ d = d' ∧ (∀ i, i ≤ d → thinScalarA G x W r i = thinScalarA G x W' r' i) ∧
      (∀ i, 1 ≤ i → i ≤ d → thinScalarX G x W r i = thinScalarX G x W' r' i) :=
  ((isomorphic_iff hstable hirr hthin hend hdiam hstable' hirr' hthin' hend' hdiam').2.1)
    (((isomorphic_iff hstable hirr hthin hend hdiam hstable' hirr' hthin' hend' hdiam').1.1) h)


/-! ## Theorem 5.1 (i), (iii) and the thin / dual thin property of `H(D,2)` -/

section HammingModules

/-- In `H(D,2)` there are no edges inside a subconstituent: `E*_j A E*_j = 0`. -/
theorem hamming_subconst_adj_subconst_self (D : ℕ) (x : Fin D → Bool) (j : ℕ) :
    subconst (𝕜 := ℂ) (hammingGraph D) x j * adj (𝕜 := ℂ) (hammingGraph D)
      * subconst (𝕜 := ℂ) (hammingGraph D) x j = 0 := by
  ext y z
  rw [subconst_mul_adj_mul_subconst_apply, Matrix.zero_apply]
  by_cases hyz : (hammingGraph D).Adj y z
  · rw [if_pos hyz]
    have h := HD2.hammingDist_adj (x := x) hyz
    by_cases hy : (hammingGraph D).dist x y = j
    · have hz : ¬ (hammingGraph D).dist x z = j := by
        rw [hammingGraph_dist] at hy ⊢
        omega
      rw [if_neg hz, mul_zero]
    · rw [if_neg hy, zero_mul]
  · rw [if_neg hyz]

/-- In `H(D,2)`, `E*_j A` kills `E*_j W`. -/
theorem hamming_subconst_adj_mulVec_eq_zero {D : ℕ} {x : Fin D → Bool}
    {W : Submodule ℂ ((Fin D → Bool) → ℂ)} {j : ℕ} {v : (Fin D → Bool) → ℂ}
    (hv : v ∈ subconstImage (𝕜 := ℂ) (hammingGraph D) x j W) :
    subconst (𝕜 := ℂ) (hammingGraph D) x j *ᵥ (adj (𝕜 := ℂ) (hammingGraph D) *ᵥ v) = 0 := by
  rw [← subconst_mulVec_self hv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    hamming_subconst_adj_subconst_self, Matrix.zero_mulVec]

/-- The raising map `R` acts on a vector of level `j` as `E*_{j+1} A`. -/
theorem hamming_hdR_mulVec_of_mem {D : ℕ} {x : Fin D → Bool}
    {W : Submodule ℂ ((Fin D → Bool) → ℂ)} {j : ℕ} {v : (Fin D → Bool) → ℂ}
    (hv : v ∈ subconstImage (𝕜 := ℂ) (hammingGraph D) x j W) :
    HD2.hdR D x *ᵥ v = subconst (𝕜 := ℂ) (hammingGraph D) x (j + 1)
      *ᵥ (adj (𝕜 := ℂ) (hammingGraph D) *ᵥ v) := by
  have hlev := subconst_mulVec_of_mem_subconstImage hv
  have hD : ∀ y, (hammingGraph D).dist x y ≤ D := by
    intro y
    rw [hammingGraph_dist]
    exact HD2.hammingDist_le_card x y
  rw [HD2.hdR, Matrix.sum_mulVec]
  have hterm : ∀ k ∈ Finset.range D,
      (subconst (𝕜 := ℂ) (hammingGraph D) x (k + 1) * adj (𝕜 := ℂ) (hammingGraph D)
        * subconst (𝕜 := ℂ) (hammingGraph D) x k) *ᵥ v
      = if k = j then subconst (𝕜 := ℂ) (hammingGraph D) x (j + 1)
          *ᵥ (adj (𝕜 := ℂ) (hammingGraph D) *ᵥ v) else 0 := by
    intro k _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hlev k]
    split_ifs with h
    · subst h
      rfl
    · rw [Matrix.mulVec_zero, Matrix.mulVec_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · rw [Finset.mem_range, not_lt] at hj
    rw [subconst_eq_zero_of_lt hD (by omega : D < j + 1), Matrix.zero_mulVec]

/-- The lowering map `L` acts on a vector of level `j ≥ 1` as `E*_{j-1} A`. -/
theorem hamming_hdL_mulVec_of_mem {D : ℕ} {x : Fin D → Bool}
    {W : Submodule ℂ ((Fin D → Bool) → ℂ)} {j : ℕ} {v : (Fin D → Bool) → ℂ}
    (hv : v ∈ subconstImage (𝕜 := ℂ) (hammingGraph D) x j W) (hj : 1 ≤ j) :
    HD2.hdL D x *ᵥ v = subconst (𝕜 := ℂ) (hammingGraph D) x (j - 1)
      *ᵥ (adj (𝕜 := ℂ) (hammingGraph D) *ᵥ v) := by
  have hlev := subconst_mulVec_of_mem_subconstImage hv
  have hD : ∀ y, (hammingGraph D).dist x y ≤ D := by
    intro y
    rw [hammingGraph_dist]
    exact HD2.hammingDist_le_card x y
  rw [HD2.hdL, Matrix.sum_mulVec]
  have hterm : ∀ k ∈ Finset.Icc 1 D,
      (subconst (𝕜 := ℂ) (hammingGraph D) x (k - 1) * adj (𝕜 := ℂ) (hammingGraph D)
        * subconst (𝕜 := ℂ) (hammingGraph D) x k) *ᵥ v
      = if k = j then subconst (𝕜 := ℂ) (hammingGraph D) x (j - 1)
          *ᵥ (adj (𝕜 := ℂ) (hammingGraph D) *ᵥ v) else 0 := by
    intro k _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hlev k]
    split_ifs with h
    · subst h
      rfl
    · rw [Matrix.mulVec_zero, Matrix.mulVec_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hj'
  · rfl
  · rw [Finset.mem_Icc] at hj'
    have hv0 : v = 0 := by
      rw [← subconst_mulVec_self hv, subconst_eq_zero_of_lt hD (by omega : D < j),
        Matrix.zero_mulVec]
    rw [hv0, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- The lowering map `L` kills level `0`. -/
theorem hamming_hdL_mulVec_of_mem_zero {D : ℕ} {x : Fin D → Bool}
    {W : Submodule ℂ ((Fin D → Bool) → ℂ)} {v : (Fin D → Bool) → ℂ}
    (hv : v ∈ subconstImage (𝕜 := ℂ) (hammingGraph D) x 0 W) :
    HD2.hdL D x *ᵥ v = 0 := by
  have hlev := subconst_mulVec_of_mem_subconstImage hv
  rw [HD2.hdL, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero (fun k hk => ?_)
  have hk1 : k ≠ 0 := by
    have := (Finset.mem_Icc.1 hk).1
    omega
  rw [← Matrix.mulVec_mulVec, hlev k, if_neg hk1, Matrix.mulVec_zero]

/-- `A* = ∑ (D - 2i) E*_i` acts on level `j` as the scalar `D - 2j`. -/
theorem hamming_hdAst_mulVec_of_mem {D : ℕ} {x : Fin D → Bool}
    {W : Submodule ℂ ((Fin D → Bool) → ℂ)} {j : ℕ} {v : (Fin D → Bool) → ℂ}
    (hv : v ∈ subconstImage (𝕜 := ℂ) (hammingGraph D) x j W) :
    HD2.hdAst D x *ᵥ v = ((D : ℂ) - 2 * (j : ℂ)) • v := by
  funext u
  rw [HD2.hdAst_mulVec, Pi.smul_apply, smul_eq_mul]
  have hu := congrFun (subconst_mulVec_self hv) u
  rw [HD2.subconst_mulVec_apply, hammingGraph_dist] at hu
  by_cases h : hammingDist x u = j
  · rw [h]
  · rw [if_neg h, zero_mul] at hu
    rw [← hu, mul_zero, mul_zero]

/-- `H(D,2)` modules: the scalars `aᵢ(W)` vanish (no edges inside a subconstituent). -/
theorem hamming_hasThinA_zero {D : ℕ} {x : Fin D → Bool}
    {W : Submodule ℂ ((Fin D → Bool) → ℂ)} (r : ℕ) :
    HasThinA (hammingGraph D) x W r (fun _ => 0) := by
  intro i v hv
  show _ = (0 : ℂ) • v
  rw [hamming_subconst_adj_mulVec_eq_zero hv, zero_smul]

/-- For an irreducible `T(x)`-module `W` of `H(D,2)` with endpoint `r` and diameter `d`, the
scalars of Definition 9.1 are `aᵢ(W) = 0` (`0 ≤ i ≤ d`) and `xᵢ(W) = i (d - i + 1)`
(`1 ≤ i ≤ d + 1`).  (This is the content of the matrix in Theorem 5.1 (i), in the
normalization `wᵢ = E*_{r+i} A^i w₀` of Lemma 9.1; the proof uses `LR - RL = A*` as in the
notes.) -/
theorem hamming_thinScalars {D : ℕ} {x : Fin D → Bool}
    {W : Submodule ℂ ((Fin D → Bool) → ℂ)} {r d : ℕ}
    (hW : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph D) x).toSubalgebra W)
    (hend : IsEndpoint (hammingGraph D) x W r) (hdiam : IsDiameter (hammingGraph D) x W r d) :
    (∀ i, i ≤ d → thinScalarA (hammingGraph D) x W r i = 0) ∧
    (∀ i, 1 ≤ i → i ≤ d + 1 →
      thinScalarX (hammingGraph D) x W r i = (i : ℂ) * ((d : ℂ) - (i : ℂ) + 1)) := by
  have hstable := hW.1
  have hthin := (hd2_modules D x hstable hW hend hdiam).2
  have hdD := hd2_modules_diam D x hW hend hdiam
  have ha0 := hamming_hasThinA_zero (W := W) (x := x) r
  have hx : HasThinX (hammingGraph D) x W r (thinScalarX (hammingGraph D) x W r) :=
    hasThinX_thinScalarX hstable hthin
  refine ⟨fun i hi => (thinScalarA_unique hstable hthin hdiam ha0 hi).symm, ?_⟩
  obtain ⟨w₀, hw₀, hw₀ne⟩ := (Submodule.ne_bot_iff _).1 hend.1
  obtain ⟨hne, hmem, -, -, hA0, hAi⟩ :=
    thin_module_structure hstable hW hthin hend hdiam ha0 hx hw₀ hw₀ne
  -- `R wᵢ = w_{i+1}`
  have hR : ∀ i, i ≤ d → HD2.hdR D x *ᵥ thinVec (hammingGraph D) x r w₀ i
      = thinVec (hammingGraph D) x r w₀ (i + 1) := by
    intro i hi
    rw [hamming_hdR_mulVec_of_mem (hmem i)]
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      rw [hA0, Matrix.mulVec_add, Matrix.mulVec_smul, subconst_mulVec_thinVec,
        subconst_mulVec_thinVec, if_pos (by omega), if_neg (by omega), smul_zero, add_zero]
    · rw [hAi i hpos hi, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul, subconst_mulVec_thinVec, subconst_mulVec_thinVec,
        subconst_mulVec_thinVec, if_pos (by omega), if_neg (by omega), if_neg (by omega),
        smul_zero, smul_zero, add_zero, add_zero]
  -- `L wᵢ = xᵢ w_{i-1}` for `1 ≤ i ≤ d`, and `L w₀ = 0`
  have hL : ∀ i, 1 ≤ i → i ≤ d → HD2.hdL D x *ᵥ thinVec (hammingGraph D) x r w₀ i
      = thinScalarX (hammingGraph D) x W r i • thinVec (hammingGraph D) x r w₀ (i - 1) := by
    intro i hi1 hi
    rw [hamming_hdL_mulVec_of_mem (hmem i) (by omega), hAi i hi1 hi, Matrix.mulVec_add,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, subconst_mulVec_thinVec,
      subconst_mulVec_thinVec, subconst_mulVec_thinVec, if_neg (by omega), if_neg (by omega),
      if_pos (by omega), smul_zero, zero_add, zero_add]
  have hL0 : HD2.hdL D x *ᵥ thinVec (hammingGraph D) x r w₀ 0 = 0 := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · have h0 : thinVec (hammingGraph D) x r w₀ 0
          ∈ subconstImage (𝕜 := ℂ) (hammingGraph D) x 0 W := by
        simpa [hr] using hmem 0
      exact hamming_hdL_mulVec_of_mem_zero h0
    · rw [hamming_hdL_mulVec_of_mem (hmem 0) (by omega)]
      have hm : subconst (𝕜 := ℂ) (hammingGraph D) x (r + 0 - 1)
          *ᵥ (adj (𝕜 := ℂ) (hammingGraph D) *ᵥ thinVec (hammingGraph D) x r w₀ 0)
          ∈ subconstImage (𝕜 := ℂ) (hammingGraph D) x (r + 0 - 1) W :=
        mem_matImage.2 ⟨_, hstable _ (adj_mem_subconstituentAlgebra _ x) _
          (mem_of_mem_subconstImage hstable (hmem 0)), rfl⟩
      rw [hend.2 (r + 0 - 1) (by omega)] at hm
      exact (Submodule.mem_bot ℂ).1 hm
  have hdD' : (D : ℂ) = (d : ℂ) + 2 * (r : ℂ) := by exact_mod_cast hdD.symm
  -- the commutation relation `LR - RL = A*` on `wᵢ`, `i < d`
  have hrel : ∀ i, i < d → thinScalarX (hammingGraph D) x W r (i + 1)
      = (if i = 0 then 0 else thinScalarX (hammingGraph D) x W r i)
        + ((d : ℂ) - 2 * (i : ℂ)) := by
    intro i hi
    have h := HD2.hdLR_sub_hdRL D x (thinVec (hammingGraph D) x r w₀ i)
    rw [hR i hi.le, hL (i + 1) (by omega) (by omega), Nat.add_sub_cancel,
      hamming_hdAst_mulVec_of_mem (hmem i)] at h
    have hRL : HD2.hdR D x *ᵥ (HD2.hdL D x *ᵥ thinVec (hammingGraph D) x r w₀ i)
        = (if i = 0 then 0 else thinScalarX (hammingGraph D) x W r i)
          • thinVec (hammingGraph D) x r w₀ i := by
      split_ifs with h0
      · subst h0
        rw [hL0, Matrix.mulVec_zero, zero_smul]
      · rw [hL i (by omega) hi.le, Matrix.mulVec_smul, hR (i - 1) (by omega),
          Nat.sub_add_cancel (by omega)]
    rw [hRL, ← sub_smul] at h
    have h2 := smul_cancel_of_ne_zero (hne i hi.le) h
    rw [hdD'] at h2
    push_cast at h2
    linear_combination h2
  -- solve the recursion
  have hsol : ∀ i, i < d → thinScalarX (hammingGraph D) x W r (i + 1)
      = ((i : ℂ) + 1) * ((d : ℂ) - (i : ℂ)) := by
    intro i
    induction i with
    | zero =>
      intro hd
      rw [hrel 0 hd, if_pos rfl]
      push_cast
      ring
    | succ k ih =>
      intro hk
      rw [hrel (k + 1) hk, if_neg (by omega), ih (by omega)]
      push_cast
      ring
  intro i hi1 hi
  rcases Nat.lt_or_ge i (d + 1) with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [hsol k (by omega)]
    push_cast
    ring
  · have hid : i = d + 1 := by omega
    subst hid
    rw [thinScalarX_last hstable hthin hdiam]
    push_cast
    ring

/-- **Theorem 5.1** (`hd2-modules`), (i): for `Γ = H(D,2)` and an irreducible `T(x)`-module
`W` with endpoint `r` and diameter `d`, `W` has a basis `u₀, …, u_d` with `uᵢ ∈ E*_{r+i}W`
with respect to which `A` has the tridiagonal matrix of the notes:
`A u₀ = u₁` and `A uᵢ = (i + 1) u_{i+1} + (d - i + 1) u_{i-1}` for `1 ≤ i ≤ d`
(with `u_{d+1} = 0`).  Explicitly `uᵢ = wᵢ / i!` with `wᵢ = E*_{r+i} A^i w₀`, `w₀ ≠ 0` in
`E*_r W`.  (The vectors are given as a function `u : ℕ → V` with `u i = 0` for `i > d`,
together with a basis of `W` indexed by `Fin (d + 1)` whose `i`-th vector is `u i`.) -/
theorem hd2_modules_basis {D : ℕ} {x : Fin D → Bool}
    {W : Submodule ℂ ((Fin D → Bool) → ℂ)} {r d : ℕ}
    (hW : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph D) x).toSubalgebra W)
    (hend : IsEndpoint (hammingGraph D) x W r) (hdiam : IsDiameter (hammingGraph D) x W r d) :
    ∃ u : ℕ → (Fin D → Bool) → ℂ,
      (∃ b : Module.Basis (Fin (d + 1)) ℂ W, ∀ i, (b i : (Fin D → Bool) → ℂ) = u i) ∧
      (∀ i, u i ∈ subconstImage (𝕜 := ℂ) (hammingGraph D) x (r + i) W) ∧
      (∀ i, d < i → u i = 0) ∧
      adj (𝕜 := ℂ) (hammingGraph D) *ᵥ u 0 = u 1 ∧
      ∀ i, 1 ≤ i → i ≤ d → adj (𝕜 := ℂ) (hammingGraph D) *ᵥ u i
        = ((i : ℂ) + 1) • u (i + 1) + ((d : ℂ) - (i : ℂ) + 1) • u (i - 1) := by
  have hstable := hW.1
  have hthin := (hd2_modules D x hstable hW hend hdiam).2
  obtain ⟨-, hxval⟩ := hamming_thinScalars hW hend hdiam
  have ha0 := hamming_hasThinA_zero (W := W) (x := x) r
  have hx := hasThinX_thinScalarX (r := r) hstable hthin
  obtain ⟨w₀, hw₀, hw₀ne⟩ := (Submodule.ne_bot_iff _).1 hend.1
  obtain ⟨-, hmem, hzero, -, hA0, hAi⟩ :=
    thin_module_structure hstable hW hthin hend hdiam ha0 hx hw₀ hw₀ne
  obtain ⟨b, hb⟩ := exists_thinBasis hstable hW hthin hend hdiam hw₀ hw₀ne
  have hfac : ∀ i : ℕ, ((i.factorial : ℕ) : ℂ) ≠ 0 := fun i => by
    exact_mod_cast (Nat.factorial_ne_zero i)
  refine ⟨fun i => (((i.factorial : ℕ) : ℂ))⁻¹ • thinVec (hammingGraph D) x r w₀ i,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨b.unitsSMul (fun i => Units.mk0 ((((i : ℕ).factorial : ℕ) : ℂ))⁻¹
      (inv_ne_zero (hfac i))), fun i => ?_⟩
    rw [Module.Basis.unitsSMul_apply, Units.smul_def, Submodule.coe_smul, hb, Units.val_mk0]
  · intro i
    beta_reduce
    exact Submodule.smul_mem _ _ (hmem i)
  · intro i hi
    beta_reduce
    rw [hzero i hi, smul_zero]
  · beta_reduce
    rw [Matrix.mulVec_smul, hA0]
    simp
  · intro i hi1 hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    beta_reduce
    rw [Matrix.mulVec_smul, hAi (k + 1) hi1 hi, hxval (k + 1) hi1 (by omega),
      Nat.add_sub_cancel]
    simp only [zero_smul, add_zero, smul_add, smul_smul]
    have h1 := hfac k
    have h2 := hfac (k + 1)
    have h3 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h4 : (k : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
    congr 1
    · congr 1
      rw [Nat.factorial_succ (k + 1)]
      push_cast
      field_simp
    · congr 1
      rw [Nat.factorial_succ k]
      push_cast
      field_simp

/-- **Theorem 5.1** (`hd2-modules`), (iii): for `Γ = H(D,2)`, irreducible `T(x)`-modules `W`
and `W'` with endpoints `r` and `r'` are isomorphic iff `r = r'`.  (The diameters are
determined by the endpoints via `d + 2r = D`, so they need not be assumed equal.) -/
theorem hd2_modules_isomorphic_iff {D : ℕ} {x : Fin D → Bool}
    {W W' : Submodule ℂ ((Fin D → Bool) → ℂ)} {r d r' d' : ℕ}
    (hW : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph D) x).toSubalgebra W)
    (hend : IsEndpoint (hammingGraph D) x W r) (hdiam : IsDiameter (hammingGraph D) x W r d)
    (hW' : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph D) x).toSubalgebra W')
    (hend' : IsEndpoint (hammingGraph D) x W' r')
    (hdiam' : IsDiameter (hammingGraph D) x W' r' d') :
    IsModuleIso (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph D) x).toSubalgebra W W'
      ↔ r = r' := by
  have hstable := hW.1
  have hstable' := hW'.1
  have hthin := (hd2_modules D x hstable hW hend hdiam).2
  have hthin' := (hd2_modules D x hstable' hW' hend' hdiam').2
  have hiff := (isomorphic_iff hstable hW hthin hend hdiam hstable' hW' hthin' hend' hdiam')
  rw [hiff.1, hiff.2]
  constructor
  · exact fun h => h.1
  · intro hr
    subst hr
    have hd : d = d' := by
      have h1 := hd2_modules_diam D x hW hend hdiam
      have h2 := hd2_modules_diam D x hW' hend' hdiam'
      omega
    subst hd
    obtain ⟨ha, hxv⟩ := hamming_thinScalars hW hend hdiam
    obtain ⟨ha', hxv'⟩ := hamming_thinScalars hW' hend' hdiam'
    exact ⟨rfl, rfl, fun i hi => by rw [ha i hi, ha' i hi],
      fun i hi1 hi => by rw [hxv i hi1 (by omega), hxv' i hi1 (by omega)]⟩

/-- The observation after Definition 6.1: `H(D,2)` is thin with respect to every vertex. -/
theorem hamming_isThinAt (D : ℕ) (x : Fin D → Bool) : IsThinAt (hammingGraph D) x := by
  intro W hstable hirr
  obtain ⟨r, hend⟩ := exists_isEndpoint_of_irreducible hirr
  obtain ⟨d, hdiam⟩ := exists_isDiameter_of_irreducible hstable hirr hend
  exact (hd2_modules D x hstable hirr hend hdiam).2

/-- The observation after Definition 6.1: `H(D,2)` is dual thin with respect to every
vertex. -/
theorem hamming_isDualThinAt (D : ℕ) (x : Fin D → Bool) : IsDualThinAt (hammingGraph D) x :=
  isDualThinAt_of_isThinAt (hamming_isThinAt D x)

end HammingModules


/-! ## Theorem 5.1 (iv): multiplicities of the irreducible modules of `H(D,2)` -/

section HammingMultiplicity

open scoped ComplexOrder in
/-- The dimension of a sum of pairwise orthogonal subspaces of `V = ℂ^X` is the sum of their
dimensions. -/
theorem finrank_biSup_of_orthogonal {ι : Type*} (P : ι → Submodule ℂ (X → ℂ))
    (horth : ∀ i j, i ≠ j → ∀ u ∈ P i, ∀ v ∈ P j, star u ⬝ᵥ v = 0) (s : Finset ι) :
    Module.finrank ℂ ↥(⨆ i ∈ s, P i) = ∑ i ∈ s, Module.finrank ℂ ↥(P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.iSup_insert, Finset.sum_insert hj, ← ih]
    have hinf : P j ⊓ (⨆ i ∈ s, P i) = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_inf] at hv
      obtain ⟨hvj, hvs⟩ := hv
      let K : Submodule ℂ (X → ℂ) :=
        { carrier := {w | star v ⬝ᵥ w = 0}
          add_mem' := fun {a b} ha hb => by
            simp only [Set.mem_setOf_eq] at ha hb ⊢
            rw [dotProduct_add, ha, hb, add_zero]
          zero_mem' := by
            simp only [Set.mem_setOf_eq]
            exact dotProduct_zero _
          smul_mem' := fun c w hw => by
            simp only [Set.mem_setOf_eq] at hw ⊢
            rw [dotProduct_smul, hw, smul_zero] }
      have hle : (⨆ i ∈ s, P i) ≤ K := by
        refine iSup₂_le fun i hi => ?_
        intro w hw
        exact horth j i (fun h => hj (by rw [h]; exact hi)) v hvj w hw
      have hvv : star v ⬝ᵥ v = 0 := hle hvs
      rw [Submodule.mem_bot]
      exact dotProduct_star_self_eq_zero.1 hvv
    have h := Submodule.finrank_sup_add_finrank_inf_eq (P j) (⨆ i ∈ s, P i)
    rw [hinf, finrank_bot, add_zero] at h
    exact h

/-- `dim E*ᵣV = |Γ_r(x)|`: the image of the standard module under `E*ᵣ` has dimension the
number of vertices at distance `r` from `x`. -/
theorem finrank_subconstImage_top (G : SimpleGraph X) (x : X) (r : ℕ) :
    Module.finrank ℂ ↥(subconstImage (𝕜 := ℂ) G x r ⊤) =
      Fintype.card {y // G.dist x y = r} := by
  have h1 : subconstImage (𝕜 := ℂ) G x r ⊤ =
      LinearMap.range (subconst (𝕜 := ℂ) G x r).mulVecLin := by
    rw [subconstImage, matImage, Submodule.map_top]
  rw [h1]
  have h2 := Matrix.rank_diagonal (R := ℂ) (fun y => if G.dist x y = r then (1 : ℂ) else 0)
  rw [Matrix.rank] at h2
  rw [show subconst (𝕜 := ℂ) G x r =
      diagonal (fun y => if G.dist x y = r then (1 : ℂ) else 0) from rfl, h2]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun y => by
    by_cases h : G.dist x y = r <;> simp [h])

/-- `|Γ_r(x)| = C(D, r)` in `H(D,2)`. -/
theorem card_hammingSphere (D : ℕ) (x : Fin D → Bool) (r : ℕ) :
    Fintype.card {u : Fin D → Bool // (hammingGraph D).dist x u = r} = D.choose r := by
  rw [Fintype.card_subtype,
    show D.choose r = (Finset.powersetCard r (Finset.univ : Finset (Fin D))).card by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
  have key : ∀ a b c : Bool, ((a ≠ b) ↔ (a ≠ c)) → b = c := by decide
  refine Finset.card_bij (fun u _ => Finset.univ.filter fun i => x i ≠ u i) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter, hammingGraph_dist] at hu
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [← hu.2, Terwilliger.hammingDist]
  · intro u _ v _ huv
    funext i
    have := Finset.ext_iff.1 huv i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact key _ _ _ this
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    have hfil : (Finset.univ.filter fun i =>
        x i ≠ if i ∈ t then !x i else x i) = t := by
      ext i
      by_cases hi : i ∈ t <;>
        rcases Bool.eq_false_or_eq_true (x i) with h | h <;> simp [hi, h]
    refine ⟨fun j => if j ∈ t then !x j else x j, ?_, hfil⟩
    rw [Finset.mem_filter, hammingGraph_dist, Terwilliger.hammingDist]
    exact ⟨Finset.mem_univ _, by rw [hfil, ht.2]⟩

/-- The dimension of `E*ᵣW` for an irreducible `T`-module `W` of `H(D,2)` with endpoint `e`
and diameter `d`. -/
theorem hamming_finrank_subconstImage {D : ℕ} {x : Fin D → Bool}
    {U : Submodule ℂ ((Fin D → Bool) → ℂ)}
    (hstab : IsStable (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph D) x).toSubalgebra U)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph D) x).toSubalgebra U)
    {e d : ℕ} (hdiam : IsDiameter (hammingGraph D) x U e d) (r : ℕ) :
    Module.finrank ℂ ↥(subconstImage (𝕜 := ℂ) (hammingGraph D) x r U) =
      if e ≤ r ∧ r ≤ e + d then 1 else 0 := by
  have hthin := hamming_isThinAt D x U hstab hirr
  split_ifs with h
  · have hne := hdiam.1 r h.1 h.2
    have hle := hthin r
    have hpos : 0 < Module.finrank ℂ ↥(subconstImage (𝕜 := ℂ) (hammingGraph D) x r U) :=
      Nat.pos_of_ne_zero (fun h0 => hne (Submodule.finrank_eq_zero.1 h0))
    omega
  · have hbot : subconstImage (𝕜 := ℂ) (hammingGraph D) x r U = ⊥ := by
      by_contra hne
      exact h (hdiam.2 r hne)
    rw [hbot, finrank_bot]

/-- Counting step of **Theorem 5.1** (`hd2-modules`) (iv): in an orthogonal decomposition of
`V` into irreducible `T`-modules, for `2r ≤ D` the number of summands with endpoint `≤ r` is
`dim E*ᵣV = C(D, r)`. -/
theorem hd2_modules_multiplicity_aux (D : ℕ) (x : Fin D → Bool) {ι : Type*} [Fintype ι]
    (U : ι → Submodule ℂ ((Fin D → Bool) → ℂ))
    (hstab : ∀ i,
      IsStable (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph D) x).toSubalgebra (U i))
    (hirr : ∀ i,
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph D) x).toSubalgebra (U i))
    (horth : ∀ i j, i ≠ j → ∀ u ∈ U i, ∀ v ∈ U j, star u ⬝ᵥ v = 0)
    (htop : (⊤ : Submodule ℂ ((Fin D → Bool) → ℂ)) = ⨆ i, U i)
    (ep : ι → ℕ) (hep : ∀ i, IsEndpoint (hammingGraph D) x (U i) (ep i)) {r : ℕ}
    (hr : 2 * r ≤ D) :
    (Finset.univ.filter fun i => ep i ≤ r).card = D.choose r := by
  have h1 : Module.finrank ℂ ↥(subconstImage (𝕜 := ℂ) (hammingGraph D) x r ⊤) =
      D.choose r := by
    rw [finrank_subconstImage_top, card_hammingSphere]
  have h2 : subconstImage (𝕜 := ℂ) (hammingGraph D) x r ⊤ =
      ⨆ i ∈ (Finset.univ : Finset ι), subconstImage (𝕜 := ℂ) (hammingGraph D) x r (U i) := by
    rw [htop, subconstImage, matImage, Submodule.map_iSup]
    simp only [Finset.mem_univ, iSup_true]
    rfl
  have horth' : ∀ i j, i ≠ j →
      ∀ u ∈ subconstImage (𝕜 := ℂ) (hammingGraph D) x r (U i),
      ∀ v ∈ subconstImage (𝕜 := ℂ) (hammingGraph D) x r (U j), star u ⬝ᵥ v = 0 :=
    fun i j hij u hu v hv => horth i j hij u (mem_of_mem_subconstImage (hstab i) hu) v
      (mem_of_mem_subconstImage (hstab j) hv)
  rw [h2, finrank_biSup_of_orthogonal _ horth'] at h1
  rw [← h1, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨d, hdiam⟩ := exists_isDiameter_of_irreducible (hstab i) (hirr i) (hep i)
  have hdD := hd2_modules_diam D x (hirr i) (hep i) hdiam
  rw [hamming_finrank_subconstImage (hstab i) (hirr i) hdiam r]
  by_cases h : ep i ≤ r
  · rw [if_pos h, if_pos ⟨h, by omega⟩]
  · rw [if_neg h, if_neg (fun h' => h h'.1)]

/-- **Theorem 5.1** (`hd2-modules`) (iv).  Let `V = ⊕ᵢ Uᵢ` be an orthogonal decomposition of
the standard module of `H(D,2)` into irreducible `T(x)`-modules (one exists by
`exists_orthogonal_irreducible_decomposition_subconstituent_top`).  For `0 ≤ r ≤ D/2`, the
number of summands with endpoint `r` (the multiplicity of the irreducible module with
endpoint `r`, cf. Theorem 5.1 (iii)) is `1` if `r = 0` and `C(D, r) - C(D, r-1)` if `r ≥ 1`.

Differences: the multiplicity is counted in a given orthogonal decomposition (the notes do
the same, citing the independence of the decomposition). -/
theorem hd2_modules_multiplicity (D : ℕ) (x : Fin D → Bool) {ι : Type*} [Fintype ι]
    (U : ι → Submodule ℂ ((Fin D → Bool) → ℂ))
    (hstab : ∀ i,
      IsStable (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph D) x).toSubalgebra (U i))
    (hirr : ∀ i,
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph D) x).toSubalgebra (U i))
    (horth : ∀ i j, i ≠ j → ∀ u ∈ U i, ∀ v ∈ U j, star u ⬝ᵥ v = 0)
    (htop : (⊤ : Submodule ℂ ((Fin D → Bool) → ℂ)) = ⨆ i, U i) {r : ℕ} (hr : 2 * r ≤ D) :
    (Finset.univ.filter fun i => IsEndpoint (hammingGraph D) x (U i) r).card =
      if r = 0 then 1 else D.choose r - D.choose (r - 1) := by
  choose ep hep using fun i => exists_isEndpoint_of_irreducible (hirr i)
  have huniq : ∀ i s, IsEndpoint (hammingGraph D) x (U i) s ↔ ep i = s := by
    intro i s
    constructor
    · intro hs
      rcases lt_trichotomy (ep i) s with h | h | h
      · exact absurd (hs.2 _ h) (hep i).1
      · exact h
      · exact absurd ((hep i).2 _ h) hs.1
    · rintro rfl
      exact hep i
  have hcount : (Finset.univ.filter fun i => IsEndpoint (hammingGraph D) x (U i) r) =
      Finset.univ.filter fun i => ep i = r := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, huniq]
  rw [hcount]
  have hle := hd2_modules_multiplicity_aux D x U hstab hirr horth htop ep hep hr
  split_ifs with h0
  · subst h0
    rw [Nat.choose_zero_right] at hle
    rw [show (Finset.univ.filter fun i => ep i = 0) = Finset.univ.filter fun i => ep i ≤ 0 by
      ext i
      simp]
    exact hle
  · have hle' := hd2_modules_multiplicity_aux D x U hstab hirr horth htop ep hep
      (r := r - 1) (by omega)
    have hsplit : (Finset.univ.filter fun i => ep i ≤ r) =
        (Finset.univ.filter fun i => ep i = r) ∪ Finset.univ.filter fun i => ep i ≤ r - 1 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.univ.filter fun i => ep i = r)
        (Finset.univ.filter fun i => ep i ≤ r - 1) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hle'] at hle
    omega

end HammingMultiplicity

/-! ## Theorem 6.1 (i): the dual basis of an irreducible module of `H(D,2)` -/

section HammingDualBasis

open HD2

variable {D : ℕ}

/-- The Fourier (character) matrix of `H(D,2)` based at `x`:
`F u w = (-1)^{|{k : u_k ≠ x_k, w_k ≠ x_k}|}`. -/
def hdFourier (D : ℕ) (x : Fin D → Bool) : Matrix (Fin D → Bool) (Fin D → Bool) ℂ :=
  fun u w => ∏ k, hdSign (xor (u k) (x k) && xor (w k) (x k))

/-- Helper for **Theorem 6.1** (`hd2-modules2`) (i): `F² = 2^D I`. -/
theorem hdFourier_mul_self (x : Fin D → Bool) :
    hdFourier D x * hdFourier D x = (2 : ℂ) ^ D • (1 : Matrix (Fin D → Bool) (Fin D → Bool) ℂ) := by
  ext u w
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [hdFourier, ← Finset.prod_mul_distrib]
  have h := Fintype.prod_sum (fun k (b : Bool) =>
    hdSign (xor (u k) (x k) && xor b (x k)) * hdSign (xor b (x k) && xor (w k) (x k)))
  rw [← h]
  have hf : ∀ k, ∑ b : Bool, hdSign (xor (u k) (x k) && xor b (x k)) *
      hdSign (xor b (x k) && xor (w k) (x k)) = if u k = w k then 2 else 0 := by
    intro k
    rw [Fintype.sum_bool]
    generalize u k = a
    generalize w k = c
    generalize x k = e
    cases a <;> cases c <;> cases e <;> norm_num [hdSign]
  simp only [hf]
  split_ifs with huw
  · subst huw
    simp
  · obtain ⟨i, hi⟩ : ∃ i, u i ≠ w i := by
      by_contra hcon; push_neg at hcon; exact huw (funext hcon)
    rw [mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Helper for **Theorem 6.1** (`hd2-modules2`) (i): flipping coordinate `k` of the row
index multiplies `F u w` by `-1` iff `w_k ≠ x_k`. -/
theorem hdFourier_flipAt (x u w : Fin D → Bool) (k : Fin D) :
    hdFourier D x (flipAt u k) w = (if w k ≠ x k then -1 else 1) * hdFourier D x u w := by
  unfold hdFourier
  rw [← Finset.mul_prod_erase Finset.univ
      (fun i => hdSign (xor (flipAt u k i) (x i) && xor (w i) (x i))) (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ
      (fun i => hdSign (xor (u i) (x i) && xor (w i) (x i))) (Finset.mem_univ k)]
  have h2 : ∏ i ∈ Finset.univ.erase k, hdSign (xor (flipAt u k i) (x i) && xor (w i) (x i))
      = ∏ i ∈ Finset.univ.erase k, hdSign (xor (u i) (x i) && xor (w i) (x i)) :=
    Finset.prod_congr rfl fun i hi => by rw [flipAt_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h2, flipAt_same, ← mul_assoc]
  congr 1
  generalize u k = a
  generalize w k = c
  generalize x k = e
  cases a <;> cases c <;> cases e <;> norm_num [hdSign]

/-- Helper for **Theorem 6.1** (`hd2-modules2`) (i): `A* = diag(D - 2∂(x,y))`. -/
theorem hdAst_eq_diagonal (x : Fin D → Bool) :
    HD2.hdAst D x = diagonal fun w => (D : ℂ) - 2 * (Terwilliger.hammingDist x w : ℂ) := by
  ext u w
  simp only [HD2.hdAst, Matrix.sum_apply, Matrix.smul_apply, subconst_apply, diagonal_apply,
    hammingGraph_dist, smul_eq_mul]
  by_cases huw : u = w
  · subst huw
    simp only [if_true, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le (hammingDist_le_card x u)))]
  · simp [huw]

/-- Helper for **Theorem 6.1** (`hd2-modules2`) (i): `A F = F A*`. -/
theorem adj_mul_hdFourier (x : Fin D → Bool) :
    adj (𝕜 := ℂ) (hammingGraph D) * hdFourier D x = hdFourier D x * HD2.hdAst D x := by
  ext u w
  rw [hdAst_eq_diagonal, Matrix.mul_diagonal]
  have h1 : (adj (𝕜 := ℂ) (hammingGraph D) * hdFourier D x) u w
      = (adj (𝕜 := ℂ) (hammingGraph D) *ᵥ fun v => hdFourier D x v w) u := rfl
  rw [h1, HD2.adj_mulVec]
  simp only [hdFourier_flipAt]
  rw [← Finset.sum_mul, mul_comm]
  congr 1
  have h2 : ∀ k : Fin D, (if w k ≠ x k then (-1 : ℂ) else 1)
      = if k ∈ Finset.univ.filter (fun i => x i ≠ w i) then -1 else 1 := by
    intro k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]
  rw [Finset.sum_congr rfl fun k _ => h2 k, sum_sign_eq, Terwilliger.hammingDist]

/-- If `E F = F E'` and `F² = c`, `c ≠ 0`, then `E' F = F E`. -/
theorem mul_swap_of_sq {n : Type*} [Fintype n] [DecidableEq n] {F E E' : Matrix n n ℂ} {c : ℂ}
    (hc : c ≠ 0) (hFF : F * F = c • (1 : Matrix n n ℂ)) (h : E * F = F * E') :
    E' * F = F * E := by
  have h1 : c • (E' * F) = c • (F * E) := by
    calc c • (E' * F) = (c • (1 : Matrix n n ℂ)) * E' * F := by
          rw [smul_mul_assoc, one_mul, smul_mul_assoc]
      _ = F * (F * E') * F := by rw [← hFF, Matrix.mul_assoc F F E']
      _ = F * E * (F * F) := by rw [← h]; simp only [Matrix.mul_assoc]
      _ = c • (F * E) := by rw [hFF, mul_smul_comm, Matrix.mul_one]
  exact smul_right_injective _ hc h1

/-- Helper for **Theorem 6.1** (`hd2-modules2`) (i): if `A F = F B` then `p(A) F = F p(B)`. -/
theorem aeval_mul_of_mul_eq {n : Type*} [Fintype n] [DecidableEq n] {A B F : Matrix n n ℂ}
    (h : A * F = F * B) (p : Polynomial ℂ) :
    Polynomial.aeval A p * F = F * Polynomial.aeval B p := by
  have hpow : ∀ m : ℕ, A ^ m * F = F * B ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  | monomial m a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Matrix.mul_assoc, hpow,
      ← Matrix.mul_assoc, Algebra.commutes, Matrix.mul_assoc]

/-- Helper for **Theorem 6.1** (`hd2-modules2`) (i): `p(diag d) = diag(p ∘ d)`. -/
theorem aeval_diagonal' {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ) (p : Polynomial ℂ) :
    Polynomial.aeval (diagonal d) p = diagonal fun i => p.eval (d i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, diagonal_add]
    congr 1
    funext i
    simp
  | monomial m a =>
    rw [Polynomial.aeval_monomial, Matrix.algebraMap_eq_diagonal, diagonal_pow,
      diagonal_mul_diagonal]
    congr 1
    funext i
    simp [Polynomial.eval_monomial]

/-- Helper for **Theorem 6.1** (`hd2-modules2`) (i): `D - 2j` is an eigenvalue for `j ≤ D`. -/
theorem hd_mem_eigFinset (j : ℕ) (hj : j ≤ D) :
    (D : ℂ) - 2 * (j : ℂ) ∈ eigFinset (adj (𝕜 := ℂ) (hammingGraph D)) := by
  rw [← isEigenvalue_iff_mem_eigFinset', hd_isEigenvalue_iff]
  exact ⟨j, hj, rfl⟩

/-- The Fourier matrix intertwines `E_{θ_j}` and `E*_j`: `E_j F = F E*_j`. -/
theorem spectralProj_mul_hdFourier (x : Fin D → Bool) (j : ℕ) (hj : j ≤ D) :
    spectralProj (adj (𝕜 := ℂ) (hammingGraph D)) ((D : ℂ) - 2 * (j : ℂ)) * hdFourier D x
      = hdFourier D x * subconst (𝕜 := ℂ) (hammingGraph D) x j := by
  rw [spectralProj, aeval_mul_of_mul_eq (adj_mul_hdFourier x), hdAst_eq_diagonal,
    aeval_diagonal']
  congr 1
  rw [show subconst (𝕜 := ℂ) (hammingGraph D) x j
      = diagonal (fun y => if (hammingGraph D).dist x y = j then (1 : ℂ) else 0) from rfl]
  congr 1
  funext w
  rw [hammingGraph_dist]
  have hw := hd_mem_eigFinset (D := D) (Terwilliger.hammingDist x w) (hammingDist_le_card x w)
  by_cases h : Terwilliger.hammingDist x w = j
  · rw [if_pos h, h]
    exact lagrangePoly_eval_self _ (hd_mem_eigFinset j hj)
  · rw [if_neg h]
    refine lagrangePoly_eval_of_ne hw fun h' => h ?_
    have : ((Terwilliger.hammingDist x w : ℕ) : ℂ) = (j : ℂ) := by linear_combination -h' / 2
    exact_mod_cast this


/-- Conjugation-invariance data: with `F² = c • 1` (`c ≠ 0`), the matrices `a` for which
`c⁻¹ F a F` lies in a subalgebra `T` form a subalgebra. -/
def conjPreimage {n : Type*} [Fintype n] [DecidableEq n] (T : Subalgebra ℂ (Matrix n n ℂ))
    (F : Matrix n n ℂ) {c : ℂ} (hc : c ≠ 0) (hFF : F * F = c • (1 : Matrix n n ℂ)) :
    Subalgebra ℂ (Matrix n n ℂ) where
  carrier := {a | c⁻¹ • (F * a * F) ∈ T}
  mul_mem' {a b} ha hb := by
    have key : c⁻¹ • (F * (a * b) * F) = (c⁻¹ • (F * a * F)) * (c⁻¹ • (F * b * F)) := by
      rw [smul_mul_smul, show F * a * F * (F * b * F) = F * a * (F * F) * b * F by
        simp only [Matrix.mul_assoc], hFF]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
        Matrix.mul_assoc]
      congr 1
      field_simp
    show c⁻¹ • (F * (a * b) * F) ∈ T
    rw [key]
    exact T.mul_mem ha hb
  one_mem' := by
    show c⁻¹ • (F * 1 * F) ∈ T
    rw [Matrix.mul_one, hFF, smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact T.one_mem
  add_mem' {a b} ha hb := by
    show c⁻¹ • (F * (a + b) * F) ∈ T
    rw [Matrix.mul_add, Matrix.add_mul, smul_add]
    exact T.add_mem ha hb
  zero_mem' := by
    show c⁻¹ • (F * 0 * F) ∈ T
    simp
  algebraMap_mem' r := by
    show c⁻¹ • (F * algebraMap ℂ (Matrix n n ℂ) r * F) ∈ T
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hFF,
      smul_smul, smul_smul, show c⁻¹ * r * c = r by field_simp, ← Algebra.algebraMap_eq_smul_one]
    exact T.algebraMap_mem r

/-- Helper for **Theorem 6.1** (`hd2-modules2`) (i): `2^D ≠ 0`. -/
theorem hdFourier_sq_ne_zero : (2 : ℂ) ^ D ≠ 0 := pow_ne_zero _ two_ne_zero

/-- Helper for **Theorem 6.1** (`hd2-modules2`) (i): `Eᵢ* = 0` for `i > D` in `H(D,2)`. -/
theorem subconst_hamming_eq_zero (x : Fin D → Bool) {i : ℕ} (hi : D < i) :
    subconst (𝕜 := ℂ) (hammingGraph D) x i = 0 := by
  ext y z
  rw [subconst_apply, hammingGraph_dist]
  have : Terwilliger.hammingDist x y ≠ i := by
    have := hammingDist_le_card x y
    omega
  simp [this]

/-- Helper for **Theorem 6.1** (`hd2-modules2`) (i): `A* ∈ T(x)`. -/
theorem hdAst_mem (x : Fin D → Bool) :
    HD2.hdAst D x ∈ (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph D) x).toSubalgebra := by
  unfold HD2.hdAst
  exact Subalgebra.sum_mem _ fun i _ =>
    Subalgebra.smul_mem _ (subconst_mem_subconstituentAlgebra _ x i) _

/-- Helper for **Theorem 6.1** (`hd2-modules2`) (i): `E_θ ∈ M ⊆ T(x)`. -/
theorem spectralProj_mem_T (x : Fin D → Bool) (θ : ℂ) :
    spectralProj (adj (𝕜 := ℂ) (hammingGraph D)) θ
      ∈ (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph D) x).toSubalgebra :=
  boseMesner_le_subconstituentAlgebra _ x
    (Polynomial.aeval_mem_adjoin_singleton ℂ (adj (𝕜 := ℂ) (hammingGraph D)))

/-- Conjugation by the Fourier matrix preserves `T(x)`: `c⁻¹ F a F ∈ T` for `a ∈ T`
(it swaps `A` and `A*`, and `E*_j` and `E_{θ_j}`). -/
theorem hdFourier_conj_mem (x : Fin D → Bool) {a : Matrix (Fin D → Bool) (Fin D → Bool) ℂ}
    (ha : a ∈ (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph D) x).toSubalgebra) :
    ((2 : ℂ) ^ D)⁻¹ • (hdFourier D x * a * hdFourier D x)
      ∈ (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph D) x).toSubalgebra := by
  have hle := subconstituentAlgebra_toSubalgebra_le_of (G := hammingGraph D) (x := x)
    (S := conjPreimage (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph D) x).toSubalgebra
      (hdFourier D x) hdFourier_sq_ne_zero (hdFourier_mul_self x)) ?_ ?_
  · exact hle ha
  · show ((2 : ℂ) ^ D)⁻¹ • (hdFourier D x * adj (𝕜 := ℂ) (hammingGraph D) * hdFourier D x) ∈
      (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph D) x).toSubalgebra
    rw [Matrix.mul_assoc, adj_mul_hdFourier, ← Matrix.mul_assoc, hdFourier_mul_self,
      Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hdFourier_sq_ne_zero,
      one_smul]
    exact hdAst_mem x
  · intro i
    show ((2 : ℂ) ^ D)⁻¹ • (hdFourier D x * subconst (𝕜 := ℂ) (hammingGraph D) x i *
      hdFourier D x) ∈ (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph D) x).toSubalgebra
    by_cases hi : i ≤ D
    · have hswap := mul_swap_of_sq hdFourier_sq_ne_zero (hdFourier_mul_self x)
        (spectralProj_mul_hdFourier x i hi)
      rw [Matrix.mul_assoc, hswap, ← Matrix.mul_assoc, hdFourier_mul_self, Matrix.smul_mul,
        Matrix.one_mul, smul_smul, inv_mul_cancel₀ hdFourier_sq_ne_zero, one_smul]
      exact spectralProj_mem_T x _
    · rw [subconst_hamming_eq_zero x (not_le.1 hi)]
      simp

/-- Helper for **Theorem 6.1** (`hd2-modules2`) (i): `F (F v) = 2^D v`. -/
theorem hdFourier_mulVec_mulVec (x : Fin D → Bool) (v : (Fin D → Bool) → ℂ) :
    hdFourier D x *ᵥ (hdFourier D x *ᵥ v) = (2 : ℂ) ^ D • v := by
  rw [Matrix.mulVec_mulVec, hdFourier_mul_self, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Helper for **Theorem 6.1** (`hd2-modules2`) (i): `a (F w) = F ((2^{-D} F a F) w)`. -/
theorem hdFourier_conj_mulVec (x : Fin D → Bool) (a : Matrix (Fin D → Bool) (Fin D → Bool) ℂ)
    (w : (Fin D → Bool) → ℂ) :
    a *ᵥ (hdFourier D x *ᵥ w)
      = hdFourier D x *ᵥ ((((2 : ℂ) ^ D)⁻¹ • (hdFourier D x * a * hdFourier D x)) *ᵥ w) := by
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hdFourier_mulVec_mulVec, smul_smul, inv_mul_cancel₀ hdFourier_sq_ne_zero, one_smul]

/-- Helper for **Theorem 6.1** (`hd2-modules2`) (i): the same identity for `F⁻¹ = 2^{-D} F`. -/
theorem hdFourier_conj_mulVec' (x : Fin D → Bool) (a : Matrix (Fin D → Bool) (Fin D → Bool) ℂ)
    (w : (Fin D → Bool) → ℂ) :
    a *ᵥ ((((2 : ℂ) ^ D)⁻¹ • hdFourier D x) *ᵥ w)
      = (((2 : ℂ) ^ D)⁻¹ • hdFourier D x) *ᵥ
          ((((2 : ℂ) ^ D)⁻¹ • (hdFourier D x * a * hdFourier D x)) *ᵥ w) := by
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.smul_mulVec,
    Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hdFourier_mulVec_mulVec, smul_smul, smul_smul]
  congr 1
  field_simp

/-- Helper for **Theorem 6.1** (`hd2-modules2`) (i): `F` is injective. -/
theorem hdFourier_injective (x : Fin D → Bool) :
    Function.Injective (hdFourier D x).mulVecLin := by
  intro v w h
  have h' : hdFourier D x *ᵥ (hdFourier D x *ᵥ v) = hdFourier D x *ᵥ (hdFourier D x *ᵥ w) := by
    simp only [Matrix.mulVecLin_apply] at h
    rw [h]
  rw [hdFourier_mulVec_mulVec, hdFourier_mulVec_mulVec] at h'
  exact smul_right_injective _ hdFourier_sq_ne_zero h'

/-- The image `F W` of an irreducible `T(x)`-module under the Fourier matrix is again an
irreducible `T(x)`-module. -/
theorem hdFourier_isIrreducible (x : Fin D → Bool) {W : Submodule ℂ ((Fin D → Bool) → ℂ)}
    (hW : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph D) x).toSubalgebra W) :
    IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph D) x).toSubalgebra
      (matImage (hdFourier D x) W) := by
  have hc := hdFourier_sq_ne_zero (D := D)
  refine ⟨?_, ?_, ?_⟩
  · intro a ha v hv
    obtain ⟨w, hw, rfl⟩ := mem_matImage.1 hv
    rw [hdFourier_conj_mulVec]
    exact mem_matImage.2 ⟨_, hW.1 _ (hdFourier_conj_mem x ha) w hw, rfl⟩
  · obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW.2.1
    rw [Submodule.ne_bot_iff]
    refine ⟨hdFourier D x *ᵥ w, mem_matImage.2 ⟨w, hw, rfl⟩, fun h => hw0 ?_⟩
    apply hdFourier_injective x
    simp only [Matrix.mulVecLin_apply, h, Matrix.mulVec_zero]
  · intro U hU hUs hU0
    set U' := matImage (((2 : ℂ) ^ D)⁻¹ • hdFourier D x) U with hU'
    have hback : ∀ w, (((2 : ℂ) ^ D)⁻¹ • hdFourier D x) *ᵥ (hdFourier D x *ᵥ w) = w := by
      intro w
      rw [Matrix.smul_mulVec, hdFourier_mulVec_mulVec, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hfwd : ∀ u, hdFourier D x *ᵥ ((((2 : ℂ) ^ D)⁻¹ • hdFourier D x) *ᵥ u) = u := by
      intro u
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, hdFourier_mulVec_mulVec, smul_smul,
        inv_mul_cancel₀ hc, one_smul]
    have hU'W : U' ≤ W := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := mem_matImage.1 hv
      obtain ⟨w, hw, rfl⟩ := mem_matImage.1 (hU hu)
      rw [hback]
      exact hw
    have hU's : IsStable (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph D) x).toSubalgebra U' := by
      intro a ha v hv
      obtain ⟨u, hu, rfl⟩ := mem_matImage.1 hv
      rw [hdFourier_conj_mulVec']
      exact mem_matImage.2 ⟨_, hUs _ (hdFourier_conj_mem x ha) u hu, rfl⟩
    have hU'0 : U' ≠ ⊥ := by
      obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
      rw [Submodule.ne_bot_iff]
      refine ⟨_, mem_matImage.2 ⟨u, hu, rfl⟩, fun h => hu0 ?_⟩
      rw [← hfwd u, h, Matrix.mulVec_zero]
    have hEq := hW.2.2 U' hU'W hU's hU'0
    apply le_antisymm hU
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_matImage.1 hv
    rw [← hEq] at hw
    obtain ⟨u, hu, rfl⟩ := mem_matImage.1 hw
    rw [hfwd]
    exact hu

/-- **Theorem 6.1** (`hd2-modules2`), (i): for `Γ = H(D,2)` and an irreducible `T(x)`-module
`W` with endpoint `r` and diameter `d` (so `d = D - 2r`, Theorem 5.1 (ii)), `W` has a basis
`w*₀, …, w*_d` with `w*ᵢ ∈ E_{r+i}W`, where `E_j` is the primitive idempotent of `A` for
`θ_j = D - 2j`, with respect to which `A* = ∑ᵢ (D - 2i) Eᵢ*` has the tridiagonal matrix of the
notes: `A* w*₀ = w*₁` and `A* w*ᵢ = (i + 1) w*_{i+1} + (d - i + 1) w*_{i-1}` for `1 ≤ i ≤ d`
(with `w*_{d+1} = 0`).

The proof is not the notes' (which repeat the `sl₂` argument for `A*`): the Fourier matrix
`F u w = (-1)^{|{k : u_k ≠ x_k ≠ w_k}|}` satisfies `F² = 2^D I`, `A F = F A*` and
`E_j F = F E*_j`, so `F W` is an irreducible `T(x)`-module of the same dimension; Theorem 5.1 (i)
for `F W` transported back by `F⁻¹` gives the dual basis.  The vectors are given as a function
`u : ℕ → V` with `u i = 0` for `i > d`, as in `hd2_modules_basis`. -/
theorem hd2_modules2_dual_basis {x : Fin D → Bool} {W : Submodule ℂ ((Fin D → Bool) → ℂ)}
    {r d : ℕ}
    (hW : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph D) x).toSubalgebra W)
    (hend : IsEndpoint (hammingGraph D) x W r) (hdiam : IsDiameter (hammingGraph D) x W r d) :
    ∃ u : ℕ → (Fin D → Bool) → ℂ,
      (∃ b : Module.Basis (Fin (d + 1)) ℂ W, ∀ i, (b i : (Fin D → Bool) → ℂ) = u i) ∧
      (∀ i, u i ∈ matImage (spectralProj (adj (𝕜 := ℂ) (hammingGraph D))
        ((D : ℂ) - 2 * ((r + i : ℕ) : ℂ))) W) ∧
      (∀ i, d < i → u i = 0) ∧
      HD2.hdAst D x *ᵥ u 0 = u 1 ∧
      ∀ i, 1 ≤ i → i ≤ d → HD2.hdAst D x *ᵥ u i
        = ((i : ℂ) + 1) • u (i + 1) + ((d : ℂ) - (i : ℂ) + 1) • u (i - 1) := by
  have hc := hdFourier_sq_ne_zero (D := D)
  set F := hdFourier D x with hF
  set c : ℂ := (2 : ℂ) ^ D with hcdef
  obtain ⟨-, ⟨bW, -⟩, -⟩ := hd2_modules_basis hW hend hdiam
  have hW' := hdFourier_isIrreducible x hW
  obtain ⟨r', hend'⟩ := exists_isEndpoint_of_irreducible hW'
  obtain ⟨d', hdiam'⟩ := exists_isDiameter_of_irreducible hW'.1 hW' hend'
  obtain ⟨u', ⟨b', hb'⟩, hmem', hzero', hA0', hAi'⟩ := hd2_modules_basis hW' hend' hdiam'
  have hdim : Module.finrank ℂ W = Module.finrank ℂ (matImage F W) :=
    (Submodule.equivMapOfInjective _ (hdFourier_injective x) W).finrank_eq
  rw [Module.finrank_eq_card_basis bW, Module.finrank_eq_card_basis b'] at hdim
  simp only [Fintype.card_fin, Nat.add_right_cancel_iff] at hdim
  have h1 := hd2_modules_diam D x hW hend hdiam
  have h2 := hd2_modules_diam D x hW' hend' hdiam'
  have hrr : r' = r := by omega
  subst hdim hrr
  -- the inverse Fourier map
  set g := (c⁻¹ • F).mulVecLin with hg
  have hgF : ∀ w, (c⁻¹ • F) *ᵥ (F *ᵥ w) = w := by
    intro w
    rw [Matrix.smul_mulVec, hdFourier_mulVec_mulVec, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hFg : ∀ u, F *ᵥ ((c⁻¹ • F) *ᵥ u) = u := by
    intro u
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, hdFourier_mulVec_mulVec, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  have hginj : Function.Injective g := by
    intro u v h
    simp only [hg, Matrix.mulVecLin_apply] at h
    rw [← hFg u, ← hFg v, h]
  have hmapW : (matImage F W).map g = W := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨w, hw, rfl⟩ := mem_matImage.1 hu
      simp only [hg, Matrix.mulVecLin_apply]
      rw [hgF]
      exact hw
    · intro hv
      refine ⟨F *ᵥ v, mem_matImage.2 ⟨v, hv, rfl⟩, ?_⟩
      simp only [hg, Matrix.mulVecLin_apply]
      exact hgF v
  have hAstF : HD2.hdAst D x * F = F * adj (𝕜 := ℂ) (hammingGraph D) :=
    mul_swap_of_sq hc (hdFourier_mul_self x) (adj_mul_hdFourier x)
  have hAst_g : ∀ v, HD2.hdAst D x *ᵥ ((c⁻¹ • F) *ᵥ v)
      = (c⁻¹ • F) *ᵥ (adj (𝕜 := ℂ) (hammingGraph D) *ᵥ v) := by
    intro v
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAstF,
      ← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
  refine ⟨fun i => (c⁻¹ • F) *ᵥ u' i, ⟨(b'.map (Submodule.equivMapOfInjective g hginj _)).map
      (LinearEquiv.ofEq _ _ hmapW), fun i => ?_⟩, fun i => ?_, fun i hi => ?_, ?_, ?_⟩
  · rw [Module.Basis.map_apply, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
      Submodule.coe_equivMapOfInjective_apply, hb']
    rfl
  · by_cases hi : i ≤ d
    · obtain ⟨v, hv, hve⟩ := mem_matImage.1 (hmem' i)
      obtain ⟨w, hw, rfl⟩ := mem_matImage.1 hv
      have hj : r' + i ≤ D := by omega
      have hswap := mul_swap_of_sq hc (hdFourier_mul_self x) (spectralProj_mul_hdFourier x _ hj)
      refine mem_matImage.2 ⟨w, hw, ?_⟩
      show _ = (c⁻¹ • F) *ᵥ u' i
      rw [← hve, Matrix.mulVec_mulVec w (subconst (𝕜 := ℂ) (hammingGraph D) x (r' + i)) F, hswap,
        ← Matrix.mulVec_mulVec, hgF]
    · show (c⁻¹ • F) *ᵥ u' i ∈ _
      rw [hzero' i (not_le.1 hi), Matrix.mulVec_zero]
      exact Submodule.zero_mem _
  · show (c⁻¹ • F) *ᵥ u' i = 0
    rw [hzero' i hi, Matrix.mulVec_zero]
  · show HD2.hdAst D x *ᵥ ((c⁻¹ • F) *ᵥ u' 0) = (c⁻¹ • F) *ᵥ u' 1
    rw [hAst_g, hA0']
  · intro i hi1 hi
    show HD2.hdAst D x *ᵥ ((c⁻¹ • F) *ᵥ u' i)
      = ((i : ℂ) + 1) • ((c⁻¹ • F) *ᵥ u' (i + 1)) +
        ((d : ℂ) - (i : ℂ) + 1) • ((c⁻¹ • F) *ᵥ u' (i - 1))
    rw [hAst_g, hAi' i hi1 hi, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

end HammingDualBasis

/-! ## The spectrum of `H(D,2)` with multiplicities -/

section HammingCharpoly

/-- **Spectrum of `H(D,2)`** (homework after Theorem 4.1 / Example 4.2): the characteristic
polynomial of `A(H(D,2))` is `∏_{k=0}^{D} (λ - (D - 2k))^{C(D,k)}`, i.e. the eigenvalues are
`D - 2k` with multiplicity `C(D,k)`.  Proof: `A = 2^{-D} F A* F` for the Fourier matrix `F`
(`adj_mul_hdFourier`, `hdFourier_mul_self`), so `A` is similar to the diagonal matrix
`A* = diag(D - 2∂(x,y))`, and `|Γ_k(x)| = C(D,k)`. -/
theorem hd_charpoly (D : ℕ) :
    (adj (𝕜 := ℂ) (hammingGraph D)).charpoly
      = ∏ k ∈ Finset.range (D + 1),
          (Polynomial.X - Polynomial.C ((D : ℂ) - 2 * (k : ℂ))) ^ D.choose k := by
  set x : Fin D → Bool := fun _ => false
  set F := hdFourier D x
  set c : ℂ := (2 : ℂ) ^ D
  have hc : c ≠ 0 := hdFourier_sq_ne_zero
  have hA : adj (𝕜 := ℂ) (hammingGraph D) = (c⁻¹ • F * HD2.hdAst D x) * F := by
    have h1 : adj (𝕜 := ℂ) (hammingGraph D) * (F * F) = F * HD2.hdAst D x * F := by
      rw [← Matrix.mul_assoc, adj_mul_hdFourier]
    rw [hdFourier_mul_self, Matrix.mul_smul, Matrix.mul_one] at h1
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc F, ← Matrix.mul_assoc, ← h1,
      smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [hA, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.mul_smul, hdFourier_mul_self,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hc, one_smul,
    hdAst_eq_diagonal, Matrix.charpoly_diagonal]
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (D + 1))
    (g := fun w => Terwilliger.hammingDist x w)
    (fun w _ => Finset.mem_range.2 (Nat.lt_succ_of_le (HD2.hammingDist_le_card x w)))]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => Polynomial.X - Polynomial.C ((D : ℂ) - 2 * (k : ℂ)))
    (fun w hw => by rw [(Finset.mem_filter.1 hw).2]), Finset.prod_const]
  congr 1
  rw [← card_hammingSphere D x k, Fintype.card_subtype]
  simp only [hammingGraph_dist]

end HammingCharpoly

end Terwilliger
