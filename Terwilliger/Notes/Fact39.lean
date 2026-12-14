/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.Notes.Lectures33to37
import Terwilliger.Notes.Ch09to10
import Terwilliger.Notes.Endpoint1

/-!
# Lecture 39: the Fact `E*₁T(x)E*₁ = Span(J̃, E*₁, Ã, A⁺, A⁻)` and Lemma 39.4

* **Fact** (lecture 39, unlabelled): `e1TE1_eq_span_aplus_aminus`.  If every irreducible
  `T(x)`-module is thin, then `E*₁TE*₁ = Span(J̃, E*₁, Ã, A⁺, A⁻)`, where `A⁺ = aplusMat G x D Ψ`
  and `A⁻ = aminusMat Y Ψ` for an arbitrary scalar `Ψ` (for the `Ψ` of Lemma 39.3 these are the
  notes' `A⁺`, `A⁻`).  The proof uses Lagrange interpolation (`exists_fact_interp`) on the
  eigenvalues of `Ã` on `(E*₁ - k⁻¹J̃)V`.
* **Lemma 39.4** (`tyx-equals-txy`): `cyclicModule_single_eq`.  For `Q`-polynomial `Γ` with
  `D ≥ 5`, thin with respect to every vertex, and `x ∼ y`: `T(y)x̂ = T(x)ŷ`.  The inclusion
  `T(x)ŷ ⊆ T(y)x̂` is `cyclicModule_single_le`, proved by induction over the irreducible
  `T(x)`-submodules (`forall_mem_of_irreducible_le`).
-/

set_option linter.unusedSectionVars false

open Matrix

noncomputable section

namespace Terwilliger

open TwoVertex

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ## The interpolation lemma (pure algebra) -/

/-- The denominator `b₁ + (η+1)e - (η+1)²` of Theorem 16.1 (with `e = a₁ + 2 - c₂`,
`γ₀ = η + 1`). -/
def factDen (b₁ e η : ℂ) : ℂ := b₁ + (η + 1) * e - (η + 1) ^ 2

/-- `factDen b₁ e (-1) = b₁`. -/
theorem factDen_neg_one (b₁ e : ℂ) : factDen b₁ e (-1) = b₁ := by
  simp [factDen]

/-- Interpolation: every function on a set `Λ` of at most four complex numbers is of the
form `η ↦ c₀ + c₁η + (c₂ + c₃η)·b₂(η+1)/den(η)` on `Λ` (stated with the denominators
cleared). -/
theorem exists_fact_interp {Λ : Finset ℂ} (hΛ : Λ.card ≤ 4) {b₁ e b₂ : ℂ} (hb₁ : b₁ ≠ 0)
    (hb₂ : b₂ ≠ 0) (f : ℂ → ℂ) :
    ∃ c₀ c₁ c₂ c₃ : ℂ, ∀ η ∈ Λ,
      f η * factDen b₁ e η
        = (c₀ + c₁ * η) * factDen b₁ e η + (c₂ + c₃ * η) * (b₂ * (η + 1)) := by
  set P := Lagrange.interpolate Λ id (fun η => f η * factDen b₁ e η) with hP
  have hdeg : P.natDegree < 4 := by
    by_cases hP0 : P = 0
    · rw [hP0]; simp
    rw [Polynomial.natDegree_lt_iff_degree_lt hP0]
    refine lt_of_lt_of_le (Lagrange.degree_interpolate_lt _ (Set.injOn_id _)) ?_
    exact_mod_cast hΛ
  set p0 := P.coeff 0
  set p1 := P.coeff 1
  set p2 := P.coeff 2
  set p3 := P.coeff 3
  refine ⟨(p0 - p1 + p2 - p3 * (b₁ + 1)) / b₁, -p3,
    (p0 - (p0 - p1 + p2 - p3 * (b₁ + 1)) / b₁ * (b₁ + e - 1)) / b₂,
    (p2 + (p0 - p1 + p2 - p3 * (b₁ + 1)) / b₁ - (-p3) * (e - 2)) / b₂, fun η hη => ?_⟩
  have h1 : P.eval η = f η * factDen b₁ e η :=
    Lagrange.eval_interpolate_at_node (v := id) _ (Set.injOn_id _) hη
  rw [Polynomial.eval_eq_sum_range' hdeg] at h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
    pow_one] at h1
  rw [← h1, factDen]
  field_simp
  ring

/-! ## Eigenvectors of `Ã` in `E*₁V ∩ 𝟙^⊥` -/

namespace QPolyData

variable {G : SimpleGraph X} {x : X} {D : ℕ} {Y : DRGData G x D} (Q : QPolyData Y)

/-- A vector supported on `Γ(x)` and killed by `J̃` is orthogonal to the sphere sums. -/
theorem star_mem_sphereSpan_dotProduct_eq_zero {w : X → ℂ}
    (hw1 : subconst (𝕜 := ℂ) G x 1 *ᵥ w = w) (hwJ : Y.tildeJ *ᵥ w = 0) (y : X)
    (hy : G.dist x y = 1) {v : X → ℂ} (hv : v ∈ sphereSpan (𝕜 := ℂ) G x) :
    star v ⬝ᵥ w = 0 := by
  have hsum : ∑ u, (if G.dist x u = 1 then (1 : ℂ) else 0) * w u = 0 := by
    have h := congrFun hwJ y
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at h
    refine (Finset.sum_congr rfl fun u _ => ?_).trans h
    rw [DRGData.tildeJ_apply]
    simp [hy]
  have hwu : ∀ u, w u = (if G.dist x u = 1 then (1 : ℂ) else 0) * w u := by
    intro u
    conv_lhs => rw [← hw1]
    rw [subconst_mulVec_apply_aux5E]
    split_ifs <;> simp
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    rw [dotProduct]
    by_cases hi : i = 1
    · subst hi
      rw [← hsum]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [sphereSum]
    · refine Finset.sum_eq_zero fun u _ => ?_
      rw [hwu u]
      by_cases hu : G.dist x u = 1
      · have : G.dist x u ≠ i := fun h => hi (h ▸ hu)
        simp [sphereSum, this]
      · simp [hu]
  | zero => simp
  | add a b _ _ ha hb => rw [star_add, add_dotProduct, ha, hb, add_zero]
  | smul c a _ ha => rw [star_smul, smul_dotProduct, ha, smul_zero]

include Q in
/-- For an eigenvector `w ≠ 0` of `Ã` in `E*₁V` with `J̃w = 0`, the irreducible module
`T(x)w` has endpoint `1`. -/
theorem isEndpoint_one_of_eigen {w : X → ℂ} {η : ℂ} (hw0 : w ≠ 0)
    (hw1 : subconst (𝕜 := ℂ) G x 1 *ᵥ w = w) (hwJ : Y.tildeJ *ᵥ w = 0)
    (hwA : Y.tildeA *ᵥ w = η • w) :
    IsEndpoint (𝕜 := ℂ) G x (cyclicModule G x w) 1 := by
  have hirr := Q.cyclicModule_isIrreducible_of_eigen hw0 hw1 hwJ hwA
  have hwW : w ∈ cyclicModule G x w := DRGData.qe_mem_cyclicModule w
  have h1 : subconstImage (𝕜 := ℂ) G x 1 (cyclicModule G x w) ≠ ⊥ := by
    intro h
    have hm : w ∈ subconstImage (𝕜 := ℂ) G x 1 (cyclicModule G x w) :=
      mem_matImage.2 ⟨w, hwW, hw1⟩
    rw [h, Submodule.mem_bot] at hm
    exact hw0 hm
  obtain ⟨r, hr⟩ := exists_isEndpoint_of_irreducible hirr
  rcases r with _ | _ | r
  · exfalso
    have hW := (Q.isEndpoint_zero_iff hirr).mp hr
    have hws : w ∈ sphereSpan (𝕜 := ℂ) G x := by
      rw [hW] at hwW
      exact trivialModule_le_sphereSpan (Y.drg x) Y.connected hwW
    obtain ⟨y, hy⟩ := Q.exists_adj
    have := star_mem_sphereSpan_dotProduct_eq_zero (Y := Y) hw1 hwJ y
      (SimpleGraph.dist_eq_one_iff_adj.mpr hy) hws
    exact hw0 (star_dotProduct_self_eq_zero this)
  · exact hr
  · exact absurd (hr.2 1 (by omega)) h1

include Q in
/-- The key relation behind the Fact.  For an eigenvector `w ≠ 0` of `Ã` (eigenvalue `η`)
in `E*₁V` with `J̃w = 0`, the module `T(x)w` is thin irreducible of endpoint `1` and diameter
`≥ D - 2 ≥ 1`, and Theorem 16.1 gives
`den(η) ≠ 0` and `den(η) · (R⁻¹E*₂A₂E*₁ + E*₁)w = b₂(η+1) w`, where
`den(η) = b₁ + (η+1)(a₁+2-c₂) - (η+1)²` (`= x₁(T(x)w)`).  Note
`aplusMat G x D (-1) = R⁻¹E*₂A₂E*₁ + E*₁`. -/
theorem aplusMat_neg_one_mulVec_of_eigen
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {w : X → ℂ} {η : ℂ} (hw0 : w ≠ 0)
    (hw1 : subconst (𝕜 := ℂ) G x 1 *ᵥ w = w) (hwJ : Y.tildeJ *ᵥ w = 0)
    (hwA : Y.tildeA *ᵥ w = η • w) :
    factDen (bval G x 1) ((aval G x 1 : ℂ) + 2 - cval G x 2) η ≠ 0 ∧
      factDen (bval G x 1) ((aval G x 1 : ℂ) + 2 - cval G x 2) η •
          (aplusMat G x D (-1) *ᵥ w) = ((bval G x 2 : ℂ) * (η + 1)) • w := by
  set W := cyclicModule G x w with hWdef
  have hstab : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W :=
    DRGData.qe_isStable_cyclicModule w
  have hirr := Q.cyclicModule_isIrreducible_of_eigen hw0 hw1 hwJ hwA
  have hthinW := hthin W hirr
  have hend := Q.isEndpoint_one_of_eigen hw0 hw1 hwJ hwA
  obtain ⟨d, hdiam⟩ := exists_isDiameter_of_irreducible hstab hirr hend
  have hDd := basic_data_diam_bound Y.connected Y.drg Q.hbi (by have := Y.hD; omega)
    Y.diamAll Y.diamExact hstab hirr hthinW hend hdiam
  have hd1 : 1 ≤ d := by have := Y.hD; omega
  set a := thinScalarA G x W 1 with ha
  set xs := thinScalarX G x W 1 with hxs
  have hA : HasThinA G x W 1 a := hasThinA_thinScalarA hstab hthinW
  have hX : HasThinX G x W 1 xs := hasThinX_thinScalarX hstab hthinW
  have hH : EndpointOneHyp G x W d a xs :=
    ⟨Y.connected, Y.drg, Q.hbi, hstab, hirr, hthinW, hend, hdiam, hA, hX⟩
  have hwW : w ∈ W := DRGData.qe_mem_cyclicModule w
  have hwmem : w ∈ subconstImage (𝕜 := ℂ) G x 1 W := mem_matImage.2 ⟨w, hwW, hw1⟩
  obtain ⟨-, -, -, -, hA0, hAi⟩ :=
    thin_module_structure hstab hirr hthinW hend hdiam hA hX hwmem hw0
  have hv0 : thinVec G x 1 w 0 = w := by simp [thinVec, hw1]
  have hv1 : thinVec G x 1 w 1 = subconst (𝕜 := ℂ) G x 2 *ᵥ (adj (𝕜 := ℂ) G *ᵥ w) := by
    simp [thinVec]
  set u := thinVec G x 1 w 1 with hu
  -- `a₀(W) = η`
  have hEA : subconst (𝕜 := ℂ) G x 1 *ᵥ (adj (𝕜 := ℂ) G *ᵥ w) = η • w := by
    rw [← hwA, DRGData.tildeA, ← mulVec_mulVec, ← mulVec_mulVec, hw1]
  have ha0 : a 0 = η := by
    have h := hA 0 w hwmem
    simp only [Nat.add_zero] at h
    exact smul_left_injective ℂ hw0 (h.symm.trans hEA)
  -- the action of `A`
  have hAw : adj (𝕜 := ℂ) G *ᵥ w = u + η • w := by
    have := hA0; rw [hv0, ha0] at this; exact this
  have hAu : adj (𝕜 := ℂ) G *ᵥ u = thinVec G x 1 w 2 + a 1 • u + xs 1 • w := by
    have := hAi 1 le_rfl hd1; rw [show 1 - 1 = 0 from rfl, hv0] at this; exact this
  have hE2v2 : subconst (𝕜 := ℂ) G x 2 *ᵥ thinVec G x 1 w 2 = 0 := by
    rw [thinVec, mulVec_mulVec, subconst_mul_subconst]; simp
  have hE2u : subconst (𝕜 := ℂ) G x 2 *ᵥ u = u := by
    rw [hv1, mulVec_mulVec, subconst_mul_self]
  have hE2w : subconst (𝕜 := ℂ) G x 2 *ᵥ w = 0 := by
    rw [← hw1, mulVec_mulVec, subconst_mul_subconst]; simp
  -- `A² = kI + a₁A + c₂A₂`
  have hAA := adj_mul_distMatrix (𝕜 := ℂ) (x := x) Y.connected Y.drg Q.hbi (i := 1) le_rfl
  simp only [Nat.sub_self, Nat.reduceAdd, distMatrix_zero G Y.connected, distMatrix_one] at hAA
  have hA2w : (cval G x 2 : ℂ) • (subconst (𝕜 := ℂ) G x 2 *ᵥ (distMatrix (𝕜 := ℂ) G 2 *ᵥ w))
      = (a 1 + η - aval G x 1) • u := by
    have h := congrArg (fun M => subconst (𝕜 := ℂ) G x 2 *ᵥ (M *ᵥ w)) hAA
    simp only [add_mulVec, Matrix.smul_mulVec, one_mulVec, mulVec_add, mulVec_smul,
      ← mulVec_mulVec] at h
    rw [← mulVec_smul, ← Matrix.smul_mulVec]
    rw [hAw, mulVec_add, mulVec_smul, hAu, hAw] at h
    simp only [mulVec_add, mulVec_smul, hE2v2, hE2u, hE2w] at h
    rw [Matrix.smul_mulVec, mulVec_smul]
    simp only [smul_zero, add_zero, zero_add] at h
    linear_combination (norm := module) -h
  -- `R⁻¹u = w`
  have hRw : raising (𝕜 := ℂ) G x D *ᵥ w = u := by
    rw [raising_mulVec_eq Y.diam hw1, hv1]
  have hRinv : raisingInv G x D *ᵥ u = w := by
    have h := raisingInv_raising_of_thin Y.diam hirr hthinW hend hdiam (i := 0) (Nat.zero_le d)
      (v := w) (by simpa using hwmem)
    have hd0 : 0 < d := by omega
    simpa only [hRw, hd0, ite_true] using h
  have hg : (cval G x 2 : ℂ) • (aplusMat G x D (-1) *ᵥ w)
      = endpointOneGamma G x a xs 1 • w := by
    have h1 := endpoint1_a_one hH hd1
    rw [ha0] at h1
    rw [aplusMat, sub_mulVec, Matrix.smul_mulVec, hw1]
    simp only [← mulVec_mulVec]
    rw [hw1, smul_sub, ← mulVec_smul, hA2w, mulVec_smul, hRinv, h1]
    module
  have hden := endpoint1_x_one_ne_zero hH hd1
  have hgam := endpoint1_gamma_one hH
  rw [ha0] at hden hgam
  have hc2 := (Q.bval_one_cval_two_ne_zero).2
  refine ⟨hden, ?_⟩
  apply smul_right_injective _ hc2
  simp only
  rw [smul_comm, hg, smul_smul, smul_smul, hgam, factDen]
  congr 1
  field_simp

/-! ## The Fact -/

include Q in
/-- Every element `M` of `Span(J̃, E*₁, Ã, Ã², …)` satisfies `M E*₁ = M` and `M J̃ ∈ ℂ J̃`. -/
theorem mul_e1_mul_tildeJ_of_mem {M : Matrix X X ℂ} (hM : M ∈ Y.firstSubconstSpan) :
    M * subconst (𝕜 := ℂ) G x 1 = M ∧
      M * Y.tildeJ ∈ Submodule.span ℂ ({Y.tildeJ} : Set (Matrix X X ℂ)) := by
  obtain ⟨-, -, hpowJ⟩ := Q.tildeJA_aux5D
  induction hM using Submodule.span_induction with
  | mem M hM =>
    rcases hM with ⟨n, -, rfl⟩ | hM
    · refine ⟨DRGData.tildeA_pow_succ_mul_e1star Y n, ?_⟩
      rw [hpowJ]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rcases hM with rfl | rfl
      · refine ⟨(DRGData.tildeJ_mul_e1star Y).1, ?_⟩
        rw [DRGData.tildeJ_mul_tildeJ]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · refine ⟨subconst_mul_self _ _ _, ?_⟩
        rw [(DRGData.tildeJ_mul_e1star Y).2]
        exact Submodule.mem_span_singleton_self _
  | zero => simp
  | add M N _ _ hM hN =>
    exact ⟨by rw [Matrix.add_mul, hM.1, hN.1], by rw [Matrix.add_mul]; exact Submodule.add_mem _ hM.2 hN.2⟩
  | smul c M _ hM =>
    exact ⟨by rw [Matrix.smul_mul, hM.1], by rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ hM.2⟩

include Q in
/-- The eigenvalues of `Ã` on `(E*₁ - k⁻¹J̃)V` form a set `Λ` of at most four numbers, and
every eigenvector there satisfies the relation of `aplusMat_neg_one_mulVec_of_eigen`. -/
theorem tildeA_pow_mem_span_aplus
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    (n : ℕ) :
    Y.tildeA ^ (n + 1) ∈ Submodule.span ℂ ({Y.tildeJ, subconst (𝕜 := ℂ) G x 1, Y.tildeA,
      aplusMat G x D (-1), Y.tildeA * aplusMat G x D (-1)} : Set (Matrix X X ℂ)) := by
  set S := Submodule.span ℂ ({Y.tildeJ, subconst (𝕜 := ℂ) G x 1, Y.tildeA,
      aplusMat G x D (-1), Y.tildeA * aplusMat G x D (-1)} : Set (Matrix X X ℂ)) with hS
  set Gp := aplusMat G x D (-1) with hGp
  obtain ⟨hJP, hEP, hAP⟩ := Q.Pm_facts_aux5D
  obtain ⟨p, hp, hdeg, hann⟩ := Q.exists_annihilator_aux5D hthin
  obtain ⟨-, hAJ, hpowJ⟩ := Q.tildeJA_aux5D
  have hA := tildeA_isHermitian_aux5D Y
  set P := Pm_aux5D Y with hPdef
  set wv : _ → X → ℂ := fun j => P *ᵥ ⇑(hA.eigenvectorBasis j) with hwv
  set ev : _ → ℂ := fun j => ((hA.eigenvalues j : ℝ) : ℂ) with hev
  have heig : ∀ j, Y.tildeA *ᵥ wv j = ev j • wv j := by
    intro j
    have hv := hA.mulVec_eigenvectorBasis j
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hv
    simp only [hwv, hev]
    rw [mulVec_mulVec, hAP, ← mulVec_mulVec, hv, mulVec_smul]
    rfl
  have he1 : ∀ j, subconst (𝕜 := ℂ) G x 1 *ᵥ wv j = wv j := by
    intro j
    simp only [hwv]
    rw [mulVec_mulVec, hEP]
  have hJ : ∀ j, Y.tildeJ *ᵥ wv j = 0 := by
    intro j
    simp only [hwv]
    rw [mulVec_mulVec, hJP, zero_mulVec]
  -- the eigenvalue set
  set Λ := (Finset.univ.filter (fun j => wv j ≠ 0)).image ev with hΛ
  have hΛcard : Λ.card ≤ 4 := by
    have hsub : Λ ⊆ p.roots.toFinset := by
      intro η hη
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hη
      have hj0 : wv j ≠ 0 := (Finset.mem_filter.mp hj).2
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]
      have h := congrArg (fun M => M *ᵥ ⇑(hA.eigenvectorBasis j)) hann
      simp only [zero_mulVec, ← mulVec_mulVec] at h
      rw [aeval_mulVec_of_eigen_aux5D (heig j)] at h
      exact (smul_eq_zero.mp h).resolve_right hj0
    calc Λ.card ≤ p.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ ≤ 4 := hdeg
  have hb1 := (Q.bval_one_cval_two_ne_zero).1
  have hb2 : (bval G x 2 : ℂ) ≠ 0 := by exact_mod_cast Q.bval_two_ne_zero
  obtain ⟨c₀, c₁, c₂, c₃, hc⟩ := exists_fact_interp hΛcard hb1 hb2
    (e := (aval G x 1 : ℂ) + 2 - cval G x 2) (fun η => η ^ (n + 1))
  set N := Y.tildeA ^ (n + 1) - c₀ • subconst (𝕜 := ℂ) G x 1 - c₁ • Y.tildeA - c₂ • Gp
    - c₃ • (Y.tildeA * Gp) with hN
  -- `N` kills `(E*₁ - k⁻¹J̃)V`
  have hNP : N * P = 0 := by
    apply eq_zero_of_mulVec_eigenvectorBasis_aux5D hA
    intro j
    rw [← mulVec_mulVec]
    change N *ᵥ wv j = 0
    by_cases hj0 : wv j = 0
    · rw [hj0, mulVec_zero]
    obtain ⟨hden, hrel⟩ := Q.aplusMat_neg_one_mulVec_of_eigen hthin hj0 (he1 j) (hJ j) (heig j)
    set den := factDen (bval G x 1) ((aval G x 1 : ℂ) + 2 - cval G x 2) (ev j)
    have hG : Gp *ᵥ wv j = ((bval G x 2 : ℂ) * (ev j + 1) / den) • wv j := by
      rw [div_eq_inv_mul, mul_smul, ← hrel, smul_smul, inv_mul_cancel₀ hden, one_smul]
    have hmem : ev j ∈ Λ := Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩, rfl⟩
    have hcj := hc (ev j) hmem
    simp only [hN, sub_mulVec, Matrix.smul_mulVec, ← mulVec_mulVec, hG, mulVec_smul, heig,
      he1, tildeA_pow_mulVec_aux5C (heig j), smul_smul]
    rw [← sub_smul, ← sub_smul, ← sub_smul, ← sub_smul]
    apply smul_eq_zero_of_left
    have : ev j ^ (n + 1) = c₀ + c₁ * ev j + (c₂ + c₃ * ev j) * ((bval G x 2 : ℂ) * (ev j + 1) / den) := by
      apply mul_right_cancel₀ hden
      rw [hcj]; field_simp; rfl
    rw [this]; ring
  -- `N E*₁ = N` and `N J̃ ∈ ℂJ̃`
  have hGpF : Gp ∈ Y.firstSubconstSpan := Q.aplusMat_mem (-1)
  obtain ⟨hGpE, hGpJ⟩ := Q.mul_e1_mul_tildeJ_of_mem hGpF
  have hPowF : Y.tildeA ^ (n + 1) ∈ Y.firstSubconstSpan :=
    Submodule.subset_span (Or.inl ⟨n, Set.mem_univ _, rfl⟩)
  obtain ⟨hPowE, hPowJ⟩ := Q.mul_e1_mul_tildeJ_of_mem hPowF
  obtain ⟨hEE, hEJ⟩ := Q.mul_e1_mul_tildeJ_of_mem (subconst_mem_firstSubconstSpan (Y := Y))
  obtain ⟨hAE, hAJ'⟩ := Q.mul_e1_mul_tildeJ_of_mem (tildeA_mem_firstSubconstSpan (Y := Y))
  have hAGpE : Y.tildeA * Gp * subconst (𝕜 := ℂ) G x 1 = Y.tildeA * Gp := by
    rw [Matrix.mul_assoc, hGpE]
  have hAGpJ : Y.tildeA * Gp * Y.tildeJ ∈ Submodule.span ℂ ({Y.tildeJ} : Set (Matrix X X ℂ)) := by
    obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hGpJ
    rw [Matrix.mul_assoc, ← hμ, Matrix.mul_smul, hAJ, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hNE : N * subconst (𝕜 := ℂ) G x 1 = N := by
    simp only [hN, Matrix.sub_mul, Matrix.smul_mul, hPowE, hEE, hAE, hGpE, hAGpE]
  have hNJ : N * Y.tildeJ ∈ Submodule.span ℂ ({Y.tildeJ} : Set (Matrix X X ℂ)) := by
    simp only [hN, Matrix.sub_mul, Matrix.smul_mul]
    refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
      hPowJ (Submodule.smul_mem _ _ hEJ)) (Submodule.smul_mem _ _ hAJ'))
      (Submodule.smul_mem _ _ hGpJ)) (Submodule.smul_mem _ _ hAGpJ)
  have hNspan : N ∈ Submodule.span ℂ ({Y.tildeJ} : Set (Matrix X X ℂ)) := by
    have h : N = (valency G x : ℂ)⁻¹ • (N * Y.tildeJ) := by
      conv_lhs => rw [← hNE, e1_eq_aux5D Y, Matrix.mul_add, ← hPdef, hNP, add_zero,
        Matrix.mul_smul]
    rw [h]
    exact Submodule.smul_mem _ _ hNJ
  have hsplit : Y.tildeA ^ (n + 1) = N + c₀ • subconst (𝕜 := ℂ) G x 1 + c₁ • Y.tildeA
      + c₂ • Gp + c₃ • (Y.tildeA * Gp) := by
    rw [hN]; abel
  have hgen : ∀ M ∈ ({Y.tildeJ, subconst (𝕜 := ℂ) G x 1, Y.tildeA, Gp, Y.tildeA * Gp} :
      Set (Matrix X X ℂ)), M ∈ S := fun M hM => Submodule.subset_span hM
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    ?_ (Submodule.smul_mem _ _ (hgen _ (by simp)))) (Submodule.smul_mem _ _ (hgen _ (by simp))))
    (Submodule.smul_mem _ _ (hgen _ (by simp)))) (Submodule.smul_mem _ _ (hgen _ (by simp)))
  exact Submodule.span_mono (by simp) hNspan

/-- `R⁻¹E*₂A₂E*₁ + E*₁ = A⁺ + (Ψ + 1)E*₁` for every `Ψ`. -/
theorem aplusMat_neg_one_eq (Ψ : ℂ) :
    aplusMat G x D (-1) = aplusMat G x D Ψ + (Ψ + 1) • subconst (𝕜 := ℂ) G x 1 := by
  simp only [aplusMat]
  module

/-- `Ã(R⁻¹E*₂A₂E*₁ + E*₁) = A⁻ + (a₂/c₂ - Ψ)E*₁ - Ψ(J̃ - Ã - E*₁) + (Ψ + 1)Ã`. -/
theorem tildeA_mul_aplusMat_neg_one_eq (Y : DRGData G x D) (Ψ : ℂ) :
    Y.tildeA * aplusMat G x D (-1)
      = aminusMat Y Ψ + (((aval G x 2 : ℂ) / (cval G x 2 : ℂ)) - Ψ) • subconst (𝕜 := ℂ) G x 1
        - Ψ • (Y.tildeJ - Y.tildeA - subconst (𝕜 := ℂ) G x 1) + (Ψ + 1) • Y.tildeA := by
  rw [aplusMat_neg_one_eq Ψ, Matrix.mul_add, Matrix.mul_smul, (DRGData.tildeA_mul_e1star Y).1]
  simp only [aminusMat]
  module

include Q in
/-- **Fact** (Lecture 39, unlabelled, stated after Lemma 39.3):
`E*₁T(x)E*₁ = Span(J̃, E*₁, Ã, A⁺, A⁻)`.

Differences with the notes.  The notes assume `Γ` thin with respect to every vertex and
`D ≥ 5` (so that `Ψ = Ψ(x,y)` does not depend on `y ∈ Γ(x)` and `A⁺`, `A⁻` are the matrices
of Lemma 39.3); here only thinness with respect to `x` is used (`D ≥ 3` is part of
`DRGData`), and the statement holds for the matrices `A⁺ = aplusMat G x D Ψ`,
`A⁻ = aminusMat Y Ψ` with an arbitrary scalar `Ψ` (for the `Ψ` of Lemma 39.3 these are the
notes' `A⁺`, `A⁻`, see `QPolyData.aplusMat_apply`).  Before notes commit 8638e9c the notes gave
no proof; they now refer to Lemma `five-span` of lecture 40, proved from Lemma 40.1 by a
coordinate table and interpolation (`QPolyData.lemma40_five_span` states it and reuses this
theorem for the span).  The argument formalized here is similar: for every eigenvector `w` of `Ã` in
`(E*₁ - k⁻¹J̃)V`, with eigenvalue `η`, the module `T(x)w` is thin irreducible of endpoint `1`
and Theorem 16.1 gives `den(η)(A⁺ + (Ψ+1)E*₁)w = b₂(η+1)w` with `den(η) ≠ 0`
(`aplusMat_neg_one_mulVec_of_eigen`); since `Ã` has at most four eigenvalues there
(Theorem 35.1 (ii)), interpolation (`exists_fact_interp`) writes `Ã²`, `Ã³` in the span,
and `E*₁TE*₁ = Span(J̃, E*₁, Ã, Ã², Ã³)` (Lemma 35.1 consequence,
`QPolyData.e1TE1_eq_span_tildeA_cube`). -/
theorem e1TE1_eq_span_aplus_aminus
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    (Ψ : ℂ) :
    QPolyData.e1TE1 (G := G) (x := x) = Submodule.span ℂ ({Y.tildeJ, subconst (𝕜 := ℂ) G x 1,
      Y.tildeA, aplusMat G x D Ψ, aminusMat Y Ψ} : Set (Matrix X X ℂ)) := by
  set S' := Submodule.span ℂ ({Y.tildeJ, subconst (𝕜 := ℂ) G x 1,
      Y.tildeA, aplusMat G x D Ψ, aminusMat Y Ψ} : Set (Matrix X X ℂ)) with hS'
  have hgen : ∀ M ∈ ({Y.tildeJ, subconst (𝕜 := ℂ) G x 1, Y.tildeA, aplusMat G x D Ψ,
      aminusMat Y Ψ} : Set (Matrix X X ℂ)), M ∈ S' := fun M hM => Submodule.subset_span hM
  have hJ : Y.tildeJ ∈ S' := hgen _ (by simp)
  have hE : subconst (𝕜 := ℂ) G x 1 ∈ S' := hgen _ (by simp)
  have hA : Y.tildeA ∈ S' := hgen _ (by simp)
  have hP : aplusMat G x D Ψ ∈ S' := hgen _ (by simp)
  have hM : aminusMat Y Ψ ∈ S' := hgen _ (by simp)
  have hle : Submodule.span ℂ ({Y.tildeJ, subconst (𝕜 := ℂ) G x 1, Y.tildeA,
      aplusMat G x D (-1), Y.tildeA * aplusMat G x D (-1)} : Set (Matrix X X ℂ)) ≤ S' := by
    rw [Submodule.span_le]
    rintro M (rfl | rfl | rfl | rfl | rfl)
    · exact hJ
    · exact hE
    · exact hA
    · rw [SetLike.mem_coe, aplusMat_neg_one_eq Ψ]
      exact Submodule.add_mem _ hP (Submodule.smul_mem _ _ hE)
    · rw [SetLike.mem_coe, tildeA_mul_aplusMat_neg_one_eq Y Ψ]
      exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ hM
        (Submodule.smul_mem _ _ hE)) (Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.sub_mem _ hJ hA) hE))) (Submodule.smul_mem _ _ hA)
  apply le_antisymm
  · rw [Q.e1TE1_eq_span_tildeA_cube hthin, Submodule.span_le]
    rintro M (rfl | rfl | rfl | rfl | rfl)
    · exact hJ
    · exact hE
    · exact hA
    · exact hle (Q.tildeA_pow_mem_span_aplus hthin 1)
    · exact hle (Q.tildeA_pow_mem_span_aplus hthin 2)
  · rw [Q.e1TE1_eq_firstSubconstSpan, Submodule.span_le]
    rintro M (rfl | rfl | rfl | rfl | rfl)
    · exact tildeJ_mem_firstSubconstSpan
    · exact subconst_mem_firstSubconstSpan
    · exact tildeA_mem_firstSubconstSpan
    · exact Q.aplusMat_mem Ψ
    · exact Q.aminusMat_mem Ψ

end QPolyData

/-! ## Complete reducibility inside a module -/

/-- **Lemma 1.2 (iii)**, relative form: a property closed under `0`, sums and scalar
multiples that holds on every irreducible `T(x)`-submodule of a `T(x)`-module `Z` holds on
`Z`.  (Same induction as `le_irredSpan_of_isStable`, keeping the pieces inside `Z`.) -/
theorem forall_mem_of_irreducible_le {G : SimpleGraph X} {x : X} {P : (X → ℂ) → Prop}
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b)) :
    ∀ (n : ℕ) (Z : Submodule ℂ (X → ℂ)), Module.finrank ℂ ↥Z ≤ n →
      IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra Z →
      (∀ U : Submodule ℂ (X → ℂ),
        IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra U → U ≤ Z →
          ∀ u ∈ U, P u) →
      ∀ v ∈ Z, P v := by
  intro n
  induction n with
  | zero =>
    intro Z hfin _ _ v hv
    have hZ : Z = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    rw [hZ, Submodule.mem_bot] at hv
    rw [hv]; exact h0
  | succ n ih =>
    intro Z hfin hZ hU
    by_cases hbot : Z = ⊥
    · intro v hv
      rw [hbot, Submodule.mem_bot] at hv
      rw [hv]; exact h0
    by_cases hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra Z
    · exact hU Z hirr le_rfl
    obtain ⟨U, hUZ, hUstab, hUne, hUZne⟩ :
        ∃ U : Submodule ℂ (X → ℂ), U ≤ Z ∧
          IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra U ∧ U ≠ ⊥ ∧ U ≠ Z := by
      by_contra h
      refine hirr ⟨hZ, hbot, fun U hUZ hUstab hUne => ?_⟩
      by_contra hUZne
      exact h ⟨U, hUZ, hUstab, hUne, hUZne⟩
    have hUfin : Module.finrank ℂ ↥U < Module.finrank ℂ ↥Z :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hUZ hUZne)
    set Z₁ : Submodule ℂ (X → ℂ) := Z ⊓ orthCompl U with hZ₁def
    have hZ₁stab : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra Z₁ :=
      isStable_inf' hZ (isStable_orthCompl (fun a ha =>
        StarMemClass.star_mem (s := subconstituentAlgebra (𝕜 := ℂ) G x) ha) hUstab)
    have hZ₁ne : Z₁ ≠ Z := by
      obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUne
      intro hEq
      have huZ : u ∈ Z₁ := hEq ▸ hUZ huU
      have huorth : u ∈ orthCompl U := (Submodule.mem_inf.mp huZ).2
      exact hu0 (star_dotProduct_self_eq_zero (mem_orthCompl.mp huorth u huU))
    have hZ₁fin : Module.finrank ℂ ↥Z₁ < Module.finrank ℂ ↥Z :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left hZ₁ne)
    intro v hv
    obtain ⟨h, hhU, horth⟩ := exists_orthogonal_decomp (W := U) v
    have hvsub : v - h ∈ Z₁ := by
      refine Submodule.mem_inf.mpr ⟨Submodule.sub_mem _ hv (hUZ hhU), ?_⟩
      exact fun u hu => horth u hu
    have h1 : P h := ih U (by omega) hUstab
      (fun U' h' hle => hU U' h' (hle.trans hUZ)) h hhU
    have h2 : P (v - h) := ih Z₁ (by omega) hZ₁stab
      (fun U' h' hle => hU U' h' (hle.trans inf_le_left)) _ hvsub
    have := hadd _ _ h1 h2
    rwa [add_sub_cancel] at this

/-- An irreducible `T(x)`-submodule of `T(x)v`, for `v ∈ E*ᵢV`, has `E*ᵢU ≠ 0` (otherwise
`U ⊥ v`, hence `U ⊥ T(x)v ⊇ U`). -/
theorem subconstImage_ne_bot_of_le_cyclicModule {G : SimpleGraph X} {x : X} {i : ℕ}
    {v : X → ℂ} (hv : subconst (𝕜 := ℂ) G x i *ᵥ v = v) {U : Submodule ℂ (X → ℂ)}
    (hU : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra U)
    (hUle : U ≤ cyclicModule G x v) : subconstImage (𝕜 := ℂ) G x i U ≠ ⊥ := by
  intro hbot
  have hvo : v ∈ orthCompl U := by
    intro u hu
    rw [← hv, ← selfAdj_star_dotProduct (star_subconst (𝕜 := ℂ) G x i)]
    have hm : subconst (𝕜 := ℂ) G x i *ᵥ u ∈ subconstImage (𝕜 := ℂ) G x i U :=
      mem_matImage.2 ⟨u, hu, rfl⟩
    rw [hbot, Submodule.mem_bot] at hm
    rw [hm, star_zero, zero_dotProduct]
  have hle : cyclicModule G x v ≤ orthCompl U :=
    DRGData.qe_cyclicModule_le_of_isStable (isStable_orthCompl_subconstituent hU.1) hvo
  have h : U ≤ U ⊓ orthCompl U := le_inf le_rfl (hUle.trans hle)
  rw [cr_inf_orthCompl_eq_bot] at h
  exact hU.2.1 (le_bot_iff.mp h)

/-! ## Lemma 39.4 -/

namespace QPolyData

variable {G : SimpleGraph X} {x : X} {D : ℕ} {Y : DRGData G x D} (Q : QPolyData Y)

/-- For `v ∈ T(x)ŷ` with `y ∈ Γ(x)`, `E*₁v = Cŷ` for some `C ∈ E*₁T(x)E*₁`. -/
theorem exists_e1TE1_of_mem_cyclicModule {y : X} (hy : G.dist x y = 1) {v : X → ℂ}
    (hv : v ∈ cyclicModule G x (Pi.single y 1)) :
    ∃ C ∈ QPolyData.e1TE1 (G := G) (x := x),
      subconst (𝕜 := ℂ) G x 1 *ᵥ v = C *ᵥ (Pi.single y 1 : X → ℂ) := by
  have hy1 : subconst (𝕜 := ℂ) G x 1 *ᵥ (Pi.single y 1 : X → ℂ) = Pi.single y 1 := by
    rw [DRGData.subconst_mulVec_single]; simp [hy]
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a, ha, rfl⟩ := hv
    refine ⟨subconst (𝕜 := ℂ) G x 1 * a * subconst (𝕜 := ℂ) G x 1,
      Submodule.subset_span ⟨a, ha, rfl⟩, ?_⟩
    rw [← mulVec_mulVec, hy1, mulVec_mulVec]
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨C, hC, hCa⟩ := ha
    obtain ⟨C', hC', hCb⟩ := hb
    exact ⟨C + C', Submodule.add_mem _ hC hC', by rw [mulVec_add, hCa, hCb, add_mulVec]⟩
  | smul c a _ ha =>
    obtain ⟨C, hC, hCa⟩ := ha
    exact ⟨c • C, Submodule.smul_mem _ _ hC, by rw [mulVec_smul, hCa, Matrix.smul_mulVec]⟩

include Q in
/-- `A⁺ ∈ T(x)`. -/
theorem aplusMat_mem_T (Ψ : ℂ) :
    aplusMat G x D Ψ ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
  Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
    raisingInv_mem (subconst_mem_T 2)) (Q.distMatrix_mem_T 2)) (subconst_mem_T 1))
    (Subalgebra.smul_mem _ (subconst_mem_T 1) _)

include Q in
/-- `A⁻ ∈ T(x)`. -/
theorem aminusMat_mem_T (Ψ : ℂ) :
    aminusMat Y Ψ ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra := by
  have hA : Y.tildeA ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (subconst_mem_T 1) adj_mem_T) (subconst_mem_T 1)
  have hJ : Y.tildeJ ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (subconst_mem_T 1) Q.allOnes_mem_T)
      (subconst_mem_T 1)
  exact Subalgebra.add_mem _ (Subalgebra.sub_mem _ (Subalgebra.mul_mem _ hA (Q.aplusMat_mem_T Ψ))
    (Subalgebra.smul_mem _ (subconst_mem_T 1) _)) (Subalgebra.smul_mem _
      (Subalgebra.sub_mem _ (Subalgebra.sub_mem _ hJ hA) (subconst_mem_T 1)) _)

include Q in
/-- For `y ∈ Γ(x)` and `C ∈ E*₁T(x)E*₁`, `Cŷ ∈ T(y)x̂`: by the Fact it suffices to treat
`J̃ŷ = Ax̂`, `E*₁ŷ = E*₀(y)Ax̂`, `Ãŷ = E*₁(y)Ax̂`, `A⁺ŷ = δ⁺₁₁(x,y) = δ⁺₁₁(y,x) = A⁺(y)x̂`
and `A⁻ŷ = δ⁻₁₁(x,y) = δ⁻₁₁(y,x) = A⁻(y)x̂` (Lemmas 38.2, 39.1–39.3). -/
theorem mulVec_single_mem_of_mem_e1TE1 (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) {C : Matrix X X ℂ} (hC : C ∈ QPolyData.e1TE1 (G := G) (x := x)) :
    C *ᵥ (Pi.single y 1 : X → ℂ) ∈ cyclicModule G y (Pi.single x 1) := by
  have hdy : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hy
  have hdy' : G.dist y x = 1 := by rw [SimpleGraph.dist_comm]; exact hdy
  set H' := cyclicModule G y (Pi.single x (1 : ℂ)) with hH'
  have hT : ∀ a ∈ (subconstituentAlgebra (𝕜 := ℂ) G y).toSubalgebra,
      a *ᵥ (Pi.single x (1 : ℂ) : X → ℂ) ∈ H' := fun a ha => Submodule.subset_span ⟨a, ha, rfl⟩
  set Ψ := psiXY G x D y with hΨdef
  have hΨ : ∀ v, G.Adj x v → psiXY G x D v = Ψ := fun v hv =>
    Q.psiXY_eq_of_adj_of_adj h5 hthin hv hy
  set Qy := Q.rebase y with hQy
  set Ψ' := psiXY G y D x with hΨ'def
  have hΨ' : ∀ v, G.Adj y v → psiXY G y D v = Ψ' := fun v hv =>
    Qy.psiXY_eq_of_adj_of_adj h5 hthin hv hy.symm
  rw [Q.e1TE1_eq_span_aplus_aminus (hthin x) Ψ] at hC
  induction hC using Submodule.span_induction with
  | mem C hC =>
    rcases hC with rfl | rfl | rfl | rfl | rfl
    · -- `J̃ŷ = Ax̂`
      have e : Y.tildeJ *ᵥ (Pi.single y 1 : X → ℂ) = adj (𝕜 := ℂ) G *ᵥ Pi.single x 1 := by
        funext u
        rw [mulVec_single_one_apply, mulVec_single_one_apply, DRGData.tildeJ_apply, adj_apply,
          hdy, ← SimpleGraph.dist_eq_one_iff_adj, SimpleGraph.dist_comm]
        simp
      rw [e]; exact hT _ adj_mem_T
    · -- `E*₁ŷ = E*₀(y)Ax̂`
      have e : subconst (𝕜 := ℂ) G x 1 *ᵥ (Pi.single y 1 : X → ℂ)
          = (subconst (𝕜 := ℂ) G y 0 * adj (𝕜 := ℂ) G) *ᵥ Pi.single x 1 := by
        funext u
        rw [mulVec_single_one_apply, mulVec_single_one_apply, Matrix.mul_apply,
          Finset.sum_eq_single u]
        · rw [subconst_apply, subconst_apply, adj_apply]
          by_cases hu : u = y
          · subst hu; simp [hdy, hy.symm]
          · have : G.dist y u ≠ 0 := fun h => hu
              (eq_of_dist_eq_zero Y.connected h).symm
            simp [hu, this]
        · intro b _ hb; simp [subconst_apply, Ne.symm hb]
        · simp
      rw [e]; exact hT _ (Subalgebra.mul_mem _ (subconst_mem_T 0) adj_mem_T)
    · -- `Ãŷ = E*₁(y)Ax̂`
      have e : Y.tildeA *ᵥ (Pi.single y 1 : X → ℂ)
          = (subconst (𝕜 := ℂ) G y 1 * adj (𝕜 := ℂ) G) *ᵥ Pi.single x 1 := by
        funext u
        rw [mulVec_single_one_apply, mulVec_single_one_apply, Matrix.mul_apply,
          Finset.sum_eq_single u, DRGData.tildeA_apply, subconst_apply, adj_apply]
        · simp only [SimpleGraph.dist_eq_one_iff_adj, hy, ↓reduceIte]
          by_cases h1 : G.Adj x u <;> by_cases h2 : G.Adj y u <;>
            simp [h1, h2, G.adj_comm u y, G.adj_comm u x]
        · intro b _ hb; simp [subconst_apply, Ne.symm hb]
        · simp
      rw [e]; exact hT _ (Subalgebra.mul_mem _ (subconst_mem_T 1) adj_mem_T)
    · -- `A⁺ŷ = A⁺(y)x̂`
      have e : aplusMat G x D Ψ *ᵥ (Pi.single y 1 : X → ℂ)
          = aplusMat G y D Ψ' *ᵥ Pi.single x 1 := by
        funext u
        rw [mulVec_single_one_apply, mulVec_single_one_apply, Q.aplusMat_apply h5 hthin hΨ,
          Qy.aplusMat_apply h5 hthin hΨ']
        simp only [hdy, hdy', ↓reduceIte]
        rw [Q.deltaPlusComp_one_swap h5 hthin hy]
      rw [e]; exact hT _ (Qy.aplusMat_mem_T Ψ')
    · -- `A⁻ŷ = A⁻(y)x̂`
      have e : aminusMat Y Ψ *ᵥ (Pi.single y 1 : X → ℂ)
          = aminusMat (Y.rebase y) Ψ' *ᵥ Pi.single x 1 := by
        funext u
        rw [mulVec_single_one_apply, mulVec_single_one_apply, Q.aminusMat_apply h5 hthin hΨ,
          Qy.aminusMat_apply h5 hthin hΨ']
        simp only [hdy, hdy', ↓reduceIte]
        rw [Q.deltaMinus11_swap h5 hthin hy]
      rw [e]; exact hT _ (Qy.aminusMat_mem_T Ψ')
  | zero => rw [zero_mulVec]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mulVec]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [Matrix.smul_mulVec]; exact Submodule.smul_mem _ _ ha

include Q in
/-- `T(x)ŷ ⊆ T(y)x̂` for `y ∈ Γ(x)`: every irreducible `T(x)`-submodule `U` of `T(x)ŷ` is
thin with endpoint `r ≤ 1` (`subconstImage_ne_bot_of_le_cyclicModule`), so `U = Mw₀` for
`w₀ ∈ E*_rU` (Lemma 10.1); `w₀` is a multiple of `x̂` (`r = 0`) or `w₀ = Cŷ` with
`C ∈ E*₁T(x)E*₁` (`r = 1`), and both lie in `T(y)x̂`, which contains `M`. -/
theorem cyclicModule_single_le (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) :
    cyclicModule G x (Pi.single y 1) ≤ cyclicModule G y (Pi.single x 1) := by
  have hdy : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hy
  have hy1 : subconst (𝕜 := ℂ) G x 1 *ᵥ (Pi.single y 1 : X → ℂ) = Pi.single y 1 := by
    rw [DRGData.subconst_mulVec_single]; simp [hdy]
  set H' := cyclicModule G y (Pi.single x (1 : ℂ)) with hH'
  have hstabH' : IsStable (subconstituentAlgebra (𝕜 := ℂ) G y).toSubalgebra H' :=
    DRGData.qe_isStable_cyclicModule _
  intro v hv
  refine forall_mem_of_irreducible_le (P := (· ∈ H')) H'.zero_mem (fun a b => H'.add_mem) _
    (cyclicModule G x (Pi.single y 1)) le_rfl (DRGData.qe_isStable_cyclicModule _) ?_ v hv
  intro U hU hUle u hu
  have hstab := hU.1
  have hthinU := hthin x U hU
  obtain ⟨r, hr⟩ := exists_isEndpoint_of_irreducible hU
  have hr1 : r ≤ 1 := by
    by_contra hr1
    exact subconstImage_ne_bot_of_le_cyclicModule hy1 hU hUle (hr.2 1 (by omega))
  obtain ⟨d, hdiam⟩ := exists_isDiameter_of_irreducible hstab hU hr
  obtain ⟨w₀, hw₀, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr.1
  obtain ⟨q, -, rfl⟩ := exists_aeval_of_mem hstab hU hthinU hr hdiam
    (hasThinA_thinScalarA hstab hthinU) (hasThinX_thinScalarX hstab hthinU) hw₀ hw₀ne hu
  have hAq : Polynomial.aeval (adj (𝕜 := ℂ) G) q
      ∈ (subconstituentAlgebra (𝕜 := ℂ) G y).toSubalgebra := by
    rw [Polynomial.aeval_eq_sum_range]
    exact Subalgebra.sum_mem _ fun i _ =>
      Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (adj_mem_T (G := G) (x := y)) _) _
  refine hstabH' _ hAq _ ?_
  obtain ⟨v₀, hv₀U, rfl⟩ := mem_matImage.mp hw₀
  interval_cases r
  · rw [subconst_zero_mulVec_eq Y]
    exact Submodule.smul_mem _ _ (DRGData.qe_mem_cyclicModule _)
  · obtain ⟨C, hC, hCeq⟩ := exists_e1TE1_of_mem_cyclicModule hdy (hUle hv₀U)
    rw [hCeq]
    exact Q.mulVec_single_mem_of_mem_e1TE1 h5 hthin hy hC

include Q in
/-- **Lemma 39.4** (`tyx-equals-txy`): if `Γ` is `Q`-polynomial, thin with respect to every
vertex and `D ≥ 5`, then `T(y)x̂ = T(x)ŷ` for adjacent `x`, `y`.

Faithful to the notes (`D ≥ 5` is the hypothesis `h5`; `QPolyData` is the `Q`-polynomial
structure with base vertex `x`, and `Q.rebase y` moves it to `y`).  The proof follows the
notes, including the step that the notes spell out since commit 8638e9c: `T(x)ŷ ⊆ M x̂ + M E*₁T(x)E*₁ŷ`
and, by the Fact (`e1TE1_eq_span_aplus_aminus`), `E*₁T(x)E*₁ŷ` is spanned by `Ax̂`,
`E*₀(y)Ax̂`, `E*₁(y)Ax̂`, `A⁺(y)x̂`, `A⁻(y)x̂`, all in `T(y)x̂` (`cyclicModule_single_le`); the
other inclusion is the same statement at base `y`. -/
theorem cyclicModule_single_eq (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) :
    cyclicModule G y (Pi.single x 1) = cyclicModule G x (Pi.single y 1) :=
  le_antisymm ((Q.rebase y).cyclicModule_single_le h5 hthin hy.symm)
    (Q.cyclicModule_single_le h5 hthin hy)

end QPolyData

end Terwilliger
