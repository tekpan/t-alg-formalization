/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.Notes.TwoVertex38
import Terwilliger.EndpointOne

/-!
# Lectures 33–37: completions

* **Lemma 32.2** (`action-on-estar1v-new`) (i) and (iv);
* **Lemma 33.2** (i), (ii) as equalities of subspaces;
* **Lemma 33.3** (ii) without the neighbour hypothesis, (iii) and (iv);
* **Lemma 33.4** (iii) as an equality `E*₁TE*₁ = Span(E*₁, J̃, Ã, Ã², …)` and the
  commutativity of `E*₁TE*₁` (corollary of (iv));
* the unlabelled claim after Theorem 35.1 (lecture 37): for `Γ` thin with respect to `x`,
  `E*₁TE*₁ = Span(J̃, E*₁, Ã, Ã², Ã³)`;
* **Lemma 34.1 (ii)** (`E*_hv*` in terms of `v⁺_h`, `v⁻_h`);
* **Lemma 34.2** (i), (ii) as equalities (exported from the proof of
  `QPolyData.cyclicModule_of_endpoint_one`) and the missing `dim E*_DTv ≤ 1` of (iii);
* **Definition 36.1** claim: `r(W) = 0 ⟺ r*(W) = 0 ⟺ W` is the trivial module;
* **Conjectures 36.2, 36.3** as `Prop`s (no proof);
* **Example 37.1**: `αA + βI` is a generalized adjacency matrix, and for a
  distance-regular graph every generalized adjacency matrix has this form.

Notation: `E*_i = subconst G x i`, `Ã = Y.tildeA`, `J̃ = Y.tildeJ`, `θ*_i = Y.thetaNat i`.
-/

set_option linter.unusedSectionVars false

open scoped Classical
open Matrix

noncomputable section

namespace Terwilliger

variable {X : Type*} [Fintype X] [DecidableEq X]

namespace DRGData

variable {G : SimpleGraph X} {x : X} {D : ℕ}

/-! ## Lemma 33.3 -/

/-- The base vertex of `DRGData` has a neighbour (the diameter is at least `3`). -/
theorem exists_adj_base (Y : DRGData G x D) : ∃ y, G.Adj x y := by
  obtain ⟨a, b, hab⟩ := Y.diamExact
  have hD := Y.hD
  have hne : a ≠ b := by
    rintro rfl
    rw [SimpleGraph.dist_self] at hab
    omega
  obtain ⟨z, hz⟩ : ∃ z, z ≠ x := by
    by_cases hax : a = x
    · exact ⟨b, fun h => hne (hax.trans h.symm)⟩
    · exact ⟨a, hax⟩
  have hdz : G.dist x z ≠ 0 := by
    intro h0
    rcases (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable).mp h0 with hh | hh
    · exact hz hh.symm
    · exact hh (Y.connected x z)
  obtain ⟨y, hy⟩ := exists_dist_eq_of_dist_eq (G := G) Y.connected (a := x) (b := z) rfl
    (i := 1) (by omega)
  exact ⟨y, SimpleGraph.dist_eq_one_iff_adj.mp hy⟩

/-- **Lemma 33.3 (ii)** (`EAE`), first equation, without a chosen neighbour:
`J̃Ã = a₁J̃`.  (`tildeJ_mul_tildeA` takes a neighbour `y` of `x` and writes `a₁` as
`anum G x y 1`; here `a₁ = aval G x 1`.) -/
theorem tildeJ_mul_tildeA_aval (Y : DRGData G x D) :
    Y.tildeJ * Y.tildeA = (aval G x 1 : ℂ) • Y.tildeJ := by
  obtain ⟨y, hy⟩ := Y.exists_adj_base
  rw [Y.tildeJ_mul_tildeA hy,
    aval_eq_anum (Y.drg x) (SimpleGraph.dist_eq_one_iff_adj.mpr hy)]

/-- **Lemma 33.3 (ii)** (`EAE`), second equation, without a chosen neighbour:
`ÃJ̃ = a₁J̃`. -/
theorem tildeA_mul_tildeJ_aval (Y : DRGData G x D) :
    Y.tildeA * Y.tildeJ = (aval G x 1 : ℂ) • Y.tildeJ := by
  obtain ⟨y, hy⟩ := Y.exists_adj_base
  rw [Y.tildeA_mul_tildeJ hy,
    aval_eq_anum (Y.drg x) (SimpleGraph.dist_eq_one_iff_adj.mpr hy)]

/-- `E*₁A₂E*₁ = J̃ − Ã − E*₁` (two vertices of `Γ(x)` are at distance `0`, `1` or `2`).
Used for Lemma 33.3 (iv). -/
theorem subconst_one_distMatrix_two_subconst_one (Y : DRGData G x D) :
    subconst (𝕜 := ℂ) G x 1 * distMatrix (𝕜 := ℂ) G 2 * subconst (𝕜 := ℂ) G x 1
      = Y.tildeJ - Y.tildeA - subconst (𝕜 := ℂ) G x 1 := by
  ext u v
  rw [subconst_mul_mul_subconst_apply2, Matrix.sub_apply, Matrix.sub_apply, tildeJ_apply,
    tildeA_apply, Terwilliger.subconst_apply, distMatrix_apply]
  by_cases hu : G.dist x u = 1
  · by_cases hv : G.dist x v = 1
    · have h2 : G.dist u v ≤ 2 := by
        have h := Y.connected.dist_triangle (u := u) (v := x) (w := v)
        have hc : G.dist u x = G.dist x u := SimpleGraph.dist_comm
        omega
      have hadj : G.Adj u v ↔ G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.symm
      have heq : u = v ↔ G.dist u v = 0 :=
        ⟨fun h => h ▸ SimpleGraph.dist_self, fun h => Y.connected.dist_eq_zero_iff.mp h⟩
      simp only [hu, hv, if_true, hadj, heq]
      interval_cases h : G.dist u v <;> norm_num
    · rcases eq_or_ne u v with rfl | h <;> simp [hu, hv, *]
  · rcases eq_or_ne u v with rfl | h <;> simp [hu, *]

end DRGData

namespace QPolyData

variable {G : SimpleGraph X} {x : X} {D : ℕ} {Y : DRGData G x D} (Q : QPolyData Y)

include Q in
theorem card_ne_zero_base : (Fintype.card X : ℂ) ≠ 0 := by
  haveI : Nonempty X := ⟨x⟩
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- **Lemma 33.3 (iii)** (`EAE`): `E*₁E₀E*₁ = |X|⁻¹J̃`. -/
theorem subconst_one_E_zero_subconst_one :
    subconst (𝕜 := ℂ) G x 1 * Q.E 0 * subconst (𝕜 := ℂ) G x 1
      = (Fintype.card X : ℂ)⁻¹ • Y.tildeJ := by
  have hE : Q.E 0 = (Fintype.card X : ℂ)⁻¹ • allOnes := by
    rw [← Q.E_zero, inv_smul_smul₀ Q.card_ne_zero_base]
  rw [hE, Matrix.mul_smul, Matrix.smul_mul]
  rfl

/-- **Lemma 33.3 (iv)** (`EAE`):
`E*₁E₁E*₁ = |X|⁻¹((θ*₀ − θ*₂)E*₁ + (θ*₁ − θ*₂)Ã + θ*₂J̃)`, where `|X|E₁ = Σ θ*_hA_h`
(`Q.E_one`). -/
theorem subconst_one_E_one_subconst_one :
    subconst (𝕜 := ℂ) G x 1 * Q.E 1 * subconst (𝕜 := ℂ) G x 1
      = (Fintype.card X : ℂ)⁻¹ • ((Y.thetaNat 0 - Y.thetaNat 2) • subconst (𝕜 := ℂ) G x 1
          + (Y.thetaNat 1 - Y.thetaNat 2) • Y.tildeA + Y.thetaNat 2 • Y.tildeJ) := by
  have hE : Q.E 1 = (Fintype.card X : ℂ)⁻¹ • Y.E1m := by
    rw [← Q.E_one, inv_smul_smul₀ Q.card_ne_zero_base]
  have hD := Y.hD
  have h3 := DRGData.Fe_mul_E1m_eq_three (Y := Y) Y.connected Y.diamAll (j := 1) le_rfl
    (by omega)
  simp only [Nat.sub_self, Nat.reduceAdd] at h3
  rw [distMatrix_zero G Y.connected, distMatrix_one] at h3
  rw [hE, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have e0 : Y.Fe * 1 * subconst (𝕜 := ℂ) G x 1 = subconst (𝕜 := ℂ) G x 1 := by
    rw [mul_one, DRGData.Fe, subconst_mul_self]
  have e1 : Y.Fe * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1 = Y.tildeA := rfl
  have e2 : Y.Fe * distMatrix (𝕜 := ℂ) G 2 * subconst (𝕜 := ℂ) G x 1
      = Y.tildeJ - Y.tildeA - subconst (𝕜 := ℂ) G x 1 :=
    Y.subconst_one_distMatrix_two_subconst_one
  rw [show subconst (𝕜 := ℂ) G x 1 * Y.E1m * subconst (𝕜 := ℂ) G x 1
      = Y.Fe * Y.E1m * subconst (𝕜 := ℂ) G x 1 from rfl, h3, e0, e1, e2]
  module

/-! ## Lemma 33.4 -/

include Q in
/-- **Lemma 33.4 (iii)** (`E1TE1`), as an equality:
`E*₁T(x)E*₁ = Span(E*₁, J̃, Ã, Ã², Ã³, …)`.  The notes write the list as
`J̃, E*₁, Ã, Ã², …`; the powers start at `Ã¹` (`Ã⁰ = I` is not in `E*₁TE*₁`, it plays the
role of the unit `E*₁` of `E*₁TE*₁`).  The inclusion `⊆` is
`QPolyData.sandwich_mem_firstSubconstSpan` (from `QPolyData.e1star_te1star_span`); `⊇` is
proved here. -/
theorem e1TE1_eq_firstSubconstSpan :
    QPolyData.e1TE1 (G := G) (x := x) = Y.firstSubconstSpan := by
  have hmem : ∀ M ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra,
      subconst (𝕜 := ℂ) G x 1 * M * subconst (𝕜 := ℂ) G x 1
        ∈ QPolyData.e1TE1 (G := G) (x := x) :=
    fun M hM => Submodule.subset_span ⟨M, hM, rfl⟩
  have hEE := subconst_mul_self (𝕜 := ℂ) G x 1
  apply le_antisymm
  · rw [QPolyData.e1TE1, Submodule.span_le]
    rintro _ ⟨M, hM, rfl⟩
    exact Q.sandwich_mem_firstSubconstSpan hM
  · rw [DRGData.firstSubconstSpan, Submodule.span_le]
    rintro M (⟨n, -, rfl⟩ | hM)
    · have hA : Y.tildeA ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
        Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (subconst_mem_T 1) adj_mem_T)
          (subconst_mem_T 1)
      have hl : subconst (𝕜 := ℂ) G x 1 * Y.tildeA = Y.tildeA := by
        rw [DRGData.tildeA, ← mul_assoc, ← mul_assoc, hEE]
      have hr : Y.tildeA * subconst (𝕜 := ℂ) G x 1 = Y.tildeA := by
        rw [DRGData.tildeA, mul_assoc, hEE]
      have hl' : subconst (𝕜 := ℂ) G x 1 * Y.tildeA ^ (n + 1) = Y.tildeA ^ (n + 1) := by
        rw [pow_succ', ← mul_assoc, hl]
      have hr' : Y.tildeA ^ (n + 1) * subconst (𝕜 := ℂ) G x 1 = Y.tildeA ^ (n + 1) := by
        rw [pow_succ, mul_assoc, hr]
      have e : subconst (𝕜 := ℂ) G x 1 * Y.tildeA ^ (n + 1) * subconst (𝕜 := ℂ) G x 1
          = Y.tildeA ^ (n + 1) := by
        rw [hl', hr']
      have := hmem _ (Subalgebra.pow_mem _ hA (n + 1))
      rwa [e] at this
    · rcases hM with rfl | hM
      · exact hmem _ Q.allOnes_mem_T
      · rw [Set.mem_singleton_iff] at hM
        subst hM
        have := hmem _ (subconst_mem_T 1)
        rwa [hEE, hEE] at this

include Q in
/-- **Lemma 33.4 (iv)** (`E1TE1`), the consequence "hence commutative": `E*₁T(x)E*₁` is
commutative.  (The symmetry is `QPolyData.e1star_te1star_transpose`; the product of two
elements of `E*₁TE*₁` is again in it, so it is symmetric, and `(PQ)ᵀ = QᵀPᵀ = QP`.) -/
theorem e1star_te1star_comm {a b : Matrix X X ℂ}
    (ha : a ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra)
    (hb : b ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra) :
    (subconst (𝕜 := ℂ) G x 1 * a * subconst (𝕜 := ℂ) G x 1)
        * (subconst (𝕜 := ℂ) G x 1 * b * subconst (𝕜 := ℂ) G x 1)
      = (subconst (𝕜 := ℂ) G x 1 * b * subconst (𝕜 := ℂ) G x 1)
        * (subconst (𝕜 := ℂ) G x 1 * a * subconst (𝕜 := ℂ) G x 1) := by
  have hab : a * subconst (𝕜 := ℂ) G x 1 * b ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ha (subconst_mem_T 1)) hb
  have e : (subconst (𝕜 := ℂ) G x 1 * a * subconst (𝕜 := ℂ) G x 1)
        * (subconst (𝕜 := ℂ) G x 1 * b * subconst (𝕜 := ℂ) G x 1)
      = subconst (𝕜 := ℂ) G x 1 * (a * subconst (𝕜 := ℂ) G x 1 * b)
        * subconst (𝕜 := ℂ) G x 1 := by
    calc _ = subconst (𝕜 := ℂ) G x 1 * a
          * (subconst (𝕜 := ℂ) G x 1 * subconst (𝕜 := ℂ) G x 1) * b
          * subconst (𝕜 := ℂ) G x 1 := by simp only [mul_assoc]
      _ = _ := by rw [subconst_mul_self]; simp only [mul_assoc]
  have h := Q.e1star_te1star_transpose hab
  rw [← e] at h
  rw [← h, Matrix.transpose_mul, Q.e1star_te1star_transpose ha, Q.e1star_te1star_transpose hb]

include Q in
/-- Lecture 37, unlabelled claim (after Theorem 35.1, `dim5`): if every irreducible
`T(x)`-module is thin, then `E*₁T(x)E*₁ = Span(J̃, E*₁, Ã, Ã², Ã³)`.  The proof uses the
nonzero polynomial `p` of degree `≤ 4` with `p(Ã)(E*₁ − k⁻¹J̃) = 0` constructed for
Theorem 35.1 (ii) (`QPolyData.exists_annihilator_aux5D`). -/
theorem e1TE1_eq_span_tildeA_cube (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W) :
    QPolyData.e1TE1 (G := G) (x := x)
      = Submodule.span ℂ ({Y.tildeJ, subconst (𝕜 := ℂ) G x 1, Y.tildeA, Y.tildeA ^ 2,
          Y.tildeA ^ 3} : Set (Matrix X X ℂ)) := by
  rw [Q.e1TE1_eq_firstSubconstSpan]
  set S := Submodule.span ℂ ({Y.tildeJ, subconst (𝕜 := ℂ) G x 1, Y.tildeA, Y.tildeA ^ 2,
    Y.tildeA ^ 3} : Set (Matrix X X ℂ)) with hS
  apply le_antisymm
  · obtain ⟨p, hp, hdeg, hann⟩ := Q.exists_annihilator_aux5D hthin
    obtain ⟨-, -, hpowJ⟩ := Q.tildeJA_aux5D
    have hJ : Y.tildeJ ∈ S := Submodule.subset_span (by simp)
    have hE : subconst (𝕜 := ℂ) G x 1 ∈ S := Submodule.subset_span (by simp)
    have hA1 : Y.tildeA ∈ S := Submodule.subset_span (by simp)
    have hA2 : Y.tildeA ^ 2 ∈ S := Submodule.subset_span (by simp)
    have hA3 : Y.tildeA ^ 3 ∈ S := Submodule.subset_span (by simp)
    have h1 : Y.tildeA ^ 1 * subconst (𝕜 := ℂ) G x 1 = Y.tildeA ^ 1 :=
      DRGData.tildeA_pow_succ_mul_e1star Y 0
    have h2 : Y.tildeA ^ 2 * subconst (𝕜 := ℂ) G x 1 = Y.tildeA ^ 2 :=
      DRGData.tildeA_pow_succ_mul_e1star Y 1
    have h3 : Y.tildeA ^ 3 * subconst (𝕜 := ℂ) G x 1 = Y.tildeA ^ 3 :=
      DRGData.tildeA_pow_succ_mul_e1star Y 2
    have hP : ∀ i : Fin 4, Y.tildeA ^ (i : ℕ) * Pm_aux5D Y ∈ S := by
      intro i
      have e : Y.tildeA ^ (i : ℕ) * Pm_aux5D Y
          = Y.tildeA ^ (i : ℕ) * subconst (𝕜 := ℂ) G x 1
            - ((valency G x : ℂ)⁻¹ * (aval G x 1 : ℂ) ^ (i : ℕ)) • Y.tildeJ := by
        rw [Pm_aux5D, Matrix.mul_sub, Matrix.mul_smul, hpowJ, smul_smul]
      rw [e]
      refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ hJ)
      fin_cases i
      · show Y.tildeA ^ 0 * subconst (𝕜 := ℂ) G x 1 ∈ S
        rw [pow_zero, one_mul]
        exact hE
      · show Y.tildeA ^ 1 * subconst (𝕜 := ℂ) G x 1 ∈ S
        rw [h1, pow_one]
        exact hA1
      · show Y.tildeA ^ 2 * subconst (𝕜 := ℂ) G x 1 ∈ S
        rw [h2]
        exact hA2
      · show Y.tildeA ^ 3 * subconst (𝕜 := ℂ) G x 1 ∈ S
        rw [h3]
        exact hA3
    have hPS : ∀ n : ℕ, Y.tildeA ^ n * Pm_aux5D Y ∈ S := by
      intro n
      refine (Submodule.span_le.mpr ?_) (pow_mul_mem_span_aux5D hp hdeg hann n)
      rintro _ ⟨i, rfl⟩
      exact hP i
    rw [DRGData.firstSubconstSpan, Submodule.span_le]
    rintro M (⟨n, -, rfl⟩ | hM)
    · have heq : Y.tildeA ^ (n + 1)
          = ((valency G x : ℂ)⁻¹ * (aval G x 1 : ℂ) ^ (n + 1)) • Y.tildeJ
            + Y.tildeA ^ (n + 1) * Pm_aux5D Y := by
        calc Y.tildeA ^ (n + 1) = Y.tildeA ^ (n + 1) * subconst (𝕜 := ℂ) G x 1 :=
              (DRGData.tildeA_pow_succ_mul_e1star Y n).symm
          _ = Y.tildeA ^ (n + 1) * ((valency G x : ℂ)⁻¹ • Y.tildeJ + Pm_aux5D Y) := by
              rw [← e1_eq_aux5D]
          _ = _ := by
              rw [Matrix.mul_add, Matrix.mul_smul, hpowJ, smul_smul, mul_comm]
      show Y.tildeA ^ (n + 1) ∈ S
      rw [heq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hJ) (hPS (n + 1))
    · rcases hM with rfl | rfl
      · exact hJ
      · exact hE
  · rw [hS, Submodule.span_le]
    intro M hM
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl | rfl | rfl | rfl
    · exact tildeJ_mem_firstSubconstSpan
    · exact subconst_mem_firstSubconstSpan
    · exact tildeA_mem_firstSubconstSpan
    · exact Submodule.subset_span (Or.inl ⟨1, Set.mem_univ _, rfl⟩)
    · exact Submodule.subset_span (Or.inl ⟨2, Set.mem_univ _, rfl⟩)

end QPolyData

/-! ## Lemma 33.2 as equalities -/

namespace DRGData

variable {G : SimpleGraph X} {x : X} {D : ℕ}

/-- **Lemma 33.2 (i)** (`eonemmstar`), as an equality of subspaces:
`E*₁MM* = E*₁M + E*₁E₀M* + E*₁E₁M*`, with `E*₁MM*` the span of the products `E*₁mn`
(`m ∈ M`, `n ∈ M*`) and, as in `Rspan`, `J = |X|E₀` and `E1m = |X|E₁` in place of `E₀`,
`E₁`.  The inclusion `⊆` is `DRGData.eonemmstar` (same hypotheses: the dual eigenvalues are
distinct and the intersection numbers do not depend on the base vertex). -/
theorem Rspan_eq_span_mul (Y : DRGData G x D) (hbi : IntersectionNumbersIndependent G)
    (hθ : Function.Injective Y.thetaStar) :
    Rspan Y = Submodule.span ℂ
      {P | ∃ m ∈ MbSub G, ∃ n ∈ NbSub G x, P = Y.Fe * m * n} := by
  have hA : ∀ i, distMatrix (𝕜 := ℂ) G i ∈ MbSub G := fun i =>
    distMatrix_mem_boseMesner (x := x) Y.connected Y.drg hbi i
  apply le_antisymm
  · have h1 : ∀ m ∈ MbSub G, ∀ n ∈ NbSub G x,
        Y.Fe * m * n ∈ Submodule.span ℂ {P | ∃ m ∈ MbSub G, ∃ n ∈ NbSub G x, P = Y.Fe * m * n} :=
      fun m hm n hn => Submodule.subset_span ⟨m, hm, n, hn, rfl⟩
    have hJ : Y.Jm ∈ MbSub G := by
      rw [DRGData.Jm]
      exact Submodule.sum_mem _ fun i _ => hA i
    have hE : Y.E1m ∈ MbSub G := by
      rw [DRGData.E1m]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hA i)
    refine sup_le (sup_le ?_ ?_) ?_
    · refine leftMulSpan_le fun b hb => ?_
      have h := h1 b hb 1 (Subalgebra.one_mem (dualBoseMesner (𝕜 := ℂ) G x))
      rwa [Matrix.mul_one] at h
    · exact leftMulSpan_le fun n hn => h1 _ hJ n hn
    · exact leftMulSpan_le fun n hn => h1 _ hE n hn
  · rw [Submodule.span_le]
    rintro _ ⟨m, hm, n, hn, rfl⟩
    have hle : NbSub G x ≤ (Rspan Y).comap (LinearMap.mulLeft ℂ (Y.Fe * m)) := by
      rw [NbSub_eq_span Y.diam, Submodule.span_le]
      rintro _ ⟨h, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
      exact eonemmstar Y.connected hbi hθ Y.diamAll hm h
    have h := Submodule.mem_comap.mp (hle hn)
    rwa [LinearMap.mulLeft_apply] at h

end DRGData

namespace QPolyData

variable {G : SimpleGraph X} {x : X} {D : ℕ} {Y : DRGData G x D} (Q : QPolyData Y)

/-- **Lemma 33.2 (ii)** (`eonemmstar`), as an equality of subspaces:
`E₁M*M = E₁M* + E₁E*₀M + E₁E*₁M` (`Q.Delta` is the right-hand side; the inclusion `⊆` is
`QPolyData.E_one_mul_mem_Delta`). -/
theorem Delta_eq_span_mul :
    Q.Delta = Submodule.span ℂ {P | ∃ n ∈ NbSub G x, ∃ m ∈ MbSub G, P = Q.E 1 * n * m} := by
  apply le_antisymm
  · have h1 : ∀ n ∈ NbSub G x, ∀ m ∈ MbSub G,
        Q.E 1 * n * m ∈ Submodule.span ℂ {P | ∃ n ∈ NbSub G x, ∃ m ∈ MbSub G,
          P = Q.E 1 * n * m} :=
      fun n hn m hm => Submodule.subset_span ⟨n, hn, m, hm, rfl⟩
    refine sup_le (sup_le ?_ ?_) ?_
    · refine leftMulSpan_le fun b hb => ?_
      have h := h1 b hb 1 (Subalgebra.one_mem (boseMesner (𝕜 := ℂ) G))
      rwa [Matrix.mul_one] at h
    · exact leftMulSpan_le fun m hm => h1 _ (subconst_mem_NbSub G x 0) m hm
    · exact leftMulSpan_le fun m hm => h1 _ (subconst_mem_NbSub G x 1) m hm
  · rw [Submodule.span_le]
    rintro _ ⟨n, hn, m, hm, rfl⟩
    exact Q.E_one_mul_mem_Delta hn hm

end QPolyData

/-! ## Lemma 32.2 (i), (iv) -/

namespace DRGData

variable {G : SimpleGraph X} {x : X} {D : ℕ}

/-- The entries of `E*_sAE*_tA_mv`: `[∂(x,z) = s] Σ_u #{w ∼ z | ∂(x,w) = t, ∂(w,u) = m} v(u)`. -/
theorem subconst_adj_subconst_distMatrix_mulVec_apply (s t m : ℕ) (v : X → ℂ) (z : X) :
    (subconst (𝕜 := ℂ) G x s *ᵥ (adj (𝕜 := ℂ) G *ᵥ (subconst (𝕜 := ℂ) G x t
        *ᵥ (distMatrix (𝕜 := ℂ) G m *ᵥ v)))) z
      = (if G.dist x z = s then (1 : ℂ) else 0) * ∑ u,
          ((Finset.univ.filter fun w => G.Adj z w ∧ G.dist x w = t ∧ G.dist w u = m).card : ℂ)
            * v u := by
  have hA : ∀ y : X → ℂ, (adj (𝕜 := ℂ) G *ᵥ y) z
      = ∑ w, (if G.Adj z w then (1 : ℂ) else 0) * y w := fun y => rfl
  rw [qe_subconst_mulVec_apply, hA]
  congr 1
  simp_rw [qe_subconst_mulVec_apply, qe_distMatrix_mulVec_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h1 : G.Adj z w <;> by_cases h2 : G.dist x w = t <;>
    by_cases h3 : G.dist w u = m <;> simp [h1, h2, h3]

theorem eq_zero_of_subconst_one_fixed {v : X → ℂ} (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v)
    {u : X} (hu : ¬ G.dist x u = 1) : v u = 0 := by
  have h := congrFun hv1 u
  rw [qe_subconst_mulVec_apply, if_neg hu, zero_mul] at h
  exact h.symm

/-- **Lemma 32.2 (i)** (`action-on-estar1v-new`): `RE*_iA_{i−1}v = c_iE*_{i+1}A_iv`, i.e.
`Rv⁺_i = c_iv⁺_{i+1}` (`qe_vplus`), for `i ≥ 1`.  Only `v ∈ E*₁V` is used (the notes take
`v ∈ (E*₁V)_new`); the proof counts, for `u ∈ Γ(x)` and `∂(x,z) = i + 1`, the neighbours `w`
of `z` with `∂(u,w) = i − 1` (`c_i` of them if `∂(u,z) = i`, none otherwise), instead of the
notes' recurrence for `Ã_i`. -/
theorem raising_mulVec_qe_vplus (Y : DRGData G x D) (hbi : IntersectionNumbersIndependent G)
    {v : X → ℂ} (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) {i : ℕ} (hi : 1 ≤ i) :
    raising (𝕜 := ℂ) G x D *ᵥ qe_vplus (G := G) (x := x) v i
      = (cval G x i : ℂ) • qe_vplus (G := G) (x := x) v (i + 1) := by
  have hfix : subconst (𝕜 := ℂ) G x i *ᵥ qe_vplus (G := G) (x := x) v i
      = qe_vplus (G := G) (x := x) v i := by
    rw [qe_vplus, Matrix.mulVec_mulVec, subconst_mul_self]
  rw [raising_mulVec_eq Y.diam hfix]
  ext z
  simp only [qe_vplus, Nat.add_sub_cancel]
  rw [Pi.smul_apply, smul_eq_mul, subconst_adj_subconst_distMatrix_mulVec_apply,
    qe_subconst_mulVec_apply, qe_distMatrix_mulVec_apply]
  by_cases hz : G.dist x z = i + 1
  swap
  · simp [hz]
  rw [if_pos hz, one_mul, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : G.dist x u = 1
  swap
  · rw [eq_zero_of_subconst_one_fixed hv1 hu]
    simp
  have hzu_le : i ≤ G.dist u z := by
    have h := Y.connected.dist_triangle (u := x) (v := u) (w := z)
    omega
  by_cases hzu : G.dist z u = i
  · rw [if_pos hzu, one_mul]
    congr 1
    have hset : (Finset.univ.filter fun w => G.Adj z w ∧ G.dist x w = i ∧ G.dist w u = i - 1)
        = Finset.univ.filter fun w => G.dist u w + 1 = i ∧ G.Adj z w := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hzw, -, hwu⟩
        refine ⟨?_, hzw⟩
        rw [SimpleGraph.dist_comm]
        omega
      · rintro ⟨hwu, hzw⟩
        have h1 : G.dist w u = i - 1 := by
          rw [SimpleGraph.dist_comm]
          omega
        refine ⟨hzw, ?_, h1⟩
        have h2 := Y.connected.dist_triangle (u := x) (v := u) (w := w)
        have h3 := TwoVertex.dist_le_of_adj Y.connected hzw x
        omega
    have hc : cval G x i = cnum G u z i := by
      rw [← (hbi u x i).2.2]
      exact cval_eq_cnum (Y.drg u) (by rw [SimpleGraph.dist_comm]; exact hzu)
    rw [hset, hc, cnum]
  · rw [if_neg hzu, zero_mul, mul_zero]
    have hempty : (Finset.univ.filter fun w => G.Adj z w ∧ G.dist x w = i ∧ G.dist w u = i - 1)
        = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro w - ⟨hzw, -, hwu⟩
      have h1 := Y.connected.dist_triangle (u := z) (v := w) (w := u)
      have h2 : G.dist z w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hzw
      have h3 : G.dist u z = G.dist z u := SimpleGraph.dist_comm
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]

/-- **Lemma 32.2 (iv)** (`action-on-estar1v-new`): `LE*_iA_{i+1}v = b_iE*_{i−1}A_iv`, i.e.
`Lv⁻_i = b_iv⁻_{i−1}` (`qe_vminus`), for `1 ≤ i ≤ D` (the notes: `1 ≤ i ≤ D − 1`).  Only
`v ∈ E*₁V` is used; the proof counts neighbours as for (i). -/
theorem lowering_mulVec_qe_vminus (Y : DRGData G x D) (hbi : IntersectionNumbersIndependent G)
    {v : X → ℂ} (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) {i : ℕ} (hi : 1 ≤ i) (hiD : i ≤ D) :
    lowering (𝕜 := ℂ) G x D *ᵥ qe_vminus (G := G) (x := x) v i
      = (bval G x i : ℂ)
          • (subconst (𝕜 := ℂ) G x (i - 1) *ᵥ (distMatrix (𝕜 := ℂ) G i *ᵥ v)) := by
  have hfix : subconst (𝕜 := ℂ) G x i *ᵥ qe_vminus (G := G) (x := x) v i
      = qe_vminus (G := G) (x := x) v i := by
    rw [qe_vminus, Matrix.mulVec_mulVec, subconst_mul_self]
  rw [lowering_mulVec_eq hi hiD hfix]
  ext z
  simp only [qe_vminus]
  rw [Pi.smul_apply, smul_eq_mul, subconst_adj_subconst_distMatrix_mulVec_apply,
    qe_subconst_mulVec_apply, qe_distMatrix_mulVec_apply]
  by_cases hz : G.dist x z = i - 1
  swap
  · simp [hz]
  rw [if_pos hz, one_mul, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : G.dist x u = 1
  swap
  · rw [eq_zero_of_subconst_one_fixed hv1 hu]
    simp
  have hzu_le : G.dist z u ≤ i := by
    have h := Y.connected.dist_triangle (u := z) (v := x) (w := u)
    have h' : G.dist z x = G.dist x z := SimpleGraph.dist_comm
    omega
  by_cases hzu : G.dist z u = i
  · rw [if_pos hzu, one_mul]
    congr 1
    have hset : (Finset.univ.filter fun w => G.Adj z w ∧ G.dist x w = i ∧ G.dist w u = i + 1)
        = Finset.univ.filter fun w => G.dist u w = i + 1 ∧ G.Adj z w := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hzw, -, hwu⟩
        refine ⟨?_, hzw⟩
        rw [SimpleGraph.dist_comm]
        exact hwu
      · rintro ⟨hwu, hzw⟩
        have h1 : G.dist w u = i + 1 := by
          rw [SimpleGraph.dist_comm]
          exact hwu
        refine ⟨hzw, ?_, h1⟩
        have h2 := Y.connected.dist_triangle (u := u) (v := x) (w := w)
        have h3 := TwoVertex.dist_le_of_adj Y.connected hzw.symm x
        have h4 : G.dist u x = G.dist x u := SimpleGraph.dist_comm
        omega
    have hb : bval G x i = bnum G u z i := by
      rw [← (hbi u x i).1]
      exact bval_eq_bnum (Y.drg u) (by rw [SimpleGraph.dist_comm]; exact hzu)
    rw [hset, hb, bnum]
  · rw [if_neg hzu, zero_mul, mul_zero]
    have hempty : (Finset.univ.filter fun w => G.Adj z w ∧ G.dist x w = i ∧ G.dist w u = i + 1)
        = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro w - ⟨hzw, -, hwu⟩
      have h1 := Y.connected.dist_triangle (u := w) (v := z) (w := u)
      have h2 : G.dist w z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hzw.symm
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]

end DRGData

/-! ## Lemmas 34.1 and 34.2 -/

/-- Abel summation `Σ_{i<n} fᵢMᵢ = Σ_{i<n} (fᵢ − f_{i+1})(M₀ + ⋯ + Mᵢ) + fₙ(M₀ + ⋯ + M_{n−1})`. -/
theorem abel_sum_matrix (f : ℕ → ℂ) (M : ℕ → Matrix X X ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i • M i
      = ∑ i ∈ Finset.range n, (f i - f (i + 1)) • ∑ j ∈ Finset.range (i + 1), M j
        + f n • ∑ j ∈ Finset.range n, M j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun i => f i • M i) n, ih,
      Finset.sum_range_succ (fun i => (f i - f (i + 1)) • ∑ j ∈ Finset.range (i + 1), M j) n,
      Finset.sum_range_succ M n]
    simp only [smul_add, sub_smul]
    abel

theorem subconst_mulVec_subconst_mulVec' {G : SimpleGraph X} {x : X} (h k : ℕ) (w : X → ℂ) :
    subconst (𝕜 := ℂ) G x h *ᵥ (subconst (𝕜 := ℂ) G x k *ᵥ w)
      = if h = k then subconst (𝕜 := ℂ) G x h *ᵥ w else 0 := by
  rw [Matrix.mulVec_mulVec, subconst_mul_subconst]
  by_cases hk : h = k <;> simp [hk]

namespace QPolyData

variable {G : SimpleGraph X} {x : X} {D : ℕ} {Y : DRGData G x D} (Q : QPolyData Y)

include Q in
/-- **Lemma 34.1 (ii)** (`mvplusmstarvstar`).  For `v ∈ (E*₁V)_new` (here: `E*₁v = v` and
`Σ v = 0`) and `v* = |X|E₁v`,
`E*_hv* = (θ*_{h−1} − θ*_h)E*_hA_{h−1}v − (θ*_h − θ*_{h+1})E*_hA_{h+1}v` for `0 ≤ h ≤ D`.
With natural subtraction `h − 1 = 0` at `h = 0`, where the first coefficient is
`θ*₀ − θ*₀ = 0`, which matches the notes' convention `A_{−1} = O`; `θ*_{D+1} = 0` and
`A_{D+1} = O` as in the notes.  The proof is the notes' Abel summation with
`Ã_iv = E*_{i+1}A_iv − E*_iA_{i+1}v` (`DRGData.qe_tildeAcum_mulVec_eq`, Lemma 34.1 (i)). -/
theorem subconst_mulVec_dualVec {v : X → ℂ} (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v)
    (horth : ∑ z, v z = 0) {h : ℕ} (hh : h ≤ D) :
    subconst (𝕜 := ℂ) G x h *ᵥ ((Fintype.card X : ℂ) • (Q.E 1 *ᵥ v))
      = (Y.thetaNat (h - 1) - Y.thetaNat h)
          • (subconst (𝕜 := ℂ) G x h *ᵥ (distMatrix (𝕜 := ℂ) G (h - 1) *ᵥ v))
        - (Y.thetaNat h - Y.thetaNat (h + 1))
          • (subconst (𝕜 := ℂ) G x h *ᵥ (distMatrix (𝕜 := ℂ) G (h + 1) *ᵥ v)) := by
  have hvs : (Fintype.card X : ℂ) • (Q.E 1 *ᵥ v) = Y.E1m *ᵥ v := by
    rw [← Matrix.smul_mulVec, Q.E_one]
  have key : ∀ i : ℕ, subconst (𝕜 := ℂ) G x h
        *ᵥ ((∑ j ∈ Finset.range (i + 1), distMatrix (𝕜 := ℂ) G j) *ᵥ v)
      = (if h = i + 1 then subconst (𝕜 := ℂ) G x h *ᵥ (distMatrix (𝕜 := ℂ) G i *ᵥ v) else 0)
        - (if h = i then subconst (𝕜 := ℂ) G x h *ᵥ (distMatrix (𝕜 := ℂ) G (i + 1) *ᵥ v)
            else 0) := by
    intro i
    rw [DRGData.qe_tildeAcum_mulVec_eq (G := G) (x := x) Y.connected hv1 horth i,
      Matrix.mulVec_sub, subconst_mulVec_subconst_mulVec', subconst_mulVec_subconst_mulVec']
  rw [hvs, DRGData.E1m, abel_sum_matrix Y.thetaNat (distMatrix (𝕜 := ℂ) G) (D + 1),
    DRGData.thetaNat_of_gt (Y := Y) (Nat.lt_succ_self D), zero_smul, add_zero,
    Matrix.sum_mulVec, Matrix.mulVec_sum]
  simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, key, smul_sub,
    Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single (h - 1)]
    · rcases Nat.eq_zero_or_pos h with rfl | hpos
      · simp
      · rw [if_pos (show h = h - 1 + 1 by omega), Nat.sub_add_cancel hpos]
    · intro i _ hi
      rw [if_neg (show ¬ (h = i + 1) by omega), smul_zero]
    · intro hn
      exact absurd (Finset.mem_range.mpr (by omega)) hn
  · rw [Finset.sum_eq_single h]
    · rw [if_pos rfl]
    · intro i _ hi
      rw [if_neg (show ¬ (h = i) by omega), smul_zero]
    · intro hn
      exact absurd (Finset.mem_range.mpr (by omega)) hn

include Q in
/-- **Lemma 34.2 (i)** (`tv`): `Tv = Mv + M*v*` (`v* = |X|E₁v`; `Usp_aux Y v` is
`Mv + M*(E1m v)` with `E1m = |X|E₁`), for `v ∈ (E*₁V)_new` an eigenvector of `Ã`. -/
theorem cyclicModule_eq_Usp {v : X → ℂ} (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v)
    (horth : ∑ z, v z = 0) (a : ℂ) (hva : Y.tildeA *ᵥ v = a • v) :
    cyclicModule G x v = Usp_aux Y v := by
  apply le_antisymm
  · have hvU : v ∈ Usp_aux Y v := by
      have h := mem_Usp_M_aux Y (v := v) (Subalgebra.one_mem (boseMesner (𝕜 := ℂ) G))
      rwa [Matrix.one_mulVec] at h
    exact DRGData.qe_cyclicModule_le_of_isStable (Q.isStable_Usp_aux hv1 horth a hva) hvU
  · rw [Usp_aux, Submodule.span_le]
    rintro u (⟨m, hm, rfl⟩ | ⟨n, hn, rfl⟩)
    · exact Submodule.subset_span ⟨m, boseMesner_le_subconstituentAlgebra (𝕜 := ℂ) G x hm, rfl⟩
    · refine Submodule.subset_span ⟨n * Y.E1m, Subalgebra.mul_mem _
        (dualBoseMesner_le_subconstituentAlgebra (𝕜 := ℂ) G x hn)
        (boseMesner_le_subconstituentAlgebra (𝕜 := ℂ) G x Q.E1m_mem_MbSub_aux), ?_⟩
      exact (Matrix.mulVec_mulVec _ _ _).symm

include Q in
/-- **Lemma 34.2 (ii)** (`tv`): `Tv = Span{v⁺₁, …, v⁺_D, v⁻₂, …, v⁻_{D−1}}`
(`DRGData.qe_span v`, which lists `v⁺_i` for all `i` and `v⁻_i` for all `i ≥ 2`; the
extra vectors are `0`). -/
theorem cyclicModule_eq_qe_span {v : X → ℂ} (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v)
    (horth : ∑ z, v z = 0) (a : ℂ) (hva : Y.tildeA *ᵥ v = a • v) :
    cyclicModule G x v = DRGData.qe_span (G := G) (x := x) v := by
  apply le_antisymm
  · rw [Q.cyclicModule_eq_Usp hv1 horth a hva]
    exact Q.Usp_le_qe_span_aux hv1 horth a hva
  · rw [DRGData.qe_span, Submodule.span_le]
    rintro w (⟨i, rfl⟩ | ⟨i, -, rfl⟩)
    · refine Submodule.subset_span ⟨subconst (𝕜 := ℂ) G x i * distMatrix (𝕜 := ℂ) G (i - 1),
        Subalgebra.mul_mem _ (subconst_mem_T i) (Q.distMatrix_mem_T _), ?_⟩
      rw [DRGData.qe_vplus, Matrix.mulVec_mulVec]
    · refine Submodule.subset_span ⟨subconst (𝕜 := ℂ) G x i * distMatrix (𝕜 := ℂ) G (i + 1),
        Subalgebra.mul_mem _ (subconst_mem_T i) (Q.distMatrix_mem_T _), ?_⟩
      rw [DRGData.qe_vminus, Matrix.mulVec_mulVec]

include Q in
/-- **Lemma 34.2 (iii)** (`tv`), last part: `dim E*_DTv ≤ 1` (since `v⁻_D = E*_DA_{D+1}v = 0`).
The other parts of (iii) are in `QPolyData.cyclicModule_of_endpoint_one`. -/
theorem finrank_subconstImage_diam_cyclicModule_le_one {v : X → ℂ}
    (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) (horth : ∑ z, v z = 0) (a : ℂ)
    (hva : Y.tildeA *ᵥ v = a • v) :
    Module.finrank ℂ (subconstImage (𝕜 := ℂ) G x D (cyclicModule G x v)) ≤ 1 := by
  rw [Q.cyclicModule_eq_qe_span hv1 horth a hva]
  have hm : DRGData.qe_vminus (G := G) (x := x) v D = 0 := by
    rw [DRGData.qe_vminus, distMatrix_eq_zero_of_lt Y.diamAll (Nat.lt_succ_self D),
      Matrix.zero_mulVec, Matrix.mulVec_zero]
  refine le_trans (Submodule.finrank_mono
    (DRGData.qe_subconstImage_qe_span_le (G := G) (x := x) (by have := Y.hD; omega))) ?_
  rw [hm, Set.pair_comm, Submodule.span_insert_zero]
  exact DRGData.qe_finrank_span_singleton_le_one _

end QPolyData

/-! ## Definition 36.1: endpoint `0` and dual endpoint `0` -/

namespace QPolyData

variable {G : SimpleGraph X} {x : X} {D : ℕ} {Y : DRGData G x D} (Q : QPolyData Y)

/-- `E*₀w = w(x)x̂`. -/
theorem subconst_zero_mulVec_eq (Y : DRGData G x D) (w : X → ℂ) :
    subconst (𝕜 := ℂ) G x 0 *ᵥ w = w x • (Pi.single x 1 : X → ℂ) := by
  funext z
  rw [DRGData.qe_subconst_mulVec_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases hz : z = x
  · subst hz
    simp
  · have h : G.dist x z ≠ 0 := fun h => hz (Y.connected.dist_eq_zero_iff.mp h).symm
    simp [hz, h]

include Q in
theorem single_mem_of_apply_ne_zero {W : Submodule ℂ (X → ℂ)}
    (hW : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W) {u : X → ℂ}
    (hu : u ∈ W) (hux : u x ≠ 0) : (Pi.single x 1 : X → ℂ) ∈ W := by
  have h := hW _ (subconst_mem_T 0) u hu
  rw [subconst_zero_mulVec_eq Y u] at h
  have h' := W.smul_mem (u x)⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hux, one_smul] at h'

theorem single_mem_trivialModule_base :
    (Pi.single x 1 : X → ℂ) ∈ trivialModule (𝕜 := ℂ) G x := by
  have h := mulVec_single_mem_trivialModule (𝕜 := ℂ) G x
    (Subalgebra.one_mem (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra)
  rwa [Matrix.one_mulVec] at h

theorem trivialModule_ne_bot_base : trivialModule (𝕜 := ℂ) G x ≠ ⊥ := by
  intro h
  have hs := single_mem_trivialModule_base (G := G) (x := x)
  rw [h, Submodule.mem_bot] at hs
  simpa using congrFun hs x

include Q in
theorem eq_trivialModule_of_single_mem {W : Submodule ℂ (X → ℂ)}
    (hW : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hx : (Pi.single x 1 : X → ℂ) ∈ W) : W = trivialModule (𝕜 := ℂ) G x :=
  (hW.2.2 _ (DRGData.qe_cyclicModule_le_of_isStable hW.1 hx)
    (isStable_trivialModule (𝕜 := ℂ) G x) trivialModule_ne_bot_base).symm

include Q in
/-- **Definition 36.1** (`dual-endpoint`), the claim `r(W) = 0 ⟺ W` trivial: an irreducible
`T(x)`-module has endpoint `0` iff it is the trivial module `T(x)x̂`. -/
theorem isEndpoint_zero_iff {W : Submodule ℂ (X → ℂ)}
    (hW : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W) :
    IsEndpoint (𝕜 := ℂ) G x W 0 ↔ W = trivialModule (𝕜 := ℂ) G x := by
  constructor
  · rintro ⟨hne, -⟩
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨w, hw, rfl⟩ := mem_matImage.mp hu
    rw [subconst_zero_mulVec_eq Y w] at hu0
    have hwx : w x ≠ 0 := fun h => hu0 (by rw [h, zero_smul])
    exact Q.eq_trivialModule_of_single_mem hW (Q.single_mem_of_apply_ne_zero hW.1 hw hwx)
  · rintro rfl
    refine ⟨?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    intro h
    have hm : subconst (𝕜 := ℂ) G x 0 *ᵥ (Pi.single x 1 : X → ℂ)
        ∈ subconstImage (𝕜 := ℂ) G x 0 (trivialModule (𝕜 := ℂ) G x) :=
      mem_matImage.2 ⟨_, single_mem_trivialModule_base, rfl⟩
    rw [h, Submodule.mem_bot, subconst_zero_mulVec_eq Y] at hm
    simpa using congrFun hm x

include Q in
/-- **Definition 36.1** (`dual-endpoint`), the claim `r*(W) = 0 ⟺ W` trivial: an irreducible
`T(x)`-module has dual endpoint `0` (`E₀W ≠ 0`) iff it is the trivial module. -/
theorem isDualEndpoint_zero_iff {W : Submodule ℂ (X → ℂ)}
    (hW : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W) :
    DRGData.IsDualEndpoint W Q.E 0 ↔ W = trivialModule (𝕜 := ℂ) G x := by
  have hE0 : Q.E 0 = (Fintype.card X : ℂ)⁻¹ • allOnes := by
    rw [← Q.E_zero, inv_smul_smul₀ Q.card_ne_zero_base]
  have happ : ∀ (w : X → ℂ) (z : X),
      (Q.E 0 *ᵥ w) z = (Fintype.card X : ℂ)⁻¹ * ∑ v, w v := by
    intro w z
    rw [hE0, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    simp [Matrix.mulVec, dotProduct]
  have hET : Q.E 0 ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
    boseMesner_le_subconstituentAlgebra (𝕜 := ℂ) G x (Q.E_mem 0)
  constructor
  · rintro ⟨hne, -⟩
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨w, hw, rfl⟩ := mem_matImage.mp hu
    have hEw : Q.E 0 *ᵥ w ∈ W := hW.1 _ hET w hw
    have hx : (Q.E 0 *ᵥ w) x ≠ 0 := by
      intro h
      rw [happ] at h
      apply hu0
      funext z
      rw [happ, Pi.zero_apply]
      exact h
    exact Q.eq_trivialModule_of_single_mem hW (Q.single_mem_of_apply_ne_zero hW.1 hEw hx)
  · rintro rfl
    refine ⟨?_, fun i hi => absurd hi (Fin.not_lt_zero i)⟩
    intro h
    have hm : Q.E 0 *ᵥ (Pi.single x 1 : X → ℂ) ∈ matImage (Q.E 0) (trivialModule (𝕜 := ℂ) G x) :=
      mem_matImage.2 ⟨_, single_mem_trivialModule_base, rfl⟩
    rw [h, Submodule.mem_bot] at hm
    have h1 := congrFun hm x
    have hsum : ∑ v, (Pi.single x (1 : ℂ) : X → ℂ) v = 1 := by simp
    rw [happ, hsum, mul_one, Pi.zero_apply] at h1
    exact inv_ne_zero Q.card_ne_zero_base h1

end QPolyData

/-! ## Conjectures 36.2 and 36.3 -/

/-- **Conjecture 36.2** (`unimodality`), stated, not proved.  For a `Q`-polynomial
distance-regular graph of diameter `D ≥ 3` (`QPolyData`), a vertex `x` and an irreducible
`T(x)`-module `W` with endpoint `r`, diameter `d`, dual endpoint `r*` and dual diameter `d*`:
(i) `d = d*`; (ii) `1 = dim E*_rW ≤ ⋯ ≤ dim E*_sW ≥ ⋯ ≥ dim E*_{r+d}W` for some
`r ≤ s ≤ r + d`; (iii) the same for `dim E_{r*}W, …, dim E_{r*+d*}W`.  The dual diameter
`d*` is written out: `E_iW ≠ 0` exactly for `r* ≤ i ≤ r* + d*`. -/
def UnimodalityConjecture : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (G : SimpleGraph X) (x : X) (D : ℕ)
    (Y : DRGData G x D) (Q : QPolyData Y) (W : Submodule ℂ (X → ℂ)),
    IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W →
    ∀ r d : ℕ, IsEndpoint (𝕜 := ℂ) G x W r → IsDiameter (𝕜 := ℂ) G x W r d →
    ∀ (rs : Fin (D + 1)) (ds : ℕ), DRGData.IsDualEndpoint W Q.E rs →
      ((∀ i : Fin (D + 1), (rs : ℕ) ≤ i → (i : ℕ) ≤ rs + ds → matImage (Q.E i) W ≠ ⊥) ∧
        (∀ i : Fin (D + 1), matImage (Q.E i) W ≠ ⊥ → (rs : ℕ) ≤ i ∧ (i : ℕ) ≤ rs + ds)) →
      let e : ℕ → ℕ := fun i => Module.finrank ℂ (subconstImage (𝕜 := ℂ) G x i W)
      let f : ℕ → ℕ := fun i =>
        if h : i ≤ D then Module.finrank ℂ (matImage (Q.E ⟨i, Nat.lt_succ_of_le h⟩) W) else 0
      d = ds ∧
      (∃ s, r ≤ s ∧ s ≤ r + d ∧ e r = 1 ∧ (∀ i, r ≤ i → i < s → e i ≤ e (i + 1)) ∧
        (∀ i, s ≤ i → i < r + d → e (i + 1) ≤ e i)) ∧
      (∃ s, (rs : ℕ) ≤ s ∧ s ≤ rs + ds ∧ f rs = 1 ∧ (∀ i, (rs : ℕ) ≤ i → i < s → f i ≤ f (i + 1)) ∧
        (∀ i, s ≤ i → i < rs + ds → f (i + 1) ≤ f i))

/-- **Conjecture 36.3** (`not-thin`), stated, not proved.  For a `Q`-polynomial
distance-regular graph of diameter `D ≥ 3`, a vertex `x` and an irreducible `T(x)`-module `W`
with endpoint `1`, the following are equivalent:
(i) `dim E*₁W, …, dim E*_DW` is `1, 2, …, 2, 1`;
(ii) for `0 ≠ v ∈ E*₁W` and `v* = |X|E₁v`, the vectors `v, Av, A₂v, …, A_{D−2}v`,
`v*, A*v*, A*₂v*, …, A*_{D−2}v*` form a basis of `W`;
(iv) for `0 ≠ v ∈ E*₁W`, the vectors `v⁺₁, …, v⁺_D, v⁻₂, …, v⁻_{D−1}`
(`v⁺_i = E*_iA_{i−1}v`, `v⁻_i = E*_iA_{i+1}v`) form a basis of `W`.
(The notes number the items (i), (ii), (iv); in (ii) they write `0 ≠ v ∈ E*_iW`, which we
read as `E*₁W`, the only level where `v⁺₁ = v`.)  "Basis" is linear independence plus
spanning `W`; (ii), (iv) are stated for every such `v`. -/
def NotThinConjecture : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (G : SimpleGraph X) (x : X) (D : ℕ)
    (Y : DRGData G x D) (Q : QPolyData Y) (W : Submodule ℂ (X → ℂ)),
    IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W →
    IsEndpoint (𝕜 := ℂ) G x W 1 →
    let c1 : Prop := ∀ i : ℕ, 1 ≤ i → i ≤ D →
      Module.finrank ℂ (subconstImage (𝕜 := ℂ) G x i W) = if i = 1 ∨ i = D then 1 else 2
    let c2 : Prop := ∀ v ∈ subconstImage (𝕜 := ℂ) G x 1 W, v ≠ 0 →
      let vs : X → ℂ := (Fintype.card X : ℂ) • (Q.E 1 *ᵥ v)
      let b : Fin (D - 1) ⊕ Fin (D - 1) → X → ℂ := fun k => match k with
        | Sum.inl i => distMatrix (𝕜 := ℂ) G i *ᵥ v
        | Sum.inr i => Q.dualA ⟨i, by have := i.isLt; omega⟩ *ᵥ vs
      LinearIndependent ℂ b ∧ Submodule.span ℂ (Set.range b) = W
    let c4 : Prop := ∀ v ∈ subconstImage (𝕜 := ℂ) G x 1 W, v ≠ 0 →
      let b : Fin D ⊕ Fin (D - 2) → X → ℂ := fun k => match k with
        | Sum.inl i => DRGData.qe_vplus (G := G) (x := x) v ((i : ℕ) + 1)
        | Sum.inr i => DRGData.qe_vminus (G := G) (x := x) v ((i : ℕ) + 2)
      LinearIndependent ℂ b ∧ Submodule.span ℂ (Set.range b) = W
    (c1 ↔ c2) ∧ (c1 ↔ c4)

/-! ## Example 37.1 -/

namespace DRGData

variable {G : SimpleGraph X} {x : X} {D : ℕ}

/-- **Example 37.1** (`generalized-adjacency`), first part: every `αA + βI` is a
generalized adjacency matrix (in the sense of `IsGeneralizedAdjacency`, Definition 37.1).
Since notes commit 8638e9c the example says "any matrix of the form `αA + βI`" (formerly "any
nonzero"), matching Definition 37.1, which now allows `B = O`. -/
theorem isGeneralizedAdjacency_smul_adj_add (α β : ℂ) :
    IsGeneralizedAdjacency G (α • adj (𝕜 := ℂ) G + β • (1 : Matrix X X ℂ)) := by
  refine ⟨?_, ?_⟩
  · intro u v h
    by_contra hc
    push_neg at hc
    apply h
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, adj_apply, Matrix.one_apply,
      if_neg hc.1, if_neg hc.2]
    simp
  · exact Subalgebra.add_mem _
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_insert _ _)) _)
      (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)

/-- **Example 37.1** (`generalized-adjacency`), second part: for a distance-regular graph
(intersection numbers independent of the base vertex), every generalized adjacency matrix
is `αA + βI`.  The notes' wording "the generalized adjacency matrices are the nonzero
`αA + βI`" is the conjunction of this and `isGeneralizedAdjacency_smul_adj_add`
(`isGeneralizedAdjacency_iff`). -/
theorem exists_smul_adj_add_of_isGeneralizedAdjacency (Y : DRGData G x D)
    (hbi : IntersectionNumbersIndependent G) {B : Matrix X X ℂ}
    (hB : IsGeneralizedAdjacency G B) :
    ∃ α β : ℂ, B = α • adj (𝕜 := ℂ) G + β • (1 : Matrix X X ℂ) := by
  obtain ⟨hsupp, hmem⟩ := hB
  have hD := Y.hD
  have hle : Algebra.adjoin ℂ ({adj (𝕜 := ℂ) G, allOnes (𝕜 := ℂ)} : Set (Matrix X X ℂ))
      ≤ boseMesner (𝕜 := ℂ) G := by
    rw [Algebra.adjoin_le_iff]
    rintro M (rfl | hM)
    · exact Algebra.subset_adjoin (Set.mem_singleton _)
    · rw [Set.mem_singleton_iff] at hM
      subst hM
      rw [← sum_distMatrix (𝕜 := ℂ) G D Y.diamAll]
      exact Subalgebra.sum_mem _ fun i _ =>
        distMatrix_mem_boseMesner (x := x) Y.connected Y.drg hbi i
  have hB' : B ∈ (boseMesner (𝕜 := ℂ) G).toSubmodule := hle hmem
  rw [boseMesner_eq_span_distMatrix (x := x) Y.connected Y.drg hbi D (by omega) Y.diamAll]
    at hB'
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hB'
  have hent : ∀ u v, B u v = c ⟨G.dist u v, Nat.lt_succ_of_le (Y.diamAll u v)⟩ := by
    intro u v
    rw [← hc, Matrix.sum_apply, Finset.sum_eq_single ⟨G.dist u v, Nat.lt_succ_of_le (Y.diamAll u v)⟩]
    · simp [distMatrix_apply]
    · intro i _ hi
      rw [Matrix.smul_apply, distMatrix_apply, if_neg, smul_zero]
      intro h
      exact hi (Fin.ext h.symm)
    · simp
  refine ⟨c ⟨1, by omega⟩, c ⟨0, by omega⟩, ?_⟩
  ext u v
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, adj_apply, Matrix.one_apply]
  by_cases h0 : u = v
  · subst h0
    have e : (⟨G.dist u u, Nat.lt_succ_of_le (Y.diamAll u u)⟩ : Fin (D + 1)) = ⟨0, by omega⟩ :=
      Fin.ext SimpleGraph.dist_self
    rw [hent, e]
    simp
  · by_cases h1 : G.Adj u v
    · have e : (⟨G.dist u v, Nat.lt_succ_of_le (Y.diamAll u v)⟩ : Fin (D + 1))
          = ⟨1, by omega⟩ := Fin.ext (SimpleGraph.dist_eq_one_iff_adj.mpr h1)
      rw [hent, e]
      simp [h1, h0]
    · have hz : B u v = 0 := by
        by_contra hne
        rcases hsupp u v hne with h | h
        exacts [h1 h, h0 h]
      rw [hz]
      simp [h1, h0]

/-- **Example 37.1** (`generalized-adjacency`): for a distance-regular graph, the
generalized adjacency matrices are exactly the matrices `αA + βI` (notes commit 8638e9c:
`B = O` is allowed). -/
theorem isGeneralizedAdjacency_iff (Y : DRGData G x D)
    (hbi : IntersectionNumbersIndependent G) {B : Matrix X X ℂ} :
    IsGeneralizedAdjacency G B ↔
      ∃ α β : ℂ, B = α • adj (𝕜 := ℂ) G + β • (1 : Matrix X X ℂ) := by
  constructor
  · intro hB
    exact Y.exists_smul_adj_add_of_isGeneralizedAdjacency hbi hB
  · rintro ⟨α, β, rfl⟩
    exact isGeneralizedAdjacency_smul_adj_add α β

end DRGData

end Terwilliger
