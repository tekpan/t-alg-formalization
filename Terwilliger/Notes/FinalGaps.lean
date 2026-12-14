/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Terwilliger.Notes.Lectures31to37Extra
import Terwilliger.Notes.Ch14to15
import Terwilliger.Notes.Balanced24to28
import Terwilliger.CubicRelation
import Terwilliger.Hamming
import Terwilliger.Notes.Lecture40

/-!
# Final gaps: Theorems 12.1 (iii) and 27.1, Lemmas 27.1 (iii) and 34.3, lecture 36 duals

This file closes, as far as possible, the last open items of the notes.

## Theorem 12.1 (iii) (`two-thin-modules`): both measures zero

Before notes commit 8638e9c, (iii) was stated for all eigenvalues, and it is false in the case
`m(θ) = m'(θ) = 0`: `two_thin_modules_iii_condition_needed` (the cube `Q₃`, `θ = 3`, where
`p = p' = λ` is forced and `p(3)p'(3) = 9`).  This is the Note that the notes added after
Theorem 12.1 at 8638e9c, whose (iii) now assumes `m(θ) ≠ 0` or `m'(θ) ≠ 0`; that statement is
`two_thin_modules_iii_of_or` (and `two_thin_modules_iii` when both are nonzero).  The general two-dimensional modules used for it are in
`TwoDim`.

## The dual lemmas of lecture 36 (HS memo)

`BandSystem` proves, for any system of orthogonal idempotents `F₀, …, F_N` summing to `1` and a
matrix `B` with `F_iBF_j = 0` for `|i - j| > 1`, the analogues of Lemma 9.1 (`irreducible`) and
Lemma `thin-module-structure`: `band_mem`, `comp_ne_bot_of_between`, `FBF_ne_zero`,
`exists_endpoint_diameter`, `span_wstar`, `linearIndependent_wstar`, `finrank_eq`,
`B_mulVec_wstar`, `thinPoly_aeval_wstar`, `thinPoly_minimal`, `scalars_real`.
`QPolyData.isBandSystem` instantiates it with `F = E` and `B = A*` (Lemma `irreducible`' (i)),
and `QPolyData.isIrreducible_iff` identifies the irreducible modules.  For `T(x)`-modules:
`QPolyData.dual_irreducible` (Lemma `irreducible`' (ii)–(iv)),
`QPolyData.dual_thin_module_structure` (Lemma `thin-module-structure`' (i), (ii), (iiia), (ivb)),
`QPolyData.thin_of_fThin` / `QPolyData.thin_of_dualThinModule` (Corollary `thin-is-dualthin`'
(i)) and `QPolyData.dualDiam_eq_diam` (Corollary `thin-is-dualthin`' (ii)).  The counts of
thin irreducible modules by `(r, r*)` that the notes obtain "by dual argument" are not
formalized.

## Lemma 34.3 (`tv-thin`)

* (i), the converse "`M*v* ⊆ Mv ⇒ Tv` thin": `QPolyData.lemma34_3_i_converse`; both directions:
  `QPolyData.lemma34_3_i_iff`.
* (iv): `QPolyData.lemma34_3_iv` (for a complete irredundant system of representatives of the
  isomorphism classes of irreducible modules of endpoint `1`, `J̃, E*₁, Ã, …, Ã^{ℓ-1}` is a basis
  of `E*₁TE*₁`), `QPolyData.exists_endpoint1_representatives` (such a system exists),
  `QPolyData.lemma34_3_iv_card` (`ℓ` is the number of eigenvalues of `Ã` on `(E*₁V)_new`, and
  `dim E*₁TE*₁ = ℓ + 1`), `QPolyData.lemma34_3_iv_of_eigenvalues` (the eigenvalue form).

## Theorem 27.1 (`p-and-q`) and Lemma 27.1 (iii)

The notes give no proof of Theorem 27.1; they cite the proof of Theorem 2.1 of P. Terwilliger,
*A new inequality for distance-regular graphs*, Discrete Math. 137 (1995) 319–332, together with
Theorem `balanced`.  Only the abstract of that paper could be consulted; the proof of its
Theorem 2.1 was not available, and no argument from the intersection numbers and dual
eigenvalues alone is known to us, so neither (i) ⇒ (cibi1) nor (iii) ⇒ (i) is formalized.
Formalized here:

* the two sides of (cibi1) (`cibiLHS`, `cibiRHS`) and conditions (ii), (iii)
  (`PAndQCondII`, `PAndQCondIII`); (ii) ⇒ (iii) (`pAndQ_ii_imp_iii`);
* the HS memo: (cibi1) is trivial for `i = 1` (`cibi_one`) and, for `i = 2`, equivalent to
  `b₁(θ*₂-θ*₁) + (θ+1)(θ*₀-θ*₁) = 0` (`cibi_two_iff`), which follows from the three-term
  recurrence (`cibi_two`);
* of (i) ⇒ (ii): `θ*₀ ≠ θ*ₕ` for `h ≠ 0` (`pAndQ_i_thetaStar_ne`);
* **Lemma 27.1 (iii)**, restated as "condition (ii) of Theorem 27.1 holds" (`lemma27_1_iii`,
  from `classical_cibi` and `classical_thetaStar_ne`): for classical parameters, (cibi1) holds
  for every `i ≥ 2`, not only `i = 3`.

Not formalized: the equations (cibi1) in (i) ⇒ (ii), and (iii) ⇒ (i) of Theorem 27.1, hence
the conclusion "`Γ` is `Q`-polynomial" of Lemma 27.1 (iii).
-/

set_option linter.unusedSectionVars false

open scoped Classical
open Matrix

noncomputable section

namespace Terwilliger

/-! ## Theorem 12.1 (iii): the case where both measures vanish -/

namespace TwoDim

variable {X : Type*} [Fintype X] [DecidableEq X] {G : SimpleGraph X} {x : X}

/-- A vector supported on the `k`-th subconstituent. -/
theorem subconst_mulVec_of_support {v : X → ℂ} {k : ℕ}
    (h : ∀ u, v u ≠ 0 → G.dist x u = k) (j : ℕ) :
    subconst (𝕜 := ℂ) G x j *ᵥ v = if j = k then v else 0 := by
  funext u
  rw [subconst, mulVec_diagonal]
  by_cases hu : v u = 0
  · split_ifs <;> simp [hu]
  · have := h u hu
    split_ifs with h1 h2 h2 <;> simp_all

variable {v₁ v₂ : X → ℂ} {k : ℕ}
  (h₁ : ∀ u, v₁ u ≠ 0 → G.dist x u = k) (h₂ : ∀ u, v₂ u ≠ 0 → G.dist x u = k + 1)
  (hA₁ : adj (𝕜 := ℂ) G *ᵥ v₁ = v₂) (hA₂ : adj (𝕜 := ℂ) G *ᵥ v₂ = v₁)
  (hne₁ : v₁ ≠ 0) (hne₂ : v₂ ≠ 0)

include h₁ h₂ in
/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `E*_j(αv₁ +
βv₂)` for `v₁`, `v₂` supported on `S_k(x)`, `S_{k+1}(x)`. -/
theorem subconst_mulVec_comb (j : ℕ) (α β : ℂ) :
    subconst (𝕜 := ℂ) G x j *ᵥ (α • v₁ + β • v₂)
      = (if j = k then α else 0) • v₁ + (if j = k + 1 then β else 0) • v₂ := by
  rw [mulVec_add, mulVec_smul, mulVec_smul, subconst_mulVec_of_support h₁,
    subconst_mulVec_of_support h₂]
  split_ifs <;> simp

include hA₁ hA₂ in
/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `A(αv₁ + βv₂) =
βv₁ + αv₂` when `Av₁ = v₂`, `Av₂ = v₁`. -/
theorem adj_mulVec_comb (α β : ℂ) :
    adj (𝕜 := ℂ) G *ᵥ (α • v₁ + β • v₂) = β • v₁ + α • v₂ := by
  rw [mulVec_add, mulVec_smul, mulVec_smul, hA₁, hA₂, add_comm]

/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): membership in
`Span{v₁, v₂}`. -/
theorem mem_pair_iff {u : X → ℂ} :
    u ∈ Submodule.span ℂ {v₁, v₂} ↔ ∃ α β : ℂ, α • v₁ + β • v₂ = u :=
  Submodule.mem_span_pair

/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `αv₁ + βv₂ ∈
Span{v₁, v₂}`. -/
theorem comb_mem (α β : ℂ) : α • v₁ + β • v₂ ∈ Submodule.span ℂ {v₁, v₂} :=
  mem_pair_iff.2 ⟨α, β, rfl⟩

include h₁ h₂ hA₁ hA₂ in
/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `Span{v₁, v₂}`
is a `T(x)`-module. -/
theorem isStable_pair :
    IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra (Submodule.span ℂ {v₁, v₂}) := by
  refine isStable_of_generators (fun v hv => ?_) (fun j v hv => ?_)
  · obtain ⟨α, β, rfl⟩ := mem_pair_iff.1 hv
    rw [adj_mulVec_comb hA₁ hA₂]; exact comb_mem _ _
  · obtain ⟨α, β, rfl⟩ := mem_pair_iff.1 hv
    rw [subconst_mulVec_comb h₁ h₂]; exact comb_mem _ _

include h₁ h₂ in
/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): the vectors of
`E*_j Span{v₁, v₂}`. -/
theorem mem_subconstImage_pair {j : ℕ} {v : X → ℂ}
    (hv : v ∈ subconstImage (𝕜 := ℂ) G x j (Submodule.span ℂ {v₁, v₂})) :
    ∃ α β : ℂ, v = (if j = k then α else 0) • v₁ + (if j = k + 1 then β else 0) • v₂ := by
  obtain ⟨u, hu, rfl⟩ := hv
  obtain ⟨α, β, rfl⟩ := mem_pair_iff.1 hu
  exact ⟨α, β, subconst_mulVec_comb h₁ h₂ j α β⟩

include h₁ h₂ in
/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `E*_j Span{v₁,
v₂} = 0` for `j ≠ k, k+1`. -/
theorem subconstImage_pair_eq_bot {j : ℕ} (hj : j ≠ k) (hj' : j ≠ k + 1) :
    subconstImage (𝕜 := ℂ) G x j (Submodule.span ℂ {v₁, v₂}) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  obtain ⟨α, β, rfl⟩ := mem_subconstImage_pair h₁ h₂ hv
  simp [hj, hj']

include h₁ h₂ in
/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `v₁ ∈ E*_k
Span{v₁, v₂}`. -/
theorem mem_subconstImage_pair_k :
    v₁ ∈ subconstImage (𝕜 := ℂ) G x k (Submodule.span ℂ {v₁, v₂}) := by
  refine ⟨v₁, Submodule.subset_span (by simp), ?_⟩
  show subconst (𝕜 := ℂ) G x k *ᵥ v₁ = v₁
  rw [subconst_mulVec_of_support h₁]; simp

include h₁ h₂ in
/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `v₂ ∈ E*_{k+1}
Span{v₁, v₂}`. -/
theorem mem_subconstImage_pair_k1 :
    v₂ ∈ subconstImage (𝕜 := ℂ) G x (k + 1) (Submodule.span ℂ {v₁, v₂}) := by
  refine ⟨v₂, Submodule.subset_span (by simp), ?_⟩
  show subconst (𝕜 := ℂ) G x (k + 1) *ᵥ v₂ = v₂
  rw [subconst_mulVec_of_support h₂]; simp

include h₁ h₂ hA₁ hA₂ hne₁ hne₂ in
/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `Span{v₁, v₂}`
is an irreducible `T(x)`-module. -/
theorem isIrreducible_pair :
    IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra
      (Submodule.span ℂ {v₁, v₂}) := by
  refine ⟨isStable_pair h₁ h₂ hA₁ hA₂, ?_, ?_⟩
  · intro h
    exact hne₁ ((Submodule.eq_bot_iff _).1 h v₁ (Submodule.subset_span (by simp)))
  · intro U hUW hU hU0
    obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
    obtain ⟨α, β, rfl⟩ := mem_pair_iff.1 (hUW huU)
    have hE : ∀ j, subconst (𝕜 := ℂ) G x j ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
      fun j => subconst_mem_subconstituentAlgebra G x j
    have hAm : adj (𝕜 := ℂ) G ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
      adj_mem_subconstituentAlgebra G x
    have hk := hU _ (hE k) _ huU
    have hk1 := hU _ (hE (k + 1)) _ huU
    rw [subconst_mulVec_comb h₁ h₂] at hk hk1
    simp only [↓reduceIte, show k + 1 ≠ k from by omega, show k ≠ k + 1 from by omega,
      zero_smul, add_zero, zero_add] at hk hk1
    -- one of `v₁`, `v₂` lies in `U`, and then so does the other
    have hboth : v₁ ∈ U ∧ v₂ ∈ U := by
      by_cases hα : α = 0
      · have hβ : β ≠ 0 := by rintro rfl; simp [hα] at hu0
        have h2 : v₂ ∈ U := by
          have := U.smul_mem β⁻¹ hk1
          rwa [smul_smul, inv_mul_cancel₀ hβ, one_smul] at this
        refine ⟨?_, h2⟩
        have := hU _ hAm _ h2
        rwa [hA₂] at this
      · have h1 : v₁ ∈ U := by
          have := U.smul_mem α⁻¹ hk
          rwa [smul_smul, inv_mul_cancel₀ hα, one_smul] at this
        refine ⟨h1, ?_⟩
        have := hU _ hAm _ h1
        rwa [hA₁] at this
    refine le_antisymm hUW ?_
    rw [Submodule.span_le]
    intro z hz
    rcases hz with rfl | rfl
    · exact hboth.1
    · exact hboth.2

include h₁ h₂ in
/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `Span{v₁, v₂}`
is thin. -/
theorem thinModule_pair : ThinModule (𝕜 := ℂ) G x (Submodule.span ℂ {v₁, v₂}) := by
  intro j
  have key : subconstImage (𝕜 := ℂ) G x j (Submodule.span ℂ {v₁, v₂})
      ≤ Submodule.span ℂ {if j = k then v₁ else v₂} := by
    intro v hv
    obtain ⟨α, β, rfl⟩ := mem_subconstImage_pair h₁ h₂ hv
    by_cases hj : j = k
    · subst hj
      simp only [↓reduceIte, show j ≠ j + 1 from by omega, zero_smul, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · simp only [hj, ↓reduceIte, zero_smul, zero_add]
      split_ifs
      · exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · simp
  refine (Submodule.finrank_mono key).trans ?_
  exact (finrank_span_le_card _).trans (by simp)

include h₁ h₂ hne₁ in
/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `Span{v₁, v₂}`
has endpoint `k`. -/
theorem isEndpoint_pair : IsEndpoint (𝕜 := ℂ) G x (Submodule.span ℂ {v₁, v₂}) k := by
  refine ⟨fun h => hne₁ ((Submodule.eq_bot_iff _).1 h v₁ (mem_subconstImage_pair_k h₁ h₂)),
    fun i hi => subconstImage_pair_eq_bot h₁ h₂ (by omega) (by omega)⟩

include h₁ h₂ hne₁ hne₂ in
/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `Span{v₁, v₂}`
has diameter `1`. -/
theorem isDiameter_pair : IsDiameter (𝕜 := ℂ) G x (Submodule.span ℂ {v₁, v₂}) k 1 := by
  refine ⟨fun i hi hi' => ?_, fun i hi => ?_⟩
  · rcases (show i = k ∨ i = k + 1 by omega) with rfl | rfl
    · exact fun h => hne₁ ((Submodule.eq_bot_iff _).1 h v₁ (mem_subconstImage_pair_k h₁ h₂))
    · exact fun h => hne₂ ((Submodule.eq_bot_iff _).1 h v₂ (mem_subconstImage_pair_k1 h₁ h₂))
  · by_contra hc
    exact hi (subconstImage_pair_eq_bot h₁ h₂ (by omega) (by omega))

include h₁ h₂ hA₁ hA₂ in
/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): the
intersection numbers `aᵢ(W)` of `Span{v₁, v₂}` vanish. -/
theorem hasThinA_pair : HasThinA (𝕜 := ℂ) G x (Submodule.span ℂ {v₁, v₂}) k (fun _ => 0) := by
  intro i v hv
  obtain ⟨α, β, rfl⟩ := mem_subconstImage_pair h₁ h₂ hv
  rw [adj_mulVec_comb hA₁ hA₂, subconst_mulVec_comb h₁ h₂]
  by_cases hi : i = 0
  · subst hi; simp
  · by_cases hi1 : i = 1
    · subst hi1; simp
    · simp [hi, hi1]

include h₁ h₂ hA₁ hA₂ in
/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `x₁(W) = 1` for
`Span{v₁, v₂}`. -/
theorem hasThinX_pair :
    HasThinX (𝕜 := ℂ) G x (Submodule.span ℂ {v₁, v₂}) k (fun i => if i = 1 then 1 else 0) := by
  intro i v hi hv
  obtain ⟨α, β, rfl⟩ := mem_subconstImage_pair h₁ h₂ hv
  rw [adj_mulVec_comb hA₁ hA₂, subconst_mulVec_comb h₁ h₂, adj_mulVec_comb hA₁ hA₂,
    subconst_mulVec_comb h₁ h₂]
  by_cases hi1 : i = 1
  · subst hi1; simp
  · by_cases hi2 : i = 2
    · subst hi2; simp
    · simp [show k + i - 1 ≠ k from by omega, show k + i - 1 ≠ k + 1 from by omega]

end TwoDim

namespace CubeCex

/-- The vertex set of the cube `Q₃ = H(3,2)`. -/
abbrev V := Fin 3 → Bool

/-- The base vertex `x = 000`. -/
def x₀ : V := ![false, false, false]
/-- The base vertex `y = 100`, adjacent to `x`. -/
def y₀ : V := ![true, false, false]

/-- Integer adjacency matrix of `Q₃`. -/
def aZ (u v : V) : ℤ := if hammingDist u v = 1 then 1 else 0
/-- `w = ê(010) - ê(001)` (integer coordinates). -/
def wZ (u : V) : ℤ :=
  if u = ![false, true, false] then 1 else if u = ![false, false, true] then -1 else 0
/-- `w' = ê(110) - ê(101)` (integer coordinates). -/
def w'Z (u : V) : ℤ :=
  if u = ![true, true, false] then 1 else if u = ![true, false, true] then -1 else 0

/-- The vector `w = ê(010) - ê(001)`, lying in `E₁*(x)V` and `E₂*(y)V`. -/
def w : V → ℂ := fun u => (wZ u : ℂ)
/-- The vector `w' = ê(110) - ê(101)`, lying in `E₂*(x)V` and `E₁*(y)V`. -/
def w' : V → ℂ := fun u => (w'Z u : ℂ)

/-- The module `W = W' = span{w, w'}`. -/
def W : Submodule ℂ (V → ℂ) := Submodule.span ℂ {w, w'}

/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): the adjacency
matrix of `Q₃` is the cast of the integer matrix `aZ`. -/
theorem adj_eq : adj (𝕜 := ℂ) (hammingGraph 3) = (Matrix.of aZ).map (Int.castRingHom ℂ) := by
  ext u v
  simp only [adj, Matrix.of_apply, Matrix.map_apply, aZ, adj_iff_hammingDist_eq_one]
  split_ifs <;> simp

/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): computing `A f`
on `Q₃` over `ℤ`. -/
theorem adj_mulVec_intCast (f g : V → ℤ) (h : ∀ u, (Matrix.of aZ *ᵥ f) u = g u) :
    adj (𝕜 := ℂ) (hammingGraph 3) *ᵥ (fun u => (f u : ℂ)) = fun u => (g u : ℂ) := by
  funext u
  rw [adj_eq]
  have := RingHom.map_mulVec (Int.castRingHom ℂ) (Matrix.of aZ) f u
  rw [h u] at this
  simpa [Function.comp_def] using this.symm

/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `Aw = w'` on
`Q₃`. -/
theorem adj_w : adj (𝕜 := ℂ) (hammingGraph 3) *ᵥ w = w' :=
  adj_mulVec_intCast wZ w'Z (by decide)

/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `Aw' = w` on
`Q₃`. -/
theorem adj_w' : adj (𝕜 := ℂ) (hammingGraph 3) *ᵥ w' = w :=
  adj_mulVec_intCast w'Z wZ (by decide)

/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `A𝟙 = 3·𝟙` on
`Q₃`. -/
theorem adj_one : adj (𝕜 := ℂ) (hammingGraph 3) *ᵥ (fun _ => (1 : ℂ)) = (3 : ℂ) • fun _ => 1 := by
  have := adj_mulVec_intCast (fun _ => 1) (fun _ => 3) (by decide)
  simp only [Int.cast_one] at this
  rw [this]; funext u; simp

/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): support of an
integer vector on `Q₃` in a sphere. -/
theorem support_of_intCast {f : V → ℤ} {z : V} {k : ℕ} (h : ∀ u, f u ≠ 0 → hammingDist z u = k) :
    ∀ u, (fun u => (f u : ℂ)) u ≠ 0 → (hammingGraph 3).dist z u = k := by
  intro u hu
  rw [hammingGraph_dist]
  exact h u (fun h0 => hu (by simp [h0]))

/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `w` is
supported on `S₁(x₀)`. -/
theorem w_supp_x : ∀ u, w u ≠ 0 → (hammingGraph 3).dist x₀ u = 1 :=
  support_of_intCast (by decide)
/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `w'` is
supported on `S₂(x₀)`. -/
theorem w'_supp_x : ∀ u, w' u ≠ 0 → (hammingGraph 3).dist x₀ u = 1 + 1 :=
  support_of_intCast (by decide)
/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `w'` is
supported on `S₁(y₀)`. -/
theorem w'_supp_y : ∀ u, w' u ≠ 0 → (hammingGraph 3).dist y₀ u = 1 :=
  support_of_intCast (by decide)
/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `w` is
supported on `S₂(y₀)`. -/
theorem w_supp_y : ∀ u, w u ≠ 0 → (hammingGraph 3).dist y₀ u = 1 + 1 :=
  support_of_intCast (by decide)

/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): a coordinate of
`w`. -/
theorem w_apply_010 : w ![false, true, false] = 1 := by simp [w, wZ]
/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): a coordinate of
`w'`. -/
theorem w'_apply_010 : w' ![false, true, false] = 0 := by simp [w', w'Z]
/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): a coordinate of
`w`. -/
theorem w_apply_110 : w ![true, true, false] = 0 := by simp [w, wZ]
/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): a coordinate of
`w'`. -/
theorem w'_apply_110 : w' ![true, true, false] = 1 := by simp [w', w'Z]

/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `w ≠ 0`. -/
theorem w_ne : w ≠ 0 := fun h => by simpa [w_apply_010] using congrFun h ![false, true, false]
/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `w' ≠ 0`. -/
theorem w'_ne : w' ≠ 0 := fun h => by simpa [w'_apply_110] using congrFun h ![true, true, false]

/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): conjugation
fixes an integer vector. -/
theorem star_intCast (f : V → ℤ) : star (fun u => (f u : ℂ)) = fun u => (f u : ℂ) := by
  funext u; simp

/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `‖f‖²` for an
integer vector. -/
theorem dot_intCast (f : V → ℤ) :
    star (fun u => (f u : ℂ)) ⬝ᵥ (fun u => (f u : ℂ)) = ((f ⬝ᵥ f : ℤ) : ℂ) := by
  rw [star_intCast]
  simp [dotProduct]

/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `‖w‖² = 2`. -/
theorem dot_w : star w ⬝ᵥ w = 2 := by
  change star (fun u => (wZ u : ℂ)) ⬝ᵥ (fun u => (wZ u : ℂ)) = 2
  rw [dot_intCast, show wZ ⬝ᵥ wZ = 2 by decide]; norm_num
/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `‖w'‖² = 2`. -/
theorem dot_w' : star w' ⬝ᵥ w' = 2 := by
  change star (fun u => (w'Z u : ℂ)) ⬝ᵥ (fun u => (w'Z u : ℂ)) = 2
  rw [dot_intCast, show w'Z ⬝ᵥ w'Z = 2 by decide]; norm_num

/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`):
`‖w'‖/‖w‖ = 1`. -/
theorem vnorm_ratio : vnorm w' / vnorm w = 1 := by
  have h : vnorm w' = vnorm w := by simp only [vnorm, dot_w, dot_w']
  rw [h, div_self (vnorm_ne_zero w_ne)]
/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`):
`‖w‖/‖w'‖ = 1`. -/
theorem vnorm_ratio' : vnorm w / vnorm w' = 1 := by
  have h : vnorm w' = vnorm w := by simp only [vnorm, dot_w, dot_w']
  rw [h, div_self (vnorm_ne_zero w_ne)]

/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `∂(x₀, y₀) =
1`. -/
theorem dist_x₀_y₀ : (hammingGraph 3).dist x₀ y₀ = 1 := by
  rw [hammingGraph_dist]; decide

/-- Auxiliary for the counterexample to **Theorem 12.1 (iii)** (`two-thin-modules`): `W = Span{w',
w}`. -/
theorem W_y : W = Submodule.span ℂ {w', w} := by rw [W, Set.pair_comm]

/-- The value at `3` of a polynomial of degree `≤ 1` with `p(A) v = v'`, where
`v, v' ∈ {w, w'}`, `A v = v'` are independent: necessarily `p = X`. -/
theorem eval_three_of_aeval {p : Polynomial ℂ} (hp : p.natDegree ≤ 1) {v v' : V → ℂ} {a b : V}
    (hAv : adj (𝕜 := ℂ) (hammingGraph 3) *ᵥ v = v') (hv1 : v a = 1) (hv'1 : v' a = 0)
    (hv2 : v b = 0) (hv'2 : v' b = 1)
    (h : (Polynomial.aeval (R := ℂ) (adj (𝕜 := ℂ) (hammingGraph 3))) p *ᵥ v = v') :
    p.eval 3 = 3 := by
  obtain ⟨c, d, rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hp
  have key : (Polynomial.aeval (R := ℂ) (adj (𝕜 := ℂ) (hammingGraph 3)))
      (Polynomial.C c * Polynomial.X + Polynomial.C d) *ᵥ v
        = c • (adj (𝕜 := ℂ) (hammingGraph 3) *ᵥ v) + d • v := by
    simp [add_mulVec, smul_mulVec, Algebra.algebraMap_eq_smul_one]
  have h' : c • v' + d • v = v' := by
    rw [key, hAv] at h; exact h
  have ha := congrFun h' a
  have hb := congrFun h' b
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv1, hv'1, hv2, hv'2] at ha hb
  have hd : d = 0 := by simpa using ha
  have hc : c = 1 := by simpa [hd] using hb
  simp [hc, hd]

/-- From the projection formula of Theorem 12.1 (i) with `W = W'`, `‖w‖ = ‖w'‖`:
`p'(A) w = w'`. -/
theorem aeval_eq_of_proj {p : Polynomial ℂ} {v v' : V → ℂ} (hv' : v' ∈ W)
    (hproj : ∀ u ∈ W, star u ⬝ᵥ (v' - ((1 : ℝ) : ℂ) •
      ((Polynomial.aeval (R := ℂ) (adj (𝕜 := ℂ) (hammingGraph 3))) p *ᵥ v)) = 0)
    (hmem : ((1 : ℝ) : ℂ) • ((Polynomial.aeval (R := ℂ) (adj (𝕜 := ℂ) (hammingGraph 3))) p *ᵥ v)
      ∈ W) :
    (Polynomial.aeval (R := ℂ) (adj (𝕜 := ℂ) (hammingGraph 3))) p *ᵥ v = v' := by
  have hz : v' - ((1 : ℝ) : ℂ) •
      ((Polynomial.aeval (R := ℂ) (adj (𝕜 := ℂ) (hammingGraph 3))) p *ᵥ v) ∈ W :=
    W.sub_mem hv' hmem
  have := star_dotProduct_self_eq_zero (hproj _ hz)
  rw [sub_eq_zero] at this
  simpa using this.symm

end CubeCex

open CubeCex in
/-- **The Note after Theorem 12.1** (`two-thin-modules`), added at notes commit 8638e9c: the
condition "`m(θ) ≠ 0` or `m'(θ) ≠ 0`" in (iii) is needed.  (Before 8638e9c the notes stated (iii)
for all eigenvalues, and this theorem refuted that version; it does not refute the current
notes.)  On the cube `Q₃ = H(3,2)` take `x = 000`, `y = 100` (so `∂(x,y) = 1`), `w = ê(010) - ê(001)`,
`w' = ê(110) - ê(101)` and `W = W' = span{w, w'}`.  Then `W` is a thin irreducible
`T(x)`-module with endpoint `r = 1`, diameter `d = 1`, `a₀ = a₁ = 0`, `x₁ = 1`, and the same
subspace is a thin irreducible `T(y)`-module with `r' = 1`, `d' = 1`; `w ∈ E₁*(x)W`,
`w' ∈ E₁*(y)W'`, and `W`, `W'` are not orthogonal.  So every hypothesis of Theorem 12.1 holds,
polynomials `p, p'` as in Theorem 12.1 (i) exist (`two_thin_modules_i`), and **every** such pair
(with the degree bounds of (i)) fails (iii) at the eigenvalue `θ = 3 = k`:
both measures `m(3)`, `m'(3)` vanish there and `p(3)p'(3) = 9 ∉ [0, 1]` (in fact `p = p' = λ`).

The notes' (iii) as stated since 8638e9c is `two_thin_modules_iii_of_or` (at least one measure
nonzero; `two_thin_modules_iii` for both nonzero); this example shows that the remaining case
cannot be added. -/
theorem two_thin_modules_iii_condition_needed :
    ∃ (x y : V) (W W' : Submodule ℂ (V → ℂ)) (r r' d d' : ℕ) (a a' xs xs' : ℕ → ℂ)
      (w w' : V → ℂ),
      IsStable (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph 3) x).toSubalgebra W ∧
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph 3) x).toSubalgebra W ∧
      ThinModule (𝕜 := ℂ) (hammingGraph 3) x W ∧ IsEndpoint (𝕜 := ℂ) (hammingGraph 3) x W r ∧
      IsDiameter (𝕜 := ℂ) (hammingGraph 3) x W r d ∧
      HasThinA (𝕜 := ℂ) (hammingGraph 3) x W r a ∧ HasThinX (𝕜 := ℂ) (hammingGraph 3) x W r xs ∧
      IsStable (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph 3) y).toSubalgebra W' ∧
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph 3) y).toSubalgebra W' ∧
      ThinModule (𝕜 := ℂ) (hammingGraph 3) y W' ∧ IsEndpoint (𝕜 := ℂ) (hammingGraph 3) y W' r' ∧
      IsDiameter (𝕜 := ℂ) (hammingGraph 3) y W' r' d' ∧
      HasThinA (𝕜 := ℂ) (hammingGraph 3) y W' r' a' ∧
      HasThinX (𝕜 := ℂ) (hammingGraph 3) y W' r' xs' ∧
      w ∈ subconstImage (𝕜 := ℂ) (hammingGraph 3) x r W ∧ w ≠ 0 ∧
      w' ∈ subconstImage (𝕜 := ℂ) (hammingGraph 3) y r' W' ∧ w' ≠ 0 ∧
      (∃ u ∈ W, ∃ v ∈ W', star u ⬝ᵥ v ≠ 0) ∧
      ∀ p p' : Polynomial ℂ,
        (p'.natDegree ≤ d ∧ p'.natDegree + r ≤ (hammingGraph 3).dist x y + r') →
        (p.natDegree ≤ d' ∧ p.natDegree + r' ≤ (hammingGraph 3).dist x y + r) →
        (∀ u ∈ W, star u ⬝ᵥ
          (w' - ((vnorm w' / vnorm w : ℝ) : ℂ) •
            ((Polynomial.aeval (adj (𝕜 := ℂ) (hammingGraph 3))) p' *ᵥ w)) = 0) →
        (∀ u ∈ W', star u ⬝ᵥ
          (w - ((vnorm w / vnorm w' : ℝ) : ℂ) •
            ((Polynomial.aeval (adj (𝕜 := ℂ) (hammingGraph 3))) p *ᵥ w')) = 0) →
        (((vnorm w' / vnorm w : ℝ) : ℂ) •
            ((Polynomial.aeval (adj (𝕜 := ℂ) (hammingGraph 3))) p' *ᵥ w) ∈ W) →
        (((vnorm w / vnorm w' : ℝ) : ℂ) •
            ((Polynomial.aeval (adj (𝕜 := ℂ) (hammingGraph 3))) p *ᵥ w') ∈ W') →
        ∃ θ : ℂ, IsEigenvalue (adj (𝕜 := ℂ) (hammingGraph 3)) θ ∧
          star (spectralProj (adj (𝕜 := ℂ) (hammingGraph 3)) θ *ᵥ w) ⬝ᵥ
            (spectralProj (adj (𝕜 := ℂ) (hammingGraph 3)) θ *ᵥ w) = 0 ∧
          star (spectralProj (adj (𝕜 := ℂ) (hammingGraph 3)) θ *ᵥ w') ⬝ᵥ
            (spectralProj (adj (𝕜 := ℂ) (hammingGraph 3)) θ *ᵥ w') = 0 ∧
          ¬ ∃ t : ℝ, p.eval θ * p'.eval θ = (t : ℂ) ∧ 0 ≤ t ∧ t ≤ 1 := by
  have hx := TwoDim.isStable_pair w_supp_x w'_supp_x adj_w adj_w'
  have hy := TwoDim.isStable_pair w'_supp_y w_supp_y adj_w' adj_w
  rw [← W_y] at hy
  have hwW : w ∈ W := Submodule.subset_span (by simp)
  have hw'W : w' ∈ W := Submodule.subset_span (by simp)
  refine ⟨x₀, y₀, W, W, 1, 1, 1, 1, fun _ => 0, fun _ => 0, fun i => if i = 1 then 1 else 0,
    fun i => if i = 1 then 1 else 0, w, w', hx,
    TwoDim.isIrreducible_pair w_supp_x w'_supp_x adj_w adj_w' w_ne w'_ne,
    TwoDim.thinModule_pair w_supp_x w'_supp_x,
    TwoDim.isEndpoint_pair w_supp_x w'_supp_x w_ne,
    TwoDim.isDiameter_pair w_supp_x w'_supp_x w_ne w'_ne,
    TwoDim.hasThinA_pair w_supp_x w'_supp_x adj_w adj_w',
    TwoDim.hasThinX_pair w_supp_x w'_supp_x adj_w adj_w', hy, ?_, ?_, ?_, ?_, ?_, ?_,
    TwoDim.mem_subconstImage_pair_k w_supp_x w'_supp_x, w_ne, ?_, w'_ne,
    ⟨w, hwW, w, hwW, by rw [dot_w]; norm_num⟩, ?_⟩
  · rw [W_y]; exact TwoDim.isIrreducible_pair w'_supp_y w_supp_y adj_w' adj_w w'_ne w_ne
  · rw [W_y]; exact TwoDim.thinModule_pair w'_supp_y w_supp_y
  · rw [W_y]; exact TwoDim.isEndpoint_pair w'_supp_y w_supp_y w'_ne
  · rw [W_y]; exact TwoDim.isDiameter_pair w'_supp_y w_supp_y w'_ne w_ne
  · rw [W_y]; exact TwoDim.hasThinA_pair w'_supp_y w_supp_y adj_w' adj_w
  · rw [W_y]; exact TwoDim.hasThinX_pair w'_supp_y w_supp_y adj_w' adj_w
  · rw [W_y]; exact TwoDim.mem_subconstImage_pair_k w'_supp_y w_supp_y
  intro p p' hdeg' hdeg hprojW hprojW' hmemW hmemW'
  rw [vnorm_ratio] at hprojW hmemW
  rw [vnorm_ratio'] at hprojW' hmemW'
  have hp' := aeval_eq_of_proj hw'W hprojW hmemW
  have hp := aeval_eq_of_proj hwW hprojW' hmemW'
  have e' : p'.eval 3 = 3 :=
    eval_three_of_aeval hdeg'.1 adj_w w_apply_010 w'_apply_010 w_apply_110 w'_apply_110 hp'
  have e : p.eval 3 = 3 :=
    eval_three_of_aeval hdeg.1 adj_w' w'_apply_110 w_apply_110 w'_apply_010 w_apply_010 hp
  have hθ : IsEigenvalue (adj (𝕜 := ℂ) (hammingGraph 3)) 3 :=
    ⟨fun _ => 1, fun h => by simpa using congrFun h x₀, adj_one⟩
  have hnot : ¬ ∃ t : ℝ, p.eval 3 * p'.eval 3 = (t : ℂ) ∧ 0 ≤ t ∧ t ≤ 1 := by
    rintro ⟨t, ht, -, ht1⟩
    rw [e, e'] at ht
    have : (t : ℂ) = ((9 : ℝ) : ℂ) := by rw [← ht]; norm_num
    rw [Complex.ofReal_inj] at this
    linarith
  have hpW : ∀ u ∈ W, star u ⬝ᵥ (w' - ((vnorm w' / vnorm w : ℝ) : ℂ) •
      ((Polynomial.aeval (R := ℂ) (adj (𝕜 := ℂ) (hammingGraph 3))) p' *ᵥ w)) = 0 := by
    rw [vnorm_ratio]; exact hprojW
  have hpW' : ∀ u ∈ W, star u ⬝ᵥ (w - ((vnorm w / vnorm w' : ℝ) : ℂ) •
      ((Polynomial.aeval (R := ℂ) (adj (𝕜 := ℂ) (hammingGraph 3))) p *ᵥ w')) = 0 := by
    rw [vnorm_ratio']; exact hprojW'
  refine ⟨3, hθ, ?_, ?_, hnot⟩
  · by_contra hm
    exact hnot (two_thin_modules_iii_of_or w_ne w'_ne hwW hw'W hx hy hpW hpW' 3 hθ (Or.inl hm))
  · by_contra hm
    exact hnot (two_thin_modules_iii_of_or w_ne w'_ne hwW hw'W hx hy hpW hpW' 3 hθ (Or.inr hm))


/-! ## The dual lemmas of lecture 36 (HS memo), in abstract form -/

namespace BandSystem

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- An `ℕ`-indexed system of orthogonal idempotents `F i` summing to `1` over `i ≤ N`,
together with a matrix `B` that is tridiagonal with respect to them:
`F i B F j = 0` for `|i - j| > 1`.  In the application `F i = E_i` (the primitive idempotents
in a `Q`-polynomial ordering) and `B = A*` (Lemma `irreducible`' (i)). -/
structure IsBandSystem (F : ℕ → Matrix X X ℂ) (B : Matrix X X ℂ) (N : ℕ) : Prop where
  mul : ∀ i j, F i * F j = if i = j then F i else 0
  sum : ∑ i ∈ Finset.range (N + 1), F i = 1
  band : ∀ i j, i + 1 < j ∨ j + 1 < i → F i * B * F j = 0

/-- A subspace invariant under `B` and every `F j`. -/
def Stable (F : ℕ → Matrix X X ℂ) (B : Matrix X X ℂ) (W : Submodule ℂ (X → ℂ)) : Prop :=
  (∀ u ∈ W, B *ᵥ u ∈ W) ∧ ∀ j, ∀ u ∈ W, F j *ᵥ u ∈ W

/-- A nonzero stable subspace with no nonzero proper stable subspace. -/
def Irred (F : ℕ → Matrix X X ℂ) (B : Matrix X X ℂ) (W : Submodule ℂ (X → ℂ)) : Prop :=
  Stable F B W ∧ W ≠ ⊥ ∧ ∀ U : Submodule ℂ (X → ℂ), U ≤ W → Stable F B U → U ≠ ⊥ → U = W

variable {F : ℕ → Matrix X X ℂ} {B : Matrix X X ℂ} {N : ℕ} {W : Submodule ℂ (X → ℂ)}

/-- The part of `W` supported below `s`: `{u ∈ W | F_i u = 0 for all i ≥ s}`. -/
def lowerPart (F : ℕ → Matrix X X ℂ) (W : Submodule ℂ (X → ℂ)) (s : ℕ) :
    Submodule ℂ (X → ℂ) where
  carrier := {u | u ∈ W ∧ ∀ i, s ≤ i → F i *ᵥ u = 0}
  add_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    exact ⟨W.add_mem hu hv, fun i hi => by rw [mulVec_add, hu' i hi, hv' i hi, add_zero]⟩
  zero_mem' := ⟨W.zero_mem, fun i _ => mulVec_zero _⟩
  smul_mem' := by
    rintro c u ⟨hu, hu'⟩
    exact ⟨W.smul_mem c hu, fun i hi => by rw [mulVec_smul, hu' i hi, smul_zero]⟩

/-- The part of `W` supported at or above `s`: `{u ∈ W | F_i u = 0 for all i < s}`. -/
def upperPart (F : ℕ → Matrix X X ℂ) (W : Submodule ℂ (X → ℂ)) (s : ℕ) :
    Submodule ℂ (X → ℂ) where
  carrier := {u | u ∈ W ∧ ∀ i, i < s → F i *ᵥ u = 0}
  add_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    exact ⟨W.add_mem hu hv, fun i hi => by rw [mulVec_add, hu' i hi, hv' i hi, add_zero]⟩
  zero_mem' := ⟨W.zero_mem, fun i _ => mulVec_zero _⟩
  smul_mem' := by
    rintro c u ⟨hu, hu'⟩
    exact ⟨W.smul_mem c hu, fun i hi => by rw [mulVec_smul, hu' i hi, smul_zero]⟩

/-- Auxiliary for the dual lemmas of lecture 36 (HS memo, Lemmas `irreducible`',
`thin-module-structure`'): `lowerPart F W s ≤ W`. -/
theorem lowerPart_le (s : ℕ) : lowerPart F W s ≤ W := fun _ h => h.1
/-- Auxiliary for the dual lemmas of lecture 36 (HS memo, Lemmas `irreducible`',
`thin-module-structure`'): `upperPart F W s ≤ W`. -/
theorem upperPart_le (s : ℕ) : upperPart F W s ≤ W := fun _ h => h.1

/-- `F_j W`. -/
abbrev comp (F : ℕ → Matrix X X ℂ) (j : ℕ) (W : Submodule ℂ (X → ℂ)) : Submodule ℂ (X → ℂ) :=
  matImage (F j) W

/-- Auxiliary for the dual lemmas of lecture 36 (HS memo, Lemmas `irreducible`',
`thin-module-structure`'): `F_j u ∈ F_jW` for `u ∈ W`. -/
theorem comp_mem {j : ℕ} {u : X → ℂ} (hu : u ∈ W) : F j *ᵥ u ∈ comp F j W :=
  ⟨u, hu, rfl⟩

/-- Auxiliary for the dual lemmas of lecture 36 (HS memo, Lemmas `irreducible`',
`thin-module-structure`'): `F_jW ≤ W` for a stable `W`. -/
theorem comp_le (hW : Stable F B W) (j : ℕ) : comp F j W ≤ W := by
  rintro _ ⟨u, hu, rfl⟩; exact hW.2 j u hu

/-- Auxiliary for the dual lemmas of lecture 36 (HS memo, Lemmas `irreducible`',
`thin-module-structure`'): `F_jW ≠ 0` iff some `u ∈ W` has `F_j u ≠ 0`. -/
theorem ne_bot_iff_exists {j : ℕ} :
    comp F j W ≠ ⊥ ↔ ∃ u ∈ W, F j *ᵥ u ≠ 0 := by
  rw [Ne, Submodule.eq_bot_iff]
  push Not
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩; exact ⟨u, hu, h⟩
  · rintro ⟨u, hu, h⟩; exact ⟨_, ⟨u, hu, rfl⟩, h⟩

/-- In an irreducible module, a stable subspace containing a nonzero vector is everything. -/
theorem Irred.eq_of_mem (hirr : Irred F B W) {U : Submodule ℂ (X → ℂ)} (hUW : U ≤ W)
    (hU : Stable F B U) {u : X → ℂ} (hu : u ∈ U) (hu0 : u ≠ 0) : U = W :=
  hirr.2.2 U hUW hU (fun h => hu0 (by rw [h] at hu; exact hu))


/-- `r` is the endpoint of `W` with respect to `F` (for `F = E`, the dual endpoint `r*(W)`,
Definition 36.1). -/
def IsFEndpoint (F : ℕ → Matrix X X ℂ) (W : Submodule ℂ (X → ℂ)) (r : ℕ) : Prop :=
  comp F r W ≠ ⊥ ∧ ∀ i, i < r → comp F i W = ⊥

/-- `W` is supported exactly on `F_r, …, F_{r+d}` (for `F = E`, `d` is the dual diameter
`d*(W)`). -/
def IsFDiameter (F : ℕ → Matrix X X ℂ) (W : Submodule ℂ (X → ℂ)) (r d : ℕ) : Prop :=
  (∀ i, r ≤ i → i ≤ r + d → comp F i W ≠ ⊥) ∧ ∀ i, comp F i W ≠ ⊥ → r ≤ i ∧ i ≤ r + d

/-- `W` is thin with respect to `F`: `dim F_j W ≤ 1` for all `j` (for `F = E`, dual thin). -/
def FThin (F : ℕ → Matrix X X ℂ) (W : Submodule ℂ (X → ℂ)) : Prop :=
  ∀ j, Module.finrank ℂ (comp F j W) ≤ 1

/-- The vectors `w*ᵢ = F_{r+i} Bⁱ w*₀` (Lemma `thin-module-structure`' (iii)). -/
def wstar (F : ℕ → Matrix X X ℂ) (B : Matrix X X ℂ) (r : ℕ) (w₀ : X → ℂ) (i : ℕ) : X → ℂ :=
  F (r + i) *ᵥ ((B ^ i) *ᵥ w₀)

/-- Scalars `a*ᵢ`: `F_{r+i} B F_{r+i}` acts on `F_{r+i}W` as `a*ᵢ`. -/
def HasAStar (F : ℕ → Matrix X X ℂ) (B : Matrix X X ℂ) (W : Submodule ℂ (X → ℂ)) (r : ℕ)
    (a : ℕ → ℂ) : Prop :=
  ∀ i v, v ∈ comp F (r + i) W → F (r + i) *ᵥ (B *ᵥ v) = a i • v

/-- Scalars `x*ᵢ`: `F_{r+i-1} B F_{r+i} B F_{r+i-1}` acts on `F_{r+i-1}W` as `x*ᵢ`. -/
def HasXStar (F : ℕ → Matrix X X ℂ) (B : Matrix X X ℂ) (W : Submodule ℂ (X → ℂ)) (r : ℕ)
    (xs : ℕ → ℂ) : Prop :=
  ∀ i v, 1 ≤ i → v ∈ comp F (r + i - 1) W →
    F (r + i - 1) *ᵥ (B *ᵥ (F (r + i) *ᵥ (B *ᵥ v))) = xs i • v

/-- A matrix preserving a subspace of dimension `≤ 1` acts on it as a scalar. -/
theorem exists_scalar_of_finrank_le_one {U : Submodule ℂ (X → ℂ)}
    (hU : Module.finrank ℂ U ≤ 1) {M : Matrix X X ℂ} (hM : ∀ v ∈ U, M *ᵥ v ∈ U) :
    ∃ c : ℂ, ∀ v ∈ U, M *ᵥ v = c • v := by
  by_cases hb : U = ⊥
  · exact ⟨0, fun v hv => by rw [hb, Submodule.mem_bot] at hv; simp [hv]⟩
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨c, hc⟩ := exists_smul_of_finrank_le_one_complex hU hu (hM u hu) hu0
  refine ⟨c, fun v hv => ?_⟩
  obtain ⟨t, rfl⟩ := exists_smul_of_finrank_le_one_complex hU hu hv hu0
  rw [mulVec_smul, hc, smul_comm]

namespace IsBandSystem

variable (hS : IsBandSystem F B N)

include hS in
/-- Auxiliary for the dual lemmas of lecture 36 (HS memo, Lemmas `irreducible`',
`thin-module-structure`'): `F_i = 0` for `i > N`. -/
theorem F_eq_zero_of_gt {i : ℕ} (hi : N < i) : F i = 0 := by
  have h : F i = F i * ∑ j ∈ Finset.range (N + 1), F j := by rw [hS.sum, mul_one]
  rw [h, Finset.mul_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [hS.mul, ite_eq_right (by omega)]

include hS in
/-- Auxiliary for the dual lemmas of lecture 36 (HS memo, Lemmas `irreducible`',
`thin-module-structure`'): `u = Σ_{i ≤ N} F_i u`. -/
theorem decomp (u : X → ℂ) : u = ∑ i ∈ Finset.range (N + 1), F i *ᵥ u := by
  rw [← Matrix.sum_mulVec, hS.sum, one_mulVec]

include hS in
/-- Auxiliary for the dual lemmas of lecture 36 (HS memo, Lemmas `irreducible`',
`thin-module-structure`'): `F_iF_j u = δ_{ij}F_i u`. -/
theorem FF (i j : ℕ) (u : X → ℂ) :
    F i *ᵥ (F j *ᵥ u) = if i = j then F i *ᵥ u else 0 := by
  rw [mulVec_mulVec, hS.mul]; split_ifs <;> simp

include hS in
/-- Auxiliary for the dual lemmas of lecture 36 (HS memo, Lemmas `irreducible`',
`thin-module-structure`'): `F_iBF_j = 0` for `|i - j| > 1` (Lemma `irreducible`' (i)). -/
theorem FBF_eq_zero {i j : ℕ} (h : i + 1 < j ∨ j + 1 < i) (u : X → ℂ) :
    F i *ᵥ (B *ᵥ (F j *ᵥ u)) = 0 := by
  rw [mulVec_mulVec, mulVec_mulVec, hS.band i j h, zero_mulVec]

include hS in
/-- `F_i B u = ∑_k F_i B F_k u`. -/
theorem FB_eq_sum (i : ℕ) (u : X → ℂ) :
    F i *ᵥ (B *ᵥ u) = ∑ k ∈ Finset.range (N + 1), F i *ᵥ (B *ᵥ (F k *ᵥ u)) := by
  conv_lhs => rw [hS.decomp u]
  rw [mulVec_sum, mulVec_sum]

include hS in
/-- If `F_s B F_{s-1}` kills `W`, the part of `W` below `s` is stable. -/
theorem lowerPart_stable (hW : Stable F B W) {s : ℕ} (hs : 1 ≤ s)
    (h : ∀ u ∈ W, F s *ᵥ (B *ᵥ (F (s - 1) *ᵥ u)) = 0) : Stable F B (lowerPart F W s) := by
  refine ⟨fun u hu => ⟨hW.1 u hu.1, fun i hi => ?_⟩, fun j u hu => ⟨hW.2 j u hu.1, fun i hi => ?_⟩⟩
  · rw [hS.FB_eq_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : s ≤ k
    · rw [hu.2 k hk, mulVec_zero, mulVec_zero]
    · by_cases hik : i = s ∧ k = s - 1
      · obtain ⟨rfl, rfl⟩ := hik; exact h u hu.1
      · exact hS.FBF_eq_zero (by omega) u
  · rw [hS.FF]; split_ifs with hij
    · subst hij; exact hu.2 i hi
    · rfl

include hS in
/-- If `F_{s-1} B F_s` kills `W`, the part of `W` at or above `s` is stable. -/
theorem upperPart_stable (hW : Stable F B W) {s : ℕ} (hs : 1 ≤ s)
    (h : ∀ u ∈ W, F (s - 1) *ᵥ (B *ᵥ (F s *ᵥ u)) = 0) : Stable F B (upperPart F W s) := by
  refine ⟨fun u hu => ⟨hW.1 u hu.1, fun i hi => ?_⟩, fun j u hu => ⟨hW.2 j u hu.1, fun i hi => ?_⟩⟩
  · rw [hS.FB_eq_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k < s
    · rw [hu.2 k hk, mulVec_zero, mulVec_zero]
    · by_cases hik : i = s - 1 ∧ k = s
      · obtain ⟨rfl, rfl⟩ := hik; exact h u hu.1
      · exact hS.FBF_eq_zero (by omega) u
  · rw [hS.FF]; split_ifs with hij
    · subst hij; exact hu.2 i hi
    · rfl

include hS in
/-- Auxiliary for the dual lemmas of lecture 36 (HS memo, Lemmas `irreducible`',
`thin-module-structure`'): `F_j v = v` on `F_jW`. -/
theorem F_mulVec_of_mem_comp {j : ℕ} {v : X → ℂ} (hv : v ∈ comp F j W) : F j *ᵥ v = v := by
  obtain ⟨u, -, rfl⟩ := mem_matImage.1 hv
  rw [hS.FF, ite_eq_left rfl]

include hS in
/-- Auxiliary for the dual lemmas of lecture 36 (HS memo, Lemmas `irreducible`',
`thin-module-structure`'): `F_i v = 0` on `F_jW` for `i ≠ j`. -/
theorem F_mulVec_of_mem_comp_ne {i j : ℕ} (hij : i ≠ j) {v : X → ℂ} (hv : v ∈ comp F j W) :
    F i *ᵥ v = 0 := by
  obtain ⟨u, -, rfl⟩ := mem_matImage.1 hv
  rw [hS.FF, ite_eq_right hij]

include hS in
/-- **Lemma `irreducible`' (ii)** (abstract form): `B F_j W ⊆ F_{j-1}W + F_jW + F_{j+1}W`. -/
theorem band_mem (hW : Stable F B W) {u : X → ℂ} (hu : u ∈ W) (j : ℕ) :
    B *ᵥ (F j *ᵥ u) ∈ comp F (j - 1) W ⊔ comp F j W ⊔ comp F (j + 1) W := by
  have hBu : B *ᵥ (F j *ᵥ u) ∈ W := hW.1 _ (hW.2 j u hu)
  rw [hS.decomp (B *ᵥ (F j *ᵥ u))]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h1 : i = j - 1
  · subst h1; exact Submodule.mem_sup_left (Submodule.mem_sup_left (comp_mem hBu))
  by_cases h2 : i = j
  · subst h2; exact Submodule.mem_sup_left (Submodule.mem_sup_right (comp_mem hBu))
  by_cases h3 : i = j + 1
  · subst h3; exact Submodule.mem_sup_right (comp_mem hBu)
  rw [hS.FBF_eq_zero (by omega) u]
  exact Submodule.zero_mem _

include hS in
/-- **Lemma `irreducible`' (iii)** (abstract form): the set `{j | F_j W ≠ 0}` is an interval. -/
theorem comp_ne_bot_of_between (hirr : Irred F B W) {a b j : ℕ} (ha : comp F a W ≠ ⊥)
    (hb : comp F b W ≠ ⊥) (haj : a ≤ j) (hjb : j ≤ b) : comp F j W ≠ ⊥ := by
  intro hj
  have haj' : a < j := lt_of_le_of_ne haj (fun h => ha (h ▸ hj))
  have hzero : ∀ u ∈ W, F j *ᵥ u = 0 := fun u hu => by
    have := comp_mem (F := F) (j := j) hu; rw [hj] at this; exact this
  have hst := hS.lowerPart_stable hirr.1 (s := j) (by omega)
    (fun u hu => hzero _ (hirr.1.1 _ (hirr.1.2 _ u hu)))
  obtain ⟨u₀, hu₀, hu₀ne⟩ := ne_bot_iff_exists.1 ha
  have hmem : F a *ᵥ u₀ ∈ lowerPart F W j :=
    ⟨hirr.1.2 a u₀ hu₀, fun i hi => by rw [hS.FF, ite_eq_right (by omega)]⟩
  have heq := hirr.eq_of_mem (lowerPart_le j) hst hmem hu₀ne
  obtain ⟨u₁, hu₁, hu₁ne⟩ := ne_bot_iff_exists.1 hb
  rw [← heq] at hu₁
  exact hu₁ne (hu₁.2 b hjb)

include hS in
/-- **Lemma `irreducible`' (iv)** (abstract form): `F_{j+1} B F_j W ≠ 0` and
`F_j B F_{j+1} W ≠ 0` whenever `F_j W ≠ 0 ≠ F_{j+1} W`. -/
theorem FBF_ne_zero (hirr : Irred F B W) {j : ℕ} (hj : comp F j W ≠ ⊥)
    (hj1 : comp F (j + 1) W ≠ ⊥) :
    (∃ u ∈ W, F (j + 1) *ᵥ (B *ᵥ (F j *ᵥ u)) ≠ 0) ∧
      (∃ u ∈ W, F j *ᵥ (B *ᵥ (F (j + 1) *ᵥ u)) ≠ 0) := by
  obtain ⟨u₀, hu₀, hu₀ne⟩ := ne_bot_iff_exists.1 hj
  obtain ⟨u₁, hu₁, hu₁ne⟩ := ne_bot_iff_exists.1 hj1
  constructor
  · by_contra hc
    push Not at hc
    have hst := hS.lowerPart_stable hirr.1 (s := j + 1) (by omega) (by simpa using hc)
    have hmem : F j *ᵥ u₀ ∈ lowerPart F W (j + 1) :=
      ⟨hirr.1.2 j u₀ hu₀, fun i hi => by rw [hS.FF, ite_eq_right (by omega)]⟩
    have heq := hirr.eq_of_mem (lowerPart_le _) hst hmem hu₀ne
    rw [← heq] at hu₁
    exact hu₁ne (hu₁.2 (j + 1) le_rfl)
  · by_contra hc
    push Not at hc
    have hst := hS.upperPart_stable hirr.1 (s := j + 1) (by omega) (by simpa using hc)
    have hmem : F (j + 1) *ᵥ u₁ ∈ upperPart F W (j + 1) :=
      ⟨hirr.1.2 (j + 1) u₁ hu₁, fun i hi => by rw [hS.FF, ite_eq_right (by omega)]⟩
    have heq := hirr.eq_of_mem (upperPart_le _) hst hmem hu₁ne
    rw [← heq] at hu₀
    exact hu₀ne (hu₀.2 j (by omega))


include hS in
/-- Auxiliary for the dual lemmas of lecture 36 (HS memo, Lemmas `irreducible`',
`thin-module-structure`'): `F_iW = 0` for `i > N`. -/
theorem comp_eq_bot_of_gt {i : ℕ} (hi : N < i) : comp F i W = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro _ ⟨u, -, rfl⟩
  show F i *ᵥ u = 0
  rw [hS.F_eq_zero_of_gt hi, zero_mulVec]

include hS in
/-- **Lemma `irreducible`' (iii)** (abstract form), existence of the endpoint and diameter:
for an irreducible `W` there are `r, d` with `F_jW ≠ 0 ⟺ r ≤ j ≤ r + d`, and
`d = |{j | F_jW ≠ 0}| - 1`. -/
theorem exists_endpoint_diameter (hirr : Irred F B W) :
    ∃ r d, IsFEndpoint F W r ∧ IsFDiameter F W r d ∧
      ((Finset.range (N + 1)).filter fun j => comp F j W ≠ ⊥).card = d + 1 := by
  set S := (Finset.range (N + 1)).filter fun j => comp F j W ≠ ⊥ with hSdef
  have hmemS : ∀ j, j ∈ S ↔ comp F j W ≠ ⊥ := by
    intro j
    rw [hSdef, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      by_contra hj
      exact h (hS.comp_eq_bot_of_gt (by omega))
  have hne : S.Nonempty := by
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hirr.2.1
    by_contra hS0
    rw [Finset.not_nonempty_iff_eq_empty] at hS0
    apply hu0
    rw [hS.decomp u]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_contra hj
    have : j ∈ S := (hmemS j).2 (ne_bot_iff_exists.2 ⟨u, hu, hj⟩)
    rw [hS0] at this
    exact absurd this (Finset.notMem_empty _)
  set r := S.min' hne
  set t := S.max' hne
  have hr : r ∈ S := S.min'_mem hne
  have ht : t ∈ S := S.max'_mem hne
  have hrt : r ≤ t := S.min'_le t ht
  have hint : ∀ j, comp F j W ≠ ⊥ ↔ r ≤ j ∧ j ≤ t := by
    intro j
    constructor
    · intro h
      have hj := (hmemS j).2 h
      exact ⟨S.min'_le j hj, S.le_max' j hj⟩
    · rintro ⟨h1, h2⟩
      exact hS.comp_ne_bot_of_between hirr ((hmemS r).1 hr) ((hmemS t).1 ht) h1 h2
  refine ⟨r, t - r, ⟨(hmemS r).1 hr, fun i hi => ?_⟩, ⟨fun i h1 h2 => (hint i).2 ⟨h1, by omega⟩,
    fun i hi => by have := (hint i).1 hi; omega⟩, ?_⟩
  · by_contra h
    have := ((hint i).1 h).1
    omega
  · have hSeq : S = Finset.Icc r t := by
      ext j
      rw [hmemS, hint, Finset.mem_Icc]
    rw [hSeq, Nat.card_Icc]
    omega

variable {r d : ℕ} {w₀ : X → ℂ}

include hS in
/-- Auxiliary for the dual lemmas of lecture 36 (HS memo, Lemmas `irreducible`',
`thin-module-structure`'): `F_{r+i} w*ᵢ = w*ᵢ`. -/
theorem F_mulVec_wstar (_hw₀ : w₀ ∈ comp F r W) (i : ℕ) :
    F (r + i) *ᵥ wstar F B r w₀ i = wstar F B r w₀ i := by
  rw [wstar, hS.FF, ite_eq_left rfl]

include hS in
/-- Auxiliary for the dual lemmas of lecture 36 (HS memo, Lemmas `irreducible`',
`thin-module-structure`'): `w*ᵢ ∈ W`. -/
theorem wstar_mem (hW : Stable F B W) (hw₀ : w₀ ∈ comp F r W) (i : ℕ) :
    wstar F B r w₀ i ∈ comp F (r + i) W := by
  refine comp_mem ?_
  have hw₀W : w₀ ∈ W := comp_le hW r hw₀
  induction i with
  | zero => simpa using hw₀W
  | succ n ih => rw [pow_succ', ← mulVec_mulVec]; exact hW.1 _ ih

include hS in
/-- Auxiliary for the dual lemmas of lecture 36 (HS memo, Lemmas `irreducible`',
`thin-module-structure`'): `F_j Bⁱ w*₀ = 0` for `j > r + i`. -/
theorem F_mulVec_pow_eq_zero_of_gt (hw₀ : w₀ ∈ comp F r W) :
    ∀ i k, r + i < k → F k *ᵥ ((B ^ i) *ᵥ w₀) = 0 := by
  intro i
  induction i with
  | zero =>
    intro k hk
    simp only [pow_zero, one_mulVec]
    exact hS.F_mulVec_of_mem_comp_ne (by omega) hw₀
  | succ n ih =>
    intro k hk
    rw [pow_succ', ← mulVec_mulVec, hS.FB_eq_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : r + n < m
    · rw [ih m hm, mulVec_zero, mulVec_zero]
    · exact hS.FBF_eq_zero (by omega) _

include hS in
/-- Auxiliary for the dual lemmas of lecture 36 (HS memo, Lemmas `irreducible`',
`thin-module-structure`'): `F_j Bⁱ w*₀ = 0` for `j < r` (`r` the endpoint). -/
theorem F_mulVec_pow_eq_zero_of_lt (hW : Stable F B W) (hend : IsFEndpoint F W r)
    (hw₀ : w₀ ∈ comp F r W) {i k : ℕ} (hk : k < r) : F k *ᵥ ((B ^ i) *ᵥ w₀) = 0 := by
  have hmem : (B ^ i) *ᵥ w₀ ∈ W := by
    have hw₀W : w₀ ∈ W := comp_le hW r hw₀
    induction i with
    | zero => simpa using hw₀W
    | succ n ih => rw [pow_succ', ← mulVec_mulVec]; exact hW.1 _ ih
  have := comp_mem (F := F) (j := k) hmem
  rw [hend.2 k hk, Submodule.mem_bot] at this
  exact this

include hS in
/-- `w*_{i+1} = F_{r+i+1} B w*ᵢ`. -/
theorem wstar_succ (hw₀ : w₀ ∈ comp F r W) (i : ℕ) :
    wstar F B r w₀ (i + 1) = F (r + i + 1) *ᵥ (B *ᵥ wstar F B r w₀ i) := by
  rw [wstar, wstar, pow_succ', ← mulVec_mulVec, ← add_assoc, hS.FB_eq_sum, hS.FB_eq_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hS.FF]
  split_ifs with hm
  · subst hm; rfl
  · by_cases hm' : r + i < m
    · simp only [hS.F_mulVec_pow_eq_zero_of_gt hw₀ i m hm', mulVec_zero]
    · rw [hS.FBF_eq_zero (by omega), mulVec_zero, mulVec_zero]

include hS in
/-- Auxiliary for the dual lemmas of lecture 36 (HS memo, Lemmas `irreducible`',
`thin-module-structure`'): for thin `W`, `F_jW = Span{v}` for any `0 ≠ v ∈ F_jW`. -/
theorem comp_eq_span_of_ne {j : ℕ} (hthin : FThin F W) {v : X → ℂ} (hv : v ∈ comp F j W)
    (hv0 : v ≠ 0) : comp F j W = Submodule.span ℂ {v} := by
  refine le_antisymm (fun u hu => ?_) ?_
  · obtain ⟨c, rfl⟩ := exists_smul_of_finrank_le_one_complex (hthin j) hv hu hv0
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hv

include hS in
/-- **Lemma `thin-module-structure`' (iiia)**, nonvanishing: `w*ᵢ ≠ 0` for `i ≤ d*`. -/
theorem wstar_ne_zero (hirr : Irred F B W) (hthin : FThin F W) (hdiam : IsFDiameter F W r d)
    (hw₀ : w₀ ∈ comp F r W) (hw₀ne : w₀ ≠ 0) : ∀ i, i ≤ d → wstar F B r w₀ i ≠ 0 := by
  intro i
  induction i with
  | zero => intro _; rw [wstar, pow_zero, one_mulVec, add_zero, hS.F_mulVec_of_mem_comp hw₀]
            exact hw₀ne
  | succ n ih =>
    intro hn
    have hn0 := ih (by omega)
    have hmem := hS.wstar_mem hirr.1 hw₀ n
    have hspan := hS.comp_eq_span_of_ne hthin hmem hn0
    obtain ⟨u, hu, hune⟩ := (hS.FBF_ne_zero hirr (j := r + n) (hdiam.1 _ (by omega) (by omega))
      (hdiam.1 _ (by omega) (by omega))).1
    have hFu : F (r + n) *ᵥ u ∈ comp F (r + n) W := comp_mem hu
    rw [hspan] at hFu
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hFu
    rw [← hc, mulVec_smul, mulVec_smul] at hune
    rw [hS.wstar_succ hw₀]
    intro h0
    apply hune
    rw [h0, smul_zero]

include hS in
/-- Auxiliary for the dual lemmas of lecture 36 (HS memo, Lemmas `irreducible`',
`thin-module-structure`'): `w*ᵢ = 0` for `i > d*`. -/
theorem wstar_eq_zero_of_gt (hW : Stable F B W) (hdiam : IsFDiameter F W r d)
    (hw₀ : w₀ ∈ comp F r W) {i : ℕ} (hi : d < i) : wstar F B r w₀ i = 0 := by
  have hmem := hS.wstar_mem hW hw₀ i
  by_contra h
  have hb : comp F (r + i) W ≠ ⊥ := fun hb => h (by rw [hb, Submodule.mem_bot] at hmem; exact hmem)
  have := (hdiam.2 _ hb).2
  omega

include hS in
/-- **Lemma `thin-module-structure`' (iiia)**: `w*₀, …, w*_{d*}` span `W`. -/
theorem span_wstar (hirr : Irred F B W) (hthin : FThin F W) (hdiam : IsFDiameter F W r d)
    (hw₀ : w₀ ∈ comp F r W) (hw₀ne : w₀ ≠ 0) :
    Submodule.span ℂ (Set.range fun i : Fin (d + 1) => wstar F B r w₀ i) = W := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact comp_le hirr.1 _ (hS.wstar_mem hirr.1 hw₀ i)
  · intro u hu
    rw [hS.decomp u]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : comp F k W = ⊥
    · have := comp_mem (F := F) (j := k) hu
      rw [hk, Submodule.mem_bot] at this
      rw [this]; exact Submodule.zero_mem _
    · obtain ⟨h1, h2⟩ := hdiam.2 k hk
      have hne := hS.wstar_ne_zero hirr hthin hdiam hw₀ hw₀ne (k - r) (by omega)
      have hmem := hS.wstar_mem hirr.1 hw₀ (k - r)
      rw [show r + (k - r) = k by omega] at hmem
      have hFu : F k *ᵥ u ∈ comp F k W := comp_mem hu
      rw [hS.comp_eq_span_of_ne hthin hmem hne] at hFu
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hFu
      rw [← hc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k - r, by omega⟩, rfl⟩)

include hS in
/-- **Lemma `thin-module-structure`' (iiia)**: `w*₀, …, w*_{d*}` are linearly independent. -/
theorem linearIndependent_wstar (hirr : Irred F B W) (hthin : FThin F W)
    (hdiam : IsFDiameter F W r d) (hw₀ : w₀ ∈ comp F r W) (hw₀ne : w₀ ≠ 0) :
    LinearIndependent ℂ (fun i : Fin (d + 1) => wstar F B r w₀ i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (fun v => F (r + j) *ᵥ v) hg
  simp only [mulVec_sum, mulVec_smul, mulVec_zero] at h
  rw [Finset.sum_eq_single j] at h
  · rw [hS.F_mulVec_wstar hw₀] at h
    exact (smul_eq_zero.1 h).resolve_right
      (hS.wstar_ne_zero hirr hthin hdiam hw₀ hw₀ne j (Nat.le_of_lt_succ j.isLt))
  · intro i _ hij
    rw [hS.F_mulVec_of_mem_comp_ne (W := W) (j := r + i) ?_ (hS.wstar_mem hirr.1 hw₀ i),
      smul_zero]
    intro h'; exact hij (Fin.ext (by omega))
  · intro h'; exact absurd (Finset.mem_univ j) h'

include hS in
/-- **Lemma `thin-module-structure`' (iiia)**, dimension: `dim W = d* + 1`. -/
theorem finrank_eq (hirr : Irred F B W) (hthin : FThin F W) (hdiam : IsFDiameter F W r d)
    (hend : IsFEndpoint F W r) : Module.finrank ℂ W = d + 1 := by
  obtain ⟨w₀, hw₀, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hend.1
  rw [← hS.span_wstar hirr hthin hdiam hw₀ hw₀ne,
    finrank_span_eq_card (hS.linearIndependent_wstar hirr hthin hdiam hw₀ hw₀ne),
    Fintype.card_fin]

include hS in
/-- Definition of `a*ᵢ`, `x*ᵢ` (HS memo, lecture 36): for a thin (w.r.t. `F`) stable module the
scalars exist. -/
theorem exists_scalars (hW : Stable F B W) (hthin : FThin F W) (r : ℕ) :
    (∃ a : ℕ → ℂ, HasAStar F B W r a) ∧ ∃ xs : ℕ → ℂ, HasXStar F B W r xs := by
  constructor
  · have : ∀ i, ∃ c : ℂ, ∀ v ∈ comp F (r + i) W, F (r + i) *ᵥ (B *ᵥ v) = c • v := fun i => by
      obtain ⟨c, hc⟩ := exists_scalar_of_finrank_le_one (hthin _) (M := F (r + i) * B)
        (fun v hv => by rw [← mulVec_mulVec]; exact comp_mem (hW.1 v (comp_le hW _ hv)))
      exact ⟨c, fun v hv => by rw [mulVec_mulVec]; exact hc v hv⟩
    choose a ha using this
    exact ⟨a, ha⟩
  · have : ∀ i, ∃ c : ℂ, ∀ v ∈ comp F (r + i - 1) W,
        (F (r + i - 1) * B * F (r + i) * B) *ᵥ v = c • v := fun i =>
      exists_scalar_of_finrank_le_one (hthin _) (fun v hv => by
        rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
        exact comp_mem (hW.1 _ (hW.2 _ _ (hW.1 v (comp_le hW _ hv)))))
    choose xs hxs using this
    refine ⟨xs, fun i v _ hv => ?_⟩
    rw [← hxs i v hv]
    simp only [mulVec_mulVec, Matrix.mul_assoc]

include hS in
/-- Three-term decomposition `B v = F_{m+1}Bv + F_mBv + F_{m-1}Bv` for `v ∈ F_mV`. -/
theorem B_mulVec_three {m : ℕ} {v : X → ℂ} (hv : F m *ᵥ v = v) :
    B *ᵥ v = F (m + 1) *ᵥ (B *ᵥ v) + F m *ᵥ (B *ᵥ v)
      + (if 1 ≤ m then F (m - 1) *ᵥ (B *ᵥ v) else 0) := by
  set g : ℕ → X → ℂ := fun k => F k *ᵥ (B *ᵥ v) with hg
  have hzero : ∀ k, k ≠ m + 1 → k ≠ m → (1 ≤ m → k ≠ m - 1) → g k = 0 := by
    intro k h1 h2 h3
    simp only [hg]
    rw [← hv]
    exact hS.FBF_eq_zero (by omega) v
  set T : Finset ℕ := if 1 ≤ m then {m + 1, m, m - 1} else {m + 1, m} with hT
  have hsum : ∑ k ∈ Finset.range (N + 1), g k = ∑ k ∈ T, g k := by
    have e2 : ∑ k ∈ T, g k = ∑ k ∈ Finset.range (N + 1) ∪ T, g k := by
      refine Finset.sum_subset Finset.subset_union_right ?_
      intro k _ hk
      apply hzero
      · intro h; apply hk; rw [hT]; split_ifs <;> simp [h]
      · intro h; apply hk; rw [hT]; split_ifs <;> simp [h]
      · intro hm h; apply hk; rw [hT, ite_eq_left hm]; simp [h]
    have e1 : ∑ k ∈ Finset.range (N + 1), g k = ∑ k ∈ Finset.range (N + 1) ∪ T, g k := by
      refine Finset.sum_subset Finset.subset_union_left ?_
      intro k hk1 hk
      have hk' : N < k := by
        rcases Finset.mem_union.1 hk1 with h | h
        · exact absurd h hk
        · by_contra hc; exact hk (Finset.mem_range.2 (by omega))
      simp only [hg]
      rw [hS.F_eq_zero_of_gt hk', zero_mulVec]
    rw [e1, ← e2]
  have hdec : B *ᵥ v = ∑ k ∈ Finset.range (N + 1), g k := hS.decomp _
  calc B *ᵥ v = ∑ k ∈ T, g k := hdec.trans hsum
    _ = g (m + 1) + g m + (if 1 ≤ m then g (m - 1) else 0) := by
      rw [hT]
      split_ifs with hm
      · rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
          Finset.sum_singleton, add_assoc]
      · rw [Finset.sum_insert (by simp), Finset.sum_singleton, add_zero]

include hS in
/-- **Lemma `thin-module-structure`' (iiib)**:
`B w*ᵢ = w*_{i+1} + a*ᵢ w*ᵢ + x*ᵢ w*_{i-1}` (with `w*_{-1} = 0`). -/
theorem B_mulVec_wstar (hW : Stable F B W) (hend : IsFEndpoint F W r)
    (hw₀ : w₀ ∈ comp F r W) {a xs : ℕ → ℂ} (ha : HasAStar F B W r a) (hx : HasXStar F B W r xs)
    (i : ℕ) :
    B *ᵥ wstar F B r w₀ i = wstar F B r w₀ (i + 1) + a i • wstar F B r w₀ i
      + (if 1 ≤ i then xs i • wstar F B r w₀ (i - 1) else 0) := by
  rw [hS.B_mulVec_three (hS.F_mulVec_wstar hw₀ i), ← hS.wstar_succ hw₀,
    ha i _ (hS.wstar_mem hW hw₀ i)]
  congr 1
  by_cases hi : 1 ≤ i
  · rw [ite_eq_left (by omega), ite_eq_left hi]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [hS.wstar_succ hw₀ j, show r + (j + 1) - 1 = r + (j + 1) - 1 from rfl]
    have hmem := hS.wstar_mem hW hw₀ j
    rw [show r + (j + 1) - 1 = r + j by omega, show r + j + 1 = r + (j + 1) by omega]
    have := hx (j + 1) (wstar F B r w₀ j) (by omega)
      (by rw [show r + (j + 1) - 1 = r + j by omega]; exact hmem)
    rw [show r + (j + 1) - 1 = r + j by omega] at this
    rw [this, show j + 1 - 1 = j by omega]
  · obtain rfl : i = 0 := by omega
    simp only [add_zero]
    split_ifs with hr
    · have hmem : F (r - 1) *ᵥ (B *ᵥ wstar F B r w₀ 0) ∈ comp F (r - 1) W :=
        comp_mem (hW.1 _ (comp_le hW _ (hS.wstar_mem hW hw₀ 0)))
      rw [hend.2 (r - 1) (by omega), Submodule.mem_bot] at hmem
      exact hmem
    · rfl

include hS in
/-- **Lemma `thin-module-structure`' (iva)**: `p*ᵢ(B) w*₀ = w*ᵢ` for all `i`, where `p*ᵢ` are
defined by the recurrence of (iv) (the library's `thinPoly a* x*`). -/
theorem thinPoly_aeval_wstar (hW : Stable F B W) (hend : IsFEndpoint F W r)
    (hw₀ : w₀ ∈ comp F r W) {a xs : ℕ → ℂ} (ha : HasAStar F B W r a) (hx : HasXStar F B W r xs) :
    ∀ i, (Polynomial.aeval B (thinPoly a xs i)) *ᵥ w₀ = wstar F B r w₀ i := by
  have hw0 : wstar F B r w₀ 0 = w₀ := by
    rw [wstar, pow_zero, one_mulVec, add_zero, hS.F_mulVec_of_mem_comp hw₀]
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i, ih with
    | 0, _ => simp [thinPoly, hw0]
    | 1, _ =>
      have h := hS.B_mulVec_wstar hW hend hw₀ ha hx 0
      simp only [hw0, zero_add] at h
      simp only [thinPoly, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_mulVec,
        Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, h]
      abel_nf
    | j + 2, ih =>
      have h := hS.B_mulVec_wstar hW hend hw₀ ha hx (j + 1)
      simp only [show 1 ≤ j + 1 from by omega, ite_true, show j + 1 - 1 = j from rfl] at h
      have e1 := ih (j + 1) (by omega)
      have e0 := ih j (by omega)
      simp only [thinPoly, map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, sub_mulVec,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mulVec,
        ← mulVec_mulVec, e1, e0, h]
      abel


include hS in
/-- Every vector of `W` is `q(B) w*₀` for a polynomial `q` of degree `≤ d*` (proof of
Corollary `thin-is-dualthin`': `W = M* w*₀`). -/
theorem exists_aeval_of_mem (hirr : Irred F B W) (hthin : FThin F W) (hend : IsFEndpoint F W r)
    (hdiam : IsFDiameter F W r d) (hw₀ : w₀ ∈ comp F r W) (hw₀ne : w₀ ≠ 0)
    {a xs : ℕ → ℂ} (ha : HasAStar F B W r a) (hx : HasXStar F B W r xs) {v : X → ℂ}
    (hv : v ∈ W) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ d ∧ v = (Polynomial.aeval B q) *ᵥ w₀ := by
  rw [← hS.span_wstar hirr hthin hdiam hw₀ hw₀ne, Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c, rfl⟩ := hv
  refine ⟨∑ i : Fin (d + 1), Polynomial.C (c i) * thinPoly a xs i, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [(thinPoly_monic_degree a xs i).2]
    exact Nat.le_of_lt_succ i.isLt
  · rw [map_sum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [aeval_C_mul, Matrix.smul_mulVec, hS.thinPoly_aeval_wstar hirr.1 hend hw₀ ha hx]

include hS in
/-- The `(r+e)`-th component of `q(B) w*₀` for `deg q ≤ e` is `[λᵉ]q · w*ₑ`. -/
theorem F_aeval_mulVec (hw₀ : w₀ ∈ comp F r W) {q : Polynomial ℂ} {e : ℕ}
    (hq : q.natDegree ≤ e) :
    F (r + e) *ᵥ ((Polynomial.aeval B q) *ᵥ w₀) = q.coeff e • wstar F B r w₀ e := by
  rw [Polynomial.aeval_eq_sum_range' (p := q) (n := e + 1) (by omega), Matrix.sum_mulVec,
    Matrix.mulVec_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · rw [Matrix.smul_mulVec, Matrix.mulVec_smul, wstar]
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul,
      hS.F_mulVec_pow_eq_zero_of_gt hw₀ k (r + e) (by omega), smul_zero]

include hS in
/-- A nonzero polynomial of degree `≤ d*` does not kill `w*₀`. -/
theorem aeval_mulVec_ne_zero (hirr : Irred F B W) (hthin : FThin F W)
    (hdiam : IsFDiameter F W r d) (hw₀ : w₀ ∈ comp F r W) (hw₀ne : w₀ ≠ 0)
    {q : Polynomial ℂ} (hq0 : q ≠ 0) (hqd : q.natDegree ≤ d) :
    (Polynomial.aeval B q) *ᵥ w₀ ≠ 0 := by
  intro h
  have h1 := hS.F_aeval_mulVec hw₀ (le_refl q.natDegree)
  rw [h, Matrix.mulVec_zero, Polynomial.coeff_natDegree] at h1
  exact (smul_eq_zero.1 h1.symm).elim (Polynomial.leadingCoeff_ne_zero.2 hq0)
    (hS.wstar_ne_zero hirr hthin hdiam hw₀ hw₀ne _ hqd)

include hS in
/-- **Lemma `thin-module-structure`' (ivb)**: `p*_{d*+1}` is the minimal polynomial of `B|_W`:
it is monic of degree `d* + 1`, `p*_{d*+1}(B)` vanishes on `W`, and it divides every
polynomial `q` with `q(B)W = 0`. -/
theorem thinPoly_minimal (hirr : Irred F B W) (hthin : FThin F W) (hend : IsFEndpoint F W r)
    (hdiam : IsFDiameter F W r d) {a xs : ℕ → ℂ} (ha : HasAStar F B W r a)
    (hx : HasXStar F B W r xs) :
    (thinPoly a xs (d + 1)).Monic ∧ (thinPoly a xs (d + 1)).natDegree = d + 1 ∧
    (∀ v ∈ W, (Polynomial.aeval B (thinPoly a xs (d + 1))) *ᵥ v = 0) ∧
    (∀ q : Polynomial ℂ, (∀ v ∈ W, (Polynomial.aeval B q) *ᵥ v = 0) →
      thinPoly a xs (d + 1) ∣ q) := by
  obtain ⟨w₀, hw₀, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hend.1
  have hw₀W : w₀ ∈ W := comp_le hirr.1 r hw₀
  obtain ⟨hmon, hdeg⟩ := thinPoly_monic_degree a xs (d + 1)
  have hkill : ∀ v ∈ W, (Polynomial.aeval B (thinPoly a xs (d + 1))) *ᵥ v = 0 := by
    intro v hv
    obtain ⟨q, -, rfl⟩ := hS.exists_aeval_of_mem hirr hthin hend hdiam hw₀ hw₀ne ha hx hv
    rw [Matrix.mulVec_mulVec, ← Polynomial.aeval_mul, mul_comm, Polynomial.aeval_mul,
      ← Matrix.mulVec_mulVec, hS.thinPoly_aeval_wstar hirr.1 hend hw₀ ha hx,
      hS.wstar_eq_zero_of_gt hirr.1 hdiam hw₀ (by omega), Matrix.mulVec_zero]
  refine ⟨hmon, hdeg, hkill, fun q hq => ?_⟩
  have hP1 : thinPoly a xs (d + 1) ≠ 1 := by
    intro h; rw [h, Polynomial.natDegree_one] at hdeg; omega
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hmon]
  by_contra hne
  have hlt := Polynomial.natDegree_modByMonic_lt q hmon hP1
  rw [hdeg] at hlt
  apply hS.aeval_mulVec_ne_zero hirr hthin hdiam hw₀ hw₀ne hne (by omega)
  have hrem : q %ₘ thinPoly a xs (d + 1)
      = q - thinPoly a xs (d + 1) * (q /ₘ thinPoly a xs (d + 1)) := by
    rw [eq_sub_iff_add_eq, Polynomial.modByMonic_add_div]
  rw [hrem, map_sub, Matrix.sub_mulVec, hq w₀ hw₀W, Polynomial.aeval_mul, ← Matrix.mulVec_mulVec,
    hkill _ (aeval_mulVec_mem_of_stable hirr.1.1 _ w₀ hw₀W), sub_zero]

/-- `⟨u, Mv⟩ = ⟨Mu, v⟩` for a Hermitian matrix `M`. -/
theorem star_dotProduct_mulVec_herm {M : Matrix X X ℂ} (hM : Mᴴ = M) (u v : X → ℂ) :
    star u ⬝ᵥ (M *ᵥ v) = star (M *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, hM]

include hS in
/-- **Lemma `thin-module-structure`' (i), (ii)**: when the `F i` and `B` are Hermitian (as
`E_i` and `A*` are), `a*ᵢ ∈ ℝ` for `0 ≤ i ≤ d*` and `x*ᵢ ∈ ℝ_{>0}` for `1 ≤ i ≤ d*`. -/
theorem scalars_real (hFh : ∀ i, (F i)ᴴ = F i) (hBh : Bᴴ = B) (hirr : Irred F B W)
    (hthin : FThin F W) (hend : IsFEndpoint F W r) (hdiam : IsFDiameter F W r d)
    {a xs : ℕ → ℂ} (ha : HasAStar F B W r a) (hx : HasXStar F B W r xs) :
    (∀ i, i ≤ d → ∃ c : ℝ, a i = (c : ℂ)) ∧
    (∀ i, 1 ≤ i → i ≤ d → ∃ c : ℝ, 0 < c ∧ xs i = (c : ℂ)) := by
  obtain ⟨w₀, hw₀, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hend.1
  have hne := hS.wstar_ne_zero hirr hthin hdiam hw₀ hw₀ne
  constructor
  · intro i hi
    set v := wstar F B r w₀ i
    have hv0 : v ≠ 0 := hne i hi
    have hFv : F (r + i) *ᵥ v = v := hS.F_mulVec_wstar hw₀ i
    have h1 : a i * (star v ⬝ᵥ v) = star v ⬝ᵥ (B *ᵥ v) := by
      rw [← smul_eq_mul, ← dotProduct_smul, ← ha i v (hS.wstar_mem hirr.1 hw₀ i),
        star_dotProduct_mulVec_herm (hFh _), hFv]
    have hz : star (star v ⬝ᵥ (B *ᵥ v)) = star v ⬝ᵥ (B *ᵥ v) := by
      rw [star_dotProduct_symm, star_dotProduct_mulVec_herm hBh]
    have hn : star v ⬝ᵥ v ≠ 0 := fun h => hv0 (star_dotProduct_self_eq_zero h)
    have hconj : star (a i) = a i := by
      have h2 : star (a i) * (star v ⬝ᵥ v) = a i * (star v ⬝ᵥ v) := by
        have := congrArg star h1
        rw [star_mul, star_dotProduct_self_real, hz, ← h1, mul_comm] at this
        exact this
      exact mul_right_cancel₀ hn h2
    exact Complex.conj_eq_iff_real.1 hconj
  · intro i hi hid
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    set v := wstar F B r w₀ j
    set w := wstar F B r w₀ (j + 1)
    have hv0 : v ≠ 0 := hne j (by omega)
    have hw0 : w ≠ 0 := hne (j + 1) hid
    have hvmem : v ∈ comp F (r + (j + 1) - 1) W := by
      rw [show r + (j + 1) - 1 = r + j by omega]; exact hS.wstar_mem hirr.1 hw₀ j
    have hFv : F (r + (j + 1) - 1) *ᵥ v = v := by
      rw [show r + (j + 1) - 1 = r + j by omega]; exact hS.F_mulVec_wstar hw₀ j
    have hwdef : w = F (r + (j + 1)) *ᵥ (B *ᵥ v) := by
      show wstar F B r w₀ (j + 1) = _
      rw [hS.wstar_succ hw₀ j, show r + j + 1 = r + (j + 1) by omega]
    have hFF : F (r + (j + 1)) * F (r + (j + 1)) = F (r + (j + 1)) := by
      rw [hS.mul, ite_eq_left rfl]
    have key : xs (j + 1) * (star v ⬝ᵥ v) = star w ⬝ᵥ w := by
      rw [← smul_eq_mul, ← dotProduct_smul, ← hx (j + 1) v (by omega) hvmem,
        star_dotProduct_mulVec_herm (hFh _), hFv, star_dotProduct_mulVec_herm hBh, hwdef,
        star_dotProduct_mulVec_herm (hFh _)]
      conv_rhs => rw [star_dotProduct_mulVec_herm (hFh _), mulVec_mulVec, hFF]
    rw [star_dotProduct_self_eq_ofReal, star_dotProduct_self_eq_ofReal] at key
    have hpv := vnorm_pos hv0
    have hpw := vnorm_pos hw0
    refine ⟨(vnorm w * vnorm w) / (vnorm v * vnorm v), by positivity, ?_⟩
    rw [Complex.ofReal_div, eq_div_iff (by
      rw [Complex.ofReal_ne_zero]; positivity), key]

end IsBandSystem

end BandSystem

/-! ## Lemma 34.3 (iv): polynomial helpers -/

/-- If `A J = c J`, then `p(A) J = p(c) J`. -/
theorem aeval_mul_of_mul_eq_smul {X : Type*} [Fintype X] [DecidableEq X]
    {A J : Matrix X X ℂ} {c : ℂ} (h : A * J = c • J) (p : Polynomial ℂ) :
    Polynomial.aeval A p * J = p.eval c • J := by
  have hpow : ∀ n : ℕ, A ^ n * J = c ^ n • J := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, h, smul_smul, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.add_mul, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, ← Algebra.smul_def, Matrix.smul_mul,
      hpow, smul_smul]

/-- If `J A = c J`, then `J p(A) = p(c) J`. -/
theorem mul_aeval_of_mul_eq_smul {X : Type*} [Fintype X] [DecidableEq X]
    {A J : Matrix X X ℂ} {c : ℂ} (h : J * A = c • J) (p : Polynomial ℂ) :
    J * Polynomial.aeval A p = p.eval c • J := by
  have hpow : ∀ n : ℕ, J * A ^ n = c ^ n • J := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, h, smul_smul, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.mul_add, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, ← Algebra.smul_def, Matrix.mul_smul,
      hpow, smul_smul]

/-! ## The dual lemmas of lecture 36 for a `Q`-polynomial graph: `F = E`, `B = A*` -/

namespace QPolyData

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} {x : X} {D : ℕ} {Y : DRGData G x D} (Q : QPolyData Y)

/-- The primitive idempotents `E₀, …, E_D` indexed by `ℕ` (`E_i = 0` for `i > D`). -/
def EN (i : ℕ) : Matrix X X ℂ := if h : i ≤ D then Q.E ⟨i, Nat.lt_succ_of_le h⟩ else 0

/-- The `ℕ`-indexed idempotents (dual lemmas of lecture 36): `EN i = E_i` for `i ≤ D`. -/
theorem EN_of_le {i : ℕ} (h : i ≤ D) : Q.EN i = Q.E ⟨i, Nat.lt_succ_of_le h⟩ := dite_eq_left h

/-- The `ℕ`-indexed idempotents (dual lemmas of lecture 36): `EN i = 0` for `i > D`. -/
theorem EN_of_gt {i : ℕ} (h : D < i) : Q.EN i = 0 := dite_eq_right (by omega)

/-- The `ℕ`-indexed idempotents (dual lemmas of lecture 36): `EN i = E_i` for `i : Fin (D+1)`. -/
theorem EN_fin (i : Fin (D + 1)) : Q.EN i = Q.E i := by
  rw [Q.EN_of_le (Nat.le_of_lt_succ i.isLt)]

/-- `E₀, …, E_D` and `A*` form a band system: this is Lemma `irreducible`' (i) (the vanishing
part, `E_i A* E_j = 0` for `|i - j| > 1`, library `E_mul_Astar_mul_E_eq_zero`). -/
theorem isBandSystem : BandSystem.IsBandSystem Q.EN Y.Astar D where
  mul i j := by
    by_cases hi : i ≤ D
    · by_cases hj : j ≤ D
      · rw [Q.EN_of_le hi, Q.EN_of_le hj, Q.E_mul]
        by_cases hij : i = j
        · subst hij; simp
        · rw [ite_eq_right (fun h => hij (congrArg Fin.val h)), ite_eq_right hij]
      · rw [Q.EN_of_gt (i := j) (by omega), mul_zero, ite_eq_right (by omega)]
    · rw [Q.EN_of_gt (i := i) (by omega), zero_mul]; split_ifs <;> rfl
  sum := by
    rw [Finset.sum_range (fun i => Q.EN i)]
    simp only [EN_fin]
    exact Q.E_sum
  band i j h := by
    by_cases hi : i ≤ D
    · by_cases hj : j ≤ D
      · rw [Q.EN_of_le hi, Q.EN_of_le hj]
        exact Q.E_mul_Astar_mul_E_eq_zero (by simpa using h)
      · rw [Q.EN_of_gt (i := j) (by omega), mul_zero]
    · rw [Q.EN_of_gt (i := i) (by omega), zero_mul, zero_mul]

/-- The idempotents `E_i` are Hermitian (used for Lemma `thin-module-structure`' (i), (ii), lecture
36). -/
theorem EN_herm (i : ℕ) : (Q.EN i)ᴴ = Q.EN i := by
  by_cases hi : i ≤ D
  · rw [Q.EN_of_le hi, Q.E_herm]
  · rw [Q.EN_of_gt (by omega), conjTranspose_zero]

omit Q in
/-- `A* = A*(x)` is Hermitian (used for Lemma `thin-module-structure`' (i), (ii), lecture 36). -/
theorem Astar_herm : (Y.Astar)ᴴ = Y.Astar := by
  rw [QPolyData.Astar_eq_diagonal_aux, diagonal_conjTranspose]
  congr 1
  funext y
  simp only [Pi.star_apply, DRGData.thetaNat]
  split_ifs <;> simp

/-- `A* ∈ T(x)` (dual lemmas of lecture 36). -/
theorem Astar_mem_T : Y.Astar ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra := by
  rw [DRGData.Astar]
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _
    (subconst_mem_subconstituentAlgebra G x i) _

/-- `E_i ∈ T(x)` (dual lemmas of lecture 36). -/
theorem EN_mem_T (i : ℕ) : Q.EN i ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra := by
  by_cases hi : i ≤ D
  · rw [Q.EN_of_le hi]
    exact boseMesner_le_subconstituentAlgebra G x (Q.E_mem _)
  · rw [Q.EN_of_gt (by omega)]; exact Subalgebra.zero_mem _

include Q in
/-- `θ*` is injective on `{0, …, D}` (as `thetaNat`). -/
theorem thetaNat_inj {i j : ℕ} (hi : i ≤ D) (hj : j ≤ D) (h : Y.thetaNat i = Y.thetaNat j) :
    i = j := by
  rw [DRGData.thetaNat_of_le hi, DRGData.thetaNat_of_le hj, Complex.ofReal_inj] at h
  exact congrArg Fin.val (Q.thetaStar_injective h)

include Q in
/-- `E*_i` is a polynomial in `A*`: `E*_i = Lᵢ(A*)` for the Lagrange polynomial at `θ*ᵢ`
(the `θ*ᵢ` being distinct). -/
theorem subconst_eq_aeval_Astar {i : ℕ} (hi : i ≤ D) :
    subconst (𝕜 := ℂ) G x i = Polynomial.aeval Y.Astar
      (lagrangePoly ((Finset.range (D + 1)).image Y.thetaNat) (Y.thetaNat i)) := by
  rw [QPolyData.Astar_eq_diagonal_aux, aeval_diagonal', subconst]
  congr 1
  funext y
  have hy := Y.diam y
  have hmem : Y.thetaNat (G.dist x y) ∈ (Finset.range (D + 1)).image Y.thetaNat :=
    Finset.mem_image.2 ⟨_, Finset.mem_range.2 (by omega), rfl⟩
  by_cases h : G.dist x y = i
  · rw [ite_eq_left h, h, lagrangePoly_eval_self _ (h ▸ hmem)]
  · rw [ite_eq_right h, lagrangePoly_eval_of_ne hmem (fun e => h (Q.thetaNat_inj hy hi e))]

include Q in
/-- `E*_i = 0` for `i > D` (dual lemmas of lecture 36). -/
theorem subconst_eq_zero_of_gt {i : ℕ} (hi : D < i) : subconst (𝕜 := ℂ) G x i = 0 := by
  rw [subconst]
  ext u v
  rw [diagonal_apply, Matrix.zero_apply]
  have := Y.diam u
  split_ifs <;> first | rfl | omega

/-- A subspace is a `T(x)`-module iff it is stable under `A*` and every `E_j`. -/
theorem isStable_iff {U : Submodule ℂ (X → ℂ)} :
    IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra U ↔
      BandSystem.Stable Q.EN Y.Astar U := by
  constructor
  · intro h
    exact ⟨fun u hu => h _ (Astar_mem_T (Y := Y)) u hu, fun j u hu => h _ (Q.EN_mem_T j) u hu⟩
  · rintro ⟨hA, hE⟩
    refine isStable_of_generators (fun v hv => ?_) (fun i v hv => ?_)
    · rw [Q.adj_eq_sum, Matrix.sum_mulVec]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [Matrix.smul_mulVec, ← Q.EN_fin j]
      exact U.smul_mem _ (hE j v hv)
    · by_cases hi : i ≤ D
      · rw [Q.subconst_eq_aeval_Astar hi]
        exact aeval_mulVec_mem_of_stable hA _ v hv
      · rw [Q.subconst_eq_zero_of_gt (by omega), zero_mulVec]
        exact U.zero_mem

/-- Irreducible `T(x)`-modules are the irreducible modules of the band system `(E, A*)` (dual lemmas
of lecture 36, via `T = ⟨M, A*⟩`). -/
theorem isIrreducible_iff {W : Submodule ℂ (X → ℂ)} :
    IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W ↔
      BandSystem.Irred Q.EN Y.Astar W := by
  simp only [IsIrreducible, BandSystem.Irred, Q.isStable_iff]

omit Q in
/-- `E*_i q(A*) = q(θ*ᵢ) E*_i`. -/
theorem subconst_mul_aeval_Astar (i : ℕ) (q : Polynomial ℂ) :
    subconst (𝕜 := ℂ) G x i * Polynomial.aeval Y.Astar q
      = q.eval (Y.thetaNat i) • subconst (𝕜 := ℂ) G x i := by
  induction q using Polynomial.induction_on with
  | C a => rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
      Polynomial.eval_C]
  | add p q hp hq => rw [map_add, mul_add, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, ← mul_assoc, h, Polynomial.aeval_X, smul_mul_assoc,
      DRGData.subconst_mul_Astar, smul_smul]
    congr 1
    simp [mul_assoc]

/-- **Corollary `thin-is-dualthin`' (i)**: a dual thin irreducible `T(x)`-module (`dim E_jW ≤ 1`
for all `j`) is thin.  The proof is the notes': with `0 ≠ w*₀ ∈ E_{r*}W`, `W = M*w*₀`
(here: every vector of `W` is `q(A*) w*₀`, `BandSystem.IsBandSystem.exists_aeval_of_mem`),
so `E*ᵢW = Span(E*ᵢ w*₀)`.  Dual thinness is stated with the `E_j` of the `Q`-polynomial
ordering (`FThin Q.EN W`); `thin_of_dualThinModule` restates it with the library's
`DualThinModule`. -/
theorem thin_of_fThin {W : Submodule ℂ (X → ℂ)}
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : BandSystem.FThin Q.EN W) : ThinModule G x W := by
  have hS := Q.isBandSystem
  have hirr' := Q.isIrreducible_iff.1 hirr
  obtain ⟨r, d, hend, hdiam, -⟩ := hS.exists_endpoint_diameter hirr'
  obtain ⟨w₀, hw₀, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hend.1
  obtain ⟨⟨a, ha⟩, ⟨xs, hx⟩⟩ := hS.exists_scalars hirr'.1 hthin r
  intro i
  have key : subconstImage (𝕜 := ℂ) G x i W
      ≤ Submodule.span ℂ {subconst (𝕜 := ℂ) G x i *ᵥ w₀} := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨q, -, rfl⟩ := hS.exists_aeval_of_mem hirr' hthin hend hdiam hw₀ hw₀ne ha hx hu
    show subconst (𝕜 := ℂ) G x i *ᵥ (Polynomial.aeval Y.Astar q *ᵥ w₀) ∈ _
    rw [mulVec_mulVec, subconst_mul_aeval_Astar, smul_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  exact (Submodule.finrank_mono key).trans (finrank_span_singleton_le_one _)

/-- `q(A) E_j = q(θ_j) E_j`. -/
theorem aeval_adj_mul_E (q : Polynomial ℂ) (j : Fin (D + 1)) :
    Polynomial.aeval (adj (𝕜 := ℂ) G) q * Q.E j = q.eval (Q.theta j) • Q.E j := by
  induction q using Polynomial.induction_on with
  | C a => rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Polynomial.eval_C]
  | add p q hp hq => rw [map_add, add_mul, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, mul_assoc, Polynomial.aeval_X, Q.adj_mul_E,
      mul_smul_comm, h, smul_smul]
    congr 1
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring

/-- `θ_j` is an eigenvalue of `A` (used for Corollary `thin-is-dualthin`', lecture 36). -/
theorem theta_mem_eigFinset (j : Fin (D + 1)) : Q.theta j ∈ eigFinset (adj (𝕜 := ℂ) G) := by
  rw [← isEigenvalue_iff_mem_eigFinset']
  by_contra h
  apply Q.E_ne j
  refine matrix_eq_zero_of_mulVec_eq_zero fun v => ?_
  by_contra hv
  exact h ⟨Q.E j *ᵥ v, hv, by rw [mulVec_mulVec, Q.adj_mul_E, smul_mulVec]⟩

/-- The spectral projection of `A` at `θ_j` is the primitive idempotent `E_j`. -/
theorem spectralProj_theta (j : Fin (D + 1)) :
    spectralProj (adj (𝕜 := ℂ) G) (Q.theta j) = Q.E j := by
  have h1 : spectralProj (adj (𝕜 := ℂ) G) (Q.theta j)
      = ∑ i, spectralProj (adj (𝕜 := ℂ) G) (Q.theta j) * Q.E i := by
    rw [← Finset.mul_sum, Q.E_sum, mul_one]
  rw [h1, Finset.sum_eq_single j]
  · rw [spectralProj, Q.aeval_adj_mul_E, lagrangePoly_eval_self _ (Q.theta_mem_eigFinset j),
      one_smul]
  · intro i _ hij
    rw [spectralProj, Q.aeval_adj_mul_E,
      lagrangePoly_eval_of_ne (Q.theta_mem_eigFinset i) (fun e => hij (Q.theta_injective e)),
      zero_smul]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Dual thinness in the library's sense (`dim E_θW ≤ 1` for all spectral projections of `A`)
gives `dim E_jW ≤ 1` for the primitive idempotents of the `Q`-polynomial ordering. -/
theorem fThin_of_dualThinModule {W : Submodule ℂ (X → ℂ)} (h : DualThinModule G W) :
    BandSystem.FThin Q.EN W := by
  intro j
  by_cases hj : j ≤ D
  · have := h (Q.theta ⟨j, Nat.lt_succ_of_le hj⟩)
    rwa [Q.spectralProj_theta, ← Q.EN_of_le hj] at this
  · have : BandSystem.comp Q.EN j W = ⊥ := Q.isBandSystem.comp_eq_bot_of_gt (by omega)
    rw [this, finrank_bot]; exact zero_le_one

include Q in
/-- **Corollary `thin-is-dualthin`' (i)** (`cor:thin-is-dualthin`'), with the library's
`DualThinModule`: a dual thin irreducible `T(x)`-module of a `Q`-polynomial
distance-regular graph is thin. -/
theorem thin_of_dualThinModule {W : Submodule ℂ (X → ℂ)}
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hdual : DualThinModule G W) : ThinModule G x W :=
  Q.thin_of_fThin hirr (Q.fThin_of_dualThinModule hdual)

/-- **Corollary `thin-is-dualthin`' (ii)**: for a dual thin irreducible `T(x)`-module, the
dual diameter equals the diameter, `d* = d = |{i | E*ᵢW ≠ 0}| - 1`.  (Stated with the dual
endpoint `r*` and dual diameter `d*` in the sense of `BandSystem.IsFEndpoint`,
`BandSystem.IsFDiameter` for `F = E`, and `r, d` as in `IsEndpoint`, `IsDiameter`.) -/
theorem dualDiam_eq_diam {W : Submodule ℂ (X → ℂ)}
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : BandSystem.FThin Q.EN W) {rs ds r d : ℕ} (hends : BandSystem.IsFEndpoint Q.EN W rs)
    (hdiams : BandSystem.IsFDiameter Q.EN W rs ds) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) : ds = d := by
  have h1 := Q.isBandSystem.finrank_eq (Q.isIrreducible_iff.1 hirr) hthin hdiams hends
  have h2 := finrank_eq_diam_add_one hirr.1 hirr (Q.thin_of_fThin hirr hthin) hend hdiam
  omega

/-- The dual endpoint of `BandSystem` (`F = E`) is the library's `DRGData.IsDualEndpoint`
(Definition 36.1). -/
theorem isFEndpoint_iff {W : Submodule ℂ (X → ℂ)} {r : ℕ} (hr : r ≤ D) :
    BandSystem.IsFEndpoint Q.EN W r ↔ DRGData.IsDualEndpoint W Q.E ⟨r, Nat.lt_succ_of_le hr⟩ := by
  simp only [BandSystem.IsFEndpoint, DRGData.IsDualEndpoint, BandSystem.comp, Q.EN_of_le hr]
  refine and_congr Iff.rfl ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · have hi' : (i : ℕ) < r := hi
    have := h i hi'
    rwa [Q.EN_fin] at this
  · have := h ⟨i, by omega⟩ (show (i : ℕ) < r from hi)
    rwa [← Q.EN_of_le (by omega : i ≤ D)] at this

/-- **Lemma `irreducible`'** (lecture 36 HS memo, the dual of Lemma 9.1), parts (ii)–(iv), for
an irreducible `T(x)`-module `W` of a `Q`-polynomial graph, with `E₀, …, E_D` (`Q.EN`) and
`A* = A*(x)` in place of `E*₀, …, E*_D` and `A`: (ii) `A* E_jW ⊆ E_{j-1}W + E_jW + E_{j+1}W`;
(iii) `{j | E_jW ≠ 0}` is an interval `r*, …, r*+d*` (the dual endpoint and dual diameter);
(iv) `E_{j±1}A*E_jW ≠ 0` inside that interval.  Part (i) (`E_iA*E_j = 0` for `|i-j| > 1`) is
`QPolyData.isBandSystem`. -/
theorem dual_irreducible {W : Submodule ℂ (X → ℂ)}
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W) :
    (∀ u ∈ W, ∀ j, Y.Astar *ᵥ (Q.EN j *ᵥ u) ∈ BandSystem.comp Q.EN (j - 1) W
        ⊔ BandSystem.comp Q.EN j W ⊔ BandSystem.comp Q.EN (j + 1) W) ∧
      (∃ rs ds, BandSystem.IsFEndpoint Q.EN W rs ∧ BandSystem.IsFDiameter Q.EN W rs ds) ∧
      (∀ j, BandSystem.comp Q.EN j W ≠ ⊥ → BandSystem.comp Q.EN (j + 1) W ≠ ⊥ →
        (∃ u ∈ W, Q.EN (j + 1) *ᵥ (Y.Astar *ᵥ (Q.EN j *ᵥ u)) ≠ 0) ∧
          (∃ u ∈ W, Q.EN j *ᵥ (Y.Astar *ᵥ (Q.EN (j + 1) *ᵥ u)) ≠ 0)) := by
  have hI := Q.isIrreducible_iff.1 hirr
  obtain ⟨rs, ds, h1, h2, -⟩ := Q.isBandSystem.exists_endpoint_diameter hI
  exact ⟨fun u hu j => Q.isBandSystem.band_mem hI.1 hu j, ⟨rs, ds, h1, h2⟩,
    fun j hj hj1 => Q.isBandSystem.FBF_ne_zero hI hj hj1⟩

/-- **Lemma `thin-module-structure`'** (lecture 36 HS memo, the dual of Lemma
`thin-module-structure`), for a dual thin irreducible `T(x)`-module `W` with dual endpoint `r*`
and dual diameter `d*`: `dim W = d* + 1` (iiia); and if `E_{r*+i}A*` acts on `E_{r*+i}W` as `a*ᵢ`
and `E_{r*+i-1}A*E_{r*+i}A*` acts on `E_{r*+i-1}W` as `x*ᵢ`, then `a*ᵢ ∈ ℝ` for `i ≤ d*` and
`x*ᵢ ∈ ℝ_{>0}` for `1 ≤ i ≤ d*` ((i), (ii)), and `p*_{d*+1}` is the minimal polynomial of `A*`
on `W` (ivb).  The vectors `w*ᵢ` and parts (iiib), (iva) are the abstract
`BandSystem.IsBandSystem.B_mulVec_wstar`, `BandSystem.IsBandSystem.thinPoly_aeval_wstar`
applied to `QPolyData.isBandSystem`. -/
theorem dual_thin_module_structure {W : Submodule ℂ (X → ℂ)}
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hdual : DualThinModule G W) {rs ds : ℕ} (hends : BandSystem.IsFEndpoint Q.EN W rs)
    (hdiams : BandSystem.IsFDiameter Q.EN W rs ds) {a xs : ℕ → ℂ}
    (ha : BandSystem.HasAStar Q.EN Y.Astar W rs a)
    (hx : BandSystem.HasXStar Q.EN Y.Astar W rs xs) :
    Module.finrank ℂ W = ds + 1 ∧
      (∀ i, i ≤ ds → ∃ c : ℝ, a i = (c : ℂ)) ∧
      (∀ i, 1 ≤ i → i ≤ ds → ∃ c : ℝ, 0 < c ∧ xs i = (c : ℂ)) ∧
      (∀ v ∈ W, (Polynomial.aeval Y.Astar (thinPoly a xs (ds + 1))) *ᵥ v = 0) ∧
      (∀ q : Polynomial ℂ, (∀ v ∈ W, (Polynomial.aeval Y.Astar q) *ᵥ v = 0) →
        thinPoly a xs (ds + 1) ∣ q) := by
  have hI := Q.isIrreducible_iff.1 hirr
  have hthin := Q.fThin_of_dualThinModule hdual
  have hreal := Q.isBandSystem.scalars_real Q.EN_herm (Astar_herm (Y := Y)) hI hthin hends
    hdiams ha hx
  obtain ⟨-, -, hmin1, hmin2⟩ := Q.isBandSystem.thinPoly_minimal hI hthin hends hdiams ha hx
  exact ⟨Q.isBandSystem.finrank_eq hI hthin hdiams hends, hreal.1, hreal.2, hmin1, hmin2⟩

/-- `E_j m = c E_j` for `m ∈ M`. -/
theorem EN_mul_mem_MbSub (j : ℕ) {m : Matrix X X ℂ} (hm : m ∈ MbSub G) :
    ∃ c : ℂ, Q.EN j * m = c • Q.EN j := by
  have hm' : m ∈ Submodule.span ℂ (Set.range Q.E) := by
    rw [← Q.span_E]; exact hm
  clear hm
  induction hm' using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨i, rfl⟩ := hm
    by_cases hj : j ≤ D
    · rw [Q.EN_of_le hj, Q.E_mul]
      split_ifs
      · exact ⟨1, (one_smul _ _).symm⟩
      · exact ⟨0, (zero_smul _ _).symm⟩
    · exact ⟨0, by rw [Q.EN_of_gt (by omega), zero_mul, smul_zero]⟩
  | zero => exact ⟨0, by rw [mul_zero, zero_smul]⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨c', hc'⟩ := hb
    exact ⟨c + c', by rw [mul_add, hc, hc', add_smul]⟩
  | smul t a _ ha =>
    obtain ⟨c, hc⟩ := ha
    exact ⟨t * c, by rw [mul_smul_comm, hc, smul_smul]⟩

/-! ## Lemma 34.3 (i): the converse direction -/

include Q in
/-- **Lemma 34.3 (i)** (`tv-thin`), the direction "`M*v* ⊆ Mv ⇒ Tv` thin" (the notes' HS memo,
now with the dual lemmas formalized).  Let `0 ≠ v ∈ (E*₁V)_new` (`E*₁v = v`, `Σ v = 0`) be an
eigenvector of `Ã`, `v* = |X|E₁v = Y.E1m *ᵥ v`.  If every `n ∈ M*` has `n v* ∈ Mv`, then
`Tv` is thin.  Proof (the notes'): `Tv = Mv + M*v* = Mv`, so `E_jTv = Span(E_jv)` (`Tv` is dual
thin); `Tv` is irreducible; and a dual thin irreducible module is thin (`thin_of_fThin`). -/
theorem lemma34_3_i_converse {v : X → ℂ} {η : ℂ} (hv0 : v ≠ 0)
    (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) (horth : ∑ z, v z = 0)
    (hA : Y.tildeA *ᵥ v = η • v)
    (hM : ∀ n ∈ NbSub G x, ∃ m ∈ MbSub G, n *ᵥ (Y.E1m *ᵥ v) = m *ᵥ v) :
    ThinModule G x (cyclicModule G x v) := by
  have hJ := DRGData.qe_tildeJ_mulVec_eq_zero Y hv1 horth
  have hirr := Q.cyclicModule_isIrreducible_of_eigen hv0 hv1 hJ hA
  -- `Tv ⊆ Mv`
  have hMv : ∀ u ∈ cyclicModule G x v, ∃ m ∈ MbSub G, u = m *ᵥ v := by
    intro u hu
    rw [Q.cyclicModule_eq_Usp hv1 horth η hA, Usp_aux] at hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨m, hm, rfl⟩ | ⟨n, hn, rfl⟩
      · exact ⟨m, hm, rfl⟩
      · obtain ⟨m, hm, h⟩ := hM n hn
        exact ⟨m, hm, h⟩
    | zero => exact ⟨0, (MbSub G).zero_mem, by rw [zero_mulVec]⟩
    | add a b _ _ ha hb =>
      obtain ⟨m, hm, rfl⟩ := ha
      obtain ⟨m', hm', rfl⟩ := hb
      exact ⟨m + m', (MbSub G).add_mem hm hm', by rw [add_mulVec]⟩
    | smul t a _ ha =>
      obtain ⟨m, hm, rfl⟩ := ha
      exact ⟨t • m, (MbSub G).smul_mem t hm, by rw [smul_mulVec]⟩
  -- `Tv` is dual thin
  have hthin : BandSystem.FThin Q.EN (cyclicModule G x v) := by
    intro j
    have key : BandSystem.comp Q.EN j (cyclicModule G x v)
        ≤ Submodule.span ℂ {Q.EN j *ᵥ v} := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨m, hm, rfl⟩ := hMv u hu
      obtain ⟨c, hc⟩ := Q.EN_mul_mem_MbSub j hm
      show Q.EN j *ᵥ (m *ᵥ v) ∈ _
      rw [mulVec_mulVec, hc, smul_mulVec]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    exact (Submodule.finrank_mono key).trans (finrank_span_singleton_le_one _)
  exact Q.thin_of_fThin hirr hthin

include Q in
/-- **Lemma 34.3 (i)** (`tv-thin`), both directions: for `0 ≠ v ∈ (E*₁V)_new` an eigenvector
of `Ã`, `Tv` is thin iff `M*v* ⊆ Mv` (`lemma34_3_i` and `lemma34_3_i_converse`). -/
theorem lemma34_3_i_iff {v : X → ℂ} {η : ℂ} (hv0 : v ≠ 0)
    (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) (horth : ∑ z, v z = 0)
    (hA : Y.tildeA *ᵥ v = η • v) :
    ThinModule G x (cyclicModule G x v) ↔
      ∀ n ∈ NbSub G x, ∃ m ∈ MbSub G, n *ᵥ (Y.E1m *ᵥ v) = m *ᵥ v :=
  ⟨fun h _ hn => Q.lemma34_3_i hv0 hv1 horth hA h hn,
    fun h => Q.lemma34_3_i_converse hv0 hv1 horth hA h⟩


/-! ## Lemma 34.3 (iv) -/

/-- The family `J̃, E*₁, Ã, Ã², …, Ã^{ℓ-1}` of **Lemma 34.3 (iv)**, indexed by `Fin (ℓ + 1)`:
entry `0` is `J̃` and entry `i + 1` is `E*₁Ãⁱ` (entry `1` is `E*₁`, and `E*₁Ãⁱ = Ãⁱ` for
`i ≥ 1`). -/
def e1TE1Fam (Y : DRGData G x D) (ℓ : ℕ) : Fin (ℓ + 1) → Matrix X X ℂ :=
  Fin.cons Y.tildeJ (fun i : Fin ℓ => subconst (𝕜 := ℂ) G x 1 * Y.tildeA ^ (i : ℕ))

include Q in
/-- `J̃ ≠ 0`. -/
theorem tildeJ_ne_zero : Y.tildeJ ≠ 0 := by
  obtain ⟨y, hy⟩ := Q.exists_adj
  have hd : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hy
  intro h
  have := congrFun (congrFun h y) y
  rw [DRGData.tildeJ_apply] at this
  simp [hd] at this

include Q in
/-- A vector of `(E*₁V)_new` sums to zero. -/
theorem sum_eq_zero_of_mem_newEigenspace {η : ℂ} {v : X → ℂ} (hv : v ∈ Y.newEigenspace η) :
    ∑ z, v z = 0 := by
  obtain ⟨y, hy⟩ := Q.exists_adj
  have hd : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hy
  have h1 := congrFun hv.2.1 y
  have h2 : ∀ z, v z = (if G.dist x z = 1 then 1 else 0) * v z := by
    intro z
    conv_lhs => rw [← hv.1]
    rw [subconst, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, DRGData.tildeJ_apply, hd, ite_true, one_mul,
    Pi.zero_apply] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun z _ => h2 z

omit Q in
/-- `E*₁Ãⁿ v = ηⁿ v` on the `η`-eigenspace of `Ã` on `(E*₁V)_new`. -/
theorem e1_mul_tildeA_pow_mulVec {η : ℂ} {v : X → ℂ} (hv : v ∈ Y.newEigenspace η) (n : ℕ) :
    (subconst (𝕜 := ℂ) G x 1 * Y.tildeA ^ n) *ᵥ v = η ^ n • v := by
  have h := aeval_mulVec_of_eigen_aux5D hv.2.2 (Polynomial.X ^ n)
  simp only [map_pow, Polynomial.aeval_X, Polynomial.eval_pow, Polynomial.eval_X] at h
  rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, hv.1]

include Q in
/-- The key step of Claim 2 in the proof of **Lemma 34.3 (iv)**: if every eigenvalue of `Ã` on
`(E*₁V)_new` is among `η₀, …, η_{ℓ-1}` and `m = ∏ᵢ (λ - ηᵢ)`, then
`E*₁ m(Ã) = (m(a₁)/k) J̃` (the notes' `m(Ã) - (f/k)J̃ = O`, `f = m(a₁)`). -/
theorem e1_mul_aeval_prod_eq {ℓ : ℕ} (η : Fin ℓ → ℂ)
    (hall : ∀ (μ : ℂ) (v : X → ℂ), v ∈ Y.newEigenspace μ → v ≠ 0 → ∃ i, η i = μ) :
    subconst (𝕜 := ℂ) G x 1 *
        Polynomial.aeval Y.tildeA (∏ i, (Polynomial.X - Polynomial.C (η i)))
      = ((∏ i, ((aval G x 1 : ℂ) - η i)) / (valency G x : ℂ)) • Y.tildeJ := by
  set m : Polynomial ℂ := ∏ i, (Polynomial.X - Polynomial.C (η i)) with hm
  set M := subconst (𝕜 := ℂ) G x 1 * Polynomial.aeval Y.tildeA m with hMdef
  obtain ⟨hJP, hEP, hAP⟩ := Q.Pm_facts_aux5D
  obtain ⟨-, hAJ, -⟩ := Q.tildeJA_aux5D
  have hk := Q.valency_ne_zero_aux5D
  have hev : ∀ μ v, v ∈ Y.newEigenspace μ → M *ᵥ v = m.eval μ • v := by
    intro μ v hv
    rw [hMdef, ← Matrix.mulVec_mulVec, aeval_mulVec_of_eigen_aux5D hv.2.2, Matrix.mulVec_smul,
      hv.1]
  have hMP : M * Pm_aux5D Y = 0 := by
    apply eq_zero_of_mulVec_eigenvectorBasis_aux5D (tildeA_isHermitian_aux5D Y)
    intro j
    have hw := Q.Pm_mulVec_eigenvectorBasis_mem j
    rw [← Matrix.mulVec_mulVec, hev _ _ hw]
    by_cases h0 : Pm_aux5D Y *ᵥ ⇑((tildeA_isHermitian_aux5D Y).eigenvectorBasis j) = 0
    · rw [h0, smul_zero]
    · obtain ⟨i, hi⟩ := hall _ _ hw h0
      rw [← hi, hm, Polynomial.eval_prod,
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp), zero_smul]
  have hMJ : M * Y.tildeJ = m.eval (aval G x 1 : ℂ) • Y.tildeJ := by
    rw [hMdef, Matrix.mul_assoc, aeval_mul_of_mul_eq_smul hAJ, Matrix.mul_smul,
      (DRGData.tildeJ_mul_e1star Y).2]
  have hAE : Y.tildeA * subconst (𝕜 := ℂ) G x 1 = subconst (𝕜 := ℂ) G x 1 * Y.tildeA :=
    (DRGData.tildeA_mul_e1star Y).1.trans (DRGData.tildeA_mul_e1star Y).2.symm
  have hME : M * subconst (𝕜 := ℂ) G x 1 = M := by
    rw [hMdef, Matrix.mul_assoc, aeval_mul_comm_of_mul_comm hAE m, ← Matrix.mul_assoc,
      subconst_mul_self]
  calc M = M * subconst (𝕜 := ℂ) G x 1 := hME.symm
    _ = M * ((valency G x : ℂ)⁻¹ • Y.tildeJ + Pm_aux5D Y) := by rw [← e1_eq_aux5D]
    _ = ((∏ i, ((aval G x 1 : ℂ) - η i)) / (valency G x : ℂ)) • Y.tildeJ := by
      rw [Matrix.mul_add, Matrix.mul_smul, hMJ, hMP, add_zero, smul_smul, hm,
        Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [div_eq_inv_mul]

include Q in
/-- `E*₁ p(Ã)` lies in the span of `J̃, E*₁, Ã, …, Ã^{ℓ-1}` for every polynomial `p`, when
the new eigenvalues of `Ã` are among `η₀, …, η_{ℓ-1}` (Claim 2 of **Lemma 34.3 (iv)**). -/
theorem e1_mul_aeval_mem_span {ℓ : ℕ} (η : Fin ℓ → ℂ)
    (hall : ∀ (μ : ℂ) (v : X → ℂ), v ∈ Y.newEigenspace μ → v ≠ 0 → ∃ i, η i = μ)
    (p : Polynomial ℂ) :
    subconst (𝕜 := ℂ) G x 1 * Polynomial.aeval Y.tildeA p
      ∈ Submodule.span ℂ (Set.range (e1TE1Fam Y ℓ)) := by
  set S := Submodule.span ℂ (Set.range (e1TE1Fam Y ℓ))
  set m : Polynomial ℂ := ∏ i, (Polynomial.X - Polynomial.C (η i)) with hm
  have hmon : m.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hdeg : m.degree = ℓ := by
    rw [hm, Polynomial.degree_prod]
    simp
  have hJ : Y.tildeJ ∈ S := Submodule.subset_span ⟨0, by simp [e1TE1Fam]⟩
  have hlow : ∀ r : Polynomial ℂ, r.degree < ℓ →
      subconst (𝕜 := ℂ) G x 1 * Polynomial.aeval Y.tildeA r ∈ S := by
    intro r hr
    by_cases hr0 : r = 0
    · rw [hr0, map_zero, Matrix.mul_zero]
      exact S.zero_mem
    have hr' : r.natDegree < ℓ := (Polynomial.natDegree_lt_iff_degree_lt hr0).2 hr
    rw [Polynomial.aeval_eq_sum_range' hr', Finset.mul_sum]
    refine S.sum_mem fun i hi => ?_
    rw [Matrix.mul_smul]
    refine S.smul_mem _ (Submodule.subset_span ⟨(⟨i, Finset.mem_range.1 hi⟩ : Fin ℓ).succ, ?_⟩)
    simp only [e1TE1Fam, Fin.cons_succ]
  have hdecomp := Polynomial.modByMonic_add_div p m
  rw [← hdecomp, map_add, Matrix.mul_add, map_mul, ← Matrix.mul_assoc, hm,
    Q.e1_mul_aeval_prod_eq η hall, ← hm, Matrix.smul_mul]
  refine S.add_mem (hlow _ ?_) (S.smul_mem _ ?_)
  · rw [← hdeg]
    exact Polynomial.degree_modByMonic_lt p hmon
  · obtain ⟨hJA, -, -⟩ := Q.tildeJA_aux5D
    rw [mul_aeval_of_mul_eq_smul hJA]
    exact S.smul_mem _ hJ

include Q in
/-- **Lemma 34.3 (iv)** (`tv-thin`), in terms of the eigenvalues of `Ã` on `(E*₁V)_new`.
Let `η₀, …, η_{ℓ-1}` be the distinct eigenvalues of `Ã : (E*₁V)_new → (E*₁V)_new` (each has a
nonzero eigenvector in `(E*₁V)_new = E*₁V ∩ ker J̃`, and every eigenvalue there is one of them).
Then `J̃, E*₁, Ã, …, Ã^{ℓ-1}` (`e1TE1Fam Y ℓ`) is a basis of `E*₁TE*₁`: it is linearly
independent (Claim 1) and spans `E*₁TE*₁` (Claim 2).

Differences with the notes: the notes' `ℓ` is the number of isomorphism classes of irreducible
`T`-modules of endpoint `1`; that form is `QPolyData.lemma34_3_iv`, deduced from this one.
The notes' third description of `ℓ` (the degree of the minimal polynomial of `Ã` on
`(E*₁V)_new`) is used in their proof only through `m = ∏ᵢ (λ - ηᵢ)`, which is what we use. -/
theorem lemma34_3_iv_of_eigenvalues {ℓ : ℕ} (η : Fin ℓ → ℂ) (hinj : Function.Injective η)
    (hex : ∀ i, ∃ v, v ∈ Y.newEigenspace (η i) ∧ v ≠ 0)
    (hall : ∀ (μ : ℂ) (v : X → ℂ), v ∈ Y.newEigenspace μ → v ≠ 0 → ∃ i, η i = μ) :
    LinearIndependent ℂ (e1TE1Fam Y ℓ) ∧
      Submodule.span ℂ (Set.range (e1TE1Fam Y ℓ)) = QPolyData.e1TE1 (G := G) (x := x) := by
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_succ] at hg
    simp only [e1TE1Fam, Fin.cons_zero, Fin.cons_succ] at hg
    have hc : (fun i : Fin ℓ => g i.succ) = 0 := by
      apply Matrix.eq_zero_of_mulVec_eq_zero (Matrix.det_vandermonde_ne_zero_iff.2 hinj)
      funext j
      obtain ⟨v, hv, hv0⟩ := hex j
      have h1 := congrArg (· *ᵥ v) hg
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec, Matrix.zero_mulVec,
        hv.2.1, smul_zero, zero_add, e1_mul_tildeA_pow_mulVec hv, smul_smul] at h1
      rw [← Finset.sum_smul] at h1
      have h2 := (smul_eq_zero.1 h1).resolve_right hv0
      simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
      rw [← h2]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hc' : ∀ i : Fin ℓ, g i.succ = 0 := fun i => congrFun hc i
    simp only [hc', zero_smul, Finset.sum_const_zero, add_zero] at hg
    have h0 : g 0 = 0 := (smul_eq_zero.1 hg).resolve_right Q.tildeJ_ne_zero
    intro i
    exact Fin.cases h0 hc' i
  · have hEE := subconst_mul_self (𝕜 := ℂ) G x 1
    have hEA := (DRGData.tildeA_mul_e1star Y).2
    have hEApow : ∀ n : ℕ, subconst (𝕜 := ℂ) G x 1 * Y.tildeA ^ (n + 1) = Y.tildeA ^ (n + 1) := by
      intro n
      rw [pow_succ', ← Matrix.mul_assoc, hEA]
    rw [Q.e1TE1_eq_firstSubconstSpan]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · exact Submodule.subset_span (Or.inr (by simp [e1TE1Fam]))
      · simp only [e1TE1Fam, Fin.cons_succ]
        rcases Nat.eq_zero_or_eq_succ_pred (i : ℕ) with h | h
        · rw [h, pow_zero, Matrix.mul_one]
          exact Submodule.subset_span (Or.inr (by simp))
        · rw [h, hEApow]
          exact Submodule.subset_span (Or.inl ⟨_, Set.mem_univ _, rfl⟩)
    · rw [DRGData.firstSubconstSpan, Submodule.span_le]
      rintro M (⟨n, -, rfl⟩ | hM)
      · have := Q.e1_mul_aeval_mem_span η hall (Polynomial.X ^ (n + 1))
        rwa [map_pow, Polynomial.aeval_X, hEApow] at this
      · rcases hM with rfl | rfl
        · exact Submodule.subset_span ⟨0, by simp [e1TE1Fam]⟩
        · have := Q.e1_mul_aeval_mem_span η hall 1
          rwa [map_one, Matrix.mul_one] at this

include Q in
/-- With the hypotheses of `lemma34_3_iv_of_eigenvalues`, `ℓ` is the number of distinct
eigenvalues of `Ã` on `(E*₁V)_new` (the notes' second description of `ℓ`). -/
theorem ncard_newEigenvalues_of_eigenvalues {ℓ : ℕ} (η : Fin ℓ → ℂ)
    (hinj : Function.Injective η)
    (hex : ∀ i, ∃ v, v ∈ Y.newEigenspace (η i) ∧ v ≠ 0)
    (hall : ∀ (μ : ℂ) (v : X → ℂ), v ∈ Y.newEigenspace μ → v ≠ 0 → ∃ i, η i = μ) :
    {μ : ℂ | Y.newEigenspace μ ≠ ⊥}.ncard = ℓ := by
  have hset : {μ : ℂ | Y.newEigenspace μ ≠ ⊥} = Set.range η := by
    ext μ
    simp only [Set.mem_ofPred_eq, Set.mem_range, Submodule.ne_bot_iff]
    constructor
    · rintro ⟨v, hv, hv0⟩
      exact hall μ v hv hv0
    · rintro ⟨i, rfl⟩
      exact hex i
  rw [hset, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

include Q in
/-- Every eigenvalue of `Ã` on `(E*₁V)_new` is the eigenvalue `η_i` of one of the cyclic modules
`Tvᵢ` in a complete system of representatives of the isomorphism classes of irreducible
`T`-modules with endpoint `1` (proof of **Lemma 34.3 (iv)**). -/
theorem eigenvalue_data_of_representatives {ℓ : ℕ} (W : Fin ℓ → Submodule ℂ (X → ℂ))
    (hirr : ∀ i, IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra (W i))
    (hend : ∀ i, IsEndpoint G x (W i) 1)
    (hdist : ∀ i j,
      IsModuleIso (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra (W i) (W j) → i = j)
    (hcomp : ∀ W' : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W' →
        IsEndpoint G x W' 1 →
          ∃ i, IsModuleIso (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W' (W i)) :
    ∃ η : Fin ℓ → ℂ, Function.Injective η ∧
      (∀ i, ∃ v, v ∈ Y.newEigenspace (η i) ∧ v ≠ 0 ∧ W i = cyclicModule G x v) ∧
      (∀ (μ : ℂ) (v : X → ℂ), v ∈ Y.newEigenspace μ → v ≠ 0 → ∃ i, η i = μ) := by
  choose v η hv0 _ _ hv1 hsum hJ hA hW using fun i => lemma34_3_ii (Y := Y) (hirr i) (hend i)
  refine ⟨η, fun i j hij => hdist i j ?_, fun i => ⟨v i, ⟨hv1 i, hJ i, hA i⟩, hv0 i, hW i⟩, ?_⟩
  · rw [hW i, hW j]
    exact (Q.lemma34_3_iii (hv0 i) (hv0 j) (hv1 i) (hv1 j) (hJ i) (hJ j) (hA i) (hA j)).2 hij
  · intro μ u hu hu0
    have horth := Q.sum_eq_zero_of_mem_newEigenspace hu
    obtain ⟨i, hi⟩ := hcomp _ (Q.cyclicModule_isIrreducible_of_eigen hu0 hu.1 hu.2.1 hu.2.2)
      (Q.isEndpoint_one_cyclicModule hu0 hu.1 horth hu.2.2)
    rw [hW i] at hi
    exact ⟨i, ((Q.lemma34_3_iii hu0 (hv0 i) hu.1 (hv1 i) hu.2.1 (hJ i) hu.2.2 (hA i)).1 hi).symm⟩

include Q in
/-- **Lemma 34.3 (iv)** (`tv-thin`).  Let `W₀, …, W_{ℓ-1}` be irreducible `T`-modules with
endpoint `1`, pairwise non-isomorphic, such that every irreducible `T`-module with endpoint `1`
is isomorphic to one of them (so `ℓ` is the number of isomorphism classes of irreducible
`T`-modules with endpoint `1`).  Then `J̃, E*₁, Ã, Ã², …, Ã^{ℓ-1}` (`e1TE1Fam Y ℓ`) is a basis
of `E*₁TE*₁`: it is linearly independent and spans `E*₁TE*₁`.

Differences with the notes: "the number of mutually nonisomorphic `T`-modules with endpoint `1`"
is made precise as a complete irredundant system of representatives `W` of the isomorphism
classes (`IsModuleIso`) of *irreducible* modules with endpoint `1`; such a system exists by
`QPolyData.exists_endpoint1_representatives`.  The list starts with `Ã⁰ = E*₁` written as
`E*₁Ã⁰`.  Thinness is not assumed (neither in the notes). -/
theorem lemma34_3_iv {ℓ : ℕ} (W : Fin ℓ → Submodule ℂ (X → ℂ))
    (hirr : ∀ i, IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra (W i))
    (hend : ∀ i, IsEndpoint G x (W i) 1)
    (hdist : ∀ i j,
      IsModuleIso (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra (W i) (W j) → i = j)
    (hcomp : ∀ W' : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W' →
        IsEndpoint G x W' 1 →
          ∃ i, IsModuleIso (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W' (W i)) :
    LinearIndependent ℂ (e1TE1Fam Y ℓ) ∧
      Submodule.span ℂ (Set.range (e1TE1Fam Y ℓ)) = QPolyData.e1TE1 (G := G) (x := x) := by
  obtain ⟨η, hinj, hex, hall⟩ :=
    Q.eigenvalue_data_of_representatives W hirr hend hdist hcomp
  exact Q.lemma34_3_iv_of_eigenvalues η hinj
    (fun i => let ⟨v, hv, hv0, _⟩ := hex i; ⟨v, hv, hv0⟩) hall

include Q in
/-- **Lemma 34.3 (iv)**, the three descriptions of `ℓ` and the dimension count: for a complete
irredundant system `W₀, …, W_{ℓ-1}` of representatives of the isomorphism classes of irreducible
`T`-modules with endpoint `1`, `ℓ` is also the number of distinct eigenvalues of `Ã` on
`(E*₁V)_new`, and `dim E*₁TE*₁ = ℓ + 1`.  (The notes' third description, the degree of the
minimal polynomial of `Ã` on `(E*₁V)_new`, is not formalized.) -/
theorem lemma34_3_iv_card {ℓ : ℕ} (W : Fin ℓ → Submodule ℂ (X → ℂ))
    (hirr : ∀ i, IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra (W i))
    (hend : ∀ i, IsEndpoint G x (W i) 1)
    (hdist : ∀ i j,
      IsModuleIso (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra (W i) (W j) → i = j)
    (hcomp : ∀ W' : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W' →
        IsEndpoint G x W' 1 →
          ∃ i, IsModuleIso (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W' (W i)) :
    {μ : ℂ | Y.newEigenspace μ ≠ ⊥}.ncard = ℓ ∧
      Module.finrank ℂ (QPolyData.e1TE1 (G := G) (x := x)) = ℓ + 1 := by
  obtain ⟨η, hinj, hex, hall⟩ :=
    Q.eigenvalue_data_of_representatives W hirr hend hdist hcomp
  have hex' : ∀ i, ∃ v, v ∈ Y.newEigenspace (η i) ∧ v ≠ 0 :=
    fun i => let ⟨v, hv, hv0, _⟩ := hex i; ⟨v, hv, hv0⟩
  obtain ⟨hli, hspan⟩ := Q.lemma34_3_iv_of_eigenvalues η hinj hex' hall
  refine ⟨Q.ncard_newEigenvalues_of_eigenvalues η hinj hex' hall, ?_⟩
  rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]

include Q in
/-- A complete irredundant system of representatives of the isomorphism classes of irreducible
`T`-modules with endpoint `1` exists (so the `ℓ` of **Lemma 34.3 (iv)** is well defined): take
one cyclic module `Tv` for each eigenvalue of `Ã` on `(E*₁V)_new` (Lemma 34.3 (ii), (iii)). -/
theorem exists_endpoint1_representatives :
    ∃ (ℓ : ℕ) (W : Fin ℓ → Submodule ℂ (X → ℂ)),
      (∀ i, IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra (W i)) ∧
      (∀ i, IsEndpoint G x (W i) 1) ∧
      (∀ i j,
        IsModuleIso (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra (W i) (W j) → i = j) ∧
      (∀ W' : Submodule ℂ (X → ℂ),
        IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W' →
          IsEndpoint G x W' 1 →
            ∃ i, IsModuleIso (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W' (W i)) := by
  set Λ : Set ℂ := {μ : ℂ | Y.newEigenspace μ ≠ ⊥}
  have hfin : Λ.Finite := by
    apply (Module.End.finite_hasEigenvalue (Matrix.toLin' Y.tildeA)).subset
    intro μ hμ
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hμ
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨?_, hv0⟩
    rw [Module.End.mem_genEigenspace_one, Matrix.toLin'_apply]
    exact hv.2.2
  set Λf := hfin.toFinset
  let e := Λf.equivFin
  set η : Fin Λf.card → ℂ := fun i => (e.symm i : ℂ)
  have hηmem : ∀ i, Y.newEigenspace (η i) ≠ ⊥ := fun i =>
    (hfin.mem_toFinset.1 (e.symm i).2)
  have hex : ∀ i, ∃ v, v ∈ Y.newEigenspace (η i) ∧ v ≠ 0 := fun i =>
    (Submodule.ne_bot_iff _).1 (hηmem i)
  choose v hv hv0 using hex
  refine ⟨Λf.card, fun i => cyclicModule G x (v i), fun i => ?_, fun i => ?_, ?_, ?_⟩
  · exact Q.cyclicModule_isIrreducible_of_eigen (hv0 i) (hv i).1 (hv i).2.1 (hv i).2.2
  · exact Q.isEndpoint_one_cyclicModule (hv0 i) (hv i).1
      (Q.sum_eq_zero_of_mem_newEigenspace (hv i)) (hv i).2.2
  · intro i j hij
    have h := (Q.lemma34_3_iii (hv0 i) (hv0 j) (hv i).1 (hv j).1 (hv i).2.1 (hv j).2.1
      (hv i).2.2 (hv j).2.2).1 hij
    exact e.symm.injective (Subtype.ext h)
  · intro W' hirr hend
    obtain ⟨u, μ, hu0, -, -, hu1, -, hJ, hA, rfl⟩ := lemma34_3_ii (Y := Y) hirr hend
    have hμ : μ ∈ Λf := hfin.mem_toFinset.2 ((Submodule.ne_bot_iff _).2 ⟨u, ⟨hu1, hJ, hA⟩, hu0⟩)
    refine ⟨e ⟨μ, hμ⟩, ?_⟩
    have hηe : η (e ⟨μ, hμ⟩) = μ := by simp [η]
    have hA' : Y.tildeA *ᵥ v (e ⟨μ, hμ⟩) = μ • v (e ⟨μ, hμ⟩) := by
      rw [(hv _).2.2, hηe]
    exact (Q.lemma34_3_iii hu0 (hv0 _) hu1 (hv _).1 hJ (hv _).2.1 hA hA').2 rfl

end QPolyData

/-! ## Theorem 27.1 (`p-and-q`) and Lemma 27.1 (iii) -/

namespace PAndQ

/-- Auxiliary for **Lemma 27.1 (iii)**: (cibi1) for `θ*ⱼ = t₀(1 + βuⱼ)` (`u₀ = 0`, `u₁ = 1`) is
`t₀β` times the same identity in the `uⱼ`. -/
theorem cibi_scale {t₀ β c b k θ u2 um ui : ℝ} (ht : t₀ ≠ 0) (hβ : β ≠ 0) (hum : um ≠ 0)
    (hui : ui ≠ 0) :
    c * (t₀ * (1 + β * u2) - t₀ * (1 + β * ui)
        - (t₀ * (1 + β) - t₀ * (1 + β * um)) ^ 2 / (t₀ - t₀ * (1 + β * ui)))
      + b * (t₀ * (1 + β * u2) - t₀ * (1 + β * um)
        - (t₀ * (1 + β) - t₀ * (1 + β * ui)) ^ 2 / (t₀ - t₀ * (1 + β * um)))
      - ((k - θ) * (t₀ * (1 + β) + t₀ * (1 + β * u2) - t₀ * (1 + β * um) - t₀ * (1 + β * ui))
        - (θ + 1) * (t₀ - t₀ * (1 + β * u2)))
      = t₀ * β * (c * (u2 - ui + (1 - um) ^ 2 / ui) + b * (u2 - um + (1 - ui) ^ 2 / um)
        - ((k - θ) * (1 + u2 - um - ui) + (θ + 1) * u2)) := by
  have e1 : t₀ - t₀ * (1 + β * ui) = -(t₀ * β * ui) := by ring
  have e2 : t₀ - t₀ * (1 + β * um) = -(t₀ * β * um) := by ring
  rw [e1, e2]
  field_simp
  ring

/-- Auxiliary for **Lemma 27.1 (iii)**: the rational identity behind (cibi1) for classical
parameters, with `B = [i-1/1]`, `P = q^{i-1} = 1 + (q-1)B`, `N = [D/1]`. -/
theorem cibi_core {q B N α σ P : ℝ} (hq : q ≠ 0) (hP : P ≠ 0) (hPdef : P = 1 + (q - 1) * B)
    (hB : B ≠ 0) (hB1 : 1 + q * B ≠ 0) :
    (1 + q * B) * (1 + α * B) * ((1 + q) / q - (1 + q * B) / P
        + (1 - B * q / P) ^ 2 / ((1 + q * B) / P))
      + (N - B) * (σ - α * B) * ((1 + q) / q - B * q / P
        + (1 - (1 + q * B) / P) ^ 2 / (B * q / P))
      - ((N * σ - ((N - 1) * (σ - α) / q - 1))
          * (1 + (1 + q) / q - B * q / P - (1 + q * B) / P)
        + (((N - 1) * (σ - α) / q - 1) + 1) * ((1 + q) / q)) = 0 := by
  field_simp
  subst hPdef
  ring

end PAndQ

/-- The left side of the notes' equation (cibi1) (**Theorem 27.1** (`p-and-q`)):
`cᵢ(θ*₂ - θ*ᵢ - (θ*₁-θ*_{i-1})²/(θ*₀-θ*ᵢ)) + b_{i-1}(θ*₂ - θ*_{i-1} - (θ*₁-θ*ᵢ)²/(θ*₀-θ*_{i-1}))`,
for sequences `c b θ* : ℕ → ℝ` (with Lean's `x/0 = 0`). -/
def cibiLHS (c b ts : ℕ → ℝ) (i : ℕ) : ℝ :=
  c i * (ts 2 - ts i - (ts 1 - ts (i - 1)) ^ 2 / (ts 0 - ts i))
    + b (i - 1) * (ts 2 - ts (i - 1) - (ts 1 - ts i) ^ 2 / (ts 0 - ts (i - 1)))

/-- The right side of (cibi1): `(k-θ)(θ*₁+θ*₂-θ*_{i-1}-θ*ᵢ) - (θ+1)(θ*₀-θ*₂)`. -/
def cibiRHS (k θ : ℝ) (ts : ℕ → ℝ) (i : ℕ) : ℝ :=
  (k - θ) * (ts 1 + ts 2 - ts (i - 1) - ts i) - (θ + 1) * (ts 0 - ts 2)

/-- The HS memo to **Theorem 27.1** (`p-and-q`): (cibi1) holds trivially for `i = 1` (given
`c₁ = 1`, `b₀ = k` and `θ*₀ ≠ θ*₁`; the second fraction is `0/0`, which the notes drop and Lean
reads as `0`). -/
theorem cibi_one {c b ts : ℕ → ℝ} {k θ : ℝ} (hc1 : c 1 = 1) (hb0 : b 0 = k)
    (h01 : ts 0 ≠ ts 1) : cibiLHS c b ts 1 = cibiRHS k θ ts 1 := by
  have h : ts 0 - ts 1 ≠ 0 := sub_ne_zero.2 h01
  simp only [cibiLHS, cibiRHS, Nat.sub_self, hc1, hb0, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, sub_zero]
  field_simp
  ring

/-- The HS memo to **Theorem 27.1**: for `i = 2`, (cibi1) is equivalent to
`b₁(θ*₂-θ*₁) + (θ+1)(θ*₀-θ*₁) = 0` (given `θ*₀ ≠ θ*₁` and `θ*₀ ≠ θ*₂`). -/
theorem cibi_two_iff {c b ts : ℕ → ℝ} {k θ : ℝ} (h01 : ts 0 ≠ ts 1) (h02 : ts 0 ≠ ts 2) :
    cibiLHS c b ts 2 = cibiRHS k θ ts 2 ↔
      b 1 * (ts 2 - ts 1) + (θ + 1) * (ts 0 - ts 1) = 0 := by
  have h1 : ts 0 - ts 1 ≠ 0 := sub_ne_zero.2 h01
  have h2 : ts 0 - ts 2 ≠ 0 := sub_ne_zero.2 h02
  have e : cibiLHS c b ts 2 - cibiRHS k θ ts 2
      = (ts 0 - ts 2) / (ts 0 - ts 1) * (b 1 * (ts 2 - ts 1) + (θ + 1) * (ts 0 - ts 1)) := by
    simp only [cibiLHS, cibiRHS, show (2 : ℕ) - 1 = 1 from rfl, sub_self, zero_pow two_ne_zero,
      zero_div, mul_zero, zero_add]
    field_simp
    ring
  rw [← sub_eq_zero, e, mul_eq_zero, div_eq_zero_iff]
  simp [h1, h2]

/-- The HS memo to **Theorem 27.1**: (cibi1) holds for `i = 2` in a distance-regular graph,
by the three-term recurrences `kθ*₁ = θθ*₀` (`i = 0`) and
`c₁θ*₀ + a₁θ*₁ + b₁θ*₂ = θθ*₁` (`i = 1`, `a₁ = k - b₁ - c₁`, `c₁ = 1`). -/
theorem cibi_two {c b ts : ℕ → ℝ} {k θ : ℝ} (hc1 : c 1 = 1)
    (h01 : ts 0 ≠ ts 1) (h02 : ts 0 ≠ ts 2)
    (hrec0 : k * ts 1 = θ * ts 0)
    (hrec1 : c 1 * ts 0 + (k - b 1 - c 1) * ts 1 + b 1 * ts 2 = θ * ts 1) :
    cibiLHS c b ts 2 = cibiRHS k θ ts 2 := by
  rw [cibi_two_iff h01 h02]
  rw [hc1] at hrec1
  linear_combination hrec1 - hrec0

/-- `[j/1] ≠ 0` for `j ≥ 1` when `q ≠ -1` (the notes take `q ∈ ℝ ∖ {0, -1}`). -/
theorem gaussBinom_ne_zero {q : ℝ} (hq1 : q ≠ -1) {j : ℕ} (hj : 1 ≤ j) : gaussBinom q j ≠ 0 := by
  by_cases hq : q = 1
  · subst hq
    simp only [gaussBinom, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast (by omega : j ≠ 0)
  · intro h
    have h2 := gaussBinom_mul_sub_one q j
    rw [h, zero_mul] at h2
    have h3 : q ^ j = 1 := by linarith
    rcases pow_eq_one_iff_cases.1 h3 with h4 | h4 | ⟨h4, -⟩
    · omega
    · exact hq h4
    · exact hq1 h4

/-- `ρ_j = 1 + (θ/k - 1)[j/1]q/q^j`, the closed form of Lemma 27.1 (ii) without `zpow`. -/
theorem classicalClosedForm_eq_div {q : ℝ} (hq : q ≠ 0) (θ k : ℝ) (j : ℕ) :
    classicalClosedForm q θ k j = 1 + (θ / k - 1) * (gaussBinom q j * q / q ^ j) := by
  rw [classicalClosedForm, zpow_one_sub_eq_mul q hq, _root_.zpow_neg, zpow_natCast]
  field_simp

/-- Under classical parameters `(q, α, σ)` (`q ≠ 0, -1`), with `θ = b₁/q - 1 ≠ k = b₀` and
`θ*ⱼ = θ*₀ ρⱼ` for the closed form `ρ` of **Lemma 27.1 (ii)**, the equation (cibi1) of
**Theorem 27.1** holds for every `i ≥ 2` (in particular for `3 ≤ i ≤ D`). -/
theorem classical_cibi {D : ℕ} {c b : ℕ → ℝ} {q α σ : ℝ}
    (hc : SchemeData.HasClassicalParameters (D := D) c b q α σ) (hq : q ≠ 0) (hq1 : q ≠ -1)
    (hk : b 0 ≠ 0) (hθk : b 1 / q - 1 ≠ b 0) {t₀ : ℝ} (ht : t₀ ≠ 0) {i : ℕ} (hi : 2 ≤ i) :
    cibiLHS c b (fun j => t₀ * classicalClosedForm q (b 1 / q - 1) (b 0) j) i
      = cibiRHS (b 0) (b 1 / q - 1)
          (fun j => t₀ * classicalClosedForm q (b 1 / q - 1) (b 0) j) i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj : 1 ≤ j := by omega
  set θ := b 1 / q - 1 with hθ
  set k := b 0 with hkdef
  set β := θ / k - 1 with hβ
  have hβ0 : β ≠ 0 := by
    rw [hβ]
    intro h
    apply hθk
    have : θ / k = 1 := by linarith
    exact (div_eq_one_iff_eq hk).1 this
  set B := gaussBinom q j with hB
  set P := q ^ j with hP
  have hB0 : B ≠ 0 := gaussBinom_ne_zero hq1 hj
  have eB : gaussBinom q (j + 1) = 1 + q * B := by
    rw [hB]; linarith [gaussBinom_mul_eq q j]
  have hB1 : 1 + q * B ≠ 0 := by
    have := gaussBinom_ne_zero hq1 (by omega : 1 ≤ j + 1)
    rwa [eB] at this
  have hP0 : P ≠ 0 := pow_ne_zero j hq
  have hPdef : P = 1 + (q - 1) * B := by rw [hP, hB, pow_eq_one_add]; ring
  -- the values of `ρ`
  have r0 : classicalClosedForm q θ k 0 = 1 := classicalClosedForm_zero q θ k
  have r1 : classicalClosedForm q θ k 1 = 1 + β := by
    rw [classicalClosedForm_one, hβ]; ring
  have r2 : classicalClosedForm q θ k 2 = 1 + β * ((1 + q) / q) := by
    rw [classicalClosedForm_eq_div hq, ← hβ]
    have : gaussBinom q 2 = 1 + q := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, gaussBinom_succ, gaussBinom_one, pow_one]
    rw [this]
    field_simp
  have rm : classicalClosedForm q θ k (j + 1 - 1) = 1 + β * (B * q / P) := by
    rw [Nat.add_sub_cancel, classicalClosedForm_eq_div hq, ← hβ]
  have ri : classicalClosedForm q θ k (j + 1) = 1 + β * ((1 + q * B) / P) := by
    rw [classicalClosedForm_eq_div hq, ← hβ, eB, pow_succ, ← hP]
    field_simp
  have hum : B * q / P ≠ 0 := div_ne_zero (mul_ne_zero hB0 hq) hP0
  have hui : (1 + q * B) / P ≠ 0 := div_ne_zero hB1 hP0
  rw [← sub_eq_zero]
  have hs := PAndQ.cibi_scale (c := c (j + 1)) (b := b (j + 1 - 1)) (k := k) (θ := θ)
    (u2 := (1 + q) / q) ht hβ0 hum hui
  simp only [cibiLHS, cibiRHS, r0, r1, r2, rm, ri, mul_one]
  rw [hs]
  apply mul_eq_zero_of_right
  have hci : c (j + 1) = (1 + q * B) * (1 + α * B) := by
    rw [hc.1, Nat.add_sub_cancel, eB, ← hB]
  have hbm : b (j + 1 - 1) = (gaussBinom q D - B) * (σ - α * B) := by
    rw [Nat.add_sub_cancel, hc.2, ← hB]
  have hb0 : k = gaussBinom q D * σ := by
    rw [hkdef, hc.2, gaussBinom_zero]; ring
  have hb1 : θ = (gaussBinom q D - 1) * (σ - α) / q - 1 := by
    rw [hθ, hc.2, gaussBinom_one]; ring
  rw [hci, hbm, hb0, hb1]
  exact PAndQ.cibi_core hq hP0 hPdef hB0 hB1

/-- Under classical parameters, `θ*₀ ≠ θ*ₕ` for `h ≥ 1` (the "in particular" of
**Lemma 27.1 (ii)**, and the first half of condition (iii) of **Theorem 27.1**). -/
theorem classical_thetaStar_ne {b : ℕ → ℝ} {q : ℝ}
    (hq : q ≠ 0) (hq1 : q ≠ -1) (hk : b 0 ≠ 0) (hθk : b 1 / q - 1 ≠ b 0) {t₀ : ℝ} (ht : t₀ ≠ 0)
    {h : ℕ} (hh : 1 ≤ h) :
    t₀ * classicalClosedForm q (b 1 / q - 1) (b 0) 0
      ≠ t₀ * classicalClosedForm q (b 1 / q - 1) (b 0) h := by
  rw [classicalClosedForm_zero, classicalClosedForm_eq_div hq]
  intro heq
  have hβ0 : (b 1 / q - 1) / b 0 - 1 ≠ 0 := by
    intro h0
    apply hθk
    have : (b 1 / q - 1) / b 0 = 1 := by linarith
    exact (div_eq_one_iff_eq hk).1 this
  have hu : gaussBinom q h * q / q ^ h ≠ 0 :=
    div_ne_zero (mul_ne_zero (gaussBinom_ne_zero hq1 hh) hq) (pow_ne_zero h hq)
  have : t₀ * (((b 1 / q - 1) / b 0 - 1) * (gaussBinom q h * q / q ^ h)) = 0 := by
    linear_combination -heq
  rcases mul_eq_zero.1 this with h1 | h1
  · exact ht h1
  · exact (mul_ne_zero hβ0 hu) h1

/-- Condition (ii) of **Theorem 27.1** (`p-and-q`) for a diameter `D`, valency `k`, eigenvalue
`θ`, intersection numbers `c, b` and dual eigenvalue sequence `θ*`: `θ*₀ ≠ θ*ₕ` for
`1 ≤ h ≤ D`, and (cibi1) for `3 ≤ i ≤ D`. -/
def PAndQCondII (D : ℕ) (c b : ℕ → ℝ) (k θ : ℝ) (ts : ℕ → ℝ) : Prop :=
  (∀ h, 1 ≤ h → h ≤ D → ts 0 ≠ ts h) ∧
    ∀ i, 3 ≤ i → i ≤ D → cibiLHS c b ts i = cibiRHS k θ ts i

/-- Condition (iii) of **Theorem 27.1**: `θ*₀ ≠ θ*ₕ` for `1 ≤ h ≤ D`, and (cibi1) for `i = 3`. -/
def PAndQCondIII (D : ℕ) (c b : ℕ → ℝ) (k θ : ℝ) (ts : ℕ → ℝ) : Prop :=
  (∀ h, 1 ≤ h → h ≤ D → ts 0 ≠ ts h) ∧ cibiLHS c b ts 3 = cibiRHS k θ ts 3

/-- **Theorem 27.1** (`p-and-q`), (ii) ⇒ (iii) (for `D ≥ 3`). -/
theorem pAndQ_ii_imp_iii {D : ℕ} (hD : 3 ≤ D) {c b : ℕ → ℝ} {k θ : ℝ} {ts : ℕ → ℝ}
    (h : PAndQCondII D c b k θ ts) : PAndQCondIII D c b k θ ts :=
  ⟨h.1, h.2 3 le_rfl hD⟩

/-- **Theorem 27.1** (`p-and-q`), part of (i) ⇒ (ii): if `Γ` is `Q`-polynomial with respect to
`E = E₁` (`QPolyData`, whose `|X|E₁ = Σₕ θ*ₕAₕ`), then `θ*₀ ≠ θ*ₕ` for all `h ≠ 0`.  The other
half of (i) ⇒ (ii), the equations (cibi1), and the implication (iii) ⇒ (i), are not formalized
(the notes cite the proof of Terwilliger, *A new inequality for distance-regular graphs*,
Discrete Math. 137 (1995), Theorem 2.1; see the module docstring). -/
theorem pAndQ_i_thetaStar_ne {X : Type*} [Fintype X] [DecidableEq X] {G : SimpleGraph X} {x : X}
    {D : ℕ} {Y : DRGData G x D} (Q : QPolyData Y) {h : Fin (D + 1)} (hh : h ≠ 0) :
    Y.thetaStar 0 ≠ Y.thetaStar h :=
  fun e => hh (Q.thetaStar_injective e).symm

/-- The left side of (cibi1) (**Theorem 27.1**) only depends on `θ*₀, …, θ*ᵢ`. -/
theorem cibiLHS_congr {c b ts ts' : ℕ → ℝ} {i : ℕ} (hi : 2 ≤ i)
    (h : ∀ j, j ≤ i → ts j = ts' j) : cibiLHS c b ts i = cibiLHS c b ts' i := by
  simp only [cibiLHS, h 0 (by omega), h 1 (by omega), h 2 hi, h (i - 1) (by omega), h i le_rfl]

/-- The right side of (cibi1) (**Theorem 27.1**) only depends on `θ*₀, …, θ*ᵢ`. -/
theorem cibiRHS_congr {k θ : ℝ} {ts ts' : ℕ → ℝ} {i : ℕ} (hi : 2 ≤ i)
    (h : ∀ j, j ≤ i → ts j = ts' j) : cibiRHS k θ ts i = cibiRHS k θ ts' i := by
  simp only [cibiRHS, h 0 (by omega), h 1 (by omega), h 2 hi, h (i - 1) (by omega), h i le_rfl]

/-- **Lemma 27.1 (iii)** (`classical-parameters`), restated: a distance-regular graph with
classical parameters `(D, q, α, σ)` satisfies condition (ii) — hence (iii) — of **Theorem 27.1**
for `θ = b₁/q - 1`.

The notes' (iii) says "`Γ` is `Q`-polynomial with respect to `E`", proved by checking condition
(iii) of Theorem 27.1 and invoking (iii) ⇒ (i) of that theorem, which is not formalized; what is
formalized is exactly the check, for every `3 ≤ i ≤ D` (not only `i = 3`).  Hypotheses: as in
`SchemeData.classical_parameters_q_polynomial`, `θ*` (`ts`) is a sequence with `θ*₀ ≠ 0`
satisfying the three-term recurrence `cᵢθ*_{i-1} + aᵢθ*ᵢ + bᵢθ*_{i+1} = θθ*ᵢ` (`aᵢ = k-cᵢ-bᵢ`,
`k = b₀`), as the dual eigenvalues of `E` do (Lemma 26.1); `q ≠ 0, -1` (Definition 27.1);
`b₀ ≠ 0` and `bᵢ ≠ 0` for `i < D`; and `θ ≠ k` (Lemma 27.1 (i),
`SchemeData.classical_parameters_eigenvalue`). -/
theorem lemma27_1_iii {D : ℕ} {c b : ℕ → ℝ} {q α σ : ℝ}
    (hc : SchemeData.HasClassicalParameters (D := D) c b q α σ) (hq : q ≠ 0) (hq1 : q ≠ -1)
    (hk : b 0 ≠ 0) (hb : ∀ i, i < D → b i ≠ 0) (hθk : b 1 / q - 1 ≠ b 0)
    {ts : ℕ → ℝ} (ht : ts 0 ≠ 0)
    (hrec : ∀ i, i ≤ D →
      c i * ts (i - 1) + (b 0 - c i - b i) * ts i + b i * ts (i + 1) = (b 1 / q - 1) * ts i) :
    PAndQCondII D c b (b 0) (b 1 / q - 1) ts := by
  set r : ℕ → ℝ := fun i => ts i / ts 0 with hr
  have hr0 : r 0 = 1 := div_self ht
  have hrecr : ∀ i, i ≤ D →
      c i * r (i - 1) + (b 0 - c i - b i) * r i + b i * r (i + 1) = (b 1 / q - 1) * r i := by
    intro i hi
    calc c i * r (i - 1) + (b 0 - c i - b i) * r i + b i * r (i + 1)
        = (c i * ts (i - 1) + (b 0 - c i - b i) * ts i + b i * ts (i + 1)) / ts 0 := by
          simp only [hr]; ring
      _ = ((b 1 / q - 1) * ts i) / ts 0 := by rw [hrec i hi]
      _ = (b 1 / q - 1) * r i := by simp only [hr]; ring
  have hcf := classical_parameters_closed_form hq hc hk hb hr0 hrecr
  have hts : ∀ j, j ≤ D → ts j = ts 0 * classicalClosedForm q (b 1 / q - 1) (b 0) j := by
    intro j hj
    rw [← hcf j hj, hr]
    field_simp
  refine ⟨fun h hh hhD => ?_, fun i hi hiD => ?_⟩
  · have := classical_thetaStar_ne hq hq1 hk hθk ht hh
    rwa [classicalClosedForm_zero, mul_one, ← hts h hhD] at this
  · have e := fun j (hj : j ≤ i) => hts j (le_trans hj hiD)
    rw [cibiLHS_congr (by omega) e, cibiRHS_congr (by omega) e]
    exact classical_cibi hc hq hq1 hk hθk ht (by omega)

end Terwilliger
