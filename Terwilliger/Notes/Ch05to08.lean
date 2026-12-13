/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.Notes.Ch01to04
import Terwilliger.Hamming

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
# Chapters 5–8: completions

* Definition 5.1: isomorphism of `T`-modules and multiplicity;
* Theorem 5.1 (ii): the exact relation `d + 2r = D` for `H(D,2)`;
* Theorem 6.1 (ii) and equations (6.1), (6.2) for `H(D,2)`;
* the spectrum of `H(D,2)` (eigenvalues `D - 2k`, `0 ≤ k ≤ D`) and the observation after
  Definition 6.2 that `H(D,2)` is `Q`-polynomial with respect to every vertex;
* Chapter 7, Notes 1 and 2: `S_N` acts vertex-transitively on `J(D,N)`, and
  `J(D,N) ≅ J(N-D,N)`;
* Theorem 7.1 with condition (S) over `ℂ`;
* Definition 6.2: restricted orderings and the `Q`-polynomial property with respect to a vertex;
* Definition 8.1: distance-transitivity;
* Lemma 8.1: consequences of property (G) at every vertex.

(Definition 6.1 (iii), (iv) — dual thin modules — are in `Terwilliger.Notes.Ch09to10`, next to
Corollary 9.1, since they use the spectral projections.)
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

open scoped Classical
open Matrix

noncomputable section

namespace Terwilliger

section ModuleIso

variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Definition 5.1** (`isomorphic-modules`), first part.  `T`-modules `W` and `W'` are
isomorphic when there is an isomorphism `σ : W → W'` of vector spaces with `aσ = σa` for all
`a ∈ T`.  The commutation is stated for every `w ∈ W` with `a w ∈ W` (which is every `w`,
`W` being a `T`-module); the notes apply the definition to irreducible modules, the Lean
definition makes sense for any pair of subspaces. -/
def IsModuleIso (T : Subalgebra 𝕜 (Matrix X X 𝕜)) (W W' : Submodule 𝕜 (X → 𝕜)) : Prop :=
  ∃ σ : W ≃ₗ[𝕜] W', ∀ a ∈ T, ∀ (w : W) (h : a *ᵥ (w : X → 𝕜) ∈ W),
    ((σ ⟨a *ᵥ (w : X → 𝕜), h⟩ : W') : X → 𝕜) = a *ᵥ ((σ w : W') : X → 𝕜)

/-- **Definition 5.1** (`isomorphic-modules`), second part.  Given a decomposition
`V = W₁ ⊕ ⋯ ⊕ W_ℓ` (here any finite family `U` of submodules), the multiplicity of `W` is
`|{j | W_j ≅ W}|`. -/
def moduleMultiplicity {ι : Type*} [Fintype ι] (T : Subalgebra 𝕜 (Matrix X X 𝕜))
    (U : ι → Submodule 𝕜 (X → 𝕜)) (W : Submodule 𝕜 (X → 𝕜)) : ℕ :=
  (Finset.univ.filter fun j => IsModuleIso T (U j) W).card

/-- Isomorphism of `T`-modules is reflexive. -/
theorem IsModuleIso.refl (T : Subalgebra 𝕜 (Matrix X X 𝕜)) (W : Submodule 𝕜 (X → 𝕜)) :
    IsModuleIso T W W :=
  ⟨LinearEquiv.refl 𝕜 W, fun _ _ _ _ => rfl⟩

/-- Isomorphism of `T`-modules is symmetric (for `T`-modules). -/
theorem IsModuleIso.symm {T : Subalgebra 𝕜 (Matrix X X 𝕜)} {W W' : Submodule 𝕜 (X → 𝕜)}
    (hW : IsStable T W) (h : IsModuleIso T W W') : IsModuleIso T W' W := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ.symm, fun a ha w' h' => ?_⟩
  have hmem : a *ᵥ ((σ.symm w' : W) : X → 𝕜) ∈ W := hW a ha _ (σ.symm w').2
  have h1 : σ ⟨a *ᵥ ((σ.symm w' : W) : X → 𝕜), hmem⟩ = ⟨a *ᵥ (w' : X → 𝕜), h'⟩ := by
    apply Subtype.ext
    show ((σ ⟨a *ᵥ ((σ.symm w' : W) : X → 𝕜), hmem⟩ : W') : X → 𝕜) = a *ᵥ (w' : X → 𝕜)
    rw [hσ a ha (σ.symm w') hmem, LinearEquiv.apply_symm_apply]
  rw [← h1, LinearEquiv.symm_apply_apply]

/-- Isomorphism of `T`-modules is transitive (for `T`-modules). -/
theorem IsModuleIso.trans {T : Subalgebra 𝕜 (Matrix X X 𝕜)} {W W' W'' : Submodule 𝕜 (X → 𝕜)}
    (hW : IsStable T W) (h : IsModuleIso T W W') (h' : IsModuleIso T W' W'') :
    IsModuleIso T W W'' := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨τ, hτ⟩ := h'
  refine ⟨σ.trans τ, fun a ha w hw => ?_⟩
  have hmem : a *ᵥ ((σ w : W') : X → 𝕜) ∈ W' := by
    rw [← hσ a ha w hw]
    exact (σ ⟨_, hw⟩).2
  have h1 : σ ⟨a *ᵥ (w : X → 𝕜), hw⟩ = ⟨a *ᵥ ((σ w : W') : X → 𝕜), hmem⟩ :=
    Subtype.ext (hσ a ha w hw)
  simp only [LinearEquiv.trans_apply]
  rw [h1, hτ a ha (σ w) hmem]

/-- An isomorphism of `T`-modules maps `E W` into `E W'` for every `E ∈ T` that is
idempotent (in particular every `Eᵢ*` and every primitive idempotent `Eᵢ`). -/
theorem IsModuleIso.matImage_ne_bot {T : Subalgebra 𝕜 (Matrix X X 𝕜)}
    {W W' : Submodule 𝕜 (X → 𝕜)} (hW : IsStable T W) (h : IsModuleIso T W W')
    {E : Matrix X X 𝕜} (hE : E ∈ T) (hEE : E * E = E) (hne : matImage E W ≠ ⊥) :
    matImage E W' ≠ ⊥ := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hne
  obtain ⟨t, ht, rfl⟩ := mem_matImage.1 hv
  have htW : E *ᵥ t ∈ W := hW E hE t ht
  rw [Submodule.ne_bot_iff]
  refine ⟨((σ ⟨E *ᵥ t, htW⟩ : W') : X → 𝕜), ?_, ?_⟩
  · refine mem_matImage.2 ⟨((σ ⟨E *ᵥ t, htW⟩ : W') : X → 𝕜), (σ _).2, ?_⟩
    have hEt : E *ᵥ (E *ᵥ t) = E *ᵥ t := by rw [mulVec_mulVec, hEE]
    have h2 := hσ E hE ⟨E *ᵥ t, htW⟩ (show E *ᵥ (E *ᵥ t) ∈ W by rw [hEt]; exact htW)
    rw [← h2]
    exact congrArg (fun u => ((σ u : W') : X → 𝕜)) (Subtype.ext hEt)
  · intro h0
    apply hv0
    have : σ ⟨E *ᵥ t, htW⟩ = 0 := Subtype.ext h0
    rw [LinearEquiv.map_eq_zero_iff] at this
    exact congrArg Subtype.val this

/-- Transport along an isomorphism of `T`-modules: if `E ∈ T` is idempotent, `M ∈ T`, and
`0 ≠ v ∈ E W` satisfies `M v = c v`, then some `0 ≠ v' ∈ E W'` satisfies `M v' = c v'`
(namely `v' = σ v`). -/
theorem IsModuleIso.transport {T : Subalgebra 𝕜 (Matrix X X 𝕜)} {W W' : Submodule 𝕜 (X → 𝕜)}
    (h : IsModuleIso T W W') (hW : IsStable T W) {E M : Matrix X X 𝕜} (hE : E ∈ T)
    (hEE : E * E = E) (hM : M ∈ T) {v : X → 𝕜} (hv : v ∈ matImage E W) (hv0 : v ≠ 0)
    {c : 𝕜} (hc : M *ᵥ v = c • v) :
    ∃ v' ∈ matImage E W', v' ≠ 0 ∧ M *ᵥ v' = c • v' := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨t, ht, rfl⟩ := mem_matImage.1 hv
  have hvW : E *ᵥ t ∈ W := hW E hE t ht
  have hEt : E *ᵥ (E *ᵥ t) = E *ᵥ t := by rw [mulVec_mulVec, hEE]
  refine ⟨((σ ⟨E *ᵥ t, hvW⟩ : W') : X → 𝕜), ?_, ?_, ?_⟩
  · refine mem_matImage.2 ⟨((σ ⟨E *ᵥ t, hvW⟩ : W') : X → 𝕜), (σ _).2, ?_⟩
    have h2 := hσ E hE ⟨E *ᵥ t, hvW⟩ (show E *ᵥ (E *ᵥ t) ∈ W by rw [hEt]; exact hvW)
    rw [← h2]
    exact congrArg (fun u => ((σ u : W') : X → 𝕜)) (Subtype.ext hEt)
  · intro h0
    apply hv0
    have h1 : σ ⟨E *ᵥ t, hvW⟩ = 0 := Subtype.ext h0
    rw [LinearEquiv.map_eq_zero_iff] at h1
    exact congrArg Subtype.val h1
  · have hMv : M *ᵥ (E *ᵥ t) ∈ W := hW M hM _ hvW
    have h3 := hσ M hM ⟨E *ᵥ t, hvW⟩ hMv
    rw [← h3]
    have e : (⟨M *ᵥ (E *ᵥ t), hMv⟩ : W) = c • (⟨E *ᵥ t, hvW⟩ : W) := Subtype.ext hc
    rw [e, map_smul, Submodule.coe_smul]

/-- Scalars by which an element of `T` acts on corresponding pieces of isomorphic
`T`-modules agree. -/
theorem IsModuleIso.scalar_eq {T : Subalgebra 𝕜 (Matrix X X 𝕜)} {W W' : Submodule 𝕜 (X → 𝕜)}
    (h : IsModuleIso T W W') (hW : IsStable T W) {E M : Matrix X X 𝕜} (hE : E ∈ T)
    (hEE : E * E = E) (hM : M ∈ T) (hne : matImage E W ≠ ⊥) {c c' : 𝕜}
    (hc : ∀ v ∈ matImage E W, M *ᵥ v = c • v) (hc' : ∀ v ∈ matImage E W', M *ᵥ v = c' • v) :
    c = c' := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hne
  obtain ⟨v', hv', hv'0, hMv'⟩ := h.transport hW hE hEE hM hv hv0 (hc v hv)
  have h2 : (c - c') • v' = 0 := by rw [sub_smul, ← hMv', ← hc' v' hv', sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hv'0)

end ModuleIso


/-! ## Theorem 5.1 (ii): `d + 2r = D` for `H(D,2)` -/

section Hamming

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A vector of `E*_j W` is fixed by `E*_j` and killed by every other `E*_i`. -/
theorem subconst_mulVec_of_mem_subconstImage {G : SimpleGraph X} {x : X}
    {W : Submodule ℂ (X → ℂ)} {j : ℕ} {v : X → ℂ}
    (hv : v ∈ subconstImage (𝕜 := ℂ) G x j W) (i : ℕ) :
    subconst (𝕜 := ℂ) G x i *ᵥ v = if i = j then v else 0 := by
  conv_lhs => rw [← subconst_mulVec_self hv]
  rw [Matrix.mulVec_mulVec, subconst_mul_subconst]
  split_ifs with h
  · subst h
    exact subconst_mulVec_self hv
  · exact Matrix.zero_mulVec _

/-- **Theorem 5.1** (`hd2-modules`), (ii), exact form: for `Γ = H(D,2)`, an irreducible
`T(x)`-module with endpoint `r` and diameter `d` satisfies `d + 2r = D`; in particular
`0 ≤ r ≤ D/2`.  (The library's `hd2_modules` gives `d = D - 2r` with truncated subtraction,
which says nothing when `2r > D`.)  The redundant stability hypothesis of `hd2_modules` is
dropped: it is part of `IsIrreducible`. -/
theorem hd2_modules_diam (D : ℕ) (x : Fin D → Bool) {W : Submodule ℂ ((Fin D → Bool) → ℂ)}
    (hW : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph D) x).toSubalgebra W)
    {r d : ℕ} (hend : IsEndpoint (hammingGraph D) x W r)
    (hdiam : IsDiameter (hammingGraph D) x W r d) :
    d + 2 * r = D := by
  have hstab := hW.1
  obtain ⟨hd, -⟩ := hd2_modules D x hstab hW hend hdiam
  by_contra hne
  have hlt : D < 2 * r := by omega
  have hd0 : d = 0 := by omega
  subst hd0
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hend.1
  have hwW : w ∈ W := mem_of_mem_subconstImage hstab hw
  have hlev := subconst_mulVec_of_mem_subconstImage hw
  have hAw : adj (𝕜 := ℂ) (hammingGraph D) *ᵥ w ∈ W :=
    hstab _ (adj_mem_subconstituentAlgebra _ x) w hwW
  have hup : subconst (𝕜 := ℂ) (hammingGraph D) x (r + 1)
      *ᵥ (adj (𝕜 := ℂ) (hammingGraph D) *ᵥ w) = 0 := by
    have hmem : subconst (𝕜 := ℂ) (hammingGraph D) x (r + 1)
        *ᵥ (adj (𝕜 := ℂ) (hammingGraph D) *ᵥ w)
        ∈ subconstImage (𝕜 := ℂ) (hammingGraph D) x (r + 1) W :=
      mem_matImage.2 ⟨_, hAw, rfl⟩
    have hbot : subconstImage (𝕜 := ℂ) (hammingGraph D) x (r + 1) W = ⊥ := by
      by_contra h
      have := (hdiam.2 _ h).2
      omega
    rw [hbot] at hmem
    exact (Submodule.mem_bot ℂ).1 hmem
  have hR : HD2.hdR D x *ᵥ w = 0 := by
    rw [HD2.hdR, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hlev i]
    split_ifs with h
    · subst h
      exact hup
    · rw [Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hL : HD2.hdL D x *ᵥ w = 0 := by
    rw [HD2.hdL, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hlev i]
    split_ifs with h
    · subst h
      have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
      have hmem : subconst (𝕜 := ℂ) (hammingGraph D) x (i - 1)
          *ᵥ (adj (𝕜 := ℂ) (hammingGraph D) *ᵥ w)
          ∈ subconstImage (𝕜 := ℂ) (hammingGraph D) x (i - 1) W :=
        mem_matImage.2 ⟨_, hAw, rfl⟩
      rw [hend.2 (i - 1) (by omega)] at hmem
      exact (Submodule.mem_bot ℂ).1 hmem
    · rw [Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hA := HD2.hdLR_sub_hdRL D x w
  rw [hR, hL, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero] at hA
  obtain ⟨u, hu⟩ : ∃ u, w u ≠ 0 := by
    by_contra h
    push_neg at h
    exact hw0 (funext h)
  have h1 := congrFun hA u
  rw [Pi.zero_apply, HD2.hdAst_mulVec] at h1
  have h2 : hammingDist x u = r := by
    have h3 := congrFun (hlev r) u
    rw [if_pos rfl, HD2.subconst_mulVec_apply, hammingGraph_dist] at h3
    by_contra hne'
    rw [if_neg hne', zero_mul] at h3
    exact hu h3.symm
  rw [h2] at h1
  have h4 : (D : ℂ) - 2 * (r : ℂ) ≠ 0 := by
    intro h5
    have h6 : (D : ℂ) = ((2 * r : ℕ) : ℂ) := by
      push_cast
      linear_combination h5
    have h7 : D = 2 * r := by exact_mod_cast h6
    omega
  exact h4 ((mul_eq_zero.1 h1.symm).resolve_right hu)

end Hamming


/-! ## Theorem 6.1 (ii): `EᵢA*Eⱼ = 0` for `|i - j| ≠ 1` in `H(D,2)` -/

section HammingDualTridiagonal

/-- An algebraic lemma behind equation (6.1): if `L R - R L = S`, `S L - L S = 2L` and
`S R - R S = -2R`, then with `A = R + L` we get `A²S - 2ASA + SA² - 4S = 0`. -/
theorem eq61_of_sl2 {B : Type*} [Ring B] [Algebra ℂ B] {R L S : B}
    (e1 : S * R - R * S + (2 : ℂ) • R = 0) (e2 : S * L - L * S - (2 : ℂ) • L = 0)
    (e3 : L * R - R * L - S = 0) :
    (R + L) * (R + L) * S - (2 : ℂ) • ((R + L) * S * (R + L)) + S * (R + L) * (R + L)
      - (4 : ℂ) • S = 0 := by
  have key : (R + L) * (R + L) * S - (2 : ℂ) • ((R + L) * S * (R + L))
      + S * (R + L) * (R + L) - (4 : ℂ) • S
      = (4 : ℂ) • (L * R - R * L - S)
        - (R + L) * ((S * R - R * S + (2 : ℂ) • R) + (S * L - L * S - (2 : ℂ) • L))
        + ((S * R - R * S + (2 : ℂ) • R) + (S * L - L * S - (2 : ℂ) • L)) * (R + L) := by
    simp only [two_smul, show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num, add_smul, one_smul]
    noncomm_ring
  rw [key, e1, e2, e3]
  simp

/-- An algebraic lemma behind equation (6.2): if `S L - L S = 2L` and `S R - R S = -2R`,
then with `A = R + L` we get `S²A - 2SAS + AS² - 4A = 0`. -/
theorem eq62_of_sl2 {B : Type*} [Ring B] [Algebra ℂ B] {R L S : B}
    (e1 : S * R - R * S + (2 : ℂ) • R = 0) (e2 : S * L - L * S - (2 : ℂ) • L = 0) :
    S * S * (R + L) - (2 : ℂ) • (S * (R + L) * S) + (R + L) * S * S
      - (4 : ℂ) • (R + L) = 0 := by
  have key : S * S * (R + L) - (2 : ℂ) • (S * (R + L) * S) + (R + L) * S * S
      - (4 : ℂ) • (R + L)
      = S * ((S * R - R * S + (2 : ℂ) • R) + (S * L - L * S - (2 : ℂ) • L))
        - ((S * R - R * S + (2 : ℂ) • R) + (S * L - L * S - (2 : ℂ) • L)) * S
        - (2 : ℂ) • (S * R - R * S + (2 : ℂ) • R) + (2 : ℂ) • (S * L - L * S - (2 : ℂ) • L) := by
    simp only [two_smul, show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num, add_smul, one_smul]
    noncomm_ring
  rw [key, e1, e2]
  simp

/-- The sandwich argument of Theorem 6.1 (ii): if `A²S - 2ASA + SA² - 4S = 0`,
`E A = θ E` and `A F = ψ F`, then `((θ - ψ)² - 4) E S F = 0`. -/
theorem sandwich_eq_zero_of_eq61 {B : Type*} [Ring B] [Algebra ℂ B] {A S E F : B} {θ ψ : ℂ}
    (h : A * A * S - (2 : ℂ) • (A * S * A) + S * A * A - (4 : ℂ) • S = 0)
    (hE : E * A = θ • E) (hF : A * F = ψ • F) (hne : (θ - ψ) ^ 2 ≠ 4) :
    E * S * F = 0 := by
  have hE' : ∀ Z, E * (A * Z) = θ • (E * Z) := fun Z => by
    rw [← mul_assoc, hE, smul_mul_assoc]
  have hF' : ∀ Z, Z * (A * F) = ψ • (Z * F) := fun Z => by
    rw [hF, mul_smul_comm]
  have h1 : E * (A * A * S) * F = (θ * θ) • (E * S * F) := by
    simp only [mul_assoc, hE', hF', smul_mul_assoc, mul_smul_comm, smul_smul]
  have h2 : E * (A * S * A) * F = (θ * ψ) • (E * S * F) := by
    simp only [mul_assoc, hE', hF', smul_mul_assoc, mul_smul_comm, smul_smul]
  have h3 : E * (S * A * A) * F = (ψ * ψ) • (E * S * F) := by
    simp only [mul_assoc, hE', hF', smul_mul_assoc, mul_smul_comm, smul_smul]
  have key : E * (A * A * S - (2 : ℂ) • (A * S * A) + S * A * A - (4 : ℂ) • S) * F
      = E * (A * A * S) * F - (2 : ℂ) • (E * (A * S * A) * F) + E * (S * A * A) * F
        - (4 : ℂ) • (E * S * F) := by
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [h, mul_zero, zero_mul, h1, h2, h3] at key
  have hc : ((θ - ψ) ^ 2 - 4) • (E * S * F) = 0 := by
    rw [key]
    module
  have hc0 : (θ - ψ) ^ 2 - 4 ≠ 0 := sub_ne_zero.2 hne
  rw [← one_smul ℂ (E * S * F), ← inv_mul_cancel₀ hc0, mul_smul, hc, smul_zero]

variable (D : ℕ) (x : Fin D → Bool)

/-- `A = R + L` in `H(D,2)` (matrix form of `HD2.adj_mulVec_eq`). -/
theorem hd_adj_eq_add :
    adj (𝕜 := ℂ) (hammingGraph D) = HD2.hdR D x + HD2.hdL D x :=
  Matrix.ext_iff_mulVec.2 fun f => by rw [Matrix.add_mulVec, HD2.adj_mulVec_eq D x f]

/-- `L R - R L = A*` in `H(D,2)` (matrix form of `HD2.hdLR_sub_hdRL`). -/
theorem hd_LR_sub_RL :
    HD2.hdL D x * HD2.hdR D x - HD2.hdR D x * HD2.hdL D x = HD2.hdAst D x :=
  Matrix.ext_iff_mulVec.2 fun f => by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, HD2.hdLR_sub_hdRL]

/-- `A* L - L A* = 2 L` in `H(D,2)` (matrix form of `HD2.hdAstL_sub`). -/
theorem hd_AstL_sub :
    HD2.hdAst D x * HD2.hdL D x - HD2.hdL D x * HD2.hdAst D x = (2 : ℂ) • HD2.hdL D x :=
  Matrix.ext_iff_mulVec.2 fun f => by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, HD2.hdAstL_sub,
      Matrix.smul_mulVec]

/-- `A* R - R A* = -2 R` in `H(D,2)` (matrix form of `HD2.hdAstR_sub`). -/
theorem hd_AstR_sub :
    HD2.hdAst D x * HD2.hdR D x - HD2.hdR D x * HD2.hdAst D x = -((2 : ℂ) • HD2.hdR D x) :=
  Matrix.ext_iff_mulVec.2 fun f => by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, HD2.hdAstR_sub,
      Matrix.neg_mulVec, Matrix.smul_mulVec]

/-- **Equation (6.1)** (in the proof of **Theorem 6.1** (`hd2-modules2`)):
`A²A* - 2AA*A + A*A² - 4A* = 0` for `H(D,2)`, where `A* = ∑ᵢ (D - 2i) Eᵢ*(x)` is
`HD2.hdAst D x`. -/
theorem hd_eq61 :
    adj (𝕜 := ℂ) (hammingGraph D) * adj (𝕜 := ℂ) (hammingGraph D) * HD2.hdAst D x
      - (2 : ℂ) • (adj (𝕜 := ℂ) (hammingGraph D) * HD2.hdAst D x *
          adj (𝕜 := ℂ) (hammingGraph D))
      + HD2.hdAst D x * adj (𝕜 := ℂ) (hammingGraph D) * adj (𝕜 := ℂ) (hammingGraph D)
      - (4 : ℂ) • HD2.hdAst D x = 0 := by
  have e1 : HD2.hdAst D x * HD2.hdR D x - HD2.hdR D x * HD2.hdAst D x
      + (2 : ℂ) • HD2.hdR D x = 0 := by
    rw [hd_AstR_sub]
    exact neg_add_cancel _
  have e2 : HD2.hdAst D x * HD2.hdL D x - HD2.hdL D x * HD2.hdAst D x
      - (2 : ℂ) • HD2.hdL D x = 0 := by
    rw [hd_AstL_sub, sub_self]
  have e3 : HD2.hdL D x * HD2.hdR D x - HD2.hdR D x * HD2.hdL D x - HD2.hdAst D x = 0 := by
    rw [hd_LR_sub_RL, sub_self]
  rw [hd_adj_eq_add D x]
  exact eq61_of_sl2 e1 e2 e3

/-- **Theorem 6.1** (`hd2-modules2`), equation (6.2): in `H(D,2)`,
`A*²A - 2A*AA* + AA*² = 4A`. -/
theorem hd_eq62 :
    HD2.hdAst D x * HD2.hdAst D x * adj (𝕜 := ℂ) (hammingGraph D)
      - (2 : ℂ) • (HD2.hdAst D x * adj (𝕜 := ℂ) (hammingGraph D) * HD2.hdAst D x)
      + adj (𝕜 := ℂ) (hammingGraph D) * HD2.hdAst D x * HD2.hdAst D x
      - (4 : ℂ) • adj (𝕜 := ℂ) (hammingGraph D) = 0 := by
  have e1 : HD2.hdAst D x * HD2.hdR D x - HD2.hdR D x * HD2.hdAst D x
      + (2 : ℂ) • HD2.hdR D x = 0 := by
    rw [hd_AstR_sub]
    exact neg_add_cancel _
  have e2 : HD2.hdAst D x * HD2.hdL D x - HD2.hdL D x * HD2.hdAst D x
      - (2 : ℂ) • HD2.hdL D x = 0 := by
    rw [hd_AstL_sub, sub_self]
  rw [hd_adj_eq_add D x]
  exact eq62_of_sl2 e1 e2

/-- **Theorem 6.1** (`hd2-modules2`) (ii), eigenvalue form: in `H(D,2)`, for any complex
numbers `θ, ψ` with `(θ - ψ)² ≠ 4` we have `E_θ A* E_ψ = 0`, where `E_θ` is the spectral
idempotent of `A` for `θ` (`spectralProj`, which is `0` when `θ` is not an eigenvalue). -/
theorem hd_spectralProj_dualAdj_spectralProj {θ ψ : ℂ} (hne : (θ - ψ) ^ 2 ≠ 4) :
    spectralProj (adj (𝕜 := ℂ) (hammingGraph D)) θ * HD2.hdAst D x *
      spectralProj (adj (𝕜 := ℂ) (hammingGraph D)) ψ = 0 := by
  have hA : star (adj (𝕜 := ℂ) (hammingGraph D)) = adj (𝕜 := ℂ) (hammingGraph D) :=
    star_adj _
  by_cases hθ : θ ∈ eigFinset (adj (𝕜 := ℂ) (hammingGraph D))
  · by_cases hψ : ψ ∈ eigFinset (adj (𝕜 := ℂ) (hammingGraph D))
    · refine sandwich_eq_zero_of_eq61 (hd_eq61 D x) ?_ (adj_mul_spectralProj hA hψ) hne
      show (Polynomial.aeval _) _ * _ = _
      rw [aeval_mul_comm]
      exact adj_mul_spectralProj hA hθ
    · rw [spectralProj_eq_zero hA hψ, Matrix.mul_zero]
  · rw [spectralProj_eq_zero hA hθ, Matrix.zero_mul, Matrix.zero_mul]

/-- **Theorem 6.1** (`hd2-modules2`) (ii).  Let `Γ = H(D,2)`, fix `x`, and let
`Eᵢ` be the spectral idempotent of `A` for `θᵢ = D - 2i`.  Then `EᵢA*Eⱼ = 0` whenever
`|i - j| ≠ 1`.

Differences: `Eᵢ` is `spectralProj A (D - 2i)`; that the `D - 2i` (`0 ≤ i ≤ D`) are exactly the
eigenvalues (the homework before Theorem 6.1) is not needed, since `spectralProj` vanishes at
non-eigenvalues, and the statement holds for all `i, j : ℕ`.  The proof is the notes' one,
via equation (6.1) (`hd_eq61`); part (i) of the theorem (the dual basis) is `hd2_modules2_dual_basis` in
`Terwilliger/Notes/Ch09to10.lean`. -/
theorem hd2_modules2 (i j : ℕ) (hij : i ≠ j + 1 ∧ j ≠ i + 1) :
    spectralProj (adj (𝕜 := ℂ) (hammingGraph D)) ((D : ℂ) - 2 * i) * HD2.hdAst D x *
      spectralProj (adj (𝕜 := ℂ) (hammingGraph D)) ((D : ℂ) - 2 * j) = 0 := by
  obtain ⟨hi1, hj1⟩ := hij
  refine hd_spectralProj_dualAdj_spectralProj D x ?_
  intro h
  have hz : ((((j : ℤ) - i) ^ 2 : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    push_cast
    linear_combination h / 4
  have hz' : ((j : ℤ) - i) ^ 2 = 1 := by exact_mod_cast hz
  have hfac : ((j : ℤ) - i - 1) * ((j : ℤ) - i + 1) = 0 := by
    linear_combination hz'
  rcases mul_eq_zero.1 hfac with h1 | h1 <;> omega

end HammingDualTridiagonal

/-! ## Definition 6.2: restricted orderings and the `Q`-polynomial property -/

section QPoly

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Definition 6.2** (`q-polynomial-graph`), (i): an ordering `E₀, E₁, …, E_R` of the
primitive idempotents of `Γ` is *restricted* if `E₀` corresponds to the maximal eigenvalue.
An ordering is recorded as an enumeration `θ : Fin (R + 1) → ℂ` of the distinct eigenvalues of
`A` (injective, with range the eigenvalue set `eigFinset A`); `E_i` is then
`spectralProj A (θ i)`.  The eigenvalues are real (`A` is Hermitian), so "maximal" is
expressed through real parts. -/
def IsRestrictedOrdering (G : SimpleGraph X) {R : ℕ} (θ : Fin (R + 1) → ℂ) : Prop :=
  Function.Injective θ ∧ Set.range θ = (eigFinset (adj (𝕜 := ℂ) G) : Set ℂ) ∧
    ∀ i, (θ i).re ≤ (θ 0).re

/-- **Definition 6.2** (`q-polynomial-graph`), (ii): `Γ` is `Q`-polynomial with respect to
`x` and the ordering `θ` if there is a matrix `A* = A*(x)` such that
(a) `E*_0 V, …, E*_D V` are the maximal eigenspaces of `A*` — i.e. `A* = ∑_{i ≤ D} θ*_i E*_i`
with `θ*_0, …, θ*_D` distinct, `D = D(x)` the eccentricity of `x` — and
(b) `E_i A* E_j = 0` whenever `|i - j| > 1`, `0 ≤ i, j ≤ R`. -/
def IsQPolynomialAt (G : SimpleGraph X) (x : X) {R : ℕ} (θ : Fin (R + 1) → ℂ) : Prop :=
  IsRestrictedOrdering G θ ∧
  ∃ Ast : Matrix X X ℂ, ∃ θs : ℕ → ℂ,
    Set.InjOn θs (Finset.range (Finset.univ.sup fun y => G.dist x y + 1) : Set ℕ) ∧
    Ast = ∑ i ∈ Finset.range (Finset.univ.sup fun y => G.dist x y + 1),
      θs i • subconst (𝕜 := ℂ) G x i ∧
    ∀ i j : Fin (R + 1), (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i →
      spectralProj (adj (𝕜 := ℂ) G) (θ i) * Ast * spectralProj (adj (𝕜 := ℂ) G) (θ j) = 0

end QPoly

/-! ## The observation after Definition 6.2: `H(D,2)` is `Q`-polynomial -/

section HammingQPoly

open HD2

variable {D : ℕ}

/-- The sign `(-1)^b` of a coordinate `b : Bool`, as a complex number. -/
def hdSign (b : Bool) : ℂ := if b then -1 else 1

/-- Helper for the spectrum of `H(D,2)`: `(-1)^{¬b} = -(-1)^b`. -/
theorem hdSign_not (b : Bool) : hdSign (!b) = -hdSign b := by
  cases b <;> simp [hdSign]

/-- The character `χ_S(u) = ∏_{i ∈ S} (-1)^{u_i}` of `(ℤ/2)^D`, written on `H(D,2)`. -/
def hdChar (S : Finset (Fin D)) (u : Fin D → Bool) : ℂ := ∏ i ∈ S, hdSign (u i)

/-- Helper for the spectrum of `H(D,2)`: flipping coordinate `k` multiplies `χ_S` by
`-1` if `k ∈ S` and by `1` otherwise. -/
theorem hdChar_flipAt (S : Finset (Fin D)) (u : Fin D → Bool) (k : Fin D) :
    hdChar S (flipAt u k) = (if k ∈ S then -1 else 1) * hdChar S u := by
  unfold hdChar
  by_cases hk : k ∈ S
  · rw [if_pos hk, ← Finset.mul_prod_erase S (fun i => hdSign (flipAt u k i)) hk,
      ← Finset.mul_prod_erase S (fun i => hdSign (u i)) hk]
    have h2 : ∏ i ∈ S.erase k, hdSign (flipAt u k i) = ∏ i ∈ S.erase k, hdSign (u i) :=
      Finset.prod_congr rfl fun i hi => by rw [flipAt_of_ne (Finset.ne_of_mem_erase hi)]
    simp only [flipAt_same, hdSign_not, h2]
    ring
  · rw [if_neg hk, one_mul]
    exact Finset.prod_congr rfl fun i hi => by
      rw [flipAt_of_ne (fun h : i = k => hk (h ▸ hi))]

/-- Helper for the spectrum of `H(D,2)`: `χ_S(0) = 1`. -/
theorem hdChar_false (S : Finset (Fin D)) : hdChar S (fun _ => false) = 1 := by
  simp [hdChar, hdSign]

/-- Helper for the spectrum of `H(D,2)`: `χ_S ≠ 0`. -/
theorem hdChar_ne_zero (S : Finset (Fin D)) : hdChar S ≠ 0 := by
  intro h
  have := congrFun h (fun _ => false)
  rw [hdChar_false] at this
  exact one_ne_zero this

/-- Helper for the spectrum of `H(D,2)`: `∑_k ±1 = D - 2|S|`. -/
theorem sum_sign_eq (S : Finset (Fin D)) :
    ∑ k : Fin D, (if k ∈ S then (-1 : ℂ) else 1) = (D : ℂ) - 2 * S.card := by
  have h : ∀ k : Fin D, (if k ∈ S then (-1 : ℂ) else 1) = 1 - 2 * (if k ∈ S then 1 else 0) := by
    intro k; split_ifs <;> norm_num
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole]
  simp

/-- The characters `χ_S` are eigenvectors of `A(H(D,2))` with eigenvalue `D - 2|S|`. -/
theorem hd_adj_mulVec_hdChar (S : Finset (Fin D)) :
    adj (𝕜 := ℂ) (hammingGraph D) *ᵥ hdChar S = ((D : ℂ) - 2 * S.card) • hdChar S := by
  funext u
  rw [HD2.adj_mulVec, Pi.smul_apply, smul_eq_mul]
  simp_rw [hdChar_flipAt]
  rw [← Finset.sum_mul, sum_sign_eq]

/-- The Fourier coefficient of `A v` at `χ_S` is `(D - 2|S|)` times that of `v`. -/
theorem hd_fourier_adj (S : Finset (Fin D)) (v : (Fin D → Bool) → ℂ) :
    ∑ u, hdChar S u * (adj (𝕜 := ℂ) (hammingGraph D) *ᵥ v) u
      = ((D : ℂ) - 2 * S.card) * ∑ u, hdChar S u * v u := by
  have hk : ∀ k : Fin D, ∑ u, hdChar S u * v (flipAt u k)
      = (if k ∈ S then -1 else 1) * ∑ u, hdChar S u * v u := by
    intro k
    have hinv : Function.Involutive (fun u : Fin D → Bool => flipAt u k) :=
      fun u => flipAt_involutive u k
    rw [← Equiv.sum_comp (Function.Involutive.toPerm _ hinv)
      (fun u => hdChar S u * v (flipAt u k)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Function.Involutive.coe_toPerm, flipAt_involutive, hdChar_flipAt]
    ring
  calc ∑ u, hdChar S u * (adj (𝕜 := ℂ) (hammingGraph D) *ᵥ v) u
      = ∑ u, ∑ k, hdChar S u * v (flipAt u k) := by
        simp only [HD2.adj_mulVec, Finset.mul_sum]
    _ = ∑ k, ∑ u, hdChar S u * v (flipAt u k) := Finset.sum_comm
    _ = ∑ k : Fin D, (if k ∈ S then -1 else 1) * ∑ u, hdChar S u * v u :=
        Finset.sum_congr rfl fun k _ => hk k
    _ = _ := by rw [← Finset.sum_mul, sum_sign_eq]

/-- Orthogonality of the characters, in the form used for Fourier inversion. -/
theorem hdChar_sum_mul (u w : Fin D → Bool) :
    ∑ S : Finset (Fin D), hdChar S u * hdChar S w = if u = w then (2 : ℂ) ^ D else 0 := by
  have h1 : ∀ S : Finset (Fin D), hdChar S u * hdChar S w
      = ∏ i ∈ S, (hdSign (u i) * hdSign (w i)) := by
    intro S; rw [hdChar, hdChar, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  split_ifs with huw
  · subst huw
    have : ∀ i : Fin D, 1 + hdSign (u i) * hdSign (u i) = 2 := by
      intro i; generalize u i = a; cases a <;> norm_num [hdSign]
    simp [this]
  · obtain ⟨i, hi⟩ : ∃ i, u i ≠ w i := by
      by_contra h; push_neg at h; exact huw (funext h)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    revert hi
    generalize u i = a
    generalize w i = b
    cases a <;> cases b <;> norm_num [hdSign]

/-- The spectrum of `H(D,2)` (homework after Theorem 4.1, used in the observation after
Definition 6.2): `θ` is an eigenvalue of `A` iff `θ = D - 2k` for some `0 ≤ k ≤ D`. -/
theorem hd_isEigenvalue_iff (μ : ℂ) :
    IsEigenvalue (adj (𝕜 := ℂ) (hammingGraph D)) μ ↔ ∃ k ≤ D, μ = (D : ℂ) - 2 * k := by
  constructor
  · rintro ⟨v, hv, hAv⟩
    by_contra hne
    push_neg at hne
    have hS : ∀ S : Finset (Fin D), ∑ u, hdChar S u * v u = 0 := by
      intro S
      have h1 := hd_fourier_adj S v
      rw [hAv] at h1
      have h2 : ∑ u, hdChar S u * (μ • v) u = μ * ∑ u, hdChar S u * v u := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
      rw [h2] at h1
      have hcard : S.card ≤ D := by simpa using S.card_le_univ
      have h3 : μ - ((D : ℂ) - 2 * S.card) ≠ 0 := sub_ne_zero.2 (hne S.card hcard)
      have h4 : (μ - ((D : ℂ) - 2 * S.card)) * ∑ u, hdChar S u * v u = 0 := by
        rw [sub_mul, h1, sub_self]
      exact (mul_eq_zero.1 h4).resolve_left h3
    apply hv
    funext u
    have key : ∑ S : Finset (Fin D), hdChar S u * ∑ w, hdChar S w * v w = (2 : ℂ) ^ D * v u := by
      calc ∑ S : Finset (Fin D), hdChar S u * ∑ w, hdChar S w * v w
          = ∑ S : Finset (Fin D), ∑ w, hdChar S u * hdChar S w * v w := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun w _ => by ring
        _ = ∑ w, (∑ S : Finset (Fin D), hdChar S u * hdChar S w) * v w := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun w _ => by rw [Finset.sum_mul]
        _ = ∑ w, (if u = w then (2 : ℂ) ^ D else 0) * v w := by
            simp_rw [hdChar_sum_mul]
        _ = (2 : ℂ) ^ D * v u := by
            simp [ite_mul]
    simp only [hS, mul_zero, Finset.sum_const_zero] at key
    exact (mul_eq_zero.1 key.symm).resolve_left (pow_ne_zero _ two_ne_zero)
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin D)))
      (n := k) (by simpa using hk)
    exact ⟨hdChar S, hdChar_ne_zero S, by rw [hd_adj_mulVec_hdChar, hS]⟩

/-- The natural ordering `θ_i = D - 2i` of the eigenvalues of `H(D,2)`. -/
def hdTheta (D : ℕ) (i : Fin (D + 1)) : ℂ := (D : ℂ) - 2 * (i : ℕ)

/-- Helper for the observation after **Definition 6.2**: the `θᵢ = D - 2i` are distinct. -/
theorem hdTheta_injective : Function.Injective (hdTheta D) := by
  intro i j h
  simp only [hdTheta, sub_right_inj, mul_eq_mul_left_iff, two_ne_zero, or_false,
    Nat.cast_inj] at h
  exact Fin.ext h

/-- The natural ordering `θ_i = D - 2i` is a restricted ordering of the eigenvalues of
`H(D,2)` in the sense of Definition 6.2 (i). -/
theorem hd_isRestrictedOrdering : IsRestrictedOrdering (hammingGraph D) (hdTheta D) := by
  refine ⟨hdTheta_injective, ?_, ?_⟩
  · ext μ
    simp only [Set.mem_range, Finset.mem_coe, ← isEigenvalue_iff_mem_eigFinset',
      hd_isEigenvalue_iff]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, Nat.lt_succ_iff.1 i.2, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩
  · intro i
    simp [hdTheta]

/-- Helper for the observation after **Definition 6.2**: in `H(D,2)` the eccentricity of
every vertex is `D` (`D(x) + 1 = D + 1`). -/
theorem hd_sup_dist (x : Fin D → Bool) :
    (Finset.univ.sup fun y => (hammingGraph D).dist x y + 1) = D + 1 := by
  apply le_antisymm
  · refine Finset.sup_le fun y _ => ?_
    rw [hammingGraph_dist]
    exact Nat.succ_le_succ (hammingDist_le_card x y)
  · refine Finset.le_sup_of_le (Finset.mem_univ fun i => !x i) ?_
    rw [hammingGraph_dist, Terwilliger.hammingDist]
    have : (Finset.univ.filter fun i => x i ≠ !x i) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => (bool_not_ne_self (x i)).symm
    rw [this, Finset.card_univ, Fintype.card_fin]

/-- **Observation after Definition 6.2** (`q-polynomial-graph`): `H(D,2)` is `Q`-polynomial
with respect to the natural ordering `θ_i = D - 2i` of its eigenvalues and every vertex `x`,
with `A* = ∑_i (D - 2i) E*_i` (the dual adjacency matrix of Chapter 5).  The tridiagonality
`E_i A* E_j = 0` for `|i - j| > 1` is Theorem 6.1 (ii) (`hd2_modules2`); the spectrum is
`hd_isEigenvalue_iff`. -/
theorem hd_isQPolynomialAt (x : Fin D → Bool) :
    IsQPolynomialAt (hammingGraph D) x (hdTheta D) := by
  refine ⟨hd_isRestrictedOrdering, HD2.hdAst D x, fun i => (D : ℂ) - 2 * (i : ℂ), ?_, ?_, ?_⟩
  · intro i _ j _ h
    simp only [sub_right_inj, mul_eq_mul_left_iff, two_ne_zero, or_false, Nat.cast_inj] at h
    exact h
  · rw [hd_sup_dist]; rfl
  · intro i j hij
    exact hd2_modules2 D x i j ⟨by omega, by omega⟩

end HammingQPoly

/-! ## Chapter 8: distance-transitivity and property (G) -/

section DistanceTransitive

variable {X : Type*}

/-- **Definition 8.1** (unlabelled): `Γ` is *distance-transitive* (two-point homogeneous)
with respect to a set `H ⊆ Aut(Γ)` if for all `x, x', y, y'` with `∂(x,y) = ∂(x',y')` there
is `g ∈ H` with `g x = x'` and `g y = y'`.  (The notes take `G ⊆ Aut(Γ)`; any subset is
allowed here.  Distances are Mathlib's `SimpleGraph.dist`, which is `0` between vertices in
different components.) -/
def IsDistanceTransitiveWrt (Γ : SimpleGraph X) (H : Set (Γ ≃g Γ)) : Prop :=
  ∀ x x' y y' : X, Γ.dist x y = Γ.dist x' y' → ∃ g ∈ H, g x = x' ∧ g y = y'

/-- **Definition 8.1**: distance-transitivity with respect to the full group `Aut(Γ)`. -/
def IsDistanceTransitive (Γ : SimpleGraph X) : Prop :=
  IsDistanceTransitiveWrt Γ Set.univ

/-- The automorphism of `Γ` given by an adjacency-preserving permutation. -/
def isoOfAdjIff {Γ : SimpleGraph X} (σ : X ≃ X) (h : ∀ u v, Γ.Adj u v ↔ Γ.Adj (σ u) (σ v)) :
    Γ ≃g Γ where
  toEquiv := σ
  map_rel_iff' := fun {a b} => (h a b).symm

/-- Helper for **Lemma 8.1** (`property-g`): `isoOfAdjIff σ` acts as `σ`. -/
theorem isoOfAdjIff_apply {Γ : SimpleGraph X} (σ : X ≃ X)
    (h : ∀ u v, Γ.Adj u v ↔ Γ.Adj (σ u) (σ v)) (u : X) : isoOfAdjIff σ h u = σ u := rfl

/-- Property (G) at `x` forces every vertex to be reachable from `x` (with Mathlib's
convention `∂(x, z) = 0` for unreachable `z`, the pair `y = x`, `z` would need an automorphism
fixing `x` and sending `x` to `z`). -/
theorem reachable_of_hasPropertyG {Γ : SimpleGraph X} {x : X} (h : HasPropertyG Γ x) (z : X) :
    Γ.Reachable x z := by
  by_contra hz
  obtain ⟨σ, -, hx, hxz, -⟩ := h x z (by rw [SimpleGraph.dist_self,
    SimpleGraph.dist_eq_zero_of_not_reachable hz])
  rw [hx] at hxz
  subst hxz
  exact hz (SimpleGraph.Reachable.refl _)

/-- **Lemma 8.1** (`property-g`), (ii): if property (G) holds at every vertex and `Γ` is vertex
transitive, then `Γ` is distance-transitive (with respect to `Aut(Γ)`). -/
theorem isDistanceTransitive_of_hasPropertyG {Γ : SimpleGraph X}
    (hG : ∀ x, HasPropertyG Γ x) (hvt : IsVertexTransitive Γ) : IsDistanceTransitive Γ := by
  intro x x' y y' hd
  obtain ⟨g₁, hg₁⟩ := hvt x x'
  have hd' : Γ.dist x' y' = Γ.dist x' (g₁ y) := by
    rw [← hd, ← hg₁, SimpleGraph.Iso.dist_eq]
  obtain ⟨σ, hσ, hσx, hσy, hσz⟩ := hG x' y' (g₁ y) hd'
  refine ⟨g₁.trans (isoOfAdjIff σ hσ), Set.mem_univ _, ?_, ?_⟩
  · rw [RelIso.trans_apply, isoOfAdjIff_apply, hg₁, hσx]
  · rw [RelIso.trans_apply, isoOfAdjIff_apply, hσz]

/-- **Lemma 8.1** (`property-g`), (i): if property (G) holds at every vertex, then either
(ia) `Γ` is vertex transitive, or (ib) `Γ` is bipartite with bipartition `X = S ∪ Sᶜ` (every
edge joins `S` and `Sᶜ`) such that two vertices lie in a common `Aut(Γ)`-orbit iff they lie
in the same part; i.e. `S` and `Sᶜ` are exactly the `Aut(Γ)`-orbits.

No connectivity hypothesis is needed: with Mathlib's distance convention property (G) at a
vertex already forces connectivity (`reachable_of_hasPropertyG`).  (With the convention
`∂ = ∞` between components the statement would be false, e.g. for `K₁ ⊔ K₂`.) -/
theorem hasPropertyG_dichotomy {Γ : SimpleGraph X} (hG : ∀ x, HasPropertyG Γ x) :
    IsVertexTransitive Γ ∨
      ∃ S : Set X, (∀ u v, Γ.Adj u v → (u ∈ S ↔ v ∉ S)) ∧
        ∀ y z, ((y ∈ S ↔ z ∈ S) ↔ ∃ σ : Γ ≃g Γ, σ y = z) := by
  -- the orbit relation
  let O : X → X → Prop := fun u v => ∃ σ : Γ ≃g Γ, σ u = v
  have Orefl : ∀ u, O u u := fun u => ⟨RelIso.refl _, rfl⟩
  have Osymm : ∀ u v, O u v → O v u := by
    rintro u v ⟨σ, hσ⟩
    exact ⟨σ.symm, by rw [← hσ, RelIso.symm_apply_apply]⟩
  have Otrans : ∀ u v w, O u v → O v w → O u w := by
    rintro u v w ⟨σ, hσ⟩ ⟨τ, hτ⟩
    exact ⟨σ.trans τ, by rw [RelIso.trans_apply, hσ, hτ]⟩
  -- two steps through a common neighbour stay in an orbit
  have htwo : ∀ y w z, Γ.Adj y w → Γ.Adj w z → O y z := by
    intro y w z hyw hwz
    have hd : Γ.dist w y = Γ.dist w z := by
      rw [SimpleGraph.dist_eq_one_iff_adj.2 hyw.symm, SimpleGraph.dist_eq_one_iff_adj.2 hwz]
    obtain ⟨σ, hσ, -, hσy, -⟩ := hG w y z hd
    exact ⟨isoOfAdjIff σ hσ, hσy⟩
  -- walks of even length stay in an orbit
  have hwalk : ∀ (u v : X) (p : Γ.Walk u v),
      (Even p.length → O u v) ∧ (¬ Even p.length → ∀ t, Γ.Adj t u → O t v) := by
    intro u v p
    induction p with
    | nil => exact ⟨fun _ => Orefl _, fun h => (h ⟨0, rfl⟩).elim⟩
    | @cons a b c hab q ih =>
      rw [SimpleGraph.Walk.length_cons]
      refine ⟨fun he => ih.2 (Nat.even_add_one.1 he) a hab,
        fun he t hta => ?_⟩
      have hq : Even q.length := by
        rw [Nat.even_add_one] at he
        exact not_not.1 he
      exact Otrans _ _ _ (htwo t a b hta hab) (ih.1 hq)
  have heven : ∀ u v (p : Γ.Walk u v), Even p.length → O u v := fun u v p => (hwalk u v p).1
  by_cases hvt : IsVertexTransitive Γ
  · exact Or.inl hvt
  right
  obtain ⟨a, -⟩ : ∃ a b : X, ¬ ∃ σ : Γ ≃g Γ, σ a = b := by
    by_contra h
    push_neg at h
    exact hvt h
  have hreach : ∀ z, Γ.Reachable a z := reachable_of_hasPropertyG (hG a)
  -- if every vertex is in the orbit of `a`, `Γ` is vertex transitive
  have hvt' : (∀ z, O a z) → False := fun h =>
    hvt fun u v => Otrans _ _ _ (Osymm _ _ (h u)) (h v)
  -- odd walks from `a` to `y` and to `z` give an even walk from `y` to `z`
  have hodd : ∀ y z (p : Γ.Walk a y) (q : Γ.Walk a z), ¬ Even p.length → ¬ Even q.length →
      O y z := by
    intro y z p q hp hq
    refine heven _ _ (p.reverse.append q) ?_
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, Nat.even_add]
    exact ⟨fun h => absurd h hp, fun h => absurd h hq⟩
  let S : Set X := {y | ∃ p : Γ.Walk a y, Even p.length}
  -- parity of walks from `a` is well defined
  have hpar : ∀ y (p : Γ.Walk a y), Even p.length ↔ y ∈ S := by
    intro y p
    refine ⟨fun h => ⟨p, h⟩, fun ⟨q, hq⟩ => ?_⟩
    by_contra hp
    apply hvt'
    intro z
    obtain ⟨r⟩ := hreach z
    by_cases hr : Even r.length
    · exact heven _ _ r hr
    · exact Otrans _ _ _ (heven _ _ q hq) (hodd y z p r hp hr)
  -- a vertex outside `S` is not in the orbit of `a`
  have hnot : ∀ z, z ∉ S → O a z → False := by
    intro z hz hO
    apply hvt'
    intro w
    obtain ⟨r⟩ := hreach w
    obtain ⟨q⟩ := hreach z
    by_cases hr : Even r.length
    · exact heven _ _ r hr
    · have hq : ¬ Even q.length := fun h => hz ((hpar z q).1 h)
      exact Otrans _ _ _ hO (hodd z w q r hq hr)
  refine ⟨S, fun u v huv => ?_, fun y z => ?_⟩
  · obtain ⟨p⟩ := hreach u
    have hu := hpar u p
    have hv := hpar v (p.concat huv)
    rw [SimpleGraph.Walk.length_concat, Nat.even_add_one] at hv
    rw [← hu, ← hv, not_not]
  · obtain ⟨p⟩ := hreach y
    obtain ⟨q⟩ := hreach z
    constructor
    · intro hyz
      refine heven _ _ (p.reverse.append q) ?_
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, Nat.even_add,
        hpar y p, hpar z q]
      exact hyz
    · intro hO
      by_cases hy : y ∈ S
      · have hOay : O a y := heven _ _ p ((hpar y p).2 hy)
        refine ⟨fun _ => ?_, fun _ => hy⟩
        by_contra hz
        exact hnot z hz (Otrans _ _ _ hOay hO)
      · refine ⟨fun h => absurd h hy, fun hz => ?_⟩
        have hOaz : O a z := heven _ _ q ((hpar z q).2 hz)
        exact (hnot y hy (Otrans _ _ _ hOaz (Osymm _ _ hO))).elim

end DistanceTransitive


/-! ## Theorem 7.1 with condition (S) over `ℂ` -/

section Theorem71

variable {X : Type*} [Fintype X] [DecidableEq X] {G : SimpleGraph X} {x : X}

/-- The complex matrices invariant under simultaneous relabelling of rows and columns by `σ`. -/
def invariantSubalgebra (σ : X ≃ X) : Subalgebra ℂ (Matrix X X ℂ) where
  carrier := {a | ∀ y z, a (σ y) (σ z) = a y z}
  mul_mem' := fun {a b} ha hb => by
    have ha' : ∀ y z, a (σ y) (σ z) = a y z := ha
    have hb' : ∀ y z, b (σ y) (σ z) = b y z := hb
    show ∀ y z, (a * b) (σ y) (σ z) = (a * b) y z
    intro y z
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun w _ => by rw [ha' y w, hb' w z]
  one_mem' := by
    show ∀ y z, (1 : Matrix X X ℂ) (σ y) (σ z) = (1 : Matrix X X ℂ) y z
    intro y z
    simp only [Matrix.one_apply, σ.apply_eq_iff_eq]
  add_mem' := fun {a b} ha hb => by
    have ha' : ∀ y z, a (σ y) (σ z) = a y z := ha
    have hb' : ∀ y z, b (σ y) (σ z) = b y z := hb
    show ∀ y z, (a + b) (σ y) (σ z) = (a + b) y z
    intro y z
    rw [Matrix.add_apply, Matrix.add_apply, ha', hb']
  zero_mem' := by
    show ∀ y z, (0 : Matrix X X ℂ) (σ y) (σ z) = (0 : Matrix X X ℂ) y z
    intro y z
    rfl
  algebraMap_mem' := fun c => by
    show ∀ y z, (algebraMap ℂ (Matrix X X ℂ) c) (σ y) (σ z) = (algebraMap ℂ (Matrix X X ℂ) c) y z
    intro y z
    simp only [Matrix.algebraMap_matrix_apply, σ.apply_eq_iff_eq]

/-- Helper for **Theorem 7.1** (`thin-condition`): membership in `invariantSubalgebra`. -/
theorem mem_invariantSubalgebra (σ : X ≃ X) (a : Matrix X X ℂ) :
    a ∈ invariantSubalgebra σ ↔ ∀ y z, a (σ y) (σ z) = a y z := Iff.rfl

/-- Every element of `T(x)` is invariant under an automorphism fixing `x` (the key step of
`(G) ⇒ (S)` in **Theorem 7.1**). -/
theorem subconstituentAlgebra_le_invariantSubalgebra {σ : X ≃ X}
    (haut : ∀ u v, G.Adj u v ↔ G.Adj (σ u) (σ v)) (hx : σ x = x) :
    (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra ≤ invariantSubalgebra σ := by
  apply subconstituentAlgebra_toSubalgebra_le_of
  · rw [mem_invariantSubalgebra]
    intro y z
    by_cases h : G.Adj y z
    · rw [adj_apply, adj_apply, if_pos h, if_pos ((haut y z).1 h)]
    · rw [adj_apply, adj_apply, if_neg h, if_neg (fun h' => h ((haut y z).2 h'))]
  · intro i
    rw [mem_invariantSubalgebra]
    intro y z
    have hd : G.dist x (σ y) = G.dist x y := by
      have := (isoOfAdjIff σ haut).dist_eq x y
      rwa [isoOfAdjIff_apply, isoOfAdjIff_apply, hx] at this
    rw [subconst_apply, subconst_apply, hd]
    simp only [σ.apply_eq_iff_eq]

/-- Condition **(S)** of **Theorem 7.1** (`thin-condition`) over `K = ℂ`, as in the notes:
`E*ᵢTE*ᵢ` consists of symmetric matrices (`aᵀ = a`, transpose without conjugation).

The library's `IsSymmetricSubconstituent` states (S) for the real algebra `T_ℝ(x)`; this is
the notes' complex version. -/
def IsSymmetricSubconstituentC (G : SimpleGraph X) (x : X) : Prop :=
  ∀ i : ℕ, ∀ a ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra,
    (subconst (𝕜 := ℂ) G x i * a * subconst (𝕜 := ℂ) G x i)ᵀ
      = subconst (𝕜 := ℂ) G x i * a * subconst (𝕜 := ℂ) G x i

/-- **Theorem 7.1** (`thin-condition`), `(G) ⇒ (S)` over `ℂ`. -/
theorem propertyG_implies_symmetricC (hG : HasPropertyG G x) : IsSymmetricSubconstituentC G x := by
  intro i a ha
  have hP : subconst (𝕜 := ℂ) G x i * a * subconst (𝕜 := ℂ) G x i ∈
      (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
    mul_mem (mul_mem (subconst_mem_subconstituentAlgebra G x i) ha)
      (subconst_mem_subconstituentAlgebra G x i)
  ext y z
  rw [Matrix.transpose_apply]
  by_cases hy : G.dist x y = i
  · by_cases hz : G.dist x z = i
    · obtain ⟨σ, haut, hx, hyz, hzy⟩ := hG y z (by rw [hy, hz])
      have := (mem_invariantSubalgebra σ _).1
        (subconstituentAlgebra_le_invariantSubalgebra haut hx hP) z y
      rw [hzy, hyz] at this
      exact this.symm
    · rw [mul_subconst_apply, subconst_mul_apply, mul_subconst_apply, subconst_mul_apply]
      simp [hy, hz]
  · rw [mul_subconst_apply, subconst_mul_apply, mul_subconst_apply, subconst_mul_apply]
    simp [hy]

/-- **Theorem 7.1** (`thin-condition`), `(S) ⇒ (C)` over `ℂ`, by the notes' argument
`ab = (ab)ᵀ = bᵀaᵀ = ba` (no decomposition into real and imaginary parts is needed). -/
theorem symmetricC_implies_commutative (hS : IsSymmetricSubconstituentC G x) :
    IsCommutativeSubconstituent G x := by
  intro i a ha b hb
  have hab : a * subconst (𝕜 := ℂ) G x i * b ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
    mul_mem (mul_mem ha (subconst_mem_subconstituentAlgebra G x i)) hb
  have h1 := hS i a ha
  have h2 := hS i b hb
  have h3 := hS i _ hab
  have hEE := subconst_mul_self (𝕜 := ℂ) G x i
  set E := subconst (𝕜 := ℂ) G x i with hE
  have key : (E * a * E) * (E * b * E) = E * (a * E * b) * E := by
    calc (E * a * E) * (E * b * E) = E * a * (E * E) * b * E := by
          simp only [Matrix.mul_assoc]
      _ = E * (a * E * b) * E := by
          rw [hEE]
          simp only [Matrix.mul_assoc]
  rw [key, ← h3, ← key, Matrix.transpose_mul, h1, h2]

/-- **Theorem 7.1** (`thin-condition`) over `K = ℂ`, as stated in the notes:
`(TH) ⇔ (C) ⇐ (S) ⇐ (G)`, with (S) the complex condition `IsSymmetricSubconstituentC`.

Differences: `(TH) ⇔ (C)` is the library's `thin_iff_commutative`; the library proves
`(G) ⇒ (S) ⇒ (C)` with (S) over `ℝ` (`property_g_implies_symmetric`,
`symmetric_implies_commutative`), here (S) is the notes' complex condition. -/
theorem thin_condition_complex :
    (IsThinAt G x ↔ IsCommutativeSubconstituent G x) ∧
    (IsSymmetricSubconstituentC G x → IsCommutativeSubconstituent G x) ∧
    (HasPropertyG G x → IsSymmetricSubconstituentC G x) :=
  ⟨thin_iff_commutative, symmetricC_implies_commutative, propertyG_implies_symmetricC⟩

end Theorem71

/-! ## Chapter 7: the Johnson graph, Notes 1 and 2 -/

section Johnson

/-- Helper for Chapter 7, **Note 2**: distinct `D`-subsets meet in fewer than `D` points. -/
theorem johnson_inter_card_lt {D N : ℕ} {S T : johnsonVerts D N} (h : S ≠ T) :
    (S.1 ∩ T.1).card < D := by
  have hle : (S.1 ∩ T.1).card ≤ D := (Finset.card_le_card Finset.inter_subset_left).trans_eq S.2
  refine lt_of_le_of_ne hle fun heq => h ?_
  have h1 : S.1 ∩ T.1 = S.1 :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [S.2, heq])
  have h2 : S.1 ∩ T.1 = T.1 :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [T.2, heq])
  exact Subtype.ext (h1.symm.trans h2)

/-- The permutation `σ ∈ S_N` acting on `J(D,N)`. -/
def johnsonPerm {D N : ℕ} (σ : Equiv.Perm (Fin N)) : johnsonGraph D N ≃g johnsonGraph D N where
  toFun S := ⟨S.1.map σ.toEmbedding, by rw [Finset.card_map, S.2]⟩
  invFun S := ⟨S.1.map σ.symm.toEmbedding, by rw [Finset.card_map, S.2]⟩
  left_inv S := Subtype.ext (by simp [Finset.map_map])
  right_inv S := Subtype.ext (by simp [Finset.map_map])
  map_rel_iff' {S T} := by
    show (johnsonGraph D N).Adj ⟨S.1.map σ.toEmbedding, by rw [Finset.card_map, S.2]⟩
      ⟨T.1.map σ.toEmbedding, by rw [Finset.card_map, T.2]⟩ ↔ (johnsonGraph D N).Adj S T
    rw [johnsonGraph_adj_iff, johnsonGraph_adj_iff]
    simp only [ne_eq, Subtype.ext_iff, Finset.map_inj, ← Finset.map_inter, Finset.card_map]

/-- **Note 1** (Chapter 7, after Example 7.1): the symmetric group `S_N` acts on `J(D,N)` by
automorphisms (`johnsonPerm`, an injective-on-`Ω` action), and this action is vertex
transitive: any `D`-subset can be moved to any other by a permutation of `Ω`. -/
theorem johnson_perm_transitive {D N : ℕ} (S T : johnsonVerts D N) :
    ∃ σ : Equiv.Perm (Fin N), johnsonPerm (D := D) σ S = T := by
  let e : {x // x ∈ S.1} ≃ {x // x ∈ T.1} := Finset.equivOfCardEq (S.2.trans T.2.symm)
  refine ⟨e.extendSubtype, Subtype.ext ?_⟩
  show S.1.map e.extendSubtype.toEmbedding = T.1
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map, S.2, T.2])
  intro y hy
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hy
  exact Equiv.extendSubtype_mem e z hz

/-- **Note 1**, as Definition 3.3: `J(D,N)` is vertex transitive. -/
theorem johnson_isVertexTransitive (D N : ℕ) : IsVertexTransitive (johnsonGraph D N) := by
  intro S T
  obtain ⟨σ, hσ⟩ := johnson_perm_transitive S T
  exact ⟨johnsonPerm σ, hσ⟩

/-- The complement map `S ↦ Ω \ S` from `D`-subsets to `(N - D)`-subsets. -/
def johnsonCompl {D N : ℕ} (S : johnsonVerts D N) : johnsonVerts (N - D) N :=
  ⟨S.1ᶜ, by rw [Finset.card_compl, S.2, Fintype.card_fin]⟩

/-- **Note 2** (Chapter 7): for `D ≤ N`, `J(D,N) ≅ J(N-D,N)` via `S ↦ Ω \ S`. -/
def johnsonComplIso {D N : ℕ} (hDN : D ≤ N) : johnsonGraph D N ≃g johnsonGraph (N - D) N where
  toFun := johnsonCompl
  invFun T := ⟨T.1ᶜ, by rw [Finset.card_compl, T.2, Fintype.card_fin]; omega⟩
  left_inv S := Subtype.ext (by simp [johnsonCompl])
  right_inv T := Subtype.ext (by simp [johnsonCompl])
  map_rel_iff' {S T} := by
    show (johnsonGraph (N - D) N).Adj (johnsonCompl S) (johnsonCompl T) ↔
      (johnsonGraph D N).Adj S T
    rw [johnsonGraph_adj_iff, johnsonGraph_adj_iff]
    have hne : johnsonCompl S ≠ johnsonCompl T ↔ S ≠ T := by
      simp [johnsonCompl, Subtype.ext_iff]
    rw [hne]
    refine and_congr_right fun hST => ?_
    have hlt := johnson_inter_card_lt hST
    have hu := Finset.card_union_add_card_inter S.1 T.1
    have huN : (S.1 ∪ T.1).card ≤ N := by
      simpa using Finset.card_le_univ (S.1 ∪ T.1)
    have hc : ((johnsonCompl S).1 ∩ (johnsonCompl T).1).card = N - (S.1 ∪ T.1).card := by
      simp only [johnsonCompl, ← Finset.compl_union, Finset.card_compl, Fintype.card_fin]
    rw [hc]
    rw [S.2, T.2] at hu
    omega

end Johnson

end Terwilliger
