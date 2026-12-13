/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.Notes.Endpoint1
import Terwilliger.LateChapters

/-!
# Lectures 11–13: distance-regularity at every vertex

This file formalizes the items of Lectures 11–13 that the library left out, and the
vector form of Lemma 16.1 (ii) on which they rest.

* **Theorem 13.1** (`distance-regular-x`): for a connected graph which is
  distance-regular with respect to every vertex, the intersection numbers and the
  eccentricity at `x` depend only on the valency of `x`
  (`intersectionNumbers_eq_of_valency_eq`).  Hence:
  - regular case: `intersectionNumbersIndependent_of_regular` (this is the hypothesis
    `hbi : IntersectionNumbersIndependent G` used throughout the library, which thereby
    becomes a theorem for every regular graph that is distance-regular at each vertex);
  - biregular case: `intersectionNumbers_eq_of_bipartite_biregular`;
  - the parenthetical claim "regular or biregular": `regular_or_biregular`;
  - without regularity the library's `IntersectionNumbersIndependent` is false:
    `intersectionNumbersIndependent_of_distanceRegular_false` (the path on three
    vertices).
* **Lemma 13.1** (`two-principal-modules`): `twoPrincipal_ia`, `twoPrincipal_ib`.
* **Lemma 11.1** (`principal-module`): `trivialModule_isIrreducible`,
  `trivialModule_isDiameter`, `principal_module_ii`, `perron_cyclic_eq_trivialModule`.
* **Lemma 11.2**: `bipartite_principal`.
* **Example 11.1**: the house graph (`houseGraph_isDistanceRegularAt`,
  `houseGraph_intersectionNumbers`).
* **Proposition 13.1** (`dim-diameter`): (ii) regular case `card_eigFinset_of_regular`,
  (iv) `ecc_adj`, (v) `aval_eq_zero_of_biregular`; part (i) is in
  `Terwilliger.Notes.Ch14to15`.
* **Lemma 16.1 (i)** for `i = 0` (`adj_mul_distMatrix_zero`); **Lemma 16.1 (ii)**, vector
  form `pᵢ(A)x̂ = c₁⋯cᵢ · Σ_{∂(x,y)=i} ŷ` (`aeval_drgPoly_mulVec`), and matrix form
  `Aᵢ = pᵢ(A)/(c₁⋯cᵢ)` (`distMatrix_eq_drgPoly`).

## The proof of Theorem 13.1

The notes compare the measures of the trivial modules `T(x)δ`, `T(y)δ` along an edge
(Lemma 13.1) and then use that the measure determines the parameters (Corollary 10.1).
We use the equivalent moment form: for `x ∼ y`, `(Aⁿ⁺¹)ₓₓ k_y = (Aⁿ⁺¹)_{yy} k_x`
(`adj_pow_succ_self`), whence `f(A)ₓₓ = f(A)ₓ'ₓ'` for every polynomial `f` as soon as
`k_x = k_{x'}` (`aeval_apply_eq_of_valency_eq`).  The polynomials `pᵢ` of the trivial
module satisfy `L(pᵢ²) = (c₁⋯cᵢ)²|Γᵢ(x)|` and `L(λpᵢ²) = (c₁⋯cᵢ)²|Γᵢ(x)|aᵢ` for the
functional `L(f) = f(A)ₓₓ`; by induction these identities recover `aᵢ` and
`xᵢ = b_{i-1}cᵢ`.  Finally `cᵢ = xᵢ/b_{i-1}` and `bᵢ = k_z - aᵢ - cᵢ`, where `k_z` is the
valency of a vertex of `Γᵢ(x)`; it depends only on the parity of `i` and on `k_x`
(`valency_eq_of_dist_eq`), which is the role of `k⁺`, `k⁻` in the notes.
-/

set_option linter.unusedSectionVars false

open scoped Classical
open Matrix

noncomputable section

namespace Terwilliger

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X}

/-! ## Preliminaries -/

theorem valency_eq_card_filter (G : SimpleGraph X) (z : X) :
    valency G z = (Finset.univ.filter fun u => G.Adj z u).card := by
  unfold valency
  congr 1
  ext u
  simp

theorem valency_ne_zero_of_adj {u v : X} (h : G.Adj u v) : (valency G u : ℂ) ≠ 0 := by
  rw [valency_eq_card_filter]
  exact_mod_cast (Finset.card_pos.2 ⟨v, by simpa using h⟩).ne'

theorem adj_pow_transpose (G : SimpleGraph X) (n : ℕ) :
    ((adj (𝕜 := ℂ) G) ^ n)ᵀ = (adj (𝕜 := ℂ) G) ^ n := by
  rw [Matrix.transpose_pow, adj_transpose]

theorem adj_pow_symm (G : SimpleGraph X) (n : ℕ) (u v : X) :
    ((adj (𝕜 := ℂ) G) ^ n) u v = ((adj (𝕜 := ℂ) G) ^ n) v u := by
  have h := congrFun (congrFun (adj_pow_transpose G n) v) u
  rw [Matrix.transpose_apply] at h
  exact h

theorem aeval_adj_transpose (G : SimpleGraph X) (f : Polynomial ℂ) :
    (Polynomial.aeval (adj (𝕜 := ℂ) G) f)ᵀ = Polynomial.aeval (adj (𝕜 := ℂ) G) f := by
  rw [Polynomial.aeval_eq_sum_range, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_smul, adj_pow_transpose]

theorem aeval_adj_symm (G : SimpleGraph X) (f : Polynomial ℂ) (u v : X) :
    (Polynomial.aeval (adj (𝕜 := ℂ) G) f) u v = (Polynomial.aeval (adj (𝕜 := ℂ) G) f) v u := by
  have h := congrFun (congrFun (aeval_adj_transpose G f) v) u
  rw [Matrix.transpose_apply] at h
  exact h

theorem mulVec_piSingle_one_apply {R : Type*} [CommSemiring R] (M : Matrix X X R) (i j : X) :
    (M *ᵥ Pi.single j 1) i = M i j := by
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem sphereSum_zero_eq (hG : G.Connected) (x : X) :
    sphereSum (𝕜 := ℂ) G x 0 = Pi.single x 1 := by
  funext z
  by_cases h : z = x
  · subst h
    simp [sphereSum_apply]
  · have h' : G.dist x z ≠ 0 := fun h0 => h ((hG.dist_eq_zero_iff).1 h0).symm
    simp [sphereSum_apply, h, h']

/-- The number `kᵢ(x) = |Γᵢ(x)|` of vertices at distance `i` from `x`. -/
def sphereCard (G : SimpleGraph X) (x : X) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun z => G.dist x z = i).card

theorem sphereCard_ne_zero_iff (x : X) (i : ℕ) :
    sphereCard G x i ≠ 0 ↔ ∃ z, G.dist x z = i := by
  rw [sphereCard, Ne, Finset.card_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty]
  simp [Finset.Nonempty]

theorem sphereSum_eq_zero_of_not_exists {x : X} {i : ℕ} (h : ¬ ∃ z, G.dist x z = i) :
    sphereSum (𝕜 := ℂ) G x i = 0 := by
  funext z
  have : G.dist x z ≠ i := fun hz => h ⟨z, hz⟩
  simp [sphereSum_apply, this]

theorem aval_eq_zero_of_not_exists {x : X} {i : ℕ} (h : ¬ ∃ z, G.dist x z = i) :
    aval G x i = 0 := by
  unfold aval sphereConst
  rw [dif_neg h]

theorem bval_eq_zero_of_not_exists {x : X} {i : ℕ} (h : ¬ ∃ z, G.dist x z = i) :
    bval G x i = 0 := by
  unfold bval sphereConst
  rw [dif_neg h]

theorem cval_eq_zero_of_not_exists {x : X} {i : ℕ} (h : ¬ ∃ z, G.dist x z = i) :
    cval G x i = 0 := by
  unfold cval sphereConst
  rw [dif_neg h]

theorem sphereSum_dot_self (G : SimpleGraph X) (x : X) (i : ℕ) :
    sphereSum (𝕜 := ℂ) G x i ⬝ᵥ sphereSum (𝕜 := ℂ) G x i = sphereCard G x i := by
  rw [dotProduct]
  rw [Finset.sum_congr rfl fun z _ => (show sphereSum (𝕜 := ℂ) G x i z
      * sphereSum (𝕜 := ℂ) G x i z = if G.dist x z = i then 1 else 0 by
        rw [sphereSum_apply]; split_ifs <;> simp)]
  rw [Finset.sum_boole, sphereCard]

/-- `⟨sᵢ, A sⱼ⟩ = kᵢ f` when every vertex of `Γᵢ(x)` has `f` neighbours in `Γⱼ(x)`. -/
theorem sphereSum_dot_adj_mulVec {x : X} {i j f : ℕ}
    (hf : ∀ z, G.dist x z = i →
      (Finset.univ.filter fun u => G.Adj z u ∧ G.dist x u = j).card = f) :
    sphereSum (𝕜 := ℂ) G x i ⬝ᵥ (adj (𝕜 := ℂ) G *ᵥ sphereSum (𝕜 := ℂ) G x j)
      = (sphereCard G x i : ℂ) * f := by
  rw [dotProduct]
  rw [Finset.sum_congr rfl fun z _ => (show sphereSum (𝕜 := ℂ) G x i z
      * (adj (𝕜 := ℂ) G *ᵥ sphereSum (𝕜 := ℂ) G x j) z
      = if G.dist x z = i then (f : ℂ) else 0 by
        rw [sphereSum_apply, adj_mulVec_sphereSum_apply]
        split_ifs with hz
        · rw [one_mul, hf z hz]
        · rw [zero_mul])]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, sphereCard]

theorem sphereSum_dot_adj_self {x : X} (hdr : IsDistanceRegularAt G x) (i : ℕ) :
    sphereSum (𝕜 := ℂ) G x i ⬝ᵥ (adj (𝕜 := ℂ) G *ᵥ sphereSum (𝕜 := ℂ) G x i)
      = (sphereCard G x i : ℂ) * aval G x i := by
  apply sphereSum_dot_adj_mulVec
  intro z hz
  rw [aval_eq_anum hdr hz, anum]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]

theorem sphereSum_dot_adj_succ {x : X} (hdr : IsDistanceRegularAt G x) (i : ℕ) :
    sphereSum (𝕜 := ℂ) G x i ⬝ᵥ (adj (𝕜 := ℂ) G *ᵥ sphereSum (𝕜 := ℂ) G x (i + 1))
      = (sphereCard G x i : ℂ) * bval G x i := by
  apply sphereSum_dot_adj_mulVec
  intro z hz
  rw [bval_eq_bnum hdr hz, bnum]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]

theorem sphereSum_succ_dot_adj {x : X} (hdr : IsDistanceRegularAt G x) (i : ℕ) :
    sphereSum (𝕜 := ℂ) G x (i + 1) ⬝ᵥ (adj (𝕜 := ℂ) G *ᵥ sphereSum (𝕜 := ℂ) G x i)
      = (sphereCard G x (i + 1) : ℂ) * cval G x (i + 1) := by
  apply sphereSum_dot_adj_mulVec
  intro z hz
  rw [cval_eq_cnum hdr hz, cnum]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_left_inj, and_comm]

/-- Counting the edges between `Γᵢ(x)` and `Γ_{i+1}(x)`: `k_{i+1}c_{i+1} = kᵢbᵢ`. -/
theorem sphereCard_mul_cval {x : X} (hdr : IsDistanceRegularAt G x) (i : ℕ) :
    (sphereCard G x (i + 1) : ℂ) * cval G x (i + 1) = (sphereCard G x i : ℂ) * bval G x i := by
  rw [← sphereSum_succ_dot_adj hdr, ← sphereSum_dot_adj_succ hdr, dotProduct_comm,
    adj_mulVec_dotProduct]

/-! ## The polynomials of the trivial module (Lemma 16.1 (ii)) -/

variable (G) in
/-- `aᵢ(x)` as a sequence of complex numbers. -/
def drgA (x : X) (j : ℕ) : ℂ := aval G x j

variable (G) in
/-- `xᵢ(T(x)x̂) = b_{i-1}(x)cᵢ(x)`. -/
def drgX (x : X) (j : ℕ) : ℂ := (bval G x (j - 1) : ℂ) * cval G x j

variable (G) in
/-- The polynomials `pᵢ` of the trivial `T(x)`-module (Lemma 9.1, Lemma 16.1 (ii)). -/
def drgPoly (x : X) (i : ℕ) : Polynomial ℂ := thinPoly (drgA G x) (drgX G x) i

variable (G) in
/-- `c₁c₂⋯cᵢ`. -/
def cprod (x : X) (i : ℕ) : ℂ := ∏ j ∈ Finset.range i, (cval G x (j + 1) : ℂ)

theorem drgPoly_succ_succ (x : X) (n : ℕ) :
    drgPoly G x (n + 2) = Polynomial.X * drgPoly G x (n + 1)
      - Polynomial.C (drgA G x (n + 1)) * drgPoly G x (n + 1)
      - Polynomial.C (drgX G x (n + 1)) * drgPoly G x n := rfl

theorem cprod_succ (x : X) (n : ℕ) : cprod G x (n + 1) = cprod G x n * cval G x (n + 1) := by
  simp only [cprod, Finset.prod_range_succ]

/-- `A s_{i+1} = bᵢsᵢ + a_{i+1}s_{i+1} + c_{i+2}s_{i+2}` for the sphere vectors `sᵢ`. -/
theorem adj_mulVec_sphereSum_succ {x : X} (hdr : IsDistanceRegularAt G x) (i : ℕ) :
    adj (𝕜 := ℂ) G *ᵥ sphereSum (𝕜 := ℂ) G x (i + 1)
      = (bval G x i : ℂ) • sphereSum (𝕜 := ℂ) G x i
        + (aval G x (i + 1) : ℂ) • sphereSum (𝕜 := ℂ) G x (i + 1)
        + (cval G x (i + 2) : ℂ) • sphereSum (𝕜 := ℂ) G x (i + 2) := by
  have h := adj_mulVec_sphereSum (𝕜 := ℂ) hdr (i := i + 1) (by omega)
  simp only [Nat.add_sub_cancel] at h
  exact h

/-- **Lemma 16.1 (ii)**, vector form: `pᵢ(A)x̂ = c₁c₂⋯cᵢ Σ_{∂(x,y)=i} ŷ`, for `Γ`
distance-regular with respect to `x` (no hypothesis on other vertices). -/
theorem aeval_drgPoly_mulVec (hG : G.Connected) {x : X} (hdr : IsDistanceRegularAt G x)
    (i : ℕ) :
    Polynomial.aeval (adj (𝕜 := ℂ) G) (drgPoly G x i) *ᵥ sphereSum (𝕜 := ℂ) G x 0
      = cprod G x i • sphereSum (𝕜 := ℂ) G x i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [drgPoly, thinPoly, cprod]
  | one =>
    have h0 : drgPoly G x 1 = Polynomial.X := by
      simp [drgPoly, thinPoly, drgA, aval_zero hG hdr]
    rw [h0, Polynomial.aeval_X, adj_mulVec_sphereSum_zero G hG x]
    have hc : cprod G x 1 = cval G x 1 := by simp [cprod]
    rw [hc]
    by_cases h1 : ∃ z, G.dist x z = 1
    · obtain ⟨z, hz⟩ := h1
      rw [cval_one hG hdr hz, Nat.cast_one, one_smul]
    · rw [sphereSum_eq_zero_of_not_exists h1, smul_zero]
  | more n ih0 ih1 =>
    rw [drgPoly_succ_succ]
    simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, ih0, ih1, Matrix.mulVec_smul,
      adj_mulVec_sphereSum_succ hdr n]
    simp only [show n + 2 = n + 1 + 1 from rfl, cprod_succ]
    simp only [drgA, drgX, Nat.add_sub_cancel]
    module

/-! ## The moments `L(f) = f(A)ₓₓ` -/

/-- `L(fg) = ⟨f(A)x̂, g(A)x̂⟩` (bilinear pairing; `A` is real symmetric). -/
theorem aeval_mul_apply_self (hG : G.Connected) (x : X) (f g : Polynomial ℂ) :
    (Polynomial.aeval (adj (𝕜 := ℂ) G) (f * g)) x x
      = (Polynomial.aeval (adj (𝕜 := ℂ) G) f *ᵥ sphereSum (𝕜 := ℂ) G x 0)
        ⬝ᵥ (Polynomial.aeval (adj (𝕜 := ℂ) G) g *ᵥ sphereSum (𝕜 := ℂ) G x 0) := by
  rw [sphereSum_zero_eq hG, map_mul, Matrix.mul_apply]
  simp only [dotProduct, mulVec_piSingle_one_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [aeval_adj_symm G f x z]

variable (G) in
/-- `νᵢ(x) = L(pᵢ²)`. -/
def drgNu (x : X) (i : ℕ) : ℂ :=
  (Polynomial.aeval (adj (𝕜 := ℂ) G) (drgPoly G x i * drgPoly G x i)) x x

variable (G) in
/-- `μᵢ(x) = L(λpᵢ²)`. -/
def drgMu (x : X) (i : ℕ) : ℂ :=
  (Polynomial.aeval (adj (𝕜 := ℂ) G) (Polynomial.X * drgPoly G x i * drgPoly G x i)) x x

theorem drgNu_eq (hG : G.Connected) {x : X} (hdr : IsDistanceRegularAt G x) (i : ℕ) :
    drgNu G x i = cprod G x i ^ 2 * sphereCard G x i := by
  rw [drgNu, aeval_mul_apply_self hG, aeval_drgPoly_mulVec hG hdr, smul_dotProduct,
    dotProduct_smul, sphereSum_dot_self, smul_eq_mul, smul_eq_mul]
  ring

theorem drgMu_eq (hG : G.Connected) {x : X} (hdr : IsDistanceRegularAt G x) (i : ℕ) :
    drgMu G x i = drgNu G x i * aval G x i := by
  rw [drgMu, aeval_mul_apply_self hG, map_mul, Polynomial.aeval_X, ← Matrix.mulVec_mulVec,
    aeval_drgPoly_mulVec hG hdr, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    adj_mulVec_dotProduct, sphereSum_dot_adj_self hdr, drgNu_eq hG hdr, smul_eq_mul,
    smul_eq_mul]
  ring

/-- `c₁⋯cᵢ ≠ 0` as long as `Γᵢ(x) ≠ ∅`. -/
theorem cprod_ne_zero (hG : G.Connected) {x : X} (hdr : IsDistanceRegularAt G x) {i : ℕ}
    (h : ∃ z, G.dist x z = i) : cprod G x i ≠ 0 := by
  obtain ⟨z, hz⟩ := h
  rw [cprod, Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_range] at hj
  obtain ⟨z', hz'⟩ := exists_dist_eq_of_le hG hz (show j + 1 ≤ i by omega)
  exact_mod_cast cval_ne_zero_of_dist hG hdr (by omega) hz'

theorem drgNu_ne_zero_iff (hG : G.Connected) {x : X} (hdr : IsDistanceRegularAt G x) (i : ℕ) :
    drgNu G x i ≠ 0 ↔ ∃ z, G.dist x z = i := by
  rw [drgNu_eq hG hdr]
  constructor
  · intro h
    by_contra hne
    apply h
    have h0 : sphereCard G x i = 0 := by
      by_contra h'
      exact hne ((sphereCard_ne_zero_iff x i).1 h')
    rw [h0]
    simp
  · intro h
    refine mul_ne_zero (pow_ne_zero _ (cprod_ne_zero hG hdr h)) ?_
    exact_mod_cast (sphereCard_ne_zero_iff x i).2 h

/-- `ν_{n+1} = x_{n+1}νₙ`. -/
theorem drgNu_succ (hG : G.Connected) {x : X} (hdr : IsDistanceRegularAt G x) (n : ℕ) :
    drgNu G x (n + 1) = drgX G x (n + 1) * drgNu G x n := by
  rw [drgNu_eq hG hdr, drgNu_eq hG hdr, cprod_succ, drgX, Nat.add_sub_cancel]
  have h := sphereCard_mul_cval hdr n
  linear_combination (cprod G x n ^ 2 * (cval G x (n + 1) : ℂ)) * h

/-! ## Moments along an edge (the substance of Lemma 13.1) -/

/-- If `Γ` is distance-regular with respect to `x`, then `(Aⁿ)_{zx}` depends only on
`∂(x,z)`. -/
theorem adj_pow_apply_eq_of_dist (hG : G.Connected) {x : X} (hdr : IsDistanceRegularAt G x)
    (n : ℕ) {z z' : X} (h : G.dist x z = G.dist x z') :
    ((adj (𝕜 := ℂ) G) ^ n) z x = ((adj (𝕜 := ℂ) G) ^ n) z' x := by
  induction n generalizing z z' with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    by_cases hz : z = x
    · subst hz
      have hz' : z' = z := by
        rw [SimpleGraph.dist_self] at h
        exact ((hG.dist_eq_zero_iff).1 h.symm).symm
      rw [hz']
    · have hz' : z' ≠ x := by
        intro hz'
        rw [hz', SimpleGraph.dist_self] at h
        exact hz ((hG.dist_eq_zero_iff).1 h).symm
      rw [if_neg hz, if_neg hz']
  | succ n ih =>
    obtain ⟨F, hF⟩ : ∃ F : ℕ → ℂ, ∀ u, ((adj (𝕜 := ℂ) G) ^ n) u x = F (G.dist x u) := by
      refine ⟨fun j => if hj : ∃ u, G.dist x u = j then
        ((adj (𝕜 := ℂ) G) ^ n) (Classical.choose hj) x else 0, fun u => ?_⟩
      have hj : ∃ u', G.dist x u' = G.dist x u := ⟨u, rfl⟩
      dsimp only
      rw [dif_pos hj]
      exact ih (Classical.choose_spec hj).symm
    have key : ∀ w, ((adj (𝕜 := ℂ) G) ^ (n + 1)) w x
        = ∑ j ∈ Finset.univ.image (G.dist x), F j * (anum G x w j : ℂ) := by
      intro w
      rw [pow_succ', Matrix.mul_apply,
        ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image (G.dist x))
          (g := G.dist x) (fun u _ => Finset.mem_image_of_mem _ (Finset.mem_univ u))]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc ∑ u ∈ Finset.univ.filter (fun u => G.dist x u = j),
            adj (𝕜 := ℂ) G w u * ((adj (𝕜 := ℂ) G) ^ n) u x
          = ∑ u ∈ Finset.univ.filter (fun u => G.dist x u = j),
              (if G.Adj w u then F j else 0) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [Finset.mem_filter] at hu
            rw [adj_apply, hF u, hu.2]
            split_ifs <;> simp
        _ = ∑ u ∈ (Finset.univ.filter (fun u => G.dist x u = j)).filter
              (fun u => G.Adj w u), F j := by
            rw [← Finset.sum_filter]
        _ = F j * (anum G x w j : ℂ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm, anum, Finset.filter_filter]
    rw [key z, key z']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hdr _ z z' rfl h.symm).2.1 j]

/-- `(Aⁿ⁺¹)ₓₓ = kₓ (Aⁿ)_{yx}` for a neighbour `y` of `x`. -/
theorem adj_pow_succ_self (hG : G.Connected) {x y : X} (hdr : IsDistanceRegularAt G x)
    (hxy : G.Adj x y) (n : ℕ) :
    ((adj (𝕜 := ℂ) G) ^ (n + 1)) x x = (valency G x : ℂ) * ((adj (𝕜 := ℂ) G) ^ n) y x := by
  rw [pow_succ', Matrix.mul_apply]
  have h : ∀ u, adj (𝕜 := ℂ) G x u * ((adj (𝕜 := ℂ) G) ^ n) u x
      = if G.Adj x u then ((adj (𝕜 := ℂ) G) ^ n) y x else 0 := by
    intro u
    rw [adj_apply]
    split_ifs with hu
    · rw [one_mul]
      exact adj_pow_apply_eq_of_dist hG hdr n
        (by rw [SimpleGraph.dist_eq_one_iff_adj.2 hu, SimpleGraph.dist_eq_one_iff_adj.2 hxy])
    · rw [zero_mul]
  rw [Finset.sum_congr rfl fun u _ => h u, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, valency_eq_card_filter]

/-- Moments along an edge: `(Aⁿ⁺¹)ₓₓ k_y = (Aⁿ⁺¹)_{yy} kₓ`. -/
theorem adj_pow_succ_self_mul_valency (hG : G.Connected) {x y : X}
    (hx : IsDistanceRegularAt G x) (hy : IsDistanceRegularAt G y) (hxy : G.Adj x y) (n : ℕ) :
    ((adj (𝕜 := ℂ) G) ^ (n + 1)) x x * valency G y
      = ((adj (𝕜 := ℂ) G) ^ (n + 1)) y y * valency G x := by
  rw [adj_pow_succ_self hG hx hxy, adj_pow_succ_self hG hy hxy.symm, adj_pow_symm G n y x]
  ring

/-- Moments along an edge, polynomial form: `(λf)(A)ₓₓ k_y = (λf)(A)_{yy} kₓ`. -/
theorem aeval_X_mul_apply_mul_valency (hG : G.Connected) {x y : X}
    (hx : IsDistanceRegularAt G x) (hy : IsDistanceRegularAt G y) (hxy : G.Adj x y)
    (f : Polynomial ℂ) :
    (Polynomial.aeval (adj (𝕜 := ℂ) G) (Polynomial.X * f)) x x * valency G y
      = (Polynomial.aeval (adj (𝕜 := ℂ) G) (Polynomial.X * f)) y y * valency G x := by
  rw [map_mul, Polynomial.aeval_X, Polynomial.aeval_eq_sum_range, Finset.mul_sum,
    Matrix.sum_apply, Matrix.sum_apply, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply, ← pow_succ', smul_eq_mul,
    smul_eq_mul, mul_assoc, mul_assoc, adj_pow_succ_self_mul_valency hG hx hy hxy i]

/-- The relation of the previous lemma propagates along walks. -/
theorem aeval_X_mul_apply_mul_valency' (hG : G.Connected) (hdr : IsDistanceRegular G)
    (x x' : X) (f : Polynomial ℂ) :
    (Polynomial.aeval (adj (𝕜 := ℂ) G) (Polynomial.X * f)) x x * valency G x'
      = (Polynomial.aeval (adj (𝕜 := ℂ) G) (Polynomial.X * f)) x' x' * valency G x := by
  obtain ⟨p⟩ := hG.preconnected x x'
  induction p with
  | nil => rfl
  | @cons u v w hadj p ih =>
    have hv := valency_ne_zero_of_adj hadj.symm
    have he := aeval_X_mul_apply_mul_valency hG (hdr u) (hdr v) hadj f
    apply mul_left_cancel₀ hv
    linear_combination (valency G w : ℂ) * he + (valency G u : ℂ) * ih

/-- Vertices of the same valency have the same moments: `f(A)ₓₓ = f(A)ₓ'ₓ'`. -/
theorem aeval_apply_eq_of_valency_eq (hG : G.Connected) (hdr : IsDistanceRegular G)
    {x x' : X} (hk : valency G x = valency G x') (f : Polynomial ℂ) :
    (Polynomial.aeval (adj (𝕜 := ℂ) G) f) x x = (Polynomial.aeval (adj (𝕜 := ℂ) G) f) x' x' := by
  by_cases hxx : x = x'
  · rw [hxx]
  have hk0 : (valency G x : ℂ) ≠ 0 := by
    obtain ⟨p⟩ := hG.preconnected x x'
    cases p with
    | nil => exact absurd rfl hxx
    | cons hadj _ => exact valency_ne_zero_of_adj hadj
  have hrel := aeval_X_mul_apply_mul_valency' hG hdr x x' (Polynomial.divX f)
  rw [← hk] at hrel
  have hM := mul_right_cancel₀ hk0 hrel
  conv_lhs => rw [← Polynomial.X_mul_divX_add f]
  conv_rhs => rw [← Polynomial.X_mul_divX_add f]
  simp only [map_add, Matrix.add_apply]
  rw [hM]
  simp [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]

/-! ## Valencies in a graph that is distance-regular at every vertex -/

/-- Two neighbours of a vertex have the same valency (`k = c₁ + a₁ + b₁`). -/
theorem valency_eq_of_adj_adj (hdr : IsDistanceRegular G) {u y y' : X} (hy : G.Adj u y)
    (hy' : G.Adj u y') : valency G y = valency G y' := by
  rw [← cval_add_aval_add_bval (hdr u) (SimpleGraph.dist_eq_one_iff_adj.2 hy),
    ← cval_add_aval_add_bval (hdr u) (SimpleGraph.dist_eq_one_iff_adj.2 hy')]

/-- Along a walk the valency alternates between `k(u)` and the valency of the
neighbours of `u`. -/
theorem valency_of_walk (hdr : IsDistanceRegular G) {u v : X} (p : G.Walk u v) :
    (Even p.length → valency G v = valency G u) ∧
      (Odd p.length → ∀ w, G.Adj u w → valency G v = valency G w) := by
  induction p with
  | nil => exact ⟨fun _ => rfl, fun h => absurd h (by simp)⟩
  | @cons a b c hab q ih =>
    rw [SimpleGraph.Walk.length_cons]
    refine ⟨fun he => ?_, fun ho w hw => ?_⟩
    · have hq : Odd q.length := by
        rcases Nat.even_or_odd q.length with h | h
        · exact absurd he (by rw [Nat.even_add_one]; exact not_not.2 h)
        · exact h
      exact ih.2 hq a hab.symm
    · have hq : Even q.length := by
        rcases Nat.even_or_odd q.length with h | h
        · exact h
        · exact absurd ho (by rw [Nat.odd_add_one]; exact not_not.2 h)
      rw [ih.1 hq]
      exact valency_eq_of_adj_adj hdr hab hw

/-- Vertices of equal valency have neighbours of equal valency. -/
theorem valency_adj_eq_of_valency_eq (hG : G.Connected) (hdr : IsDistanceRegular G)
    {x x' y y' : X} (hk : valency G x = valency G x') (hy : G.Adj x y) (hy' : G.Adj x' y') :
    valency G y = valency G y' := by
  obtain ⟨p⟩ := hG.preconnected x x'
  have hp := valency_of_walk hdr (p.concat hy')
  have hp' := valency_of_walk hdr p
  rw [SimpleGraph.Walk.length_concat] at hp
  rcases Nat.even_or_odd p.length with h | h
  · exact (hp.2 (Even.add_one h) y hy).symm
  · rw [hp.1 (Odd.add_one h), hk, hp'.2 h y hy]

/-- In a connected graph distance-regular at every vertex, the valency of a vertex at
distance `m` from `x` depends only on `m` and on `k(x)`. -/
theorem valency_eq_of_dist_eq (hG : G.Connected) (hdr : IsDistanceRegular G)
    {x x' z z' : X} (hk : valency G x = valency G x') {m : ℕ} (hz : G.dist x z = m)
    (hz' : G.dist x' z' = m) : valency G z = valency G z' := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x z
  obtain ⟨p', hp'⟩ := hG.exists_walk_length_eq_dist x' z'
  have h1 := valency_of_walk hdr p
  have h2 := valency_of_walk hdr p'
  rw [hp, hz] at h1
  rw [hp', hz'] at h2
  rcases Nat.even_or_odd m with h | h
  · rw [h1.1 h, h2.1 h, hk]
  · -- `m` odd: both walks start with an edge
    cases p with
    | nil => exact absurd h (by rw [← hz, SimpleGraph.dist_self]; exact Nat.not_odd_iff_even.2 ⟨0, rfl⟩)
    | cons hy q =>
      cases p' with
      | nil => exact absurd h (by rw [← hz', SimpleGraph.dist_self]; exact Nat.not_odd_iff_even.2 ⟨0, rfl⟩)
      | cons hy' q' =>
        rw [h1.2 h _ hy, h2.2 h _ hy']
        exact valency_adj_eq_of_valency_eq hG hdr hk hy hy'

/-! ## Theorem 13.1 -/

theorem drgA_eq_of (hG : G.Connected) (hdr : IsDistanceRegular G) {x x' : X} {i : ℕ}
    (hnu : drgNu G x i = drgNu G x' i) (hmu : drgMu G x i = drgMu G x' i) :
    drgA G x i = drgA G x' i := by
  by_cases hne : ∃ z, G.dist x z = i
  · have h1 : drgNu G x i ≠ 0 := (drgNu_ne_zero_iff hG (hdr x) i).2 hne
    have e1 := drgMu_eq hG (hdr x) i
    have e2 := drgMu_eq hG (hdr x') i
    rw [hmu, hnu] at e1
    rw [hnu] at h1
    exact mul_left_cancel₀ h1 (e1.symm.trans e2)
  · have hne' : ¬ ∃ z, G.dist x' z = i := by
      intro h
      apply hne
      rw [← drgNu_ne_zero_iff hG (hdr x) i, hnu]
      exact (drgNu_ne_zero_iff hG (hdr x') i).2 h
    simp only [drgA, aval_eq_zero_of_not_exists hne, aval_eq_zero_of_not_exists hne']

theorem drgX_succ_eq_of (hG : G.Connected) (hdr : IsDistanceRegular G) {x x' : X} {n : ℕ}
    (hnu0 : drgNu G x n = drgNu G x' n) (hnu : drgNu G x (n + 1) = drgNu G x' (n + 1)) :
    drgX G x (n + 1) = drgX G x' (n + 1) := by
  by_cases hne : ∃ z, G.dist x z = n
  · have h0 : drgNu G x n ≠ 0 := (drgNu_ne_zero_iff hG (hdr x) n).2 hne
    have e1 := drgNu_succ hG (hdr x) n
    have e2 := drgNu_succ hG (hdr x') n
    rw [hnu, hnu0] at e1
    rw [hnu0] at h0
    exact mul_right_cancel₀ h0 (e1.symm.trans e2)
  · have hne' : ¬ ∃ z, G.dist x' z = n := by
      intro h
      apply hne
      rw [← drgNu_ne_zero_iff hG (hdr x) n, hnu0]
      exact (drgNu_ne_zero_iff hG (hdr x') n).2 h
    have h1 : ¬ ∃ z, G.dist x z = n + 1 := fun ⟨z, hz⟩ =>
      hne (exists_dist_eq_of_le hG hz (by omega))
    have h1' : ¬ ∃ z, G.dist x' z = n + 1 := fun ⟨z, hz⟩ =>
      hne' (exists_dist_eq_of_le hG hz (by omega))
    simp only [drgX, cval_eq_zero_of_not_exists h1, cval_eq_zero_of_not_exists h1',
      Nat.cast_zero, mul_zero]

/-- **Theorem 13.1** (`distance-regular-x`), core statement.  Let `Γ` be connected and
distance-regular with respect to every vertex.  If `k(x) = k(x')`, then `x` and `x'` have
the same eccentricity (the same nonempty spheres) and the same intersection numbers.

In the regular case every pair of vertices qualifies; in the biregular case every pair
in the same colour class does (see the corollaries below).  The notes argue with the
measures of the trivial modules and Corollary 10.1; we use the moments `f(A)ₓₓ`
directly (equivalent, since `m(θ) = (E_θ)ₓₓ`). -/
theorem intersectionNumbers_eq_of_valency_eq (hG : G.Connected) (hdr : IsDistanceRegular G)
    {x x' : X} (hk : valency G x = valency G x') (j : ℕ) :
    ((∃ z, G.dist x z = j) ↔ ∃ z, G.dist x' z = j) ∧ bval G x j = bval G x' j ∧
      aval G x j = aval G x' j ∧ cval G x j = cval G x' j := by
  have hL : ∀ f, (Polynomial.aeval (adj (𝕜 := ℂ) G) f) x x
      = (Polynomial.aeval (adj (𝕜 := ℂ) G) f) x' x' :=
    aeval_apply_eq_of_valency_eq hG hdr hk
  -- the polynomials agree
  have hP : ∀ i, drgPoly G x i = drgPoly G x' i ∧ drgPoly G x (i + 1) = drgPoly G x' (i + 1) := by
    intro i
    induction i with
    | zero =>
      refine ⟨rfl, ?_⟩
      simp [drgPoly, thinPoly, drgA, aval_zero hG (hdr x), aval_zero hG (hdr x')]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hnu0 : drgNu G x n = drgNu G x' n := by rw [drgNu, drgNu, ih.1]; exact hL _
      have hnu : drgNu G x (n + 1) = drgNu G x' (n + 1) := by
        rw [drgNu, drgNu, ih.2]; exact hL _
      have hmu : drgMu G x (n + 1) = drgMu G x' (n + 1) := by
        rw [drgMu, drgMu, ih.2]; exact hL _
      have hA := drgA_eq_of hG hdr hnu hmu
      have hX := drgX_succ_eq_of hG hdr hnu0 hnu
      rw [drgPoly_succ_succ, drgPoly_succ_succ, ih.1, ih.2, hA, hX]
  have hnu : ∀ i, drgNu G x i = drgNu G x' i := fun i => by
    rw [drgNu, drgNu, (hP i).1]; exact hL _
  have hmu : ∀ i, drgMu G x i = drgMu G x' i := fun i => by
    rw [drgMu, drgMu, (hP i).1]; exact hL _
  have hsph : ∀ i, (∃ z, G.dist x z = i) ↔ ∃ z, G.dist x' z = i := fun i => by
    rw [← drgNu_ne_zero_iff hG (hdr x) i, ← drgNu_ne_zero_iff hG (hdr x') i, hnu i]
  have ha : ∀ i, aval G x i = aval G x' i := fun i => by
    have := drgA_eq_of hG hdr (hnu i) (hmu i)
    simp only [drgA] at this
    exact_mod_cast this
  -- `bᵢ` and `cᵢ` by induction
  have hbc : ∀ i, bval G x i = bval G x' i ∧ cval G x i = cval G x' i := by
    intro i
    induction i with
    | zero =>
      rw [bval_zero (hdr x), bval_zero (hdr x'), cval_zero, cval_zero]
      exact ⟨hk, rfl⟩
    | succ n ih =>
      by_cases hne : ∃ z, G.dist x z = n + 1
      · obtain ⟨z, hz⟩ := hne
        obtain ⟨z', hz'⟩ := (hsph (n + 1)).1 ⟨z, hz⟩
        have hX := drgX_succ_eq_of hG hdr (hnu n) (hnu (n + 1))
        simp only [drgX, Nat.add_sub_cancel] at hX
        have hb0 : (bval G x n : ℂ) ≠ 0 := by
          exact_mod_cast bval_ne_zero_of_dist hG (hdr x) hz
        have hc : cval G x (n + 1) = cval G x' (n + 1) := by
          rw [ih.1] at hX hb0
          exact_mod_cast mul_left_cancel₀ hb0 hX
        have hv := valency_eq_of_dist_eq hG hdr hk hz hz'
        have e1 := cval_add_aval_add_bval (hdr x) hz
        have e2 := cval_add_aval_add_bval (hdr x') hz'
        have ha1 := ha (n + 1)
        refine ⟨?_, hc⟩
        omega
      · have hne' : ¬ ∃ z, G.dist x' z = n + 1 := fun h => hne ((hsph _).2 h)
        rw [bval_eq_zero_of_not_exists hne, bval_eq_zero_of_not_exists hne',
          cval_eq_zero_of_not_exists hne, cval_eq_zero_of_not_exists hne']
        exact ⟨rfl, rfl⟩
  exact ⟨hsph j, (hbc j).1, ha j, (hbc j).2⟩

/-- **Theorem 13.1**, regular case.  A connected regular graph that is distance-regular
with respect to every vertex has intersection numbers independent of the vertex; in the
library's terms it satisfies `IntersectionNumbersIndependent`. -/
theorem intersectionNumbersIndependent_of_regular (hG : G.Connected)
    (hdr : IsDistanceRegular G) {k : ℕ} (hk : IsRegular G k) :
    IntersectionNumbersIndependent G := fun x x' j =>
  (intersectionNumbers_eq_of_valency_eq hG hdr ((hk x).trans (hk x').symm) j).2

/-- **Theorem 13.1**, regular case: the diameter `d(x)` is independent of `x`. -/
theorem exists_dist_iff_of_regular (hG : G.Connected) (hdr : IsDistanceRegular G) {k : ℕ}
    (hk : IsRegular G k) (x x' : X) (j : ℕ) :
    (∃ z, G.dist x z = j) ↔ ∃ z, G.dist x' z = j :=
  (intersectionNumbers_eq_of_valency_eq hG hdr ((hk x).trans (hk x').symm) j).1

/-- **Theorem 13.1**, biregular case.  If `Γ` is bipartite with colour classes `S`, `Sᶜ`
and the valency is constant on each class, then the eccentricity and the intersection
numbers are constant on each class. -/
theorem intersectionNumbers_eq_of_bipartite_biregular (hG : G.Connected)
    (hdr : IsDistanceRegular G) (S : Set X) {kp km : ℕ}
    (hp : ∀ u ∈ S, valency G u = kp) (hm : ∀ u ∉ S, valency G u = km) {x x' : X}
    (hxx : x ∈ S ↔ x' ∈ S) (j : ℕ) :
    ((∃ z, G.dist x z = j) ↔ ∃ z, G.dist x' z = j) ∧ bval G x j = bval G x' j ∧
      aval G x j = aval G x' j ∧ cval G x j = cval G x' j := by
  apply intersectionNumbers_eq_of_valency_eq hG hdr
  by_cases hx : x ∈ S
  · rw [hp x hx, hp x' (hxx.1 hx)]
  · rw [hm x hx, hm x' (fun h => hx (hxx.2 h))]

/-- **Theorem 13.1**, parenthetical claim: a connected graph which is distance-regular with
respect to every vertex is regular, or else its valency takes exactly two values and every
edge joins vertices of different valency (so `Γ` is bipartite biregular, the colour
classes being the two valency classes). -/
theorem regular_or_biregular (hG : G.Connected) (hdr : IsDistanceRegular G) :
    (∃ k, IsRegular G k) ∨
      ∃ k₁ k₂ : ℕ, k₁ ≠ k₂ ∧ (∀ u, valency G u = k₁ ∨ valency G u = k₂) ∧
        ∀ u v, G.Adj u v → valency G u ≠ valency G v := by
  by_cases hX : Nonempty X
  · obtain ⟨x⟩ := hX
    by_cases hadj : ∃ y, G.Adj x y
    · obtain ⟨y, hy⟩ := hadj
      -- valency along walks from `x`
      have hval : ∀ u (p : G.Walk x u), valency G u = if Even p.length then valency G x
          else valency G y := by
        intro u p
        have h := valency_of_walk hdr p
        split_ifs with he
        · exact h.1 he
        · exact h.2 (Nat.not_even_iff_odd.1 he) y hy
      by_cases hxy : valency G x = valency G y
      · left
        refine ⟨valency G x, fun u => ?_⟩
        obtain ⟨p⟩ := hG.preconnected x u
        rw [hval u p]
        split_ifs
        · rfl
        · exact hxy.symm
      · right
        refine ⟨valency G x, valency G y, hxy, fun u => ?_, fun u v huv => ?_⟩
        · obtain ⟨p⟩ := hG.preconnected x u
          rw [hval u p]
          split_ifs
          · exact Or.inl rfl
          · exact Or.inr rfl
        · obtain ⟨p⟩ := hG.preconnected x u
          rw [hval u p, hval v (p.concat huv), SimpleGraph.Walk.length_concat]
          rcases Nat.even_or_odd p.length with h | h
          · rw [if_pos h, if_neg (Nat.not_even_iff_odd.2 (Even.add_one h))]
            exact hxy
          · rw [if_neg (Nat.not_even_iff_odd.2 h), if_pos (Odd.add_one h)]
            exact fun e => hxy e.symm
    · left
      refine ⟨valency G x, fun u => ?_⟩
      have hu : u = x := by
        by_contra hne
        obtain ⟨p⟩ := hG.preconnected x u
        cases p with
        | nil => exact hne rfl
        | cons h _ => exact hadj ⟨_, h⟩
      rw [hu]
  · left
    exact ⟨0, fun u => absurd ⟨u⟩ hX⟩

/-! ### The biregular counterexample -/

/-- The adjacency of the path `0 - 1 - 2`. -/
def adjP3 (u v : Fin 3) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 => true
  | _, _ => false

/-- The path on three vertices, a bipartite biregular graph. -/
def pathThree : SimpleGraph (Fin 3) where
  Adj u v := adjP3 u v = true
  symm := ⟨by intro u v h; revert h; revert u v; decide⟩
  loopless := ⟨by intro u h; revert h; revert u; decide⟩

theorem pathThree_adj (u v : Fin 3) : pathThree.Adj u v ↔ adjP3 u v = true := Iff.rfl

/-- The graph distance from an adjacency path of length two. -/
theorem dist_eq_two_of_adj_adj {V : Type*} {H : SimpleGraph V} {u w v : V} (h1 : H.Adj u w)
    (h2 : H.Adj w v) (hne : u ≠ v) (hnadj : ¬ H.Adj u v) : H.dist u v = 2 := by
  have hr : H.Reachable u v := ⟨.cons h1 (.cons h2 .nil)⟩
  have h3 : H.dist u v ≤ 2 := by
    have := SimpleGraph.dist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))
    simpa using this
  have h4 := hr.one_lt_dist_of_ne_of_not_adj hne hnadj
  omega

def distP3 (u v : Fin 3) : ℕ :=
  match u.val, v.val with
  | 0, 0 | 1, 1 | 2, 2 => 0
  | 0, 2 | 2, 0 => 2
  | _, _ => 1

theorem pathThree_dist (u v : Fin 3) : pathThree.dist u v = distP3 u v := by
  have a01 : pathThree.Adj 0 1 := show adjP3 0 1 = true by decide
  have a12 : pathThree.Adj 1 2 := show adjP3 1 2 = true by decide
  have d02 : pathThree.dist 0 2 = 2 := dist_eq_two_of_adj_adj a01 a12 (by decide) (show ¬ adjP3 0 2 = true by decide)
  have d20 : pathThree.dist 2 0 = 2 := by rw [SimpleGraph.dist_comm]; exact d02
  fin_cases u <;> fin_cases v
  · exact SimpleGraph.dist_self
  · exact SimpleGraph.dist_eq_one_iff_adj.2 a01
  · exact d02
  · exact SimpleGraph.dist_eq_one_iff_adj.2 a01.symm
  · exact SimpleGraph.dist_self
  · exact SimpleGraph.dist_eq_one_iff_adj.2 a12
  · exact d20
  · exact SimpleGraph.dist_eq_one_iff_adj.2 a12.symm
  · exact SimpleGraph.dist_self

theorem pathThree_connected : pathThree.Connected := by
  have a01 : pathThree.Adj 0 1 := show adjP3 0 1 = true by decide
  have a12 : pathThree.Adj 1 2 := show adjP3 1 2 = true by decide
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨1, fun v => ?_⟩
  fin_cases v
  · exact a01.symm.reachable
  · exact SimpleGraph.Reachable.refl _
  · exact a12.reachable

/-- In `pathThree`, two vertices at the same distance from a third one are equal or are the
two end vertices, which have the same neighbours. -/
theorem pathThree_isDistanceRegular : IsDistanceRegular pathThree := by
  intro x i y y' hy hy'
  have key : ∀ x y y' : Fin 3, distP3 x y = distP3 x y' →
      y = y' ∨ ∀ z, adjP3 y z = adjP3 y' z := by decide
  rcases key x y y' (by rw [← pathThree_dist, ← pathThree_dist, hy, hy']) with rfl | hnb
  · exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · have hnb' : ∀ z, pathThree.Adj y z ↔ pathThree.Adj y' z := fun z => by
      rw [pathThree_adj, pathThree_adj, hnb z]
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩ <;>
    · simp only [cnum, anum, bnum, hnb']

/-- Without regularity, "distance-regular with respect to every vertex" does not make the
intersection numbers independent of the vertex: the library hypothesis
`IntersectionNumbersIndependent` is strictly stronger than `IsDistanceRegular` (the path
on three vertices; compare the biregular case of Theorem 13.1). -/
theorem intersectionNumbersIndependent_of_distanceRegular_false :
    ¬ ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (H : SimpleGraph Y), H.Connected →
      IsDistanceRegular H → IntersectionNumbersIndependent H := by
  intro h
  have hbi := h (Fin 3) pathThree pathThree_connected pathThree_isDistanceRegular
  have h1 := valency_eq_of_indep pathThree_isDistanceRegular hbi 0 1
  rw [bval_zero (pathThree_isDistanceRegular 0), valency_eq_card_filter,
    valency_eq_card_filter] at h1
  have e0 : (Finset.univ.filter fun u => pathThree.Adj 0 u).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨1, ?_⟩
    ext u
    fin_cases u <;> simp [pathThree_adj, adjP3]
  have e1 : (Finset.univ.filter fun u => pathThree.Adj 1 u).card = 2 := by
    rw [Finset.card_eq_two]
    refine ⟨0, 2, by decide, ?_⟩
    ext u
    fin_cases u <;> simp [pathThree_adj, adjP3]
  rw [e0, e1] at h1
  exact absurd h1 (by norm_num)

/-! ## Lemma 16.1 (ii), matrix form -/

/-- **Lemma 16.1 (ii)** (`incidence-matrices`), faithful form:
`Aᵢ = pᵢ(A)/(c₁c₂⋯cᵢ)` with `pᵢ` the polynomials of the trivial module of Lemma 9.1
(`pᵢ = drgPoly G x i = thinPoly aᵢ (b_{i-1}cᵢ)`), for `0 ≤ i ≤ D` (i.e. `Γᵢ(x) ≠ ∅`).
Here `Γ` is distance-regular in the library sense (`hbi`); by Theorem 13.1 `hbi` follows
from regularity (`intersectionNumbersIndependent_of_regular`). -/
theorem distMatrix_eq_drgPoly (hG : G.Connected) (hdr : IsDistanceRegular G)
    (hbi : IntersectionNumbersIndependent G) (x : X) {i : ℕ} (hi : ∃ z, G.dist x z = i) :
    distMatrix (𝕜 := ℂ) G i
      = (cprod G x i)⁻¹ • Polynomial.aeval (adj (𝕜 := ℂ) G) (drgPoly G x i) := by
  have hc : cprod G x i ≠ 0 := cprod_ne_zero hG (hdr x) hi
  ext u v
  rw [Matrix.smul_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hc]
  -- column `v`
  have hpoly : drgPoly G v i = drgPoly G x i := by
    have ha : ∀ j, aval G v j = aval G x j := fun j => (hbi v x j).2.1
    have hb : ∀ j, bval G v j = bval G x j := fun j => (hbi v x j).1
    have hcc : ∀ j, cval G v j = cval G x j := fun j => (hbi v x j).2.2
    have hA : drgA G v = drgA G x := by funext j; simp only [drgA, ha]
    have hX : drgX G v = drgX G x := by funext j; simp only [drgX, hb, hcc]
    simp only [drgPoly, hA, hX]
  have hcp : cprod G v i = cprod G x i := by
    simp only [cprod, fun j => (hbi v x j).2.2]
  have h := congrFun (aeval_drgPoly_mulVec hG (hdr v) i) u
  rw [sphereSum_zero_eq hG, mulVec_piSingle_one_apply, hpoly, hcp, Pi.smul_apply,
    sphereSum_apply, smul_eq_mul] at h
  rw [h, distMatrix_apply, SimpleGraph.dist_comm]

/-- **Lemma 16.1 (i)** (`incidence-matrices`), the case `i = 0`, which the library's
`adj_mul_distMatrix` (stated for `1 ≤ i`) omits: `A A₀ = a₀ A₀ + c₁ A₁` (there is no term
`b₋₁ A₋₁`).  Only distance-regularity at `x` is needed for the coefficients. -/
theorem adj_mul_distMatrix_zero (hG : G.Connected) {x : X} (hdr : IsDistanceRegularAt G x) :
    adj (𝕜 := ℂ) G * distMatrix (𝕜 := ℂ) G 0
      = (aval G x 0 : ℂ) • distMatrix (𝕜 := ℂ) G 0
        + (cval G x 1 : ℂ) • distMatrix (𝕜 := ℂ) G 1 := by
  rw [distMatrix_zero G hG, distMatrix_one, aval_zero hG hdr, mul_one, Nat.cast_zero,
    zero_smul, zero_add]
  by_cases h : ∃ z, G.dist x z = 1
  · obtain ⟨z, hz⟩ := h
    rw [cval_one hG hdr hz, Nat.cast_one, one_smul]
  · -- no neighbour: `X = {x}` and `A = 0`
    have hall : ∀ w, w = x := by
      intro w
      by_contra hw
      have h1 : G.dist x w ≠ 0 := fun h0 => hw (hG.dist_eq_zero_iff.1 h0).symm
      exact h (exists_dist_eq_of_le hG rfl (show 1 ≤ G.dist x w by omega))
    have hA : adj (𝕜 := ℂ) G = 0 := by
      ext u v
      rw [adj_apply, if_neg (fun huv => huv.ne ((hall u).trans (hall v).symm)), Matrix.zero_apply]
    rw [hA, smul_zero]

/-! ## Lemma 13.1 -/

theorem adj_star (G : SimpleGraph X) : star (adj (𝕜 := ℂ) G) = adj (𝕜 := ℂ) G := star_adj G

/-- The spectral projection is a polynomial in `A` vanishing at `0` when `θ ≠ 0`:
`E_θ = (λ · θ⁻¹L_θ)(A)`. -/
theorem spectralProj_eq_aeval_X_mul {θ : ℂ} (hθ0 : θ ≠ 0) (hθ : θ ∈ eigFinset (adj (𝕜 := ℂ) G)) :
    spectralProj (adj (𝕜 := ℂ) G) θ = Polynomial.aeval (adj (𝕜 := ℂ) G)
      (Polynomial.X * (Polynomial.C θ⁻¹ * lagrangePoly (eigFinset (adj (𝕜 := ℂ) G)) θ)) := by
  rw [map_mul, Polynomial.aeval_X, aeval_C_mul, Matrix.mul_smul, ← spectralProj,
    adj_mul_spectralProj (adj_star G) hθ, smul_smul, inv_mul_cancel₀ hθ0, one_smul]

/-- **Lemma 13.1 (ia)** (`two-principal-modules`).  For an edge `xy` of a graph that is
distance-regular with respect to `x` and to `y` (equivalently, by Lemma 12.1, whose
trivial modules are thin) and every `θ ≠ 0`, `m_x(θ)/k_x = m_y(θ)/k_y`, where
`m_x(θ) = (E_θ)ₓₓ = ‖E_θx̂‖²` (`spectralProj_apply_self`).  Stated cross-multiplied. -/
theorem twoPrincipal_ia (hG : G.Connected) {x y : X} (hx : IsDistanceRegularAt G x)
    (hy : IsDistanceRegularAt G y) (hxy : G.Adj x y) {θ : ℂ} (hθ0 : θ ≠ 0) :
    spectralProj (adj (𝕜 := ℂ) G) θ x x * valency G y
      = spectralProj (adj (𝕜 := ℂ) G) θ y y * valency G x := by
  by_cases hθ : θ ∈ eigFinset (adj (𝕜 := ℂ) G)
  · rw [spectralProj_eq_aeval_X_mul hθ0 hθ]
    exact aeval_X_mul_apply_mul_valency hG hx hy hxy _
  · rw [spectralProj_eq_zero (adj_star G) hθ]
    simp

/-- **Lemma 13.1 (ia)**, as stated: `m_x(θ)/k_x = m_y(θ)/k_y`. -/
theorem twoPrincipal_ia' (hG : G.Connected) {x y : X} (hx : IsDistanceRegularAt G x)
    (hy : IsDistanceRegularAt G y) (hxy : G.Adj x y) {θ : ℂ} (hθ0 : θ ≠ 0) :
    spectralProj (adj (𝕜 := ℂ) G) θ x x / valency G x
      = spectralProj (adj (𝕜 := ℂ) G) θ y y / valency G y := by
  rw [div_eq_div_iff (valency_ne_zero_of_adj hxy) (valency_ne_zero_of_adj hxy.symm)]
  exact twoPrincipal_ia hG hx hy hxy hθ0

/-- **Lemma 13.1 (ib)**: `(m_x(0) - 1)/k_x = (m_y(0) - 1)/k_y`. -/
theorem twoPrincipal_ib (hG : G.Connected) {x y : X} (hx : IsDistanceRegularAt G x)
    (hy : IsDistanceRegularAt G y) (hxy : G.Adj x y) :
    (spectralProj (adj (𝕜 := ℂ) G) 0 x x - 1) / valency G x
      = (spectralProj (adj (𝕜 := ℂ) G) 0 y y - 1) / valency G y := by
  rw [div_eq_div_iff (valency_ne_zero_of_adj hxy) (valency_ne_zero_of_adj hxy.symm)]
  set F : ℂ → ℂ := fun θ => spectralProj (adj (𝕜 := ℂ) G) θ x x * valency G y
    - spectralProj (adj (𝕜 := ℂ) G) θ y y * valency G x with hF
  have hsum : ∑ θ ∈ eigFinset (adj (𝕜 := ℂ) G), F θ = (valency G y : ℂ) - valency G x := by
    simp only [hF, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Matrix.sum_apply,
      sum_spectralProj (adj_star G), Matrix.one_apply_eq, one_mul]
  have hsingle : ∑ θ ∈ eigFinset (adj (𝕜 := ℂ) G), F θ = F 0 := by
    apply Finset.sum_eq_single
    · intro θ _ hθ
      simp only [hF]
      rw [twoPrincipal_ia hG hx hy hxy hθ, sub_self]
    · intro h0
      simp only [hF]
      rw [spectralProj_eq_zero (adj_star G) h0]
      simp
  rw [hsingle] at hsum
  simp only [hF] at hsum
  linear_combination hsum

/-- `(E_θ)ₓₓ = ‖E_θx̂‖²` (`E_θ` is a Hermitian idempotent). -/
theorem spectralProj_apply_self (x : X) (θ : ℂ) :
    spectralProj (adj (𝕜 := ℂ) G) θ x x
      = star (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ Pi.single x 1)
        ⬝ᵥ (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ Pi.single x 1) := by
  by_cases hθ : θ ∈ eigFinset (adj (𝕜 := ℂ) G)
  · have hidem := spectralProj_mul_self (adj_star G) hθ
    have hstar := star_spectralProj (adj_star G) hθ
    conv_lhs => rw [← hidem]
    rw [Matrix.mul_apply]
    simp only [dotProduct, Pi.star_apply, mulVec_piSingle_one_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h := congrFun (congrFun hstar x) z
    rw [Matrix.star_apply] at h
    rw [← h]
  · rw [spectralProj_eq_zero (adj_star G) hθ]
    simp


/-! ## Lemma 11.1 -/

theorem star_single_dotProduct (x : X) (w : X → ℂ) :
    star (Pi.single x (1 : ℂ)) ⬝ᵥ w = w x := by
  rw [dotProduct, Finset.sum_eq_single x]
  · simp
  · intro z _ hz
    simp [Pi.single_eq_of_ne hz]
  · intro h
    exact absurd (Finset.mem_univ x) h

theorem single_mem_trivialModule (G : SimpleGraph X) (x : X) :
    (Pi.single x 1 : X → ℂ) ∈ trivialModule (𝕜 := ℂ) G x := by
  have h := mulVec_single_mem_trivialModule (𝕜 := ℂ) G x
    (Subalgebra.one_mem (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra)
  rwa [Matrix.one_mulVec] at h

/-- For a connected graph `E*₀(x) u = u(x) x̂`. -/
theorem subconst_zero_mulVec (hG : G.Connected) (x : X) (u : X → ℂ) :
    subconst (𝕜 := ℂ) G x 0 *ᵥ u = u x • Pi.single x 1 := by
  funext z
  rw [subconst, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hz : z = x
  · subst hz
    simp
  · have h' : G.dist x z ≠ 0 := fun h0 => hz ((hG.dist_eq_zero_iff).1 h0).symm
    simp [hz, h']

/-- **Lemma 11.1 (i)** (`principal-module`), first half: for a connected graph the trivial
module `T(x)x̂` is an irreducible `T(x)`-module. -/
theorem trivialModule_isIrreducible (hG : G.Connected) (x : X) :
    IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra
      (trivialModule (𝕜 := ℂ) G x) := by
  refine ⟨isStable_trivialModule G x, ?_, ?_⟩
  · intro h
    have h1 := single_mem_trivialModule G x
    rw [h, Submodule.mem_bot] at h1
    have h2 := congrFun h1 x
    simp at h2
  · intro U hU hUs hU0
    by_cases h0 : ∃ u ∈ U, u x ≠ 0
    · obtain ⟨u, hu, hux⟩ := h0
      have hx : (Pi.single x 1 : X → ℂ) ∈ U := by
        have h1 := hUs _ (subconst_mem_subconstituentAlgebra G x 0) u hu
        rw [subconst_zero_mulVec hG] at h1
        have h2 := U.smul_mem (u x)⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ hux, one_smul] at h2
      refine le_antisymm hU ?_
      rw [trivialModule, Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      exact hUs a ha _ hx
    · push_neg at h0
      exfalso
      apply hU0
      rw [Submodule.eq_bot_iff]
      intro u hu
      have horth : ∀ v ∈ trivialModule (𝕜 := ℂ) G x, star v ⬝ᵥ u = 0 := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨a, ha, rfl⟩ := hv
          have e := star_mulVec_dotProduct (star a) (Pi.single x 1) u
          rw [star_star] at e
          rw [← e, star_single_dotProduct]
          exact h0 _ (hUs (star a)
            (StarMemClass.star_mem (s := subconstituentAlgebra (𝕜 := ℂ) G x) ha) u hu)
        | zero => simp
        | add v w _ _ hv hw => rw [star_add, add_dotProduct, hv, hw, add_zero]
        | smul c v _ hv => rw [star_smul, smul_dotProduct, hv, smul_zero]
      exact star_dotProduct_self_eq_zero (horth u (hU hu))

/-- The adjacency matrix is Mathlib's `adjMatrix`. -/
theorem adj_eq_adjMatrix (G : SimpleGraph X) : adj (𝕜 := ℂ) G = G.adjMatrix ℂ := by
  ext u v
  rw [adj_apply, SimpleGraph.adjMatrix_apply]

/-- A walk of length `n` from `u` to `v` makes `(Aⁿ)_{uv}` nonzero. -/
theorem adj_pow_apply_ne_zero_of_walk {u v : X} (p : G.Walk u v) :
    ((adj (𝕜 := ℂ) G) ^ p.length) u v ≠ 0 := by
  rw [adj_eq_adjMatrix, SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
  haveI : Nonempty {q : G.Walk u v | q.length = p.length} := ⟨⟨p, rfl⟩⟩
  exact_mod_cast Fintype.card_ne_zero

theorem subconstImage_eq_bot_of_not_exists {x : X} {i : ℕ} (h : ¬ ∃ z, G.dist x z = i)
    (W : Submodule ℂ (X → ℂ)) : subconstImage (𝕜 := ℂ) G x i W = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro _ ⟨w, -, rfl⟩
  funext z
  have hz : G.dist x z ≠ i := fun hz => h ⟨z, hz⟩
  simp [subconst, mulVec_diagonal, hz]

/-- `E*ᵢ(x) T(x)x̂ ≠ 0` whenever `Γᵢ(x) ≠ ∅`. -/
theorem subconstImage_trivialModule_ne_bot (hG : G.Connected) {x : X} {i : ℕ}
    (hi : ∃ z, G.dist x z = i) :
    subconstImage (𝕜 := ℂ) G x i (trivialModule (𝕜 := ℂ) G x) ≠ ⊥ := by
  obtain ⟨z, hz⟩ := hi
  intro h
  have hmem : subconst (𝕜 := ℂ) G x i *ᵥ ((adj (𝕜 := ℂ) G) ^ i *ᵥ Pi.single x 1)
      ∈ subconstImage (𝕜 := ℂ) G x i (trivialModule (𝕜 := ℂ) G x) :=
    ⟨_, mulVec_single_mem_trivialModule G x
      ((subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra.pow_mem
        (adj_mem_subconstituentAlgebra G x) i), rfl⟩
  rw [h, Submodule.mem_bot] at hmem
  have h1 := congrFun hmem z
  simp only [subconst, mulVec_diagonal, hz, if_true, one_mul, Pi.zero_apply] at h1
  rw [mulVec_piSingle_one_apply] at h1
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist z x
  have h2 := adj_pow_apply_ne_zero_of_walk p
  rw [hp, SimpleGraph.dist_comm, hz] at h2
  exact h2 h1

/-- The trivial module has endpoint `0` and diameter the eccentricity `e` of `x`. -/
theorem trivialModule_isDiameter (hG : G.Connected) {x : X} {e : ℕ}
    (he : ∀ z, G.dist x z ≤ e) (he' : ∃ z, G.dist x z = e) :
    IsDiameter (𝕜 := ℂ) G x (trivialModule (𝕜 := ℂ) G x) 0 e := by
  obtain ⟨z, hz⟩ := he'
  refine ⟨fun i _ hi => subconstImage_trivialModule_ne_bot hG
    (exists_dist_eq_of_le hG hz (by omega)), fun i hi => ⟨Nat.zero_le _, ?_⟩⟩
  by_contra hlt
  apply hi
  apply subconstImage_eq_bot_of_not_exists
  rintro ⟨z', hz'⟩
  have := he z'
  omega

/-- **Lemma 11.1 (ii)** (`principal-module`).  For a connected graph, an irreducible
`T(x)`-module `W`, and `e = d(x)` the eccentricity of `x`, the following are equivalent:
(a) `W = T(x)x̂`; (b) `d(W) = d(x)` (for its endpoint `r`); (c) `r(W) = 0`. -/
theorem principal_module_ii (hG : G.Connected) {x : X} {W : Submodule ℂ (X → ℂ)}
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W) {e : ℕ}
    (he : ∀ z, G.dist x z ≤ e) (he' : ∃ z, G.dist x z = e) :
    (W = trivialModule (𝕜 := ℂ) G x → ∃ r, IsDiameter (𝕜 := ℂ) G x W r e) ∧
      ((∃ r, IsDiameter (𝕜 := ℂ) G x W r e) → IsEndpoint (𝕜 := ℂ) G x W 0) ∧
      (IsEndpoint (𝕜 := ℂ) G x W 0 → W = trivialModule (𝕜 := ℂ) G x) := by
  refine ⟨fun h => ⟨0, h ▸ trivialModule_isDiameter hG he he'⟩, ?_, ?_⟩
  · rintro ⟨r, hd⟩
    have hr : r = 0 := by
      have h1 := hd.1 (r + e) (by omega) le_rfl
      by_contra hr
      apply h1
      apply subconstImage_eq_bot_of_not_exists
      rintro ⟨z, hz⟩
      have := he z
      omega
    subst hr
    exact ⟨hd.1 0 le_rfl (Nat.zero_le _), fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  · intro hend
    obtain ⟨v, ⟨w, hw, rfl⟩, hv0⟩ := (Submodule.ne_bot_iff _).1 hend.1
    change subconst (𝕜 := ℂ) G x 0 *ᵥ w ≠ 0 at hv0
    rw [subconst_zero_mulVec hG] at hv0
    have hwx : w x ≠ 0 := fun h => hv0 (by rw [h, zero_smul])
    have hx : (Pi.single x 1 : X → ℂ) ∈ W := by
      have h1 := hirr.1 _ (subconst_mem_subconstituentAlgebra G x 0) w hw
      rw [subconst_zero_mulVec hG] at h1
      have h2 := W.smul_mem (w x)⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hwx, one_smul] at h2
    have hle : trivialModule (𝕜 := ℂ) G x ≤ W := by
      rw [trivialModule, Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      exact hirr.1 a ha _ hx
    exact (hirr.2.2 _ hle (isStable_trivialModule G x)
      (trivialModule_isIrreducible hG x).2.1).symm

/-- The complexification of a real vector. -/
def complexify (v : X → ℝ) : X → ℂ := fun z => (v z : ℂ)

theorem adj_map_ofReal (G : SimpleGraph X) :
    (adj (𝕜 := ℝ) G).map Complex.ofRealHom = adj (𝕜 := ℂ) G := by
  ext u v
  simp only [Matrix.map_apply, adj_apply]
  split_ifs <;> simp

theorem complexify_mem_trivialModule {x : X} {v : X → ℝ} (hv : v ∈ krylov G x) :
    complexify v ∈ trivialModule (𝕜 := ℂ) G x := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨k, rfl⟩ := hw
    have e : complexify ((adj (𝕜 := ℝ) G) ^ k *ᵥ Pi.single x (1 : ℝ))
        = (adj (𝕜 := ℂ) G) ^ k *ᵥ Pi.single x 1 := by
      funext z
      simp only [complexify]
      rw [mulVec_piSingle_one_apply, mulVec_piSingle_one_apply, ← adj_map_ofReal,
        ← Matrix.map_pow, Matrix.map_apply]
      rfl
    rw [e]
    exact mulVec_single_mem_trivialModule G x
      ((subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra.pow_mem
        (adj_mem_subconstituentAlgebra G x) k)
  | zero =>
    have : complexify (0 : X → ℝ) = 0 := by funext z; simp [complexify]
    rw [this]
    exact Submodule.zero_mem _
  | add u w _ _ hu hw =>
    have : complexify (u + w) = complexify u + complexify w := by
      funext z; simp [complexify]
    rw [this]
    exact Submodule.add_mem _ hu hw
  | smul c u _ hu =>
    have : complexify (c • u) = (c : ℂ) • complexify u := by
      funext z; simp [complexify]
    rw [this]
    exact Submodule.smul_mem _ _ hu

/-- **Lemma 11.1 (i)** (`principal-module`), second half: `Tδ = Tx̂`, where `δ` is the
Perron eigenvector (strictly positive, for the maximal eigenvalue `θ₀`), viewed in
`ℂ^X`.  `Tδ` is written as the span of `{aδ | a ∈ T(x)}`. -/
theorem perron_cyclic_eq_trivialModule {x : X} {θ : ℝ} {δ : X → ℝ}
    (hG : G.Connected) (hδpos : ∀ y, 0 < δ y) (hδeig : adj (𝕜 := ℝ) G *ᵥ δ = θ • δ)
    (hδuniq : ∀ u : X → ℝ, adj (𝕜 := ℝ) G *ᵥ u = θ • u → ∃ c : ℝ, u = c • δ) :
    Submodule.span ℂ ((fun a : Matrix X X ℂ => a *ᵥ complexify δ) ''
        ↑(subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra)
      = trivialModule (𝕜 := ℂ) G x := by
  have hδmem : complexify δ ∈ trivialModule (𝕜 := ℂ) G x := by
    obtain ⟨v, hvK, hv0, heig⟩ := exists_eigenvector_mem_krylov hδpos hδeig hδuniq
    obtain ⟨c, hc⟩ := hδuniq v heig
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hv0 (by rw [hc, zero_smul])
    have h1 := complexify_mem_trivialModule ((krylov G x).smul_mem c⁻¹ hvK)
    have h2 : c⁻¹ • v = δ := by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rwa [h2] at h1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact isStable_trivialModule G x a ha _ hδmem
  · have hx : (Pi.single x 1 : X → ℂ) = ((δ x : ℂ)⁻¹ • subconst (𝕜 := ℂ) G x 0) *ᵥ complexify δ := by
      rw [Matrix.smul_mulVec, subconst_zero_mulVec hG, smul_smul, complexify,
        inv_mul_cancel₀ (by exact_mod_cast (hδpos x).ne'), one_smul]
    rw [trivialModule, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    rw [hx]
    dsimp only
    rw [Matrix.mulVec_mulVec]
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    exact (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra.mul_mem ha
      ((subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra.smul_mem
        (subconst_mem_subconstituentAlgebra G x 0) _)

/-! ## Lemma 11.2 -/

theorem adj_mulVec_apply_real (G : SimpleGraph X) (v : X → ℝ) (z : X) :
    (adj (𝕜 := ℝ) G *ᵥ v) z = ∑ u ∈ Finset.univ.filter (G.Adj z ·), v u := by
  simp only [Matrix.mulVec, dotProduct, adj_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_filter]

theorem adj_mulVec_apply_of_const (G : SimpleGraph X) {v : X → ℝ} {z : X} {c : ℝ}
    (h : ∀ u, G.Adj z u → v u = c) : (adj (𝕜 := ℝ) G *ᵥ v) z = valency G z * c := by
  rw [adj_mulVec_apply_real, Finset.sum_congr rfl fun u hu => h u (by simpa using hu),
    Finset.sum_const, nsmul_eq_mul, valency_eq_card_filter]

/-- **Lemma 11.2** (`baiparite-principal`).  Let `Γ` be connected and bipartite with parts
`S = X⁺` and `Sᶜ = X⁻` (every edge joins the two parts, both parts nonempty), and let
`δ` be the Perron eigenvector for the maximal eigenvalue `θ₀`.  Then `δ` is constant on
each part if and only if the valency is constant on each part, and then `k⁺k⁻ = θ₀²`. -/
theorem bipartite_principal (hG : G.Connected) {S : Set X}
    (hbip : ∀ u v, G.Adj u v → (u ∈ S ↔ v ∉ S)) {s s' : X} (hs : s ∈ S) (hs' : s' ∉ S)
    {θ : ℝ} {δ : X → ℝ} (hθ : 0 < θ) (hδpos : ∀ y, 0 < δ y)
    (hδeig : adj (𝕜 := ℝ) G *ᵥ δ = θ • δ)
    (hδuniq : ∀ u : X → ℝ, adj (𝕜 := ℝ) G *ᵥ u = θ • u → ∃ c : ℝ, u = c • δ) :
    ((∃ αp αm : ℝ, ∀ z, δ z = if z ∈ S then αp else αm) ↔
      (∃ kp km : ℕ, 0 < kp ∧ 0 < km ∧ ∀ z, valency G z = if z ∈ S then kp else km)) ∧
    (∀ kp km : ℕ, (∀ z, valency G z = if z ∈ S then kp else km) →
      (kp : ℝ) * km = θ ^ 2) := by
  -- the computation `A δ' = μ δ'` for a vector constant on the parts
  have hconst : ∀ (v : X → ℝ) (αp αm : ℝ), (∀ z, v z = if z ∈ S then αp else αm) →
      ∀ z, (adj (𝕜 := ℝ) G *ᵥ v) z = valency G z * (if z ∈ S then αm else αp) := by
    intro v αp αm hv z
    apply adj_mulVec_apply_of_const
    intro u hu
    rw [hv u]
    by_cases hz : z ∈ S
    · rw [if_pos hz, if_neg ((hbip z u hu).1 hz)]
    · have hu' : u ∈ S := by
        by_contra hu'
        exact hz ((hbip z u hu).2 hu')
      rw [if_neg hz, if_pos hu']
  have heigz : ∀ z, (adj (𝕜 := ℝ) G *ᵥ δ) z = θ * δ z := fun z => by
    rw [hδeig, Pi.smul_apply, smul_eq_mul]
  -- the converse direction, which also yields `θ² = k⁺k⁻`
  have hconv : ∀ kp km : ℕ, (∀ z, valency G z = if z ∈ S then kp else km) →
      0 < kp → 0 < km →
      (∃ αp αm : ℝ, ∀ z, δ z = if z ∈ S then αp else αm) ∧ (kp : ℝ) * km = θ ^ 2 := by
    intro kp km hk hkp hkm
    have hkp' : (0 : ℝ) < kp := by exact_mod_cast hkp
    have hkm' : (0 : ℝ) < km := by exact_mod_cast hkm
    have sp := Real.sqrt_pos.2 hkp'
    have sm := Real.sqrt_pos.2 hkm'
    set δ' : X → ℝ := fun z => if z ∈ S then 1 / Real.sqrt km else 1 / Real.sqrt kp with hδ'
    have e1 : (kp : ℝ) * (1 / Real.sqrt kp) = Real.sqrt kp := by
      rw [mul_one_div, Real.div_sqrt]
    have e2 : (km : ℝ) * (1 / Real.sqrt km) = Real.sqrt km := by
      rw [mul_one_div, Real.div_sqrt]
    have e3 : Real.sqrt kp * Real.sqrt km * (1 / Real.sqrt km) = Real.sqrt kp := by
      rw [mul_one_div, mul_div_assoc, div_self sm.ne', mul_one]
    have e4 : Real.sqrt kp * Real.sqrt km * (1 / Real.sqrt kp) = Real.sqrt km := by
      rw [mul_one_div, mul_comm (Real.sqrt kp) (Real.sqrt km), mul_div_assoc, div_self sp.ne',
        mul_one]
    have heig' : adj (𝕜 := ℝ) G *ᵥ δ' = (Real.sqrt kp * Real.sqrt km) • δ' := by
      funext z
      rw [hconst δ' (1 / Real.sqrt km) (1 / Real.sqrt kp) (fun z => rfl) z, Pi.smul_apply,
        smul_eq_mul, hk z]
      by_cases hz : z ∈ S
      · simp only [hδ', if_pos hz]
        rw [e1, e3]
      · simp only [hδ', if_neg hz]
        rw [e2, e4]
    have hpos' : ∀ z, 0 < δ' z := fun z => by
      simp only [hδ']
      split_ifs
      · exact one_div_pos.2 sm
      · exact one_div_pos.2 sp
    have hpair : 0 < δ ⬝ᵥ δ' := by
      haveI : Nonempty X := ⟨s⟩
      rw [dotProduct]
      exact Finset.sum_pos (fun z _ => mul_pos (hδpos z) (hpos' z)) Finset.univ_nonempty
    have hμθ : Real.sqrt kp * Real.sqrt km = θ := by
      have h1 := dotProduct_adj_symm (G := G) δ δ'
      rw [hδeig, heig', smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
      exact (mul_right_cancel₀ hpair.ne' h1).symm
    rw [hμθ] at heig'
    obtain ⟨c, hc⟩ := hδuniq δ' heig'
    have hc0 : c ≠ 0 := by
      rintro rfl
      have := hpos' s
      rw [hc] at this
      simp at this
    refine ⟨⟨c⁻¹ * (1 / Real.sqrt km), c⁻¹ * (1 / Real.sqrt kp), fun z => ?_⟩, ?_⟩
    · have h1 := congrFun hc z
      rw [Pi.smul_apply, smul_eq_mul] at h1
      have h2 : δ z = c⁻¹ * δ' z := by rw [h1, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
      rw [h2]
      simp only [hδ']
      split_ifs <;> rfl
    · rw [← hμθ, mul_pow, Real.sq_sqrt hkp'.le, Real.sq_sqrt hkm'.le]
  refine ⟨⟨?_, fun ⟨kp, km, hkp, hkm, hk⟩ => (hconv kp km hk hkp hkm).1⟩, ?_⟩
  · rintro ⟨αp, αm, hα⟩
    have hαp : 0 < αp := by have := hδpos s; rwa [hα s, if_pos hs] at this
    have hαm : 0 < αm := by have := hδpos s'; rwa [hα s', if_neg hs'] at this
    have hval : ∀ z, (valency G z : ℝ) = if z ∈ S then θ * αp / αm else θ * αm / αp := by
      intro z
      have h1 := hconst δ αp αm hα z
      rw [heigz z, hα z] at h1
      split_ifs at h1 ⊢ with hz
      · rw [eq_div_iff hαm.ne']
        linarith
      · rw [eq_div_iff hαp.ne']
        linarith
    refine ⟨valency G s, valency G s', ?_, ?_, fun z => ?_⟩
    · have := hval s
      rw [if_pos hs] at this
      have h2 : (0 : ℝ) < valency G s := by rw [this]; exact div_pos (mul_pos hθ hαp) hαm
      exact_mod_cast h2
    · have := hval s'
      rw [if_neg hs'] at this
      have h2 : (0 : ℝ) < valency G s' := by rw [this]; exact div_pos (mul_pos hθ hαm) hαp
      exact_mod_cast h2
    · have h1 := hval z
      have h2 := hval s
      have h3 := hval s'
      rw [if_pos hs] at h2
      rw [if_neg hs'] at h3
      split_ifs at h1 ⊢ with hz
      · exact_mod_cast h1.trans h2.symm
      · exact_mod_cast h1.trans h3.symm
  · intro kp km hk
    have hnb : ∀ z t : X, z ≠ t → 0 < valency G z := by
      intro z t hzt
      obtain ⟨p⟩ := hG.preconnected z t
      cases p with
      | nil => exact absurd rfl hzt
      | cons h _ =>
        rw [valency_eq_card_filter]
        exact Finset.card_pos.2 ⟨_, by simpa using h⟩
    have hpos : ∀ z, 0 < valency G z := by
      intro z
      by_cases hz : z ∈ S
      · exact hnb z s' (fun h => hs' (h ▸ hz))
      · exact hnb z s (fun h => hz (h ▸ hs))
    have hkp : 0 < kp := by have := hpos s; rwa [hk s, if_pos hs] at this
    have hkm : 0 < km := by have := hpos s'; rwa [hk s', if_neg hs'] at this
    exact (hconv kp km hk hkp hkm).2

/-! ## Example 11.1 -/

/-- A criterion for distance-regularity with respect to `x`: a permutation `σ` of the
vertices that preserves adjacency and the distance from `x`, and links any two vertices
at the same distance from `x`. -/
theorem isDistanceRegularAt_of_perm {x : X} (σ : X ≃ X)
    (hσ : ∀ u v, G.Adj (σ u) (σ v) ↔ G.Adj u v) (hd : ∀ z, G.dist x (σ z) = G.dist x z)
    (hlink : ∀ y y', G.dist x y = G.dist x y' → y' = y ∨ y' = σ y) :
    IsDistanceRegularAt G x := by
  intro i y y' hy hy'
  rcases hlink y y' (hy.trans hy'.symm) with rfl | rfl
  · exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩ <;>
    · simp only [cnum, anum, bnum]
      refine Finset.card_equiv σ fun z => ?_
      simp [hσ, hd]

/-- The adjacency of the "house" graph of Example 11.1: `x = 0`, the triangle `0,1,2`,
and the square `1,2,3,4` (edges `1-2`, `2-3`, `3-4`, `4-1`). -/
def adjHouse (u v : Fin 5) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 | 3, 4 | 4, 3 | 4, 1 | 1, 4 => true
  | _, _ => false

/-- The graph of Example 11.1. -/
def houseGraph : SimpleGraph (Fin 5) where
  Adj u v := adjHouse u v = true
  symm := ⟨by intro u v h; revert h; revert u v; decide⟩
  loopless := ⟨by intro u h; revert h; revert u; decide⟩

theorem houseGraph_adj (u v : Fin 5) : houseGraph.Adj u v ↔ adjHouse u v = true := Iff.rfl

/-- The levels of the house graph with respect to `0`. -/
def houseLevel : Fin 5 → ℕ := ![0, 1, 1, 2, 2]

theorem houseGraph_dist (v : Fin 5) : houseGraph.dist 0 v = houseLevel v := by
  have a01 : houseGraph.Adj 0 1 := show adjHouse 0 1 = true by decide
  have a02 : houseGraph.Adj 0 2 := show adjHouse 0 2 = true by decide
  have a23 : houseGraph.Adj 2 3 := show adjHouse 2 3 = true by decide
  have a14 : houseGraph.Adj 1 4 := show adjHouse 1 4 = true by decide
  fin_cases v
  · exact SimpleGraph.dist_self
  · exact SimpleGraph.dist_eq_one_iff_adj.2 a01
  · exact SimpleGraph.dist_eq_one_iff_adj.2 a02
  · exact dist_eq_two_of_adj_adj a02 a23 (by decide) (show ¬ adjHouse 0 3 = true by decide)
  · exact dist_eq_two_of_adj_adj a01 a14 (by decide) (show ¬ adjHouse 0 4 = true by decide)

/-- The reflection of the house graph exchanging `1 ↔ 2` and `3 ↔ 4`. -/
def houseSwap : Fin 5 ≃ Fin 5 where
  toFun := ![0, 2, 1, 4, 3]
  invFun := ![0, 2, 1, 4, 3]
  left_inv := by decide
  right_inv := by decide

/-- **Example 11.1**: the house graph is distance-regular with respect to `x = 0`. -/
theorem houseGraph_isDistanceRegularAt : IsDistanceRegularAt houseGraph 0 := by
  refine isDistanceRegularAt_of_perm houseSwap (fun u v => ?_) (fun z => ?_) (fun y y' h => ?_)
  · rw [houseGraph_adj, houseGraph_adj]
    revert u v
    decide
  · rw [houseGraph_dist, houseGraph_dist]
    revert z
    decide
  · rw [houseGraph_dist, houseGraph_dist] at h
    revert h
    revert y y'
    decide

/-- **Example 11.1**: the intersection numbers of the house graph with respect to `x = 0`:
`(c₀, c₁, c₂) = (0, 1, 1)`, `(a₀, a₁, a₂) = (0, 1, 1)`, `(b₀, b₁, b₂) = (2, 1, 0)`. -/
theorem houseGraph_intersectionNumbers :
    (cval houseGraph 0 0 = 0 ∧ cval houseGraph 0 1 = 1 ∧ cval houseGraph 0 2 = 1) ∧
    (aval houseGraph 0 0 = 0 ∧ aval houseGraph 0 1 = 1 ∧ aval houseGraph 0 2 = 1) ∧
    (bval houseGraph 0 0 = 2 ∧ bval houseGraph 0 1 = 1 ∧ bval houseGraph 0 2 = 0) := by
  have hdr := houseGraph_isDistanceRegularAt
  have hG : houseGraph.Connected := by
    have a01 : houseGraph.Adj 0 1 := show adjHouse 0 1 = true by decide
    have a02 : houseGraph.Adj 0 2 := show adjHouse 0 2 = true by decide
    have a23 : houseGraph.Adj 2 3 := show adjHouse 2 3 = true by decide
    have a14 : houseGraph.Adj 1 4 := show adjHouse 1 4 = true by decide
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0, fun v => ?_⟩
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact a01.reachable
    · exact a02.reachable
    · exact a02.reachable.trans a23.reachable
    · exact a01.reachable.trans a14.reachable
  have d1 : houseGraph.dist 0 1 = 1 := by rw [houseGraph_dist]; rfl
  have d3 : houseGraph.dist 0 3 = 2 := by rw [houseGraph_dist]; rfl
  have card1 : ∀ (P : Fin 5 → Prop) [DecidablePred P] (a : Fin 5), (∀ z, P z ↔ z = a) →
      (Finset.univ.filter P).card = 1 := by
    intro P _ a h
    rw [Finset.card_eq_one]
    exact ⟨a, by ext z; simp [h]⟩
  have card0 : ∀ (P : Fin 5 → Prop) [DecidablePred P], (∀ z, ¬ P z) →
      (Finset.univ.filter P).card = 0 := by
    intro P _ h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun z _ => h z
  refine ⟨⟨cval_zero _ _, cval_one hG hdr d1, ?_⟩, ⟨aval_zero hG hdr, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩⟩
  · rw [cval_eq_cnum hdr d3, cnum]
    apply card1 _ 2
    intro z
    rw [houseGraph_dist, houseGraph_adj]
    revert z; decide
  · rw [aval_eq_anum hdr d1, anum]
    apply card1 _ 2
    intro z
    rw [houseGraph_dist, houseGraph_adj]
    revert z; decide
  · rw [aval_eq_anum hdr d3, anum]
    apply card1 _ 4
    intro z
    rw [houseGraph_dist, houseGraph_adj]
    revert z; decide
  · rw [bval_zero hdr, valency_eq_card_filter, Finset.card_eq_two]
    refine ⟨1, 2, by decide, ?_⟩
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, houseGraph_adj]
    revert z; decide
  · rw [bval_eq_bnum hdr d1, bnum]
    apply card1 _ 4
    intro z
    rw [houseGraph_dist, houseGraph_adj]
    revert z; decide
  · rw [bval_eq_bnum hdr d3, bnum]
    apply card0
    intro z
    rw [houseGraph_dist, houseGraph_adj]
    revert z; decide

/-! ## Proposition 13.1 (ii), (iv), (v) -/

/-- **Proposition 13.1 (ii)**, regular case, without the hypothesis
`IntersectionNumbersIndependent` (supplied by Theorem 13.1): a connected regular graph
that is distance-regular at every vertex, of diameter `D ≥ 1`, has exactly `D + 1`
distinct eigenvalues. -/
theorem card_eigFinset_of_regular (hG : G.Connected) (hdr : IsDistanceRegular G) {k : ℕ}
    (hk : IsRegular G k) {D : ℕ} (hD1 : 1 ≤ D) (hDall : ∀ a b : X, G.dist a b ≤ D)
    (hDex : ∃ a b : X, G.dist a b = D) :
    (eigFinset (adj (𝕜 := ℂ) G)).card = D + 1 :=
  card_eigFinset_adj hG hdr (intersectionNumbersIndependent_of_regular hG hdr hk) hD1 hDall hDex

/-- **Proposition 13.1 (v)**: in the biregular case (adjacent vertices have different
valencies) every `aᵢ(x)` vanishes. -/
theorem aval_eq_zero_of_biregular (hG : G.Connected) (hdr : IsDistanceRegular G)
    (hbr : ∀ u v, G.Adj u v → valency G u ≠ valency G v) (x : X) (i : ℕ) :
    aval G x i = 0 := by
  by_cases h : ∃ z, G.dist x z = i
  · obtain ⟨y, hy⟩ := h
    rw [aval_eq_anum (hdr x) hy, anum, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro z - ⟨hz, hyz⟩
    exact hbr y z hyz (valency_eq_of_dist_eq hG hdr rfl hy hz)
  · exact aval_eq_zero_of_not_exists h

/-- **Proposition 13.1 (iv)** (with the parity statement of the notes): for adjacent `x, y`
with eccentricities `e(x), e(y)`, either `e(x) = e(y)`, or they differ by one and the
larger is even.  (In the regular case only the first alternative occurs, by Theorem 13.1;
in the biregular case this is `d⁺ = d⁻` or `d⁺ = d⁻ + 1` even.) -/
theorem ecc_adj (hG : G.Connected) (hdr : IsDistanceRegular G) {x y : X} (hxy : G.Adj x y)
    {ex ey : ℕ} (hex : ∀ z, G.dist x z ≤ ex) (hex' : ∃ z, G.dist x z = ex)
    (hey : ∀ z, G.dist y z ≤ ey) (hey' : ∃ z, G.dist y z = ey) :
    ex = ey ∨ (ex = ey + 1 ∧ Even ex) ∨ (ey = ex + 1 ∧ Even ey) := by
  have hd1 : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hxy
  -- `|ex - ey| ≤ 1`
  have h1 : ex ≤ ey + 1 := by
    obtain ⟨z, hz⟩ := hex'
    have := hG.dist_triangle (u := x) (v := y) (w := z)
    have := hey z
    omega
  have h2 : ey ≤ ex + 1 := by
    obtain ⟨z, hz⟩ := hey'
    have := hG.dist_triangle (u := y) (v := x) (w := z)
    rw [SimpleGraph.dist_comm] at hd1
    have := hex z
    omega
  -- the parity claim, for `e(u) = e(v) + 1` with `u ∼ v`
  have key : ∀ {u v : X} {eu ev : ℕ}, G.Adj u v → (∃ z, G.dist u z = eu) →
      (∀ z, G.dist v z ≤ ev) → eu = ev + 1 → Even eu := by
    intro u v eu ev huv hu hv heq
    obtain ⟨z, hz⟩ := hu
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u z
    have hval : valency G z = valency G v := by
      have := (valency_of_walk hdr p).2 (by rw [hp, hz]; exact hodd) v huv
      exact this
    have hsph := (intersectionNumbers_eq_of_valency_eq hG hdr hval eu).1
    obtain ⟨w, hw⟩ := hsph.1 ⟨u, by rw [SimpleGraph.dist_comm, hz]⟩
    have := hv w
    omega
  rcases (show ex = ey ∨ ex = ey + 1 ∨ ey = ex + 1 by omega) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h, key hxy hex' hey h⟩)
  · exact Or.inr (Or.inr ⟨h, key hxy.symm hey' hex h⟩)

end Terwilliger
