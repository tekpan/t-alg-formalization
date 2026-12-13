/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.Lecture39
import Terwilliger.Notes.Ch09to10

/-!
# The hypercube `H(D,2)` satisfies the standing hypotheses of lectures 33–40

The main theorems of lectures 33–40 assume a `DRGData` `Y` (a distance-regular graph of
diameter `D ≥ 3` with base vertex `x` and numbers `θ*_0, …, θ*_D`, `Terwilliger/LateChapters.lean`)
together with `Q : QPolyData Y` (`Terwilliger/QPolynomial.lean`: the `Q`-polynomial ordering
`E₀, …, E_D` of the primitive idempotents, `|X|E₀ = J`, `|X|E₁ = ∑ θ*_h A_h`, and the Krein
conditions `q^j_{1h} = 0` for `|h - j| > 1`, `q^j_{1h} ≠ 0` for `|h - j| = 1`).  Lemmas 39.3,
39.4 and Theorem 40.1 (`Terwilliger/Lecture39.lean`) add thinness at every vertex and `D ≥ 5`.

This file shows that these hypotheses are consistent, by constructing them for the hypercube
`H(D,2)` (`hammingGraph D`, on `Fin D → Bool`):

* `hamming_isDistanceRegular`, `hamming_intersectionNumbersIndependent`: `H(D,2)` is
  distance-regular (Definition 11.1) with intersection numbers `cᵢ = i`, `aᵢ = 0`,
  `bᵢ = D - i`, independent of the base vertex; both follow from the neighbour count
  `card_filter_adj`.
* `hammingDRG D hD x : DRGData (hammingGraph D) x D` for every `D ≥ 3`, with
  `θ*_i = D - 2i`.  The structure `DRGData` has the field `hD : 3 ≤ D`, so `D = 1, 2` are
  excluded by the structure itself; nothing else restricts `D`.
* `hammingQPolyData D hD x : QPolyData (hammingDRG D hD x)` for every `D ≥ 3` (route (a)):
  `E_j = spectralProj A (D - 2j)` (`hdE`).  The Fourier matrix `F_u` of `H(D,2)` based at `u`
  (`hdFourier`, Chapter 6) gives `E_j = 2^{-D} F_u E*_j(u) F_u` (`hdE_eq_fourier`), hence
  `E₀ = 2^{-D}J` and `E₁(u,v) = 2^{-D}(D - 2∂(u,v))`.  The Krein conditions use the row trick
  `((E₁ ∘ E_h)E_j)(u,w) = 2^{-D}(E_h A*(u) E_j)(u,w)` (`krein_entry`): the vanishing is
  Theorem 6.1 (ii) (`hd2_modules2`) at the base vertex `u`, and the non-vanishing is an edge
  count between two consecutive spheres (`hdE_hdAst_hdE_apply_self_ne_zero`).
* `hammingQPolyData_theta`, `hammingDRG_Astar`: the eigenvalues are `θ_i = D - 2i` and the dual
  adjacency matrix is the `A*` of Chapter 5.
* `hamming_thin`: thinness at every vertex in the form used in `Terwilliger/Lecture39.lean`
  (from `hamming_isThinAt`).
* Corollaries for `D ≥ 5` (`hamming_aplus_aminus_generalized`, `hamming_tyx_eq_txy`,
  `hamming_zi_independent`) and for the `5`-cube (`hamming5_hypotheses`,
  `hamming5_aplus_aminus_generalized`, `hamming5_tyx_eq_txy`, `hamming5_zi_independent`): every
  hypothesis of Lemma 39.3, Lemma 39.4 and Theorem 40.1 is discharged.  The configurations of
  Theorem 40.1 exist (`hamming_zi_configuration_exists`).

No field of `DRGData` or `QPolyData` is unsatisfiable: all of them are met by `H(D,2)`, `D ≥ 3`.
-/

set_option linter.unusedSectionVars false

open scoped Classical
open Matrix

noncomputable section

namespace Terwilliger

namespace HammingQPoly

open HD2

variable {D : ℕ}

/-- Helper for **Definition 11.1** (`distance-regular`) for `H(D,2)`.  Neighbour count:
among the `D` neighbours `z` of `y`, exactly `∂(x,y)` lie at distance `∂(x,y) - 1` from `x`
and `D - ∂(x,y)` at distance `∂(x,y) + 1`. -/
theorem card_filter_adj_aux (x y : Fin D → Bool) (P : ℕ → Prop) :
    (Finset.univ.filter fun z => P ((hammingGraph D).dist x z) ∧ (hammingGraph D).Adj y z).card
      = (if P (hammingDist x y - 1) then hammingDist x y else 0)
        + (if P (hammingDist x y + 1) then D - hammingDist x y else 0) := by
  have himg : (Finset.univ.filter fun z => P ((hammingGraph D).dist x z) ∧ (hammingGraph D).Adj y z)
      = (Finset.univ.filter fun k => P ((hammingGraph D).dist x (flipAt y k))).image
          (flipAt y) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hP, hadj⟩
      obtain ⟨k, rfl⟩ := adj_iff_flipAt.1 hadj
      exact ⟨k, hP, rfl⟩
    · rintro ⟨k, hP, rfl⟩
      exact ⟨hP, adj_flipAt y k⟩
  rw [himg, Finset.card_image_of_injective _ (fun a b h => flipAt_inj h)]
  have hU : (Finset.univ : Finset (Fin D)) = dnSet x y ∪ upSet x y := by
    rw [Finset.union_comm, upSet_union_dnSet]
  rw [hU, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter (disjoint_upSet_dnSet x y).symm)]
  congr 1
  · by_cases h : P (hammingDist x y - 1)
    · rw [ite_eq_left h, Finset.filter_true_of_mem (fun k hk => by rw [dist_flip_dn hk]; exact h),
        card_dnSet]
    · rw [ite_eq_right h, Finset.filter_false_of_mem (fun k hk => by rw [dist_flip_dn hk]; exact h),
        Finset.card_empty]
  · have hc := card_upSet_add_card_dnSet x y
    rw [card_dnSet] at hc
    by_cases h : P (hammingDist x y + 1)
    · rw [ite_eq_left h, Finset.filter_true_of_mem (fun k hk => by rw [dist_flip_up hk]; exact h)]
      omega
    · rw [ite_eq_right h, Finset.filter_false_of_mem (fun k hk => by rw [dist_flip_up hk]; exact h),
        Finset.card_empty]

/-- Helper for **Definition 11.1** (`distance-regular`) for `H(D,2)`: `card_filter_adj_aux` for
an arbitrary decidability instance. -/
theorem card_filter_adj (x y : Fin D → Bool) (P : ℕ → Prop)
    {inst : DecidablePred fun z => P ((hammingGraph D).dist x z) ∧ (hammingGraph D).Adj y z} :
    (@Finset.filter _ (fun z => P ((hammingGraph D).dist x z) ∧ (hammingGraph D).Adj y z) inst
        Finset.univ).card
      = (if P (hammingDist x y - 1) then hammingDist x y else 0)
        + (if P (hammingDist x y + 1) then D - hammingDist x y else 0) := by
  convert card_filter_adj_aux x y P using 2
  ext z
  simp

/-- **Definition 11.1** (`distance-regular`) for `H(D,2)`: the hypercube is distance-regular
with respect to every vertex (`cᵢ = i`, `aᵢ = 0`, `bᵢ = D - i`, by `card_filter_adj`).  The
library's `IsDistanceRegularAt` asks the counts to agree for every index `j`, not only `j = i`;
this is what is proved. -/
theorem hamming_isDistanceRegular (D : ℕ) : IsDistanceRegular (hammingGraph D) := by
  intro x i y y' hy hy'
  rw [hammingGraph_dist] at hy hy'
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · simp only [cnum]
    rw [card_filter_adj x y (fun m => m + 1 = j), card_filter_adj x y' (fun m => m + 1 = j), hy,
      hy']
  · simp only [anum]
    rw [card_filter_adj x y (fun m => m = j), card_filter_adj x y' (fun m => m = j), hy, hy']
  · simp only [bnum]
    rw [card_filter_adj x y (fun m => m = j + 1), card_filter_adj x y' (fun m => m = j + 1), hy,
      hy']

/-- Helper: every `j ≤ D` is the distance from `x` of some vertex of `H(D,2)`. -/
theorem exists_hammingDist_eq (x : Fin D → Bool) {j : ℕ} (hj : j ≤ D) :
    ∃ y, hammingDist x y = j := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin D)))
    (n := j) (by simpa using hj)
  refine ⟨fun k => if k ∈ S then !x k else x k, ?_⟩
  rw [hammingDist, ← hS]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hk : k ∈ S
  · simp only [hk, ite_true, iff_true]
    exact (bool_not_ne_self (x k)).symm
  · simp [hk]

/-- Helper: `sphereConst` of a function of the distance from `x`, in `H(D,2)`. -/
theorem sphereConst_hamming (x : Fin D → Bool) (j : ℕ) (f : (Fin D → Bool) → ℕ) (F : ℕ → ℕ)
    (hf : ∀ y, f y = F (hammingDist x y)) :
    sphereConst (hammingGraph D) x j f = if j ≤ D then F j else 0 := by
  unfold sphereConst
  split_ifs with h hj hj
  · have hc := Classical.choose_spec h
    rw [hammingGraph_dist] at hc
    rw [hf, hc]
  · exfalso
    obtain ⟨y, hy⟩ := h
    rw [hammingGraph_dist] at hy
    exact hj (hy ▸ hammingDist_le_card x y)
  · exfalso
    obtain ⟨y, hy⟩ := exists_hammingDist_eq x hj
    exact h ⟨y, by rw [hammingGraph_dist, hy]⟩
  · rfl

/-- The intersection numbers of `H(D,2)` do not depend on the base vertex (the conclusion of
**Theorem 13.1** (`distance-regular-x`) for `H(D,2)`, checked directly; it is the field `hbi` of
`QPolyData`). -/
theorem hamming_intersectionNumbersIndependent (D : ℕ) :
    IntersectionNumbersIndependent (hammingGraph D) := by
  intro x x' j
  have key : ∀ (P : ℕ → Prop) (f : (Fin D → Bool) → (Fin D → Bool) → ℕ),
      (∀ z y, f z y = (fun d => (if P (d - 1) then d else 0) + (if P (d + 1) then D - d else 0))
        (hammingDist z y)) →
      sphereConst (hammingGraph D) x j (f x) = sphereConst (hammingGraph D) x' j (f x') := by
    intro P f hf
    rw [sphereConst_hamming x j _ (fun d => (if P (d - 1) then d else 0) +
        (if P (d + 1) then D - d else 0)) (hf x),
      sphereConst_hamming x' j _ (fun d => (if P (d - 1) then d else 0) +
        (if P (d + 1) then D - d else 0)) (hf x')]
  exact ⟨key (fun m => m = j + 1) (fun z y => bnum (hammingGraph D) z y j)
      (fun z y => card_filter_adj z y (fun m => m = j + 1)),
    key (fun m => m = j) (fun z y => anum (hammingGraph D) z y j)
      (fun z y => card_filter_adj z y (fun m => m = j)),
    key (fun m => m + 1 = j) (fun z y => cnum (hammingGraph D) z y j)
      (fun z y => card_filter_adj z y (fun m => m + 1 = j))⟩

/-! ## The `DRGData` of `H(D,2)` -/

/-- Helper: the antipode `x̄` of `x` is at distance `D`, so `D` is the diameter of `H(D,2)`. -/
theorem hamming_dist_antipode (x : Fin D → Bool) : (hammingGraph D).dist x (fun i => !x i) = D := by
  rw [hammingGraph_dist, Terwilliger.hammingDist]
  have : (Finset.univ.filter fun i => x i ≠ !x i) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => (bool_not_ne_self (x i)).symm
  rw [this, Finset.card_univ, Fintype.card_fin]

/-- **The `DRGData` of the hypercube `H(D,2)`** (`D ≥ 3`, base vertex `x`), with dual
eigenvalues `θ*_i = D - 2i`.  (`DRGData` requires `3 ≤ D`, so `D = 1, 2` are excluded by the
structure itself.) -/
def hammingDRG (D : ℕ) (hD : 3 ≤ D) (x : Fin D → Bool) : DRGData (hammingGraph D) x D where
  connected := hammingGraph_connected D
  drg := hamming_isDistanceRegular D
  diam y := by rw [hammingGraph_dist]; exact hammingDist_le_card x y
  diamAll a b := by rw [hammingGraph_dist]; exact hammingDist_le_card a b
  diamExact := ⟨x, fun i => !x i, hamming_dist_antipode x⟩
  hD := hD
  thetaStar i := (D : ℝ) - 2 * ((i : ℕ) : ℝ)

/-- The dual eigenvalues of `hammingDRG`, indexed by `ℕ`: `θ*_h = D - 2h` for `h ≤ D`. -/
theorem hammingDRG_thetaNat (hD : 3 ≤ D) (x : Fin D → Bool) {h : ℕ} (hh : h ≤ D) :
    (hammingDRG D hD x).thetaNat h = (D : ℂ) - 2 * (h : ℂ) := by
  rw [DRGData.thetaNat_of_le hh]
  simp [hammingDRG]

/-- `|X| E₁ = ∑_h θ*_h A_h` has `(u,v)`-entry `D - 2∂(u,v)` for `H(D,2)`. -/
theorem hammingDRG_E1m_apply (hD : 3 ≤ D) (x u v : Fin D → Bool) :
    (hammingDRG D hD x).E1m u v = (D : ℂ) - 2 * (hammingDist u v : ℂ) := by
  rw [DRGData.E1m, Matrix.sum_apply, Finset.sum_eq_single (hammingDist u v)]
  · rw [Matrix.smul_apply, distMatrix_apply, hammingGraph_dist, ite_eq_left rfl, smul_eq_mul,
      mul_one, hammingDRG_thetaNat hD x (hammingDist_le_card u v)]
  · intro b _ hb
    rw [Matrix.smul_apply, distMatrix_apply, hammingGraph_dist, ite_eq_right (Ne.symm hb),
      smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (hammingDist_le_card u v))) h

/-! ## The primitive idempotents of `H(D,2)` -/

/-- The primitive idempotent `E_j` of `H(D,2)`: the spectral projection of `A` for
`θ_j = D - 2j` (`0` when `j > D`). -/
def hdE (D j : ℕ) : Matrix (Fin D → Bool) (Fin D → Bool) ℂ :=
  spectralProj (adj (𝕜 := ℂ) (hammingGraph D)) ((D : ℂ) - 2 * (j : ℂ))

/-- `D - 2j` is an eigenvalue of `H(D,2)` for `j ≤ D` (homework before Theorem 6.1,
`hd_isEigenvalue_iff`). -/
theorem hdE_mem_eigFinset {j : ℕ} (hj : j ≤ D) :
    (D : ℂ) - 2 * (j : ℂ) ∈ eigFinset (adj (𝕜 := ℂ) (hammingGraph D)) :=
  hd_mem_eigFinset j hj

/-- `|X| = 2^D` for `H(D,2)`. -/
theorem card_hamming : (Fintype.card (Fin D → Bool) : ℂ) = (2 : ℂ) ^ D := by
  simp

/-- The primitive idempotents of `H(D,2)` in terms of the Fourier matrix (used in the proof of
**Theorem 6.1** (`hd2-modules2`) (i)): `E_j = 2^{-D} F E*_j F` for the Fourier matrix `F`
based at any vertex `u`. -/
theorem hdE_eq_fourier (u : Fin D → Bool) {j : ℕ} (hj : j ≤ D) :
    hdE D j = ((2 : ℂ) ^ D)⁻¹ •
      (hdFourier D u * subconst (𝕜 := ℂ) (hammingGraph D) u j * hdFourier D u) := by
  have h2 : hdE D j * (hdFourier D u * hdFourier D u)
      = hdFourier D u * subconst (𝕜 := ℂ) (hammingGraph D) u j * hdFourier D u := by
    rw [← Matrix.mul_assoc, hdE, spectralProj_mul_hdFourier u j hj]
  rw [hdFourier_mul_self, Matrix.mul_smul, Matrix.mul_one] at h2
  rw [← h2, smul_smul, inv_mul_cancel₀ (hdFourier_sq_ne_zero (D := D)), one_smul]

/-- Helper: the row of `F_u` indexed by `u` is all ones. -/
theorem hdFourier_self_left (u w : Fin D → Bool) : hdFourier D u u w = 1 := by
  simp [hdFourier, hdSign]

/-- Helper: the column of `F_u` indexed by `u` is all ones. -/
theorem hdFourier_self_right (u w : Fin D → Bool) : hdFourier D u w u = 1 := by
  simp [hdFourier, hdSign]

/-- The entries of `E_j`: `E_j(u,v) = 2^{-D} ∑_{∂(u,w) = j} F_u(w,v)`. -/
theorem hdE_apply (u v : Fin D → Bool) {j : ℕ} (hj : j ≤ D) :
    hdE D j u v = ((2 : ℂ) ^ D)⁻¹ *
      ∑ w, if hammingDist u w = j then hdFourier D u w v else 0 := by
  rw [hdE_eq_fourier u hj, Matrix.smul_apply, smul_eq_mul]
  congr 1
  rw [show subconst (𝕜 := ℂ) (hammingGraph D) u j
      = diagonal (fun y => if (hammingGraph D).dist u y = j then (1 : ℂ) else 0) from rfl]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, hdFourier_self_left, one_mul, hammingGraph_dist]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp

/-- `E₀ = 2^{-D} J`. -/
theorem hdE_zero_apply (u v : Fin D → Bool) : hdE D 0 u v = ((2 : ℂ) ^ D)⁻¹ := by
  rw [hdE_apply u v (Nat.zero_le D), Finset.sum_eq_single u]
  · simp [hammingDist_self, hdFourier_self_left]
  · intro w _ hw
    rw [ite_eq_right]
    intro h
    exact hw (hammingDist_eq_zero_iff.1 h).symm
  · simp

/-- `E₁(u,v) = 2^{-D}(D - 2∂(u,v))`. -/
theorem hdE_one_apply (hD : 1 ≤ D) (u v : Fin D → Bool) :
    hdE D 1 u v = ((2 : ℂ) ^ D)⁻¹ * ((D : ℂ) - 2 * (hammingDist u v : ℂ)) := by
  rw [hdE_apply u v hD]
  congr 1
  have h1 : ∀ w, (if hammingDist u w = 1 then hdFourier D u w v else 0)
      = (if (hammingGraph D).Adj u w then (1 : ℂ) else 0) * hdFourier D u w v := by
    intro w
    rw [← SimpleGraph.dist_eq_one_iff_adj, hammingGraph_dist]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun w _ => h1 w, sum_adj_eq_sum_flipAt]
  simp only [hdFourier_flipAt, hdFourier_self_left, mul_one]
  have h2 : ∀ k : Fin D, (if v k ≠ u k then (-1 : ℂ) else 1)
      = if k ∈ Finset.univ.filter (fun i => u i ≠ v i) then -1 else 1 := by
    intro k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]
  rw [Finset.sum_congr rfl fun k _ => h2 k, sum_sign_eq, Terwilliger.hammingDist]

/-! ## The Krein conditions for `H(D,2)` -/

/-- Helper for the Krein conditions of **Lemma 22.2** (`q-conditions`) (ii) for `H(D,2)`.
The row-`u` trick: `((E₁ ∘ E_h) E_j)(u,w) = 2^{-D} (E_h A*(u) E_j)(u,w)`, where
`A*(u) = diag(D - 2∂(u,·))` is the dual adjacency matrix based at `u`. -/
theorem krein_entry (hD : 1 ≤ D) (h j : ℕ) (u w : Fin D → Bool) :
    ((hdE D 1 ⊙ hdE D h) * hdE D j) u w
      = ((2 : ℂ) ^ D)⁻¹ * (hdE D h * HD2.hdAst D u * hdE D j) u w := by
  rw [hdAst_eq_diagonal, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  simp only [Matrix.mul_diagonal, Matrix.hadamard_apply, hdE_one_apply hD]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

/-- Helper for **Lemma 22.2** (`q-conditions`) (ii) for `H(D,2)`:
`E_h A*(u) E_j = 2^{-D} F_u (E*_h A E*_j) F_u` (from `A F_u = F_u A*(u)`, Theorem 6.1 (i)). -/
theorem hdE_hdAst_hdE (u : Fin D → Bool) {h j : ℕ} (hh : h ≤ D) (hj : j ≤ D) :
    hdE D h * HD2.hdAst D u * hdE D j = ((2 : ℂ) ^ D)⁻¹ •
      (hdFourier D u * (subconst (𝕜 := ℂ) (hammingGraph D) u h * adj (𝕜 := ℂ) (hammingGraph D) *
        subconst (𝕜 := ℂ) (hammingGraph D) u j) * hdFourier D u) := by
  set F := hdFourier D u
  have hF : F * HD2.hdAst D u * F = (2 : ℂ) ^ D • adj (𝕜 := ℂ) (hammingGraph D) := by
    rw [← adj_mul_hdFourier, Matrix.mul_assoc, hdFourier_mul_self, Matrix.mul_smul,
      Matrix.mul_one]
  rw [hdE_eq_fourier u hh, hdE_eq_fourier u hj]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have key : F * subconst (𝕜 := ℂ) (hammingGraph D) u h * F * HD2.hdAst D u *
      (F * subconst (𝕜 := ℂ) (hammingGraph D) u j * F)
      = (2 : ℂ) ^ D • (F * (subconst (𝕜 := ℂ) (hammingGraph D) u h *
        adj (𝕜 := ℂ) (hammingGraph D) * subconst (𝕜 := ℂ) (hammingGraph D) u j) * F) := by
    calc F * subconst (𝕜 := ℂ) (hammingGraph D) u h * F * HD2.hdAst D u *
          (F * subconst (𝕜 := ℂ) (hammingGraph D) u j * F)
        = F * subconst (𝕜 := ℂ) (hammingGraph D) u h * (F * HD2.hdAst D u * F) *
          subconst (𝕜 := ℂ) (hammingGraph D) u j * F := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hF]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [key, smul_smul]
  congr 1
  field_simp

/-- Helper: an edge between the spheres `Γ_{m+1}(u)` and `Γ_m(u)` (for `m + 1 ≤ D`). -/
theorem exists_adj_sphere (u : Fin D → Bool) {m : ℕ} (hm : m + 1 ≤ D) :
    ∃ a b : Fin D → Bool, hammingDist u a = m + 1 ∧ hammingDist u b = m ∧
      (hammingGraph D).Adj a b := by
  obtain ⟨a, ha⟩ := exists_hammingDist_eq u hm
  have hne : (dnSet u a).Nonempty := by
    rw [← Finset.card_pos, card_dnSet, ha]
    omega
  obtain ⟨k, hk⟩ := hne
  refine ⟨a, flipAt a k, ha, ?_, adj_flipAt a k⟩
  rw [hammingDist_flip_dn hk, ha]
  rfl

/-- Helper for the non-vanishing half of **Lemma 22.2** (`q-conditions`) (ii) for `H(D,2)`.
The diagonal entry `(E_h A*(u) E_j)(u,u)` is `2^{-D}` times the number of edges between
`Γ_h(u)` and `Γ_j(u)`; it is nonzero when `|h - j| = 1`. -/
theorem hdE_hdAst_hdE_apply_self_ne_zero (u : Fin D → Bool) {h j : ℕ} (hh : h ≤ D)
    (hj : j ≤ D) (hhj : h + 1 = j ∨ j + 1 = h) :
    (hdE D h * HD2.hdAst D u * hdE D j) u u ≠ 0 := by
  rw [hdE_hdAst_hdE u hh hj, Matrix.smul_apply, smul_eq_mul]
  refine mul_ne_zero (inv_ne_zero (hdFourier_sq_ne_zero (D := D))) ?_
  have hM : ∀ a b, (subconst (𝕜 := ℂ) (hammingGraph D) u h * adj (𝕜 := ℂ) (hammingGraph D) *
      subconst (𝕜 := ℂ) (hammingGraph D) u j) a b
      = (if hammingDist u a = h then (1 : ℂ) else 0) *
        (if (hammingGraph D).Adj a b then 1 else 0) * (if hammingDist u b = j then 1 else 0) := by
    intro a b
    rw [show subconst (𝕜 := ℂ) (hammingGraph D) u h
        = diagonal (fun y => if (hammingGraph D).dist u y = h then (1 : ℂ) else 0) from rfl,
      show subconst (𝕜 := ℂ) (hammingGraph D) u j
        = diagonal (fun y => if (hammingGraph D).dist u y = j then (1 : ℂ) else 0) from rfl,
      Matrix.mul_diagonal, Matrix.diagonal_mul, adj_apply, hammingGraph_dist, hammingGraph_dist]
  generalize (subconst (𝕜 := ℂ) (hammingGraph D) u h * adj (𝕜 := ℂ) (hammingGraph D) *
      subconst (𝕜 := ℂ) (hammingGraph D) u j) = M at hM
  simp only [Matrix.mul_apply, hdFourier_self_left, hdFourier_self_right, one_mul, mul_one, hM]
  set f : (Fin D → Bool) → (Fin D → Bool) → ℕ := fun b a =>
    if hammingDist u a = h ∧ (hammingGraph D).Adj a b ∧ hammingDist u b = j then 1 else 0 with hf
  have hterm : ∀ b a, ((if hammingDist u a = h then (1 : ℂ) else 0) *
      (if (hammingGraph D).Adj a b then 1 else 0) * (if hammingDist u b = j then 1 else 0))
      = (f b a : ℂ) := by
    intro b a
    simp only [hf]
    split_ifs <;> simp_all
  simp only [hterm]
  simp_rw [← Nat.cast_sum]
  rw [Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero]
  obtain ⟨a₀, b₀, ha₀, hb₀, hab⟩ : ∃ a b : Fin D → Bool, hammingDist u a = h ∧
      hammingDist u b = j ∧ (hammingGraph D).Adj a b := by
    rcases hhj with hhj | hhj
    · obtain ⟨b, a, hb, ha, hba⟩ := exists_adj_sphere u (m := h) (by omega)
      exact ⟨a, b, ha, hhj ▸ hb, hba.symm⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := exists_adj_sphere u (m := j) (by omega)
      exact ⟨a, b, hhj ▸ ha, hb, hab⟩
  have h1 : f b₀ a₀ = 1 := by simp only [hf]; rw [ite_eq_left ⟨ha₀, hab, hb₀⟩]
  calc 0 < f b₀ a₀ := by rw [h1]; exact zero_lt_one
    _ ≤ ∑ a, f b₀ a := Finset.single_le_sum (f := fun a => f b₀ a) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ a₀)
    _ ≤ ∑ b, ∑ a, f b a := Finset.single_le_sum (f := fun b => ∑ a, f b a)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ b₀)

/-! ## The `QPolyData` of `H(D,2)` -/

/-- Helper: the value of `(1 : Fin (D + 1))` for `D ≥ 1`. -/
theorem fin_one_val (hD : 1 ≤ D) : ((1 : Fin (D + 1)) : ℕ) = 1 := by
  rcases D with _ | D
  · omega
  · rfl

/-- **`H(D,2)` is `Q`-polynomial** in the sense of `QPolyData` (**Definition 22.1**
(`q-polynomial`) in the form of **Lemma 22.2** (`q-conditions`) (ii)), for every `D ≥ 3` and
every base vertex `x`: `E_j` is the spectral projection of `A` for `θ_j = D - 2j`, and the
dual eigenvalues are `θ*_i = D - 2i` (`hammingDRG`).  This is the observation after
**Definition 6.2** (`q-polynomial-graph`) (`hd_isQPolynomialAt`) transported to the structure
used in lectures 33–40; the Krein conditions are derived from **Theorem 6.1** (`hd2-modules2`)
(ii) (`hd2_modules2`, at the base vertex `u` of each row) and an edge count.  The restriction
`D ≥ 3` comes from the field `hD` of `DRGData`. -/
def hammingQPolyData (D : ℕ) (hD : 3 ≤ D) (x : Fin D → Bool) : QPolyData (hammingDRG D hD x) where
  hbi := hamming_intersectionNumbersIndependent D
  E i := hdE D i
  E_idem i := spectralProj_mul_self (star_adj _) (hdE_mem_eigFinset (Nat.lt_succ_iff.1 i.2))
  E_orth i j hij := by
    refine spectralProj_mul_of_ne (star_adj _) ?_
    intro h
    exact hij (hdTheta_injective (D := D) h)
  E_sum := by
    have hset : (eigFinset (adj (𝕜 := ℂ) (hammingGraph D))) = Finset.univ.image (hdTheta D) := by
      apply Finset.coe_injective
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact hd_isRestrictedOrdering.2.1.symm
    rw [← sum_spectralProj (star_adj (hammingGraph D)), hset,
      Finset.sum_image (fun i _ j _ h => hdTheta_injective (D := D) h)]
    rfl
  E_ne i := spectralProj_ne_zero (star_adj _) (hdE_mem_eigFinset (Nat.lt_succ_iff.1 i.2))
  E_mem i := spectralProj_mem_span (star_adj _) _
  E_herm i := by
    rw [← Matrix.star_eq_conjTranspose]
    exact star_spectralProj (star_adj _) (hdE_mem_eigFinset (Nat.lt_succ_iff.1 i.2))
  E_zero := by
    ext u v
    rw [Matrix.smul_apply, smul_eq_mul, card_hamming, Fin.val_zero, hdE_zero_apply,
      mul_inv_cancel₀ (hdFourier_sq_ne_zero (D := D))]
    rfl
  E_one := by
    ext u v
    rw [Matrix.smul_apply, smul_eq_mul, card_hamming, fin_one_val (by omega),
      hdE_one_apply (by omega), hammingDRG_E1m_apply, ← mul_assoc,
      mul_inv_cancel₀ (hdFourier_sq_ne_zero (D := D)), one_mul]
  krein_band h j hhj := by
    ext u w
    rw [fin_one_val (by omega), krein_entry (by omega),
      show hdE D h * HD2.hdAst D u * hdE D j = 0 from
        hd2_modules2 D u h j ⟨by omega, by omega⟩]
    simp
  krein_ne h j hhj := by
    rw [fin_one_val (by omega)]
    intro h0
    have h1 := congrFun (congrFun h0 x) x
    rw [krein_entry (by omega), Matrix.zero_apply] at h1
    exact hdE_hdAst_hdE_apply_self_ne_zero x (Nat.lt_succ_iff.1 h.2) (Nat.lt_succ_iff.1 j.2) hhj
      ((mul_eq_zero.1 h1).resolve_left (inv_ne_zero (hdFourier_sq_ne_zero (D := D))))

/-- The eigenvalues of `hammingQPolyData` are `θ_i = D - 2i`: its ordering of the primitive
idempotents is the natural ordering of the observation after **Definition 6.2**
(`q-polynomial-graph`) (`hdTheta`, `hd_isQPolynomialAt`). -/
theorem hammingQPolyData_theta (hD : 3 ≤ D) (x : Fin D → Bool) :
    (hammingQPolyData D hD x).theta = hdTheta D := by
  set Q := hammingQPolyData D hD x
  have hset : (eigFinset (adj (𝕜 := ℂ) (hammingGraph D))) = Finset.univ.image (hdTheta D) := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hd_isRestrictedOrdering.2.1.symm
  have h1 : ∑ i, hdTheta D i • Q.E i = ∑ i, Q.theta i • Q.E i := by
    rw [← Q.adj_eq_sum]
    conv_rhs => rw [spectral_theorem (star_adj (hammingGraph D)), hset]
    rw [Finset.sum_image (fun i _ j _ h => hdTheta_injective (D := D) h)]
    rfl
  have h2 : ∑ i, (hdTheta D i - Q.theta i) • Q.E i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
  funext i
  exact (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp Q.linearIndependent_E _ h2 i)).symm

/-- The dual adjacency matrix `A* = ∑ θ*_i E*_i` of `hammingDRG` is the matrix `A*` of
Chapter 5 for `H(D,2)` (`HD2.hdAst`). -/
theorem hammingDRG_Astar (hD : 3 ≤ D) (x : Fin D → Bool) :
    (hammingDRG D hD x).Astar = HD2.hdAst D x := by
  rw [DRGData.Astar, HD2.hdAst, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hammingDRG]

/-! ## Lemmas 39.3, 39.4 and Theorem 40.1 for `H(D,2)`, `D ≥ 5` -/

/-- `H(D,2)` is thin with respect to every vertex, in the form of the hypothesis `hthin` of
`Terwilliger/Lecture39.lean` (the observation after Definition 6.1, `hamming_isThinAt`). -/
theorem hamming_thin (D : ℕ) :
    ∀ z : Fin D → Bool, ∀ W : Submodule ℂ ((Fin D → Bool) → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph D) z).toSubalgebra W →
        ThinModule (hammingGraph D) z W :=
  fun z W hirr => hamming_isThinAt D z W hirr.1 hirr

/-- **Lemma 39.3** (`aplus-aminus`) for `H(D,2)`, `D ≥ 5`, base vertex `x`, with `R⁻¹` the
matrix `raisingInv` of Lemma 31.1: all hypotheses of `QPolyData.aplus_aminus_generalized` are
discharged. -/
theorem hamming_aplus_aminus_generalized (hD5 : 5 ≤ D) (x : Fin D → Bool) :
    ∃ Ψ : ℂ,
      (∀ u, QPolyData.aplus (G := hammingGraph D) (x := x)
        (raisingInv (hammingGraph D) x D) Ψ u u = 0) ∧
      (hammingDRG D (by omega) x).IsGenAdjFirstSubconst'
        (QPolyData.aplus (G := hammingGraph D) (x := x) (raisingInv (hammingGraph D) x D) Ψ) ∧
      (∀ u, QPolyData.aminus (hammingDRG D (by omega) x)
        (raisingInv (hammingGraph D) x D) Ψ u u = 0) ∧
      (hammingDRG D (by omega) x).IsGenAdjFirstSubconst'
        (QPolyData.aminus (hammingDRG D (by omega) x) (raisingInv (hammingGraph D) x D) Ψ) :=
  (hammingQPolyData D (by omega) x).aplus_aminus_generalized (hamming_thin D) hD5 _
    (fun _ hv => raisingInv_mulVec_of_lowering_eq_zero hv) raisingInv_raising_lowering

/-- **Lemma 39.4** (`tyx-equals-txy`) for `H(D,2)`, `D ≥ 5`: if `x ∼ y` then
`T(y)x̂ = T(x)ŷ`. -/
theorem hamming_tyx_eq_txy (hD5 : 5 ≤ D) {x y : Fin D → Bool} (hy : (hammingGraph D).Adj x y) :
    cyclicModule (hammingGraph D) y (Pi.single x 1)
      = cyclicModule (hammingGraph D) x (Pi.single y 1) :=
  (hammingQPolyData D (by omega) x).tyx_eq_txy hy (hamming_thin D) hD5

/-- **Theorem 40.1** (`zi`) for `H(D,2)`, `D ≥ 5`: the number `zᵢ(x,y,z)` does not depend on
`x, y, z`. -/
theorem hamming_zi_independent (hD5 : 5 ≤ D) (i : ℕ) (hi : 2 ≤ i) (hiD : i ≤ D)
    (x' y' z' x'' y'' z'' : Fin D → Bool)
    (hx'y' : (hammingGraph D).Adj x' y') (hy'z' : (hammingGraph D).dist y' z' = i - 1)
    (hx'z' : (hammingGraph D).dist x' z' = i)
    (hx''y'' : (hammingGraph D).Adj x'' y'') (hy''z'' : (hammingGraph D).dist y'' z'' = i - 1)
    (hx''z'' : (hammingGraph D).dist x'' z'' = i) :
    (Finset.univ.filter fun w => (hammingGraph D).Adj x' w ∧ (hammingGraph D).Adj y' w ∧
        (hammingGraph D).dist z' w = i - 1).card =
      (Finset.univ.filter fun w => (hammingGraph D).Adj x'' w ∧ (hammingGraph D).Adj y'' w ∧
        (hammingGraph D).dist z'' w = i - 1).card :=
  (hammingQPolyData D (by omega) x').zi_independent (hamming_thin D) hD5 i hi hiD
    x' y' z' x'' y'' z'' hx'y' hy'z' hx'z' hx''y'' hy''z'' hx''z''

/-- The configurations quantified over in Theorem 40.1 exist in `H(D,2)`: for every vertex
`x` and `1 ≤ i ≤ D` there are `y ∼ x` and `z` with `∂(y,z) = i - 1` and `∂(x,z) = i`; so
`hamming_zi_independent` is not vacuous either. -/
theorem hamming_zi_configuration_exists (x : Fin D → Bool) {i : ℕ} (hi1 : 1 ≤ i) (hiD : i ≤ D) :
    ∃ y z : Fin D → Bool, (hammingGraph D).Adj x y ∧ (hammingGraph D).dist y z = i - 1 ∧
      (hammingGraph D).dist x z = i := by
  obtain ⟨z, hz⟩ := exists_hammingDist_eq x hiD
  have hz' : hammingDist z x = i := by rw [hammingDist_comm, hz]
  have hne : (dnSet z x).Nonempty := by
    rw [← Finset.card_pos, card_dnSet, hz']
    omega
  obtain ⟨k, hk⟩ := hne
  refine ⟨flipAt x k, z, adj_flipAt x k, ?_, by rw [hammingGraph_dist, hz]⟩
  rw [hammingGraph_dist, hammingDist_comm, hammingDist_flip_dn hk, hz']

/-! ## The case `D = 5` -/

/-- The standing hypotheses of lectures 38–40 hold for the `5`-cube `H(5,2)` at any base
vertex: a `QPolyData`, thinness at every vertex, and `5 ≤ D`. -/
theorem hamming5_hypotheses (x : Fin 5 → Bool) :
    Nonempty (QPolyData (hammingDRG 5 (by norm_num) x)) ∧
      (∀ z : Fin 5 → Bool, ∀ W : Submodule ℂ ((Fin 5 → Bool) → ℂ),
        IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) (hammingGraph 5) z).toSubalgebra W →
          ThinModule (hammingGraph 5) z W) ∧ 5 ≤ 5 :=
  ⟨⟨hammingQPolyData 5 (by norm_num) x⟩, hamming_thin 5, le_rfl⟩

/-- **Lemma 39.3** for the `5`-cube. -/
theorem hamming5_aplus_aminus_generalized (x : Fin 5 → Bool) :
    ∃ Ψ : ℂ,
      (∀ u, QPolyData.aplus (G := hammingGraph 5) (x := x)
        (raisingInv (hammingGraph 5) x 5) Ψ u u = 0) ∧
      (hammingDRG 5 (by norm_num) x).IsGenAdjFirstSubconst'
        (QPolyData.aplus (G := hammingGraph 5) (x := x) (raisingInv (hammingGraph 5) x 5) Ψ) ∧
      (∀ u, QPolyData.aminus (hammingDRG 5 (by norm_num) x)
        (raisingInv (hammingGraph 5) x 5) Ψ u u = 0) ∧
      (hammingDRG 5 (by norm_num) x).IsGenAdjFirstSubconst'
        (QPolyData.aminus (hammingDRG 5 (by norm_num) x) (raisingInv (hammingGraph 5) x 5) Ψ) :=
  hamming_aplus_aminus_generalized le_rfl x

/-- **Lemma 39.4** for the `5`-cube. -/
theorem hamming5_tyx_eq_txy {x y : Fin 5 → Bool} (hy : (hammingGraph 5).Adj x y) :
    cyclicModule (hammingGraph 5) y (Pi.single x 1)
      = cyclicModule (hammingGraph 5) x (Pi.single y 1) :=
  hamming_tyx_eq_txy le_rfl hy

/-- **Theorem 40.1** for the `5`-cube. -/
theorem hamming5_zi_independent (i : ℕ) (hi : 2 ≤ i) (hiD : i ≤ 5)
    (x' y' z' x'' y'' z'' : Fin 5 → Bool)
    (hx'y' : (hammingGraph 5).Adj x' y') (hy'z' : (hammingGraph 5).dist y' z' = i - 1)
    (hx'z' : (hammingGraph 5).dist x' z' = i)
    (hx''y'' : (hammingGraph 5).Adj x'' y'') (hy''z'' : (hammingGraph 5).dist y'' z'' = i - 1)
    (hx''z'' : (hammingGraph 5).dist x'' z'' = i) :
    (Finset.univ.filter fun w => (hammingGraph 5).Adj x' w ∧ (hammingGraph 5).Adj y' w ∧
        (hammingGraph 5).dist z' w = i - 1).card =
      (Finset.univ.filter fun w => (hammingGraph 5).Adj x'' w ∧ (hammingGraph 5).Adj y'' w ∧
        (hammingGraph 5).dist z'' w = i - 1).card :=
  hamming_zi_independent le_rfl i hi hiD x' y' z' x'' y'' z'' hx'y' hy'z' hx'z' hx''y'' hy''z''
    hx''z''

end HammingQPoly

end Terwilliger
