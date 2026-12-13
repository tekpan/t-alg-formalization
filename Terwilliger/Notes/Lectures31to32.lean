/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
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
# Lectures 31–32: the partial inverse `R⁻¹` and modules of endpoint `i`

* `raisingInv G x D` is *the* matrix `R⁻¹` of Lemma 31.1 (the unique matrix
  satisfying (ia), (ib)); `raisingInv_mem` is Lemma 31.1 (iv) for it.
* Lemma 31.1 (ii) in matrix form: `R⁻¹E*_{i+1} = E*_iR⁻¹`, `R⁻¹E*₀ = 0`
  (`raisingInv_mul_subconst_succ`, `raisingInv_mul_subconst_zero`).
* Lemma 32.1 (i) for the unique `R⁻¹` (`raisingInv_raising_of_thin`).
* Lemma 32.1 (ii), (iii) (`raisingInv_raising_pow`, `raising_injective_of_lt`).
* Auxiliary results used in Lectures 37–39: `R R⁻¹ v = v` on the part of a thin module
  above its endpoint (`raising_raisingInv_of_thin`), the reduction of a statement about
  all vectors to irreducible modules (`forall_of_irreducible`), and the "preimage lemma"
  `R R⁻¹ (E*_i M E*_k) = E*_i M E*_k` for `k < i` and `M ∈ T` when every irreducible
  `T(x)`-module is thin (`raising_mul_raisingInv_sandwich`).
* Definition 32.1: the inclusion `(E*_iV)_new ⊆ Ker L ∩ E*_iV` (`newSubconst_le`).
-/

set_option linter.unusedSectionVars false

open scoped Classical
open Matrix

noncomputable section

namespace Terwilliger

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ## Block-shift identities for `R` and `L` (any graph) -/

section Shift

variable {G : SimpleGraph X} {x : X} {D : ℕ}

theorem subconst_sandwich_right (M : Matrix X X ℂ) (a b : ℕ) :
    M * subconst (𝕜 := ℂ) G x a * subconst (𝕜 := ℂ) G x b
      = if a = b then M * subconst (𝕜 := ℂ) G x a else 0 := by
  rw [mul_assoc, subconst_mul_subconst]
  split_ifs <;> simp

theorem subconst_sandwich_left (M : Matrix X X ℂ) (a b : ℕ) :
    subconst (𝕜 := ℂ) G x a * (subconst (𝕜 := ℂ) G x b * M)
      = if a = b then subconst (𝕜 := ℂ) G x a * M else 0 := by
  rw [← mul_assoc, subconst_mul_subconst]
  split_ifs <;> simp

/-- `R E*_j = E*_{j+1} R` (both sides are `E*_{j+1} A E*_j` for `j < D`, and `0`
otherwise). -/
theorem raising_mul_subconst (j : ℕ) :
    raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j
      = subconst (𝕜 := ℂ) G x (j + 1) * raising (𝕜 := ℂ) G x D := by
  rw [raising, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [subconst_sandwich_right, mul_assoc (subconst (𝕜 := ℂ) G x (i + 1)),
    subconst_sandwich_left]
  by_cases h : i = j
  · subst h
    simp [mul_assoc]
  · rw [if_neg h, if_neg (by omega)]

/-- `L E*_{j+1} = E*_j L`. -/
theorem lowering_mul_subconst_succ (j : ℕ) :
    lowering (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x (j + 1)
      = subconst (𝕜 := ℂ) G x j * lowering (𝕜 := ℂ) G x D := by
  rw [lowering_eq_sum_range, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [subconst_sandwich_right, mul_assoc (subconst (𝕜 := ℂ) G x i), subconst_sandwich_left]
  by_cases h : i = j
  · subst h
    simp [mul_assoc]
  · rw [if_neg (by omega), if_neg (Ne.symm h)]

/-- `L E*₀ = 0`. -/
theorem lowering_mul_subconst_zero :
    lowering (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x 0 = 0 := by
  rw [lowering_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [subconst_sandwich_right, if_neg (by omega)]

/-- `E*_{j+1} R L = R L E*_{j+1}`. -/
theorem subconst_succ_mul_raising_mul_lowering (j : ℕ) :
    subconst (𝕜 := ℂ) G x (j + 1) * (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D)
      = raising (𝕜 := ℂ) G x D * (lowering (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x (j + 1)) := by
  rw [← mul_assoc (subconst (𝕜 := ℂ) G x (j + 1)), ← raising_mul_subconst,
    mul_assoc (raising (𝕜 := ℂ) G x D), ← lowering_mul_subconst_succ]

end Shift

/-! ## Lemma 31.1: the matrix `R⁻¹` -/

section RaisingInv

variable (G : SimpleGraph X) (x : X) (D : ℕ)

/-- **Lemma 31.1** (`inverse-of-r`).  *The* matrix `R⁻¹ = R(x)⁻¹`: the unique matrix
with (ia) `R⁻¹v = 0` for `v ∈ Ker L` and (ib) `R⁻¹RLv = Lv` for all `v`
(uniqueness is `existsUnique_raising_inverse`, Lemma 31.1 (i)).  It is chosen here so
that the later lemmas can speak about `R⁻¹` itself instead of quantifying over all
matrices with (ia), (ib). -/
def raisingInv : Matrix X X ℂ :=
  Classical.choose (raising_inverse_mem_subconstituentAlgebra (𝕜 := ℂ) (G := G) (x := x) (D := D))

variable {G x D}

/-- **Lemma 31.1 (ia)** (`inverse-of-r`) for `raisingInv`. -/
theorem raisingInv_mulVec_of_lowering_eq_zero {v : X → ℂ}
    (hv : lowering (𝕜 := ℂ) G x D *ᵥ v = 0) : raisingInv G x D *ᵥ v = 0 :=
  (Classical.choose_spec
    (raising_inverse_mem_subconstituentAlgebra (𝕜 := ℂ) (G := G) (x := x) (D := D))).1 v hv

/-- **Lemma 31.1 (ib)** (`inverse-of-r`) for `raisingInv`. -/
theorem raisingInv_raising_lowering (v : X → ℂ) :
    raisingInv G x D *ᵥ (raising (𝕜 := ℂ) G x D *ᵥ (lowering (𝕜 := ℂ) G x D *ᵥ v))
      = lowering (𝕜 := ℂ) G x D *ᵥ v :=
  (Classical.choose_spec
    (raising_inverse_mem_subconstituentAlgebra (𝕜 := ℂ) (G := G) (x := x) (D := D))).2.1 v

/-- **Lemma 31.1 (iv)** (`inverse-of-r`): `R⁻¹ ∈ T(x)`, for the unique `R⁻¹`. -/
theorem raisingInv_mem :
    raisingInv G x D ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
  StarSubalgebra.mem_toSubalgebra.mpr (Classical.choose_spec
    (raising_inverse_mem_subconstituentAlgebra (𝕜 := ℂ) (G := G) (x := x) (D := D))).2.2

/-- **Lemma 31.1 (i)** (`inverse-of-r`), uniqueness: every matrix with (ia), (ib) is
`raisingInv`. -/
theorem eq_raisingInv {Rinv : Matrix X X ℂ}
    (h1 : ∀ v : X → ℂ, lowering (𝕜 := ℂ) G x D *ᵥ v = 0 → Rinv *ᵥ v = 0)
    (h2 : ∀ v : X → ℂ, Rinv *ᵥ (raising (𝕜 := ℂ) G x D *ᵥ (lowering (𝕜 := ℂ) G x D *ᵥ v))
      = lowering (𝕜 := ℂ) G x D *ᵥ v) :
    Rinv = raisingInv G x D :=
  (existsUnique_raising_inverse (𝕜 := ℂ) (G := G) (x := x) (D := D)).unique ⟨h1, h2⟩
    ⟨fun _ hv => raisingInv_mulVec_of_lowering_eq_zero hv, raisingInv_raising_lowering⟩

/-- The block decomposition `R⁻¹ = ∑_{j ≤ D} E*_j R⁻¹ E*_{j+1}`, proved through the
uniqueness in Lemma 31.1 (i): the right-hand side satisfies (ia) and (ib) because
`L E*_{j+1} = E*_j L` and `E*_{j+1}RL = RLE*_{j+1}`. -/
theorem raisingInv_eq_sum (hD : ∀ y, G.dist x y ≤ D) :
    raisingInv G x D = ∑ j ∈ Finset.range (D + 1),
      subconst (𝕜 := ℂ) G x j * raisingInv G x D * subconst (𝕜 := ℂ) G x (j + 1) := by
  symm
  refine eq_raisingInv (fun v hv => ?_) (fun v => ?_)
  · rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hL : lowering (𝕜 := ℂ) G x D *ᵥ (subconst (𝕜 := ℂ) G x (j + 1) *ᵥ v) = 0 := by
      rw [Matrix.mulVec_mulVec, lowering_mul_subconst_succ, ← Matrix.mulVec_mulVec, hv,
        Matrix.mulVec_zero]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      raisingInv_mulVec_of_lowering_eq_zero hL, Matrix.mulVec_zero]
  · rw [Matrix.sum_mulVec]
    have hterm : ∀ j ∈ Finset.range (D + 1),
        (subconst (𝕜 := ℂ) G x j * raisingInv G x D * subconst (𝕜 := ℂ) G x (j + 1)) *ᵥ
            (raising (𝕜 := ℂ) G x D *ᵥ (lowering (𝕜 := ℂ) G x D *ᵥ v))
          = subconst (𝕜 := ℂ) G x j *ᵥ (lowering (𝕜 := ℂ) G x D *ᵥ v) := by
      intro j _
      have hcomm : subconst (𝕜 := ℂ) G x (j + 1) *ᵥ
            (raising (𝕜 := ℂ) G x D *ᵥ (lowering (𝕜 := ℂ) G x D *ᵥ v))
          = raising (𝕜 := ℂ) G x D *ᵥ (lowering (𝕜 := ℂ) G x D *ᵥ
              (subconst (𝕜 := ℂ) G x (j + 1) *ᵥ v)) := by
        simp only [Matrix.mulVec_mulVec]
        rw [subconst_succ_mul_raising_mul_lowering]
      have hLE : lowering (𝕜 := ℂ) G x D *ᵥ (subconst (𝕜 := ℂ) G x (j + 1) *ᵥ v)
          = subconst (𝕜 := ℂ) G x j *ᵥ (lowering (𝕜 := ℂ) G x D *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, lowering_mul_subconst_succ, ← Matrix.mulVec_mulVec]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcomm, raisingInv_raising_lowering,
        hLE]
      simp only [Matrix.mulVec_mulVec, ← mul_assoc, subconst_mul_self]
    rw [Finset.sum_congr rfl hterm]
    exact (mulVec_eq_sum_subconst_mulVec (G := G) (x := x) hD _).symm

/-- `R⁻¹E*_{i+1} = E*_i R⁻¹ E*_{i+1}` for `i ≤ D`. -/
theorem raisingInv_mul_subconst_succ_eq_sandwich (hD : ∀ y, G.dist x y ≤ D) {i : ℕ}
    (hi : i ≤ D) :
    raisingInv G x D * subconst (𝕜 := ℂ) G x (i + 1)
      = subconst (𝕜 := ℂ) G x i * raisingInv G x D * subconst (𝕜 := ℂ) G x (i + 1) := by
  have h := raisingInv_eq_sum (G := G) (x := x) (D := D) hD
  calc raisingInv G x D * subconst (𝕜 := ℂ) G x (i + 1)
      = (∑ j ∈ Finset.range (D + 1),
          subconst (𝕜 := ℂ) G x j * raisingInv G x D * subconst (𝕜 := ℂ) G x (j + 1))
          * subconst (𝕜 := ℂ) G x (i + 1) := by rw [← h]
    _ = subconst (𝕜 := ℂ) G x i * raisingInv G x D * subconst (𝕜 := ℂ) G x (i + 1) := by
      rw [Finset.sum_mul, Finset.sum_eq_single i]
      · rw [subconst_sandwich_right, if_pos rfl]
      · intro j _ hj
        rw [subconst_sandwich_right, if_neg (by omega)]
      · intro hi'
        exact absurd (Finset.mem_range.mpr (by omega)) hi'

/-- `E*_i R⁻¹ = E*_i R⁻¹ E*_{i+1}` for `i ≤ D`. -/
theorem subconst_mul_raisingInv_eq_sandwich (hD : ∀ y, G.dist x y ≤ D) {i : ℕ}
    (hi : i ≤ D) :
    subconst (𝕜 := ℂ) G x i * raisingInv G x D
      = subconst (𝕜 := ℂ) G x i * raisingInv G x D * subconst (𝕜 := ℂ) G x (i + 1) := by
  have h := raisingInv_eq_sum (G := G) (x := x) (D := D) hD
  calc subconst (𝕜 := ℂ) G x i * raisingInv G x D
      = subconst (𝕜 := ℂ) G x i * (∑ j ∈ Finset.range (D + 1),
          subconst (𝕜 := ℂ) G x j * raisingInv G x D * subconst (𝕜 := ℂ) G x (j + 1)) := by
        rw [← h]
    _ = subconst (𝕜 := ℂ) G x i * raisingInv G x D * subconst (𝕜 := ℂ) G x (i + 1) := by
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · simp only [← mul_assoc, subconst_mul_self]
      · intro j _ hj
        simp only [← mul_assoc, subconst_mul_subconst, if_neg (Ne.symm hj), zero_mul]
      · intro hi'
        exact absurd (Finset.mem_range.mpr (by omega)) hi'

/-- **Lemma 31.1 (ii)** (`inverse-of-r`), matrix form: `R⁻¹E*_{i+1} = E*_iR⁻¹`, i.e.
`R⁻¹(E*_{i+1}V) ⊆ E*_iV`; together with `raisingInv_mul_subconst_zero` this is
`R⁻¹E*_iV ⊆ E*_{i-1}V` (with `E*_{-1} = 0`).  The hypothesis `hD` (every vertex is
within `D` of `x`) is the standing assumption that `D` is at least the eccentricity
of `x`; the proof is the uniqueness argument `raisingInv_eq_sum`. -/
theorem raisingInv_mul_subconst_succ (hD : ∀ y, G.dist x y ≤ D) (i : ℕ) :
    raisingInv G x D * subconst (𝕜 := ℂ) G x (i + 1)
      = subconst (𝕜 := ℂ) G x i * raisingInv G x D := by
  by_cases hi : i ≤ D
  · rw [raisingInv_mul_subconst_succ_eq_sandwich hD hi,
      ← subconst_mul_raisingInv_eq_sandwich hD hi]
  · rw [subconst_eq_zero_of_lt (G := G) (x := x) hD (show D < i + 1 by omega),
      subconst_eq_zero_of_lt (G := G) (x := x) hD (show D < i by omega), mul_zero, zero_mul]

/-- **Lemma 31.1 (ii)** (`inverse-of-r`), the bottom level: `R⁻¹E*₀ = 0`. -/
theorem raisingInv_mul_subconst_zero (hD : ∀ y, G.dist x y ≤ D) :
    raisingInv G x D * subconst (𝕜 := ℂ) G x 0 = 0 := by
  have h := raisingInv_eq_sum (G := G) (x := x) (D := D) hD
  calc raisingInv G x D * subconst (𝕜 := ℂ) G x 0
      = (∑ j ∈ Finset.range (D + 1),
          subconst (𝕜 := ℂ) G x j * raisingInv G x D * subconst (𝕜 := ℂ) G x (j + 1))
          * subconst (𝕜 := ℂ) G x 0 := by rw [← h]
    _ = 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [subconst_sandwich_right, if_neg (by omega)]

/-- **Lemma 31.1 (ii)** (`inverse-of-r`), vector form: `R⁻¹` maps `E*_{i+1}V` into
`E*_iV`. -/
theorem raisingInv_mulVec_mem {i : ℕ} (hD : ∀ y, G.dist x y ≤ D) {v : X → ℂ}
    (hv : subconst (𝕜 := ℂ) G x (i + 1) *ᵥ v = v) :
    subconst (𝕜 := ℂ) G x i *ᵥ (raisingInv G x D *ᵥ v) = raisingInv G x D *ᵥ v := by
  rw [Matrix.mulVec_mulVec, ← raisingInv_mul_subconst_succ hD, ← Matrix.mulVec_mulVec, hv]

end RaisingInv

/-! ## Lemma 32.1 and the reduction to irreducible modules -/

section Action

variable {G : SimpleGraph X} {x : X} {D : ℕ}

/-- `R` maps `E*_jW` into `E*_{j+1}W` for a `T(x)`-module `W`. -/
theorem raising_mulVec_mem_subconstImage (hD : ∀ y, G.dist x y ≤ D)
    {W : Submodule ℂ (X → ℂ)}
    (hW : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W) {j : ℕ}
    {w : X → ℂ} (hw : w ∈ subconstImage (𝕜 := ℂ) G x j W) :
    raising (𝕜 := ℂ) G x D *ᵥ w ∈ subconstImage (𝕜 := ℂ) G x (j + 1) W := by
  rw [raising_mulVec_eq hD (subconst_mulVec_self hw)]
  exact mem_matImage.2 ⟨adj (𝕜 := ℂ) G *ᵥ w,
    hW _ (adj_mem_subconstituentAlgebra G x) w (mem_of_mem_subconstImage hW hw), rfl⟩

/-- `Rⁿ` maps `E*_jW` into `E*_{j+n}W` for a `T(x)`-module `W`. -/
theorem raising_pow_mulVec_mem_subconstImage (hD : ∀ y, G.dist x y ≤ D)
    {W : Submodule ℂ (X → ℂ)}
    (hW : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W) {j : ℕ}
    {w : X → ℂ} (hw : w ∈ subconstImage (𝕜 := ℂ) G x j W) (n : ℕ) :
    (raising (𝕜 := ℂ) G x D ^ n) *ᵥ w ∈ subconstImage (𝕜 := ℂ) G x (j + n) W := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← add_assoc]
    exact raising_mulVec_mem_subconstImage hD hW ih

/-- **Lemma 32.1 (i)** (`action-of-r`), for the unique `R⁻¹` of Lemma 31.1.  Let `W` be
a thin irreducible `T(x)`-module with endpoint `r` and diameter `d`, and
`v ∈ E*_{r+i}W` with `i ≤ d`.  Then `R⁻¹Rv = v` if `i < d` and `R⁻¹Rv = 0` if
`i = d`.  (This replaces the weakened `raising_inverse_action`, whose conclusion
only asserts the existence of *some* matrix with (ia).)  `hD` says that `D` bounds
the distances from `x`. -/
theorem raisingInv_raising_of_thin (hD : ∀ y, G.dist x y ≤ D) {W : Submodule ℂ (X → ℂ)}
    {r d i : ℕ}
    (hW : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule G x W) (hend : IsEndpoint G x W r) (hdiam : IsDiameter G x W r d)
    (hi : i ≤ d) {v : X → ℂ} (hv : v ∈ subconstImage (𝕜 := ℂ) G x (r + i) W) :
    raisingInv G x D *ᵥ (raising (𝕜 := ℂ) G x D *ᵥ v) = if i < d then v else 0 := by
  by_cases hid : i < d
  · rw [if_pos hid]
    obtain ⟨u, hu⟩ := exists_lowering_eq_of_thin (W := W) (r := r) (d := d) hD hW.1 hW hthin
      hend hdiam hid hv
    rw [← hu, raisingInv_raising_lowering]
  · rw [if_neg hid]
    have hie : i = d := by omega
    rw [hie] at hv
    have hmem := raising_mulVec_mem_subconstImage hD hW.1 hv
    have hbot : subconstImage (𝕜 := ℂ) G x (r + d + 1) W = ⊥ := by
      by_contra hne
      have := (hdiam.2 (r + d + 1) hne).2
      omega
    rw [hbot, Submodule.mem_bot] at hmem
    rw [hmem, Matrix.mulVec_zero]

/-- Above the endpoint of a thin irreducible module, every vector is in the image of
`RL` (the step of the proof of Lemma 32.1 (i) that identifies `E*_{r+i}W`,
`i ≥ 1`, with `R E*_{r+i-1}W` and `E*_{r+i-1}W` with a subspace of `LV`). -/
theorem exists_raising_lowering_eq_of_thin (hD : ∀ y, G.dist x y ≤ D)
    {W : Submodule ℂ (X → ℂ)} {r j : ℕ}
    (hW : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule G x W) (hend : IsEndpoint G x W r) (hrj : r < j) {v : X → ℂ}
    (hv : v ∈ subconstImage (𝕜 := ℂ) G x j W) :
    ∃ u : X → ℂ, raising (𝕜 := ℂ) G x D *ᵥ (lowering (𝕜 := ℂ) G x D *ᵥ u) = v := by
  obtain ⟨d, hdiam⟩ := exists_isDiameter_of_irreducible hW.1 hW hend
  by_cases hv0 : v = 0
  · exact ⟨0, by rw [hv0, Matrix.mulVec_zero, Matrix.mulVec_zero]⟩
  have hjd : j ≤ r + d := by
    have hne : subconstImage (𝕜 := ℂ) G x j W ≠ ⊥ := by
      intro h
      rw [h, Submodule.mem_bot] at hv
      exact hv0 hv
    exact (hdiam.2 j hne).2
  have hup := up_nonvanishing (W := W) (r := r) (d := d) hW.1 hW hend hdiam hD
    (j := j - 1) (by omega) (by omega)
  have hj1 : j - 1 + 1 = j := by omega
  obtain ⟨w, hw, hwne⟩ : ∃ w ∈ subconstImage (𝕜 := ℂ) G x (j - 1) W,
      subconst (𝕜 := ℂ) G x (j - 1 + 1) *ᵥ (adj (𝕜 := ℂ) G *ᵥ w) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hup h
  rw [hj1] at hwne
  have hRw : raising (𝕜 := ℂ) G x D *ᵥ w
      = subconst (𝕜 := ℂ) G x j *ᵥ (adj (𝕜 := ℂ) G *ᵥ w) := by
    have h := raising_mulVec_eq (G := G) (x := x) hD (subconst_mulVec_self hw)
    rwa [hj1] at h
  have hRwmem : subconst (𝕜 := ℂ) G x j *ᵥ (adj (𝕜 := ℂ) G *ᵥ w)
      ∈ subconstImage (𝕜 := ℂ) G x j W :=
    mem_matImage.2 ⟨adj (𝕜 := ℂ) G *ᵥ w,
      hW.1 _ (adj_mem_subconstituentAlgebra G x) w (mem_of_mem_subconstImage hW.1 hw), rfl⟩
  obtain ⟨c, hc⟩ := exists_smul_of_mem_subconstImage hthin hRwmem hv hwne
  have hw' : w ∈ subconstImage (𝕜 := ℂ) G x (r + (j - 1 - r)) W := by
    rwa [show r + (j - 1 - r) = j - 1 by omega]
  obtain ⟨u, hu⟩ := exists_lowering_eq_of_thin (W := W) (r := r) (d := d) hD hW.1 hW hthin
    hend hdiam (i := j - 1 - r) (by omega) hw'
  refine ⟨c • u, ?_⟩
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hu, hRw, hc]

/-- `R R⁻¹ v = v` for `v` in a level of a thin irreducible module strictly above its
endpoint. -/
theorem raising_raisingInv_of_thin (hD : ∀ y, G.dist x y ≤ D)
    {W : Submodule ℂ (X → ℂ)} {r j : ℕ}
    (hW : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule G x W) (hend : IsEndpoint G x W r) (hrj : r < j) {v : X → ℂ}
    (hv : v ∈ subconstImage (𝕜 := ℂ) G x j W) :
    raising (𝕜 := ℂ) G x D *ᵥ (raisingInv G x D *ᵥ v) = v := by
  obtain ⟨u, hu⟩ := exists_raising_lowering_eq_of_thin hD hW hthin hend hrj hv
  rw [← hu, raisingInv_raising_lowering]

variable (G x) in
/-- The irreducible `T(x)`-modules span the standard module (Lemma 1.2 (iii)). -/
theorem irredSpan_eq_top : irredSpan G x = ⊤ :=
  top_unique (le_irredSpan_of_isStable (G := G) (x := x) (Module.finrank ℂ (X → ℂ)) ⊤
    (by simp) (isStable_top _))

/-- **Reduction to irreducible modules.**  A property of vectors that is closed under
`0`, sums and scalar multiples and holds on every irreducible `T(x)`-module holds for
every vector (the standard module is a sum of irreducible modules, Lemma 1.2 (iii);
this is how the notes reduce Lemma 32.1 (ii) and the HS memo of Lemma 37.2 to
irreducible modules). -/
theorem forall_of_irreducible {P : (X → ℂ) → Prop} (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (hsmul : ∀ (c : ℂ) a, P a → P (c • a))
    (hU : ∀ U : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra U → ∀ u ∈ U, P u)
    (v : X → ℂ) : P v := by
  have hv : v ∈ irredSpan G x := by rw [irredSpan_eq_top]; trivial
  rw [irredSpan] at hv
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨U, hirr, -, hwU⟩ := hw
    exact hU U hirr w hwU
  | zero => exact h0
  | add a b _ _ ha hb => exact hadd a b ha hb
  | smul c a _ ha => exact hsmul c a ha

/-- **Preimage lemma.**  If every irreducible `T(x)`-module is thin, then
`R R⁻¹ (E*_i M E*_k) = E*_i M E*_k` for `k < i` and `M ∈ T(x)`: on each irreducible
module `U` the vector `E*_i M E*_k u` lies in `E*_iU`, which is `0` unless `i` is above
the endpoint of `U`, and there `R R⁻¹` acts as the identity
(`raising_raisingInv_of_thin`).  This is the HS memo in the proof of Lemma 37.2
("`R^{i-1}(R^{-1})^{i-1}E*_iA_iE*_1ŷ = E*_iA_iE*_1ŷ`") for one factor, and gives
`Rδ⁺ = δ_{22}` in Lecture 38. -/
theorem raising_mul_raisingInv_sandwich (hD : ∀ y, G.dist x y ≤ D)
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {i k : ℕ} (hki : k < i) {M : Matrix X X ℂ}
    (hM : M ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra) :
    raising (𝕜 := ℂ) G x D * raisingInv G x D *
        (subconst (𝕜 := ℂ) G x i * M * subconst (𝕜 := ℂ) G x k)
      = subconst (𝕜 := ℂ) G x i * M * subconst (𝕜 := ℂ) G x k := by
  refine matrix_eq_of_mulVec_eq fun v => ?_
  simp only [← Matrix.mulVec_mulVec]
  refine forall_of_irreducible (G := G) (x := x)
    (P := fun v => raising (𝕜 := ℂ) G x D *ᵥ (raisingInv G x D *ᵥ (subconst (𝕜 := ℂ) G x i *ᵥ
      (M *ᵥ (subconst (𝕜 := ℂ) G x k *ᵥ v)))) = subconst (𝕜 := ℂ) G x i *ᵥ
      (M *ᵥ (subconst (𝕜 := ℂ) G x k *ᵥ v))) ?_ ?_ ?_ ?_ v
  · simp only [Matrix.mulVec_zero]
  · intro a b ha hb
    simp only [Matrix.mulVec_add, ha, hb]
  · intro c a ha
    simp only [Matrix.mulVec_smul, ha]
  · intro U hU u hu
    obtain ⟨r, hend⟩ := exists_isEndpoint_of_irreducible hU
    by_cases hkr : k < r
    · have h0 : subconst (𝕜 := ℂ) G x k *ᵥ u = 0 := by
        have hmem : subconst (𝕜 := ℂ) G x k *ᵥ u ∈ subconstImage (𝕜 := ℂ) G x k U :=
          mem_matImage.2 ⟨u, hu, rfl⟩
        rw [hend.2 k hkr, Submodule.mem_bot] at hmem
        exact hmem
      simp only [h0, Matrix.mulVec_zero]
    · have hmem : subconst (𝕜 := ℂ) G x i *ᵥ (M *ᵥ (subconst (𝕜 := ℂ) G x k *ᵥ u))
          ∈ subconstImage (𝕜 := ℂ) G x i U :=
        mem_matImage.2 ⟨M *ᵥ (subconst (𝕜 := ℂ) G x k *ᵥ u),
          hU.1 M hM _ (hU.1 _ (subconst_mem_subconstituentAlgebra G x k) u hu), rfl⟩
      exact raising_raisingInv_of_thin hD hU (hthin U hU) hend (by omega) hmem

/-- **Lemma 32.1 (ii)** (`action-of-r`).  Let `Γ` be distance-regular (with
intersection numbers independent of the base vertex, `hbi`) and of diameter `D`, and
thin with respect to `x`.  For `v ∈ E*_tV` and `1 ≤ i ≤ D - 2t`,
`R⁻¹Rⁱv = R^{i-1}v`.  (The notes' `0 ≤ t < D/2` is implied by `1 ≤ i ≤ D - 2t`.)
The proof follows the notes: reduce to `v` in an irreducible module `W` of endpoint
`r ≤ t`, and use `D ≤ 2r + d` (Lemma 14.1 (iii), `basic_data_diam_bound`). -/
theorem raisingInv_raising_pow (hG : G.Connected) (hdr : IsDistanceRegular G)
    (hbi : IntersectionNumbersIndependent G) (hD1 : 1 ≤ D)
    (hDall : ∀ a b : X, G.dist a b ≤ D) (hDex : ∃ a b : X, G.dist a b = D)
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {t i : ℕ} (hi1 : 1 ≤ i) (hit : 2 * t + i ≤ D) {v : X → ℂ}
    (hv : subconst (𝕜 := ℂ) G x t *ᵥ v = v) :
    raisingInv G x D *ᵥ ((raising (𝕜 := ℂ) G x D ^ i) *ᵥ v)
      = (raising (𝕜 := ℂ) G x D ^ (i - 1)) *ᵥ v := by
  have hD : ∀ y, G.dist x y ≤ D := fun y => hDall x y
  rw [← hv]
  refine forall_of_irreducible (G := G) (x := x)
    (P := fun v => raisingInv G x D *ᵥ ((raising (𝕜 := ℂ) G x D ^ i) *ᵥ
      (subconst (𝕜 := ℂ) G x t *ᵥ v)) = (raising (𝕜 := ℂ) G x D ^ (i - 1)) *ᵥ
      (subconst (𝕜 := ℂ) G x t *ᵥ v)) ?_ ?_ ?_ ?_ v
  · simp only [Matrix.mulVec_zero]
  · intro a b ha hb
    simp only [Matrix.mulVec_add, ha, hb]
  · intro c a ha
    simp only [Matrix.mulVec_smul, ha]
  · intro U hU u hu
    obtain ⟨r, hend⟩ := exists_isEndpoint_of_irreducible hU
    obtain ⟨d, hdiam⟩ := exists_isDiameter_of_irreducible hU.1 hU hend
    have hw : subconst (𝕜 := ℂ) G x t *ᵥ u ∈ subconstImage (𝕜 := ℂ) G x t U :=
      mem_matImage.2 ⟨u, hu, rfl⟩
    by_cases htr : t < r
    · rw [hend.2 t htr, Submodule.mem_bot] at hw
      simp only [hw, Matrix.mulVec_zero]
    · have hbound := basic_data_diam_bound hG hdr hbi hD1 hDall hDex hU.1 hU (hthin U hU)
        hend hdiam
      have hmem := raising_pow_mulVec_mem_subconstImage hD hU.1 hw (i - 1)
      have hmem' : (raising (𝕜 := ℂ) G x D ^ (i - 1)) *ᵥ (subconst (𝕜 := ℂ) G x t *ᵥ u)
          ∈ subconstImage (𝕜 := ℂ) G x (r + (t + (i - 1) - r)) U := by
        rwa [show r + (t + (i - 1) - r) = t + (i - 1) by omega]
      have h := raisingInv_raising_of_thin hD hU (hthin U hU) hend hdiam
        (i := t + (i - 1) - r) (by omega) hmem'
      rw [if_pos (by omega)] at h
      have hpow : raising (𝕜 := ℂ) G x D ^ i
          = raising (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D ^ (i - 1) := by
        rw [← pow_succ', show i - 1 + 1 = i by omega]
      rw [hpow, ← Matrix.mulVec_mulVec, h]

/-- **Lemma 32.1 (iii)** (`action-of-r`).  Under the hypotheses of Lemma 32.1 (ii), the
raising map is injective on `E*_iV` for `2i < D` (the notes' `0 ≤ i < D/2`). -/
theorem raising_injective_of_lt (hG : G.Connected) (hdr : IsDistanceRegular G)
    (hbi : IntersectionNumbersIndependent G) (hD1 : 1 ≤ D)
    (hDall : ∀ a b : X, G.dist a b ≤ D) (hDex : ∃ a b : X, G.dist a b = D)
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {i : ℕ} (hi : 2 * i < D) {v : X → ℂ} (hv : subconst (𝕜 := ℂ) G x i *ᵥ v = v)
    (hRv : raising (𝕜 := ℂ) G x D *ᵥ v = 0) : v = 0 := by
  have h := raisingInv_raising_pow hG hdr hbi hD1 hDall hDex hthin (t := i) (i := 1)
    le_rfl (by omega) hv
  simp only [pow_one, Nat.sub_self, pow_zero, Matrix.one_mulVec, hRv,
    Matrix.mulVec_zero] at h
  exact h.symm

/-- **Definition 32.1** (`vix`), the inclusion `(E*_iV)_new ⊆ Ker L ∩ E*_iV`:
every vector of `(E*_iV)_new = E*_iV_i` is killed by `L` and fixed by `E*_i`. -/
theorem newSubconst_le {Y : DRGData G x D} {i : ℕ} {v : X → ℂ}
    (hv : v ∈ Y.newSubconst i) :
    lowering (𝕜 := ℂ) G x D *ᵥ v = 0 ∧ subconst (𝕜 := ℂ) G x i *ᵥ v = v := by
  rw [DRGData.newSubconst] at hv
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨W, hW, hend, hwW⟩ := hw
    have hEw : subconst (𝕜 := ℂ) G x i *ᵥ w = w := subconst_mulVec_self hwW
    refine ⟨?_, hEw⟩
    have hwW' : w ∈ W := mem_of_mem_subconstImage hW.1 hwW
    cases i with
    | zero =>
      rw [← hEw, Matrix.mulVec_mulVec, lowering_mul_subconst_zero, Matrix.zero_mulVec]
    | succ j =>
      have hLw : lowering (𝕜 := ℂ) G x D *ᵥ w
          = subconst (𝕜 := ℂ) G x j *ᵥ (lowering (𝕜 := ℂ) G x D *ᵥ w) := by
        conv_lhs => rw [← hEw]
        rw [Matrix.mulVec_mulVec, lowering_mul_subconst_succ, ← Matrix.mulVec_mulVec]
      have hmem : subconst (𝕜 := ℂ) G x j *ᵥ (lowering (𝕜 := ℂ) G x D *ᵥ w)
          ∈ subconstImage (𝕜 := ℂ) G x j W :=
        mem_matImage.2 ⟨_, hW.1 _ (lowering_mem_subconstituentAlgebra D) w hwW', rfl⟩
      rw [hend.2 j (by omega), Submodule.mem_bot] at hmem
      rw [hLw, hmem]
  | zero => simp
  | add a b _ _ ha hb =>
    exact ⟨by rw [Matrix.mulVec_add, ha.1, hb.1, add_zero],
      by rw [Matrix.mulVec_add, ha.2, hb.2]⟩
  | smul c a _ ha =>
    exact ⟨by rw [Matrix.mulVec_smul, ha.1, smul_zero], by rw [Matrix.mulVec_smul, ha.2]⟩

end Action

end Terwilliger
