/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.Notes.Balanced24to28
import Terwilliger.ThinCondition

/-!
# Chapters 26, 29, 30: the cubic relations and the `R, F, L` relations

* the bridge `SchemeData.toQPolyData` from a `Q`-polynomial distance scheme (the idiom of
  chapters 17–27) to the `QPolyData` of chapters 28–40;
* **Corollary 26.1** (`beta`) for a `P`- and `Q`-polynomial scheme;
* **Theorem 29.1** (`aastar`), `A`-side, in a `Q`-polynomial scheme: every `β, γ, δ` with the
  cubic relation satisfy the formulas (beta), (gamma1), (delta) in the eigenvalues `θᵢ`
  (hence are unique), and the relation itself transported to the scheme idiom;
* **Lemma 30.1** (`epm-gpm`): the formulas for `e⁻ᵢ`, `g⁻ᵢ` and their nonvanishing (the
  formulas for `e⁺ᵢ`, `g⁺ᵢ` are `DRGData.a3_eq`, `DRGData.c3_eq`), and the quotient forms;
* **Corollary 30.1** (`fr2lr2r2l`) (ii), (iv) (with (iv) on `2 ≤ j ≤ D`, the notes' range since notes commit 8638e9c);
* **Theorem 30.1** (`rfl-relations`) (ii) with its hypothesis discharged by the cubic
  relation, and the case `i = D`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped Classical
open Matrix

noncomputable section

namespace Terwilliger

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ## The bridge `SchemeData → QPolyData` -/

namespace SchemeData

variable {D : ℕ} (Y : SchemeData X D) {G : SimpleGraph X}

/-- `(Eᵢ ⊙ Eₕ) Eⱼ = |X|⁻¹ q^j_{ih} Eⱼ`. -/
theorem hadamard_mul_E (i h j : Fin (D + 1)) :
    (Y.E i ⊙ Y.E h) * Y.E j = ((1 / (Fintype.card X : ℂ)) * Y.krein i h j) • Y.E j := by
  have hh : Y.E i ⊙ Y.E h = (1 / (Fintype.card X : ℂ)) • ∑ l, Y.krein i h l • Y.E l := by
    ext u v
    rw [Matrix.hadamard_apply]
    exact congrFun (congrFun (Y.hadamard i h) u) v
  rw [hh, Matrix.smul_mul, Matrix.sum_mul, Finset.sum_eq_single j, Matrix.smul_mul, Y.E_idem,
    smul_smul]
  · intro l _ hl
    rw [Matrix.smul_mul, Y.E_orth l j hl, smul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- In a distance scheme the association matrix `A₁` is the adjacency matrix. -/
theorem adj_eq_A_one (hD : 1 ≤ D)
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ)) :
    adj (𝕜 := ℂ) G = Y.A 1 := by
  rw [Y.A_eq_distMatrix hrel 1, one_val_of_le hD, distMatrix_one]

/-- In a distance scheme the dual idempotents are the subconstituent projections. -/
theorem dualIdem_eq_subconst
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ))
    (x : X) (i : Fin (D + 1)) : Y.dualIdem x i = subconst (𝕜 := ℂ) G x i := by
  unfold dualIdem subconst
  congr 1
  funext y
  exact if_congr (hrel i x y) rfl rfl

/-- The primitive idempotents of a distance scheme lie in the Bose–Mesner algebra of the
graph. -/
theorem E_mem_boseMesner_of_hrel (hconn : G.Connected)
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ))
    (hnd : ∀ i, ∃ x y, Y.scheme.rel i x y) (x : X) (i : Fin (D + 1)) :
    Y.E i ∈ boseMesner (𝕜 := ℂ) G := by
  have hle : Y.scheme.boseMesnerSubmodule ≤ (boseMesner (𝕜 := ℂ) G).toSubmodule := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    have h := Y.A_eq_distMatrix hrel j
    rw [Y.A_def] at h
    rw [SetLike.mem_coe, h]
    exact distMatrix_mem_boseMesner (x := x) hconn (Y.isDistanceRegular_of_hrel hrel)
      (Y.intersectionNumbersIndependent_of_hrel hrel hnd) j
  exact hle (Y.E_mem i)

theorem thetaNat_toDRGData (hconn : G.Connected)
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ))
    (hnd : ∀ i, ∃ x y, Y.scheme.rel i x y) (hherm : ∀ j, (Y.E j)ᴴ = Y.E j) (x : X)
    (hD : 3 ≤ D) (k : Fin (D + 1)) :
    (Y.toDRGData hconn hrel hnd x hD).thetaNat k = Y.qcoef 1 k := by
  rw [DRGData.thetaNat_of_le (Nat.lt_succ_iff.mp k.isLt)]
  exact Y.qcoef_re hherm hnd 1 k

/-- The dual adjacency matrix of the `DRGData` of a distance scheme is `A*₁(x)`. -/
theorem Astar_toDRGData (hconn : G.Connected)
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ))
    (hnd : ∀ i, ∃ x y, Y.scheme.rel i x y) (hherm : ∀ j, (Y.E j)ᴴ = Y.E j) (x : X)
    (hD : 3 ≤ D) : (Y.toDRGData hconn hrel hnd x hD).Astar = Y.dualA x 1 := by
  unfold DRGData.Astar dualA
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Y.dualIdem_eq_subconst hrel x k]
  congr 1
  exact Y.qcoef_re hherm hnd 1 k

/-- **The `QPolyData` of a `Q`-polynomial distance scheme.**  For a connected graph `G` whose
distance relations are the relations of `Y` (`hrel`), with nonzero Hermitian idempotents
(`hne`, `hherm`; both automatic for `SchemeData.ofScheme`), `E₀ = |X|⁻¹J` and `Y`
`Q`-polynomial, this is the `Q`-polynomial structure of chapters 28–40 on `G` (base vertex
`x`, `D ≥ 3`, `θ*ₕ = q₁(h)`). -/
def toQPolyData (hconn : G.Connected)
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ))
    (hne : ∀ j, Y.E j ≠ 0) (hherm : ∀ j, (Y.E j)ᴴ = Y.E j)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (hY : Y.IsQPolynomial) (x : X) (hD : 3 ≤ D) :
    QPolyData (Y.toDRGData hconn hrel (Y.rel_exists_of_E_ne_zero hne) x hD) where
  hbi := Y.intersectionNumbersIndependent_of_hrel hrel (Y.rel_exists_of_E_ne_zero hne)
  E := Y.E
  E_idem := Y.E_idem
  E_orth := Y.E_orth
  E_sum := Y.E_sum
  E_ne := hne
  E_mem := Y.E_mem_boseMesner_of_hrel hconn hrel (Y.rel_exists_of_E_ne_zero hne) x
  E_herm := hherm
  E_zero := by
    have hX : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Y.card_pos_of_E_ne_zero hne).ne'
    rw [hE0, smul_smul, mul_one_div_cancel hX, one_smul]
    rfl
  E_one := by
    have hX : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Y.card_pos_of_E_ne_zero hne).ne'
    rw [Y.E_eq 1, smul_smul, mul_one_div_cancel hX, one_smul, DRGData.E1m,
      ← Fin.sum_univ_eq_sum_range (fun i => (Y.toDRGData hconn hrel
        (Y.rel_exists_of_E_ne_zero hne) x hD).thetaNat i • distMatrix (𝕜 := ℂ) G i) (D + 1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Y.thetaNat_toDRGData hconn hrel (Y.rel_exists_of_E_ne_zero hne) hherm x hD k,
      ← Y.A_eq_distMatrix hrel k]
    rfl
  krein_band h j hhj := by
    have h1 := one_val_of_le (D := D) (by omega)
    rw [Y.hadamard_mul_E]
    have hk : Y.krein 1 h j = 0 := by
      rcases hhj with hlt | hlt
      · exact hY.1 j 1 h (by rw [h1]; omega)
      · exact hY.2.2.1 j 1 h (by rw [h1]; omega)
    rw [hk, mul_zero, zero_smul]
  krein_ne h j hhj := by
    have h1 := one_val_of_le (D := D) (by omega)
    have hX : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Y.card_pos_of_E_ne_zero hne).ne'
    rw [Y.hadamard_mul_E]
    have hk : Y.krein 1 h j ≠ 0 := by
      rcases hhj with heq | heq
      · exact hY.2.2.2.1 j 1 h (by rw [h1]; omega)
      · exact hY.2.2.2.2.2 j 1 h (by rw [h1]; omega)
    intro h0
    rcases smul_eq_zero.mp h0 with hc | hE
    · rcases mul_eq_zero.mp hc with hc | hc
      · exact one_div_ne_zero hX hc
      · exact hk hc
    · exact hne j hE

/-- The eigenvalues of `A₁` on the `Eᵢ` are the eigenvalues `θᵢ` of the `QPolyData`. -/
theorem pcoef_one_eq_theta (hconn : G.Connected)
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ))
    (hne : ∀ j, Y.E j ≠ 0) (hherm : ∀ j, (Y.E j)ᴴ = Y.E j)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (hY : Y.IsQPolynomial) (x : X) (hD : 3 ≤ D) :
    Y.pcoef 1 = (Y.toQPolyData hconn hrel hne hherm hE0 hY x hD).theta := by
  set Q := Y.toQPolyData hconn hrel hne hherm hE0 hY x hD
  have h1 : ∑ i, Y.pcoef 1 i • Q.E i = ∑ i, Q.theta i • Q.E i := by
    rw [← Q.adj_eq_sum]
    show ∑ i, Y.pcoef 1 i • Y.E i = adj (𝕜 := ℂ) G
    rw [Y.adj_eq_A_one (by omega) hrel, Y.A_def, Y.A_eq 1]
  have h2 : ∑ i, (Y.pcoef 1 i - Q.theta i) • Q.E i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
  funext i
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp Q.linearIndependent_E _ h2 i)

/-- The eigenvalues `θᵢ = p₁(i)` of a `Q`-polynomial distance scheme (diameter `≥ 3`) are
distinct. -/
theorem pcoef_one_injective (hconn : G.Connected)
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ))
    (hne : ∀ j, Y.E j ≠ 0) (hherm : ∀ j, (Y.E j)ᴴ = Y.E j)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (hY : Y.IsQPolynomial) (x : X) (hD : 3 ≤ D) : Function.Injective (Y.pcoef 1) := by
  rw [Y.pcoef_one_eq_theta hconn hrel hne hherm hE0 hY x hD]
  exact QPolyData.theta_injective _

end SchemeData

/-! ## Theorem 29.1 (`aastar`), the `A`-side, in a `Q`-polynomial scheme -/

namespace SchemeData

variable {D : ℕ} (Y : SchemeData X D)

/-- The eigenvalue `θᵢ = p₁(i)` of `A₁` on `EᵢV`, indexed by `ℕ` (`0` past `D`). -/
def eigN (i : ℕ) : ℂ := if h : i ≤ D then Y.pcoef 1 ⟨i, Nat.lt_succ_of_le h⟩ else 0

/-- The dual eigenvalue `θ*ᵢ = q₁(i)`, indexed by `ℕ` (`0` past `D`). -/
def dualEigN (i : ℕ) : ℂ := if h : i ≤ D then Y.qcoef 1 ⟨i, Nat.lt_succ_of_le h⟩ else 0

theorem eigN_of_le {i : ℕ} (h : i ≤ D) : Y.eigN i = Y.pcoef 1 ⟨i, Nat.lt_succ_of_le h⟩ :=
  dif_pos h

theorem dualEigN_of_le {i : ℕ} (h : i ≤ D) :
    Y.dualEigN i = Y.qcoef 1 ⟨i, Nat.lt_succ_of_le h⟩ :=
  dif_pos h

/-- The cubic polynomial of Theorem 29.1 in `A` and `A*`:
`A³A* - A*A³ - (β+1)(A²A*A - AA*A²) - γ(A²A* - A*A²) - δ(AA* - A*A)`. -/
def cubicExpr (A As : Matrix X X ℂ) (β γ δ : ℂ) : Matrix X X ℂ :=
  A ^ 3 * As - As * A ^ 3 - (β + 1) • (A ^ 2 * As * A - A * As * A ^ 2)
    - γ • (A ^ 2 * As - As * A ^ 2) - δ • (A * As - As * A)

/-- Sandwiching the cubic expression between `Eᵢ` and `Eⱼ`:
`Eᵢ C Eⱼ = P(θᵢ, θⱼ) Eᵢ A* Eⱼ`. -/
theorem E_mul_cubicExpr_mul_E (As : Matrix X X ℂ) (β γ δ : ℂ) (i j : Fin (D + 1)) :
    Y.E i * cubicExpr (Y.A 1) As β γ δ * Y.E j
      = (Y.pcoef 1 i ^ 3 - Y.pcoef 1 j ^ 3
          - (β + 1) * (Y.pcoef 1 i ^ 2 * Y.pcoef 1 j - Y.pcoef 1 i * Y.pcoef 1 j ^ 2)
          - γ * (Y.pcoef 1 i ^ 2 - Y.pcoef 1 j ^ 2) - δ * (Y.pcoef 1 i - Y.pcoef 1 j))
        • (Y.E i * (As * Y.E j)) := by
  have hl : ∀ N : Matrix X X ℂ, Y.E i * (Y.A 1 * N) = Y.pcoef 1 i • (Y.E i * N) := fun N => by
    rw [← Matrix.mul_assoc, Y.E_mul_A, Matrix.smul_mul]
  have hr : Y.A 1 * Y.E j = Y.pcoef 1 j • Y.E j := Y.A_mul_E 1 j
  unfold cubicExpr
  simp only [pow_three, sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.smul_mul,
    Matrix.mul_smul, hl, hr, smul_sub, smul_smul]
  module

/-- `EᵢA*Eⱼ ≠ 0` for `|i - j| = 1` in a `Q`-polynomial scheme (Lemma 23.1 and Lemma 22.2). -/
theorem E_mul_dualA_mul_E_ne_zero (hne : ∀ j, Y.E j ≠ 0) (hherm : ∀ j, (Y.E j)ᴴ = Y.E j)
    (hY : Y.IsQPolynomial) (hD : 1 ≤ D) (x : X) {i j : Fin (D + 1)}
    (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    Y.E i * (Y.dualA x 1 * Y.E j) ≠ 0 := by
  have h1 := one_val_of_le (D := D) hD
  obtain ⟨z, hz⟩ := Y.exists_rel_left hne x j
  have hk : ∃ z : X, Y.scheme.rel j x z := ⟨z, (Y.symm j z x).mp hz⟩
  have hv := (Y.vanishing_condition hne hherm x i 1 j hk).2
  have hkr : Y.krein 1 i j ≠ 0 := by
    rcases hij with h | h
    · exact hY.2.2.2.1 j 1 i (by rw [h1]; omega)
    · exact hY.2.2.2.2.2 j 1 i (by rw [h1]; omega)
  intro h0
  rw [← Matrix.mul_assoc] at h0
  exact hkr (hv.mp h0)

/-- The quadratic `θᵢ² - βθᵢθⱼ + θⱼ² - γ(θᵢ + θⱼ) - δ` vanishes for `|i - j| = 1` whenever
`β, γ, δ` satisfy the cubic relation (eq. (aastar)). -/
theorem quadratic_eq_zero (hne : ∀ j, Y.E j ≠ 0) (hherm : ∀ j, (Y.E j)ᴴ = Y.E j)
    (hY : Y.IsQPolynomial) (hD : 1 ≤ D) (x : X) (hθ : Function.Injective (Y.pcoef 1))
    {β γ δ : ℂ} (hcub : cubicExpr (Y.A 1) (Y.dualA x 1) β γ δ = 0) {i : ℕ} (hi : i + 1 ≤ D) :
    Y.eigN i ^ 2 - β * Y.eigN i * Y.eigN (i + 1) + Y.eigN (i + 1) ^ 2
      - γ * (Y.eigN i + Y.eigN (i + 1)) - δ = 0 := by
  have hs := Y.E_mul_cubicExpr_mul_E (Y.dualA x 1) β γ δ ⟨i, by omega⟩ ⟨i + 1, by omega⟩
  rw [hcub, Matrix.mul_zero, Matrix.zero_mul] at hs
  have hM := Y.E_mul_dualA_mul_E_ne_zero hne hherm hY hD x
    (i := ⟨i, by omega⟩) (j := ⟨i + 1, by omega⟩) (Or.inl rfl)
  have hP := (smul_eq_zero.mp hs.symm).resolve_right hM
  rw [Y.eigN_of_le (by omega), Y.eigN_of_le hi]
  set a := Y.pcoef 1 ⟨i, by omega⟩
  set b := Y.pcoef 1 ⟨i + 1, by omega⟩
  have hab : a - b ≠ 0 := by
    intro h
    have := hθ (sub_eq_zero.mp h)
    simp only [Fin.ext_iff] at this
    omega
  have hfac : (a - b) * (a ^ 2 - β * a * b + b ^ 2 - γ * (a + b) - δ) = 0 := by
    linear_combination hP
  exact (mul_eq_zero.mp hfac).resolve_left hab

/-- **Theorem 29.1 (iii)** (`aastar`), the formulas for `β, γ, δ` in the eigenvalues `θᵢ` of
`A`, for a `Q`-polynomial scheme with `A = A₁`, `A* = A*₁(x)`: whenever `β, γ, δ` satisfy the
cubic relation (aastar) `[A, A²A* - βAA*A + A*A² - γ(AA* + A*A) - δA*] = 0`,

* (beta) `β(θ_{i+1} - θ_{i+2}) = θᵢ - θ_{i+1} + θ_{i+2} - θ_{i+3}` (`0 ≤ i ≤ D-3`);
* (gamma1) `γ = θᵢ - βθ_{i+1} + θ_{i+2}` (`0 ≤ i ≤ D-2`);
* (delta) `δ = θᵢ² - βθᵢθ_{i+1} + θ_{i+1}² - γ(θᵢ + θ_{i+1})` (`0 ≤ i ≤ D-1`).

In particular `β, γ, δ` are uniquely determined when `D ≥ 3` (`aastar_unique`).  Differences
from the notes: the setting is a `Q`-polynomial scheme (not an abstract pair `A, A*` over a
field); (beta) is division-free; the eigenvalues `θᵢ = p₁(i)` are assumed distinct (`hθ`, true
for distance schemes, `pcoef_one_injective`). -/
theorem aastar_formulas (hne : ∀ j, Y.E j ≠ 0) (hherm : ∀ j, (Y.E j)ᴴ = Y.E j)
    (hY : Y.IsQPolynomial) (hD : 1 ≤ D) (x : X) (hθ : Function.Injective (Y.pcoef 1))
    {β γ δ : ℂ} (hcub : cubicExpr (Y.A 1) (Y.dualA x 1) β γ δ = 0) :
    (∀ i : ℕ, i + 3 ≤ D → β * (Y.eigN (i + 1) - Y.eigN (i + 2))
        = Y.eigN i - Y.eigN (i + 1) + Y.eigN (i + 2) - Y.eigN (i + 3)) ∧
    (∀ i : ℕ, i + 2 ≤ D → γ = Y.eigN i - β * Y.eigN (i + 1) + Y.eigN (i + 2)) ∧
    (∀ i : ℕ, i + 1 ≤ D → δ = Y.eigN i ^ 2 - β * Y.eigN i * Y.eigN (i + 1) + Y.eigN (i + 1) ^ 2
        - γ * (Y.eigN i + Y.eigN (i + 1))) := by
  have hq := fun {i : ℕ} (hi : i + 1 ≤ D) => Y.quadratic_eq_zero hne hherm hY hD x hθ hcub hi
  have hgam : ∀ i : ℕ, i + 2 ≤ D → γ = Y.eigN i - β * Y.eigN (i + 1) + Y.eigN (i + 2) := by
    intro i hi
    have h1 := hq (i := i) (by omega)
    have h2 := hq (i := i + 1) hi
    rw [show i + 1 + 1 = i + 2 by omega] at h2
    have hne2 : Y.eigN i - Y.eigN (i + 2) ≠ 0 := by
      rw [Y.eigN_of_le (by omega), Y.eigN_of_le hi]
      intro h
      have := hθ (sub_eq_zero.mp h)
      simp only [Fin.ext_iff] at this
      omega
    have hfac : (Y.eigN i - Y.eigN (i + 2))
        * (Y.eigN i - β * Y.eigN (i + 1) + Y.eigN (i + 2) - γ) = 0 := by
      linear_combination h1 - h2
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne2)).symm
  refine ⟨fun i hi => ?_, hgam, fun i hi => ?_⟩
  · have h1 := hgam i (by omega)
    have h2 := hgam (i + 1) (by omega)
    rw [show i + 1 + 1 = i + 2 by omega, show i + 1 + 2 = i + 3 by omega] at h2
    linear_combination h1 - h2
  · linear_combination -(hq hi)

/-- **Theorem 29.1**, "in particular": for `D ≥ 3` the scalars `β, γ, δ` of the cubic
relation (aastar) are uniquely determined (by `A`, `A*` and the ordering of the
idempotents). -/
theorem aastar_unique (hne : ∀ j, Y.E j ≠ 0) (hherm : ∀ j, (Y.E j)ᴴ = Y.E j)
    (hY : Y.IsQPolynomial) (hD : 3 ≤ D) (x : X) (hθ : Function.Injective (Y.pcoef 1))
    {β γ δ β' γ' δ' : ℂ} (hcub : cubicExpr (Y.A 1) (Y.dualA x 1) β γ δ = 0)
    (hcub' : cubicExpr (Y.A 1) (Y.dualA x 1) β' γ' δ' = 0) :
    β = β' ∧ γ = γ' ∧ δ = δ' := by
  obtain ⟨hb, hg, hd⟩ := Y.aastar_formulas hne hherm hY (by omega) x hθ hcub
  obtain ⟨hb', hg', hd'⟩ := Y.aastar_formulas hne hherm hY (by omega) x hθ hcub'
  have hne12 : Y.eigN 1 - Y.eigN 2 ≠ 0 := by
    rw [Y.eigN_of_le (by omega), Y.eigN_of_le (by omega)]
    intro h
    have := hθ (sub_eq_zero.mp h)
    simp only [Fin.ext_iff] at this
    omega
  have hβ : β = β' := by
    have h1 := hb 0 (by omega)
    have h2 := hb' 0 (by omega)
    have : (β - β') * (Y.eigN 1 - Y.eigN 2) = 0 := by
      simp only [zero_add] at h1 h2
      linear_combination h1 - h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne12)
  have hγ : γ = γ' := by
    rw [hg 0 (by omega), hg' 0 (by omega), hβ]
  refine ⟨hβ, hγ, ?_⟩
  rw [hd 0 (by omega), hd' 0 (by omega), hβ, hγ]

end SchemeData

/-! ## The cubic relation and Corollary 26.1 in the scheme idiom -/

namespace SchemeData

variable {D : ℕ} (Y : SchemeData X D) {G : SimpleGraph X}

theorem thetaNat_toDRGData_eq (hconn : G.Connected)
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ))
    (hnd : ∀ i, ∃ x y, Y.scheme.rel i x y) (hherm : ∀ j, (Y.E j)ᴴ = Y.E j) (x : X)
    (hD : 3 ≤ D) (k : ℕ) : (Y.toDRGData hconn hrel hnd x hD).thetaNat k = Y.dualEigN k := by
  by_cases hk : k ≤ D
  · rw [Y.dualEigN_of_le hk, ← Y.thetaNat_toDRGData hconn hrel hnd hherm x hD ⟨k, _⟩]
  · rw [DRGData.thetaNat_of_gt (by omega), dualEigN, dif_neg hk]

/-- **Theorem 29.1 (ii)**, eq. (aastar), and eq. (betastar), for a `Q`-polynomial distance
scheme of diameter `D ≥ 3`: there are `β, γ, δ` with `β + 1 ≠ 0`,
`β(θ*_{i+1} - θ*_{i+2}) = θ*ᵢ - θ*_{i+1} + θ*_{i+2} - θ*_{i+3}` (`0 ≤ i ≤ D-3`) and
`A³A* - A*A³ - (β+1)(A²A*A - AA*A²) - γ(A²A* - A*A²) - δ(AA* - A*A) = 0` for `A = A₁`,
`A* = A*₁(x)`.  (Obtained from `QPolyData.cubic_relation` through `toQPolyData`.) -/
theorem cubic_relation_scheme (hconn : G.Connected)
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ))
    (hne : ∀ j, Y.E j ≠ 0) (hherm : ∀ j, (Y.E j)ᴴ = Y.E j)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (hY : Y.IsQPolynomial) (x : X) (hD : 3 ≤ D) :
    ∃ β γ δ : ℂ, β + 1 ≠ 0 ∧
      (∀ i : ℕ, i + 3 ≤ D → β * (Y.dualEigN (i + 1) - Y.dualEigN (i + 2))
        = Y.dualEigN i - Y.dualEigN (i + 1) + Y.dualEigN (i + 2) - Y.dualEigN (i + 3)) ∧
      cubicExpr (Y.A 1) (Y.dualA x 1) β γ δ = 0 := by
  obtain ⟨β, γ, δ, hβ1, hrec, hcub⟩ :=
    (Y.toQPolyData hconn hrel hne hherm hE0 hY x hD).cubic_relation
  refine ⟨β, γ, δ, hβ1, fun i hi => ?_, ?_⟩
  · have h := hrec i hi
    simp only [Y.thetaNat_toDRGData_eq hconn hrel (Y.rel_exists_of_E_ne_zero hne) hherm x hD]
      at h
    exact h
  · rw [← Y.adj_eq_A_one (by omega) hrel,
      ← Y.Astar_toDRGData hconn hrel (Y.rel_exists_of_E_ne_zero hne) hherm x hD]
    exact hcub

/-- **Corollary 26.1** (`beta`), division-free.  For a `P`-polynomial (distance scheme of a
connected graph, `hrel`) and `Q`-polynomial scheme with dual eigenvalues `θ*ᵢ = q₁(i)`, there
is `β` with `β(θ*_{i+1} - θ*_{i+2}) = θ*ᵢ - θ*_{i+1} + θ*_{i+2} - θ*_{i+3}` for all
`0 ≤ i ≤ D-3`.  The notes' quotient form is `beta_ratio_independent`.  The proof goes through
Theorem 29.1 (`QPolyData.cubic_relation`) rather than the balanced set condition. -/
theorem beta_independent (hconn : G.Connected)
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ))
    (hne : ∀ j, Y.E j ≠ 0) (hherm : ∀ j, (Y.E j)ᴴ = Y.E j)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (hY : Y.IsQPolynomial) :
    ∃ β : ℂ, ∀ i : ℕ, i + 3 ≤ D → β * (Y.dualEigN (i + 1) - Y.dualEigN (i + 2))
        = Y.dualEigN i - Y.dualEigN (i + 1) + Y.dualEigN (i + 2) - Y.dualEigN (i + 3) := by
  by_cases hD : 3 ≤ D
  · obtain ⟨x⟩ : Nonempty X := Fintype.card_pos_iff.mp (Y.card_pos_of_E_ne_zero hne)
    obtain ⟨β, -, -, -, hβ, -⟩ := Y.cubic_relation_scheme hconn hrel hne hherm hE0 hY x hD
    exact ⟨β, hβ⟩
  · exact ⟨0, fun i hi => absurd hi (by omega)⟩

/-- **Corollary 26.1** (`beta`), the notes' form: the quotient
`(θ*ᵢ - θ*_{i+1} + θ*_{i+2} - θ*_{i+3}) / (θ*_{i+1} - θ*_{i+2})` does not depend on
`i` (`0 ≤ i ≤ D-3`). -/
theorem beta_ratio_independent (hconn : G.Connected)
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ))
    (hne : ∀ j, Y.E j ≠ 0) (hherm : ∀ j, (Y.E j)ᴴ = Y.E j)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (hY : Y.IsQPolynomial) {i j : ℕ} (hi : i + 3 ≤ D) (hj : j + 3 ≤ D) :
    (Y.dualEigN i - Y.dualEigN (i + 1) + Y.dualEigN (i + 2) - Y.dualEigN (i + 3))
        / (Y.dualEigN (i + 1) - Y.dualEigN (i + 2))
      = (Y.dualEigN j - Y.dualEigN (j + 1) + Y.dualEigN (j + 2) - Y.dualEigN (j + 3))
        / (Y.dualEigN (j + 1) - Y.dualEigN (j + 2)) := by
  obtain ⟨β, hβ⟩ := Y.beta_independent hconn hrel hne hherm hE0 hY
  have hinj := Y.qcoef_one_injective_of_qPolynomial (by omega) hne hherm hE0 hY
  have hden : ∀ k : ℕ, k + 3 ≤ D → Y.dualEigN (k + 1) - Y.dualEigN (k + 2) ≠ 0 := by
    intro k hk h
    rw [Y.dualEigN_of_le (by omega), Y.dualEigN_of_le (by omega)] at h
    have := hinj (sub_eq_zero.mp h)
    simp only [Fin.ext_iff] at this
    omega
  rw [← hβ i hi, ← hβ j hj, mul_div_assoc, div_self (hden i hi), mul_div_assoc,
    div_self (hden j hj)]

/-- **Theorem 29.1 (iii)** for a `Q`-polynomial distance scheme (diameter `D ≥ 3`): the
`β, γ, δ` of the cubic relation satisfy (beta), (gamma1), (delta) in the eigenvalues
`θᵢ = p₁(i)`, besides (betastar). -/
theorem aastar_formulas_of_hrel (hconn : G.Connected)
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ))
    (hne : ∀ j, Y.E j ≠ 0) (hherm : ∀ j, (Y.E j)ᴴ = Y.E j)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (hY : Y.IsQPolynomial) (x : X) (hD : 3 ≤ D) :
    ∃ β γ δ : ℂ, β + 1 ≠ 0 ∧ cubicExpr (Y.A 1) (Y.dualA x 1) β γ δ = 0 ∧
      (∀ i : ℕ, i + 3 ≤ D → β * (Y.dualEigN (i + 1) - Y.dualEigN (i + 2))
        = Y.dualEigN i - Y.dualEigN (i + 1) + Y.dualEigN (i + 2) - Y.dualEigN (i + 3)) ∧
      (∀ i : ℕ, i + 3 ≤ D → β * (Y.eigN (i + 1) - Y.eigN (i + 2))
        = Y.eigN i - Y.eigN (i + 1) + Y.eigN (i + 2) - Y.eigN (i + 3)) ∧
      (∀ i : ℕ, i + 2 ≤ D → γ = Y.eigN i - β * Y.eigN (i + 1) + Y.eigN (i + 2)) ∧
      (∀ i : ℕ, i + 1 ≤ D → δ = Y.eigN i ^ 2 - β * Y.eigN i * Y.eigN (i + 1)
        + Y.eigN (i + 1) ^ 2 - γ * (Y.eigN i + Y.eigN (i + 1))) := by
  obtain ⟨β, γ, δ, hβ1, hrec, hcub⟩ := Y.cubic_relation_scheme hconn hrel hne hherm hE0 hY x hD
  obtain ⟨h1, h2, h3⟩ := Y.aastar_formulas hne hherm hY (by omega) x
    (Y.pcoef_one_injective hconn hrel hne hherm hE0 hY x hD) hcub
  exact ⟨β, γ, δ, hβ1, hcub, hrec, h1, h2, h3⟩

end SchemeData

/-! ## Lemma 30.1, Corollary 30.1 (ii), (iv), Theorem 30.1 (ii) -/

namespace DRGData

variable {G : SimpleGraph X} {x : X} {D : ℕ} {Y : DRGData G x D}

/-- The scalar `e⁺ᵢ = (θ*_{i-1} - (β+2)θ*ᵢ + (β+1)θ*_{i+1}) / (θ*_{i-1} - θ*ᵢ)` of
Theorem 30.1 (iii). -/
def ePlus (Y : DRGData G x D) (β : ℂ) (i : ℕ) : ℂ :=
  (Y.thetaNat (i - 1) - (β + 2) * Y.thetaNat i + (β + 1) * Y.thetaNat (i + 1))
    / (Y.thetaNat (i - 1) - Y.thetaNat i)

/-- The scalar `e⁻ᵢ = (-(β+1)θ*_{i-2} + (β+2)θ*_{i-1} - θ*ᵢ) / (θ*_{i-1} - θ*ᵢ)` of
Theorem 30.1 (iii). -/
def eMinus (Y : DRGData G x D) (β : ℂ) (i : ℕ) : ℂ :=
  (-(β + 1) * Y.thetaNat (i - 2) + (β + 2) * Y.thetaNat (i - 1) - Y.thetaNat i)
    / (Y.thetaNat (i - 1) - Y.thetaNat i)

/-- The scalar `g⁺ᵢ = (θ*_{i-2} - (β+1)θ*_{i-1} + βθ*ᵢ) / (θ*_{i-2} - θ*ᵢ)` of
Theorem 30.1 (i). -/
def gPlus (Y : DRGData G x D) (β : ℂ) (i : ℕ) : ℂ :=
  (Y.thetaNat (i - 2) - (β + 1) * Y.thetaNat (i - 1) + β * Y.thetaNat i)
    / (Y.thetaNat (i - 2) - Y.thetaNat i)

/-- The scalar `g⁻ᵢ = (-βθ*_{i-2} + (β+1)θ*_{i-1} - θ*ᵢ) / (θ*_{i-2} - θ*ᵢ)` of
Theorem 30.1 (i). -/
def gMinus (Y : DRGData G x D) (β : ℂ) (i : ℕ) : ℂ :=
  (-β * Y.thetaNat (i - 2) + (β + 1) * Y.thetaNat (i - 1) - Y.thetaNat i)
    / (Y.thetaNat (i - 2) - Y.thetaNat i)

/-- **Lemma 30.1** (`epm-gpm`), numerator of `e⁻ᵢ`:
`-(β+1)θ*_{i-2} + (β+2)θ*_{i-1} - θ*ᵢ = θ*_{i-1} - θ*_{i-3}` for `3 ≤ i ≤ D`. -/
theorem eMinus_num_eq (β : ℂ) (hβ : ∀ i : ℕ, i + 3 ≤ D → β * (Y.thetaNat (i + 1) - Y.thetaNat (i + 2))
      = Y.thetaNat i - Y.thetaNat (i + 1) + Y.thetaNat (i + 2) - Y.thetaNat (i + 3))
    {i : ℕ} (hi : 3 ≤ i) (hiD : i ≤ D) :
    -(β + 1) * Y.thetaNat (i - 2) + (β + 2) * Y.thetaNat (i - 1) - Y.thetaNat i
      = Y.thetaNat (i - 1) - Y.thetaNat (i - 3) := by
  have h := hβ (i - 3) (by omega)
  rw [show i - 3 + 1 = i - 2 by omega, show i - 3 + 2 = i - 1 by omega,
    show i - 3 + 3 = i by omega] at h
  linear_combination -h

/-- **Lemma 30.1** (`epm-gpm`), numerator of `g⁻ᵢ`:
`-βθ*_{i-2} + (β+1)θ*_{i-1} - θ*ᵢ = θ*_{i-2} - θ*_{i-3}` for `3 ≤ i ≤ D`. -/
theorem gMinus_num_eq (β : ℂ) (hβ : ∀ i : ℕ, i + 3 ≤ D → β * (Y.thetaNat (i + 1) - Y.thetaNat (i + 2))
      = Y.thetaNat i - Y.thetaNat (i + 1) + Y.thetaNat (i + 2) - Y.thetaNat (i + 3))
    {i : ℕ} (hi : 3 ≤ i) (hiD : i ≤ D) :
    -β * Y.thetaNat (i - 2) + (β + 1) * Y.thetaNat (i - 1) - Y.thetaNat i
      = Y.thetaNat (i - 2) - Y.thetaNat (i - 3) := by
  have h := hβ (i - 3) (by omega)
  rw [show i - 3 + 1 = i - 2 by omega, show i - 3 + 2 = i - 1 by omega,
    show i - 3 + 3 = i by omega] at h
  linear_combination -h

/-- **Lemma 30.1** (`epm-gpm`), all four formulas in the notes' quotient form:
`e⁺ᵢ = (θ*ᵢ - θ*_{i+2})/(θ*ᵢ - θ*_{i-1})` (`1 ≤ i ≤ D-2`),
`e⁻ᵢ = (θ*_{i-1} - θ*_{i-3})/(θ*_{i-1} - θ*ᵢ)` (`3 ≤ i ≤ D`),
`g⁺ᵢ = (θ*ᵢ - θ*_{i+1})/(θ*ᵢ - θ*_{i-2})` (`2 ≤ i ≤ D-1`),
`g⁻ᵢ = (θ*_{i-2} - θ*_{i-3})/(θ*_{i-2} - θ*ᵢ)` (`3 ≤ i ≤ D`).
`β` is any scalar with (betastar); `QPolyData.cubic_relation` supplies one. -/
theorem epm_gpm (β : ℂ) (hβ : ∀ i : ℕ, i + 3 ≤ D → β * (Y.thetaNat (i + 1) - Y.thetaNat (i + 2))
      = Y.thetaNat i - Y.thetaNat (i + 1) + Y.thetaNat (i + 2) - Y.thetaNat (i + 3)) :
    (∀ i : ℕ, 1 ≤ i → i + 2 ≤ D →
      Y.ePlus β i = (Y.thetaNat i - Y.thetaNat (i + 2)) / (Y.thetaNat i - Y.thetaNat (i - 1))) ∧
    (∀ i : ℕ, 3 ≤ i → i ≤ D →
      Y.eMinus β i = (Y.thetaNat (i - 1) - Y.thetaNat (i - 3))
        / (Y.thetaNat (i - 1) - Y.thetaNat i)) ∧
    (∀ i : ℕ, 2 ≤ i → i + 1 ≤ D →
      Y.gPlus β i = (Y.thetaNat i - Y.thetaNat (i + 1)) / (Y.thetaNat i - Y.thetaNat (i - 2))) ∧
    (∀ i : ℕ, 3 ≤ i → i ≤ D →
      Y.gMinus β i = (Y.thetaNat (i - 2) - Y.thetaNat (i - 3))
        / (Y.thetaNat (i - 2) - Y.thetaNat i)) := by
  refine ⟨fun i hi hiD => ?_, fun i hi hiD => ?_, fun i hi hiD => ?_, fun i hi hiD => ?_⟩
  · have h := a3_eq β hβ hi hiD
    rw [ePlus, ← neg_div_neg_eq]
    congr 1
    · linear_combination h
    · ring
  · rw [eMinus, eMinus_num_eq β hβ hi hiD]
  · have h := c3_eq β hβ hi hiD
    rw [gPlus, ← neg_div_neg_eq]
    congr 1
    · linear_combination h
    · ring
  · rw [gMinus, gMinus_num_eq β hβ hi hiD]

/-- **Lemma 30.1** (`epm-gpm`), "in particular": `e±ᵢ, g±ᵢ ≠ 0` on the stated ranges, when the
`θ*ᵢ` are distinct. -/
theorem epm_gpm_ne_zero (β : ℂ) (hβ : ∀ i : ℕ, i + 3 ≤ D → β * (Y.thetaNat (i + 1) - Y.thetaNat (i + 2))
      = Y.thetaNat i - Y.thetaNat (i + 1) + Y.thetaNat (i + 2) - Y.thetaNat (i + 3))
    (hθ : Function.Injective Y.thetaStar) :
    (∀ i : ℕ, 1 ≤ i → i + 2 ≤ D → Y.ePlus β i ≠ 0) ∧
    (∀ i : ℕ, 3 ≤ i → i ≤ D → Y.eMinus β i ≠ 0) ∧
    (∀ i : ℕ, 2 ≤ i → i + 1 ≤ D → Y.gPlus β i ≠ 0) ∧
    (∀ i : ℕ, 3 ≤ i → i ≤ D → Y.gMinus β i ≠ 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := epm_gpm (Y := Y) β hβ
  refine ⟨fun i hi hiD => ?_, fun i hi hiD => ?_, fun i hi hiD => ?_, fun i hi hiD => ?_⟩
  · rw [h1 i hi hiD]
    exact div_ne_zero (thetaNat_sub_ne_zero hθ (by omega) (by omega) hiD)
      (thetaNat_sub_ne_zero hθ (by omega) (by omega) (by omega))
  · rw [h2 i hi hiD]
    exact div_ne_zero (thetaNat_sub_ne_zero hθ (by omega) (by omega) (by omega))
      (thetaNat_sub_ne_zero hθ (by omega) (by omega) hiD)
  · rw [h3 i hi hiD]
    exact div_ne_zero (thetaNat_sub_ne_zero hθ (by omega) (by omega) hiD)
      (thetaNat_sub_ne_zero hθ (by omega) (by omega) (by omega))
  · rw [h4 i hi hiD]
    exact div_ne_zero (thetaNat_sub_ne_zero hθ (by omega) (by omega) (by omega))
      (thetaNat_sub_ne_zero hθ (by omega) (by omega) hiD)

/-- **Corollary 30.1 (ii)**, explicit form: for `1 ≤ j`, `j + 2 ≤ D`, with `c = θ*_{j+2} - θ*_j`,
`c₃ = c - (β+1)(θ*_{j+2} - θ*_{j+1})` and `c₁ = θ*_{j-1} - θ*_j ≠ 0`,
`R²F E*_j = c₁⁻¹ (-c RFR E*_j - c₃ FR² E*_j + γc R² E*_j)`. -/
theorem raising_sq_mul_flat_eq (β γ δ : ℂ) (hcub : adj (𝕜 := ℂ) G ^ 3 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 3
      - (β + 1) • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar * adj (𝕜 := ℂ) G
          - adj (𝕜 := ℂ) G * Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - γ • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - δ • (adj (𝕜 := ℂ) G * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G) = 0)
    (hβ : ∀ i : ℕ, i + 3 ≤ D → β * (Y.thetaNat (i + 1) - Y.thetaNat (i + 2))
      = Y.thetaNat i - Y.thetaNat (i + 1) + Y.thetaNat (i + 2) - Y.thetaNat (i + 3))
    (hθ : Function.Injective Y.thetaStar) {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 2 ≤ D) :
    raising (𝕜 := ℂ) G x D ^ 2 * flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j
      = (Y.thetaNat (j - 1) - Y.thetaNat j)⁻¹ •
          (-((Y.thetaNat (j + 2) - Y.thetaNat j) • (raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D
              * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j))
            - ((Y.thetaNat (j + 2) - Y.thetaNat j)
                - (β + 1) * (Y.thetaNat (j + 2) - Y.thetaNat (j + 1)))
                • (flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j)
            + (γ * (Y.thetaNat (j + 2) - Y.thetaNat j))
                • (raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j)) := by
  have h := rfl_relation_i_transpose β γ δ hcub (i := j + 2) (by omega)
  have hc1 : (Y.thetaNat (j + 2) - Y.thetaNat (j + 2 - 2))
      - (β + 1) * (Y.thetaNat (j + 2 - 1) - Y.thetaNat (j + 2 - 2))
      = Y.thetaNat (j - 1) - Y.thetaNat j := by
    have := gMinus_num_eq β hβ (i := j + 2) (by omega) hj
    rw [show j + 2 - 3 = j - 1 by omega] at this
    simp only [Nat.add_sub_cancel] at this ⊢
    linear_combination -this
  have he : Y.thetaNat (j - 1) - Y.thetaNat j ≠ 0 :=
    thetaNat_sub_ne_zero hθ (by omega) (by omega) (by omega)
  rw [hc1] at h
  rw [Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega] at h
  simp only [add_mul, sub_mul, smul_mul_assoc] at h
  have h2 : (Y.thetaNat (j - 1) - Y.thetaNat j)
        • (raising (𝕜 := ℂ) G x D ^ 2 * flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j)
      = -((Y.thetaNat (j + 2) - Y.thetaNat j) • (raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D
              * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j))
            - ((Y.thetaNat (j + 2) - Y.thetaNat j)
                - (β + 1) * (Y.thetaNat (j + 2) - Y.thetaNat (j + 1)))
                • (flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j)
            + (γ * (Y.thetaNat (j + 2) - Y.thetaNat j))
                • (raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j) := by
    rw [← sub_eq_zero, ← h]
    module
  rw [← h2, smul_smul, inv_mul_cancel₀ he, one_smul]

/-- **Corollary 30.1 (ii)** (notes' range `1 ≤ j ≤ D - 2`):
`R²F E*_j ∈ Span(RFR E*_j, FR² E*_j, R² E*_j)`. -/
theorem raising_sq_mul_flat_mem_span (β γ δ : ℂ) (hcub : adj (𝕜 := ℂ) G ^ 3 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 3
      - (β + 1) • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar * adj (𝕜 := ℂ) G
          - adj (𝕜 := ℂ) G * Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - γ • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - δ • (adj (𝕜 := ℂ) G * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G) = 0)
    (hβ : ∀ i : ℕ, i + 3 ≤ D → β * (Y.thetaNat (i + 1) - Y.thetaNat (i + 2))
      = Y.thetaNat i - Y.thetaNat (i + 1) + Y.thetaNat (i + 2) - Y.thetaNat (i + 3))
    (hθ : Function.Injective Y.thetaStar) {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 2 ≤ D) :
    raising (𝕜 := ℂ) G x D ^ 2 * flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j ∈ Submodule.span ℂ
      ({raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j,
        flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j,
        raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j} : Set (Matrix X X ℂ)) := by
  rw [raising_sq_mul_flat_eq β γ δ hcub hβ hθ hj1 hj]
  tridiag_span

/-- **Corollary 30.1 (iv)**, explicit form: for `2 ≤ j`, `j + 1 ≤ D`, with `c = θ*_{j+1} - θ*_j`,
`a₂ = c - (β+1)(θ*_j - θ*_{j+1})`, `a₃ = c - (β+1)(θ*_{j+2} - θ*_{j+1})` and
`a₁ = θ*_{j-2} - θ*_j ≠ 0`,
`R²L E*_j = a₁⁻¹ (-a₂ RLR - a₃ LR² - c F²R + βc FRF - c RF² + γc FR + γc RF + δc R) E*_j`. -/
theorem raising_sq_mul_lowering_eq (β γ δ : ℂ) (hcub : adj (𝕜 := ℂ) G ^ 3 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 3
      - (β + 1) • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar * adj (𝕜 := ℂ) G
          - adj (𝕜 := ℂ) G * Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - γ • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - δ • (adj (𝕜 := ℂ) G * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G) = 0)
    (hβ : ∀ i : ℕ, i + 3 ≤ D → β * (Y.thetaNat (i + 1) - Y.thetaNat (i + 2))
      = Y.thetaNat i - Y.thetaNat (i + 1) + Y.thetaNat (i + 2) - Y.thetaNat (i + 3))
    (hθ : Function.Injective Y.thetaStar) {j : ℕ} (hj2 : 2 ≤ j) (hj : j + 1 ≤ D) :
    raising (𝕜 := ℂ) G x D ^ 2 * lowering (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j
      = (Y.thetaNat (j - 2) - Y.thetaNat j)⁻¹ •
          (-(((Y.thetaNat (j + 1) - Y.thetaNat j)
                - (β + 1) * (Y.thetaNat j - Y.thetaNat (j + 1)))
                • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D
                  * subconst (𝕜 := ℂ) G x j))
            - ((Y.thetaNat (j + 1) - Y.thetaNat j)
                - (β + 1) * (Y.thetaNat (j + 2) - Y.thetaNat (j + 1)))
                • (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j)
            - (Y.thetaNat (j + 1) - Y.thetaNat j)
                • (flat (𝕜 := ℂ) G x D ^ 2 * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j)
            + (β * (Y.thetaNat (j + 1) - Y.thetaNat j))
                • (flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D
                  * subconst (𝕜 := ℂ) G x j)
            - (Y.thetaNat (j + 1) - Y.thetaNat j)
                • (raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j)
            + (γ * (Y.thetaNat (j + 1) - Y.thetaNat j))
                • (flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j)
            + (γ * (Y.thetaNat (j + 1) - Y.thetaNat j))
                • (raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j)
            + (δ * (Y.thetaNat (j + 1) - Y.thetaNat j))
                • (raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j)) := by
  have h := rfl_relation_iii_transpose β γ δ hcub (i := j + 1) (by omega)
  have ha1 : (Y.thetaNat (j + 1) - Y.thetaNat (j + 1 - 1))
      - (β + 1) * (Y.thetaNat (j + 1 - 1) - Y.thetaNat (j + 1 - 2))
      = Y.thetaNat (j - 2) - Y.thetaNat j := by
    have := eMinus_num_eq β hβ (i := j + 1) (by omega) hj
    rw [show j + 1 - 3 = j - 2 by omega] at this
    simp only [Nat.add_sub_cancel] at this ⊢
    linear_combination -this
  have he : Y.thetaNat (j - 2) - Y.thetaNat j ≠ 0 :=
    thetaNat_sub_ne_zero hθ (by omega) (by omega) (by omega)
  rw [ha1] at h
  rw [Nat.add_sub_cancel, show j + 1 + 1 = j + 2 by omega] at h
  simp only [add_mul, sub_mul, smul_mul_assoc, smul_add] at h
  have h2 : (Y.thetaNat (j - 2) - Y.thetaNat j)
        • (raising (𝕜 := ℂ) G x D ^ 2 * lowering (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j)
      = -(((Y.thetaNat (j + 1) - Y.thetaNat j)
                - (β + 1) * (Y.thetaNat j - Y.thetaNat (j + 1)))
                • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D
                  * subconst (𝕜 := ℂ) G x j))
            - ((Y.thetaNat (j + 1) - Y.thetaNat j)
                - (β + 1) * (Y.thetaNat (j + 2) - Y.thetaNat (j + 1)))
                • (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j)
            - (Y.thetaNat (j + 1) - Y.thetaNat j)
                • (flat (𝕜 := ℂ) G x D ^ 2 * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j)
            + (β * (Y.thetaNat (j + 1) - Y.thetaNat j))
                • (flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D
                  * subconst (𝕜 := ℂ) G x j)
            - (Y.thetaNat (j + 1) - Y.thetaNat j)
                • (raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j)
            + (γ * (Y.thetaNat (j + 1) - Y.thetaNat j))
                • (flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j)
            + (γ * (Y.thetaNat (j + 1) - Y.thetaNat j))
                • (raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j)
            + (δ * (Y.thetaNat (j + 1) - Y.thetaNat j))
                • (raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j) := by
    rw [← sub_eq_zero, ← h]
    module
  rw [← h2, smul_smul, inv_mul_cancel₀ he, one_smul]

/-- `R E*_D = 0`: the raising map kills the last subconstituent. -/
theorem raising_mul_subconst_last :
    raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x D = 0 := by
  rw [raising, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h : i ≠ D := by rw [Finset.mem_range] at hi; omega
  rw [Matrix.mul_assoc, subconst_mul_subconst, ite_eq_right h, Matrix.mul_zero]

/-- **Corollary 30.1 (iv)** on the range `2 ≤ j ≤ D`:
`R²L E*_j ∈ Span(RLR E*_j, LR² E*_j, F²R E*_j, FRF E*_j, RF² E*_j, RF E*_j, FR E*_j, R E*_j)`.

This is the notes' range since notes commit 8638e9c (before, they stated `1 ≤ j ≤ D`), and the
reason for excluding `j = 1` is the Note added there.  For `j = 1` the coefficient of `R²L E*_1` in the transposed
Theorem 30.1 (iii) is the numerator of `e⁻₂`, which Lemma 30.1 does not cover and which can
vanish: for the `7`-cycle (`D = 3`, `Q`-polynomial with `θ*ᵢ = 2cos(2πi/7)`) one has
`θ*_{-1} = θ*_1`, hence `e⁻₂ = 0`, and indeed `R²L E*_1` (sending `ê₁, ê₆` to `ê₂ + ê₅`) is not in
the span, which there reduces to `Span(R E*_1)` (`ê₁ ↦ ê₂`, `ê₆ ↦ ê₅`).  That counterexample is
not formalized here: the combinatorial computation is elementary, but to refute the `j = 1`
case of this statement one must also supply its hypotheses for `C₇` (a `DRGData` and the cubic
relation with the irrational dual eigenvalues `2cos(2πi/7)`). -/
theorem raising_sq_mul_lowering_mem_span (β γ δ : ℂ) (hcub : adj (𝕜 := ℂ) G ^ 3 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 3
      - (β + 1) • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar * adj (𝕜 := ℂ) G
          - adj (𝕜 := ℂ) G * Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - γ • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - δ • (adj (𝕜 := ℂ) G * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G) = 0)
    (hβ : ∀ i : ℕ, i + 3 ≤ D → β * (Y.thetaNat (i + 1) - Y.thetaNat (i + 2))
      = Y.thetaNat i - Y.thetaNat (i + 1) + Y.thetaNat (i + 2) - Y.thetaNat (i + 3))
    (hθ : Function.Injective Y.thetaStar) {j : ℕ} (hj2 : 2 ≤ j) (hj : j ≤ D) :
    raising (𝕜 := ℂ) G x D ^ 2 * lowering (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j ∈ Submodule.span ℂ
      ({raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j,
        lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j,
        flat (𝕜 := ℂ) G x D ^ 2 * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j,
        flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j,
        raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j,
        raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j,
        flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j,
        raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j} : Set (Matrix X X ℂ)) := by
  rcases Nat.lt_or_ge j D with hlt | hge
  · rw [raising_sq_mul_lowering_eq β γ δ hcub hβ hθ hj2 (by omega)]
    tridiag_span
  · have hjD : j = D := le_antisymm hj hge
    have hL := lowering_mul_subconst_block (G := G) (x := x) (D := D) D
    have hR := push_R (G := G) (x := x) (D := D) (D - 1)
      (lowering (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x D)
    rw [show D - 1 + 1 = D by omega] at hR
    have h0 : raising (𝕜 := ℂ) G x D ^ 2 * lowering (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x D
        = 0 := by
      calc raising (𝕜 := ℂ) G x D ^ 2 * lowering (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x D
          = raising (𝕜 := ℂ) G x D * (raising (𝕜 := ℂ) G x D
              * (lowering (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x D)) := by
            rw [sq]; simp only [Matrix.mul_assoc]
        _ = raising (𝕜 := ℂ) G x D * (raising (𝕜 := ℂ) G x D * (subconst (𝕜 := ℂ) G x (D - 1)
              * (lowering (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x D))) := by rw [← hL]
        _ = raising (𝕜 := ℂ) G x D * (subconst (𝕜 := ℂ) G x D * (raising (𝕜 := ℂ) G x D
              * subconst (𝕜 := ℂ) G x (D - 1)
              * (lowering (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x D))) := by rw [hR]
        _ = 0 := by rw [← Matrix.mul_assoc, raising_mul_subconst_last, Matrix.zero_mul]
    rw [hjD, h0]
    exact Submodule.zero_mem _

/-- The level-`i` squeeze `E*ᵢ(A²A*A - AA*A²)E*ᵢ` in terms of `R, F, L`:
`((θ*_{i+1} - θ*ᵢ)(FLR - LRF) + (θ*_{i-1} - θ*ᵢ)(FRL - RLF)) E*ᵢ` (HS memo to
Theorem 30.1 (ii); for `i = 0` the `ℕ`-subtraction is harmless since `L E*₀ = 0`). -/
theorem squeeze_eq (i : ℕ) :
    subconst (𝕜 := ℂ) G x i * (adj (𝕜 := ℂ) G * adj (𝕜 := ℂ) G * Y.Astar * adj (𝕜 := ℂ) G - adj (𝕜 := ℂ) G * Y.Astar * (adj (𝕜 := ℂ) G * adj (𝕜 := ℂ) G)) * (subconst (𝕜 := ℂ) G x i * 1)
      = ((Y.thetaNat (i + 1) - Y.thetaNat i) • (flat (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D - lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D)
          + (Y.thetaNat (i - 1) - Y.thetaNat i) • (flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D - raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D))
        * (subconst (𝕜 := ℂ) G x i * 1) := by
  rw [adj_eq_raising_add_flat_add_lowering G x Y.diam]
  rcases i with _ | _ | m
  · tridiag_norm
  · tridiag_norm
  · tridiag_norm

/-- The cubic relation (aastar) squeezed by `E*ᵢ` on both sides: since `β + 1 ≠ 0`,
`E*ᵢ(A²A*A - AA*A²)E*ᵢ = 0` (the hypothesis `hbal` of `flat_commutator_rl_restated`). -/
theorem squeeze_of_cubic (β γ δ : ℂ) (hβ1 : β + 1 ≠ 0) (hcub : adj (𝕜 := ℂ) G ^ 3 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 3
      - (β + 1) • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar * adj (𝕜 := ℂ) G
          - adj (𝕜 := ℂ) G * Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - γ • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - δ • (adj (𝕜 := ℂ) G * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G) = 0) (i : ℕ) :
    subconst (𝕜 := ℂ) G x i * (adj (𝕜 := ℂ) G * adj (𝕜 := ℂ) G * Y.Astar * adj (𝕜 := ℂ) G - adj (𝕜 := ℂ) G * Y.Astar * (adj (𝕜 := ℂ) G * adj (𝕜 := ℂ) G)) * subconst (𝕜 := ℂ) G x i = 0 := by
  have hl : ∀ N : Matrix X X ℂ, subconst (𝕜 := ℂ) G x i * (Y.Astar * N) = Y.thetaNat i • (subconst (𝕜 := ℂ) G x i * N) :=
    fun N => by rw [← Matrix.mul_assoc, subconst_mul_Astar, Matrix.smul_mul]
  have hr := Astar_mul_subconst (Y := Y) i
  have key : (-(β + 1)) • (subconst (𝕜 := ℂ) G x i * (adj (𝕜 := ℂ) G * adj (𝕜 := ℂ) G * Y.Astar * adj (𝕜 := ℂ) G - adj (𝕜 := ℂ) G * Y.Astar * (adj (𝕜 := ℂ) G * adj (𝕜 := ℂ) G)) * subconst (𝕜 := ℂ) G x i)
      = subconst (𝕜 := ℂ) G x i * (adj (𝕜 := ℂ) G ^ 3 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 3
      - (β + 1) • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar * adj (𝕜 := ℂ) G
          - adj (𝕜 := ℂ) G * Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - γ • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - δ • (adj (𝕜 := ℂ) G * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G)) * subconst (𝕜 := ℂ) G x i := by
    simp only [sq, pow_three, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.smul_mul,
      Matrix.mul_smul, hl, hr, smul_sub, smul_smul]
    module
  rw [hcub, Matrix.mul_zero, Matrix.zero_mul] at key
  exact (smul_eq_zero.mp key).resolve_left (neg_ne_zero.mpr hβ1)

/-- **Theorem 30.1 (ii)** (`rfl-relations`), division-free form (HS memo), for every `i`:
`[F, (θ*ᵢ - θ*_{i+1})LR - (θ*_{i-1} - θ*ᵢ)RL] E*ᵢ = 0`, for any `β, γ, δ` with `β + 1 ≠ 0`
satisfying the cubic relation (aastar). -/
theorem rfl_relation_ii_free (β γ δ : ℂ) (hβ1 : β + 1 ≠ 0) (hcub : adj (𝕜 := ℂ) G ^ 3 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 3
      - (β + 1) • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar * adj (𝕜 := ℂ) G
          - adj (𝕜 := ℂ) G * Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - γ • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - δ • (adj (𝕜 := ℂ) G * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G) = 0) (i : ℕ) :
    (flat (𝕜 := ℂ) G x D * ((Y.thetaNat i - Y.thetaNat (i + 1)) • (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D)
        - (Y.thetaNat (i - 1) - Y.thetaNat i) • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D))
      - ((Y.thetaNat i - Y.thetaNat (i + 1)) • (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D)
        - (Y.thetaNat (i - 1) - Y.thetaNat i) • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D)) * flat (𝕜 := ℂ) G x D) * subconst (𝕜 := ℂ) G x i = 0 := by
  have hs := squeeze_eq (Y := Y) i
  rw [Matrix.mul_one, squeeze_of_cubic β γ δ hβ1 hcub i] at hs
  have h : (flat (𝕜 := ℂ) G x D * ((Y.thetaNat i - Y.thetaNat (i + 1)) • (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D)
        - (Y.thetaNat (i - 1) - Y.thetaNat i) • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D))
      - ((Y.thetaNat i - Y.thetaNat (i + 1)) • (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D)
        - (Y.thetaNat (i - 1) - Y.thetaNat i) • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D)) * flat (𝕜 := ℂ) G x D) * subconst (𝕜 := ℂ) G x i
      = -(((Y.thetaNat (i + 1) - Y.thetaNat i) • (flat (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D - lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D)
          + (Y.thetaNat (i - 1) - Y.thetaNat i) • (flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D - raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D))
        * subconst (𝕜 := ℂ) G x i) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul,
      Matrix.mul_assoc]
    module
  rw [h, ← hs, neg_zero]

theorem flat_comm_lowering_raising_last :
    (flat (𝕜 := ℂ) G x D * (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D) - lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D) * subconst (𝕜 := ℂ) G x D = 0 := by
  have h2 := flat_mul_subconst_block (G := G) (x := x) (D := D) D
  simp only [Matrix.sub_mul, Matrix.mul_assoc]
  rw [h2, ← Matrix.mul_assoc (raising (𝕜 := ℂ) G x D) (subconst (𝕜 := ℂ) G x D), raising_mul_subconst_last]
  simp only [Matrix.zero_mul, Matrix.mul_zero, sub_zero]

theorem flat_comm_raising_lowering_zero :
    (flat (𝕜 := ℂ) G x D * (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D) - raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D) * subconst (𝕜 := ℂ) G x 0 = 0 := by
  have h2 := flat_mul_subconst_block (G := G) (x := x) (D := D) 0
  simp only [Matrix.sub_mul, Matrix.mul_assoc]
  rw [h2, ← Matrix.mul_assoc (lowering (𝕜 := ℂ) G x D) (subconst (𝕜 := ℂ) G x 0), lowering_mul_subconst_zero_block]
  simp only [Matrix.zero_mul, Matrix.mul_zero, sub_zero]

/-- **Theorem 30.1 (ii)** (`rfl-relations`), notes' form, `1 ≤ i ≤ D - 1`:
`[F, LR - hᵢRL] E*ᵢ = 0` with `hᵢ = (θ*_{i-1} - θ*ᵢ)/(θ*ᵢ - θ*_{i+1})`, for any `β, γ, δ` with
`β + 1 ≠ 0` satisfying (aastar) and distinct `θ*ᵢ`.  Unlike `flat_commutator_rl_restated`,
the squeeze hypothesis is discharged from the cubic relation, and `hᵢ` is the notes' one. -/
theorem rfl_relation_ii (β γ δ : ℂ) (hβ1 : β + 1 ≠ 0) (hcub : adj (𝕜 := ℂ) G ^ 3 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 3
      - (β + 1) • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar * adj (𝕜 := ℂ) G
          - adj (𝕜 := ℂ) G * Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - γ • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - δ • (adj (𝕜 := ℂ) G * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G) = 0)
    (hθ : Function.Injective Y.thetaStar) {i : ℕ} (hi : 1 ≤ i) (hiD : i + 1 ≤ D) :
    (flat (𝕜 := ℂ) G x D * (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D - ((Y.thetaNat (i - 1) - Y.thetaNat i) / (Y.thetaNat i - Y.thetaNat (i + 1)))
          • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D))
      - (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D - ((Y.thetaNat (i - 1) - Y.thetaNat i) / (Y.thetaNat i - Y.thetaNat (i + 1)))
          • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D)) * flat (𝕜 := ℂ) G x D) * subconst (𝕜 := ℂ) G x i = 0 := by
  have hc : Y.thetaNat i - Y.thetaNat (i + 1) ≠ 0 :=
    thetaNat_sub_ne_zero hθ (by omega) (by omega) hiD
  have h0 := rfl_relation_ii_free β γ δ hβ1 hcub i
  have hM : lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D - ((Y.thetaNat (i - 1) - Y.thetaNat i) / (Y.thetaNat i - Y.thetaNat (i + 1)))
        • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D)
      = (Y.thetaNat i - Y.thetaNat (i + 1))⁻¹ • ((Y.thetaNat i - Y.thetaNat (i + 1)) • (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D)
        - (Y.thetaNat (i - 1) - Y.thetaNat i) • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D)) := by
    rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, div_eq_inv_mul]
  rw [hM, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.smul_mul, h0, smul_zero]

/-- **Theorem 30.1 (ii)** (`rfl-relations`), the end cases `i = 0` and `i = D`, where `hᵢ` is an
indeterminate: `[F, LR - hRL] E*ᵢ = 0` for every scalar `h`. -/
theorem rfl_relation_ii_ends (β γ δ : ℂ) (hβ1 : β + 1 ≠ 0) (hcub : adj (𝕜 := ℂ) G ^ 3 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 3
      - (β + 1) • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar * adj (𝕜 := ℂ) G
          - adj (𝕜 := ℂ) G * Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - γ • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - δ • (adj (𝕜 := ℂ) G * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G) = 0)
    (hθ : Function.Injective Y.thetaStar) (hD1 : 1 ≤ D) :
    (∀ h : ℂ, (flat (𝕜 := ℂ) G x D * (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D - h • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D)) - (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D - h • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D)) * flat (𝕜 := ℂ) G x D)
        * subconst (𝕜 := ℂ) G x 0 = 0) ∧
    (∀ h : ℂ, (flat (𝕜 := ℂ) G x D * (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D - h • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D)) - (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D - h • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D)) * flat (𝕜 := ℂ) G x D)
        * subconst (𝕜 := ℂ) G x D = 0) := by
  have hsplit : ∀ (h : ℂ) (M : Matrix X X ℂ),
      (flat (𝕜 := ℂ) G x D * (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D - h • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D)) - (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D - h • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D)) * flat (𝕜 := ℂ) G x D) * M
        = (flat (𝕜 := ℂ) G x D * (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D) - lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D) * M
          - h • ((flat (𝕜 := ℂ) G x D * (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D) - raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D) * M) := by
    intro h M
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    module
  constructor
  · intro h
    have h0 := rfl_relation_ii_free β γ δ hβ1 hcub 0
    have hc : Y.thetaNat 0 - Y.thetaNat 1 ≠ 0 :=
      thetaNat_sub_ne_zero hθ (by omega) (by omega) hD1
    have hRL := flat_comm_raising_lowering_zero (G := G) (x := x) (D := D)
    have hLR : (flat (𝕜 := ℂ) G x D * (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D) - lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D) * subconst (𝕜 := ℂ) G x 0 = 0 := by
      have h1 : (Y.thetaNat 0 - Y.thetaNat 1)
            • ((flat (𝕜 := ℂ) G x D * (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D) - lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D) * subconst (𝕜 := ℂ) G x 0)
          = (flat (𝕜 := ℂ) G x D * ((Y.thetaNat 0 - Y.thetaNat (0 + 1)) • (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D)
              - (Y.thetaNat (0 - 1) - Y.thetaNat 0) • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D))
            - ((Y.thetaNat 0 - Y.thetaNat (0 + 1)) • (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D)
              - (Y.thetaNat (0 - 1) - Y.thetaNat 0) • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D)) * flat (𝕜 := ℂ) G x D) * subconst (𝕜 := ℂ) G x 0 := by
        simp only [Nat.zero_sub, zero_add, sub_self, zero_smul, sub_zero]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc]
        module
      rw [h0] at h1
      exact (smul_eq_zero.mp h1).resolve_left hc
    rw [hsplit, hLR, hRL, smul_zero, sub_zero]
  · intro h
    have h0 := rfl_relation_ii_free β γ δ hβ1 hcub D
    have hc : Y.thetaNat (D - 1) - Y.thetaNat D ≠ 0 :=
      thetaNat_sub_ne_zero hθ (by omega) (by omega) le_rfl
    have hLR := flat_comm_lowering_raising_last (G := G) (x := x) (D := D)
    have hRL : (flat (𝕜 := ℂ) G x D * (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D) - raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D) * subconst (𝕜 := ℂ) G x D = 0 := by
      have h1 : (Y.thetaNat (D - 1) - Y.thetaNat D)
            • ((flat (𝕜 := ℂ) G x D * (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D) - raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D) * subconst (𝕜 := ℂ) G x D)
          = (Y.thetaNat D - Y.thetaNat (D + 1))
              • ((flat (𝕜 := ℂ) G x D * (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D) - lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D) * subconst (𝕜 := ℂ) G x D)
            - (flat (𝕜 := ℂ) G x D * ((Y.thetaNat D - Y.thetaNat (D + 1)) • (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D)
              - (Y.thetaNat (D - 1) - Y.thetaNat D) • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D))
            - ((Y.thetaNat D - Y.thetaNat (D + 1)) • (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D)
              - (Y.thetaNat (D - 1) - Y.thetaNat D) • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D)) * flat (𝕜 := ℂ) G x D) * subconst (𝕜 := ℂ) G x D := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc]
        module
      rw [h0, hLR, smul_zero, sub_zero] at h1
      exact (smul_eq_zero.mp h1).resolve_left hc
    rw [hsplit, hLR, hRL, smul_zero, sub_zero]

end DRGData

/-! ## The `QPolyData` forms -/

namespace QPolyData

variable {G : SimpleGraph X} {x : X} {D : ℕ} {Y : DRGData G x D} (Q : QPolyData Y)

include Q in
/-- **Theorem 30.1 (ii)** (`rfl-relations`) for a `Q`-polynomial distance-regular graph,
`1 ≤ i ≤ D - 1`: `[F, LR - hᵢRL] E*ᵢ = 0`, `hᵢ = (θ*_{i-1} - θ*ᵢ)/(θ*ᵢ - θ*_{i+1})`. -/
theorem rfl_relation_ii {i : ℕ} (hi : 1 ≤ i) (hiD : i + 1 ≤ D) :
    (flat (𝕜 := ℂ) G x D * (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D - ((Y.thetaNat (i - 1) - Y.thetaNat i) / (Y.thetaNat i - Y.thetaNat (i + 1)))
          • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D))
      - (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D - ((Y.thetaNat (i - 1) - Y.thetaNat i) / (Y.thetaNat i - Y.thetaNat (i + 1)))
          • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D)) * flat (𝕜 := ℂ) G x D) * subconst (𝕜 := ℂ) G x i = 0 := by
  obtain ⟨β, γ, δ, hβ1, -, hcub⟩ := Q.cubic_relation
  exact DRGData.rfl_relation_ii β γ δ hβ1 hcub Q.thetaStar_injective hi hiD

include Q in
/-- **Theorem 30.1 (ii)** (`rfl-relations`) for a `Q`-polynomial distance-regular graph, the end
cases `i = 0, D` (`hᵢ` indeterminate). -/
theorem rfl_relation_ii_ends :
    (∀ h : ℂ, (flat (𝕜 := ℂ) G x D * (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D - h • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D)) - (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D - h • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D)) * flat (𝕜 := ℂ) G x D)
        * subconst (𝕜 := ℂ) G x 0 = 0) ∧
    (∀ h : ℂ, (flat (𝕜 := ℂ) G x D * (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D - h • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D)) - (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D - h • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D)) * flat (𝕜 := ℂ) G x D)
        * subconst (𝕜 := ℂ) G x D = 0) := by
  obtain ⟨β, γ, δ, hβ1, -, hcub⟩ := Q.cubic_relation
  exact DRGData.rfl_relation_ii_ends β γ δ hβ1 hcub Q.thetaStar_injective
    (by have := Y.hD; omega)

include Q in
/-- **Theorem 30.1 (ii)**, the squeeze `E*ᵢ(A²A*A - AA*A²)E*ᵢ = 0` (hypothesis `hbal` of
`flat_commutator_rl_restated`), discharged for a `Q`-polynomial structure. -/
theorem squeeze (i : ℕ) : subconst (𝕜 := ℂ) G x i * (adj (𝕜 := ℂ) G * adj (𝕜 := ℂ) G * Y.Astar * adj (𝕜 := ℂ) G - adj (𝕜 := ℂ) G * Y.Astar * (adj (𝕜 := ℂ) G * adj (𝕜 := ℂ) G)) * subconst (𝕜 := ℂ) G x i = 0 := by
  obtain ⟨β, γ, δ, hβ1, -, hcub⟩ := Q.cubic_relation
  exact DRGData.squeeze_of_cubic β γ δ hβ1 hcub i

include Q in
/-- **Lemma 30.1** (`epm-gpm`) for a `Q`-polynomial distance-regular graph, with `β` from
Theorem 29.1: the four closed forms and the nonvanishing of `e±ᵢ, g±ᵢ`. -/
theorem epm_gpm : ∃ β : ℂ,
    (∀ i : ℕ, 1 ≤ i → i + 2 ≤ D → Y.ePlus β i
      = (Y.thetaNat i - Y.thetaNat (i + 2)) / (Y.thetaNat i - Y.thetaNat (i - 1))
      ∧ Y.ePlus β i ≠ 0) ∧
    (∀ i : ℕ, 3 ≤ i → i ≤ D → Y.eMinus β i
      = (Y.thetaNat (i - 1) - Y.thetaNat (i - 3)) / (Y.thetaNat (i - 1) - Y.thetaNat i)
      ∧ Y.eMinus β i ≠ 0) ∧
    (∀ i : ℕ, 2 ≤ i → i + 1 ≤ D → Y.gPlus β i
      = (Y.thetaNat i - Y.thetaNat (i + 1)) / (Y.thetaNat i - Y.thetaNat (i - 2))
      ∧ Y.gPlus β i ≠ 0) ∧
    (∀ i : ℕ, 3 ≤ i → i ≤ D → Y.gMinus β i
      = (Y.thetaNat (i - 2) - Y.thetaNat (i - 3)) / (Y.thetaNat (i - 2) - Y.thetaNat i)
      ∧ Y.gMinus β i ≠ 0) := by
  obtain ⟨β, -, -, -, hβ, -⟩ := Q.cubic_relation
  obtain ⟨e1, e2, e3, e4⟩ := DRGData.epm_gpm (Y := Y) β hβ
  obtain ⟨n1, n2, n3, n4⟩ := DRGData.epm_gpm_ne_zero (Y := Y) β hβ Q.thetaStar_injective
  exact ⟨β, fun i hi hiD => ⟨e1 i hi hiD, n1 i hi hiD⟩, fun i hi hiD => ⟨e2 i hi hiD, n2 i hi hiD⟩,
    fun i hi hiD => ⟨e3 i hi hiD, n3 i hi hiD⟩, fun i hi hiD => ⟨e4 i hi hiD, n4 i hi hiD⟩⟩

include Q in
/-- **Corollary 30.1 (ii), (iv)** for a `Q`-polynomial distance-regular graph.  (ii) on the
notes' range `1 ≤ j ≤ D - 2`; (iv) on the notes' range `2 ≤ j ≤ D` (since notes commit 8638e9c;
see `DRGData.raising_sq_mul_lowering_mem_span` for why `j = 1` is excluded). -/
theorem cor30_1_ii_iv :
    (∀ j : ℕ, 1 ≤ j → j + 2 ≤ D →
      raising (𝕜 := ℂ) G x D ^ 2 * flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j ∈ Submodule.span ℂ
        ({raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j, flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j, raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j}
          : Set (Matrix X X ℂ))) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ D →
      raising (𝕜 := ℂ) G x D ^ 2 * lowering (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j ∈ Submodule.span ℂ
        ({raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j, lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j, flat (𝕜 := ℂ) G x D ^ 2 * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j,
          flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j, raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j, raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j,
          flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j, raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j} : Set (Matrix X X ℂ))) := by
  obtain ⟨β, γ, δ, -, hβ, hcub⟩ := Q.cubic_relation
  exact ⟨fun j hj1 hj => DRGData.raising_sq_mul_flat_mem_span β γ δ hcub hβ
      Q.thetaStar_injective hj1 hj,
    fun j hj2 hj => DRGData.raising_sq_mul_lowering_mem_span β γ δ hcub hβ
      Q.thetaStar_injective hj2 hj⟩

end QPolyData

/-! ## Conjecture 28.1 -/

/-- **Conjecture 28.1** (`EV`, statement only): a `Q`-polynomial distance-regular graph `Γ`
(diameter `D ≥ 3`, `Q`-polynomial with respect to `E₁`, base vertex `x`) is determined by the
ball `X̃ = {y ∣ ∂(x,y) ≤ 2}` together with the restriction of `∂` to `X̃`: any two such graphs
whose radius-2 balls are isometric (by a map fixing the base vertex) are isomorphic. -/
def BallDeterminesConjecture : Prop :=
  ∀ (X X' : Type) [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] (D D' : ℕ)
    (G : SimpleGraph X) (G' : SimpleGraph X') (x : X) (x' : X') (Y : DRGData G x D)
    (Y' : DRGData G' x' D'), Nonempty (QPolyData Y) → Nonempty (QPolyData Y') →
    ∀ φ : {y // G.dist x y ≤ 2} ≃ {y' // G'.dist x' y' ≤ 2},
      (φ ⟨x, by simp⟩).1 = x' →
      (∀ a b, G'.dist (φ a).1 (φ b).1 = G.dist a.1 b.1) → Nonempty (G ≃g G')

end Terwilliger
