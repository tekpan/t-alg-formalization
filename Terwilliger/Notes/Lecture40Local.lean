/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.Notes.TwoVertex38
import Terwilliger.Notes.Endpoint1
import Terwilliger.EndpointOne

/-!
# Lecture 40: local eigenvalues of thin endpoint-1 modules and the Terwilliger polynomial

Throughout, `Q : QPolyData Y` is a `Q`-polynomial distance-regular graph (diameter `D ≥ 3`)
with base vertex `x`; `E*_i = subconst G x i`, `J̃ = Y.tildeJ`, `Ã = Y.tildeA`,
`A⁺ = aplusMat G x D Ψ`, `A⁻ = aminusMat Y Ψ` (Lemma 39.3, `Ψ` a free parameter).

## The Terwilliger polynomial, without a base vertex

Lecture 35 (proof of **Theorem 35.1** (`dim5`), Claim 3) and the existing Lean
(`QPolyData.exists_coeffs_aux5D`) only show that `E*₁A₃E*₂A₃E*₁` is *some* combination of
`J̃, E*₁, Ã, Ã²`, with coefficients that a priori depend on `x` (audit §5.6).  Here the
coefficients are computed in closed form, following the strategy of Gavrilyuk–Koolen
(arXiv:1403.4027, §4) but with a different derivation: instead of triple intersection numbers
(their Lemma 4.6, which rests on Terwilliger's kite lemma) we use the **Krein condition**
`E₁ diag(E_h x̂) E₁ = 0` for `h ≥ 3` (`QPolyData.E_one_diag_E_one_eq_zero`).  With
`p(t) = (t-θ₁)(t-θ₂)` this gives `E₁* diag(p(A) x̂) E₁* = p(k) E₁*`
(`QPolyData.E1m_diag_pA_E1m`); sandwiching between `E*₁` and expanding
(`QPolyData.krein_sandwich_L40`) yields

  `c₂(θ*₃-θ*₂)² E*₁A₃E*₂A₃E*₁ = c_J J̃ + c₀E*₁ + c₁Ã + c₂'Ã²`

with `c₀, c₁, c₂'` explicit polynomials in `k, a₁, c₂, b₂, θ₁, θ₂, θ*₀, …, θ*₃`
(`QPolyData.e1_dist3_e2_dist3_e1_explicit`, coefficients `QPolyData.twCoeff0/1/2`).  These
coefficients have a different shape from Gavrilyuk–Koolen's Lemma 4.6; only their role matters.

* `QPolyData.terwilligerPolyOf` / `QPolyData.terwilligerPoly`: `T(λ) = p⁺⁺p⁻⁻ - (p⁺⁻)²`.
* `QPolyData.terwilligerPoly_rebase`: `T` is the same polynomial at every base vertex.
* `QPolyData.terwilligerPoly_ne_zero`, `QPolyData.terwilligerPoly_natDegree_le`,
  `QPolyData.terwilligerPoly_roots_card_le`.
* `QPolyData.terwilligerPoly_eval_eq_zero_at`, `QPolyData.terwilligerPoly_eval_endpoint1_at`,
  `QPolyData.endpoint1_mem_roots_at`: the local eigenvalue of every thin module of endpoint
  `≥ 1`, for **any** vertex, is a root of `T` (Gavrilyuk–Koolen, Theorem 4.2).

## Lemma 40.1 (`endpoint-at-most-one`)

* `QPolyData.lemma40_1_endpoint1` (endpoint `1`, parts (i)–(v)), with the pieces
  `lemma40_1_endpoint1_i_ii_iii`, `lemma40_1_endpoint1_iv`, `lemma40_1_endpoint1_v`.
* `QPolyData.lemma40_1_endpoint0` (endpoint `0`, parts (i)–(v), including the HS memo for
  `A⁻`).
* `QPolyData.endpoint1_den_ne_zero(_at)`: the denominator
  `b₁ + γ₀(a₁+2-c₂) - γ₀²` of `γ₁` is nonzero (audit §5.2), because it equals
  `p⁺⁺(a₀(W)) = ‖E*₂Av‖²/‖v‖² ≠ 0`; and `QPolyData.endpoint1_diam_pos(_at)`: `d(W) ≥ 1`.
-/

set_option linter.unusedSectionVars false

open scoped Classical
open Matrix

noncomputable section

namespace Terwilliger

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} {x : X} {D : ℕ}

namespace QPolyData

variable {Y : DRGData G x D} (Q : QPolyData Y)

/-- Auxiliary: `(1 : Fin (D+1)) = 1` as a natural number (`D ≥ 3`). -/
theorem fin_one_val_L40 (hD : 3 ≤ D) : ((1 : Fin (D + 1)) : ℕ) = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

/-- Auxiliary: `(2 : Fin (D+1)) = 2` as a natural number (`D ≥ 3`). -/
theorem fin_two_val_L40 (hD : 3 ≤ D) : ((2 : Fin (D + 1)) : ℕ) = 2 := by
  show (2 : ℕ) % (D + 1) = 2
  rw [Nat.mod_eq_of_lt (by omega)]

include Q in
/-- Auxiliary: `|X| ≠ 0`. -/
theorem card_ne_zero_L40 : (Fintype.card X : ℂ) ≠ 0 := QPolyData.card_ne_zero_aux x

/-- `E₁ diag(E_h x̂) E₁ = 0` for `h ≥ 3` (Krein band). -/
theorem E_one_diag_E_one_eq_zero {h : Fin (D + 1)} (h3 : 2 < (h : ℕ)) :
    Q.E 1 * diagonal (fun w => Q.E h x w) * Q.E 1 = 0 := by
  have hz := Q.E_one_dualA_E_eq_zero (i := h) (j := 1)
    (Or.inr (by rw [fin_one_val_L40 Y.hD]; omega))
  rw [dualA, Matrix.mul_smul, Matrix.smul_mul] at hz
  exact (smul_eq_zero.mp hz).resolve_left Q.card_ne_zero_L40

/-- Auxiliary: `diag(row_x(∑ c_h E_h)) = ∑ c_h diag(row_x E_h)`. -/
theorem diag_sum_smul_E (c : Fin (D + 1) → ℂ) :
    diagonal (fun w => (∑ h, c h • Q.E h) x w) = ∑ h, c h • diagonal (fun w => Q.E h x w) := by
  ext u v
  simp only [diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with huv
  · subst huv; rfl
  · simp

/-- The Krein-band identity behind the Terwilliger polynomial: if `c₁ = c₂ = 0` then
`E₁ diag(M x̂) E₁ = |X|⁻¹ c₀ E₁` for `M = ∑ c_h E_h`. -/
theorem E_one_diag_sum_E_one (c : Fin (D + 1) → ℂ) (h1 : c 1 = 0) (h2 : c 2 = 0) :
    Q.E 1 * diagonal (fun w => (∑ h, c h • Q.E h) x w) * Q.E 1
      = (c 0 / (Fintype.card X : ℂ)) • Q.E 1 := by
  rw [Q.diag_sum_smul_E, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single 0]
  · have hd : diagonal (fun w => Q.E 0 x w) = (1 / (Fintype.card X : ℂ)) • (1 : Matrix X X ℂ) := by
      ext u v
      simp only [diagonal_apply, Q.E_zero_apply_aux, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      split_ifs <;> simp
    rw [Matrix.mul_smul, Matrix.smul_mul, hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Q.E_idem, smul_smul]
    congr 1
    ring
  · intro h _ hh0
    have hv0 : (h : ℕ) ≠ 0 := fun e => hh0 (Fin.ext (by simpa using e))
    by_cases hv1 : (h : ℕ) = 1
    · have : h = 1 := Fin.ext (by rw [hv1, fin_one_val_L40 Y.hD])
      rw [this, h1, zero_smul, Matrix.mul_zero, Matrix.zero_mul]
    by_cases hv2 : (h : ℕ) = 2
    · have : h = 2 := Fin.ext (by rw [hv2, fin_two_val_L40 Y.hD])
      rw [this, h2, zero_smul, Matrix.mul_zero, Matrix.zero_mul]
    rw [Matrix.mul_smul, Matrix.smul_mul, Q.E_one_diag_E_one_eq_zero (by omega), smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `θ₀ = k`. -/
theorem theta_zero_eq_valency : Q.theta 0 = (valency G x : ℂ) := by
  have h1 := Q.adj_mul_E 0
  have hE0 : Q.E 0 = (1 / (Fintype.card X : ℂ)) • (allOnes : Matrix X X ℂ) := by
    ext u v; rw [Q.E_zero_apply_aux, Matrix.smul_apply, allOnes_apply, smul_eq_mul, mul_one]
  have h2 : adj (𝕜 := ℂ) G * Q.E 0 = (valency G x : ℂ) • Q.E 0 := by
    rw [hE0, Matrix.mul_smul, adj_mul_allOnes Y.connected Y.drg Q.hbi x,
      bval_zero_eq_valency_aux5A Y, smul_comm]
  rw [h1] at h2
  have h3 : (Q.theta 0 - valency G x) • Q.E 0 = 0 := by rw [sub_smul, h2, sub_self]
  exact sub_eq_zero.mp (Q.smul_E_eq_zero_aux h3)

/-- `pA = A² - (θ₁+θ₂)A + θ₁θ₂ I`, the polynomial in `A` vanishing on `E₁V + E₂V`. -/
def pA : Matrix X X ℂ :=
  adj (𝕜 := ℂ) G * adj (𝕜 := ℂ) G - (Q.theta 1 + Q.theta 2) • adj (𝕜 := ℂ) G
    + (Q.theta 1 * Q.theta 2) • (1 : Matrix X X ℂ)

/-- `pA = ∑_h (θ_h - θ₁)(θ_h - θ₂) E_h`. -/
theorem pA_eq_sum : Q.pA = ∑ h, ((Q.theta h - Q.theta 1) * (Q.theta h - Q.theta 2)) • Q.E h := by
  have hAA : adj (𝕜 := ℂ) G * adj (𝕜 := ℂ) G = ∑ h, (Q.theta h * Q.theta h) • Q.E h := by
    nth_rewrite 2 [Q.adj_eq_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Matrix.mul_smul, Q.adj_mul_E, smul_smul]
  rw [pA, hAA, ← Q.E_sum, Q.adj_eq_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [smul_smul, ← sub_smul, ← add_smul]
  congr 1; ring

/-- **Krein-band identity**: `E₁ diag(pA x̂) E₁ = |X|⁻¹ (k-θ₁)(k-θ₂) E₁`. -/
theorem E_one_diag_pA_E_one :
    Q.E 1 * diagonal (fun w => Q.pA x w) * Q.E 1
      = (((valency G x : ℂ) - Q.theta 1) * ((valency G x : ℂ) - Q.theta 2)
          / (Fintype.card X : ℂ)) • Q.E 1 := by
  rw [Q.pA_eq_sum, Q.E_one_diag_sum_E_one _ (by ring) (by ring), Q.theta_zero_eq_valency]

/-- `diag(pA x̂) = (k + θ₁θ₂) E*₀ + (a₁ - θ₁ - θ₂) E*₁ + c₂ E*₂`. -/
theorem diag_pA_eq :
    diagonal (fun w => Q.pA x w)
      = ((valency G x : ℂ) + Q.theta 1 * Q.theta 2) • subconst (𝕜 := ℂ) G x 0
        + ((aval G x 1 : ℂ) - Q.theta 1 - Q.theta 2) • subconst (𝕜 := ℂ) G x 1
        + (cval G x 2 : ℂ) • subconst (𝕜 := ℂ) G x 2 := by
  have hAA : adj (𝕜 := ℂ) G * adj (𝕜 := ℂ) G
      = (bval G x 0 : ℂ) • distMatrix (𝕜 := ℂ) G 0 + (aval G x 1 : ℂ) • distMatrix (𝕜 := ℂ) G 1
        + (cval G x 2 : ℂ) • distMatrix (𝕜 := ℂ) G 2 := by
    rw [show adj (𝕜 := ℂ) G * adj (𝕜 := ℂ) G = adj (𝕜 := ℂ) G * distMatrix (𝕜 := ℂ) G 1 by
      rw [distMatrix_one], adj_mul_distMatrix (x := x) Y.connected Y.drg Q.hbi le_rfl]
  rw [← diagRow_aux_apply, pA, hAA, map_add, map_sub, map_add, map_add, map_smul, map_smul,
    map_smul, map_smul, map_smul, diagRow_aux_distMatrix, diagRow_aux_distMatrix,
    diagRow_aux_distMatrix, diagRow_aux_adj, diagRow_aux_one Y.connected,
    bval_zero_eq_valency_aux5A Y]
  module

/-- Auxiliary: `E₁* = |X| E₁` (the field `E_one`, reversed). -/
theorem E1m_eq_smul_E_one : Y.E1m = (Fintype.card X : ℂ) • Q.E 1 := Q.E_one.symm

/-- `E₁* diag(pA x̂) E₁* = (k-θ₁)(k-θ₂) E₁*` with `E₁* = |X| E₁`. -/
theorem E1m_diag_pA_E1m :
    Y.E1m * diagonal (fun w => Q.pA x w) * Y.E1m
      = (((valency G x : ℂ) - Q.theta 1) * ((valency G x : ℂ) - Q.theta 2)) • Y.E1m := by
  have h := Q.E_one_diag_pA_E_one
  rw [Q.E1m_eq_smul_E_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, h, smul_smul,
    smul_smul, smul_smul]
  congr 1
  field_simp [Q.card_ne_zero_L40]

include Q in
/-- `J` lies in the Bose–Mesner algebra. -/
theorem allOnes_mem_boseMesner_L40 : (allOnes : Matrix X X ℂ) ∈ boseMesner (𝕜 := ℂ) G := by
  rw [← sum_distMatrix (𝕜 := ℂ) G D Y.diamAll]
  exact Subalgebra.sum_mem _ fun i _ =>
    distMatrix_mem_boseMesner (x := x) Y.connected Y.drg Q.hbi i

include Q in
/-- Entries of a Bose–Mesner matrix at `(x̂, v)` with `v ∈ Γ(x)` do not depend on `v`. -/
theorem bm_apply_eq_of_adj {M : Matrix X X ℂ} (hM : M ∈ boseMesner (𝕜 := ℂ) G) {u v : X}
    (hu : G.dist x u = 1) (hv : G.dist x v = 1) : M x u = M x v := by
  have h1 : Q.E 1 x u = Q.E 1 x v := by rw [Q.E_one_apply_aux, Q.E_one_apply_aux, hu, hv]
  exact mem_pairEqSub_aux.mp (Q.boseMesner_le_pairEqSub_aux h1 hM)

include Q in
/-- `E*₁ J E*₂ B E*₁ ∈ ℂ J̃` for `B` in the Bose–Mesner algebra. -/
theorem e1_J_e2_mul_e1 {B : Matrix X X ℂ} (hB : B ∈ boseMesner (𝕜 := ℂ) G) :
    ∃ c : ℂ, subconst (𝕜 := ℂ) G x 1 * allOnes * subconst (𝕜 := ℂ) G x 2 * B
        * subconst (𝕜 := ℂ) G x 1 = c • Y.tildeJ := by
  obtain ⟨y, hy⟩ := Q.exists_adj
  have hyd : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hy
  have hM : distMatrix (𝕜 := ℂ) G 2 * B ∈ boseMesner (𝕜 := ℂ) G :=
    mul_mem (distMatrix_mem_boseMesner (x := x) Y.connected Y.drg Q.hbi 2) hB
  refine ⟨(distMatrix (𝕜 := ℂ) G 2 * B) x y, ?_⟩
  rw [show subconst (𝕜 := ℂ) G x 1 * allOnes * subconst (𝕜 := ℂ) G x 2 * B
      * subconst (𝕜 := ℂ) G x 1 = subconst (𝕜 := ℂ) G x 1 * (allOnes * subconst (𝕜 := ℂ) G x 2 * B)
      * subconst (𝕜 := ℂ) G x 1 by simp only [Matrix.mul_assoc]]
  ext u v
  rw [subconst_mul_mul_subconst_apply2, Matrix.smul_apply, DRGData.tildeJ_apply, smul_eq_mul]
  by_cases hu : G.dist x u = 1
  · by_cases hv : G.dist x v = 1
    · simp only [hu, hv, ite_true, one_mul, mul_one]
      rw [← Q.bm_apply_eq_of_adj hM hv hyd, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single w]
      · simp only [allOnes_apply, one_mul, subconst_apply, distMatrix_apply, ite_true]
      · intro b _ hb; rw [subconst_apply, ite_eq_right hb, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hv]
  · simp [hu]

include Q in
/-- Entries of a Bose–Mesner matrix at `(u, x̂)` with `u ∈ Γ(x)` do not depend on `u`. -/
theorem bm_apply_eq_of_adj' {M : Matrix X X ℂ} (hM : M ∈ boseMesner (𝕜 := ℂ) G) {u v : X}
    (hu : G.dist x u = 1) (hv : G.dist x v = 1) : M u x = M v x := by
  have h1 : Q.E 1 u x = Q.E 1 v x := by
    rw [Q.E_one_apply_aux, Q.E_one_apply_aux, SimpleGraph.dist_comm, hu, SimpleGraph.dist_comm, hv]
  exact mem_pairEqSub_aux.mp (Q.boseMesner_le_pairEqSub_aux h1 hM)

include Q in
/-- `E*₁ B E*₂ J E*₁ ∈ ℂ J̃` for `B` in the Bose–Mesner algebra. -/
theorem e1_mul_e2_J_e1 {B : Matrix X X ℂ} (hB : B ∈ boseMesner (𝕜 := ℂ) G) :
    ∃ c : ℂ, subconst (𝕜 := ℂ) G x 1 * B * subconst (𝕜 := ℂ) G x 2 * allOnes
        * subconst (𝕜 := ℂ) G x 1 = c • Y.tildeJ := by
  obtain ⟨y, hy⟩ := Q.exists_adj
  have hyd : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hy
  have hM : B * distMatrix (𝕜 := ℂ) G 2 ∈ boseMesner (𝕜 := ℂ) G :=
    mul_mem hB (distMatrix_mem_boseMesner (x := x) Y.connected Y.drg Q.hbi 2)
  refine ⟨(B * distMatrix (𝕜 := ℂ) G 2) y x, ?_⟩
  rw [show subconst (𝕜 := ℂ) G x 1 * B * subconst (𝕜 := ℂ) G x 2 * allOnes
      * subconst (𝕜 := ℂ) G x 1 = subconst (𝕜 := ℂ) G x 1 * (B * subconst (𝕜 := ℂ) G x 2 * allOnes)
      * subconst (𝕜 := ℂ) G x 1 by simp only [Matrix.mul_assoc]]
  ext u v
  rw [subconst_mul_mul_subconst_apply2, Matrix.smul_apply, DRGData.tildeJ_apply, smul_eq_mul]
  by_cases hu : G.dist x u = 1
  · by_cases hv : G.dist x v = 1
    · simp only [hu, hv, ite_true, one_mul, mul_one]
      rw [← Q.bm_apply_eq_of_adj' hM hu hyd, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single w]
      · simp only [allOnes_apply, mul_one, subconst_apply, distMatrix_apply, ite_true,
          SimpleGraph.dist_comm (u := w)]
      · intro b _ hb; rw [subconst_apply, ite_eq_right hb, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hv]
  · simp [hu]

include Q in
/-- `k = 1 + a₁ + b₁`. -/
theorem valency_eq_L40 :
    (valency G x : ℂ) = 1 + aval G x 1 + bval G x 1 := by
  obtain ⟨y, hy⟩ := Q.exists_adj
  have hyd : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hy
  have h1 := cval_add_aval_add_bval (Y.drg x) hyd
  rw [cval_one Y.connected (Y.drg x) hyd, ← bval_zero (Y.drg y), (Q.hbi y x 0).1,
    bval_zero (Y.drg x)] at h1
  rw [← h1]; push_cast; ring

/-- `(E*_i P E*_j)(E*_j R E*_l) = E*_i P E*_j R E*_l`. -/
theorem sandwich_mul_L40 (i j l : ℕ) (P R : Matrix X X ℂ) :
    (subconst (𝕜 := ℂ) G x i * P * subconst (𝕜 := ℂ) G x j)
        * (subconst (𝕜 := ℂ) G x j * R * subconst (𝕜 := ℂ) G x l)
      = subconst (𝕜 := ℂ) G x i * P * subconst (𝕜 := ℂ) G x j * R
        * subconst (𝕜 := ℂ) G x l := by
  have h : subconst (𝕜 := ℂ) G x j * (subconst (𝕜 := ℂ) G x j * (R * subconst (𝕜 := ℂ) G x l))
      = subconst (𝕜 := ℂ) G x j * (R * subconst (𝕜 := ℂ) G x l) := by
    rw [← Matrix.mul_assoc, subconst_mul_self]
  simp only [Matrix.mul_assoc, h]

include Q in
/-- `E*₁ E₁* E*₁ = (θ*₀-θ*₂)E*₁ + (θ*₁-θ*₂)Ã + θ*₂J̃`. -/
theorem e1_E1m_e1 :
    subconst (𝕜 := ℂ) G x 1 * Y.E1m * subconst (𝕜 := ℂ) G x 1
      = (Y.thetaNat 0 - Y.thetaNat 2) • subconst (𝕜 := ℂ) G x 1
        + (Y.thetaNat 1 - Y.thetaNat 2) • Y.tildeA + Y.thetaNat 2 • Y.tildeJ := by
  have h := DRGData.Fe_mul_E1m_eq_three (Y := Y) Y.connected Y.diamAll (j := 1) le_rfl
    (by have := Y.hD; omega)
  simp only [DRGData.Fe, Nat.sub_self, distMatrix_zero (𝕜 := ℂ) G Y.connected, Matrix.mul_one,
    subconst_mul_self, distMatrix_one, show (1 + 1 : ℕ) = 2 from rfl] at h
  rw [h, e1_dist2_e1_aux5A Y]
  rw [show subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1 = Y.tildeA from rfl]
  module

include Q in
/-- `E*₁ E₁* E*₀ E₁* E*₁ = θ*₁² J̃`. -/
theorem e1_E1m_e0_E1m_e1 :
    subconst (𝕜 := ℂ) G x 1 * Y.E1m * subconst (𝕜 := ℂ) G x 0 * Y.E1m * subconst (𝕜 := ℂ) G x 1
      = (Y.thetaNat 1 ^ 2) • Y.tildeJ := by
  rw [show subconst (𝕜 := ℂ) G x 1 * Y.E1m * subconst (𝕜 := ℂ) G x 0 * Y.E1m
      * subconst (𝕜 := ℂ) G x 1 = subconst (𝕜 := ℂ) G x 1 * (Y.E1m * subconst (𝕜 := ℂ) G x 0 * Y.E1m)
      * subconst (𝕜 := ℂ) G x 1 by simp only [Matrix.mul_assoc]]
  ext u v
  rw [subconst_mul_mul_subconst_apply2, Matrix.smul_apply, DRGData.tildeJ_apply, smul_eq_mul]
  have hc : (Y.E1m * subconst (𝕜 := ℂ) G x 0 * Y.E1m) u v = Y.E1m u x * Y.E1m x v := by
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · rw [Matrix.mul_apply, Finset.sum_eq_single x]
      · simp [subconst_apply]
      · intro b _ hb; simp [subconst_apply, hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
      intro c _
      by_cases hcb : c = b
      · subst hcb
        have : G.dist x c ≠ 0 := fun h => hb (SimpleGraph.Reachable.dist_eq_zero_iff
          (Y.connected.preconnected x c) |>.mp h).symm
        simp [subconst_apply, this]
      · simp [subconst_apply, hcb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hc, QPolyData.E1m_apply_aux, QPolyData.E1m_apply_aux]
  by_cases hu : G.dist x u = 1
  · by_cases hv : G.dist x v = 1
    · simp only [hu, hv, ite_true, SimpleGraph.dist_comm (u := u)]
      ring
    · simp [hv]
  · simp [hu]

include Q in
/-- `E*₁ E₁* E*₂ = θ*₂ (E*₁ J E*₂) + (θ*₁-θ*₂) E*₁ A E*₂ + (θ*₃-θ*₂) E*₁ A₃ E*₂`. -/
theorem e1_E1m_e2 :
    subconst (𝕜 := ℂ) G x 1 * Y.E1m * subconst (𝕜 := ℂ) G x 2
      = Y.thetaNat 2 • (subconst (𝕜 := ℂ) G x 1 * allOnes * subconst (𝕜 := ℂ) G x 2)
        + (Y.thetaNat 1 - Y.thetaNat 2)
            • (subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 2)
        + (Y.thetaNat 3 - Y.thetaNat 2)
            • (subconst (𝕜 := ℂ) G x 1 * distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 2) := by
  have h := DRGData.Fe_mul_E1m_eq_three (Y := Y) Y.connected Y.diamAll (j := 2) (by norm_num)
    (by have := Y.hD; omega)
  have hJ := DRGData.Fe_mul_Jm_eq_three (Y := Y) Y.connected Y.diamAll (j := 2) (by norm_num)
    (by have := Y.hD; omega)
  rw [DRGData.Jm_eq_allOnes Y.diamAll] at hJ
  simp only [DRGData.Fe, show (2 - 1 : ℕ) = 1 from rfl, show (2 + 1 : ℕ) = 3 from rfl,
    distMatrix_one] at h hJ
  rw [h, hJ]
  module

/-- Auxiliary: `(E*_i M E*_j)ᵀ = E*_j Mᵀ E*_i`. -/
theorem transpose_sandwich_L40 (i j : ℕ) (M : Matrix X X ℂ) :
    (subconst (𝕜 := ℂ) G x i * M * subconst (𝕜 := ℂ) G x j)ᵀ
      = subconst (𝕜 := ℂ) G x j * Mᵀ * subconst (𝕜 := ℂ) G x i := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, subconst_transpose, subconst_transpose,
    Matrix.mul_assoc]

include Q in
/-- The transpose of `e1_E1m_e2`. -/
theorem e2_E1m_e1 :
    subconst (𝕜 := ℂ) G x 2 * Y.E1m * subconst (𝕜 := ℂ) G x 1
      = Y.thetaNat 2 • (subconst (𝕜 := ℂ) G x 2 * allOnes * subconst (𝕜 := ℂ) G x 1)
        + (Y.thetaNat 1 - Y.thetaNat 2)
            • (subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1)
        + (Y.thetaNat 3 - Y.thetaNat 2)
            • (subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 1) := by
  have h := congrArg Matrix.transpose Q.e1_E1m_e2
  simp only [Matrix.transpose_add, Matrix.transpose_smul, transpose_sandwich_L40,
    Q.E1m_transpose_aux, DRGData.allOnes_transpose, adj_transpose, distMatrix_transpose] at h
  exact h

include Q in
/-- `(E*₁E₁*E*₁)² = β₀²E*₁ + 2β₀γÃ + γ²Ã² + (2β₀θ*₂ + 2γθ*₂a₁ + θ*₂²k)J̃`,
with `β₀ = θ*₀-θ*₂`, `γ = θ*₁-θ*₂`. -/
theorem e1_E1m_e1_sq :
    (subconst (𝕜 := ℂ) G x 1 * Y.E1m * subconst (𝕜 := ℂ) G x 1)
        * (subconst (𝕜 := ℂ) G x 1 * Y.E1m * subconst (𝕜 := ℂ) G x 1)
      = (Y.thetaNat 0 - Y.thetaNat 2) ^ 2 • subconst (𝕜 := ℂ) G x 1
        + (2 * (Y.thetaNat 0 - Y.thetaNat 2) * (Y.thetaNat 1 - Y.thetaNat 2)) • Y.tildeA
        + (Y.thetaNat 1 - Y.thetaNat 2) ^ 2 • (Y.tildeA * Y.tildeA)
        + (2 * (Y.thetaNat 0 - Y.thetaNat 2) * Y.thetaNat 2
            + 2 * (Y.thetaNat 1 - Y.thetaNat 2) * Y.thetaNat 2 * aval G x 1
            + Y.thetaNat 2 ^ 2 * valency G x) • Y.tildeJ := by
  obtain ⟨hJA, hAJ, -⟩ := Q.tildeJA_aux5D
  rw [Q.e1_E1m_e1]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, subconst_mul_self,
    (DRGData.tildeA_mul_e1star Y).1, (DRGData.tildeA_mul_e1star Y).2,
    (DRGData.tildeJ_mul_e1star Y).1, (DRGData.tildeJ_mul_e1star Y).2, hJA, hAJ,
    DRGData.tildeJ_mul_tildeJ, smul_smul]
  module

include Q in
/-- `(E*₁E₁*E*₂)(E*₂E₁*E*₁) = δ₃² E*₁A₃E*₂A₃E*₁ + (combination of E*₁, Ã, Ã², J̃)`. -/
theorem e1_E1m_e2_E1m_e1 : ∃ cJ : ℂ,
    (subconst (𝕜 := ℂ) G x 1 * Y.E1m * subconst (𝕜 := ℂ) G x 2)
        * (subconst (𝕜 := ℂ) G x 2 * Y.E1m * subconst (𝕜 := ℂ) G x 1)
      = (Y.thetaNat 3 - Y.thetaNat 2) ^ 2 • (subconst (𝕜 := ℂ) G x 1 * distMatrix (𝕜 := ℂ) G 3
            * subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 1)
        + ((Y.thetaNat 1 - Y.thetaNat 2) ^ 2 * ((valency G x : ℂ) - cval G x 2)
            - 2 * (Y.thetaNat 1 - Y.thetaNat 2) * (Y.thetaNat 3 - Y.thetaNat 2) * bval G x 2)
            • subconst (𝕜 := ℂ) G x 1
        + ((Y.thetaNat 1 - Y.thetaNat 2) ^ 2 * ((aval G x 1 : ℂ) - cval G x 2)
            - 2 * (Y.thetaNat 1 - Y.thetaNat 2) * (Y.thetaNat 3 - Y.thetaNat 2) * bval G x 2)
            • Y.tildeA
        - (Y.thetaNat 1 - Y.thetaNat 2) ^ 2 • (Y.tildeA * Y.tildeA)
        + cJ • Y.tildeJ := by
  have hA : adj (𝕜 := ℂ) G ∈ boseMesner (𝕜 := ℂ) G := by
    rw [← distMatrix_one (𝕜 := ℂ) G]
    exact distMatrix_mem_boseMesner (x := x) Y.connected Y.drg Q.hbi 1
  have hA3 := distMatrix_mem_boseMesner (x := x) Y.connected Y.drg Q.hbi 3
  have hJ := Q.allOnes_mem_boseMesner_L40
  obtain ⟨kJJ, hJJ⟩ := Q.e1_J_e2_mul_e1 hJ
  obtain ⟨kJA, hJA⟩ := Q.e1_J_e2_mul_e1 hA
  obtain ⟨kJ3, hJ3⟩ := Q.e1_J_e2_mul_e1 hA3
  obtain ⟨kAJ, hAJ⟩ := Q.e1_mul_e2_J_e1 hA
  obtain ⟨k3J, h3J⟩ := Q.e1_mul_e2_J_e1 hA3
  set s1 := Y.thetaNat 1
  set s2 := Y.thetaNat 2
  set s3 := Y.thetaNat 3
  refine ⟨s2 ^ 2 * kJJ + s2 * (s1 - s2) * (kJA + kAJ) + s2 * (s3 - s2) * (kJ3 + k3J)
    + (s1 - s2) ^ 2 * ((cval G x 2 : ℂ) - 1)
    + 2 * (s1 - s2) * (s3 - s2) * bval G x 2, ?_⟩
  rw [Q.e1_E1m_e2, Q.e2_E1m_e1]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    sandwich_mul_L40, hJJ, hJA, hJ3, hAJ, h3J, Q.e1_adj_e2_adj_e1, Q.e1_adj_e2_dist3_e1,
    Q.e1_dist3_e2_adj_e1, smul_smul]
  module

include Q in
/-- The key identity behind the Terwilliger polynomial, before solving for
`E*₁A₃E*₂A₃E*₁`: sandwich `E₁* diag(pA x̂) E₁* = (k-θ₁)(k-θ₂)E₁*` between `E*₁` and expand. -/
theorem krein_sandwich_L40 :
    (((valency G x : ℂ) - Q.theta 1) * ((valency G x : ℂ) - Q.theta 2))
        • (subconst (𝕜 := ℂ) G x 1 * Y.E1m * subconst (𝕜 := ℂ) G x 1)
      = ((valency G x : ℂ) + Q.theta 1 * Q.theta 2)
          • (subconst (𝕜 := ℂ) G x 1 * Y.E1m * subconst (𝕜 := ℂ) G x 0 * Y.E1m
              * subconst (𝕜 := ℂ) G x 1)
        + ((aval G x 1 : ℂ) - Q.theta 1 - Q.theta 2)
          • ((subconst (𝕜 := ℂ) G x 1 * Y.E1m * subconst (𝕜 := ℂ) G x 1)
              * (subconst (𝕜 := ℂ) G x 1 * Y.E1m * subconst (𝕜 := ℂ) G x 1))
        + (cval G x 2 : ℂ)
          • ((subconst (𝕜 := ℂ) G x 1 * Y.E1m * subconst (𝕜 := ℂ) G x 2)
              * (subconst (𝕜 := ℂ) G x 2 * Y.E1m * subconst (𝕜 := ℂ) G x 1)) := by
  have h := congrArg (fun M => subconst (𝕜 := ℂ) G x 1 * M * subconst (𝕜 := ℂ) G x 1)
    Q.E1m_diag_pA_E1m
  simp only [Q.diag_pA_eq, Matrix.mul_smul, Matrix.smul_mul] at h
  rw [sandwich_mul_L40, sandwich_mul_L40, ← h]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- The coefficients `c₀, c₁, c₂` of `c₂δ₃² · p⁻⁻`, as functions of
`k, a₁, c₂, b₂, θ₁, θ₂, θ*₀, θ*₁, θ*₂, θ*₃`. -/
def twCoeff0 (k a1 c2 b2 th1 th2 s0 s1 s2 s3 : ℂ) : ℂ :=
  (k - th1) * (k - th2) * (s0 - s2) - (a1 - th1 - th2) * (s0 - s2) ^ 2
    - c2 * (s1 - s2) ^ 2 * (k - c2) + 2 * c2 * (s1 - s2) * (s3 - s2) * b2

/-- See `twCoeff0`. -/
def twCoeff1 (k a1 c2 b2 th1 th2 s0 s1 s2 s3 : ℂ) : ℂ :=
  (k - th1) * (k - th2) * (s1 - s2) - 2 * (a1 - th1 - th2) * (s0 - s2) * (s1 - s2)
    - c2 * (s1 - s2) ^ 2 * (a1 - c2) + 2 * c2 * (s1 - s2) * (s3 - s2) * b2

/-- See `twCoeff0`. -/
def twCoeff2 (a1 c2 th1 th2 s1 s2 : ℂ) : ℂ :=
  -(a1 - th1 - th2) * (s1 - s2) ^ 2 + c2 * (s1 - s2) ^ 2

include Q in
/-- **Explicit form of `E*₁A₃E*₂A₃E*₁`** (the analogue of Gavrilyuk–Koolen,
arXiv:1403.4027, Lemma 4.6, obtained here from the Krein condition `q¹₁ₕ = 0` for `h ≥ 3`
instead of from triple intersection numbers):
`c₂(θ*₃-θ*₂)² E*₁A₃E*₂A₃E*₁ = c_J J̃ + c₀E*₁ + c₁Ã + c₂'Ã²` with the explicit `c₀, c₁, c₂'`
of `twCoeff0/1/2`. -/
theorem e1_dist3_e2_dist3_e1_explicit : ∃ cJ : ℂ,
    ((cval G x 2 : ℂ) * (Y.thetaNat 3 - Y.thetaNat 2) ^ 2)
        • (subconst (𝕜 := ℂ) G x 1 * distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 2
            * distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 1)
      = cJ • Y.tildeJ
        + twCoeff0 (valency G x : ℂ) (aval G x 1) (cval G x 2) (bval G x 2) (Q.theta 1) (Q.theta 2)
            (Y.thetaNat 0) (Y.thetaNat 1) (Y.thetaNat 2) (Y.thetaNat 3) • subconst (𝕜 := ℂ) G x 1
        + twCoeff1 (valency G x : ℂ) (aval G x 1) (cval G x 2) (bval G x 2) (Q.theta 1) (Q.theta 2)
            (Y.thetaNat 0) (Y.thetaNat 1) (Y.thetaNat 2) (Y.thetaNat 3) • Y.tildeA
        + twCoeff2 (aval G x 1 : ℂ) (cval G x 2) (Q.theta 1) (Q.theta 2)
            (Y.thetaNat 1) (Y.thetaNat 2) • (Y.tildeA * Y.tildeA) := by
  obtain ⟨u, hu⟩ := Q.e1_E1m_e2_E1m_e1
  have hK := Q.krein_sandwich_L40
  rw [Q.e1_E1m_e1_sq, hu, Q.e1_E1m_e0_E1m_e1, Q.e1_E1m_e1] at hK
  set k : ℂ := (valency G x : ℂ)
  set a1 : ℂ := (aval G x 1 : ℂ)
  set c2 : ℂ := (cval G x 2 : ℂ)
  set b2 : ℂ := (bval G x 2 : ℂ)
  set th1 := Q.theta 1
  set th2 := Q.theta 2
  set s0 := Y.thetaNat 0
  set s1 := Y.thetaNat 1
  set s2 := Y.thetaNat 2
  set s3 := Y.thetaNat 3
  refine ⟨(k - th1) * (k - th2) * s2 - (k + th1 * th2) * s1 ^ 2
    - (a1 - th1 - th2) * (2 * (s0 - s2) * s2 + 2 * (s1 - s2) * s2 * a1 + s2 ^ 2 * k)
    - c2 * u, ?_⟩
  simp only [twCoeff0, twCoeff1, twCoeff2]
  linear_combination (norm := module) (-1 : ℂ) • hK

/-! ### The Terwilliger polynomial -/

/-- The Terwilliger polynomial as a function of the parameters
`k, a₁, c₂, b₂, θ₁, θ₂, θ*₀, θ*₁, θ*₂, θ*₃`:
`T(λ) = p⁺⁺(λ)p⁻⁻(λ) - (p⁺⁻(λ))²` with `p⁺⁺(λ) = -λ² + (a₁-c₂)λ + (k-c₂)`,
`p⁺⁻(λ) = -b₂(λ+1)` and `p⁻⁻(λ) = (c₀ + c₁λ + c₂'λ²)/(c₂(θ*₃-θ*₂)²)` with `c₀, c₁, c₂'`
from `twCoeff0/1/2`. -/
def terwilligerPolyOf (k a1 c2 b2 th1 th2 s0 s1 s2 s3 : ℂ) : Polynomial ℂ :=
  quartic_aux5D (a1 - c2) (k - c2) (b2 ^ 2)
    (twCoeff0 k a1 c2 b2 th1 th2 s0 s1 s2 s3 / (c2 * (s3 - s2) ^ 2))
    (twCoeff1 k a1 c2 b2 th1 th2 s0 s1 s2 s3 / (c2 * (s3 - s2) ^ 2))
    (twCoeff2 a1 c2 th1 th2 s1 s2 / (c2 * (s3 - s2) ^ 2))

/-- **The Terwilliger polynomial** `T(λ)` of a `Q`-polynomial distance-regular graph
(Gavrilyuk–Koolen, arXiv:1403.4027, §4; Lecture 40 of the notes).  It is built only from
`k, a₁, c₂, b₂`, the eigenvalues `θ₁, θ₂` and the dual eigenvalues `θ*₀, …, θ*₃`, all of
which are independent of the base vertex (`terwilligerPoly_rebase`).  The coefficients of
`p⁻⁻` are given in closed form (`e1_dist3_e2_dist3_e1_explicit`); they are derived here from
the Krein condition rather than from Gavrilyuk–Koolen's Lemma 4.6, so their shape differs from
the formula printed there. -/
def terwilligerPoly : Polynomial ℂ :=
  terwilligerPolyOf (valency G x) (aval G x 1) (cval G x 2) (bval G x 2) (Q.theta 1) (Q.theta 2)
    (Y.thetaNat 0) (Y.thetaNat 1) (Y.thetaNat 2) (Y.thetaNat 3)

/-- The quantity `p⁻⁻(λ)` of the Terwilliger polynomial. -/
def pMinusMinus (η : ℂ) : ℂ :=
  (twCoeff0 (valency G x) (aval G x 1) (cval G x 2) (bval G x 2) (Q.theta 1) (Q.theta 2)
      (Y.thetaNat 0) (Y.thetaNat 1) (Y.thetaNat 2) (Y.thetaNat 3)
    + twCoeff1 (valency G x) (aval G x 1) (cval G x 2) (bval G x 2) (Q.theta 1) (Q.theta 2)
      (Y.thetaNat 0) (Y.thetaNat 1) (Y.thetaNat 2) (Y.thetaNat 3) * η
    + twCoeff2 (aval G x 1) (cval G x 2) (Q.theta 1) (Q.theta 2) (Y.thetaNat 1) (Y.thetaNat 2)
      * η ^ 2) / ((cval G x 2 : ℂ) * (Y.thetaNat 3 - Y.thetaNat 2) ^ 2)

/-- `p⁺⁺(λ) = -λ² + (a₁-c₂)λ + (k-c₂)`. -/
def pPlusPlus (G : SimpleGraph X) (x : X) (η : ℂ) : ℂ :=
  -η ^ 2 + ((aval G x 1 : ℂ) - cval G x 2) * η + ((valency G x : ℂ) - cval G x 2)

/-- `T(η) = p⁺⁺(η)p⁻⁻(η) - b₂²(η+1)²`. -/
theorem terwilligerPoly_eval (η : ℂ) :
    Q.terwilligerPoly.eval η
      = pPlusPlus G x η * Q.pMinusMinus η - (bval G x 2 : ℂ) ^ 2 * (η + 1) ^ 2 := by
  rw [terwilligerPoly, terwilligerPolyOf, quartic_eval_aux5D, pPlusPlus, pMinusMinus]
  ring

/-- `deg T ≤ 4`. -/
theorem terwilligerPoly_natDegree_le : Q.terwilligerPoly.natDegree ≤ 4 :=
  quartic_natDegree_aux5D _ _ _ _ _ _

include Q in
/-- `θ*₃ ≠ θ*₂` (the dual eigenvalues are distinct). -/
theorem thetaNat_three_ne_two : Y.thetaNat 3 - Y.thetaNat 2 ≠ 0 := by
  have hD := Y.hD
  rw [DRGData.thetaNat_of_le (by omega), DRGData.thetaNat_of_le (by omega), sub_ne_zero]
  intro h
  have h' := Q.thetaStar_injective (Complex.ofReal_injective h)
  simp at h'

include Q in
/-- The normalizer `c₂(θ*₃-θ*₂)²` of `p⁻⁻` is nonzero. -/
theorem twNormalizer_ne_zero : (cval G x 2 : ℂ) * (Y.thetaNat 3 - Y.thetaNat 2) ^ 2 ≠ 0 :=
  mul_ne_zero Q.bval_one_cval_two_ne_zero.2 (pow_ne_zero 2 Q.thetaNat_three_ne_two)

/-- `E*₁A₃E*₂A₃E*₁ = c_J J̃ + c₀E*₁ + c₁Ã + c₂Ã²` with `c₀ + c₁λ + c₂λ² = p⁻⁻(λ)`. -/
theorem e1_dist3_e2_dist3_e1_pMinusMinus : ∃ cJ c0 c1 c2 : ℂ,
    subconst (𝕜 := ℂ) G x 1 * distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 2
        * distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 1
      = cJ • Y.tildeJ + c0 • subconst (𝕜 := ℂ) G x 1 + c1 • Y.tildeA + c2 • (Y.tildeA * Y.tildeA)
      ∧ ∀ η, c0 + c1 * η + c2 * η ^ 2 = Q.pMinusMinus η := by
  obtain ⟨cJ, h⟩ := Q.e1_dist3_e2_dist3_e1_explicit
  set N := (cval G x 2 : ℂ) * (Y.thetaNat 3 - Y.thetaNat 2) ^ 2 with hN
  have hN0 : N ≠ 0 := Q.twNormalizer_ne_zero
  refine ⟨cJ / N, twCoeff0 (valency G x) (aval G x 1) (cval G x 2) (bval G x 2) (Q.theta 1)
      (Q.theta 2) (Y.thetaNat 0) (Y.thetaNat 1) (Y.thetaNat 2) (Y.thetaNat 3) / N,
    twCoeff1 (valency G x) (aval G x 1) (cval G x 2) (bval G x 2) (Q.theta 1)
      (Q.theta 2) (Y.thetaNat 0) (Y.thetaNat 1) (Y.thetaNat 2) (Y.thetaNat 3) / N,
    twCoeff2 (aval G x 1) (cval G x 2) (Q.theta 1) (Q.theta 2) (Y.thetaNat 1) (Y.thetaNat 2) / N,
    ?_, fun η => ?_⟩
  · have h2 := congrArg (fun M => N⁻¹ • M) h
    simp only [smul_smul, inv_mul_cancel₀ hN0, one_smul, smul_add] at h2
    rw [h2]
    simp only [div_eq_inv_mul]
  · rw [pMinusMinus, ← hN]
    field_simp

/-- **The local eigenvalue is a root of the Terwilliger polynomial** (base-vertex form, for a
single thin `T(x)`-module).  If `W` is a thin `T(x)`-module and `w ∈ W` is a nonzero vector
of `E*₁V` with `J̃w = 0` and `Ãw = ηw`, then `T(η) = 0`.  This is the module-wise form of
Gavrilyuk–Koolen (arXiv:1403.4027), Theorem 4.2; no irreducibility is needed. -/
theorem terwilligerPoly_eval_eq_zero_of_mem {W : Submodule ℂ (X → ℂ)}
    (hstab : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule G x W) {w : X → ℂ} (hwW : w ∈ W) (hw0 : w ≠ 0) {η : ℂ}
    (hw1 : subconst (𝕜 := ℂ) G x 1 *ᵥ w = w) (hwJ : Y.tildeJ *ᵥ w = 0)
    (hwA : Y.tildeA *ᵥ w = η • w) :
    Q.terwilligerPoly.eval η = 0 := by
  obtain ⟨cJ, c0, c1, c2, hc, hpm⟩ := Q.e1_dist3_e2_dist3_e1_pMinusMinus
  have hfr := hthin 2
  have hA : adj (𝕜 := ℂ) G ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
    adj_mem_subconstituentAlgebra G x
  have hA3 : distMatrix (𝕜 := ℂ) G 3 ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
    boseMesner_le_subconstituentAlgebra G x
      (distMatrix_mem_boseMesner (x := x) Y.connected Y.drg Q.hbi 3)
  set p := (subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G) *ᵥ w with hp
  set q := (subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 3) *ᵥ w with hq
  have hpW : p ∈ subconstImage (𝕜 := ℂ) G x 2 W := by
    refine (mem_matImage).mpr ⟨adj (𝕜 := ℂ) G *ᵥ w, hstab _ hA w hwW, ?_⟩
    rw [hp, Matrix.mulVec_mulVec]
  have hqW : q ∈ subconstImage (𝕜 := ℂ) G x 2 W := by
    refine (mem_matImage).mpr ⟨distMatrix (𝕜 := ℂ) G 3 *ᵥ w, hstab _ hA3 w hwW, ?_⟩
    rw [hq, Matrix.mulVec_mulVec]
  have hdep : p = 0 ∨ ∃ c : ℂ, q = c • p := by
    by_cases hp0 : p = 0
    · exact Or.inl hp0
    · exact Or.inr (exists_smul_of_finrank_le_one_complex hfr hpW hqW hp0)
  have hgram := gram_aux5C hdep
  rw [plus_plus_norm_aux5C Q hw1 hwJ hwA, minus_minus_norm Q hc hw1 hwJ hwA,
    plus_minus_aux5C Q hw1 hwJ hwA, minus_plus_aux5C Q hw1 hwJ hwA, hpm] at hgram
  have hn : star w ⬝ᵥ w ≠ 0 := fun h => hw0 (cr_star_dotProduct_self_eq_zero h)
  have hn2 : (star w ⬝ᵥ w) ^ 2 ≠ 0 := pow_ne_zero 2 hn
  rw [terwilligerPoly_eval, pPlusPlus]
  have key : ((-η ^ 2 + ((aval G x 1 : ℂ) - cval G x 2) * η + ((valency G x : ℂ) - cval G x 2))
        * Q.pMinusMinus η - (bval G x 2 : ℂ) ^ 2 * (η + 1) ^ 2) * (star w ⬝ᵥ w) ^ 2 = 0 := by
    linear_combination hgram
  exact (mul_eq_zero.mp key).resolve_right hn2

include Q in
/-- `p⁺⁺(-1) = b₁`. -/
theorem pPlusPlus_neg_one : pPlusPlus G x (-1) = (bval G x 1 : ℂ) := by
  rw [pPlusPlus, Q.valency_eq_L40]; ring

/-- **The Terwilliger polynomial is nonzero.**  (If it vanished, `p⁻⁻` would be the constant
`-b₂²`, and then `T(-1) = p⁺⁺(-1)p⁻⁻(-1) = -b₁b₂² ≠ 0`.) -/
theorem terwilligerPoly_ne_zero : Q.terwilligerPoly ≠ 0 := by
  intro h0
  have h := h0
  rw [terwilligerPoly, terwilligerPolyOf] at h
  obtain ⟨h2, h1, hc0⟩ := quartic_eq_zero_coeffs_aux5D h
  have hpm : Q.pMinusMinus (-1) = -(bval G x 2 : ℂ) ^ 2 := by
    have : Q.pMinusMinus (-1)
        = twCoeff0 (valency G x) (aval G x 1) (cval G x 2) (bval G x 2) (Q.theta 1) (Q.theta 2)
            (Y.thetaNat 0) (Y.thetaNat 1) (Y.thetaNat 2) (Y.thetaNat 3)
            / ((cval G x 2 : ℂ) * (Y.thetaNat 3 - Y.thetaNat 2) ^ 2)
          + twCoeff1 (valency G x) (aval G x 1) (cval G x 2) (bval G x 2) (Q.theta 1) (Q.theta 2)
            (Y.thetaNat 0) (Y.thetaNat 1) (Y.thetaNat 2) (Y.thetaNat 3)
            / ((cval G x 2 : ℂ) * (Y.thetaNat 3 - Y.thetaNat 2) ^ 2) * (-1)
          + twCoeff2 (aval G x 1) (cval G x 2) (Q.theta 1) (Q.theta 2) (Y.thetaNat 1)
            (Y.thetaNat 2) / ((cval G x 2 : ℂ) * (Y.thetaNat 3 - Y.thetaNat 2) ^ 2) * (-1) ^ 2 := by
      rw [pMinusMinus]; ring
    rw [this, h2, h1, hc0]; ring
  have hev := congrArg (Polynomial.eval (-1 : ℂ)) h0
  rw [terwilligerPoly_eval, Q.pPlusPlus_neg_one, hpm, Polynomial.eval_zero] at hev
  have hb1 := Q.bval_one_cval_two_ne_zero.1
  have hb2 : (bval G x 2 : ℂ) ≠ 0 := by exact_mod_cast Q.bval_two_ne_zero
  have : (bval G x 1 : ℂ) * (bval G x 2 : ℂ) ^ 2 = 0 := by linear_combination -hev
  rcases mul_eq_zero.mp this with h | h
  · exact hb1 h
  · exact hb2 (pow_eq_zero_iff (by norm_num) |>.mp h)

/-- `p⁺⁺(η) ≠ 0` at every root `η` of the Terwilliger polynomial. -/
theorem pPlusPlus_ne_zero_of_root {η : ℂ} (hη : Q.terwilligerPoly.eval η = 0) :
    pPlusPlus G x η ≠ 0 := by
  intro h
  rw [terwilligerPoly_eval, h, zero_mul, zero_sub, neg_eq_zero] at hη
  have hb2 : (bval G x 2 : ℂ) ≠ 0 := by exact_mod_cast Q.bval_two_ne_zero
  have h1 : η = -1 := by
    rcases mul_eq_zero.mp hη with h' | h'
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h') hb2
    · linear_combination (pow_eq_zero_iff (by norm_num) |>.mp h')
  rw [h1, Q.pPlusPlus_neg_one] at h
  exact Q.bval_one_cval_two_ne_zero.1 h

include Q in
/-- `p⁺⁺(η) ≠ 0` at every local eigenvalue: if `w ∈ E*₁V` is nonzero with `J̃w = 0` and
`Ãw = ηw`, then `p⁺⁺(η) = ‖E*₂Aw‖²/‖w‖² ≠ 0`. -/
theorem pPlusPlus_ne_zero_of_eigen {w : X → ℂ} {η : ℂ} (hw0 : w ≠ 0)
    (hw1 : subconst (𝕜 := ℂ) G x 1 *ᵥ w = w) (hwJ : Y.tildeJ *ᵥ w = 0)
    (hwA : Y.tildeA *ᵥ w = η • w) : pPlusPlus G x η ≠ 0 := by
  intro h
  have hpp := plus_plus_norm_aux5C Q hw1 hwJ hwA
  rw [show (-η ^ 2 + ((aval G x 1 : ℂ) - cval G x 2) * η + ((valency G x : ℂ) - cval G x 2))
      = pPlusPlus G x η from rfl, h, zero_mul] at hpp
  have hp0 := cr_star_dotProduct_self_eq_zero hpp
  have hpm := plus_minus_aux5C Q hw1 hwJ hwA
  rw [hp0, star_zero, zero_dotProduct] at hpm
  have hn : star w ⬝ᵥ w ≠ 0 := fun h => hw0 (cr_star_dotProduct_self_eq_zero h)
  have hb2 : (bval G x 2 : ℂ) ≠ 0 := by exact_mod_cast Q.bval_two_ne_zero
  have h1 : η = -1 := by
    have := (mul_eq_zero.mp hpm.symm).resolve_right hn
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd (neg_eq_zero.mp h') hb2
    · linear_combination h'
  rw [h1, Q.pPlusPlus_neg_one] at h
  exact Q.bval_one_cval_two_ne_zero.1 h

/-- **Base-vertex independence**: the Terwilliger polynomial computed at any other base
vertex is the same polynomial. -/
theorem terwilligerPoly_rebase (z : X) : (Q.rebase z).terwilligerPoly = Q.terwilligerPoly := by
  have hk : (valency G z : ℂ) = valency G x := by
    rw [← bval_zero (Y.drg z), (Q.hbi z x 0).1, bval_zero (Y.drg x)]
  rw [terwilligerPoly, terwilligerPoly, hk, (Q.hbi z x 1).2.1, (Q.hbi z x 2).2.2,
    (Q.hbi z x 2).1]
  rfl

include Q in
/-- A vector of `E*₁W`, for `W` a `T(x)`-module with `E*₀W = 0`, is killed by `J̃`. -/
theorem tildeJ_mulVec_eq_zero_of_e0_bot {W : Submodule ℂ (X → ℂ)}
    (hstab : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (h0 : subconstImage (𝕜 := ℂ) G x 0 W = ⊥) {v : X → ℂ} (hvW : v ∈ W)
    (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) : Y.tildeJ *ᵥ v = 0 := by
  refine DRGData.qe_tildeJ_mulVec_eq_zero Y hv1 ?_
  have hJv : allOnes *ᵥ v ∈ W := hstab _ Q.allOnes_mem_T v hvW
  have hmem : subconst (𝕜 := ℂ) G x 0 *ᵥ (allOnes *ᵥ v) ∈ subconstImage (𝕜 := ℂ) G x 0 W :=
    (mem_matImage).mpr ⟨_, hJv, rfl⟩
  rw [h0, Submodule.mem_bot] at hmem
  have hx := congrFun hmem x
  simp only [Matrix.mulVec, dotProduct, subconst_apply, allOnes_apply, one_mul, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, SimpleGraph.dist_self,
    Pi.zero_apply] at hx
  exact hx

/-- Membership in `E*ᵢW` for a `T(x)`-module `W`: `v ∈ W` and `E*ᵢv = v`. -/
theorem mem_subconstImage_iff_L40 {W : Submodule ℂ (X → ℂ)}
    (hstab : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W) {i : ℕ}
    {v : X → ℂ} :
    v ∈ subconstImage (𝕜 := ℂ) G x i W ↔ v ∈ W ∧ subconst (𝕜 := ℂ) G x i *ᵥ v = v := by
  constructor
  · intro hv
    obtain ⟨u, hu, rfl⟩ := (mem_matImage).mp hv
    refine ⟨hstab _ (subconst_mem_T (G := G) (x := x) i) u hu, ?_⟩
    rw [Matrix.mulVec_mulVec, subconst_mul_self]
  · rintro ⟨hv, h⟩
    exact (mem_matImage).mpr ⟨v, hv, h⟩

/-- **The local eigenvalue of a thin module of endpoint `≥ 1` is a root of `T`**
(base vertex `x`).  `W` need not be irreducible. -/
theorem terwilligerPoly_eval_eq_zero_of_e0_bot {W : Submodule ℂ (X → ℂ)}
    (hstab : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule G x W) (h0 : subconstImage (𝕜 := ℂ) G x 0 W = ⊥) {v : X → ℂ}
    (hv : v ∈ subconstImage (𝕜 := ℂ) G x 1 W) (hv0 : v ≠ 0) {η : ℂ}
    (hvA : Y.tildeA *ᵥ v = η • v) : Q.terwilligerPoly.eval η = 0 := by
  obtain ⟨hvW, hv1⟩ := (mem_subconstImage_iff_L40 hstab).mp hv
  exact Q.terwilligerPoly_eval_eq_zero_of_mem hstab hthin hvW hv0 hv1
    (Q.tildeJ_mulVec_eq_zero_of_e0_bot hstab h0 hvW hv1) hvA

include Q in
/-- On a thin `T(x)`-module, `Ã` acts on the (at most one-dimensional) space `E*₁W` by a scalar:
the *local eigenvalue* of `W`. -/
theorem exists_local_eigenvalue {W : Submodule ℂ (X → ℂ)}
    (hstab : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule G x W) {v : X → ℂ} (hv : v ∈ subconstImage (𝕜 := ℂ) G x 1 W)
    (hv0 : v ≠ 0) : ∃ η : ℂ, Y.tildeA *ᵥ v = η • v := by
  obtain ⟨hvW, hv1⟩ := (mem_subconstImage_iff_L40 hstab).mp hv
  have hAv : Y.tildeA *ᵥ v ∈ subconstImage (𝕜 := ℂ) G x 1 W := by
    rw [mem_subconstImage_iff_L40 hstab]
    refine ⟨hstab _ ?_ v hvW, ?_⟩
    · rw [DRGData.tildeA]
      exact mul_mem (mul_mem (subconst_mem_T (G := G) (x := x) 1)
        (adj_mem_subconstituentAlgebra G x)) (subconst_mem_T (G := G) (x := x) 1)
    · rw [Matrix.mulVec_mulVec, (DRGData.tildeA_mul_e1star Y).2]
  exact exists_smul_of_finrank_le_one_complex (hthin 1) hv hAv hv0

/-- **Every vertex**: if `W` is a thin module for `T(z)` (any vertex `z`) with `E*₀(z)W = 0`
and `v ∈ E*₁(z)W` is nonzero with `Ã(z)v = ηv`, then `η` is a root of the (vertex-free)
Terwilliger polynomial of `Q`.  This is Gavrilyuk–Koolen, arXiv:1403.4027, Theorem 4.2. -/
theorem terwilligerPoly_eval_eq_zero_at (z : X) {W : Submodule ℂ (X → ℂ)}
    (hstab : IsStable (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W)
    (hthin : ThinModule G z W) (h0 : subconstImage (𝕜 := ℂ) G z 0 W = ⊥) {v : X → ℂ}
    (hv : v ∈ subconstImage (𝕜 := ℂ) G z 1 W) (hv0 : v ≠ 0) {η : ℂ}
    (hvA : (subconst (𝕜 := ℂ) G z 1 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G z 1) *ᵥ v = η • v) :
    Q.terwilligerPoly.eval η = 0 := by
  rw [← Q.terwilligerPoly_rebase z]
  exact (Q.rebase z).terwilligerPoly_eval_eq_zero_of_e0_bot hstab hthin h0 hv hv0 hvA

include Q in
/-- `p⁺⁺(η) ≠ 0` at the local eigenvalue of a thin `T(z)`-module of endpoint `≥ 1`, for any
vertex `z`. -/
theorem pPlusPlus_ne_zero_at (z : X) {W : Submodule ℂ (X → ℂ)}
    (hstab : IsStable (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W)
    (h0 : subconstImage (𝕜 := ℂ) G z 0 W = ⊥) {v : X → ℂ}
    (hv : v ∈ subconstImage (𝕜 := ℂ) G z 1 W) (hv0 : v ≠ 0) {η : ℂ}
    (hvA : (subconst (𝕜 := ℂ) G z 1 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G z 1) *ᵥ v = η • v) :
    pPlusPlus G x η ≠ 0 := by
  have hk : (valency G z : ℂ) = valency G x := by
    rw [← bval_zero (Y.drg z), (Q.hbi z x 0).1, bval_zero (Y.drg x)]
  have h := (Q.rebase z).pPlusPlus_ne_zero_of_eigen hv0
    ((mem_subconstImage_iff_L40 hstab).mp hv).2
    ((Q.rebase z).tildeJ_mulVec_eq_zero_of_e0_bot hstab h0
      ((mem_subconstImage_iff_L40 hstab).mp hv).1 ((mem_subconstImage_iff_L40 hstab).mp hv).2)
    hvA
  rwa [pPlusPlus, hk, (Q.hbi z x 1).2.1, (Q.hbi z x 2).2.2] at h

/-! ### Lemma 40.1: the five matrices on `E*₁W` -/

include Q in
/-- `A² = kI + a₁A + c₂A₂`. -/
theorem adj_mul_adj_L40 :
    adj (𝕜 := ℂ) G * adj (𝕜 := ℂ) G
      = (valency G x : ℂ) • (1 : Matrix X X ℂ) + (aval G x 1 : ℂ) • adj (𝕜 := ℂ) G
        + (cval G x 2 : ℂ) • distMatrix (𝕜 := ℂ) G 2 := by
  rw [show adj (𝕜 := ℂ) G * adj (𝕜 := ℂ) G = adj (𝕜 := ℂ) G * distMatrix (𝕜 := ℂ) G 1 by
      rw [distMatrix_one], adj_mul_distMatrix (x := x) Y.connected Y.drg Q.hbi le_rfl,
    bval_zero_eq_valency_aux5A Y, distMatrix_zero (𝕜 := ℂ) G Y.connected, distMatrix_one]

include Q in
/-- `E*₂ A N E*₁`-type decomposition: `E*₂ A A E*₁ = E*₂AE*₁AE*₁ + E*₂AE*₂AE*₁`. -/
theorem e2_adj_adj_e1 :
    subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1
      = subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G
          * subconst (𝕜 := ℂ) G x 1
        + subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G
          * subconst (𝕜 := ℂ) G x 1 := by
  have hD := Y.hD
  calc subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1
      = subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G
          * (∑ h ∈ Finset.range (D + 1), subconst (𝕜 := ℂ) G x h) * adj (𝕜 := ℂ) G
          * subconst (𝕜 := ℂ) G x 1 := by
        rw [sum_subconst_eq_one G x D Y.diam, Matrix.mul_one]
    _ = ∑ h ∈ Finset.range (D + 1), subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G
          * subconst (𝕜 := ℂ) G x h * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1 := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    _ = _ := by
        rw [Finset.sum_eq_add (1 : ℕ) 2 (by norm_num)]
        · intro h _ hh
          by_cases h0 : h = 0
          · subst h0
            rw [subconst_mul_adj_mul_subconst_eq_zero (Or.inl (by norm_num)), Matrix.zero_mul,
              Matrix.zero_mul]
          · rw [show subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x h
                * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1 = subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G
                * (subconst (𝕜 := ℂ) G x h * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1) by
                simp only [Matrix.mul_assoc],
              subconst_mul_adj_mul_subconst_eq_zero (i := h) (j := 1) (Or.inl (by omega)),
              Matrix.mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

include Q in
/-- `c₂ E*₂A₂E*₁ = E*₂AE*₁AE*₁ + E*₂AE*₂AE*₁ - a₁E*₂AE*₁`, i.e. `E*₂A₂E*₁ = (RF + FR - a₁R)E*₁/c₂`
(proof of Lemma 40.1 (iv)). -/
theorem e2_dist2_e1_decomp :
    (cval G x 2 : ℂ) • (subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 2
        * subconst (𝕜 := ℂ) G x 1)
      = subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1 * adj (𝕜 := ℂ) G
          * subconst (𝕜 := ℂ) G x 1
        + subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G
          * subconst (𝕜 := ℂ) G x 1
        - (aval G x 1 : ℂ) • (subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G
            * subconst (𝕜 := ℂ) G x 1) := by
  have h2 : (cval G x 2 : ℂ) • distMatrix (𝕜 := ℂ) G 2
      = adj (𝕜 := ℂ) G * adj (𝕜 := ℂ) G - (valency G x : ℂ) • (1 : Matrix X X ℂ)
        - (aval G x 1 : ℂ) • adj (𝕜 := ℂ) G := by
    rw [Q.adj_mul_adj_L40]; abel
  have h21 : subconst (𝕜 := ℂ) G x 2 * subconst (𝕜 := ℂ) G x 1 = 0 := by
    rw [subconst_mul_subconst]; simp
  calc (cval G x 2 : ℂ) • (subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 2
        * subconst (𝕜 := ℂ) G x 1)
      = subconst (𝕜 := ℂ) G x 2 * ((cval G x 2 : ℂ) • distMatrix (𝕜 := ℂ) G 2)
          * subconst (𝕜 := ℂ) G x 1 := by rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1
          - (aval G x 1 : ℂ) • (subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G
            * subconst (𝕜 := ℂ) G x 1) := by
        rw [h2]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, h21, smul_zero, sub_zero, Matrix.mul_assoc]
    _ = _ := by rw [Q.e2_adj_adj_e1]

section EndpointOne

variable {W : Submodule ℂ (X → ℂ)} {d : ℕ} {a xs : ℕ → ℂ}

/-- The `γ₁` of Lemma 40.1: `γ₁ = c₂b₂γ₀/(b₁ + γ₀(a₁+2-c₂) - γ₀²)` with `γ₀ = 1 + a₀(W)`. -/
def lemma40Gamma1 (G : SimpleGraph X) (x : X) (a0 : ℂ) : ℂ :=
  (cval G x 2 : ℂ) * bval G x 2 * (a0 + 1)
    / ((bval G x 1 : ℂ) + (a0 + 1) * ((aval G x 1 : ℂ) + 2 - cval G x 2) - (a0 + 1) ^ 2)

/-- Auxiliary: a vector of `E*₁W` lies in `W` and is fixed by `E*₁`. -/
theorem endpoint1_mem_e1 (h : EndpointOneHyp G x W d a xs) {v : X → ℂ}
    (hv : v ∈ subconstImage (𝕜 := ℂ) G x 1 W) :
    v ∈ W ∧ subconst (𝕜 := ℂ) G x 1 *ᵥ v = v :=
  (mem_subconstImage_iff_L40 h.stable).mp hv

/-- `Ãv = a₀(W)v` on `E*₁W`. -/
theorem endpoint1_tildeA_mulVec (h : EndpointOneHyp G x W d a xs) {v : X → ℂ}
    (hv : v ∈ subconstImage (𝕜 := ℂ) G x 1 W) : Y.tildeA *ᵥ v = a 0 • v := by
  have h0 := h.hasA 0 v hv
  rw [DRGData.tildeA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    (endpoint1_mem_e1 h hv).2]
  exact h0

include Q in
/-- `J̃v = 0` on `E*₁W` (endpoint `1`). -/
theorem endpoint1_tildeJ_mulVec (h : EndpointOneHyp G x W d a xs) {v : X → ℂ}
    (hv : v ∈ subconstImage (𝕜 := ℂ) G x 1 W) : Y.tildeJ *ᵥ v = 0 :=
  Q.tildeJ_mulVec_eq_zero_of_e0_bot h.stable (h.endpoint.2 0 (by norm_num))
    (endpoint1_mem_e1 h hv).1 (endpoint1_mem_e1 h hv).2

include Q in
/-- **Theorem 40.1 / Lemma 40.2 input**: the local eigenvalue `a₀(W)` of a thin irreducible
module of endpoint `1` is a root of the Terwilliger polynomial. -/
theorem terwilligerPoly_eval_endpoint1 (h : EndpointOneHyp G x W d a xs) :
    Q.terwilligerPoly.eval (a 0) = 0 := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.endpoint.1
  exact Q.terwilligerPoly_eval_eq_zero_of_e0_bot h.stable h.thin (h.endpoint.2 0 (by norm_num))
    hv hv0 (endpoint1_tildeA_mulVec h hv)

include Q in
/-- `p⁺⁺(a₀(W)) ≠ 0` for a thin irreducible module of endpoint `1`. -/
theorem endpoint1_pPlusPlus_ne_zero (h : EndpointOneHyp G x W d a xs) :
    pPlusPlus G x (a 0) ≠ 0 := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.endpoint.1
  exact Q.pPlusPlus_ne_zero_of_eigen hv0 (endpoint1_mem_e1 h hv).2
    (Q.endpoint1_tildeJ_mulVec h hv) (endpoint1_tildeA_mulVec h hv)

include Q in
/-- **The denominator of `γ₁` is nonzero** (audit §5.2): for a thin irreducible module of
endpoint `1`, `b₁ + γ₀(a₁+2-c₂) - γ₀² ≠ 0` with `γ₀ = 1 + a₀(W)`.  Indeed this quantity equals
`p⁺⁺(a₀(W)) = ‖E*₂Av‖²/‖v‖²` for `0 ≠ v ∈ E*₁W`, which cannot vanish (else `E*₂Av = 0`, forcing
`a₀(W) = -1` and then `p⁺⁺(-1) = b₁ ≠ 0`). -/
theorem endpoint1_den_ne_zero (h : EndpointOneHyp G x W d a xs) :
    (bval G x 1 : ℂ) + (a 0 + 1) * ((aval G x 1 : ℂ) + 2 - cval G x 2) - (a 0 + 1) ^ 2 ≠ 0 := by
  have hp := Q.endpoint1_pPlusPlus_ne_zero h
  have he : (bval G x 1 : ℂ) + (a 0 + 1) * ((aval G x 1 : ℂ) + 2 - cval G x 2) - (a 0 + 1) ^ 2
      = pPlusPlus G x (a 0) := by
    rw [pPlusPlus, Q.valency_eq_L40]; ring
  rwa [he]

include Q in
/-- A thin irreducible module of endpoint `1` has diameter `d ≥ 1` (for `E*₂W = 0` would give
`E*₂Av = 0`, i.e. `p⁺⁺(a₀(W)) = 0`). -/
theorem endpoint1_diam_pos (h : EndpointOneHyp G x W d a xs) : 1 ≤ d := by
  by_contra hd
  have hd0 : d = 0 := by omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.endpoint.1
  obtain ⟨hvW, hv1⟩ := endpoint1_mem_e1 h hv
  have h2 : subconstImage (𝕜 := ℂ) G x 2 W = ⊥ := by
    by_contra hne
    have := (h.diam.2 2 hne).2
    omega
  have hp : (subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G) *ᵥ v = 0 := by
    have hmem : (subconst (𝕜 := ℂ) G x 2 * adj (𝕜 := ℂ) G) *ᵥ v
        ∈ subconstImage (𝕜 := ℂ) G x 2 W := by
      rw [← Matrix.mulVec_mulVec]
      exact (mem_matImage).mpr ⟨_, h.stable _ (adj_mem_subconstituentAlgebra G x) v hvW, rfl⟩
    rwa [h2, Submodule.mem_bot] at hmem
  have hpp := plus_plus_norm_aux5C Q hv1 (Q.endpoint1_tildeJ_mulVec h hv)
    (endpoint1_tildeA_mulVec h hv)
  rw [hp, star_zero, zero_dotProduct] at hpp
  have hn : star v ⬝ᵥ v ≠ 0 := fun h => hv0 (cr_star_dotProduct_self_eq_zero h)
  exact Q.endpoint1_pPlusPlus_ne_zero h ((mul_eq_zero.mp hpp.symm).resolve_right hn)

include Q in
/-- `γ₁(W)` of Theorem 16.1 is the `γ₁` of Lemma 40.1. -/
theorem endpoint1_gamma_one_eq (h : EndpointOneHyp G x W d a xs) :
    endpointOneGamma G x a xs 1 = lemma40Gamma1 G x (a 0) :=
  endpoint1_gamma_one h

include Q in
/-- **Lemma 40.1 (i)–(iii)** (`endpoint-at-most-one`), endpoint `1`: on `E*₁W`,
`J̃ = 0`, `E*₁ = 1`, `Ã = a₀(W)`. -/
theorem lemma40_1_endpoint1_i_ii_iii (h : EndpointOneHyp G x W d a xs) {v : X → ℂ}
    (hv : v ∈ subconstImage (𝕜 := ℂ) G x 1 W) :
    Y.tildeJ *ᵥ v = 0 ∧ subconst (𝕜 := ℂ) G x 1 *ᵥ v = v ∧ Y.tildeA *ᵥ v = a 0 • v :=
  ⟨Q.endpoint1_tildeJ_mulVec h hv, (endpoint1_mem_e1 h hv).2, endpoint1_tildeA_mulVec h hv⟩

include Q in
/-- **Lemma 40.1 (iv)** (`endpoint-at-most-one`), endpoint `1`: `A⁺v = (γ₁/c₂ - 1 - Ψ)v`
for `v ∈ E*₁W`.  Here `A⁺ = R⁻¹E*₂A₂E*₁ - ΨE*₁` (`aplusMat`) with `Ψ` a free parameter, as in
Lemma 39.3.  The step `R⁻¹Rv = v` needs `d(W) ≥ 1`, which is proved
(`endpoint1_diam_pos`) rather than assumed. -/
theorem lemma40_1_endpoint1_iv (h : EndpointOneHyp G x W d a xs) (Ψ : ℂ) {v : X → ℂ}
    (hv : v ∈ subconstImage (𝕜 := ℂ) G x 1 W) :
    aplusMat G x D Ψ *ᵥ v
      = (lemma40Gamma1 G x (a 0) / (cval G x 2 : ℂ) - 1 - Ψ) • v := by
  have hd := Q.endpoint1_diam_pos h
  obtain ⟨hvW, hv1⟩ := endpoint1_mem_e1 h hv
  have hc2 := Q.bval_one_cval_two_ne_zero.2
  set Rv := subconst (𝕜 := ℂ) G x 2 *ᵥ (adj (𝕜 := ℂ) G *ᵥ v) with hRv
  have hRvmem : Rv ∈ subconstImage (𝕜 := ℂ) G x (1 + 1) W :=
    (mem_matImage).mpr ⟨_, h.stable _ (adj_mem_subconstituentAlgebra G x) v hvW, rfl⟩
  have hF : subconst (𝕜 := ℂ) G x 1 *ᵥ (adj (𝕜 := ℂ) G *ᵥ v) = a 0 • v := h.hasA 0 v hv
  have hFR : subconst (𝕜 := ℂ) G x 2 *ᵥ (adj (𝕜 := ℂ) G *ᵥ Rv) = a 1 • Rv := h.hasA 1 Rv hRvmem
  have hdec := congrArg (fun M => M *ᵥ v) Q.e2_dist2_e1_decomp
  simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec] at hdec
  simp only [← Matrix.mulVec_mulVec, hv1, hF, Matrix.mulVec_smul, ← hRv, hFR] at hdec
  have hRinv : raisingInv G x D *ᵥ Rv = v := by
    have := raisingInv_raising_of_thin (D := D) Y.diam h.irred h.thin h.endpoint h.diam
      (i := 0) (Nat.zero_le d) (v := v) hv
    rw [ite_eq_left (by omega), raising_mulVec_eq Y.diam hv1] at this
    exact this
  have hX : (subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 2 * subconst (𝕜 := ℂ) G x 1) *ᵥ v
      = ((cval G x 2 : ℂ)⁻¹ * (a 0 + a 1 - aval G x 1)) • Rv := by
    have hdec' : (cval G x 2 : ℂ) • ((subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 2
        * subconst (𝕜 := ℂ) G x 1) *ᵥ v) = (a 0 + a 1 - aval G x 1) • Rv := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv1, hdec]; module
    rw [← smul_smul, ← hdec', smul_smul, inv_mul_cancel₀ hc2, one_smul]
  have ha1 := endpoint1_a_one h hd
  rw [Q.endpoint1_gamma_one_eq h] at ha1
  have hs : (cval G x 2 : ℂ)⁻¹ * (a 0 + a 1 - aval G x 1)
      = lemma40Gamma1 G x (a 0) / (cval G x 2 : ℂ) - 1 := by
    rw [ha1]; field_simp; ring
  rw [aplusMat, Matrix.sub_mulVec, Matrix.smul_mulVec, hv1]
  rw [show raisingInv G x D * subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 2
      * subconst (𝕜 := ℂ) G x 1 = raisingInv G x D * (subconst (𝕜 := ℂ) G x 2
      * distMatrix (𝕜 := ℂ) G 2 * subconst (𝕜 := ℂ) G x 1) by simp only [Matrix.mul_assoc],
    ← Matrix.mulVec_mulVec, hX, Matrix.mulVec_smul, hRinv, hs]
  module

include Q in
/-- **Lemma 40.1 (v)** (`endpoint-at-most-one`), endpoint `1`:
`A⁻v = (a₀(W)(γ₁/c₂ - 1 - 2Ψ) - a₂/c₂)v` for `v ∈ E*₁W`, with
`A⁻ = ÃA⁺ - (a₂/c₂ - Ψ)E*₁ + Ψ(J̃ - Ã - E*₁)` (`aminusMat`). -/
theorem lemma40_1_endpoint1_v (h : EndpointOneHyp G x W d a xs) (Ψ : ℂ) {v : X → ℂ}
    (hv : v ∈ subconstImage (𝕜 := ℂ) G x 1 W) :
    aminusMat Y Ψ *ᵥ v
      = (a 0 * (lemma40Gamma1 G x (a 0) / (cval G x 2 : ℂ) - 1 - 2 * Ψ)
          - (aval G x 2 : ℂ) / cval G x 2) • v := by
  obtain ⟨hJ, h1, hA⟩ := Q.lemma40_1_endpoint1_i_ii_iii h hv
  rw [aminusMat]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    Q.lemma40_1_endpoint1_iv h Ψ hv, Matrix.mulVec_smul, hA, hJ, h1]
  module

end EndpointOne

include Q in
/-- **Lemma 40.1** (`endpoint-at-most-one`), endpoint `1`, all five parts: for a thin
irreducible `T(x)`-module `W` of endpoint `1` and `v ∈ E*₁W`, the matrices
`J̃, E*₁, Ã, A⁺, A⁻` act on `v` by `0, 1, a₀(W), γ₁/c₂ - 1 - Ψ` and
`a₀(W)(γ₁/c₂ - 1 - 2Ψ) - a₂/c₂`, where `γ₁ = c₂b₂γ₀/(b₁ + γ₀(a₁+2-c₂) - γ₀²)`,
`γ₀ = 1 + a₀(W)` (`lemma40Gamma1`; its denominator is nonzero by `endpoint1_den_ne_zero`).
The Lean statement packages the module data as `EndpointOneHyp` (Theorem 16.1) and takes
`Ψ` as a free parameter, as `aplusMat`/`aminusMat` do. -/
theorem lemma40_1_endpoint1 {W : Submodule ℂ (X → ℂ)} {d : ℕ} {a xs : ℕ → ℂ}
    (h : EndpointOneHyp G x W d a xs) (Ψ : ℂ) {v : X → ℂ}
    (hv : v ∈ subconstImage (𝕜 := ℂ) G x 1 W) :
    Y.tildeJ *ᵥ v = 0 ∧ subconst (𝕜 := ℂ) G x 1 *ᵥ v = v ∧ Y.tildeA *ᵥ v = a 0 • v
      ∧ aplusMat G x D Ψ *ᵥ v = (lemma40Gamma1 G x (a 0) / (cval G x 2 : ℂ) - 1 - Ψ) • v
      ∧ aminusMat Y Ψ *ᵥ v = (a 0 * (lemma40Gamma1 G x (a 0) / (cval G x 2 : ℂ) - 1 - 2 * Ψ)
          - (aval G x 2 : ℂ) / cval G x 2) • v := by
  obtain ⟨h1, h2, h3⟩ := Q.lemma40_1_endpoint1_i_ii_iii h hv
  exact ⟨h1, h2, h3, Q.lemma40_1_endpoint1_iv h Ψ hv, Q.lemma40_1_endpoint1_v h Ψ hv⟩

/-- **Any base vertex**: for a thin irreducible `T(z)`-module of endpoint `1` (any vertex
`z`), `a₀(W)` is a root of the vertex-free Terwilliger polynomial of `Q`. -/
theorem terwilligerPoly_eval_endpoint1_at (z : X) {W : Submodule ℂ (X → ℂ)} {d : ℕ}
    {a xs : ℕ → ℂ} (h : EndpointOneHyp G z W d a xs) :
    Q.terwilligerPoly.eval (a 0) = 0 := by
  rw [← Q.terwilligerPoly_rebase z]
  exact (Q.rebase z).terwilligerPoly_eval_endpoint1 h

include Q in
/-- **Any base vertex**: the denominator of `γ₁` (intersection numbers taken at `z`, as in
Theorem 16.1) is nonzero for a thin irreducible `T(z)`-module of endpoint `1`. -/
theorem endpoint1_den_ne_zero_at (z : X) {W : Submodule ℂ (X → ℂ)} {d : ℕ}
    {a xs : ℕ → ℂ} (h : EndpointOneHyp G z W d a xs) :
    (bval G z 1 : ℂ) + (a 0 + 1) * ((aval G z 1 : ℂ) + 2 - cval G z 2) - (a 0 + 1) ^ 2 ≠ 0 :=
  (Q.rebase z).endpoint1_den_ne_zero h

include Q in
/-- **Any base vertex**: a thin irreducible `T(z)`-module of endpoint `1` has diameter `≥ 1`. -/
theorem endpoint1_diam_pos_at (z : X) {W : Submodule ℂ (X → ℂ)} {d : ℕ}
    {a xs : ℕ → ℂ} (h : EndpointOneHyp G z W d a xs) : 1 ≤ d :=
  (Q.rebase z).endpoint1_diam_pos h

/-- The Terwilliger polynomial has at most four roots (counted with multiplicity), so at most
four local eigenvalues occur, at every vertex. -/
theorem terwilligerPoly_roots_card_le : Q.terwilligerPoly.roots.card ≤ 4 :=
  (Polynomial.card_roots' _).trans Q.terwilligerPoly_natDegree_le

/-- The local eigenvalue of every thin irreducible endpoint-`1` module, at every vertex, lies in
the (vertex-free) root multiset of `T`. -/
theorem endpoint1_mem_roots_at (z : X) {W : Submodule ℂ (X → ℂ)} {d : ℕ}
    {a xs : ℕ → ℂ} (h : EndpointOneHyp G z W d a xs) : a 0 ∈ Q.terwilligerPoly.roots :=
  (Polynomial.mem_roots Q.terwilligerPoly_ne_zero).mpr (Q.terwilligerPoly_eval_endpoint1_at z h)

/-! ### Endpoint `0`: the primary module -/

section EndpointZero

/-- `A Sᵢ = bᵢ₋₁Sᵢ₋₁ + aᵢSᵢ + cᵢ₊₁Sᵢ₊₁` with the intersection numbers at `x`. -/
theorem adj_mulVec_sphereSum_L40 (Y : DRGData G x D) {i : ℕ} (hi : 1 ≤ i) :
    adj (𝕜 := ℂ) G *ᵥ sphereSum G x i
      = (bval G x (i - 1) : ℂ) • sphereSum G x (i - 1) + (aval G x i : ℂ) • sphereSum G x i
        + (cval G x (i + 1) : ℂ) • sphereSum G x (i + 1) :=
  adj_mulVec_sphereSum (Y.drg x) hi

/-- `E*_j A S₁` for the sphere sum `S₁ = E*₁𝟙`. -/
theorem subconst_mulVec_adj_sphereSum_one (Y : DRGData G x D) (j : ℕ) :
    subconst (𝕜 := ℂ) G x j *ᵥ (adj (𝕜 := ℂ) G *ᵥ sphereSum G x 1)
      = (if 0 = j then (bval G x 0 : ℂ) • sphereSum G x 0 else 0)
        + (if 1 = j then (aval G x 1 : ℂ) • sphereSum G x 1 else 0)
        + (if 2 = j then (cval G x 2 : ℂ) • sphereSum G x 2 else 0) := by
  rw [adj_mulVec_sphereSum_L40 Y le_rfl]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, subconst_mulVec_sphereSum,
    show (1 - 1 : ℕ) = 0 from rfl, show (1 + 1 : ℕ) = 2 from rfl]
  split_ifs <;> simp

/-- `E*_j A S₂` for the sphere sum `S₂ = E*₂𝟙`. -/
theorem subconst_mulVec_adj_sphereSum_two (Y : DRGData G x D) (j : ℕ) :
    subconst (𝕜 := ℂ) G x j *ᵥ (adj (𝕜 := ℂ) G *ᵥ sphereSum G x 2)
      = (if 1 = j then (bval G x 1 : ℂ) • sphereSum G x 1 else 0)
        + (if 2 = j then (aval G x 2 : ℂ) • sphereSum G x 2 else 0)
        + (if 3 = j then (cval G x 3 : ℂ) • sphereSum G x 3 else 0) := by
  rw [adj_mulVec_sphereSum_L40 Y (by norm_num : 1 ≤ 2)]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, subconst_mulVec_sphereSum,
    show (2 - 1 : ℕ) = 1 from rfl, show (2 + 1 : ℕ) = 3 from rfl]
  split_ifs <;> simp

/-- `E*₁S₁ = S₁`. -/
theorem e1_sphereSum_one : subconst (𝕜 := ℂ) G x 1 *ᵥ sphereSum G x 1 = sphereSum G x 1 := by
  rw [subconst_mulVec_sphereSum, ite_eq_left rfl]

/-- `J̃S₁ = kS₁`. -/
theorem tildeJ_mulVec_sphereSum_one :
    Y.tildeJ *ᵥ sphereSum G x 1 = (valency G x : ℂ) • sphereSum G x 1 := by
  rw [← e1_adj_e0_adj_e1_aux5A Y]
  simp only [← Matrix.mulVec_mulVec, e1_sphereSum_one]
  rw [subconst_mulVec_adj_sphereSum_one Y 0]
  simp [Matrix.mulVec_smul, adj_mulVec_sphereSum_zero G Y.connected x, e1_sphereSum_one,
    bval_zero_eq_valency_aux5A Y]

/-- `ÃS₁ = a₁S₁`. -/
theorem tildeA_mulVec_sphereSum_one :
    Y.tildeA *ᵥ sphereSum G x 1 = (aval G x 1 : ℂ) • sphereSum G x 1 := by
  rw [DRGData.tildeA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e1_sphereSum_one,
    subconst_mulVec_adj_sphereSum_one Y 1]
  simp

include Q in
/-- `R⁻¹S₂ = c₂⁻¹S₁`. -/
theorem raisingInv_sphereSum_two :
    raisingInv G x D *ᵥ sphereSum G x 2 = (cval G x 2 : ℂ)⁻¹ • sphereSum G x 1 := by
  have hD := Y.hD
  have h := raisingInv_raising_lowering (G := G) (x := x) (D := D) (sphereSum G x 2)
  have hs2 : subconst (𝕜 := ℂ) G x 2 *ᵥ sphereSum G x 2 = sphereSum G x 2 := by
    rw [subconst_mulVec_sphereSum, ite_eq_left rfl]
  have hL : lowering (𝕜 := ℂ) G x D *ᵥ sphereSum G x 2 = (bval G x 1 : ℂ) • sphereSum G x 1 := by
    rw [lowering_mulVec_eq (j := 2) (by norm_num) (by omega) hs2,
      subconst_mulVec_adj_sphereSum_two Y 1]
    simp
  have hR : raising (𝕜 := ℂ) G x D *ᵥ sphereSum G x 1 = (cval G x 2 : ℂ) • sphereSum G x 2 := by
    rw [raising_mulVec_eq Y.diam (e1_sphereSum_one (G := G) (x := x)),
      subconst_mulVec_adj_sphereSum_one Y 2]
    simp
  rw [hL, Matrix.mulVec_smul, hR] at h
  simp only [Matrix.mulVec_smul, smul_smul] at h
  obtain ⟨hb1, hc2⟩ := Q.bval_one_cval_two_ne_zero
  have := congrArg (fun u => ((bval G x 1 : ℂ) * cval G x 2)⁻¹ • u) h
  simp only [smul_smul] at this
  rw [inv_mul_cancel₀ (mul_ne_zero hb1 hc2), one_smul] at this
  rw [this]
  congr 1
  field_simp

include Q in
/-- **Lemma 40.1 (iv)** (`endpoint-at-most-one`), endpoint `0`, on `S₁ = E*₁𝟙`:
`A⁺S₁ = (a₂/c₂ - Ψ)S₁`. -/
theorem aplusMat_sphereSum_one (Ψ : ℂ) :
    aplusMat G x D Ψ *ᵥ sphereSum G x 1
      = ((aval G x 2 : ℂ) / cval G x 2 - Ψ) • sphereSum G x 1 := by
  have hc2 := Q.bval_one_cval_two_ne_zero.2
  have hdec := congrArg (fun M => M *ᵥ sphereSum G x 1) Q.e2_dist2_e1_decomp
  simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec] at hdec
  simp only [← Matrix.mulVec_mulVec, e1_sphereSum_one] at hdec
  rw [subconst_mulVec_adj_sphereSum_one Y 1, subconst_mulVec_adj_sphereSum_one Y 2]
    at hdec
  simp only [show ¬ (0 : ℕ) = 1 from by norm_num, show ¬ (2 : ℕ) = 1 from by norm_num,
    show ¬ (0 : ℕ) = 2 from by norm_num, show ¬ (1 : ℕ) = 2 from by norm_num, ite_false, ite_true,
    zero_add, add_zero, Matrix.mulVec_smul] at hdec
  rw [subconst_mulVec_adj_sphereSum_one Y 2, subconst_mulVec_adj_sphereSum_two Y 2]
    at hdec
  simp only [show ¬ (0 : ℕ) = 2 from by norm_num, show ¬ (1 : ℕ) = 2 from by norm_num,
    show ¬ (3 : ℕ) = 2 from by norm_num, ite_false, ite_true, zero_add, add_zero, smul_smul]
    at hdec
  have hX : (subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 2 * subconst (𝕜 := ℂ) G x 1)
      *ᵥ sphereSum G x 1 = (aval G x 2 : ℂ) • sphereSum G x 2 := by
    have h' : (cval G x 2 : ℂ) • ((subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 2
        * subconst (𝕜 := ℂ) G x 1) *ᵥ sphereSum G x 1)
        = (cval G x 2 : ℂ) • ((aval G x 2 : ℂ) • sphereSum G x 2) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e1_sphereSum_one, hdec]; module
    have := congrArg (fun u => (cval G x 2 : ℂ)⁻¹ • u) h'
    simp only [smul_smul, inv_mul_cancel₀ hc2, one_smul] at this
    rw [this, inv_mul_cancel_left₀ hc2]
  rw [aplusMat, Matrix.sub_mulVec, Matrix.smul_mulVec, e1_sphereSum_one,
    show raisingInv G x D * subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 2
      * subconst (𝕜 := ℂ) G x 1 = raisingInv G x D * (subconst (𝕜 := ℂ) G x 2
      * distMatrix (𝕜 := ℂ) G 2 * subconst (𝕜 := ℂ) G x 1) by simp only [Matrix.mul_assoc],
    ← Matrix.mulVec_mulVec, hX, Matrix.mulVec_smul, Q.raisingInv_sphereSum_two, smul_smul]
  rw [sub_smul, div_eq_mul_inv]

include Q in
/-- **Lemma 40.1 (v)** (`endpoint-at-most-one`), endpoint `0`, on `S₁ = E*₁𝟙` (HS memo):
`A⁻S₁ = ((a₁-1)a₂/c₂ + (k-2a₁)Ψ)S₁`. -/
theorem aminusMat_sphereSum_one (Ψ : ℂ) :
    aminusMat Y Ψ *ᵥ sphereSum G x 1
      = (((aval G x 1 : ℂ) - 1) * ((aval G x 2 : ℂ) / cval G x 2)
          + ((valency G x : ℂ) - 2 * aval G x 1) * Ψ) • sphereSum G x 1 := by
  rw [aminusMat]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    Q.aplusMat_sphereSum_one Ψ, Matrix.mulVec_smul, tildeA_mulVec_sphereSum_one,
    tildeJ_mulVec_sphereSum_one, e1_sphereSum_one]
  module

include Q in
/-- A thin `T(x)`-module of endpoint `0` contains `x̂`, and its `E*₁W` is spanned by
`S₁ = E*₁𝟙`. -/
theorem exists_eq_smul_sphereSum_one {W : Submodule ℂ (X → ℂ)}
    (hstab : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule G x W) (h0 : subconstImage (𝕜 := ℂ) G x 0 W ≠ ⊥) {v : X → ℂ}
    (hv : v ∈ subconstImage (𝕜 := ℂ) G x 1 W) : ∃ c : ℂ, v = c • sphereSum G x 1 := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨hwW, hw1⟩ := (mem_subconstImage_iff_L40 hstab).mp hw
  have hwx : w = w x • sphereSum G x 0 := by
    rw [sphereSum_zero G Y.connected x]
    funext z
    have hz := congrFun hw1 z
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hzx : z = x
    · subst hzx; simp
    · rw [Pi.single_eq_of_ne hzx, mul_zero, ← hz]
      simp only [Matrix.mulVec, dotProduct, subconst_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have : G.dist x z ≠ 0 := fun h => hzx ((SimpleGraph.Reachable.dist_eq_zero_iff
        (Y.connected.preconnected x z)).mp h).symm
      simp [this]
  have hwx0 : w x ≠ 0 := by
    intro h; rw [h, zero_smul] at hwx; exact hw0 hwx
  have hs0 : sphereSum G x 0 ∈ W := by
    have : sphereSum G x 0 = (w x)⁻¹ • w := by
      rw [eq_inv_smul_iff₀ hwx0]; exact hwx.symm
    rw [this]; exact Submodule.smul_mem _ _ hwW
  have hs1W : sphereSum G x 1 ∈ W := by
    rw [← adj_mulVec_sphereSum_zero G Y.connected x]
    exact hstab _ (adj_mem_subconstituentAlgebra G x) _ hs0
  have hs1 : sphereSum G x 1 ∈ subconstImage (𝕜 := ℂ) G x 1 W :=
    (mem_subconstImage_iff_L40 hstab).mpr ⟨hs1W, e1_sphereSum_one⟩
  have hs1ne : (sphereSum G x 1 : X → ℂ) ≠ 0 := by
    obtain ⟨y, hy⟩ := Q.exists_adj
    intro h
    have := congrFun h y
    simp [SimpleGraph.dist_eq_one_iff_adj.mpr hy] at this
  exact exists_smul_of_finrank_le_one_complex (hthin 1) hs1 hv hs1ne

include Q in
/-- **Lemma 40.1** (`endpoint-at-most-one`), endpoint `0`: for a thin `T(x)`-module `W` of
endpoint `0` (necessarily the primary module, but only thinness and `E*₀W ≠ 0` are used) and
`v ∈ E*₁W`: `J̃v = kv`, `E*₁v = v`, `Ãv = a₁v`, `A⁺v = (a₂/c₂ - Ψ)v` and
`A⁻v = ((a₁-1)a₂/c₂ + (k-2a₁)Ψ)v` (the last is the HS memo of the notes). -/
theorem lemma40_1_endpoint0 {W : Submodule ℂ (X → ℂ)}
    (hstab : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule G x W) (h0 : subconstImage (𝕜 := ℂ) G x 0 W ≠ ⊥) (Ψ : ℂ)
    {v : X → ℂ} (hv : v ∈ subconstImage (𝕜 := ℂ) G x 1 W) :
    Y.tildeJ *ᵥ v = (valency G x : ℂ) • v ∧ subconst (𝕜 := ℂ) G x 1 *ᵥ v = v
      ∧ Y.tildeA *ᵥ v = (aval G x 1 : ℂ) • v
      ∧ aplusMat G x D Ψ *ᵥ v = ((aval G x 2 : ℂ) / cval G x 2 - Ψ) • v
      ∧ aminusMat Y Ψ *ᵥ v = (((aval G x 1 : ℂ) - 1) * ((aval G x 2 : ℂ) / cval G x 2)
          + ((valency G x : ℂ) - 2 * aval G x 1) * Ψ) • v := by
  obtain ⟨c, rfl⟩ := Q.exists_eq_smul_sphereSum_one hstab hthin h0 hv
  simp only [Matrix.mulVec_smul, tildeJ_mulVec_sphereSum_one, e1_sphereSum_one,
    tildeA_mulVec_sphereSum_one, Q.aplusMat_sphereSum_one, Q.aminusMat_sphereSum_one]
  refine ⟨smul_comm _ _ _, trivial, smul_comm _ _ _, smul_comm _ _ _, smul_comm _ _ _⟩

end EndpointZero

end QPolyData

end Terwilliger
