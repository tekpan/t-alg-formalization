/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/
import Mathlib
import Terwilliger.Notes.Lectures33to37
import Terwilliger.Notes.Endpoint1
import Terwilliger.Notes.Ch05to08
import Terwilliger.Notes.Ch09to10

/-!
# Lectures 31–37: the remaining items

This file completes the formalization of Lectures 31–37 of the notes (items not covered by
`Terwilliger.Notes.Lectures31to32` and `Terwilliger.Notes.Lectures33to37`).

* **Lemma 31.1 (iii)** (`inverse-of-r`): `R⁻¹` has rational entries (`raisingInv_rational`).
* **Lemma 32.2 (ii), (iii)** (`action-on-estar1v-new`): the actions of `F` and `L` on
  `E*_iA_{i−1}v` (`DRGData.flat_mulVec_qe_vplus`, `DRGData.lowering_mulVec_qe_vplus`).
* **Lemma 32.3** (`generator-endpoint1-mod`) (`DRGData.lemma32_3`,
  `DRGData.lemma32_3_eq_span`).
* **Lemma 33.1 (i)–(v)** (`mezerostarm`) and `ME*₀M = M*E₀M*`
  (`DRGData.lemma33_1_i` … `QPolyData.lemma33_1_M_subconst_zero_M`), for the scheme of a
  distance-regular (and, for (iv), (v), `Q`-polynomial) graph.
* **Lemma 34.1 (iii)–(v)** (`mvplusmstarvstar`) (`QPolyData.lemma34_1_iii`,
  `QPolyData.lemma34_1_iv`, `QPolyData.lemma34_1_v`).
* **Lemma 34.3 (i)** ("only if"), **(ii)**, **(iii)** (`tv-thin`) (`QPolyData.lemma34_3_i`,
  `QPolyData.lemma34_3_ii`, `QPolyData.lemma34_3_iii`), with `IsModuleIso` as the notion of
  isomorphism of `T`-modules.
* **Theorem 35.1 (i)** (`dim5`): at most four thin irreducible `T`-modules of endpoint `1`
  up to isomorphism (`QPolyData.theorem35_1_i`).
* **Lemma 37.2** (`generalized-adjacecy-matrix`) with the relativization
  `DRGData.IsGenAdjFirstSubconst'` of Definition 37.1 (`QPolyData.lemma37_2`), and why the
  notes (since commit 8638e9c) allow `B = O` (`QPolyData.lemma37_2_with_nonzero_false`).

The direction "`M*v* ⊆ Mv ⇒ Tv` thin" of Lemma 34.3 (i) and Lemma 34.3 (iv) are proved in
`Terwilliger/Notes/FinalGaps.lean` (`QPolyData.lemma34_3_i_converse`, `QPolyData.lemma34_3_iv`),
after the dual form of Lemma `thin-module-structure` is formalized there.
-/

set_option linter.unusedSectionVars false

open Matrix

noncomputable section

namespace Terwilliger

section Lectures31

variable {X : Type*} [Fintype X] [DecidableEq X]

open Polynomial

/-- Over `ℚ`, `Bᵀ` has a left factor `P` with `P (BᵀB) Bᵀ = Bᵀ`: the polynomial
argument (Bezout for `X^{m+1}` and the part of the characteristic polynomial of `BᵀB` prime
to `X`, plus positivity of `ℚ`). -/
theorem exists_mul_transpose_mul_mul_transpose_eq (B : Matrix X X ℚ) :
    ∃ P : Matrix X X ℚ, P * (Bᵀ * B) * Bᵀ = Bᵀ := by
  set M := Bᵀ * B with hM
  -- positivity: `z ∈ range Bᵀ`, `Mz = 0` ⇒ `z = 0`
  have hpos : ∀ u : X → ℚ, M *ᵥ (Bᵀ *ᵥ u) = 0 → Bᵀ *ᵥ u = 0 := by
    intro u h
    have h1 : (B *ᵥ (Bᵀ *ᵥ u)) ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ u)) = 0 := by
      have : (Bᵀ *ᵥ u) ⬝ᵥ (M *ᵥ (Bᵀ *ᵥ u)) = 0 := by rw [h, dotProduct_zero]
      rwa [hM, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at this
    have h2 : B *ᵥ (Bᵀ *ᵥ u) = 0 := dotProduct_self_eq_zero.mp h1
    have h3 : (Bᵀ *ᵥ u) ⬝ᵥ (Bᵀ *ᵥ u) = 0 := by
      conv_lhs => rw [show Bᵀ *ᵥ u = u ᵥ* B from Matrix.mulVec_transpose B u]
      rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h2,
        dotProduct_zero]
    exact dotProduct_self_eq_zero.mp h3
  set N := B * Bᵀ with hN
  have hMB : M * Bᵀ = Bᵀ * N := by rw [hM, hN, Matrix.mul_assoc]
  have hpowB : ∀ n : ℕ, M ^ n * Bᵀ = Bᵀ * N ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ n ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, hMB, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc]
  have hsemi : ∀ p : ℚ[X], aeval M p * Bᵀ = Bᵀ * aeval N p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
    | monomial n c =>
      rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, hpowB]
  have hpow : ∀ (k : ℕ) (u : X → ℚ), M ^ k *ᵥ (Bᵀ *ᵥ u) = 0 → Bᵀ *ᵥ u = 0 := by
    intro k
    induction k with
    | zero => intro u h; rwa [pow_zero, Matrix.one_mulVec] at h
    | succ k ih =>
      intro u h
      apply hpos
      have e : M *ᵥ (Bᵀ *ᵥ u) = Bᵀ *ᵥ (N *ᵥ u) := by
        rw [Matrix.mulVec_mulVec, hMB, ← Matrix.mulVec_mulVec]
      rw [e]
      apply ih
      rw [← e, Matrix.mulVec_mulVec, ← pow_succ]
      exact h
  have hχ : M.charpoly ≠ 0 := (Matrix.charpoly_monic M).ne_zero
  obtain ⟨q, hq, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd M.charpoly hχ 0
  set m := M.charpoly.rootMultiplicity 0
  simp only [map_zero, sub_zero] at hq hndvd
  have hcop : IsCoprime ((Polynomial.X : ℚ[X]) ^ (m + 1)) q :=
    (Polynomial.irreducible_X.coprime_iff_not_dvd.mpr hndvd).pow_left
  obtain ⟨a, b, hab⟩ := hcop
  have hqz : ∀ u : X → ℚ, aeval M q *ᵥ (Bᵀ *ᵥ u) = 0 := by
    intro u
    rw [Matrix.mulVec_mulVec, hsemi, ← Matrix.mulVec_mulVec]
    apply hpow m
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← hsemi, ← Matrix.mul_assoc,
      ← aeval_X_pow (R := ℚ) M (n := m), ← map_mul, ← hq, Matrix.aeval_self_charpoly,
      Matrix.zero_mul, Matrix.zero_mulVec]
  refine ⟨aeval M (a * Polynomial.X ^ m), Matrix.toLin'.injective (LinearMap.ext fun u => ?_)⟩
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  have h1 : aeval M (a * Polynomial.X ^ m) * M = 1 - aeval M b * aeval M q := by
    have := congrArg (aeval M) hab
    simp only [map_add, map_mul, map_pow, aeval_X, map_one] at this ⊢
    rw [eq_sub_iff_add_eq, ← this, pow_succ, Matrix.mul_assoc]
  rw [h1, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    hqz, Matrix.mulVec_zero, sub_zero]

/-- The raising and lowering matrices have rational entries: `R = R_ℚ`, `L = R_ℚᵀ`. -/
theorem exists_rat_raising (G : SimpleGraph X) (x : X) (D : ℕ) :
    ∃ Rq : Matrix X X ℚ, Rq.map (algebraMap ℚ ℂ) = raising (𝕜 := ℂ) G x D ∧
      Rqᵀ.map (algebraMap ℚ ℂ) = lowering (𝕜 := ℂ) G x D := by
  classical
  let Sq : ℕ → Matrix X X ℚ := fun i => diagonal fun y => if G.dist x y = i then 1 else 0
  let Aq : Matrix X X ℚ := Matrix.of fun y z => if G.Adj y z then 1 else 0
  have hS : ∀ i, (algebraMap ℚ ℂ).mapMatrix (Sq i) = subconst (𝕜 := ℂ) G x i := by
    intro i
    ext y z
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Sq, subconst, diagonal_apply]
    split_ifs <;> simp
  have hA : (algebraMap ℚ ℂ).mapMatrix Aq = adj (𝕜 := ℂ) G := by
    ext y z
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Aq, adj, Matrix.of_apply]
    split_ifs <;> simp
  have hST : ∀ i, (Sq i)ᵀ = Sq i := fun i => diagonal_transpose _
  have hAT : Aqᵀ = Aq := by
    ext y z
    simp only [transpose_apply, Aq, Matrix.of_apply, G.adj_comm]
  refine ⟨∑ i ∈ Finset.range D, Sq (i + 1) * Aq * Sq i, ?_, ?_⟩
  · rw [← RingHom.mapMatrix_apply, map_sum, raising]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, hS, hA, hS]
  · rw [← RingHom.mapMatrix_apply, transpose_sum, map_sum, lowering_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [transpose_mul, transpose_mul, hST, hST, hAT, ← Matrix.mul_assoc, map_mul, map_mul, hS,
      hA, hS]

/-- **Lemma 31.1 (iii)** (`inverse-of-r`): `R⁻¹ ∈ Mat_X(ℚ)`, i.e. the matrix `raisingInv`
(the unique matrix with (ia), (ib)) is the image of a rational matrix.  The proof is
by solving over `ℚ`: with `R = R_ℚ` rational and `L = R_ℚᵀ`, a rational `P` with
`P (LR) L = L` exists (`exists_mul_transpose_mul_mul_transpose_eq`, a Bezout argument on
the characteristic polynomial of `LR` and positivity of `ℚ`), and `PL` satisfies (ia), (ib),
so it equals `R⁻¹` by uniqueness (`eq_raisingInv`). -/
theorem raisingInv_rational (G : SimpleGraph X) (x : X) (D : ℕ) :
    ∃ Q : Matrix X X ℚ, raisingInv G x D = Q.map (algebraMap ℚ ℂ) := by
  obtain ⟨Rq, hR, hL⟩ := exists_rat_raising G x D
  obtain ⟨P, hP⟩ := exists_mul_transpose_mul_mul_transpose_eq Rq
  refine ⟨P * Rqᵀ, (eq_raisingInv ?_ ?_).symm⟩
  · intro v hv
    rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      hL, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  · intro v
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hR, ← hL, ← RingHom.mapMatrix_apply,
      ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, ← map_mul,
      show P * Rqᵀ * Rq * Rqᵀ = P * (Rqᵀ * Rq) * Rqᵀ by simp only [Matrix.mul_assoc], hP]

end Lectures31

section Lectures32and34

variable {X : Type*} [Fintype X] [DecidableEq X]

open scoped Classical

namespace DRGData

variable {G : SimpleGraph X} {x : X} {D : ℕ}

/-- The flat matrix applied to a vector fixed by `E*_j` (`j ≤ D`) is `E*_jA`. -/
theorem flat_mulVec_eq' {j : ℕ} (hjD : j ≤ D) {w : X → ℂ}
    (hw : subconst (𝕜 := ℂ) G x j *ᵥ w = w) :
    flat (𝕜 := ℂ) G x D *ᵥ w = subconst (𝕜 := ℂ) G x j *ᵥ (adj (𝕜 := ℂ) G *ᵥ w) := by
  rw [flat, Matrix.sum_mulVec, Finset.sum_eq_single j]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw]
  · intro k _ hne
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      subconst_mulVec_eq_zero_of_ne hw hne, Matrix.mulVec_zero, Matrix.mulVec_zero]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega)) hmem

/-- Every sphere `Γ_j(x)`, `j ≤ D`, is nonempty. -/
theorem exists_dist_eq_base (Y : DRGData G x D) (hbi : IntersectionNumbersIndependent G)
    {j : ℕ} (hj : j ≤ D) : ∃ z, G.dist x z = j := by
  obtain ⟨a, b, hab⟩ := Y.diamExact
  exact exists_dist_eq_of_indep Y.connected Y.drg hbi
    (exists_dist_eq_of_dist_eq Y.connected hab hj)

/-- `c_j ≠ 0` for `1 ≤ j ≤ D`. -/
theorem cval_ne_zero_base (Y : DRGData G x D) (hbi : IntersectionNumbersIndependent G)
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ D) : cval G x j ≠ 0 := by
  obtain ⟨z, hz⟩ := Y.exists_dist_eq_base hbi hj
  exact cval_ne_zero_of_dist Y.connected (Y.drg x) hj1 hz

/-- `Ã_hv = E*_{h+1}A_hv − E*_hA_{h+1}v` with `Ã_h = tildeDist G h` (Lemma 34.1 (i)). -/
theorem tildeDist_mulVec_eq (Y : DRGData G x D) {v : X → ℂ}
    (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) (horth : ∑ z, v z = 0) (h : ℕ) :
    tildeDist G h *ᵥ v
      = qe_vplus (G := G) (x := x) v (h + 1) - qe_vminus (G := G) (x := x) v h := by
  rw [tildeDist, qe_tildeAcum_mulVec_eq Y.connected hv1 horth h, qe_vplus, qe_vminus,
    Nat.add_sub_cancel]

/-- The recurrence of Claim 1 (proof of Theorem 16.1) applied to `v`:
`AÃ_{i−1}v = c_iÃ_iv + (a_{i−1} − c_i + c_{i−1})Ã_{i−1}v + b_{i−1}Ã_{i−2}v`
for `1 ≤ i ≤ D` (with `Ã_{−1} = O`), written with `i = k + 1`. -/
theorem adj_mulVec_tildeDist_rec (Y : DRGData G x D) (hbi : IntersectionNumbersIndependent G)
    (v : X → ℂ) {k : ℕ} (hk : k + 1 ≤ D) :
    adj (𝕜 := ℂ) G *ᵥ (tildeDist G k *ᵥ v)
      = (cval G x (k + 1) : ℂ) • (tildeDist G (k + 1) *ᵥ v)
        + ((aval G x k : ℂ) - cval G x (k + 1) + cval G x k) • (tildeDist G k *ᵥ v)
        + (if k = 0 then 0 else (bval G x k : ℂ) • (tildeDist G (k - 1) *ᵥ v)) := by
  rw [Matrix.mulVec_mulVec]
  rcases k with _ | m
  · rw [adj_mul_tildeDist_zero Y.drg hbi x]
    simp [Matrix.add_mulVec, Matrix.smul_mulVec]
  · rw [adj_mul_tildeDist_succ Y.connected Y.drg hbi x (Y.exists_dist_eq_base hbi (by omega))]
    simp [Matrix.add_mulVec, Matrix.smul_mulVec]

/-- **Lemma 32.2 (ii)** (`action-on-estar1v-new`):
`FE*_iA_{i−1}v = RE*_{i−1}A_iv + (a_{i−1} − c_i + c_{i−1})E*_iA_{i−1}v − c_iE*_iA_{i+1}v`
for `1 ≤ i ≤ D`, i.e. `Fv⁺_i = Rv⁻_{i−1} + (a_{i−1} − c_i + c_{i−1})v⁺_i − c_iv⁻_i`.
The notes take `v ∈ (E*₁V)_new`; only `E*₁v = v` and `Σ_z v_z = 0` (which hold on
`(E*₁V)_new`, `fixed_sum_of_mem_newSubconst_one`) are used.  The proof is the notes': apply
the recurrence for `Ã_{i−1}` (`adj_mul_tildeDist_zero`, `adj_mul_tildeDist_succ`, Claim 1 of
Theorem 16.1) to `v`, use `Ã_hv = v⁺_{h+1} − v⁻_h` (Lemma 34.1 (i)) and project with `E*_i`. -/
theorem flat_mulVec_qe_vplus (Y : DRGData G x D) (hbi : IntersectionNumbersIndependent G)
    {v : X → ℂ} (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) (horth : ∑ z, v z = 0)
    {i : ℕ} (hi : 1 ≤ i) (hiD : i ≤ D) :
    flat (𝕜 := ℂ) G x D *ᵥ qe_vplus (G := G) (x := x) v i
      = raising (𝕜 := ℂ) G x D *ᵥ qe_vminus (G := G) (x := x) v (i - 1)
        + ((aval G x (i - 1) : ℂ) - cval G x i + cval G x (i - 1))
          • qe_vplus (G := G) (x := x) v i
        - (cval G x i : ℂ) • qe_vminus (G := G) (x := x) v i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hrec := Y.adj_mulVec_tildeDist_rec hbi v (k := k) hiD
  have hP : subconst (𝕜 := ℂ) G x (k + 1) *ᵥ qe_vplus (G := G) (x := x) v (k + 1)
      = qe_vplus (G := G) (x := x) v (k + 1) := by
    rw [qe_subconst_mulVec_vplus, ite_eq_left rfl]
  have hM : subconst (𝕜 := ℂ) G x k *ᵥ qe_vminus (G := G) (x := x) v k
      = qe_vminus (G := G) (x := x) v k := by
    rw [qe_subconst_mulVec_vminus, ite_eq_left rfl]
  have hF := flat_mulVec_eq' (G := G) (x := x) (D := D) hiD hP
  have hR := raising_mulVec_eq (G := G) (x := x) Y.diam hM
  -- project the recurrence with `E*_{k+1}`
  have h := congrArg (fun w => subconst (𝕜 := ℂ) G x (k + 1) *ᵥ w) hrec
  have hz : subconst (𝕜 := ℂ) G x (k + 1) *ᵥ
      (if k = 0 then 0 else (bval G x k : ℂ) • (tildeDist G (k - 1) *ᵥ v)) = 0 := by
    split_ifs with hk
    · exact Matrix.mulVec_zero _
    · rw [Y.tildeDist_mulVec_eq hv1 horth, Matrix.mulVec_smul, Matrix.mulVec_sub,
        qe_subconst_mulVec_vplus, qe_subconst_mulVec_vminus, if_neg (by omega),
        if_neg (by omega), sub_zero, smul_zero]
  simp only [Matrix.mulVec_add, hz, add_zero] at h
  simp only [Y.tildeDist_mulVec_eq hv1 horth, Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_smul, qe_subconst_mulVec_vplus, qe_subconst_mulVec_vminus] at h
  have e1 : subconst (𝕜 := ℂ) G x (k + 1) *ᵥ (adj (𝕜 := ℂ) G *ᵥ
      (qe_vplus (G := G) (x := x) v (k + 1) - qe_vminus (G := G) (x := x) v k))
      = subconst (𝕜 := ℂ) G x (k + 1) *ᵥ (adj (𝕜 := ℂ) G *ᵥ qe_vplus (G := G) (x := x) v (k + 1))
        - subconst (𝕜 := ℂ) G x (k + 1) *ᵥ (adj (𝕜 := ℂ) G *ᵥ qe_vminus (G := G) (x := x) v k) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
  rw [hF, hR]
  simp only [show ¬ (k + 1 = k + 1 + 1) by omega, show ¬ (k + 1 = k) by omega,
    if_false, if_true, e1, Matrix.mulVec_zero, sub_zero, smul_zero] at h
  linear_combination (norm := module) h

/-- **Lemma 32.2 (iii)** (`action-on-estar1v-new`):
`LE*_iA_{i−1}v = FE*_{i−1}A_iv − (a_{i−1} − c_i + c_{i−1})E*_{i−1}A_iv + b_{i−1}E*_{i−1}A_{i−2}v`
for `2 ≤ i ≤ D`, i.e. `Lv⁺_i = Fv⁻_{i−1} − (a_{i−1} − c_i + c_{i−1})v⁻_{i−1} + b_{i−1}v⁺_{i−1}`.
As for (ii) (`flat_mulVec_qe_vplus`) only `E*₁v = v` and `Σ_z v_z = 0` are used; the proof
projects the recurrence for `Ã_{i−1}v` with `E*_{i−1}`. -/
theorem lowering_mulVec_qe_vplus (Y : DRGData G x D) (hbi : IntersectionNumbersIndependent G)
    {v : X → ℂ} (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) (horth : ∑ z, v z = 0)
    {i : ℕ} (hi : 2 ≤ i) (hiD : i ≤ D) :
    lowering (𝕜 := ℂ) G x D *ᵥ qe_vplus (G := G) (x := x) v i
      = flat (𝕜 := ℂ) G x D *ᵥ qe_vminus (G := G) (x := x) v (i - 1)
        - ((aval G x (i - 1) : ℂ) - cval G x i + cval G x (i - 1))
          • qe_vminus (G := G) (x := x) v (i - 1)
        + (bval G x (i - 1) : ℂ) • qe_vplus (G := G) (x := x) v (i - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  simp only [show m + 2 - 1 = m + 1 by omega]
  have hrec := Y.adj_mulVec_tildeDist_rec hbi v (k := m + 1) (by omega)
  have hP : subconst (𝕜 := ℂ) G x (m + 2) *ᵥ qe_vplus (G := G) (x := x) v (m + 2)
      = qe_vplus (G := G) (x := x) v (m + 2) := by
    rw [qe_subconst_mulVec_vplus, ite_eq_left rfl]
  have hM : subconst (𝕜 := ℂ) G x (m + 1) *ᵥ qe_vminus (G := G) (x := x) v (m + 1)
      = qe_vminus (G := G) (x := x) v (m + 1) := by
    rw [qe_subconst_mulVec_vminus, ite_eq_left rfl]
  have hL := lowering_mulVec_eq (G := G) (x := x) (D := D) (by omega) hiD hP
  have hF := flat_mulVec_eq' (G := G) (x := x) (D := D) (by omega) hM
  have h := congrArg (fun w => subconst (𝕜 := ℂ) G x (m + 1) *ᵥ w) hrec
  simp only [show m + 1 + 1 = m + 2 by omega, show m + 1 - 1 = m by omega,
    show ¬ (m + 1 = 0) by omega, if_false] at h
  simp only [Y.tildeDist_mulVec_eq hv1 horth, Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_smul, qe_subconst_mulVec_vplus, qe_subconst_mulVec_vminus,
    show ¬ (m + 1 = m + 2 + 1) by omega, show ¬ (m + 1 = m + 2) by omega,
    show ¬ (m + 1 = m) by omega, if_false, if_true, smul_zero, sub_zero, zero_sub] at h
  rw [hL, hF]
  simp only [show m + 2 - 1 = m + 1 by omega]
  linear_combination (norm := module) h

/-- `A_i ∈ T` (as a subalgebra), for a distance-regular graph with base-independent intersection numbers. -/
theorem distMatrix_mem_T' (Y : DRGData G x D) (hbi : IntersectionNumbersIndependent G) (i : ℕ) :
    distMatrix (𝕜 := ℂ) G i ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
  boseMesner_le_subconstituentAlgebra (𝕜 := ℂ) G x
    (distMatrix_mem_boseMesner (x := x) Y.connected Y.drg hbi i)

/-- `v⁺_i = E*_iA_{i−1}v = 0` for `i > D`. -/
theorem qe_vplus_eq_zero_of_lt (Y : DRGData G x D) (v : X → ℂ) {i : ℕ} (hi : D < i) :
    qe_vplus (G := G) (x := x) v i = 0 := by
  funext z
  have := Y.diam z
  rw [qe_vplus, qe_subconst_mulVec_apply, ite_eq_right (by omega), zero_mul, Pi.zero_apply]

/-- `E*_iu = 0` for `i > D`. -/
theorem subconst_mulVec_eq_zero_of_lt (Y : DRGData G x D) (u : X → ℂ) {i : ℕ} (hi : D < i) :
    subconst (𝕜 := ℂ) G x i *ᵥ u = 0 := by
  funext z
  have := Y.diam z
  rw [qe_subconst_mulVec_apply, ite_eq_right (by omega), zero_mul, Pi.zero_apply]

/-- `v⁻_i = E*_iA_{i+1}v = 0` for `i > D`. -/
theorem qe_vminus_eq_zero_of_lt (Y : DRGData G x D) (v : X → ℂ) {i : ℕ} (hi : D < i) :
    qe_vminus (G := G) (x := x) v i = 0 :=
  Y.subconst_mulVec_eq_zero_of_lt _ hi

/-- `v⁺₀ = E*₀A_{-1}v = 0` for `v ∈ E*₁V` (Lean's `A_{0-1} = A₀`, and `E*₀A₀E*₁ = 0`). -/
theorem qe_vplus_zero (Y : DRGData G x D) {v : X → ℂ}
    (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) : qe_vplus (G := G) (x := x) v 0 = 0 := by
  rw [qe_vplus, show (0 : ℕ) - 1 = 0 from rfl, distMatrix_zero G Y.connected,
    Matrix.one_mulVec, ← hv1, Matrix.mulVec_mulVec, subconst_mul_subconst]
  simp

/-- `v⁻_D = E*_DA_{D+1}v = 0`. -/
theorem qe_vminus_diam (Y : DRGData G x D) (v : X → ℂ) :
    qe_vminus (G := G) (x := x) v D = 0 := by
  funext z
  rw [qe_vminus, qe_subconst_mulVec_apply, qe_distMatrix_mulVec_apply, Pi.zero_apply]
  rw [Finset.sum_eq_zero, mul_zero]
  intro w _
  have := Y.diamAll z w
  rw [ite_eq_right (by omega), zero_mul]

/-- If `v⁺_i ≠ 0` for some `i ≥ 2` then `v⁺_{i−1} ≠ 0` (Lemma 32.2 (i), `Rv⁺_{i−1} = c_{i−1}v⁺_i`). -/
theorem qe_vplus_ne_zero_pred (Y : DRGData G x D) (hbi : IntersectionNumbersIndependent G)
    {v : X → ℂ} (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) {i : ℕ} (hi : 2 ≤ i)
    (hP : qe_vplus (G := G) (x := x) v i ≠ 0) : qe_vplus (G := G) (x := x) v (i - 1) ≠ 0 := by
  intro h0
  have hiD : i ≤ D := by
    by_contra h
    exact hP (Y.qe_vplus_eq_zero_of_lt v (by omega))
  have h := raising_mulVec_qe_vplus Y hbi hv1 (i := i - 1) (by omega)
  rw [h0, Matrix.mulVec_zero, Nat.sub_add_cancel (by omega)] at h
  rcases smul_eq_zero.mp h.symm with hc | hc
  · exact Y.cval_ne_zero_base hbi (j := i - 1) (by omega) (by omega) (by exact_mod_cast hc)
  · exact hP hc

/-- Condition (i) of Lemma 32.3 makes `v⁻ⱼ` a multiple of `v⁺ⱼ` whenever `v⁺ⱼ ≠ 0`. -/
theorem qe_vminus_mem_span_of_dep (Y : DRGData G x D) {v : X → ℂ}
    (hdep : ∀ i, 1 ≤ i → i ≤ D - 1 → ¬ LinearIndependent ℂ
      ![qe_vplus (G := G) (x := x) v i, qe_vminus (G := G) (x := x) v i])
    {j : ℕ} (hj : 1 ≤ j) (hP : qe_vplus (G := G) (x := x) v j ≠ 0) :
    qe_vminus (G := G) (x := x) v j ∈ Submodule.span ℂ {qe_vplus (G := G) (x := x) v j} := by
  by_cases hjD : j ≤ D - 1
  · have h := hdep j hj hjD
    rw [LinearIndependent.pair_iff] at h
    push Not at h
    obtain ⟨s, t, hst, hne⟩ := h
    by_cases ht : t = 0
    · subst ht
      have hs : s ≠ 0 := fun hs => hne hs rfl
      rw [zero_smul, add_zero] at hst
      exact absurd ((smul_eq_zero.mp hst).resolve_left hs) hP
    · refine Submodule.mem_span_singleton.mpr ⟨-(t⁻¹ * s), ?_⟩
      have h2 : t • qe_vminus (G := G) (x := x) v j = -(s • qe_vplus (G := G) (x := x) v j) :=
        eq_neg_of_add_eq_zero_right hst
      calc (-(t⁻¹ * s)) • qe_vplus (G := G) (x := x) v j
          = t⁻¹ • (-(s • qe_vplus (G := G) (x := x) v j)) := by
            rw [neg_smul, mul_smul, smul_neg]
        _ = qe_vminus (G := G) (x := x) v j := by
            rw [← h2, smul_smul, inv_mul_cancel₀ ht, one_smul]
  · by_cases hjD' : j = D
    · subst hjD'
      rw [Y.qe_vminus_diam v]
      exact Submodule.zero_mem _
    · exact absurd (Y.qe_vplus_eq_zero_of_lt v (by omega)) hP

/-- A matrix mapping each generator into the span maps the span into itself. -/
theorem mulVec_mem_span_range_of {P : ℕ → X → ℂ} {B : Matrix X X ℂ}
    (h : ∀ i, B *ᵥ P i ∈ Submodule.span ℂ (Set.range P)) {u : X → ℂ}
    (hu : u ∈ Submodule.span ℂ (Set.range P)) : B *ᵥ u ∈ Submodule.span ℂ (Set.range P) := by
  have key : Submodule.span ℂ (Set.range P)
      ≤ (Submodule.span ℂ (Set.range P)).comap B.mulVecLin :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
  exact key hu

/-- The key step of Lemma 32.3 (i) → (ii): under condition (i), `Span{v⁺ᵢ}` is
`T`-stable. -/
theorem isStable_span_qe_vplus (Y : DRGData G x D) (hbi : IntersectionNumbersIndependent G)
    {v : X → ℂ} (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) (horth : ∑ z, v z = 0)
    (hdep : ∀ i, 1 ≤ i → i ≤ D - 1 → ¬ LinearIndependent ℂ
      ![qe_vplus (G := G) (x := x) v i, qe_vminus (G := G) (x := x) v i]) :
    IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra
      (Submodule.span ℂ (Set.range (qe_vplus (G := G) (x := x) v))) := by
  set P := qe_vplus (G := G) (x := x) v with hPdef
  set S := Submodule.span ℂ (Set.range P) with hSdef
  have hPS : ∀ i, P i ∈ S := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hP0 : P 0 = 0 := Y.qe_vplus_zero hv1
  have hM0 : qe_vminus (G := G) (x := x) v 0 = 0 := qe_vminus_zero_eq Y.connected hv1 horth
  have hMS : ∀ j, 1 ≤ j → P j ≠ 0 → qe_vminus (G := G) (x := x) v j ∈ S := by
    intro j hj hPj
    have := Y.qe_vminus_mem_span_of_dep hdep hj hPj
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self (f := P) j)) this
  have hrange : ∀ i, P i ≠ 0 → 1 ≤ i ∧ i ≤ D := by
    intro i hPi
    refine ⟨?_, ?_⟩
    · by_contra h
      exact hPi (by rw [show i = 0 by omega]; exact hP0)
    · by_contra h
      exact hPi (Y.qe_vplus_eq_zero_of_lt v (by omega))
  -- `R`
  have hR : ∀ i, raising (𝕜 := ℂ) G x D *ᵥ P i ∈ S := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [hP0, Matrix.mulVec_zero]; exact S.zero_mem
    · rw [raising_mulVec_qe_vplus Y hbi hv1 hi]; exact S.smul_mem _ (hPS _)
  have hRS : ∀ u ∈ S, raising (𝕜 := ℂ) G x D *ᵥ u ∈ S := fun u hu =>
    mulVec_mem_span_range_of hR hu
  -- `F`
  have hF : ∀ i, flat (𝕜 := ℂ) G x D *ᵥ P i ∈ S := by
    intro i
    by_cases hPi : P i = 0
    · rw [hPi, Matrix.mulVec_zero]; exact S.zero_mem
    obtain ⟨hi1, hiD⟩ := hrange i hPi
    rw [Y.flat_mulVec_qe_vplus hbi hv1 horth hi1 hiD]
    refine S.sub_mem (S.add_mem (hRS _ ?_) (S.smul_mem _ (hPS _))) (S.smul_mem _ (hMS i hi1 hPi))
    by_cases hi : i = 1
    · subst hi; rw [Nat.sub_self, hM0]; exact S.zero_mem
    · exact hMS (i - 1) (by omega) (Y.qe_vplus_ne_zero_pred hbi hv1 (by omega) hPi)
  have hFS : ∀ u ∈ S, flat (𝕜 := ℂ) G x D *ᵥ u ∈ S := fun u hu =>
    mulVec_mem_span_range_of hF hu
  -- `L`
  have hL : ∀ i, lowering (𝕜 := ℂ) G x D *ᵥ P i ∈ S := by
    intro i
    by_cases hPi : P i = 0
    · rw [hPi, Matrix.mulVec_zero]; exact S.zero_mem
    obtain ⟨hi1, hiD⟩ := hrange i hPi
    by_cases hi : i = 1
    · subst hi
      rw [hPdef, qe_vplus_one Y.connected hv1, lowering_mulVec_eq le_rfl hiD hv1,
        ← distMatrix_one (𝕜 := ℂ) G]
      change qe_vminus (G := G) (x := x) v 0 ∈ S
      rw [hM0]; exact S.zero_mem
    · have hPi1 := Y.qe_vplus_ne_zero_pred hbi hv1 (by omega) hPi
      have hMi1 := hMS (i - 1) (by omega) hPi1
      rw [Y.lowering_mulVec_qe_vplus hbi hv1 horth (by omega) hiD]
      exact S.add_mem (S.sub_mem (hFS _ hMi1) (S.smul_mem _ hMi1)) (S.smul_mem _ (hPS _))
  have hLS : ∀ u ∈ S, lowering (𝕜 := ℂ) G x D *ᵥ u ∈ S := fun u hu =>
    mulVec_mem_span_range_of hL hu
  refine isStable_of_generators ?_ ?_
  · intro u hu
    rw [adj_eq_raising_add_flat_add_lowering (G := G) (x := x) Y.diam, Matrix.add_mulVec, Matrix.add_mulVec]
    exact S.add_mem (S.add_mem (hRS u hu) (hFS u hu)) (hLS u hu)
  · intro j u hu
    refine mulVec_mem_span_range_of (fun i => ?_) hu
    rw [hPdef, qe_subconst_mulVec_vplus]
    split_ifs
    · exact hPS i
    · exact S.zero_mem

/-- `Span{v⁺_i | i ∈ ℕ} = Span{v⁺_i | 1 ≤ i ≤ D}` for `v ∈ E*₁V`. -/
theorem span_range_qe_vplus_eq (Y : DRGData G x D) {v : X → ℂ}
    (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) :
    Submodule.span ℂ (Set.range (qe_vplus (G := G) (x := x) v))
      = Submodule.span ℂ (qe_vplus (G := G) (x := x) v '' Set.Icc 1 D) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (Set.image_subset_range _ _))
  rintro _ ⟨i, rfl⟩
  by_cases hi : i ∈ Set.Icc 1 D
  · exact Submodule.subset_span ⟨i, hi, rfl⟩
  · rw [Set.mem_Icc, not_and_or] at hi
    rcases hi with hi | hi
    · rw [show i = 0 by omega, Y.qe_vplus_zero hv1]; exact Submodule.zero_mem _
    · rw [Y.qe_vplus_eq_zero_of_lt v (by omega)]; exact Submodule.zero_mem _

/-- Any `T`-stable subspace containing `v ∈ E*₁V` contains every `v⁺ᵢ`. -/
theorem span_range_qe_vplus_le (Y : DRGData G x D) (hbi : IntersectionNumbersIndependent G)
    {v : X → ℂ} (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) {W : Submodule ℂ (X → ℂ)}
    (hW : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W) (hvW : v ∈ W) :
    Submodule.span ℂ (Set.range (qe_vplus (G := G) (x := x) v)) ≤ W := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact hW _ (subconst_mem_T' i) _ (hW _ (Y.distMatrix_mem_T' hbi _) _ hvW)
where
  subconst_mem_T' (i : ℕ) :
      subconst (𝕜 := ℂ) G x i ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
    StarSubalgebra.mem_toSubalgebra.mpr (subconst_mem_subconstituentAlgebra (𝕜 := ℂ) G x i)

/-- Vectors of `(E*₁V)_new` are orthogonal to `𝟙`: `Σ_z v_z = 0`. -/
theorem sum_eq_zero_of_mem_newSubconst_one (Y : DRGData G x D) {v : X → ℂ}
    (hv : v ∈ Y.newSubconst 1) : ∑ z, v z = 0 := by
  refine (fixed_and_sum_eq_zero_of_mem_span_aux (G := G) (x := x)
    (Submodule.span_mono ?_ hv)).2
  rintro u ⟨W, hW, hend, hu⟩
  exact ⟨W, hW.1, hend.2 0 (by omega), hu⟩

/-- **Lemma 32.3** (`generator-endpoint1-mod`), (i) ⇔ (ii).  For `0 ≠ v ∈ (E*₁V)_new`
(`Y.newSubconst 1`), the vectors `E*ᵢA_{i−1}v = v⁺ᵢ` (`qe_vplus`) and `E*ᵢA_{i+1}v = v⁻ᵢ`
(`qe_vminus`) are linearly dependent for `1 ≤ i ≤ D − 1` iff `v` lies in a thin irreducible
`T`-module with endpoint `1`.  The hypothesis `v ≠ 0` is implicit in the notes (their
proof uses that `E*₁A₀v ≠ 0`); for `v = 0` the left side holds but the right side need not.
The intersection numbers are assumed independent of the base vertex (`hbi`), as for the
other Lean statements of Lectures 32–34. -/
theorem lemma32_3 (Y : DRGData G x D) (hbi : IntersectionNumbersIndependent G)
    {v : X → ℂ} (hv : v ∈ Y.newSubconst 1) (hv0 : v ≠ 0) :
    (∀ i, 1 ≤ i → i ≤ D - 1 → ¬ LinearIndependent ℂ
      ![qe_vplus (G := G) (x := x) v i, qe_vminus (G := G) (x := x) v i]) ↔
    ∃ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W ∧
        ThinModule G x W ∧ IsEndpoint G x W 1 ∧ v ∈ W := by
  have hv1 := qe_subconst_one_mulVec_of_mem_newSubconst Y hv
  have horth := Y.sum_eq_zero_of_mem_newSubconst_one hv
  constructor
  · intro hdep
    set S := Submodule.span ℂ (Set.range (qe_vplus (G := G) (x := x) v)) with hSdef
    have hstab := Y.isStable_span_qe_vplus hbi hv1 horth hdep
    have hvS : v ∈ S := by
      rw [← qe_vplus_one Y.connected hv1]; exact Submodule.subset_span ⟨1, rfl⟩
    have hsub : ∀ j, subconstImage (𝕜 := ℂ) G x j S
        ≤ Submodule.span ℂ {qe_vplus (G := G) (x := x) v j} := by
      intro j
      refine qe_subconstImage_span_le ?_
      rintro _ ⟨i, rfl⟩
      rw [qe_subconst_mulVec_vplus]
      split_ifs with h
      · subst h; exact Submodule.mem_span_singleton_self _
      · exact Submodule.zero_mem _
    have hfr : ∀ j, Module.finrank ℂ (subconstImage (𝕜 := ℂ) G x j S) ≤ 1 := fun j =>
      (Submodule.finrank_mono (hsub j)).trans (qe_finrank_span_singleton_le_one _)
    obtain ⟨W, hWS, hvW, -, hirr⟩ :=
      qe_exists_irreducible_mem_of_finrank_le_one hstab hvS hv1 hv0 (hfr 1)
    refine ⟨W, hirr, fun j => ?_, ⟨?_, ?_⟩, hvW⟩
    · exact (Submodule.finrank_mono (Submodule.map_mono hWS)).trans (hfr j)
    · intro h
      have : v ∈ subconstImage (𝕜 := ℂ) G x 1 W := mem_matImage.2 ⟨v, hvW, hv1⟩
      rw [h] at this
      exact hv0 ((Submodule.mem_bot ℂ).1 this)
    · intro i hi
      obtain rfl : i = 0 := by omega
      refine eq_bot_iff.mpr ((Submodule.map_mono hWS).trans ((hsub 0).trans ?_))
      rw [Y.qe_vplus_zero hv1, Submodule.span_singleton_eq_bot.mpr rfl]
  · rintro ⟨W, hirr, hthin, -, hvW⟩ i _ _ hli
    have hmem : ∀ k, subconst (𝕜 := ℂ) G x i *ᵥ (distMatrix (𝕜 := ℂ) G k *ᵥ v)
        ∈ subconstImage (𝕜 := ℂ) G x i W := fun k =>
      mem_matImage.2 ⟨_, hirr.1 _ (Y.distMatrix_mem_T' hbi k) _ hvW, rfl⟩
    have hle : Submodule.span ℂ (Set.range
        ![qe_vplus (G := G) (x := x) v i, qe_vminus (G := G) (x := x) v i])
        ≤ subconstImage (𝕜 := ℂ) G x i W := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      fin_cases k
      · exact hmem _
      · exact hmem _
    have h2 := finrank_span_eq_card hli
    have h3 := (Submodule.finrank_mono hle).trans (hthin i)
    rw [h2] at h3
    simp at h3

/-- **Lemma 32.3** (`generator-endpoint1-mod`), the last assertion: under (i), every
irreducible `T`-module `W` containing `v` equals `Span(E*₁A₀v, E*₂A₁v, …, E*_DA_{D−1}v)`.
(The notes state this for the module of (ii); only irreducibility and `v ∈ W` are used.) -/
theorem lemma32_3_eq_span (Y : DRGData G x D) (hbi : IntersectionNumbersIndependent G)
    {v : X → ℂ} (hv : v ∈ Y.newSubconst 1) (hv0 : v ≠ 0)
    (hdep : ∀ i, 1 ≤ i → i ≤ D - 1 → ¬ LinearIndependent ℂ
      ![qe_vplus (G := G) (x := x) v i, qe_vminus (G := G) (x := x) v i])
    {W : Submodule ℂ (X → ℂ)}
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W) (hvW : v ∈ W) :
    W = Submodule.span ℂ (qe_vplus (G := G) (x := x) v '' Set.Icc 1 D) := by
  have hv1 := qe_subconst_one_mulVec_of_mem_newSubconst Y hv
  have horth := Y.sum_eq_zero_of_mem_newSubconst_one hv
  rw [← Y.span_range_qe_vplus_eq hv1]
  have hle := Y.span_range_qe_vplus_le hbi hv1 hirr.1 hvW
  refine (hirr.2.2 _ hle (Y.isStable_span_qe_vplus hbi hv1 horth hdep) ?_).symm
  intro h
  have : v ∈ Submodule.span ℂ (Set.range (qe_vplus (G := G) (x := x) v)) := by
    have h1 : qe_vplus (G := G) (x := x) v 1
        ∈ Submodule.span ℂ (Set.range (qe_vplus (G := G) (x := x) v)) :=
      Submodule.subset_span ⟨1, rfl⟩
    rwa [qe_vplus_one Y.connected hv1] at h1
  rw [h] at this
  exact hv0 ((Submodule.mem_bot ℂ).1 this)

end DRGData

namespace QPolyData

variable {G : SimpleGraph X} {x : X} {D : ℕ} {Y : DRGData G x D} (Q : QPolyData Y)

include Q in
/-- The joint induction `0⁻, 0⁺, 1⁻, 1⁺, …` of Lemma 34.1 (iii), (iv), in vector form. -/
theorem lemma34_1_iii_iv_aux {v : X → ℂ} (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v)
    (horth : ∑ z, v z = 0) : ∀ i, i ≤ D →
    ((Y.thetaNat i - Y.thetaNat (i + 1)) • DRGData.qe_vminus (G := G) (x := x) v i
      = ∑ h ∈ Finset.range i, (Y.thetaNat h - Y.thetaNat i) • (distMatrix (𝕜 := ℂ) G h *ᵥ v)
        - ∑ h ∈ Finset.range (i + 1),
            subconst (𝕜 := ℂ) G x h *ᵥ ((Fintype.card X : ℂ) • (Q.E 1 *ᵥ v))) ∧
    ((Y.thetaNat i - Y.thetaNat (i + 1)) • DRGData.qe_vplus (G := G) (x := x) v (i + 1)
      = ∑ h ∈ Finset.range (i + 1),
          (Y.thetaNat h - Y.thetaNat (i + 1)) • (distMatrix (𝕜 := ℂ) G h *ᵥ v)
        - ∑ h ∈ Finset.range (i + 1),
            subconst (𝕜 := ℂ) G x h *ᵥ ((Fintype.card X : ℂ) • (Q.E 1 *ᵥ v))) := by
  set θ := Y.thetaNat with hθ
  set vs := (Fintype.card X : ℂ) • (Q.E 1 *ᵥ v) with hvs
  set a : ℕ → X → ℂ := fun h => distMatrix (𝕜 := ℂ) G h *ᵥ v with ha
  have hsumA : ∀ i, ∑ h ∈ Finset.range (i + 1), a h
      = DRGData.qe_vplus (G := G) (x := x) v (i + 1) - DRGData.qe_vminus (G := G) (x := x) v i := by
    intro i
    have := Y.tildeDist_mulVec_eq hv1 horth i
    rwa [tildeDist, Matrix.sum_mulVec] at this
  have plus_of_minus : ∀ i,
      (θ i - θ (i + 1)) • DRGData.qe_vminus (G := G) (x := x) v i
        = ∑ h ∈ Finset.range i, (θ h - θ i) • a h
          - ∑ h ∈ Finset.range (i + 1), subconst (𝕜 := ℂ) G x h *ᵥ vs →
      (θ i - θ (i + 1)) • DRGData.qe_vplus (G := G) (x := x) v (i + 1)
        = ∑ h ∈ Finset.range (i + 1), (θ h - θ (i + 1)) • a h
          - ∑ h ∈ Finset.range (i + 1), subconst (𝕜 := ℂ) G x h *ᵥ vs := by
    intro i hm
    have e : DRGData.qe_vplus (G := G) (x := x) v (i + 1)
        = ∑ h ∈ Finset.range (i + 1), a h + DRGData.qe_vminus (G := G) (x := x) v i := by
      rw [hsumA, sub_add_cancel]
    rw [e, smul_add, hm, Finset.smul_sum, Finset.sum_range_succ (fun h => (θ i - θ (i + 1)) • a h),
      Finset.sum_range_succ (fun h => (θ h - θ (i + 1)) • a h)]
    have hs : ∑ h ∈ Finset.range i, (θ h - θ (i + 1)) • a h
        = ∑ h ∈ Finset.range i, (θ i - θ (i + 1)) • a h
          + ∑ h ∈ Finset.range i, (θ h - θ i) • a h := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← add_smul]; congr 1; ring
    rw [hs]
    abel
  have hii : ∀ h, h ≤ D → subconst (𝕜 := ℂ) G x h *ᵥ vs
      = (θ (h - 1) - θ h) • DRGData.qe_vplus (G := G) (x := x) v h
        - (θ h - θ (h + 1)) • DRGData.qe_vminus (G := G) (x := x) v h :=
    fun h hh => Q.subconst_mulVec_dualVec hv1 horth hh
  have hM0 : DRGData.qe_vminus (G := G) (x := x) v 0 = 0 := DRGData.qe_vminus_zero_eq Y.connected hv1 horth
  intro i
  induction i with
  | zero =>
    intro _
    have hm : (θ 0 - θ (0 + 1)) • DRGData.qe_vminus (G := G) (x := x) v 0
        = ∑ h ∈ Finset.range 0, (θ h - θ 0) • a h
          - ∑ h ∈ Finset.range (0 + 1), subconst (𝕜 := ℂ) G x h *ᵥ vs := by
      rw [hM0, smul_zero, Finset.sum_range_zero, Finset.sum_range_one, hii 0 (Nat.zero_le _),
        hM0, show (0 : ℕ) - 1 = 0 from rfl, sub_self, zero_smul, smul_zero, sub_zero, zero_sub,
        neg_zero]
    exact ⟨hm, plus_of_minus 0 hm⟩
  | succ n ih =>
    intro hn
    obtain ⟨-, hp⟩ := ih (by omega)
    have e := hii (n + 1) hn
    rw [show n + 1 - 1 = n from rfl] at e
    have hm : (θ (n + 1) - θ (n + 1 + 1)) • DRGData.qe_vminus (G := G) (x := x) v (n + 1)
        = ∑ h ∈ Finset.range (n + 1), (θ h - θ (n + 1)) • a h
          - ∑ h ∈ Finset.range (n + 1 + 1), subconst (𝕜 := ℂ) G x h *ᵥ vs := by
      rw [Finset.sum_range_succ (fun h => subconst (𝕜 := ℂ) G x h *ᵥ vs) (n + 1)]
      linear_combination (norm := module) hp + e
    exact ⟨hm, plus_of_minus (n + 1) hm⟩

include Q in
/-- **Lemma 34.1 (iii)** (`mvplusmstarvstar`, the equation `i⁺`).  For `v ∈ (E*₁V)_new`
(here: `E*₁v = v`, `Σ v = 0`) and `v* = |X|E₁v`,
`(θ*_i − θ*_{i+1})E*_{i+1}A_iv = (Σ_{h=0}^{i}(θ*_h − θ*_{i+1})A_h)v − (Σ_{h=0}^{i}E*_h)v*`.
The notes take `0 ≤ i ≤ D − 1`; the Lean statement also allows `i = D` (with the
convention `θ*_{D+1} = 0` of `DRGData.thetaNat`; both sides then vanish or agree).
`E*_{i+1}A_iv` is `DRGData.qe_vplus v (i + 1)`. -/
theorem lemma34_1_iii {v : X → ℂ} (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v)
    (horth : ∑ z, v z = 0) {i : ℕ} (hi : i ≤ D) :
    (Y.thetaNat i - Y.thetaNat (i + 1)) • DRGData.qe_vplus (G := G) (x := x) v (i + 1)
      = (∑ h ∈ Finset.range (i + 1),
          (Y.thetaNat h - Y.thetaNat (i + 1)) • distMatrix (𝕜 := ℂ) G h) *ᵥ v
        - (∑ h ∈ Finset.range (i + 1), subconst (𝕜 := ℂ) G x h)
            *ᵥ ((Fintype.card X : ℂ) • (Q.E 1 *ᵥ v)) := by
  rw [Matrix.sum_mulVec, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]
  exact (Q.lemma34_1_iii_iv_aux hv1 horth i hi).2

include Q in
/-- **Lemma 34.1 (iv)** (`mvplusmstarvstar`, the equation `i⁻`).  With the notation of
`lemma34_1_iii`,
`(θ*_i − θ*_{i+1})E*_iA_{i+1}v = (Σ_{h=0}^{i−1}(θ*_h − θ*_i)A_h)v − (Σ_{h=0}^{i}E*_h)v*`.
The notes take `0 ≤ i ≤ D − 1`; Lean also allows `i = D`.  `E*_iA_{i+1}v` is
`DRGData.qe_vminus v i`. -/
theorem lemma34_1_iv {v : X → ℂ} (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v)
    (horth : ∑ z, v z = 0) {i : ℕ} (hi : i ≤ D) :
    (Y.thetaNat i - Y.thetaNat (i + 1)) • DRGData.qe_vminus (G := G) (x := x) v i
      = (∑ h ∈ Finset.range i, (Y.thetaNat h - Y.thetaNat i) • distMatrix (𝕜 := ℂ) G h) *ᵥ v
        - (∑ h ∈ Finset.range (i + 1), subconst (𝕜 := ℂ) G x h)
            *ᵥ ((Fintype.card X : ℂ) • (Q.E 1 *ᵥ v)) := by
  rw [Matrix.sum_mulVec, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]
  exact (Q.lemma34_1_iii_iv_aux hv1 horth i hi).1

include Q in
/-- The dual eigenvalues `θ*_0, …, θ*_D` are distinct. -/
theorem thetaNat_sub_ne_zero {a b : ℕ} (ha : a ≤ D) (hb : b ≤ D) (hab : a ≠ b) :
    Y.thetaNat a - Y.thetaNat b ≠ 0 := by
  rw [DRGData.thetaNat_of_le ha, DRGData.thetaNat_of_le hb, sub_ne_zero]
  intro h
  exact hab (congrArg Fin.val (Q.thetaStar_injective (Complex.ofReal_injective h)))

/-- `v* = |X|E₁v = Y.E1m *ᵥ v` (the notes' `v*`). -/
theorem dualVec_eq (v : X → ℂ) :
    (Fintype.card X : ℂ) • (Q.E 1 *ᵥ v) = Y.E1m *ᵥ v := by
  rw [← Matrix.smul_mulVec, Q.E_one]

include Q in
/-- **Lemma 34.1 (v)** (`mvplusmstarvstar`).  For `v ∈ (E*₁V)_new` (here: `E*₁v = v`,
`Σ v = 0`), `Mv + M*v* = Span{E*_iA_{i−1}v, E*_{i−1}A_iv | 1 ≤ i ≤ D}`, where
`Mv + M*v*` is `Usp_aux Y v` (the span of `Mv` and `M*(E1m v)`, `E1m v = |X|E₁v = v*` by
`QPolyData.E_one`), `E*_iA_{i−1}v = qe_vplus v i` and `E*_{i−1}A_iv = qe_vminus v (i − 1)`.
As in the notes, no eigenvector hypothesis on `v` is needed (that enters only in
Lemma 34.2); `θ*_i ≠ θ*_{i+1}` (`thetaStar_injective`) is used to divide in (iii), (iv). -/
theorem lemma34_1_v {v : X → ℂ} (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v)
    (horth : ∑ z, v z = 0) :
    Usp_aux Y v = Submodule.span ℂ
      ({w | ∃ i ∈ Finset.Icc 1 D, w = DRGData.qe_vplus (G := G) (x := x) v i} ∪
        {w | ∃ i ∈ Finset.Icc 1 D, w = DRGData.qe_vminus (G := G) (x := x) v (i - 1)}) := by
  set S := Submodule.span ℂ
      ({w | ∃ i ∈ Finset.Icc 1 D, w = DRGData.qe_vplus (G := G) (x := x) v i} ∪
        {w | ∃ i ∈ Finset.Icc 1 D, w = DRGData.qe_vminus (G := G) (x := x) v (i - 1)}) with hS
  have hD3 := Y.hD
  have gP : ∀ i, DRGData.qe_vplus (G := G) (x := x) v i ∈ S := by
    intro i
    by_cases hi : i ∈ Finset.Icc 1 D
    · exact Submodule.subset_span (Or.inl ⟨i, hi, rfl⟩)
    · rw [Finset.mem_Icc, not_and_or] at hi
      rcases hi with hi | hi
      · rw [show i = 0 by omega, Y.qe_vplus_zero hv1]; exact S.zero_mem
      · rw [Y.qe_vplus_eq_zero_of_lt v (by omega)]; exact S.zero_mem
  have gM : ∀ i, DRGData.qe_vminus (G := G) (x := x) v i ∈ S := by
    intro i
    by_cases hi : i + 1 ≤ D
    · exact Submodule.subset_span (Or.inr ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, hi⟩, rfl⟩)
    · by_cases hiD : i = D
      · rw [hiD, Y.qe_vminus_diam v]; exact S.zero_mem
      · rw [Y.qe_vminus_eq_zero_of_lt v (by omega)]; exact S.zero_mem
  have hsumA : ∀ i, (∑ h ∈ Finset.range (i + 1), distMatrix (𝕜 := ℂ) G h) *ᵥ v ∈ S := by
    intro i
    have := Y.tildeDist_mulVec_eq hv1 horth i
    rw [tildeDist] at this
    rw [this]
    exact S.sub_mem (gP _) (gM _)
  have hA : ∀ h, distMatrix (𝕜 := ℂ) G h *ᵥ v ∈ S := by
    intro h
    rcases h with _ | k
    · simpa using hsumA 0
    · have e : distMatrix (𝕜 := ℂ) G (k + 1) *ᵥ v
          = (∑ h ∈ Finset.range (k + 1 + 1), distMatrix (𝕜 := ℂ) G h) *ᵥ v
            - (∑ h ∈ Finset.range (k + 1), distMatrix (𝕜 := ℂ) G h) *ᵥ v := by
        rw [Finset.sum_range_succ _ (k + 1), Matrix.add_mulVec, add_sub_cancel_left]
      rw [e]
      exact S.sub_mem (hsumA _) (hsumA _)
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro w (⟨m, hm, rfl⟩ | ⟨n, hn, rfl⟩)
    · have hle : MbSub G ≤ S.comap (appL_aux v) := by
        rw [MbSub, boseMesner_eq_span_distMatrix (x := x) Y.connected Y.drg Q.hbi D
          (by omega) Y.diamAll]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        exact hA i
      exact hle hm
    · have hle : NbSub G x ≤ S.comap (appL_aux (Y.E1m *ᵥ v)) := by
        rw [NbSub_eq_span (D := D) Y.diam]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨h, rfl⟩
        change subconst (𝕜 := ℂ) G x h *ᵥ (Y.E1m *ᵥ v) ∈ S
        by_cases hh : h ≤ D
        · rw [← Q.dualVec_eq, Q.subconst_mulVec_dualVec hv1 horth hh]
          exact S.sub_mem (S.smul_mem _ (gP h)) (S.smul_mem _ (gM h))
        · rw [Y.subconst_mulVec_eq_zero_of_lt _ (by omega)]; exact S.zero_mem
      exact hle hn
  · have hMmem : ∀ c : ℕ → ℂ, ∀ k, (∑ h ∈ Finset.range k, c h • distMatrix (𝕜 := ℂ) G h) *ᵥ v
        ∈ Usp_aux Y v := fun c k =>
      mem_Usp_M_aux Y (Subalgebra.sum_mem _ fun h _ => Subalgebra.smul_mem _
        (distMatrix_mem_boseMesner (x := x) Y.connected Y.drg Q.hbi h) _)
    have hNmem : ∀ k, (∑ h ∈ Finset.range k, subconst (𝕜 := ℂ) G x h)
        *ᵥ ((Fintype.card X : ℂ) • (Q.E 1 *ᵥ v)) ∈ Usp_aux Y v := fun k => by
      rw [Q.dualVec_eq]
      exact mem_Usp_N_aux Y (Subalgebra.sum_mem _ fun h _ =>
        Algebra.subset_adjoin ⟨h, rfl⟩)
    refine Submodule.span_le.mpr ?_
    rintro w (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> rw [Finset.mem_Icc] at hi
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have hc := Q.thetaNat_sub_ne_zero (a := k) (b := k + 1) (by omega) hi.2 (by omega)
      have e := Q.lemma34_1_iii hv1 horth (i := k) (by omega)
      have : (Y.thetaNat k - Y.thetaNat (k + 1)) • DRGData.qe_vplus (G := G) (x := x) v (k + 1)
          ∈ Usp_aux Y v := by
        rw [e]; exact Submodule.sub_mem _ (hMmem _ _) (hNmem _)
      simpa [smul_smul, inv_mul_cancel₀ hc] using Submodule.smul_mem _ (Y.thetaNat k - Y.thetaNat (k + 1))⁻¹ this
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have hc := Q.thetaNat_sub_ne_zero (a := k) (b := k + 1) (by omega) hi.2 (by omega)
      have e := Q.lemma34_1_iv hv1 horth (i := k) (by omega)
      have : (Y.thetaNat k - Y.thetaNat (k + 1)) • DRGData.qe_vminus (G := G) (x := x) v k
          ∈ Usp_aux Y v := by
        rw [e]; exact Submodule.sub_mem _ (hMmem _ _) (hNmem _)
      simpa [smul_smul, inv_mul_cancel₀ hc] using Submodule.smul_mem _ (Y.thetaNat k - Y.thetaNat (k + 1))⁻¹ this

end QPolyData

namespace DRGData

end DRGData

end Lectures32and34

section Lecture33

section Ideal

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Right-ideal argument of Lemma 33.1 (ii): if `eBC ⊆ eB` for subalgebras `B, C` that
generate an algebra containing `T ⊇ B`, then `eT = eB`. -/
theorem span_singleton_mul_eq_of_right {B C T : Subalgebra ℂ A} (e : A)
    (hT : T ≤ Algebra.adjoin ℂ ((B : Set A) ∪ C)) (hBT : B ≤ T)
    (hBC : Submodule.span ℂ {e} * Subalgebra.toSubmodule B * Subalgebra.toSubmodule C
      ≤ Submodule.span ℂ {e} * Subalgebra.toSubmodule B) :
    Submodule.span ℂ {e} * Subalgebra.toSubmodule T
      = Submodule.span ℂ {e} * Subalgebra.toSubmodule B := by
  set W := Submodule.span ℂ {e} * Subalgebra.toSubmodule B with hW
  have hWB : ∀ w ∈ W, ∀ b ∈ B, w * b ∈ W := by
    have h : W * Subalgebra.toSubmodule B ≤ W := by
      rw [hW, mul_assoc]
      exact mul_le_mul_right (by simpa using Subalgebra.mul_toSubmodule_le B B) _
    exact fun w hw b hb => h (Submodule.mul_mem_mul hw hb)
  have hWC : ∀ w ∈ W, ∀ c ∈ C, w * c ∈ W := fun w hw c hc =>
    hBC (Submodule.mul_mem_mul hw hc)
  let S : Subalgebra ℂ A :=
    { carrier := {t | ∀ w ∈ W, w * t ∈ W}
      mul_mem' := fun {a b} ha hb w hw => by
        rw [← mul_assoc]; exact hb _ (ha w hw)
      add_mem' := fun {a b} ha hb w hw => by
        rw [mul_add]; exact W.add_mem (ha w hw) (hb w hw)
      algebraMap_mem' := fun c w hw => by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
        exact W.smul_mem c hw }
  have hadj : Algebra.adjoin ℂ ((B : Set A) ∪ C) ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro t (ht | ht)
    · exact fun w hw => hWB w hw t ht
    · exact fun w hw => hWC w hw t ht
  have heW : e ∈ W := by
    have := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self e)
      (show (1 : A) ∈ Subalgebra.toSubmodule B from B.one_mem)
    rwa [mul_one] at this
  apply le_antisymm
  · refine Submodule.mul_le.mpr fun m hm t ht => ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hm
    rw [smul_mul_assoc]
    exact W.smul_mem a (hadj (hT ht) e heW)
  · exact mul_le_mul_right (fun b hb => hBT hb) _

/-- Left-ideal version of `span_singleton_mul_eq_of_right`. -/
theorem mul_span_singleton_eq_of_left {B C T : Subalgebra ℂ A} (e : A)
    (hT : T ≤ Algebra.adjoin ℂ ((B : Set A) ∪ C)) (hBT : B ≤ T)
    (hBC : Subalgebra.toSubmodule C * Subalgebra.toSubmodule B * Submodule.span ℂ {e}
      ≤ Subalgebra.toSubmodule B * Submodule.span ℂ {e}) :
    Subalgebra.toSubmodule T * Submodule.span ℂ {e}
      = Subalgebra.toSubmodule B * Submodule.span ℂ {e} := by
  set W := Subalgebra.toSubmodule B * Submodule.span ℂ {e} with hW
  have hWB : ∀ w ∈ W, ∀ b ∈ B, b * w ∈ W := by
    have h : Subalgebra.toSubmodule B * W ≤ W := by
      rw [hW, ← mul_assoc]
      exact mul_le_mul_left (by simpa using Subalgebra.mul_toSubmodule_le B B) _
    exact fun w hw b hb => h (Submodule.mul_mem_mul hb hw)
  have hWC : ∀ w ∈ W, ∀ c ∈ C, c * w ∈ W := fun w hw c hc => by
    have : c * w ∈ Subalgebra.toSubmodule C * W := Submodule.mul_mem_mul hc hw
    rw [hW, ← mul_assoc] at this
    exact hBC this
  let S : Subalgebra ℂ A :=
    { carrier := {t | ∀ w ∈ W, t * w ∈ W}
      mul_mem' := fun {a b} ha hb w hw => by
        rw [mul_assoc]; exact ha _ (hb w hw)
      add_mem' := fun {a b} ha hb w hw => by
        rw [add_mul]; exact W.add_mem (ha w hw) (hb w hw)
      algebraMap_mem' := fun c w hw => by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact W.smul_mem c hw }
  have hadj : Algebra.adjoin ℂ ((B : Set A) ∪ C) ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro t (ht | ht)
    · exact fun w hw => hWB w hw t ht
    · exact fun w hw => hWC w hw t ht
  have heW : e ∈ W := by
    have := Submodule.mul_mem_mul (show (1 : A) ∈ Subalgebra.toSubmodule B from B.one_mem)
      (Submodule.mem_span_singleton_self e)
    rwa [one_mul] at this
  apply le_antisymm
  · refine Submodule.mul_le.mpr fun t ht m hm => ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hm
    rw [mul_smul_comm]
    exact W.smul_mem a (hadj (hT ht) e heW)
  · exact mul_le_mul_left (fun b hb => hBT hb) _

/-- Lemma 33.1 (iii) from (ii) and its left version: `TeT = BeB` for an idempotent `e`. -/
theorem mul_span_singleton_mul_eq {B T : Subalgebra ℂ A} {e : A} (he : e * e = e)
    (hR : Submodule.span ℂ {e} * Subalgebra.toSubmodule T
      = Submodule.span ℂ {e} * Subalgebra.toSubmodule B)
    (hL : Subalgebra.toSubmodule T * Submodule.span ℂ {e}
      = Subalgebra.toSubmodule B * Submodule.span ℂ {e}) :
    Subalgebra.toSubmodule T * Submodule.span ℂ {e} * Subalgebra.toSubmodule T
      = Subalgebra.toSubmodule B * Submodule.span ℂ {e} * Subalgebra.toSubmodule B := by
  have hee : Submodule.span ℂ {e} = Submodule.span ℂ {e} * Submodule.span ℂ {e} := by
    rw [Submodule.span_mul_span, Set.singleton_mul_singleton, he]
  calc Subalgebra.toSubmodule T * Submodule.span ℂ {e} * Subalgebra.toSubmodule T
      = (Subalgebra.toSubmodule T * Submodule.span ℂ {e})
          * (Submodule.span ℂ {e} * Subalgebra.toSubmodule T) := by
        conv_lhs => rw [hee]
        simp only [mul_assoc]
    _ = (Subalgebra.toSubmodule B * Submodule.span ℂ {e})
          * (Submodule.span ℂ {e} * Subalgebra.toSubmodule B) := by rw [hR, hL]
    _ = _ := by
        conv_rhs => rw [hee]
        simp only [mul_assoc]

end Ideal

variable {X : Type*} [Fintype X] [DecidableEq X]

namespace DRGData

variable {G : SimpleGraph X} {x : X} {D : ℕ}

/-- `E*₀A_iE*_j = δ_{ij}E*₀A_i` (used in Lemma 33.1 (i)). -/
theorem subconst_zero_mul_distMatrix_mul_subconst (hG : G.Connected) (i j : ℕ) :
    subconst (𝕜 := ℂ) G x 0 * distMatrix (𝕜 := ℂ) G i * subconst (𝕜 := ℂ) G x j
      = if i = j then subconst (𝕜 := ℂ) G x 0 * distMatrix (𝕜 := ℂ) G i else 0 := by
  ext u v
  rw [subconst_mul_mul_subconst_apply2]
  have h0 : G.dist x u = 0 ↔ u = x := by
    rw [(hG x u).dist_eq_zero_iff]; exact eq_comm
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, subconst_mul_apply]
    by_cases hu : u = x
    · subst hu; by_cases h : G.dist u v = i <;> simp [distMatrix_apply, h]
    · simp [h0, hu]
  · rw [if_neg hij]
    by_cases hu : u = x
    · subst hu
      by_cases h : G.dist u v = i
      · simp [distMatrix_apply, h, hij]
      · simp [distMatrix_apply, h]
    · simp [h0, hu]

/-- `E*_jA_iE*₀ = δ_{ij}A_iE*₀` (transpose of the previous lemma). -/
theorem subconst_mul_distMatrix_mul_subconst_zero (hG : G.Connected) (i j : ℕ) :
    subconst (𝕜 := ℂ) G x j * distMatrix (𝕜 := ℂ) G i * subconst (𝕜 := ℂ) G x 0
      = if i = j then distMatrix (𝕜 := ℂ) G i * subconst (𝕜 := ℂ) G x 0 else 0 := by
  ext u v
  rw [subconst_mul_mul_subconst_apply2]
  have h0 : G.dist x v = 0 ↔ v = x := by
    rw [(hG x v).dist_eq_zero_iff]; exact eq_comm
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, mul_subconst_apply]
    by_cases hv : v = x
    · subst hv
      by_cases h : G.dist u v = i
      · simp [distMatrix_apply, h, SimpleGraph.dist_comm (u := v) (v := u)]
      · simp [distMatrix_apply, h, SimpleGraph.dist_comm (u := v) (v := u)]
    · simp [h0, hv]
  · rw [if_neg hij]
    by_cases hv : v = x
    · subst hv
      by_cases h : G.dist u v = i
      · simp [distMatrix_apply, h, SimpleGraph.dist_comm (u := v) (v := u), hij]
      · simp [distMatrix_apply, h]
    · simp [h0, hv]

end DRGData

/-- `T` is contained in the algebra generated by `M ∪ M*`. -/
theorem T_le_adjoin_M_Mstar (G : SimpleGraph X) (x : X) :
    (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra
      ≤ Algebra.adjoin ℂ (((boseMesner (𝕜 := ℂ) G : Subalgebra ℂ (Matrix X X ℂ)) : Set _)
          ∪ (dualBoseMesner (𝕜 := ℂ) G x : Set (Matrix X X ℂ))) := by
  refine (subconstituentAlgebra_toSubalgebra_le_adjoin G x).trans (Algebra.adjoin_mono ?_)
  rintro m (rfl | ⟨i, rfl⟩)
  · exact Or.inl (Algebra.self_mem_adjoin_singleton ℂ _)
  · exact Or.inr (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- `T` is contained in the algebra generated by `M* ∪ M`. -/
theorem T_le_adjoin_Mstar_M (G : SimpleGraph X) (x : X) :
    (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra
      ≤ Algebra.adjoin ℂ ((dualBoseMesner (𝕜 := ℂ) G x : Set (Matrix X X ℂ))
          ∪ ((boseMesner (𝕜 := ℂ) G : Subalgebra ℂ (Matrix X X ℂ)) : Set _)) := by
  rw [Set.union_comm]; exact T_le_adjoin_M_Mstar G x

/-- `M* ⊆ T`. -/
theorem dualBoseMesner_le_T (G : SimpleGraph X) (x : X) :
    dualBoseMesner (𝕜 := ℂ) G x ≤ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
  Algebra.adjoin_le fun _ ⟨i, hi⟩ => hi ▸
    StarSubalgebra.mem_toSubalgebra.mpr (subconst_mem_subconstituentAlgebra (𝕜 := ℂ) G x i)

namespace DRGData

variable {G : SimpleGraph X} {x : X} {D : ℕ}

/-- `M = Span{A₀, …, A_D}` as a subspace of `Mat_X(ℂ)`. -/
theorem MbSub_eq_span (Y : DRGData G x D) (hbi : IntersectionNumbersIndependent G) :
    MbSub G = Submodule.span ℂ (Set.range fun i : Fin (D + 1) => distMatrix (𝕜 := ℂ) G i) :=
  boseMesner_eq_span_distMatrix (x := x) Y.connected Y.drg hbi D (by have := Y.hD; omega)
    Y.diamAll

/-- **Lemma 33.1 (i)** (`mezerostarm`): `E*₀MM* = E*₀M`.  Products of subspaces are
`Submodule` products in `Mat_X(ℂ)`; `E*₀M` is `span{E*₀} * M`.  The notes state
Lemma 33.1 for a commutative association scheme; here it is proved for the scheme of a
distance-regular graph (`DRGData`, with base-vertex-independent intersection numbers),
the setting of the lectures in which it is used.  The proof is the notes':
`E*₀A_iE*_j = δ_{ij}E*₀A_i`. -/
theorem lemma33_1_i (Y : DRGData G x D) (hbi : IntersectionNumbersIndependent G) :
    Submodule.span ℂ {subconst (𝕜 := ℂ) G x 0} * MbSub G * NbSub G x
      = Submodule.span ℂ {subconst (𝕜 := ℂ) G x 0} * MbSub G := by
  apply le_antisymm
  · rw [Y.MbSub_eq_span hbi, NbSub_eq_span Y.diam, Submodule.span_mul_span,
      Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨_, rfl, _, ⟨i, rfl⟩, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    change subconst (𝕜 := ℂ) G x 0 * distMatrix (𝕜 := ℂ) G i * subconst (𝕜 := ℂ) G x j ∈ _
    rw [subconst_zero_mul_distMatrix_mul_subconst Y.connected]
    split_ifs
    · exact Submodule.subset_span ⟨_, rfl, _, ⟨i, rfl⟩, rfl⟩
    · exact Submodule.zero_mem _
  · intro m hm
    rw [← mul_one m]
    exact Submodule.mul_mem_mul hm (Subalgebra.one_mem (dualBoseMesner (𝕜 := ℂ) G x))

/-- **Lemma 33.1 (i)** (`mezerostarm`), transposed form: `M*ME*₀ ⊆ ME*₀` (DRG setting). -/
theorem lemma33_1_i_left (Y : DRGData G x D) (hbi : IntersectionNumbersIndependent G) :
    NbSub G x * MbSub G * Submodule.span ℂ {subconst (𝕜 := ℂ) G x 0}
      ≤ MbSub G * Submodule.span ℂ {subconst (𝕜 := ℂ) G x 0} := by
  rw [Y.MbSub_eq_span hbi, NbSub_eq_span Y.diam, Submodule.span_mul_span,
    Submodule.span_mul_span, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨_, ⟨j, rfl⟩, _, ⟨i, rfl⟩, rfl⟩, _, rfl, rfl⟩
  change subconst (𝕜 := ℂ) G x j * distMatrix (𝕜 := ℂ) G i * subconst (𝕜 := ℂ) G x 0 ∈ _
  rw [subconst_mul_distMatrix_mul_subconst_zero Y.connected]
  split_ifs
  · exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, _, rfl, rfl⟩
  · exact Submodule.zero_mem _

/-- **Lemma 33.1 (ii)** (`mezerostarm`): `E*₀T = E*₀M` (DRG setting, see `lemma33_1_i`).
The notes' right-ideal argument is `span_singleton_mul_eq_of_right`. -/
theorem lemma33_1_ii (Y : DRGData G x D) (hbi : IntersectionNumbersIndependent G) :
    Submodule.span ℂ {subconst (𝕜 := ℂ) G x 0}
        * Subalgebra.toSubmodule (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra
      = Submodule.span ℂ {subconst (𝕜 := ℂ) G x 0} * MbSub G :=
  span_singleton_mul_eq_of_right _ (T_le_adjoin_M_Mstar G x)
    (boseMesner_le_subconstituentAlgebra G x) (Y.lemma33_1_i hbi).le

/-- **Lemma 33.1 (ii)** (`mezerostarm`), transposed form: `TE*₀ = ME*₀` (DRG setting). -/
theorem lemma33_1_ii_left (Y : DRGData G x D) (hbi : IntersectionNumbersIndependent G) :
    Subalgebra.toSubmodule (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra
        * Submodule.span ℂ {subconst (𝕜 := ℂ) G x 0}
      = MbSub G * Submodule.span ℂ {subconst (𝕜 := ℂ) G x 0} :=
  mul_span_singleton_eq_of_left _ (T_le_adjoin_M_Mstar G x)
    (boseMesner_le_subconstituentAlgebra G x) (Y.lemma33_1_i_left hbi)

/-- **Lemma 33.1 (iii)** (`mezerostarm`): `TE*₀T = ME*₀M` (DRG setting). -/
theorem lemma33_1_iii (Y : DRGData G x D) (hbi : IntersectionNumbersIndependent G) :
    Subalgebra.toSubmodule (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra
        * Submodule.span ℂ {subconst (𝕜 := ℂ) G x 0}
        * Subalgebra.toSubmodule (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra
      = MbSub G * Submodule.span ℂ {subconst (𝕜 := ℂ) G x 0} * MbSub G :=
  mul_span_singleton_mul_eq (subconst_mul_self G x 0) (Y.lemma33_1_ii hbi)
    (Y.lemma33_1_ii_left hbi)

end DRGData

/-- `TfT ⊆ TeT` when `f ∈ T` is a multiple of `fef` (used for `ME*₀M = M*E₀M*`). -/
theorem mul_span_mul_le_of_eq_smul {A : Type*} [Ring A] [Algebra ℂ A] {T : Subalgebra ℂ A}
    {e f : A} (_he : e ∈ T) (hf : f ∈ T) (c : ℂ) (hfe : f = c • (f * e * f)) :
    Subalgebra.toSubmodule T * Submodule.span ℂ {f} * Subalgebra.toSubmodule T
      ≤ Subalgebra.toSubmodule T * Submodule.span ℂ {e} * Subalgebra.toSubmodule T := by
  set U := Subalgebra.toSubmodule T * Submodule.span ℂ {e} * Subalgebra.toSubmodule T
  have hTT : Subalgebra.toSubmodule T * Subalgebra.toSubmodule T ≤ Subalgebra.toSubmodule T := by
    simpa using Subalgebra.mul_toSubmodule_le T T
  have hfU : Submodule.span ℂ {f} ≤ U := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    rw [hfe]
    refine U.smul_mem c (Submodule.mul_mem_mul (Submodule.mul_mem_mul hf
      (Submodule.mem_span_singleton_self e)) hf)
  have hfe' : f ∈ T := hf
  calc Subalgebra.toSubmodule T * Submodule.span ℂ {f} * Subalgebra.toSubmodule T
      ≤ Subalgebra.toSubmodule T * U * Subalgebra.toSubmodule T :=
        mul_le_mul_left (mul_le_mul_right hfU _) _
    _ = (Subalgebra.toSubmodule T * Subalgebra.toSubmodule T) * Submodule.span ℂ {e}
          * (Subalgebra.toSubmodule T * Subalgebra.toSubmodule T) := by
        simp only [U, mul_assoc]
    _ ≤ U := mul_le_mul' (mul_le_mul_left hTT _) hTT

namespace QPolyData

variable {G : SimpleGraph X} {x : X} {D : ℕ} {Y : DRGData G x D} (Q : QPolyData Y)

/-- `E₀ = |X|⁻¹J`. -/
theorem E_zero_eq : Q.E 0 = (Fintype.card X : ℂ)⁻¹ • (allOnes : Matrix X X ℂ) := by
  rw [← Q.E_zero, inv_smul_smul₀ Q.card_ne_zero_base]

/-- `E₀A*_i` is the matrix with every row equal to the `x`-row of `E_i` (`A*_i = |X|·diag(E_i)_{x,·}`). -/
theorem E_zero_mul_dualA (i : Fin (D + 1)) :
    Q.E 0 * Q.dualA i = Matrix.of fun _ w => Q.E i x w := by
  have hc := Q.card_ne_zero_base
  ext u w
  rw [Q.E_zero_eq, dualA, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc,
    one_smul, Matrix.mul_diagonal, allOnes_apply, one_mul, Matrix.of_apply]

/-- `A*_iE₀` is the matrix with every column equal to the `x`-row of `E_i`. -/
theorem dualA_mul_E_zero (i : Fin (D + 1)) :
    Q.dualA i * Q.E 0 = Matrix.of fun u _ => Q.E i x u := by
  have hc := Q.card_ne_zero_base
  ext u w
  rw [Q.E_zero_eq, dualA, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc,
    one_smul, Matrix.diagonal_mul, allOnes_apply, mul_one, Matrix.of_apply]

/-- Entries of `E₀A*_iN`. -/
theorem E_zero_mul_dualA_mul_apply (i : Fin (D + 1)) (N : Matrix X X ℂ) (u v : X) :
    (Q.E 0 * Q.dualA i * N) u v = (Q.E i * N) x v := by
  rw [Q.E_zero_mul_dualA, Matrix.mul_apply, Matrix.mul_apply]
  rfl

/-- Entries of `NA*_iE₀`. -/
theorem mul_dualA_mul_E_zero_apply (i : Fin (D + 1)) (N : Matrix X X ℂ) (u v : X) :
    (N * Q.dualA i * Q.E 0) u v = (N * Q.E i) u x := by
  rw [Matrix.mul_assoc, Q.dualA_mul_E_zero, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.of_apply]
  congr 1
  have := congrFun (congrFun (Q.E_transpose i) w) x
  rw [Matrix.transpose_apply] at this
  exact this

/-- `E₀A*_iE_j = δ_{ij}E₀A*_i` (the Krein parameters `q^j_{0i} = δ_{ij}`). -/
theorem E_zero_mul_dualA_mul_E (i j : Fin (D + 1)) :
    Q.E 0 * Q.dualA i * Q.E j = if i = j then Q.E 0 * Q.dualA i else 0 := by
  have key : ∀ N, Q.E 0 * Q.dualA i * N = Q.E 0 * Q.dualA i * (Q.E i * N) := by
    intro N; ext u v
    rw [Q.E_zero_mul_dualA_mul_apply, Q.E_zero_mul_dualA_mul_apply, ← Matrix.mul_assoc,
      Q.E_idem]
  rw [key, Q.E_mul]
  split_ifs with h
  · subst h
    calc Q.E 0 * Q.dualA i * Q.E i = Q.E 0 * Q.dualA i * (Q.E i * 1) := by rw [Matrix.mul_one]
      _ = _ := by rw [← key, Matrix.mul_one]
  · rw [Matrix.mul_zero]

/-- `E_jA*_iE₀ = δ_{ij}A*_iE₀`. -/
theorem E_mul_dualA_mul_E_zero (i j : Fin (D + 1)) :
    Q.E j * Q.dualA i * Q.E 0 = if i = j then Q.dualA i * Q.E 0 else 0 := by
  have key : ∀ N, N * Q.dualA i * Q.E 0 = (N * Q.E i) * Q.dualA i * Q.E 0 := by
    intro N; ext u v
    rw [Q.mul_dualA_mul_E_zero_apply, Q.mul_dualA_mul_E_zero_apply, Matrix.mul_assoc,
      Q.E_idem]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl]
    calc Q.E i * Q.dualA i * Q.E 0 = (1 * Q.E i) * Q.dualA i * Q.E 0 := by rw [Matrix.one_mul]
      _ = 1 * Q.dualA i * Q.E 0 := by rw [← key]
      _ = _ := by rw [Matrix.one_mul]
  · rw [ite_eq_right h, key, Q.E_orth j i (Ne.symm h), Matrix.zero_mul, Matrix.zero_mul]

/-- `M* = Span{A*₀, …, A*_D}` for a `Q`-polynomial structure. -/
theorem NbSub_eq_span_dualA : NbSub G x = Submodule.span ℂ (Set.range Q.dualA) :=
  le_antisymm Q.NbSub_le_span_dualA
    (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact Q.dualA_mem i))

include Q in
/-- `JE*₀J = J`. -/
theorem allOnes_mul_subconst_zero_mul_allOnes :
    (allOnes : Matrix X X ℂ) * subconst (𝕜 := ℂ) G x 0 * allOnes = allOnes := by
  ext u v
  rw [subconst_zero_eq_diagonal_single Y.connected, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, allOnes_apply, one_mul, mul_one, Pi.single_apply]
  simp

include Q in
/-- `E*₀JE*₀ = E*₀`. -/
theorem subconst_zero_mul_allOnes_mul_subconst_zero :
    subconst (𝕜 := ℂ) G x 0 * (allOnes : Matrix X X ℂ) * subconst (𝕜 := ℂ) G x 0
      = subconst (𝕜 := ℂ) G x 0 := by
  rw [subconst_zero_eq_diagonal_single Y.connected]
  ext u v
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, allOnes_apply, Matrix.diagonal_apply,
    Pi.single_apply]
  by_cases hu : u = x <;> by_cases hv : v = x <;> simp [hu, hv] <;> aesop

/-- **Lemma 33.1 (iv)** (`mezerostarm`): `E*₀E₀E*₀ = |X|⁻¹E*₀`. -/
theorem lemma33_1_iv :
    subconst (𝕜 := ℂ) G x 0 * Q.E 0 * subconst (𝕜 := ℂ) G x 0
      = (Fintype.card X : ℂ)⁻¹ • subconst (𝕜 := ℂ) G x 0 := by
  rw [Q.E_zero_eq, Matrix.mul_smul, Matrix.smul_mul, Q.subconst_zero_mul_allOnes_mul_subconst_zero]

/-- **Lemma 33.1 (v)** (`mezerostarm`), dual of (i): `E₀M*M = E₀M*`.  Proof as in the
notes: `E₀A*_iE_j = δ_{ij}E₀A*_i` (`q^j_{0i} = δ_{ij}`), with `M* = Span{A*_i}`. -/
theorem lemma33_1_v_i :
    Submodule.span ℂ {Q.E 0} * NbSub G x * MbSub G = Submodule.span ℂ {Q.E 0} * NbSub G x := by
  apply le_antisymm
  · rw [Q.NbSub_eq_span_dualA, MbSub, Q.span_E, Submodule.span_mul_span,
      Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨_, rfl, _, ⟨i, rfl⟩, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    change Q.E 0 * Q.dualA i * Q.E j ∈ _
    rw [Q.E_zero_mul_dualA_mul_E]
    split_ifs
    · exact Submodule.subset_span ⟨_, rfl, _, ⟨i, rfl⟩, rfl⟩
    · exact Submodule.zero_mem _
  · intro m hm
    rw [← mul_one m]
    exact Submodule.mul_mem_mul hm (Subalgebra.one_mem (boseMesner (𝕜 := ℂ) G))

/-- **Lemma 33.1 (v)** (`mezerostarm`), dual of (i), transposed form: `MM*E₀ ⊆ M*E₀`. -/
theorem lemma33_1_v_i_left :
    MbSub G * NbSub G x * Submodule.span ℂ {Q.E 0} ≤ NbSub G x * Submodule.span ℂ {Q.E 0} := by
  rw [Q.NbSub_eq_span_dualA, MbSub, Q.span_E, Submodule.span_mul_span,
    Submodule.span_mul_span, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨_, ⟨j, rfl⟩, _, ⟨i, rfl⟩, rfl⟩, _, rfl, rfl⟩
  change Q.E j * Q.dualA i * Q.E 0 ∈ _
  rw [Q.E_mul_dualA_mul_E_zero]
  split_ifs
  · exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, _, rfl, rfl⟩
  · exact Submodule.zero_mem _

/-- **Lemma 33.1 (v)** (`mezerostarm`), dual of (ii): `E₀T = E₀M*`. -/
theorem lemma33_1_v_ii :
    Submodule.span ℂ {Q.E 0}
        * Subalgebra.toSubmodule (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra
      = Submodule.span ℂ {Q.E 0} * NbSub G x :=
  span_singleton_mul_eq_of_right _ (T_le_adjoin_Mstar_M G x) (dualBoseMesner_le_T G x)
    Q.lemma33_1_v_i.le

/-- **Lemma 33.1 (v)** (`mezerostarm`), dual of (ii), transposed form: `TE₀ = M*E₀`. -/
theorem lemma33_1_v_ii_left :
    Subalgebra.toSubmodule (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra
        * Submodule.span ℂ {Q.E 0}
      = NbSub G x * Submodule.span ℂ {Q.E 0} :=
  mul_span_singleton_eq_of_left _ (T_le_adjoin_Mstar_M G x) (dualBoseMesner_le_T G x)
    Q.lemma33_1_v_i_left

/-- **Lemma 33.1 (v)** (`mezerostarm`), dual of (iii): `TE₀T = M*E₀M*`. -/
theorem lemma33_1_v_iii :
    Subalgebra.toSubmodule (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra
        * Submodule.span ℂ {Q.E 0}
        * Subalgebra.toSubmodule (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra
      = NbSub G x * Submodule.span ℂ {Q.E 0} * NbSub G x :=
  mul_span_singleton_mul_eq (Q.E_idem 0) Q.lemma33_1_v_ii Q.lemma33_1_v_ii_left

/-- **Lemma 33.1 (v)** (`mezerostarm`), dual of (iv): `E₀E*₀E₀ = |X|⁻¹E₀`. -/
theorem lemma33_1_v_iv :
    Q.E 0 * subconst (𝕜 := ℂ) G x 0 * Q.E 0 = (Fintype.card X : ℂ)⁻¹ • Q.E 0 := by
  rw [Q.E_zero_eq, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    Q.allOnes_mul_subconst_zero_mul_allOnes]

/-- **Lemma 33.1**, last assertion (`mezerostarm`): `ME*₀M = M*E₀M*`.  Proof as in the
notes: both equal `TE*₀T = TE₀T` by (iii), (v), since `E*₀ ∈ TE₀T` and `E₀ ∈ TE*₀T` by (iv)
and its dual. -/
theorem lemma33_1_M_subconst_zero_M :
    MbSub G * Submodule.span ℂ {subconst (𝕜 := ℂ) G x 0} * MbSub G
      = NbSub G x * Submodule.span ℂ {Q.E 0} * NbSub G x := by
  have hc := Q.card_ne_zero_base
  have hE0T : Q.E 0 ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
    boseMesner_le_subconstituentAlgebra G x (Q.E_mem 0)
  have hS0T : subconst (𝕜 := ℂ) G x 0 ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
    StarSubalgebra.mem_toSubalgebra.mpr (subconst_mem_subconstituentAlgebra (𝕜 := ℂ) G x 0)
  rw [← Y.lemma33_1_iii Q.hbi, ← Q.lemma33_1_v_iii]
  apply le_antisymm
  · refine mul_span_mul_le_of_eq_smul hE0T hS0T (Fintype.card X : ℂ) ?_
    rw [Q.lemma33_1_iv, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · refine mul_span_mul_le_of_eq_smul hS0T hE0T (Fintype.card X : ℂ) ?_
    rw [Q.lemma33_1_v_iv, smul_smul, mul_inv_cancel₀ hc, one_smul]

end QPolyData

end Lecture33

section Lecture34_3

variable {X : Type*} [Fintype X] [DecidableEq X]

open scoped ComplexOrder

namespace QPolyData

variable {G : SimpleGraph X} {x : X} {D : ℕ} {Y : DRGData G x D} (Q : QPolyData Y)

/-- Elements of `E*₁TE*₁ = Span{J̃, E*₁, Ã, Ã², …}` act on two eigenvectors of `Ã` in
`(E*₁V)_new` with the same eigenvalue by the same scalar. -/
theorem exists_common_scalar_of_mem_firstSubconstSpan {v v' : X → ℂ} {η : ℂ}
    (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) (hv1' : subconst (𝕜 := ℂ) G x 1 *ᵥ v' = v')
    (hJ : Y.tildeJ *ᵥ v = 0) (hJ' : Y.tildeJ *ᵥ v' = 0)
    (hA : Y.tildeA *ᵥ v = η • v) (hA' : Y.tildeA *ᵥ v' = η • v')
    {t : Matrix X X ℂ} (ht : t ∈ Y.firstSubconstSpan) :
    ∃ κ : ℂ, t *ᵥ v = κ • v ∧ t *ᵥ v' = κ • v' := by
  have hpow : ∀ (n : ℕ) (w : X → ℂ), Y.tildeA *ᵥ w = η • w →
      Y.tildeA ^ n *ᵥ w = η ^ n • w := by
    intro n w hw
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  induction ht using Submodule.span_induction with
  | mem t ht =>
    rcases ht with ⟨n, -, rfl⟩ | ht
    · exact ⟨η ^ (n + 1), hpow _ _ hA, hpow _ _ hA'⟩
    · rcases ht with rfl | rfl
      · exact ⟨0, by rw [hJ, zero_smul], by rw [hJ', zero_smul]⟩
      · exact ⟨1, by rw [hv1, one_smul], by rw [hv1', one_smul]⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨κa, ha1, ha2⟩ := ha
    obtain ⟨κb, hb1, hb2⟩ := hb
    exact ⟨κa + κb, by rw [Matrix.add_mulVec, ha1, hb1, add_smul],
      by rw [Matrix.add_mulVec, ha2, hb2, add_smul]⟩
  | smul c a _ ha =>
    obtain ⟨κ, h1, h2⟩ := ha
    exact ⟨c * κ, by rw [Matrix.smul_mulVec, h1, smul_smul],
      by rw [Matrix.smul_mulVec, h2, smul_smul]⟩

include Q in
/-- The kernel step of Lemma 34.3 (iii): for eigenvectors `v, v'` of `Ã` in `(E*₁V)_new` with
the same eigenvalue, `sv = 0 ⇔ sv' = 0` for every `s ∈ T`. -/
theorem mulVec_eq_zero_iff_of_same_eigenvalue {v v' : X → ℂ} {η : ℂ}
    (hv0 : v ≠ 0) (hv0' : v' ≠ 0)
    (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) (hv1' : subconst (𝕜 := ℂ) G x 1 *ᵥ v' = v')
    (hJ : Y.tildeJ *ᵥ v = 0) (hJ' : Y.tildeJ *ᵥ v' = 0)
    (hA : Y.tildeA *ᵥ v = η • v) (hA' : Y.tildeA *ᵥ v' = η • v')
    {s : Matrix X X ℂ} (hs : s ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra) :
    s *ᵥ v = 0 ↔ s *ᵥ v' = 0 := by
  have hss : star s * s ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
    mul_mem (StarSubalgebra.mem_toSubalgebra.mpr
      (star_mem (StarSubalgebra.mem_toSubalgebra.mp hs))) hs
  have ht := Q.sandwich_mem_firstSubconstSpan hss
  obtain ⟨κ, h1, h2⟩ :=
    exists_common_scalar_of_mem_firstSubconstSpan hv1 hv1' hJ hJ' hA hA' ht
  have hn : ∀ w : X → ℂ, subconst (𝕜 := ℂ) G x 1 *ᵥ w = w →
      (subconst (𝕜 := ℂ) G x 1 * (star s * s) * subconst (𝕜 := ℂ) G x 1) *ᵥ w = κ • w →
      w ≠ 0 → (s *ᵥ w = 0 ↔ κ = 0) := by
    intro w hw1 hwt hw0
    have key := star_mulVec_dotProduct_aux5C (G := G) (x := x) hw1 s s
    rw [show subconst (𝕜 := ℂ) G x 1 * star s * s * subconst (𝕜 := ℂ) G x 1
        = subconst (𝕜 := ℂ) G x 1 * (star s * s) * subconst (𝕜 := ℂ) G x 1 by
          rw [Matrix.mul_assoc (subconst (𝕜 := ℂ) G x 1) (star s)], hwt, dotProduct_smul,
      smul_eq_mul] at key
    have hnw : star w ⬝ᵥ w ≠ 0 := fun h => hw0 (cr_star_dotProduct_self_eq_zero h)
    constructor
    · intro h
      rw [h, star_zero, zero_dotProduct] at key
      exact (mul_eq_zero.mp key.symm).resolve_right hnw
    · intro h
      rw [h, zero_mul] at key
      exact cr_star_dotProduct_self_eq_zero key
  rw [hn v hv1 h1 hv0, hn v' hv1' h2 hv0']

/-- A cyclic `T`-module `Tv'` is the image of `T` under `s ↦ sv`. -/
theorem range_appL_eq_cyclicModule (v : X → ℂ) :
    LinearMap.range ((appL_aux v).comp
        (Subalgebra.toSubmodule (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra).subtype)
      = cyclicModule G x v := by
  apply le_antisymm
  · rintro _ ⟨s, rfl⟩
    exact Submodule.subset_span ⟨s.1, s.2, rfl⟩
  · rw [cyclicModule, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

/-- If `s ↦ sv` and `s ↦ sv'` (`s ∈ T`) have the same kernel, then `Tv ≅ Tv'` as
`T`-modules, by `sv ↦ sv'`. -/
theorem isModuleIso_cyclicModule_of_ker {v v' : X → ℂ}
    (hker : ∀ s ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra,
      s *ᵥ v = 0 ↔ s *ᵥ v' = 0) :
    IsModuleIso (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra
      (cyclicModule G x v) (cyclicModule G x v') := by
  set TS := Subalgebra.toSubmodule (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra
  set f := (appL_aux v).comp TS.subtype with hf
  set f' := (appL_aux v').comp TS.subtype with hf'
  have hK : LinearMap.ker f = LinearMap.ker f' := by
    ext s
    simp only [LinearMap.mem_ker]
    exact hker s.1 s.2
  let σ0 : LinearMap.range f ≃ₗ[ℂ] LinearMap.range f' :=
    f.quotKerEquivRange.symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hK ≪≫ₗ f'.quotKerEquivRange
  have hσ0 : ∀ s : TS, σ0 ⟨f s, LinearMap.mem_range_self f s⟩
      = ⟨f' s, LinearMap.mem_range_self f' s⟩ := by
    intro s
    simp only [σ0, LinearEquiv.trans_apply, LinearMap.quotKerEquivRange_symm_apply_image,
      Submodule.mkQ_apply, Submodule.quotEquivOfEq_mk]
    rfl
  have hr := range_appL_eq_cyclicModule (G := G) (x := x) v
  have hr' := range_appL_eq_cyclicModule (G := G) (x := x) v'
  let σ : cyclicModule G x v ≃ₗ[ℂ] cyclicModule G x v' :=
    (LinearEquiv.ofEq _ _ hr).symm ≪≫ₗ σ0 ≪≫ₗ LinearEquiv.ofEq _ _ hr'
  have hσ : ∀ (s : TS) (h : f s ∈ cyclicModule G x v), ((σ ⟨f s, h⟩ : cyclicModule G x v') :
      X → ℂ) = f' s := by
    intro s h
    have e : (LinearEquiv.ofEq _ _ hr).symm ⟨f s, h⟩ = ⟨f s, LinearMap.mem_range_self f s⟩ :=
      Subtype.ext rfl
    simp only [σ, LinearEquiv.trans_apply, e, hσ0, LinearEquiv.coe_ofEq_apply]
  refine ⟨σ, fun a ha w haw => ?_⟩
  obtain ⟨s, hs⟩ : (w : X → ℂ) ∈ LinearMap.range f := by rw [hr]; exact w.2
  have hw : w = ⟨f s, by rw [hs]; exact w.2⟩ := Subtype.ext hs.symm
  have has : a * s.1 ∈ TS := Subalgebra.mul_mem _ ha s.2
  have e1 : a *ᵥ (w : X → ℂ) = f ⟨a * s.1, has⟩ := by
    rw [← hs]; simp [f, appL_aux, Matrix.mulVec_mulVec]
  have e2 : (⟨a *ᵥ (w : X → ℂ), haw⟩ : cyclicModule G x v) = ⟨f ⟨a * s.1, has⟩, e1 ▸ haw⟩ :=
    Subtype.ext e1
  rw [e2, hσ, hw, hσ]
  simp [f', appL_aux, Matrix.mulVec_mulVec]

/-- `Ã = E*₁AE*₁ ∈ T`. -/
theorem tildeA_mem_T' :
    Y.tildeA ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
  mul_mem (mul_mem (QPolyData.subconst_mem_T 1) QPolyData.adj_mem_T) (QPolyData.subconst_mem_T 1)

include Q in
/-- **Lemma 34.3** (iii).  Let `0 ≠ v, v' ∈ (E*₁V)_new` be eigenvectors of `Ã` with eigenvalues
`η, η'`.  Then `Tv ≅ Tv'` as `T`-modules iff `η = η'`.

In the notes the condition is `a₀(Tv) = a₀(Tv')`; for these modules `E*₁(Tv) = span{v}` and
`a₀(Tv)` is the scalar by which `E*₁AE*₁ = Ã` acts there, namely `η`, so we state the
condition directly as `η = η'`.  Thinness of `Tv` is not needed. -/
theorem lemma34_3_iii {v v' : X → ℂ} {η η' : ℂ} (hv0 : v ≠ 0) (hv0' : v' ≠ 0)
    (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) (hv1' : subconst (𝕜 := ℂ) G x 1 *ᵥ v' = v')
    (hJ : Y.tildeJ *ᵥ v = 0) (hJ' : Y.tildeJ *ᵥ v' = 0)
    (hA : Y.tildeA *ᵥ v = η • v) (hA' : Y.tildeA *ᵥ v' = η' • v') :
    IsModuleIso (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra
      (cyclicModule G x v) (cyclicModule G x v') ↔ η = η' := by
  constructor
  · intro h
    have hvm : v ∈ matImage (subconst (𝕜 := ℂ) G x 1) (cyclicModule G x v) :=
      mem_matImage.2 ⟨v, DRGData.qe_mem_cyclicModule v, hv1⟩
    obtain ⟨u, hu, hu0, hAu⟩ := h.transport (DRGData.qe_isStable_cyclicModule v)
      (QPolyData.subconst_mem_T 1) (subconst_mul_self G x 1) tildeA_mem_T' hvm hv0 hA
    obtain ⟨t, ht, rfl⟩ := mem_matImage.1 hu
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (Q.e1_mulVec_mem_aux5C hv1' hJ' hA' ht)
    rw [← hc, Matrix.mulVec_smul, hA', smul_smul, smul_smul, mul_comm] at hAu
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hu0 (by rw [← hc, zero_smul])
    have h2 : ((η' - η) * c) • v' = 0 := by
      rw [sub_mul, sub_smul, hAu, sub_self]
    rcases mul_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hv0') with h3 | h3
    · exact (sub_eq_zero.1 h3).symm
    · exact absurd h3 hc0
  · rintro rfl
    exact isModuleIso_cyclicModule_of_ker fun s hs =>
      Q.mulVec_eq_zero_iff_of_same_eigenvalue hv0 hv0' hv1 hv1' hJ hJ' hA hA' hs

/-- `Ã` maps `E*₁W` into itself for a `T`-module `W`. -/
theorem tildeA_mulVec_mem_subconstImage_one {W : Submodule ℂ (X → ℂ)}
    (hW : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W) {u : X → ℂ}
    (hu : u ∈ subconstImage (𝕜 := ℂ) G x 1 W) :
    Y.tildeA *ᵥ u ∈ subconstImage (𝕜 := ℂ) G x 1 W := by
  obtain ⟨w, hw, rfl⟩ := mem_matImage.1 hu
  refine mem_matImage.2 ⟨(adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1) *ᵥ
    (subconst (𝕜 := ℂ) G x 1 *ᵥ w), hW _ (mul_mem QPolyData.adj_mem_T
      (QPolyData.subconst_mem_T 1)) _ (hW _ (QPolyData.subconst_mem_T 1) _ hw), ?_⟩
  simp only [DRGData.tildeA, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **Lemma 34.3** (ii).  Every irreducible `T`-module `W` with endpoint `1` has the form
`W = Tv'` for an eigenvector `0 ≠ v' ∈ (E*₁V)_new` of `Ã`.

We return `v' ∈ E*₁W` (so `v' ∈ (E*₁V)_new = Y.newSubconst 1`) together with the facts
`E*₁v' = v'`, `Σ v' = 0`, `J̃v' = 0` that the other results of this file use. -/
theorem lemma34_3_ii {W : Submodule ℂ (X → ℂ)}
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hend : IsEndpoint G x W 1) :
    ∃ (v' : X → ℂ) (η : ℂ), v' ≠ 0 ∧ v' ∈ subconstImage (𝕜 := ℂ) G x 1 W ∧
      v' ∈ Y.newSubconst 1 ∧ subconst (𝕜 := ℂ) G x 1 *ᵥ v' = v' ∧ ∑ z, v' z = 0 ∧
      Y.tildeJ *ᵥ v' = 0 ∧ Y.tildeA *ᵥ v' = η • v' ∧ W = cyclicModule G x v' := by
  have hW := hirr.1
  set p := subconstImage (𝕜 := ℂ) G x 1 W
  haveI : Nontrivial p := Submodule.nontrivial_iff_ne_bot.2 hend.1
  let f : Module.End ℂ p := (Matrix.toLin' Y.tildeA).restrict
    (fun u hu => tildeA_mulVec_mem_subconstImage_one hW hu)
  obtain ⟨η, hη⟩ := Module.End.exists_eigenvalue f
  obtain ⟨u, hu⟩ := hη.exists_hasEigenvector
  have hfu := hu.apply_eq_smul
  have hu0 : (u : X → ℂ) ≠ 0 := fun h => hu.2 (Subtype.ext h)
  have hAu : Y.tildeA *ᵥ (u : X → ℂ) = η • (u : X → ℂ) := by
    have h2 : ((f u : p) : X → ℂ) = Y.tildeA *ᵥ (u : X → ℂ) := rfl
    have := congrArg Subtype.val hfu
    rw [h2] at this
    simpa using this
  have hup : (u : X → ℂ) ∈ p := u.2
  have hu1 : subconst (𝕜 := ℂ) G x 1 *ᵥ (u : X → ℂ) = u := by
    obtain ⟨w, -, hw⟩ := mem_matImage.1 hup
    rw [← hw, Matrix.mulVec_mulVec, subconst_mul_self]
  have huW : (u : X → ℂ) ∈ W := by
    obtain ⟨w, hw, hw'⟩ := mem_matImage.1 hup
    rw [← hw']; exact hW _ (QPolyData.subconst_mem_T 1) _ hw
  have hsum : ∑ z, (u : X → ℂ) z = 0 :=
    sum_eq_zero_of_mem_subconstImage_one_aux hW (hend.2 0 one_pos) hup
  refine ⟨u, η, hu0, hup, Submodule.subset_span ⟨W, hirr, hend, hup⟩, hu1, hsum,
    DRGData.qe_tildeJ_mulVec_eq_zero Y hu1 hsum, hAu, ?_⟩
  refine (hirr.2.2 _ (DRGData.qe_cyclicModule_le_of_isStable hW huW)
    (DRGData.qe_isStable_cyclicModule _) ?_).symm
  exact (Submodule.ne_bot_iff _).2 ⟨u, DRGData.qe_mem_cyclicModule _, hu0⟩

include Q in
/-- For an eigenvector `0 ≠ v ∈ E*₁V` of `Ã` with `Σ v = 0`, the module `Tv` has endpoint `1`
(`E*₀Tv = 0` since `Tv = Span{v⁺_i, v⁻_i}` by Lemma 34.2 (ii)). -/
theorem isEndpoint_one_cyclicModule {v : X → ℂ} {η : ℂ} (hv0 : v ≠ 0)
    (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) (horth : ∑ z, v z = 0)
    (hA : Y.tildeA *ᵥ v = η • v) : IsEndpoint G x (cyclicModule G x v) 1 := by
  refine ⟨fun h => ?_, fun i hi => ?_⟩
  · have hm : v ∈ subconstImage (𝕜 := ℂ) G x 1 (cyclicModule G x v) :=
      mem_matImage.2 ⟨v, DRGData.qe_mem_cyclicModule v, hv1⟩
    rw [h, Submodule.mem_bot] at hm
    exact hv0 hm
  · obtain rfl : i = 0 := by omega
    rw [eq_bot_iff]
    intro u hu
    obtain ⟨w, hw, rfl⟩ := mem_matImage.1 hu
    rw [Q.cyclicModule_eq_qe_span hv1 horth η hA, DRGData.qe_span] at hw
    rw [Submodule.mem_bot]
    clear hu
    induction hw using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨j, rfl⟩ | ⟨j, hj, rfl⟩
      · rw [DRGData.qe_subconst_mulVec_vplus]
        by_cases hj : 0 = j
        · subst hj; rw [ite_eq_left rfl]; exact Y.qe_vplus_zero hv1
        · rw [ite_eq_right hj]
      · rw [DRGData.qe_subconst_mulVec_vminus, ite_eq_right (by omega)]
    | zero => exact Matrix.mulVec_zero _
    | add a b _ _ ha hb => rw [Matrix.mulVec_add, ha, hb, add_zero]
    | smul c a _ ha => rw [Matrix.mulVec_smul, ha, smul_zero]

include Q in
/-- **Lemma 34.3** (i), the direction "`Tv` thin `⇒ M*v* ⊆ Mv`".  Let `0 ≠ v ∈ (E*₁V)_new` be an
eigenvector of `Ã` (`E*₁v = v`, `Σ v = 0`), and `v* = |X|E₁v = Y.E1m *ᵥ v`.  If `Tv` is thin
then every `n ∈ M*` satisfies `n v* ∈ Mv = {m v | m ∈ M}`.

The proof is the notes' one: a thin irreducible module is `Mw₀` for `0 ≠ w₀ ∈ E*_rW`
(Lemma `thin-module-structure`, `exists_aeval_of_mem`), applied with `w₀ = v`.

The converse "`M*v* ⊆ Mv ⇒ Tv` thin" is `QPolyData.lemma34_3_i_converse` in
`Terwilliger/Notes/FinalGaps.lean`, which first formalizes the dual versions of Lemma
`thin-module-structure` and Corollary `thin-is-dualthin` that the notes leave to the reader. -/
theorem lemma34_3_i {v : X → ℂ} {η : ℂ} (hv0 : v ≠ 0)
    (hv1 : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v) (horth : ∑ z, v z = 0)
    (hA : Y.tildeA *ᵥ v = η • v) (hthin : ThinModule G x (cyclicModule G x v))
    {n : Matrix X X ℂ} (hn : n ∈ NbSub G x) :
    ∃ m ∈ MbSub G, n *ᵥ (Y.E1m *ᵥ v) = m *ᵥ v := by
  have hJ := DRGData.qe_tildeJ_mulVec_eq_zero Y hv1 horth
  have hirr := Q.cyclicModule_isIrreducible_of_eigen hv0 hv1 hJ hA
  have hend := Q.isEndpoint_one_cyclicModule hv0 hv1 horth hA
  have hst := DRGData.qe_isStable_cyclicModule (G := G) (x := x) v
  obtain ⟨d, hdiam⟩ := exists_isDiameter_of_irreducible hst hirr hend
  have hmem : n *ᵥ (Y.E1m *ᵥ v) ∈ cyclicModule G x v := by
    rw [Q.cyclicModule_eq_Usp hv1 horth η hA]
    exact mem_Usp_N_aux Y hn
  obtain ⟨q, -, hq⟩ := exists_aeval_of_mem hst hirr hthin hend hdiam
    (hasThinA_thinScalarA hst hthin) (hasThinX_thinScalarX hst hthin)
    (mem_matImage.2 ⟨v, DRGData.qe_mem_cyclicModule v, hv1⟩) hv0 hmem
  refine ⟨Polynomial.aeval (adj (𝕜 := ℂ) G) q, ?_, hq⟩
  rw [mem_MbSub]
  exact (Polynomial.aeval_mem_adjoin_singleton ℂ (adj (𝕜 := ℂ) G) : _)

include Q in
/-- The quartic identity of Theorem 35.1 (i) (`QPolyData.quartic_eq_zero`) for a single
eigenvector `w`, assuming only that `Tw` is thin (rather than that every irreducible module is
thin). -/
theorem quartic_eq_zero_of_thin {cJ c0 c1 c2 : ℂ}
    (hc : subconst (𝕜 := ℂ) G x 1 * distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 2
        * distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 1
      = cJ • Y.tildeJ + c0 • subconst (𝕜 := ℂ) G x 1 + c1 • Y.tildeA + c2 • (Y.tildeA * Y.tildeA))
    {w : X → ℂ} {η : ℂ} (hw0 : w ≠ 0)
    (hw1 : subconst (𝕜 := ℂ) G x 1 *ᵥ w = w) (hwJ : Y.tildeJ *ᵥ w = 0)
    (hwA : Y.tildeA *ᵥ w = η • w) (hthin : ThinModule G x (cyclicModule G x w)) :
    (-η ^ 2 + ((aval G x 1 : ℂ) - cval G x 2) * η + ((valency G x : ℂ) - cval G x 2))
        * (c0 + c1 * η + c2 * η ^ 2) - (bval G x 2 : ℂ) ^ 2 * (η + 1) ^ 2 = 0 := by
  set W := cyclicModule G x w with hWdef
  have hfr := hthin 2
  have hwW : w ∈ W := DRGData.qe_mem_cyclicModule w
  have hstab := DRGData.qe_isStable_cyclicModule (G := G) (x := x) w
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
    plus_minus_aux5C Q hw1 hwJ hwA, minus_plus_aux5C Q hw1 hwJ hwA] at hgram
  have hn : star w ⬝ᵥ w ≠ 0 := fun h => hw0 (cr_star_dotProduct_self_eq_zero h)
  have hn2 : (star w ⬝ᵥ w) ^ 2 ≠ 0 := pow_ne_zero 2 hn
  have key : ((-η ^ 2 + ((aval G x 1 : ℂ) - cval G x 2) * η + ((valency G x : ℂ) - cval G x 2))
        * (c0 + c1 * η + c2 * η ^ 2) - (bval G x 2 : ℂ) ^ 2 * (η + 1) ^ 2)
        * (star w ⬝ᵥ w) ^ 2 = 0 := by
    linear_combination hgram
  exact (mul_eq_zero.mp key).resolve_right hn2

include Q in
/-- **Claim 5** in the proof of Theorem 35.1 (`dim5`), as in the notes since commit 8638e9c:
the quartic `Φ₂ = p⁺⁺p⁻⁻ - b₂²(λ+1)²` (`quartic_aux5D`) is a nonzero polynomial as soon as there
is one eigenvector `0 ≠ w ∈ E*₁V` of `Ã` with `J̃w = 0` (i.e. `(E*₁V)_{new} ≠ 0`).  The proof is
the notes' (Gavrilyuk–Koolen, arXiv:1403.4027, §4): if `Φ₂ = 0` then `p⁻⁻ = -b₂²`, and
`‖E*₂A₃E*₁w‖² = p⁻⁻(λ)‖w‖² < 0`. -/
theorem quartic_ne_zero_of_eigen {cJ c0 c1 c2 : ℂ}
    (hc : subconst (𝕜 := ℂ) G x 1 * distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 2
        * distMatrix (𝕜 := ℂ) G 3 * subconst (𝕜 := ℂ) G x 1
      = cJ • Y.tildeJ + c0 • subconst (𝕜 := ℂ) G x 1 + c1 • Y.tildeA + c2 • (Y.tildeA * Y.tildeA))
    {w : X → ℂ} {η : ℂ} (hw0 : w ≠ 0)
    (hw1 : subconst (𝕜 := ℂ) G x 1 *ᵥ w = w) (hwJ : Y.tildeJ *ᵥ w = 0)
    (hwA : Y.tildeA *ᵥ w = η • w) :
    quartic_aux5D ((aval G x 1 : ℂ) - cval G x 2) ((valency G x : ℂ) - cval G x 2)
      ((bval G x 2 : ℂ) ^ 2) c0 c1 c2 ≠ 0 := by
  intro hT
  obtain ⟨hc2, hc1, hc0⟩ := quartic_eq_zero_coeffs_aux5D hT
  have hnorm := Q.minus_minus_norm hc hw1 hwJ hwA
  rw [hc2, hc1, hc0] at hnorm
  set u := (subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 3) *ᵥ w
  have hu : 0 ≤ star u ⬝ᵥ u := dotProduct_star_self_nonneg u
  have hw : 0 < star w ⬝ᵥ w := dotProduct_star_self_pos_iff.mpr hw0
  have hb : (0 : ℝ) < (bval G x 2 : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero Q.bval_two_ne_zero
  rw [Complex.le_def] at hu
  rw [Complex.lt_def] at hw
  have hre := congrArg Complex.re hnorm
  simp only [zero_mul, add_zero, Complex.mul_re, Complex.neg_re, Complex.neg_im] at hre
  have hbre : ((bval G x 2 : ℂ) ^ 2).re = (bval G x 2 : ℝ) ^ 2 := by
    norm_cast
  have hbim : ((bval G x 2 : ℂ) ^ 2).im = 0 := by
    norm_cast
  rw [hbre, hbim] at hre
  simp only [Complex.zero_re] at hu
  nlinarith [hu.1, hw.1, mul_pos (pow_pos hb 2) hw.1]

include Q in
/-- **Theorem 35.1** (i) (`dim5`).  Up to isomorphism there are at most four thin irreducible
`T`-modules with endpoint `1`: any family `W₀, …, W_{n-1}` of thin irreducible `T`-modules of
endpoint `1` that are pairwise non-isomorphic (`IsModuleIso`) has `n ≤ 4`.

Proof as in the notes: by Lemma 34.3 (ii) `W_k = Tv_k` for an eigenvector `v_k` of `Ã` with
eigenvalue `η_k`; by Lemma 34.3 (iii) the `η_k` are distinct; thinness of `W_k` at
`E*₂` forces `η_k` to be a root of the quartic `Φ₂ = quartic_aux5D` (Gram determinant of
`E*₂Av_k`, `E*₂A₃v_k`), which is nonzero by Claim 5 (`quartic_ne_zero_of_eigen`; the notes'
proof of Claim 5 and this conclusion were rewritten at notes commit 8638e9c and now match). -/
theorem theorem35_1_i {n : ℕ} (W : Fin n → Submodule ℂ (X → ℂ))
    (hirr : ∀ k, IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra (W k))
    (hthin : ∀ k, ThinModule G x (W k)) (hend : ∀ k, IsEndpoint G x (W k) 1)
    (hdist : ∀ k l, k ≠ l →
      ¬ IsModuleIso (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra (W k) (W l)) :
    n ≤ 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  choose v η hv0 _ _ hv1 hsum hJ hA hW using fun k => lemma34_3_ii (Y := Y) (hirr k) (hend k)
  obtain ⟨cJ, c0, c1, c2, hc⟩ := Q.exists_coeffs_aux5D
  set T := quartic_aux5D ((aval G x 1 : ℂ) - cval G x 2) ((valency G x : ℂ) - cval G x 2)
    ((bval G x 2 : ℂ) ^ 2) c0 c1 c2 with hTdef
  have hT : T ≠ 0 := Q.quartic_ne_zero_of_eigen hc (hv0 ⟨0, hn⟩) (hv1 _) (hJ _) (hA _)
  have hroot : ∀ k, η k ∈ T.roots.toFinset := by
    intro k
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hT, Polynomial.IsRoot, hTdef,
      quartic_eval_aux5D]
    have h := hthin k
    rw [hW k] at h
    exact Q.quartic_eq_zero_of_thin hc (hv0 k) (hv1 k) (hJ k) (hA k) h
  have hinj : Function.Injective η := by
    intro k l hkl
    by_contra hne
    apply hdist k l hne
    rw [hW k, hW l]
    exact (Q.lemma34_3_iii (hv0 k) (hv0 l) (hv1 k) (hv1 l) (hJ k) (hJ l) (hA k) (hA l)).2 hkl
  calc n = (Finset.univ.image η).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    _ ≤ T.roots.toFinset.card := Finset.card_le_card (by
        intro e he
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 he
        exact hroot k)
    _ ≤ T.roots.card := Multiset.toFinset_card_le _
    _ ≤ T.natDegree := Polynomial.card_roots' T
    _ ≤ 4 := quartic_natDegree_aux5D _ _ _ _ _ _

end QPolyData

end Lecture34_3

section Lecture37

variable {X : Type*} [Fintype X] [DecidableEq X]

section Lemma37_2

variable {G : SimpleGraph X}

/-- Entries of the raising matrix: `R(x)_{zv} = 1` iff `z ∼ v`, `∂(x,z) = ∂(x,v) + 1` and
`∂(x,v) < D`. -/
theorem raising_apply_ne_zero {x : X} {D : ℕ} {z v : X}
    (h : raising (𝕜 := ℂ) G x D z v ≠ 0) :
    G.Adj z v ∧ G.dist x z = G.dist x v + 1 ∧ G.dist x v < D := by
  rw [raising, Matrix.sum_apply] at h
  obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [mul_subconst_apply, subconst_mul_apply, adj_apply] at hne
  by_cases h1 : G.dist x z = m + 1
  · by_cases h2 : G.Adj z v
    · by_cases h3 : G.dist x v = m
      · exact ⟨h2, by omega, by rw [Finset.mem_range] at hm; omega⟩
      · simp [h3] at hne
    · simp [h2] at hne
  · simp [h1] at hne

/-- Entries of the raising matrix: `R(x)_{zv} = 1` when `z ∼ v`, `∂(x,z) = ∂(x,v) + 1` and `∂(x,v) < D`. -/
theorem raising_apply_of {x : X} {D : ℕ} {z v : X} (hzv : G.Adj z v)
    (h1 : G.dist x z = G.dist x v + 1) (h2 : G.dist x v < D) :
    raising (𝕜 := ℂ) G x D z v = 1 := by
  rw [raising, Matrix.sum_apply, Finset.sum_eq_single (G.dist x v)]
  · rw [mul_subconst_apply, subconst_mul_apply, adj_apply]
    simp [h1, hzv]
  · intro m _ hm
    rw [mul_subconst_apply]
    simp [Ne.symm hm]
  · intro h
    exact absurd (Finset.mem_range.2 h2) h

/-- If `(Mw)_z ≠ 0` then `M_{zv} ≠ 0` and `w_v ≠ 0` for some `v`. -/
theorem exists_of_mulVec_apply_ne_zero {M : Matrix X X ℂ} {w : X → ℂ} {z : X}
    (h : (M *ᵥ w) z ≠ 0) : ∃ v, M z v ≠ 0 ∧ w v ≠ 0 := by
  rw [Matrix.mulVec, dotProduct] at h
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨v, left_ne_zero_of_mul hv, right_ne_zero_of_mul hv⟩

/-- Distances from a fixed vertex change by at most one along an edge. -/
theorem dist_le_of_adj (hG : G.Connected) (y : X) {z v : X} (hzv : G.Adj z v) :
    G.dist y z ≤ G.dist y v + 1 ∧ G.dist y v ≤ G.dist y z + 1 := by
  have h1 : G.dist z v = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hzv
  have h2 : G.dist v z = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hzv.symm
  exact ⟨by have := hG.dist_triangle (u := y) (v := v) (w := z); omega,
    by have := hG.dist_triangle (u := y) (v := z) (w := v); omega⟩

/-- `R(x)` raises distances from any vertex `y` by at most one: if `w` is supported on
`{∂(y,·) ≤ l}` then `R(x)^m w` is supported on `{∂(y,·) ≤ l + m}`. -/
theorem raising_pow_mulVec_supp_le (hG : G.Connected) (x y : X) (D : ℕ) {l : ℕ}
    {w : X → ℂ} (hw : ∀ v, w v ≠ 0 → G.dist y v ≤ l) (m : ℕ) :
    ∀ z, (raising (𝕜 := ℂ) G x D ^ m *ᵥ w) z ≠ 0 → G.dist y z ≤ l + m := by
  induction m with
  | zero => intro z hz; simpa using hw z (by simpa using hz)
  | succ m ih =>
    intro z hz
    rw [pow_succ', ← Matrix.mulVec_mulVec] at hz
    obtain ⟨v, hRv, hv⟩ := exists_of_mulVec_apply_ne_zero hz
    have := (dist_le_of_adj hG y (raising_apply_ne_zero hRv).1).1
    have := ih v hv
    omega

/-- `R(x)_{zv} = 0` unless `z ∼ v`. -/
theorem raising_apply_eq_zero_of_not_adj {x : X} {D : ℕ} {z v : X} (h : ¬ G.Adj z v) :
    raising (𝕜 := ℂ) G x D z v = 0 := by
  by_contra hne
  exact h (raising_apply_ne_zero hne).1

/-- **The comparison of `R(x)` and `R(y)`** (the step `E*_{i,i+1}R^{i-1}δ⁺₁₂ = R(y)^{i-1}δ⁺₁₂`
in the proof of Lemma 37.2).  Let `x ∼ y` and let `w` be supported on
`{z | ∂(x,z) = a, ∂(y,z) = a+1}`.  Then `R(y)^m w` is supported on
`{∂(x,·) = a+m, ∂(y,·) = a+1+m}` and agrees with `R(x)^m w` on `{∂(y,·) = a+1+m}`. -/
theorem raising_pow_mulVec_eq_raising_y (hG : G.Connected) {x y : X} (hxy : G.Adj x y)
    {D : ℕ} (hDall : ∀ a b : X, G.dist a b ≤ D) {a : ℕ} {w : X → ℂ}
    (hw : ∀ v, w v ≠ 0 → G.dist x v = a ∧ G.dist y v = a + 1) (m : ℕ) :
    (∀ z, (raising (𝕜 := ℂ) G y D ^ m *ᵥ w) z ≠ 0 →
        G.dist x z = a + m ∧ G.dist y z = a + 1 + m) ∧
      ∀ z, G.dist y z = a + 1 + m →
        (raising (𝕜 := ℂ) G x D ^ m *ᵥ w) z = (raising (𝕜 := ℂ) G y D ^ m *ᵥ w) z := by
  have hxy1 : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hxy
  have hyx1 : G.dist y x = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hxy.symm
  have hxle : ∀ z, G.dist y z ≤ G.dist x z + 1 := fun z => by
    have := hG.dist_triangle (u := y) (v := x) (w := z); omega
  induction m with
  | zero =>
    refine ⟨fun z hz => ?_, fun z _ => by rw [pow_zero, pow_zero]⟩
    rw [pow_zero, Matrix.one_mulVec] at hz
    have := hw z hz
    omega
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hsupx' : ∀ z, (raising (𝕜 := ℂ) G x D ^ m *ᵥ w) z ≠ 0 → G.dist y z ≤ a + 1 + m :=
      raising_pow_mulVec_supp_le hG x y D (fun v hv => (hw v hv).2.le) m
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rw [pow_succ', ← Matrix.mulVec_mulVec] at hz
      obtain ⟨v, hRv, hv⟩ := exists_of_mulVec_apply_ne_zero hz
      obtain ⟨hadj, hd, -⟩ := raising_apply_ne_zero hRv
      obtain ⟨hv1, hv2⟩ := ih1 v hv
      have := (dist_le_of_adj hG x hadj).1
      have := hxle z
      omega
    · rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hadj : G.Adj z v
      · have hyv := dist_le_of_adj hG y hadj
        have hfv : (raising (𝕜 := ℂ) G x D ^ m *ᵥ w) v = (raising (𝕜 := ℂ) G y D ^ m *ᵥ w) v := by
          by_cases hv : G.dist y v = a + 1 + m
          · exact ih2 v hv
          · have h1 : (raising (𝕜 := ℂ) G x D ^ m *ᵥ w) v = 0 := by
              by_contra h; have := hsupx' v h; omega
            have h2 : (raising (𝕜 := ℂ) G y D ^ m *ᵥ w) v = 0 := by
              by_contra h; have := (ih1 v h).2; omega
            rw [h1, h2]
        simp only [Matrix.mulVec, dotProduct] at hfv
        rw [hfv]
        by_cases hf : (∑ x_1, (raising (𝕜 := ℂ) G y D ^ m) v x_1 * w x_1) = 0
        · rw [hf, mul_zero, mul_zero]
        · obtain ⟨hv1, hv2⟩ := ih1 v (by simpa [Matrix.mulVec, dotProduct] using hf)
          have hxz := (dist_le_of_adj hG x hadj).1
          have := hxle z
          have hDz := hDall y z
          rw [raising_apply_of hadj (by omega) (by omega),
            raising_apply_of hadj (by omega) (by omega)]
      · rw [raising_apply_eq_zero_of_not_adj hadj, raising_apply_eq_zero_of_not_adj hadj,
          zero_mul, zero_mul]

/-- `(R⁻¹)^m E*_{j+m} = E*_j (R⁻¹)^m` (iterate of Lemma 31.1 (ii)). -/
theorem raisingInv_pow_mul_subconst {x : X} {D : ℕ} (hD : ∀ y, G.dist x y ≤ D) (j m : ℕ) :
    raisingInv G x D ^ m * subconst (𝕜 := ℂ) G x (j + m)
      = subconst (𝕜 := ℂ) G x j * raisingInv G x D ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_assoc, show j + (m + 1) = (j + m) + 1 by omega,
      raisingInv_mul_subconst_succ hD, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

/-- The HS memo in the proof of Lemma 37.2: for `Γ` thin with respect to `x`, `M ∈ T` and
`m < j`, `R^m (R⁻¹)^m E*_jME*₁ = E*_jME*₁`. -/
theorem raising_pow_mul_raisingInv_pow_sandwich {x : X} {D : ℕ}
    (hD : ∀ y, G.dist x y ≤ D)
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {M : Matrix X X ℂ} (hM : M ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra) :
    ∀ {j m : ℕ}, m < j →
      raising (𝕜 := ℂ) G x D ^ m * raisingInv G x D ^ m *
          (subconst (𝕜 := ℂ) G x j * M * subconst (𝕜 := ℂ) G x 1)
        = subconst (𝕜 := ℂ) G x j * M * subconst (𝕜 := ℂ) G x 1 := by
  intro j m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hRm : raisingInv G x D ^ m * (subconst (𝕜 := ℂ) G x j * M * subconst (𝕜 := ℂ) G x 1)
        = subconst (𝕜 := ℂ) G x (j - m) * (raisingInv G x D ^ m * M)
          * subconst (𝕜 := ℂ) G x 1 := by
      have h := raisingInv_pow_mul_subconst (G := G) hD (j - m) m
      rw [show j - m + m = j by omega] at h
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc _ (raisingInv G x D ^ m)]
    have hT : raisingInv G x D ^ m * M ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
      mul_mem (pow_mem raisingInv_mem m) hM
    have hstep := raising_mul_raisingInv_sandwich hD hthin (i := j - m) (k := 1) (by omega) hT
    calc raising (𝕜 := ℂ) G x D ^ (m + 1) * raisingInv G x D ^ (m + 1) *
          (subconst (𝕜 := ℂ) G x j * M * subconst (𝕜 := ℂ) G x 1)
        = raising (𝕜 := ℂ) G x D ^ m * (raising (𝕜 := ℂ) G x D * raisingInv G x D *
            (raisingInv G x D ^ m * (subconst (𝕜 := ℂ) G x j * M * subconst (𝕜 := ℂ) G x 1))) := by
          rw [pow_succ, pow_succ']; simp only [Matrix.mul_assoc]
      _ = raising (𝕜 := ℂ) G x D ^ m * raisingInv G x D ^ m *
            (subconst (𝕜 := ℂ) G x j * M * subconst (𝕜 := ℂ) G x 1) := by
          rw [hRm, hstep, ← hRm, Matrix.mul_assoc (raising (𝕜 := ℂ) G x D ^ m)]
      _ = _ := ih (by omega)

/-- Lemma 32.1 (ii) at the base vertex `y`, iterated: for `Γ` thin with respect to `y`,
`R(y)^m` is injective on `E*₂(y)V` when `m + 4 ≤ D`. -/
theorem eq_zero_of_raising_pow_mulVec_eq_zero {y : X} {D : ℕ} (hG : G.Connected)
    (hdr : IsDistanceRegular G) (hbi : IntersectionNumbersIndependent G)
    (hDall : ∀ a b : X, G.dist a b ≤ D) (hDex : ∃ a b : X, G.dist a b = D)
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G y).toSubalgebra W → ThinModule G y W)
    {p : X → ℂ} (hp : subconst (𝕜 := ℂ) G y 2 *ᵥ p = p) :
    ∀ {m : ℕ}, m + 4 ≤ D → raising (𝕜 := ℂ) G y D ^ m *ᵥ p = 0 → p = 0 := by
  intro m hm h0
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    apply ih (by omega)
    have h := raisingInv_raising_pow hG hdr hbi (by omega) hDall hDex hthin (t := 2)
      (i := m + 1) (by omega) (by omega) hp
    rw [h0, Matrix.mulVec_zero, Nat.add_sub_cancel] at h
    exact h.symm

variable (G) in
/-- The matrix `Δ = (R⁻¹)^{i-1}E*_iA_iE*₁` of Lemma 37.2 (with the `R⁻¹` of Lemma 31.1). -/
def deltaMat37 (x : X) (D i : ℕ) : Matrix X X ℂ :=
  raisingInv G x D ^ (i - 1) *
    (subconst (𝕜 := ℂ) G x i * distMatrix (𝕜 := ℂ) G i * subconst (𝕜 := ℂ) G x 1)

/-- `Δ = E*₁((R⁻¹)^{i-1}A_i)E*₁` for `i ≥ 1`. -/
theorem deltaMat37_eq_sandwich {x : X} {D i : ℕ} (hD : ∀ y, G.dist x y ≤ D) (hi : 1 ≤ i) :
    deltaMat37 G x D i = subconst (𝕜 := ℂ) G x 1 *
      (raisingInv G x D ^ (i - 1) * distMatrix (𝕜 := ℂ) G i) * subconst (𝕜 := ℂ) G x 1 := by
  have h := raisingInv_pow_mul_subconst (G := G) hD 1 (i - 1)
  rw [show 1 + (i - 1) = i by omega] at h
  rw [deltaMat37, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h]
  simp only [Matrix.mul_assoc]

/-- `Δ = (R⁻¹)^0E*₁AE*₁ = Ã` for `i = 1`. -/
theorem deltaMat37_one {x : X} {D : ℕ} (Y : DRGData G x D) : deltaMat37 G x D 1 = Y.tildeA := by
  rw [deltaMat37, DRGData.tildeA, distMatrix_one, Nat.sub_self, pow_zero, Matrix.one_mul]

namespace QPolyData

variable {x : X} {D : ℕ} {Y : DRGData G x D} (Q : QPolyData Y)

include Q in
/-- The heart of Lemma 37.2: `Δ_{zy} = 0` when `∂(x,y) = ∂(x,z) = 1` and `∂(y,z) = 2`. -/
theorem deltaMat37_apply_eq_zero
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {i : ℕ} (hi : 1 ≤ i) (hiD : i + 3 ≤ D) {y z : X} (hy : G.dist x y = 1)
    (hz : G.dist x z = 1) (hyz : G.dist y z = 2) :
    deltaMat37 G x D i z y = 0 := by
  have hG := Y.connected
  have hD : ∀ w, G.dist x w ≤ D := Y.diam
  have hxy : G.Adj x y := SimpleGraph.dist_eq_one_iff_adj.1 hy
  set u : X → ℂ := deltaMat37 G x D i *ᵥ Pi.single y 1 with hu
  have hu_apply : ∀ v, u v = deltaMat37 G x D i v y := fun v => by
    simp [hu, Matrix.mulVec_single]
  -- support of `u` in `S₁(x)`
  have hsupp_u : ∀ v, u v ≠ 0 → G.dist x v = 1 := by
    intro v hv
    rw [hu_apply, deltaMat37_eq_sandwich hD hi, mul_subconst_apply, subconst_mul_apply] at hv
    by_contra h
    simp [h] at hv
  set p : X → ℂ := subconst (𝕜 := ℂ) G y 2 *ᵥ u with hp
  set u₀ : X → ℂ := u - p with hu₀
  have hp_apply : ∀ v, p v = if G.dist y v = 2 then u v else 0 := fun v => by
    rw [hp, subconst_mulVec_apply_aux5E]
  have hdxy : ∀ v, G.dist y v ≤ G.dist x v + 1 := fun v => by
    have := hG.dist_triangle (u := y) (v := x) (w := v)
    have hyx : G.dist y x = 1 := by rw [SimpleGraph.dist_comm]; exact hy
    omega
  have hsupp_u₀ : ∀ v, u₀ v ≠ 0 → G.dist y v ≤ 1 := by
    intro v hv
    rw [hu₀, Pi.sub_apply, hp_apply] at hv
    by_cases h2 : G.dist y v = 2
    · simp [h2] at hv
    · rw [if_neg h2, sub_zero] at hv
      have := hsupp_u v hv
      have := hdxy v
      omega
  have hsupp_p : ∀ v, p v ≠ 0 → G.dist x v = 1 ∧ G.dist y v = 1 + 1 := by
    intro v hv
    rw [hp_apply] at hv
    by_cases h2 : G.dist y v = 2
    · rw [if_pos h2] at hv
      exact ⟨hsupp_u v hv, h2⟩
    · simp [h2] at hv
  -- `R^{i-1}u = E*_iA_iE*₁ŷ`
  have hRu : raising (𝕜 := ℂ) G x D ^ (i - 1) *ᵥ u
      = (subconst (𝕜 := ℂ) G x i * distMatrix (𝕜 := ℂ) G i * subconst (𝕜 := ℂ) G x 1)
          *ᵥ Pi.single y 1 := by
    rw [hu, Matrix.mulVec_mulVec, deltaMat37, ← Matrix.mul_assoc,
      raising_pow_mul_raisingInv_pow_sandwich hD (hthin x) (Q.distMatrix_mem_T i)
        (by omega : i - 1 < i)]
  have hF4 := raising_pow_mulVec_eq_raising_y hG hxy Y.diamAll hsupp_p (i - 1)
  have hRy : raising (𝕜 := ℂ) G y D ^ (i - 1) *ᵥ p = 0 := by
    funext w
    rw [Pi.zero_apply]
    by_contra hne
    have hw := (hF4.1 w hne).2
    have h1 := hF4.2 w hw
    have h0 : (raising (𝕜 := ℂ) G x D ^ (i - 1) *ᵥ u) w = 0 := by
      have hwy : ¬ G.dist w y = i := by rw [SimpleGraph.dist_comm]; omega
      rw [hRu]
      simp [Matrix.mulVec_single, mul_subconst_apply, subconst_mul_apply, distMatrix_apply, hwy]
    have hu₀w : (raising (𝕜 := ℂ) G x D ^ (i - 1) *ᵥ u₀) w = 0 := by
      by_contra h
      have := raising_pow_mulVec_supp_le hG x y D hsupp_u₀ (i - 1) w h
      omega
    have hsplit : u = u₀ + p := by rw [hu₀, sub_add_cancel]
    rw [hsplit, Matrix.mulVec_add, Pi.add_apply, hu₀w, zero_add, h1] at h0
    exact hne h0
  have hp2 : subconst (𝕜 := ℂ) G y 2 *ᵥ p = p := by
    rw [hp, Matrix.mulVec_mulVec, subconst_mul_self]
  have hp0 := eq_zero_of_raising_pow_mulVec_eq_zero hG Y.drg Q.hbi Y.diamAll Y.diamExact
    (hthin y) hp2 (m := i - 1) (by omega) hRy
  have := congrFun hp0 z
  rw [hp_apply, if_pos hyz, hu_apply, Pi.zero_apply] at this
  exact this

include Q in
/-- **Lemma 37.2** (`generalized-adjacecy-matrix`), with Definition 37.1 relativized to the first
subconstituent as `DRGData.IsGenAdjFirstSubconst'` (the notes' definition for `Γ₁`,
`QPolyData.isGenAdjFirstSubconst'_iff`).  Let `Γ` be
`Q`-polynomial and thin (with respect to every vertex), of diameter `D ≥ 4`, and
`1 ≤ i ≤ D - 3`.  Then `Δ = (R⁻¹)^{i-1}E*_iA_iE*₁` (`deltaMat37`, with the unique `R⁻¹` of
Lemma 31.1) is a generalized adjacency matrix of the first subconstituent `Γ₁`:
its support lies on the diagonal and the edges of `Γ₁`, and `Δ ∈ E*₁TE*₁ =
Span(J̃, E*₁, Ã, Ã², …)` (the notes' membership argument via Lemma 34.3 (iv)).

This is the notes' statement since notes commit 8638e9c, where Definition 37.1 allows
`B = O`.  (The earlier requirement `B ≠ O` failed for `i = 1` when `a₁ = 0`, since then
`Δ = Ã = O`: `lemma37_2_with_nonzero_false`.)  The `Q`-polynomial hypothesis is the
standing assumption of the paragraph preceding the lemma in the notes (it is used only for
the membership); the bound `D ≥ 4` is implied by `1 ≤ i ≤ D - 3`.  Thinness is used at `x`
(the HS memo, `raising_pow_mul_raisingInv_pow_sandwich`) and at the neighbour `y`
(injectivity of `R(y)^{i-1}` on `E*₂(y)V`, Lemma 32.1 (ii) at `y`). -/
theorem lemma37_2
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {i : ℕ} (hi : 1 ≤ i) (hiD : i + 3 ≤ D) :
    Y.IsGenAdjFirstSubconst' (deltaMat37 G x D i) := by
  have hD : ∀ w, G.dist x w ≤ D := Y.diam
  have hsupp : ∀ u v, deltaMat37 G x D i u v ≠ 0 → G.dist x u = 1 ∧ G.dist x v = 1 := by
    intro u v h
    rw [deltaMat37_eq_sandwich hD hi, mul_subconst_apply, subconst_mul_apply] at h
    by_cases hu : G.dist x u = 1
    · by_cases hv : G.dist x v = 1
      · exact ⟨hu, hv⟩
      · simp [hv] at h
    · simp [hu] at h
  refine ⟨fun u v h => ?_, hsupp, ?_⟩
  · obtain ⟨hu, hv⟩ := hsupp u v h
    have htri := Y.connected.dist_triangle (u := v) (v := x) (w := u)
    rw [SimpleGraph.dist_comm (u := v) (v := x)] at htri
    rcases Nat.lt_or_ge (G.dist v u) 3 with hlt | hge
    · interval_cases hd : G.dist v u
      · exact Or.inl ((Y.connected.dist_eq_zero_iff).1 hd).symm
      · exact Or.inr (SimpleGraph.dist_eq_one_iff_adj.1
          (by rw [SimpleGraph.dist_comm]; exact hd))
      · exact absurd (Q.deltaMat37_apply_eq_zero hthin hi hiD hv hu hd) h
    · omega
  · rw [deltaMat37_eq_sandwich hD hi]
    exact Q.sandwich_mem_firstSubconstSpan
      (mul_mem (pow_mem raisingInv_mem _) (Q.distMatrix_mem_T i))

/-- **Why Definition 37.1 now allows `B = O`** (notes commit 8638e9c): requiring `B ≠ O`
would make Lemma 37.2 false.  For `i = 1`, `Δ = (R⁻¹)^0E*₁A₁E*₁ = Ã`, which is `O` when
`a₁ = 0`; so `Δ` is not a *nonzero* generalized adjacency matrix of `Γ₁`.  The `5`-cube is thin,
`Q`-polynomial, of diameter `5 ≥ 4`, with `a₁ = 0` (`HammingQPoly.hammingQPolyData`).  Same
phenomenon as `DRGData.lemma39_3_with_nonzero_false`.  This does not refute the current notes:
their Lemma 37.2 is `lemma37_2`. -/
theorem lemma37_2_with_nonzero_false (h : aval G x 1 = 0) :
    deltaMat37 G x D 1 = 0 ∧
      ¬ (Y.IsGenAdjFirstSubconst' (deltaMat37 G x D 1) ∧ deltaMat37 G x D 1 ≠ 0) := by
  have h0 : deltaMat37 G x D 1 = 0 := by
    rw [deltaMat37_one Y, Y.tildeA_eq_zero_of_aval_one_eq_zero h]
  exact ⟨h0, fun hgen => hgen.2 h0⟩

end QPolyData

end Lemma37_2

end Lecture37

end Terwilliger
