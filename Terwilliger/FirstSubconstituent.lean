/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.QPolynomial

/-!
# Lecture 33: the algebra `E*₁TE*₁`

For a `Q`-polynomial distance-regular graph (`QPolyData`) this file proves Lemma 33.4:
`E*₁T` is the right ideal
`E*₁JM* + ∑ₙ QₙM + ∑ₙ QₙE₁M*`, `Qₙ = E*₁(E₁E*₁)ⁿ` (part (i), in the form needed),
and `E*₁TE*₁ = Span(J̃, E*₁, Ã, Ã², …)` (part (iii)), with its consequences (iv).

The notes write the first summand as `E*₁E₀M*`; here `|X|E₀ = J` is used directly.
-/

set_option linter.unusedSectionVars false

open scoped Classical
open Matrix
open scoped Pointwise

noncomputable section

namespace Terwilliger

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} {x : X} {D : ℕ}

/-- `{m | n * m ∈ R}` as a submodule. -/
def mulLeftSub (R : Submodule ℂ (Matrix X X ℂ)) (n : Matrix X X ℂ) :
    Submodule ℂ (Matrix X X ℂ) where
  carrier := {m | n * m ∈ R}
  zero_mem' := by
    show n * (0 : Matrix X X ℂ) ∈ R
    rw [Matrix.mul_zero]
    exact Submodule.zero_mem R
  add_mem' := by
    intro a b ha hb
    show n * (a + b) ∈ R
    rw [Matrix.mul_add]
    exact Submodule.add_mem _ ha hb
  smul_mem' := by
    intro c a ha
    show n * (c • a) ∈ R
    rw [Matrix.mul_smul]
    exact Submodule.smul_mem _ _ ha

theorem mem_mulLeftSub {R : Submodule ℂ (Matrix X X ℂ)} {n m : Matrix X X ℂ} :
    m ∈ mulLeftSub R n ↔ n * m ∈ R := Iff.rfl


/-! ### Entry computations that do not involve `E₁` -/

theorem sphereConst_eq_of_const {G : SimpleGraph X} {x z : X} {k : ℕ} {f : X → ℕ}
    (hf : ∀ y y', G.dist x y = k → G.dist x y' = k → f y = f y') (hz : G.dist x z = k) :
    sphereConst G x k f = f z := by
  have hex : ∃ y, G.dist x y = k := ⟨z, hz⟩
  unfold sphereConst
  rw [dite_eq_left hex]
  exact hf _ _ (Classical.choose_spec hex) hz

/-- `J E*_0 J = J`. -/
theorem allOnes_mul_subconst_zero_mul_allOnes (hG : G.Connected) :
    (allOnes : Matrix X X ℂ) * subconst (𝕜 := ℂ) G x 0 * allOnes = allOnes := by
  rw [subconst_zero_eq_diagonal_single hG x]
  ext u v
  rw [Matrix.mul_apply]
  simp only [mul_diagonal_apply, allOnes_apply, one_mul, mul_one]
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb
    rw [Pi.single_apply, ite_eq_right hb]
  · intro h; exact absurd (Finset.mem_univ x) h

/-- `E*_1 J E*_0 = A E*_0`. -/
theorem subconst_one_mul_allOnes_mul_subconst_zero (hG : G.Connected) :
    subconst (𝕜 := ℂ) G x 1 * allOnes * subconst (𝕜 := ℂ) G x 0
      = adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 0 := by
  ext u v
  rw [subconst_mul_mul_subconst_apply2, mul_subconst_apply, allOnes_apply, mul_one, adj_apply]
  by_cases hv : G.dist x v = 0
  · have hvx : v = x := by
      rcases (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable).mp hv with hh | hh
      · exact hh.symm
      · exact absurd (hG x v) hh
    subst hvx
    rw [ite_eq_left hv, mul_one, mul_one]
    by_cases hu : G.dist v u = 1
    · rw [ite_eq_left hu, ite_eq_left (G.adj_symm (SimpleGraph.dist_eq_one_iff_adj.mp hu))]
    · rw [ite_eq_right hu, ite_eq_right]
      intro hadj
      exact hu (SimpleGraph.dist_eq_one_iff_adj.mpr (G.adj_symm hadj))
  · rw [ite_eq_right hv, mul_zero, mul_zero]

/-- `J E*_h A ∈ J M*`: the column sums of `E*_h A` are constant on each subconstituent. -/
theorem allOnes_mul_subconst_mul_adj (hdr : IsDistanceRegularAt G x)
    (hDx : ∀ y, G.dist x y ≤ D) (h : ℕ) :
    (allOnes : Matrix X X ℂ) * subconst (𝕜 := ℂ) G x h * adj (𝕜 := ℂ) G
      = allOnes * ∑ k ∈ Finset.range (D + 1),
          ((sphereConst G x k (fun y => anum G x y h) : ℕ) : ℂ) • subconst (𝕜 := ℂ) G x k := by
  ext u v
  have hL : ((allOnes : Matrix X X ℂ) * subconst (𝕜 := ℂ) G x h * adj (𝕜 := ℂ) G) u v
      = ((anum G x v h : ℕ) : ℂ) := by
    rw [Matrix.mul_apply]
    simp only [mul_subconst_apply, allOnes_apply, one_mul, adj_apply]
    rw [anum, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h1 : G.dist x w = h <;> by_cases h2 : G.Adj v w <;>
      simp [h1, h2, G.adj_comm]
  have hR : ((allOnes : Matrix X X ℂ) * ∑ k ∈ Finset.range (D + 1),
        ((sphereConst G x k (fun y => anum G x y h) : ℕ) : ℂ) • subconst (𝕜 := ℂ) G x k) u v
      = ((anum G x v h : ℕ) : ℂ) := by
    rw [Matrix.mul_sum, Matrix.sum_apply]
    simp only [Matrix.mul_smul, Matrix.smul_apply, mul_subconst_apply, allOnes_apply, one_mul,
      smul_eq_mul]
    rw [Finset.sum_eq_single (G.dist x v)]
    · rw [ite_eq_left rfl, mul_one]
      congr 1
      exact sphereConst_eq_of_const (fun y y' hy hy' => (hdr _ y y' hy hy').2.1 h) rfl
    · intro b _ hb
      rw [ite_eq_right (Ne.symm hb), mul_zero]
    · intro hn
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hDx v))) hn
  rw [hL, hR]

namespace DRGData

variable {Y : DRGData G x D}

theorem Fe_mul_Fe : Y.Fe * Y.Fe = Y.Fe := subconst_mul_self (𝕜 := ℂ) G x 1

/-- The entries of `|X|E₁`: `(∑ θ*_h A_h)(u,v) = θ*_{∂(u,v)}`. -/
theorem E1m_apply (u v : X) : Y.E1m u v = Y.thetaNat (G.dist u v) := by
  rw [E1m, Matrix.sum_apply]
  simp only [Matrix.smul_apply, distMatrix_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range (D + 1)) (G.dist u v) Y.thetaNat]
  rw [ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le (Y.diamAll u v)))]

end DRGData

namespace QPolyData

variable {Y : DRGData G x D} (Q : QPolyData Y)

include Q in
theorem card_ne_zero : (Fintype.card X : ℂ) ≠ 0 := by
  have : Nonempty X := ⟨x⟩
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem E_one_eq : Q.E 1 = (Fintype.card X : ℂ)⁻¹ • Y.E1m := by
  rw [← Q.E_one, smul_smul, inv_mul_cancel₀ Q.card_ne_zero, one_smul]

theorem E_one_apply (u v : X) :
    Q.E 1 u v = Y.thetaNat (G.dist u v) / (Fintype.card X : ℂ) := by
  rw [Q.E_one_eq, Matrix.smul_apply, DRGData.E1m_apply, smul_eq_mul, div_eq_inv_mul]

/-- `E*_1 E_1 E*_0 = (θ*_1/|X|) E*_1 J E*_0`. -/
theorem Fe_E1_subconst_zero :
    Y.Fe * Q.E 1 * subconst (𝕜 := ℂ) G x 0
      = (Y.thetaNat 1 / (Fintype.card X : ℂ)) • (Y.Fe * allOnes * subconst (𝕜 := ℂ) G x 0) := by
  ext u v
  simp only [DRGData.Fe, Matrix.smul_apply, subconst_mul_mul_subconst_apply2, allOnes_apply,
    mul_one, smul_eq_mul, Q.E_one_apply]
  by_cases hv : G.dist x v = 0
  · have hvx : v = x := by
      rcases (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable).mp hv with hh | hh
      · exact hh.symm
      · exact absurd (Y.connected x v) hh
    subst hvx
    by_cases hu : G.dist v u = 1
    · rw [ite_eq_left hu, ite_eq_left hv, SimpleGraph.dist_comm, hu]; ring
    · rw [ite_eq_right hu]; ring
  · rw [ite_eq_right hv]; ring

/-! ### The matrices `Qₙ = E*₁(E₁E*₁)ⁿ` -/

/-- `Qₙ = E*₁(E₁E*₁)ⁿ`; in the notes `Qₙ = (E*₁E₁E*₁)ⁿ` for `n ≥ 1`. -/
def Qn (n : ℕ) : Matrix X X ℂ := Y.Fe * (Q.E 1 * Y.Fe) ^ n

theorem Qn_zero : Q.Qn 0 = Y.Fe := by rw [Qn, pow_zero, mul_one]

theorem Qn_succ (n : ℕ) : Q.Qn (n + 1) = Q.Qn n * Q.E 1 * Y.Fe := by
  rw [Qn, Qn, pow_succ]
  simp only [mul_assoc]

theorem Qn_mul_Fe (n : ℕ) : Q.Qn n * Y.Fe = Q.Qn n := by
  cases n with
  | zero => rw [Qn_zero, DRGData.Fe_mul_Fe]
  | succ n => rw [Qn_succ, mul_assoc, DRGData.Fe_mul_Fe]

theorem Fe_mul_Qn (n : ℕ) : Y.Fe * Q.Qn n = Q.Qn n := by
  rw [Qn, ← mul_assoc, DRGData.Fe_mul_Fe]

theorem Fe_E1_Fe_mem_Sab : Y.Fe * Q.E 1 * Y.Fe ∈ DRGData.Sab Y := by
  have h2 := DRGData.Fe_mul_E1m_mul_estar_mul_Fe (Y := Y) Y.connected Y.diamAll 1
  have h3 : Y.Fe * Y.E1m * subconst (𝕜 := ℂ) G x 1 * Y.Fe = Y.Fe * Y.E1m * Y.Fe := by
    show Y.Fe * Y.E1m * Y.Fe * Y.Fe = _
    rw [mul_assoc _ Y.Fe Y.Fe, DRGData.Fe_mul_Fe]
  rw [h3] at h2
  rw [Q.E_one_eq, Matrix.mul_smul, Matrix.smul_mul]
  exact subalgebra_smul_mem _ _ h2

theorem Fe_mem_Sab : Y.Fe ∈ DRGData.Sab Y :=
  Algebra.subset_adjoin (by simp [DRGData.Fe])

theorem Qn_mem_Sab (n : ℕ) : Q.Qn n ∈ DRGData.Sab Y := by
  induction n with
  | zero => rw [Qn_zero]; exact Fe_mem_Sab
  | succ n ih =>
    have h : Q.Qn (n + 1) = Q.Qn n * (Y.Fe * Q.E 1 * Y.Fe) := by
      rw [Qn_succ, ← mul_assoc, ← mul_assoc, Qn_mul_Fe]
    rw [h]
    exact mul_mem ih Q.Fe_E1_Fe_mem_Sab

/-- The scalar by which `E*₁E₁E*₁` acts on `E*₁J E*₀`. -/
def qc : ℂ := Q.theta 1 * (Y.thetaNat 1 / (Fintype.card X : ℂ))

theorem Qn_allOnes_subconst_zero (n : ℕ) :
    Q.Qn n * allOnes * subconst (𝕜 := ℂ) G x 0
      = Q.qc ^ n • (Y.Fe * allOnes * subconst (𝕜 := ℂ) G x 0) := by
  induction n with
  | zero => rw [Qn_zero, pow_zero, one_smul]
  | succ n ih =>
    have hFJ : Y.Fe * allOnes * subconst (𝕜 := ℂ) G x 0
        = adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 0 :=
      subconst_one_mul_allOnes_mul_subconst_zero Y.connected
    calc Q.Qn (n + 1) * allOnes * subconst (𝕜 := ℂ) G x 0
        = Q.Qn n * Q.E 1 * (Y.Fe * allOnes * subconst (𝕜 := ℂ) G x 0) := by
          rw [Qn_succ]; simp only [mul_assoc]
      _ = Q.Qn n * (Q.E 1 * adj (𝕜 := ℂ) G) * subconst (𝕜 := ℂ) G x 0 := by
          rw [hFJ]; simp only [mul_assoc]
      _ = Q.theta 1 • (Q.Qn n * Y.Fe * (Q.E 1 * subconst (𝕜 := ℂ) G x 0)) := by
          rw [Q.E_mul_adj, Q.Qn_mul_Fe, Matrix.mul_smul, Matrix.smul_mul]
          simp only [mul_assoc]
      _ = Q.theta 1 • (Q.Qn n * (Y.Fe * Q.E 1 * subconst (𝕜 := ℂ) G x 0)) := by
          simp only [mul_assoc]
      _ = Q.theta 1 • ((Y.thetaNat 1 / (Fintype.card X : ℂ)) •
            (Q.Qn n * allOnes * subconst (𝕜 := ℂ) G x 0)) := by
          rw [Q.Fe_E1_subconst_zero, Matrix.mul_smul]
          congr 2
          rw [← Q.Qn_mul_Fe n]
          simp only [mul_assoc]
          rw [← mul_assoc Y.Fe Y.Fe, DRGData.Fe_mul_Fe]
      _ = Q.qc ^ (n + 1) • (Y.Fe * allOnes * subconst (𝕜 := ℂ) G x 0) := by
          rw [ih, smul_smul, smul_smul, qc, pow_succ]
          congr 1
          ring

theorem Qn_allOnes (n : ℕ) : Q.Qn n * allOnes = Q.qc ^ n • (Y.Fe * allOnes) := by
  have hJ := allOnes_mul_subconst_zero_mul_allOnes (G := G) (x := x) Y.connected
  calc Q.Qn n * allOnes = Q.Qn n * allOnes * subconst (𝕜 := ℂ) G x 0 * allOnes := by
        rw [mul_assoc (Q.Qn n * allOnes), mul_assoc (Q.Qn n), ← mul_assoc allOnes, hJ]
    _ = Q.qc ^ n • (Y.Fe * allOnes) := by
        rw [Q.Qn_allOnes_subconst_zero, Matrix.smul_mul, mul_assoc (Y.Fe * allOnes),
          mul_assoc Y.Fe, ← mul_assoc allOnes, hJ]

theorem Qn_E1_subconst_zero (n : ℕ) :
    Q.Qn n * Q.E 1 * subconst (𝕜 := ℂ) G x 0
      = ((Y.thetaNat 1 / (Fintype.card X : ℂ)) * Q.qc ^ n) •
          (Y.Fe * allOnes * subconst (𝕜 := ℂ) G x 0) := by
  calc Q.Qn n * Q.E 1 * subconst (𝕜 := ℂ) G x 0
      = Q.Qn n * (Y.Fe * Q.E 1 * subconst (𝕜 := ℂ) G x 0) := by
        conv_lhs => rw [← Q.Qn_mul_Fe n]
        simp only [mul_assoc]
    _ = (Y.thetaNat 1 / (Fintype.card X : ℂ)) • (Q.Qn n * allOnes * subconst (𝕜 := ℂ) G x 0) := by
        rw [Q.Fe_E1_subconst_zero, Matrix.mul_smul]
        congr 1
        conv_rhs => rw [← Q.Qn_mul_Fe n]
        simp only [mul_assoc]
    _ = _ := by rw [Q.Qn_allOnes_subconst_zero, smul_smul]

/-! ### The right ideal of Lemma 33.4 (i) -/

/-- `E*₁JM*` (the notes' `E*₁E₀M*`). -/
def R1 : Submodule ℂ (Matrix X X ℂ) := leftMulSpan (Y.Fe * allOnes) (NbSub G x)

/-- `QₙM`. -/
def R2 (n : ℕ) : Submodule ℂ (Matrix X X ℂ) := leftMulSpan (Q.Qn n) (MbSub G)

/-- `QₙE₁M*`. -/
def R3 (n : ℕ) : Submodule ℂ (Matrix X X ℂ) := leftMulSpan (Q.Qn n * Q.E 1) (NbSub G x)

/-- The right-hand side of Lemma 33.4 (i): `E*₁JM* + ∑ₙ QₙM + ∑ₙ QₙE₁M*`. -/
def Rbig : Submodule ℂ (Matrix X X ℂ) :=
  R1 (Y := Y) ⊔ (⨆ n, Q.R2 n) ⊔ (⨆ n, Q.R3 n)

theorem R1_le : R1 (Y := Y) ≤ Q.Rbig := le_trans le_sup_left le_sup_left

theorem R2_le (n : ℕ) : Q.R2 n ≤ Q.Rbig :=
  le_trans (le_iSup (fun n => Q.R2 n) n) (le_trans le_sup_right le_sup_left)

theorem R3_le (n : ℕ) : Q.R3 n ≤ Q.Rbig :=
  le_trans (le_iSup (fun n => Q.R3 n) n) le_sup_right

/-- `R1` is closed under right multiplication by `A`. -/
theorem R1_mul_adj : ∀ r ∈ R1 (Y := Y), r * adj (𝕜 := ℂ) G ∈ R1 (Y := Y) := by
  have hspannb : NbSub G x = Submodule.span ℂ (Set.range (subconst (𝕜 := ℂ) G x)) :=
    NbSub_eq_span (G := G) (x := x) (D := D) Y.diam
  have hgen : ∀ b ∈ NbSub G x, Y.Fe * allOnes * b * adj (𝕜 := ℂ) G ∈ R1 (Y := Y) := by
    intro b hb
    rw [hspannb] at hb
    induction hb using Submodule.span_induction with
    | mem z hz =>
        obtain ⟨h, rfl⟩ := hz
        have h1 := allOnes_mul_subconst_mul_adj (G := G) (x := x) (Y.drg x) Y.diam h
        have h2 : Y.Fe * allOnes * subconst (𝕜 := ℂ) G x h * adj (𝕜 := ℂ) G
            = Y.Fe * (allOnes * subconst (𝕜 := ℂ) G x h * adj (𝕜 := ℂ) G) := by
          simp only [mul_assoc]
        rw [h2, h1, ← mul_assoc]
        refine leftMulSpan_mem (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_)
        exact subconst_mem_NbSub G x k
    | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact Submodule.zero_mem _
    | add u v _ _ hu hv => rw [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hu hv
    | smul c u _ hu => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hu
  intro r hr
  have hle : R1 (Y := Y) ≤ mulRightSub (R1 (Y := Y)) (adj (𝕜 := ℂ) G) :=
    leftMulSpan_le (fun b hb => hgen b hb)
  exact hle hr

/-- `R1` is closed under right multiplication by `M`. -/
theorem R1_mul_M {m : Matrix X X ℂ} (hm : m ∈ MbSub G) :
    ∀ r ∈ R1 (Y := Y), r * m ∈ R1 (Y := Y) := by
  have hm' : m ∈ Algebra.adjoin ℂ {adj (𝕜 := ℂ) G} := hm
  clear hm
  induction hm' using Algebra.adjoin_induction with
  | mem z hz =>
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact R1_mul_adj
  | algebraMap c =>
      intro r hr
      rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one]
      exact Submodule.smul_mem _ _ hr
  | add u v _ _ hu hv =>
      intro r hr; rw [Matrix.mul_add]; exact Submodule.add_mem _ (hu r hr) (hv r hr)
  | mul u v _ _ hu hv =>
      intro r hr; rw [← mul_assoc]; exact hv _ (hu r hr)

theorem Fe_allOnes_subconst_zero_mem_R1 :
    Y.Fe * allOnes * subconst (𝕜 := ℂ) G x 0 ∈ R1 (Y := Y) :=
  leftMulSpan_mem (subconst_mem_NbSub G x 0)

/-- `Qₙ Rspan ⊆ Rbig`, the step where Lemma 33.2 (i) enters. -/
theorem Qn_mul_Rspan_mem (n : ℕ) : ∀ r ∈ DRGData.Rspan Y, Q.Qn n * r ∈ Q.Rbig := by
  intro r hr
  have hle : DRGData.Rspan Y ≤ mulLeftSub Q.Rbig (Q.Qn n) := by
    refine sup_le (sup_le ?_ ?_) ?_
    · refine leftMulSpan_le (fun b hb => ?_)
      show Q.Qn n * (Y.Fe * b) ∈ Q.Rbig
      rw [← mul_assoc, Q.Qn_mul_Fe]
      exact Q.R2_le n (leftMulSpan_mem hb)
    · refine leftMulSpan_le (fun b hb => ?_)
      show Q.Qn n * (Y.Fe * Y.Jm * b) ∈ Q.Rbig
      rw [DRGData.Jm_eq_allOnes Y.diamAll, ← mul_assoc, ← mul_assoc, Q.Qn_mul_Fe, Q.Qn_allOnes,
        Matrix.smul_mul]
      exact Q.R1_le (Submodule.smul_mem _ _ (leftMulSpan_mem hb))
    · refine leftMulSpan_le (fun b hb => ?_)
      show Q.Qn n * (Y.Fe * Y.E1m * b) ∈ Q.Rbig
      rw [← Q.E_one, ← mul_assoc, ← mul_assoc, Q.Qn_mul_Fe, Matrix.mul_smul, Matrix.smul_mul]
      exact Q.R3_le n (Submodule.smul_mem _ _ (leftMulSpan_mem hb))
  exact hle hr

/-- `Qₙ Δ ⊆ Rbig`, the step where Lemma 33.2 (ii) enters. -/
theorem Qn_mul_Delta_mem (n : ℕ) : ∀ r ∈ Q.Delta, Q.Qn n * r ∈ Q.Rbig := by
  intro r hr
  have hle : Q.Delta ≤ mulLeftSub Q.Rbig (Q.Qn n) := by
    refine sup_le (sup_le ?_ ?_) ?_
    · refine leftMulSpan_le (fun b hb => ?_)
      show Q.Qn n * (Q.E 1 * b) ∈ Q.Rbig
      rw [← mul_assoc]
      exact Q.R3_le n (leftMulSpan_mem hb)
    · refine leftMulSpan_le (fun b hb => ?_)
      show Q.Qn n * (Q.E 1 * subconst (𝕜 := ℂ) G x 0 * b) ∈ Q.Rbig
      rw [← mul_assoc, ← mul_assoc, Q.Qn_E1_subconst_zero, Matrix.smul_mul]
      exact Q.R1_le (Submodule.smul_mem _ _
        (R1_mul_M hb _ Fe_allOnes_subconst_zero_mem_R1))
    · refine leftMulSpan_le (fun b hb => ?_)
      show Q.Qn n * (Q.E 1 * subconst (𝕜 := ℂ) G x 1 * b) ∈ Q.Rbig
      rw [← mul_assoc, ← mul_assoc]
      have h : Q.Qn n * Q.E 1 * subconst (𝕜 := ℂ) G x 1 = Q.Qn (n + 1) := (Q.Qn_succ n).symm
      rw [h]
      exact Q.R2_le (n + 1) (leftMulSpan_mem hb)
  exact hle hr

/-- `Rbig` is closed under right multiplication by `A`. -/
theorem Rbig_mul_adj : ∀ r ∈ Q.Rbig, r * adj (𝕜 := ℂ) G ∈ Q.Rbig := by
  intro r hr
  have hle : Q.Rbig ≤ mulRightSub Q.Rbig (adj (𝕜 := ℂ) G) := by
    refine sup_le (sup_le ?_ (iSup_le fun n => ?_)) (iSup_le fun n => ?_)
    · intro m hm
      exact Q.R1_le (R1_mul_adj m hm)
    · refine leftMulSpan_le (fun b hb => ?_)
      show Q.Qn n * b * adj (𝕜 := ℂ) G ∈ Q.Rbig
      rw [mul_assoc]
      exact Q.R2_le n (leftMulSpan_mem (MbSub_mul hb (adj_mem_MbSub G)))
    · refine leftMulSpan_le (fun b hb => ?_)
      show Q.Qn n * Q.E 1 * b * adj (𝕜 := ℂ) G ∈ Q.Rbig
      have h : Q.Qn n * Q.E 1 * b * adj (𝕜 := ℂ) G = Q.Qn n * (Q.E 1 * b * adj (𝕜 := ℂ) G) := by
        simp only [mul_assoc]
      rw [h]
      exact Q.Qn_mul_Delta_mem n _ (Q.E_one_mul_mem_Delta hb (adj_mem_MbSub G))
  exact hle hr

/-- `Rbig` is closed under right multiplication by `E*_h`. -/
theorem Rbig_mul_subconst (h : ℕ) :
    ∀ r ∈ Q.Rbig, r * subconst (𝕜 := ℂ) G x h ∈ Q.Rbig := by
  intro r hr
  have hle : Q.Rbig ≤ mulRightSub Q.Rbig (subconst (𝕜 := ℂ) G x h) := by
    refine sup_le (sup_le ?_ (iSup_le fun n => ?_)) (iSup_le fun n => ?_)
    · refine leftMulSpan_le (fun b hb => ?_)
      show Y.Fe * allOnes * b * subconst (𝕜 := ℂ) G x h ∈ Q.Rbig
      rw [mul_assoc]
      exact Q.R1_le (leftMulSpan_mem (NbSub_mul hb (subconst_mem_NbSub G x h)))
    · refine leftMulSpan_le (fun b hb => ?_)
      show Q.Qn n * b * subconst (𝕜 := ℂ) G x h ∈ Q.Rbig
      have h1 : Q.Qn n * b * subconst (𝕜 := ℂ) G x h
          = Q.Qn n * (Y.Fe * b * subconst (𝕜 := ℂ) G x h) := by
        conv_lhs => rw [← Q.Qn_mul_Fe n]
        simp only [mul_assoc]
      rw [h1]
      exact Q.Qn_mul_Rspan_mem n _
        (DRGData.eonemmstar Y.connected Q.hbi Q.thetaStar_injective Y.diamAll hb h)
    · refine leftMulSpan_le (fun b hb => ?_)
      show Q.Qn n * Q.E 1 * b * subconst (𝕜 := ℂ) G x h ∈ Q.Rbig
      rw [mul_assoc]
      exact Q.R3_le n (leftMulSpan_mem (NbSub_mul hb (subconst_mem_NbSub G x h)))
  exact hle hr

/-- **Lemma 33.4 (i)** (the inclusion used): `E*₁T ⊆ E*₁JM* + ∑ₙ QₙM + ∑ₙ QₙE₁M*`. -/
theorem Fe_mul_mem_Rbig {a : Matrix X X ℂ}
    (ha : a ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra) : Y.Fe * a ∈ Q.Rbig := by
  have hFe : Y.Fe ∈ Q.Rbig := by
    have h := Q.R2_le 0 (leftMulSpan_mem (A₀ := Q.Qn 0) (M₀ := MbSub G)
      (Subalgebra.one_mem (boseMesner (𝕜 := ℂ) G)))
    rwa [Matrix.mul_one, Qn_zero] at h
  have key : ∀ a ∈ Algebra.adjoin ℂ
      ({adj (𝕜 := ℂ) G} ∪ Set.range (subconst (𝕜 := ℂ) G x)),
      ∀ m ∈ Q.Rbig, m * a ∈ Q.Rbig := by
    intro a ha'
    induction ha' using Algebra.adjoin_induction with
    | mem z hz =>
        rcases hz with rfl | ⟨h, rfl⟩
        · exact Q.Rbig_mul_adj
        · exact Q.Rbig_mul_subconst h
    | algebraMap r =>
        intro m hm
        rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one]
        exact Submodule.smul_mem _ _ hm
    | add z w _ _ hz hw =>
        intro m hm
        rw [Matrix.mul_add]
        exact Submodule.add_mem _ (hz m hm) (hw m hm)
    | mul z w _ _ hz hw =>
        intro m hm
        rw [← mul_assoc]
        exact hw (m * z) (hz m hm)
  exact key a (subconstituentAlgebra_toSubalgebra_le_adjoin G x ha) Y.Fe hFe

/-- `Rbig E*₁ ⊆ ⟨J̃, E*₁, Ã⟩` (the step from (i) to (ii) of Lemma 33.4). -/
theorem Rbig_mul_Fe : ∀ r ∈ Q.Rbig, r * Y.Fe ∈ DRGData.Sab Y := by
  have hspannb : NbSub G x = Submodule.span ℂ (Set.range (subconst (𝕜 := ℂ) G x)) :=
    NbSub_eq_span (G := G) (x := x) (D := D) Y.diam
  intro r hr
  have hle : Q.Rbig ≤ mulRightSub ((DRGData.Sab Y).toSubmodule) Y.Fe := by
    refine sup_le (sup_le ?_ (iSup_le fun n => ?_)) (iSup_le fun n => ?_)
    · refine leftMulSpan_le (fun b hb => ?_)
      show Y.Fe * allOnes * b * Y.Fe ∈ DRGData.Sab Y
      rw [hspannb] at hb
      induction hb using Submodule.span_induction with
      | mem z hz =>
          obtain ⟨h, rfl⟩ := hz
          have h1 := DRGData.Fe_mul_Jm_mul_estar_mul_Fe (Y := Y) Y.diamAll h
          rw [DRGData.Jm_eq_allOnes Y.diamAll] at h1
          rw [h1]
          split_ifs
          · exact Algebra.subset_adjoin (Set.mem_insert_iff.mpr (Or.inl rfl))
          · exact Subalgebra.zero_mem _
      | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact Subalgebra.zero_mem _
      | add u v _ _ hu hv =>
          rw [Matrix.mul_add, Matrix.add_mul]; exact Subalgebra.add_mem _ hu hv
      | smul c u _ hu =>
          rw [Matrix.mul_smul, Matrix.smul_mul]; exact subalgebra_smul_mem _ c hu
    · refine leftMulSpan_le (fun b hb => ?_)
      show Q.Qn n * b * Y.Fe ∈ DRGData.Sab Y
      have h1 : Q.Qn n * b * Y.Fe = Q.Qn n * (Y.Fe * b * Y.Fe) := by
        conv_lhs => rw [← Q.Qn_mul_Fe n]
        simp only [mul_assoc]
      rw [h1]
      refine mul_mem (Q.Qn_mem_Sab n) ?_
      exact DRGData.R_mul_Fe Y.connected Q.hbi Y.diamAll _
        (DRGData.le_Rspan_1 (leftMulSpan_mem hb))
    · refine leftMulSpan_le (fun b hb => ?_)
      show Q.Qn n * Q.E 1 * b * Y.Fe ∈ DRGData.Sab Y
      rw [hspannb] at hb
      induction hb using Submodule.span_induction with
      | mem z hz =>
          obtain ⟨h, rfl⟩ := hz
          have h1 : subconst (𝕜 := ℂ) G x h * Y.Fe = if h = 1 then Y.Fe else 0 := by
            show subconst (𝕜 := ℂ) G x h * subconst (𝕜 := ℂ) G x 1 = _
            rw [subconst_mul_subconst]
            split_ifs with hh
            · rw [hh]; rfl
            · rfl
          rw [mul_assoc, h1]
          split_ifs
          · rw [← Q.Qn_succ]; exact Q.Qn_mem_Sab (n + 1)
          · rw [Matrix.mul_zero]; exact Subalgebra.zero_mem _
      | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact Subalgebra.zero_mem _
      | add u v _ _ hu hv =>
          rw [Matrix.mul_add, Matrix.add_mul]; exact Subalgebra.add_mem _ hu hv
      | smul c u _ hu =>
          rw [Matrix.mul_smul, Matrix.smul_mul]; exact subalgebra_smul_mem _ c hu
  exact hle hr

include Q in
/-- **Lemma 33.4 (ii)**, in the form `E*₁TE*₁ ⊆ ⟨J̃, E*₁, Ã⟩`. -/
theorem e1star_te1star_mem_Sab {a : Matrix X X ℂ}
    (ha : a ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra) :
    Y.Fe * a * Y.Fe ∈ DRGData.Sab Y :=
  Q.Rbig_mul_Fe _ (Q.Fe_mul_mem_Rbig ha)

include Q in
/-- The base vertex has a neighbour. -/
theorem exists_adj : ∃ y, G.Adj x y := by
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

include Q in
/-- **Lemma 33.4 (iii).**  `E*₁TE*₁ = Span(J̃, E*₁, Ã, Ã², …)`. -/
theorem e1star_te1star_span :
    ∀ a ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra,
      subconst (𝕜 := ℂ) G x 1 * a * subconst (𝕜 := ℂ) G x 1 ∈
        Submodule.span ℂ ((fun n : ℕ => (Y.tildeA) ^ n) '' Set.univ
          ∪ ({Y.tildeJ, subconst (𝕜 := ℂ) G x 1} : Set (Matrix X X ℂ))) := by
  obtain ⟨y, hy⟩ := Q.exists_adj
  exact DRGData.e1star_te1star_span_of_adjoin Y hy (fun a ha => Q.e1star_te1star_mem_Sab ha)

include Q in
/-- **Lemma 33.4 (iv).**  Every matrix in `E*₁TE*₁` is symmetric. -/
theorem e1star_te1star_transpose {a : Matrix X X ℂ}
    (ha : a ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra) :
    (subconst (𝕜 := ℂ) G x 1 * a * subconst (𝕜 := ℂ) G x 1)ᵀ
      = subconst (𝕜 := ℂ) G x 1 * a * subconst (𝕜 := ℂ) G x 1 := by
  refine DRGData.transpose_eq_self_of_mem_span ?_ (Q.e1star_te1star_span a ha)
  rintro M (hM | hM)
  · obtain ⟨n, -, hn⟩ := hM
    rw [← hn, Matrix.transpose_pow, DRGData.tildeA_transpose]
  · rcases hM with rfl | rfl
    · exact DRGData.tildeJ_transpose Y
    · exact subconst_transpose G x 1

include Q in
/-- **Lemma 33.4 (iv)**, entry form — exactly the statement Lemma 39.2 uses
(`Δ_{yz} = Δ_{zy}` for `Δ ∈ E*₁T(x)E*₁`). -/
theorem e1star_te1star_entry_symm {a : Matrix X X ℂ}
    (ha : a ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra) (y z : X) :
    (subconst (𝕜 := ℂ) G x 1 * a * subconst (𝕜 := ℂ) G x 1) y z
      = (subconst (𝕜 := ℂ) G x 1 * a * subconst (𝕜 := ℂ) G x 1) z y := by
  rw [← Matrix.transpose_apply (subconst (𝕜 := ℂ) G x 1 * a * subconst (𝕜 := ℂ) G x 1) z y,
    Q.e1star_te1star_transpose ha]

end QPolyData

end Terwilliger
