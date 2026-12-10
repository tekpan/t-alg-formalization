import Mathlib
import Terwilliger.FirstSubconstituent

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped Classical
open Matrix
open scoped Pointwise

noncomputable section

namespace Terwilliger

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} {x : X} {D : ℕ}

namespace DRGData

variable {Y : DRGData G x D}

/-! ### Block calculus for `R, F, L, A*` -/

theorem raising_mul_subconst_block (j : ℕ) :
    raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j
      = subconst (𝕜 := ℂ) G x (j + 1) * (raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j) := by
  rw [raising, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = j
  · subst h
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, subconst_mul_self]
  · rw [mul_assoc _ _ (subconst (𝕜 := ℂ) G x j), subconst_mul_subconst, ite_eq_right h,
      mul_zero, mul_zero]

theorem flat_mul_subconst_block (j : ℕ) :
    flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j
      = subconst (𝕜 := ℂ) G x j * (flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j) := by
  rw [flat, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = j
  · subst h
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, subconst_mul_self]
  · rw [mul_assoc _ _ (subconst (𝕜 := ℂ) G x j), subconst_mul_subconst, ite_eq_right h,
      mul_zero, mul_zero]

theorem lowering_mul_subconst_block (j : ℕ) :
    lowering (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j
      = subconst (𝕜 := ℂ) G x (j - 1) * (lowering (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j) := by
  rw [lowering, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = j
  · subst h
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, subconst_mul_self]
  · rw [mul_assoc _ _ (subconst (𝕜 := ℂ) G x j), subconst_mul_subconst, ite_eq_right h,
      mul_zero, mul_zero]

theorem lowering_mul_subconst_zero_block :
    lowering (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x 0 = 0 := by
  rw [lowering, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h : i ≠ 0 := by rw [Finset.mem_Icc] at hi; omega
  rw [mul_assoc, subconst_mul_subconst, ite_eq_right h, mul_zero]

theorem Astar_mul_subconst (j : ℕ) :
    Y.Astar * subconst (𝕜 := ℂ) G x j = Y.thetaNat j • subconst (𝕜 := ℂ) G x j := by
  rw [Astar, Finset.sum_mul]
  simp_rw [smul_mul_assoc, subconst_mul_subconst]
  by_cases hj : j ≤ D
  · rw [Finset.sum_eq_single (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (D + 1)), ite_eq_left rfl,
      thetaNat_of_le hj]
    · intro b _ hb
      rw [ite_eq_right (fun h => hb (Fin.ext h)), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [thetaNat_of_gt (by omega), zero_smul]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right (by have := b.isLt; omega), smul_zero]

theorem subconst_mul_Astar (j : ℕ) :
    subconst (𝕜 := ℂ) G x j * Y.Astar = Y.thetaNat j • subconst (𝕜 := ℂ) G x j := by
  rw [Astar, Finset.mul_sum]
  simp_rw [mul_smul_comm, subconst_mul_subconst]
  by_cases hj : j ≤ D
  · rw [Finset.sum_eq_single (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (D + 1)), ite_eq_left rfl,
      thetaNat_of_le hj]
    · intro b _ hb
      rw [ite_eq_right (fun h => hb (Fin.ext h.symm)), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [thetaNat_of_gt (by omega), zero_smul]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right (by have := b.isLt; omega), smul_zero]

/-! #### Push rules (used by the normalization below) -/

theorem push_R (j : ℕ) (N : Matrix X X ℂ) :
    raising (𝕜 := ℂ) G x D * (subconst (𝕜 := ℂ) G x j * N)
      = subconst (𝕜 := ℂ) G x (j + 1) * (raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j * N) := by
  conv_rhs => rw [← mul_assoc, ← raising_mul_subconst_block]
  rw [mul_assoc]

theorem push_F (j : ℕ) (N : Matrix X X ℂ) :
    flat (𝕜 := ℂ) G x D * (subconst (𝕜 := ℂ) G x j * N)
      = subconst (𝕜 := ℂ) G x j * (flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j * N) := by
  conv_rhs => rw [← mul_assoc, ← flat_mul_subconst_block]
  rw [mul_assoc]

theorem push_L (j : ℕ) (N : Matrix X X ℂ) :
    lowering (𝕜 := ℂ) G x D * (subconst (𝕜 := ℂ) G x j * N)
      = subconst (𝕜 := ℂ) G x (j - 1) * (lowering (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j * N) := by
  conv_rhs => rw [← mul_assoc, ← lowering_mul_subconst_block]
  rw [mul_assoc]

theorem push_As (j : ℕ) (N : Matrix X X ℂ) :
    Y.Astar * (subconst (𝕜 := ℂ) G x j * N) = Y.thetaNat j • (subconst (𝕜 := ℂ) G x j * N) := by
  rw [← mul_assoc, Astar_mul_subconst, smul_mul_assoc]

theorem push_E_eq {k j : ℕ} (h : k = j) (N : Matrix X X ℂ) :
    subconst (𝕜 := ℂ) G x k * (subconst (𝕜 := ℂ) G x j * N) = subconst (𝕜 := ℂ) G x j * N := by
  subst h; rw [← mul_assoc, subconst_mul_self]

theorem push_E_ne {k j : ℕ} (h : k ≠ j) (N : Matrix X X ℂ) :
    subconst (𝕜 := ℂ) G x k * (subconst (𝕜 := ℂ) G x j * N) = 0 := by
  rw [← mul_assoc, subconst_mul_subconst, ite_eq_right h, zero_mul]

theorem push_L0 (N : Matrix X X ℂ) :
    lowering (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x 0 * N = 0 := by
  rw [lowering_mul_subconst_zero_block, zero_mul]


/-- Expand everything into right-normed words ending in `E*_b * 1`, push the projections
to the left through `R, F, L, A*`, decide the resulting index comparisons with `omega`,
and compare coefficients. -/
macro "tridiag_norm" : tactic => `(tactic| (
  simp only [sq, pow_three, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, mul_assoc, smul_add, smul_sub, neg_mul, mul_neg, smul_neg, neg_add, neg_sub,
    neg_neg]
  simp (disch := omega) only [Terwilliger.DRGData.push_R, Terwilliger.DRGData.push_F,
    Terwilliger.DRGData.push_L, Terwilliger.DRGData.push_As,
    Terwilliger.DRGData.push_E_eq, Terwilliger.DRGData.push_E_ne,
    Terwilliger.DRGData.push_L0, mul_add, mul_sub, mul_smul_comm, mul_zero, smul_zero,
    add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_neg, smul_neg, neg_neg,
    Nat.add_sub_cancel, Nat.reduceSubDiff, Nat.reduceAdd, Nat.add_assoc, Nat.reduceSub] <;>
  module))


/-- Close `v ∈ span S` where `v` is a linear combination of elements of the finite set `S`. -/
macro "tridiag_span" : tactic => `(tactic| (
  repeat (first
    | apply Submodule.sub_mem
    | apply Submodule.add_mem
    | apply Submodule.neg_mem
    | apply Submodule.smul_mem
    | exact Submodule.subset_span (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
        true_or, or_true]))))

/-- The cubic relation of Theorem 29.1 (the first one), sandwiched: `E*_a C E*_b = 0`. -/
theorem cubic_sandwich {C : Matrix X X ℂ} (hC : C = 0) (a b : ℕ) :
    subconst (𝕜 := ℂ) G x a * C * (subconst (𝕜 := ℂ) G x b * 1) = 0 := by
  rw [hC, mul_zero, zero_mul]


/-! #### Blocks of `A` -/

/-- `E*_{i+1} A E*_i = R E*_i`. -/
theorem subconst_succ_mul_adj_mul_subconst (hD : ∀ y, G.dist x y ≤ D) (i : ℕ) :
    subconst (𝕜 := ℂ) G x (i + 1) * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x i
      = raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x i := by
  rw [← mul_one (subconst (𝕜 := ℂ) G x i), adj_eq_raising_add_flat_add_lowering G x hD]
  tridiag_norm

/-- `E*_i A E*_i = F E*_i`. -/
theorem subconst_mul_adj_mul_subconst_self (hD : ∀ y, G.dist x y ≤ D) (i : ℕ) :
    subconst (𝕜 := ℂ) G x i * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x i
      = flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x i := by
  have e1 : ∀ M : Matrix X X ℂ, M * subconst (𝕜 := ℂ) G x i
      = M * (subconst (𝕜 := ℂ) G x i * 1) := fun M => by rw [mul_one]
  rw [e1, e1 (flat (𝕜 := ℂ) G x D), adj_eq_raising_add_flat_add_lowering G x hD]
  rcases i with _ | m
  · tridiag_norm
  · tridiag_norm

/-- `E*_{i-1} A E*_i = L E*_i` for `1 ≤ i`. -/
theorem subconst_pred_mul_adj_mul_subconst (hD : ∀ y, G.dist x y ≤ D) {i : ℕ} (hi : 1 ≤ i) :
    subconst (𝕜 := ℂ) G x (i - 1) * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x i
      = lowering (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [← mul_one (subconst (𝕜 := ℂ) G x (m + 1)), adj_eq_raising_add_flat_add_lowering G x hD]
  tridiag_norm

/-- `E*_a A E*_b = 0` for `|a - b| > 1` (Lemma 4.1, restated). -/
theorem subconst_mul_adj_mul_subconst_eq_zero_block {a b : ℕ} (h : b + 1 < a ∨ a + 1 < b) :
    subconst (𝕜 := ℂ) G x a * adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x b = 0 :=
  subconst_mul_adj_mul_subconst_eq_zero h

/-! #### Transposes -/

theorem transpose_raising : (raising (𝕜 := ℂ) G x D)ᵀ = lowering (𝕜 := ℂ) G x D := by
  rw [lowering_eq_sum_range, raising, transpose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transpose_mul, transpose_mul, adj_transpose, subconst_transpose, subconst_transpose,
    mul_assoc]

theorem transpose_lowering : (lowering (𝕜 := ℂ) G x D)ᵀ = raising (𝕜 := ℂ) G x D := by
  rw [← transpose_raising, transpose_transpose]

theorem transpose_flat : (flat (𝕜 := ℂ) G x D)ᵀ = flat (𝕜 := ℂ) G x D := by
  rw [flat, transpose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transpose_mul, transpose_mul, adj_transpose, subconst_transpose, mul_assoc]

theorem transpose_subconst (i : ℕ) : (subconst (𝕜 := ℂ) G x i)ᵀ = subconst (𝕜 := ℂ) G x i :=
  subconst_transpose G x i

/-! #### Theorem 30.1 (i) -/

/-- **Theorem 30.1 (i)**, division-free.  For `2 ≤ i`, with `c = θ*_i - θ*_{i-2}`,
`c₁ = c - (β+1)(θ*_{i-1} - θ*_{i-2})`, `c₃ = c - (β+1)(θ*_i - θ*_{i-1})`:
`(c₁ FL² + c LFL + c₃ L²F - γc L²) E*_i = 0`.  (For `i > D` both sides vanish trivially,
so no upper bound is needed.) -/
theorem rfl_relation_i (β γ δ : ℂ)
    (hcub : adj (𝕜 := ℂ) G ^ 3 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 3
      - (β + 1) • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar * adj (𝕜 := ℂ) G
          - adj (𝕜 := ℂ) G * Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - γ • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - δ • (adj (𝕜 := ℂ) G * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G) = 0)
    {i : ℕ} (hi : 2 ≤ i) :
    (((Y.thetaNat i - Y.thetaNat (i - 2))
          - (β + 1) * (Y.thetaNat (i - 1) - Y.thetaNat (i - 2)))
          • (flat (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D ^ 2)
      + (Y.thetaNat i - Y.thetaNat (i - 2))
          • (lowering (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D)
      + ((Y.thetaNat i - Y.thetaNat (i - 2))
          - (β + 1) * (Y.thetaNat i - Y.thetaNat (i - 1)))
          • (lowering (𝕜 := ℂ) G x D ^ 2 * flat (𝕜 := ℂ) G x D)
      - (γ * (Y.thetaNat i - Y.thetaNat (i - 2))) • lowering (𝕜 := ℂ) G x D ^ 2)
      * subconst (𝕜 := ℂ) G x i = 0 := by
  have key := cubic_sandwich (G := G) (x := x) hcub (i - 2) i
  rw [← mul_one (subconst (𝕜 := ℂ) G x i), ← key, adj_eq_raising_add_flat_add_lowering G x Y.diam]
  rcases Nat.lt_or_ge i 3 with h3 | h3
  · obtain rfl : i = 2 := by omega
    tridiag_norm
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h3
    tridiag_norm


/-! #### Theorem 30.1 (iii) -/

/-- **Theorem 30.1 (iii)**, division-free.  For `1 ≤ i`, with `c = θ*_i - θ*_{i-1}`,
`a₁ = c - (β+1)(θ*_{i-1} - θ*_{i-2})`, `a₂ = c - (β+1)(θ*_{i-1} - θ*_i)`,
`a₃ = c - (β+1)(θ*_{i+1} - θ*_i)`:
`(a₁ RL² + a₂ LRL + a₃ L²R + c LF² - βc FLF + c F²L - γc (LF + FL) - δc L) E*_i = 0`.
(At `i = 1` the `ℕ`-subtraction `i - 2 = 0` is harmless: `R L² E*_1 = 0`.) -/
theorem rfl_relation_iii (β γ δ : ℂ)
    (hcub : adj (𝕜 := ℂ) G ^ 3 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 3
      - (β + 1) • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar * adj (𝕜 := ℂ) G
          - adj (𝕜 := ℂ) G * Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - γ • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - δ • (adj (𝕜 := ℂ) G * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G) = 0)
    {i : ℕ} (hi : 1 ≤ i) :
    (((Y.thetaNat i - Y.thetaNat (i - 1))
          - (β + 1) * (Y.thetaNat (i - 1) - Y.thetaNat (i - 2))) • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D ^ 2)
      + ((Y.thetaNat i - Y.thetaNat (i - 1))
          - (β + 1) * (Y.thetaNat (i - 1) - Y.thetaNat i)) • (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D)
      + ((Y.thetaNat i - Y.thetaNat (i - 1))
          - (β + 1) * (Y.thetaNat (i + 1) - Y.thetaNat i)) • (lowering (𝕜 := ℂ) G x D ^ 2 * raising (𝕜 := ℂ) G x D)
      + (Y.thetaNat i - Y.thetaNat (i - 1)) • (lowering (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D ^ 2)
      - (β * (Y.thetaNat i - Y.thetaNat (i - 1))) • (flat (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D)
      + (Y.thetaNat i - Y.thetaNat (i - 1)) • (flat (𝕜 := ℂ) G x D ^ 2 * lowering (𝕜 := ℂ) G x D)
      - (γ * (Y.thetaNat i - Y.thetaNat (i - 1))) • (lowering (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D + flat (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D)
      - (δ * (Y.thetaNat i - Y.thetaNat (i - 1))) • lowering (𝕜 := ℂ) G x D)
      * subconst (𝕜 := ℂ) G x i = 0 := by
  have key := cubic_sandwich (G := G) (x := x) hcub (i - 1) i
  rw [← mul_one (subconst (𝕜 := ℂ) G x i), ← key, adj_eq_raising_add_flat_add_lowering G x Y.diam]
  rcases Nat.lt_or_ge i 3 with h3 | h3
  · rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · tridiag_norm
    · tridiag_norm
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h3
    tridiag_norm

/-! #### Transposed forms (used in Lemmas 37.1 and 38.1) -/

/-- Transpose of **Theorem 30.1 (i)**: for `2 ≤ i`, with `c, c₁, c₃` as in
`rfl_relation_i`, `(c₁ R²F + c RFR + c₃ FR² - γc R²) E*_{i-2} = 0`. -/
theorem rfl_relation_i_transpose (β γ δ : ℂ)
    (hcub : adj (𝕜 := ℂ) G ^ 3 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 3
      - (β + 1) • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar * adj (𝕜 := ℂ) G
          - adj (𝕜 := ℂ) G * Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - γ • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - δ • (adj (𝕜 := ℂ) G * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G) = 0)
    {i : ℕ} (hi : 2 ≤ i) :
    (((Y.thetaNat i - Y.thetaNat (i - 2))
          - (β + 1) * (Y.thetaNat (i - 1) - Y.thetaNat (i - 2))) • (raising (𝕜 := ℂ) G x D ^ 2 * flat (𝕜 := ℂ) G x D)
      + (Y.thetaNat i - Y.thetaNat (i - 2)) • (raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D)
      + ((Y.thetaNat i - Y.thetaNat (i - 2))
          - (β + 1) * (Y.thetaNat i - Y.thetaNat (i - 1))) • (flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D ^ 2)
      - (γ * (Y.thetaNat i - Y.thetaNat (i - 2))) • raising (𝕜 := ℂ) G x D ^ 2)
      * subconst (𝕜 := ℂ) G x (i - 2) = 0 := by
  have key := cubic_sandwich (G := G) (x := x) hcub i (i - 2)
  rw [← mul_one (subconst (𝕜 := ℂ) G x (i - 2)), ← neg_eq_zero, ← key,
    adj_eq_raising_add_flat_add_lowering G x Y.diam]
  rcases Nat.lt_or_ge i 3 with h3 | h3
  · obtain rfl : i = 2 := by omega
    tridiag_norm
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h3
    tridiag_norm

/-- Transpose of **Theorem 30.1 (iii)**: for `1 ≤ i`, with `c, a₁, a₂, a₃` as in
`rfl_relation_iii`,
`(a₁ R²L + a₂ RLR + a₃ LR² + c F²R - βc FRF + c RF² - γc (FR + RF) - δc R) E*_{i-1} = 0`. -/
theorem rfl_relation_iii_transpose (β γ δ : ℂ)
    (hcub : adj (𝕜 := ℂ) G ^ 3 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 3
      - (β + 1) • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar * adj (𝕜 := ℂ) G
          - adj (𝕜 := ℂ) G * Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - γ • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - δ • (adj (𝕜 := ℂ) G * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G) = 0)
    {i : ℕ} (hi : 1 ≤ i) :
    (((Y.thetaNat i - Y.thetaNat (i - 1))
          - (β + 1) * (Y.thetaNat (i - 1) - Y.thetaNat (i - 2))) • (raising (𝕜 := ℂ) G x D ^ 2 * lowering (𝕜 := ℂ) G x D)
      + ((Y.thetaNat i - Y.thetaNat (i - 1))
          - (β + 1) * (Y.thetaNat (i - 1) - Y.thetaNat i)) • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D)
      + ((Y.thetaNat i - Y.thetaNat (i - 1))
          - (β + 1) * (Y.thetaNat (i + 1) - Y.thetaNat i)) • (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D ^ 2)
      + (Y.thetaNat i - Y.thetaNat (i - 1)) • (flat (𝕜 := ℂ) G x D ^ 2 * raising (𝕜 := ℂ) G x D)
      - (β * (Y.thetaNat i - Y.thetaNat (i - 1))) • (flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D)
      + (Y.thetaNat i - Y.thetaNat (i - 1)) • (raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D ^ 2)
      - (γ * (Y.thetaNat i - Y.thetaNat (i - 1))) • (flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D + raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D)
      - (δ * (Y.thetaNat i - Y.thetaNat (i - 1))) • raising (𝕜 := ℂ) G x D)
      * subconst (𝕜 := ℂ) G x (i - 1) = 0 := by
  have key := cubic_sandwich (G := G) (x := x) hcub i (i - 1)
  rw [← mul_one (subconst (𝕜 := ℂ) G x (i - 1)), ← neg_eq_zero, ← key,
    adj_eq_raising_add_flat_add_lowering G x Y.diam]
  rcases Nat.lt_or_ge i 3 with h3 | h3
  · rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · tridiag_norm
    · tridiag_norm
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h3
    tridiag_norm


/-! #### Lemma 30.2 consequences and Corollary 30.3 -/

/-- **Lemma 30.2** (numerator of `g⁺_i`): `c₃ = θ*_i - θ*_{i+1}` for `2 ≤ i`, `i + 1 ≤ D`. -/
theorem c3_eq (β : ℂ) (hβ : ∀ i : ℕ, i + 3 ≤ D → β * (Y.thetaNat (i + 1) - Y.thetaNat (i + 2))
      = Y.thetaNat i - Y.thetaNat (i + 1) + Y.thetaNat (i + 2) - Y.thetaNat (i + 3)) {i : ℕ} (hi : 2 ≤ i) (hiD : i + 1 ≤ D) :
    (Y.thetaNat i - Y.thetaNat (i - 2)) - (β + 1) * (Y.thetaNat i - Y.thetaNat (i - 1))
      = Y.thetaNat i - Y.thetaNat (i + 1) := by
  have h := hβ (i - 2) (by omega)
  rw [show i - 2 + 1 = i - 1 by omega, show i - 2 + 2 = i by omega,
    show i - 2 + 3 = i + 1 by omega] at h
  linear_combination h

/-- **Lemma 30.2** (numerator of `e⁺_i`): `a₃ = θ*_i - θ*_{i+2}` for `1 ≤ i`, `i + 2 ≤ D`. -/
theorem a3_eq (β : ℂ) (hβ : ∀ i : ℕ, i + 3 ≤ D → β * (Y.thetaNat (i + 1) - Y.thetaNat (i + 2))
      = Y.thetaNat i - Y.thetaNat (i + 1) + Y.thetaNat (i + 2) - Y.thetaNat (i + 3)) {i : ℕ} (hi : 1 ≤ i) (hiD : i + 2 ≤ D) :
    (Y.thetaNat i - Y.thetaNat (i - 1)) - (β + 1) * (Y.thetaNat (i + 1) - Y.thetaNat i)
      = Y.thetaNat i - Y.thetaNat (i + 2) := by
  have h := hβ (i - 1) (by omega)
  rw [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega,
    show i - 1 + 3 = i + 2 by omega] at h
  linear_combination h

theorem thetaNat_sub_ne_zero (hθ : Function.Injective Y.thetaStar) {a b : ℕ} (hab : a ≠ b)
    (ha : a ≤ D) (hb : b ≤ D) : Y.thetaNat a - Y.thetaNat b ≠ 0 := by
  intro h
  exact hab (thetaNat_injective hθ ha hb (sub_eq_zero.mp h))

theorem c3_ne_zero (β : ℂ) (hβ : ∀ i : ℕ, i + 3 ≤ D → β * (Y.thetaNat (i + 1) - Y.thetaNat (i + 2))
      = Y.thetaNat i - Y.thetaNat (i + 1) + Y.thetaNat (i + 2) - Y.thetaNat (i + 3)) (hθ : Function.Injective Y.thetaStar) {i : ℕ} (hi : 2 ≤ i)
    (hiD : i + 1 ≤ D) :
    (Y.thetaNat i - Y.thetaNat (i - 2)) - (β + 1) * (Y.thetaNat i - Y.thetaNat (i - 1)) ≠ 0 := by
  rw [c3_eq β hβ hi hiD]
  exact thetaNat_sub_ne_zero hθ (by omega) (by omega) hiD

theorem a3_ne_zero (β : ℂ) (hβ : ∀ i : ℕ, i + 3 ≤ D → β * (Y.thetaNat (i + 1) - Y.thetaNat (i + 2))
      = Y.thetaNat i - Y.thetaNat (i + 1) + Y.thetaNat (i + 2) - Y.thetaNat (i + 3)) (hθ : Function.Injective Y.thetaStar) {i : ℕ} (hi : 1 ≤ i)
    (hiD : i + 2 ≤ D) :
    (Y.thetaNat i - Y.thetaNat (i - 1)) - (β + 1) * (Y.thetaNat (i + 1) - Y.thetaNat i) ≠ 0 := by
  rw [a3_eq β hβ hi hiD]
  exact thetaNat_sub_ne_zero hθ (by omega) (by omega) hiD

/-- **Corollary 30.3 (i)**, explicit form: for `j + 3 ≤ D`, with `c = θ*_{j+2} - θ*_j`,
`c₁ = c - (β+1)(θ*_{j+1} - θ*_j)` and `e = θ*_{j+2} - θ*_{j+3} ≠ 0`,
`F R² E*_j = e⁻¹ (-c RFR E*_j - c₁ R²F E*_j + γc R² E*_j)`. -/
theorem flat_mul_raising_sq_eq (β γ δ : ℂ) (hcub : adj (𝕜 := ℂ) G ^ 3 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 3
      - (β + 1) • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar * adj (𝕜 := ℂ) G
          - adj (𝕜 := ℂ) G * Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - γ • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - δ • (adj (𝕜 := ℂ) G * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G) = 0) (hβ : ∀ i : ℕ, i + 3 ≤ D → β * (Y.thetaNat (i + 1) - Y.thetaNat (i + 2))
      = Y.thetaNat i - Y.thetaNat (i + 1) + Y.thetaNat (i + 2) - Y.thetaNat (i + 3)) (hθ : Function.Injective Y.thetaStar)
    {j : ℕ} (hj : j + 3 ≤ D) :
    flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j
      = (Y.thetaNat (j + 2) - Y.thetaNat (j + 3))⁻¹ •
          (-((Y.thetaNat (j + 2) - Y.thetaNat j) • (raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j))
            - ((Y.thetaNat (j + 2) - Y.thetaNat j)
                - (β + 1) * (Y.thetaNat (j + 1) - Y.thetaNat j)) • (raising (𝕜 := ℂ) G x D ^ 2 * flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j)
            + (γ * (Y.thetaNat (j + 2) - Y.thetaNat j)) • (raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j)) := by
  have h := rfl_relation_i_transpose β γ δ hcub (i := j + 2) (by omega)
  have hc3 := c3_eq β hβ (i := j + 2) (by omega) (by omega)
  have he := c3_ne_zero β hβ hθ (i := j + 2) (by omega) (by omega)
  rw [hc3] at h he
  rw [Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega] at h
  rw [show j + 2 + 1 = j + 3 by omega] at h he
  simp only [add_mul, sub_mul, smul_mul_assoc] at h
  have h2 : (Y.thetaNat (j + 2) - Y.thetaNat (j + 3)) • (flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j)
      = -((Y.thetaNat (j + 2) - Y.thetaNat j) • (raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j))
            - ((Y.thetaNat (j + 2) - Y.thetaNat j)
                - (β + 1) * (Y.thetaNat (j + 1) - Y.thetaNat j)) • (raising (𝕜 := ℂ) G x D ^ 2 * flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j)
            + (γ * (Y.thetaNat (j + 2) - Y.thetaNat j)) • (raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j) := by
    rw [← sub_eq_zero, ← h]
    module
  rw [← h2, smul_smul, inv_mul_cancel₀ he, one_smul]

/-- **Corollary 30.3 (i)** (notes' range `0 ≤ j ≤ D - 3`):
`F R² E*_j ∈ Span(R F R E*_j, R² F E*_j, R² E*_j)`. -/
theorem flat_mul_raising_sq_mem_span (β γ δ : ℂ) (hcub : adj (𝕜 := ℂ) G ^ 3 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 3
      - (β + 1) • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar * adj (𝕜 := ℂ) G
          - adj (𝕜 := ℂ) G * Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - γ • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - δ • (adj (𝕜 := ℂ) G * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G) = 0) (hβ : ∀ i : ℕ, i + 3 ≤ D → β * (Y.thetaNat (i + 1) - Y.thetaNat (i + 2))
      = Y.thetaNat i - Y.thetaNat (i + 1) + Y.thetaNat (i + 2) - Y.thetaNat (i + 3)) (hθ : Function.Injective Y.thetaStar)
    {j : ℕ} (hj : j + 3 ≤ D) :
    flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j ∈ Submodule.span ℂ
      ({raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j, raising (𝕜 := ℂ) G x D ^ 2 * flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j, raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j} : Set (Matrix X X ℂ)) := by
  rw [flat_mul_raising_sq_eq β γ δ hcub hβ hθ hj]
  tridiag_span

/-- **Corollary 30.3 (iii)**, explicit form: for `j + 3 ≤ D`, with `c = θ*_{j+1} - θ*_j`,
`a₁ = c - (β+1)(θ*_j - θ*_{j-1})`, `a₂ = c - (β+1)(θ*_j - θ*_{j+1})` and
`e = θ*_{j+1} - θ*_{j+3} ≠ 0`,
`L R² E*_j = e⁻¹ (-a₁ R²L - a₂ RLR - c F²R + βc FRF - c RF² + γc FR + γc RF + δc R) E*_j`.
(At `j = 0`, `θ*_{j-1}` is `θ*_0` by `ℕ`-subtraction; it multiplies `R²L E*_0 = 0`.) -/
theorem lowering_mul_raising_sq_eq (β γ δ : ℂ) (hcub : adj (𝕜 := ℂ) G ^ 3 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 3
      - (β + 1) • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar * adj (𝕜 := ℂ) G
          - adj (𝕜 := ℂ) G * Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - γ • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - δ • (adj (𝕜 := ℂ) G * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G) = 0) (hβ : ∀ i : ℕ, i + 3 ≤ D → β * (Y.thetaNat (i + 1) - Y.thetaNat (i + 2))
      = Y.thetaNat i - Y.thetaNat (i + 1) + Y.thetaNat (i + 2) - Y.thetaNat (i + 3)) (hθ : Function.Injective Y.thetaStar)
    {j : ℕ} (hj : j + 3 ≤ D) :
    lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j
      = (Y.thetaNat (j + 1) - Y.thetaNat (j + 3))⁻¹ •
          (-(((Y.thetaNat (j + 1) - Y.thetaNat j)
                - (β + 1) * (Y.thetaNat j - Y.thetaNat (j - 1))) • (raising (𝕜 := ℂ) G x D ^ 2 * lowering (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j))
            - ((Y.thetaNat (j + 1) - Y.thetaNat j)
                - (β + 1) * (Y.thetaNat j - Y.thetaNat (j + 1))) • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j)
            - (Y.thetaNat (j + 1) - Y.thetaNat j) • (flat (𝕜 := ℂ) G x D ^ 2 * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j)
            + (β * (Y.thetaNat (j + 1) - Y.thetaNat j)) • (flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j)
            - (Y.thetaNat (j + 1) - Y.thetaNat j) • (raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j)
            + (γ * (Y.thetaNat (j + 1) - Y.thetaNat j)) • (flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j)
            + (γ * (Y.thetaNat (j + 1) - Y.thetaNat j)) • (raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j)
            + (δ * (Y.thetaNat (j + 1) - Y.thetaNat j)) • (raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j)) := by
  have h := rfl_relation_iii_transpose β γ δ hcub (i := j + 1) (by omega)
  have ha3 := a3_eq β hβ (i := j + 1) (by omega) (by omega)
  have he := a3_ne_zero β hβ hθ (i := j + 1) (by omega) (by omega)
  rw [ha3] at h he
  rw [Nat.add_sub_cancel, show j + 1 - 2 = j - 1 by omega] at h
  rw [show j + 1 + 2 = j + 3 by omega] at h he
  simp only [add_mul, sub_mul, smul_mul_assoc, smul_add] at h
  have h2 : (Y.thetaNat (j + 1) - Y.thetaNat (j + 3)) • (lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j)
      = -(((Y.thetaNat (j + 1) - Y.thetaNat j)
                - (β + 1) * (Y.thetaNat j - Y.thetaNat (j - 1))) • (raising (𝕜 := ℂ) G x D ^ 2 * lowering (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j))
            - ((Y.thetaNat (j + 1) - Y.thetaNat j)
                - (β + 1) * (Y.thetaNat j - Y.thetaNat (j + 1))) • (raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j)
            - (Y.thetaNat (j + 1) - Y.thetaNat j) • (flat (𝕜 := ℂ) G x D ^ 2 * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j)
            + (β * (Y.thetaNat (j + 1) - Y.thetaNat j)) • (flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j)
            - (Y.thetaNat (j + 1) - Y.thetaNat j) • (raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j)
            + (γ * (Y.thetaNat (j + 1) - Y.thetaNat j)) • (flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j)
            + (γ * (Y.thetaNat (j + 1) - Y.thetaNat j)) • (raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j)
            + (δ * (Y.thetaNat (j + 1) - Y.thetaNat j)) • (raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j) := by
    rw [← sub_eq_zero, ← h]
    module
  rw [← h2, smul_smul, inv_mul_cancel₀ he, one_smul]

/-- **Corollary 30.3 (iii)** (notes' range `0 ≤ j ≤ D - 3`):
`L R² E*_j ∈ Span(RLR E*_j, R²L E*_j, F²R E*_j, FRF E*_j, RF² E*_j, RF E*_j, FR E*_j, R E*_j)`. -/
theorem lowering_mul_raising_sq_mem_span (β γ δ : ℂ) (hcub : adj (𝕜 := ℂ) G ^ 3 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 3
      - (β + 1) • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar * adj (𝕜 := ℂ) G
          - adj (𝕜 := ℂ) G * Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - γ • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - δ • (adj (𝕜 := ℂ) G * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G) = 0) (hβ : ∀ i : ℕ, i + 3 ≤ D → β * (Y.thetaNat (i + 1) - Y.thetaNat (i + 2))
      = Y.thetaNat i - Y.thetaNat (i + 1) + Y.thetaNat (i + 2) - Y.thetaNat (i + 3))
    (hθ : Function.Injective Y.thetaStar) {j : ℕ} (hj : j + 3 ≤ D) :
    lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j ∈ Submodule.span ℂ
      ({raising (𝕜 := ℂ) G x D * lowering (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j, raising (𝕜 := ℂ) G x D ^ 2 * lowering (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j, flat (𝕜 := ℂ) G x D ^ 2 * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j, flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j,
        raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D ^ 2 * subconst (𝕜 := ℂ) G x j, raising (𝕜 := ℂ) G x D * flat (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j, flat (𝕜 := ℂ) G x D * raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j, raising (𝕜 := ℂ) G x D * subconst (𝕜 := ℂ) G x j} : Set (Matrix X X ℂ)) := by
  rw [lowering_mul_raising_sq_eq β γ δ hcub hβ hθ hj]
  tridiag_span

end DRGData
end Terwilliger
