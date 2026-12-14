/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.DistanceMatrix
import Terwilliger.Hermitian
import Terwilliger.Thin

/-!
# Lecture 16: thin modules of endpoint 1 of a distance-regular graph

This file formalizes the second half of Lecture 16 of the notes:

* the parenthetical facts of **Definition 11.1** (`c₀ = a₀ = 0`, `c₁ = 1`, `b₀ = k`,
  `b_D = 0`) and `cᵢ + aᵢ + bᵢ = k`, which the proof needs;
* **Claim 1** in the proof of Theorem 16.1: the three-term recurrence for
  `Ãᵢ = A₀ + ⋯ + Aᵢ` (`adj_mul_tildeDist_zero`, `adj_mul_tildeDist_succ`), and its
  column form for the ball vectors (`adj_mulVec_ballLt`);
* **Theorem 16.1** (`endpoint1`): for a thin irreducible `T(x)`-module `W` of
  endpoint `1` the parameters `aᵢ(W)`, `xᵢ(W)` satisfy the recurrences (xi), (ai)
  (`endpoint1_xi`, `endpoint1_ai`), are determined by `a₀(W)` and the intersection
  numbers (`endpoint1_eq_data`, `endpoint1_determined`), and are algebraic integers in
  `ℚ[γ₀]` (`endpoint1_a_isIntegral`, `endpoint1_x_isIntegral`, `endpoint1_gamma_isIntegral`,
  `endpoint1_mem_adjoin`, `endpoint1_int_of_rat`);
* the explicit first steps used later (Lectures 39–40): `endpoint1_x_one`,
  `endpoint1_gamma_one`, `endpoint1_a_one`, `endpoint1_x_one_ne_zero`;
* **Examples 16.1** (`D = 2`) and **16.2** (`D = 3`);
* **Lemma 16.2** (`aixigi`);
* the remark that the eigenvalues of integral matrices are algebraic integers
  (`isIntegral_of_intMatrix_mulVec_eq_smul`).

## Conventions

The standing hypotheses of Theorem 16.1 are bundled in the `Prop`-structure
`EndpointOneHyp`.  "Distance-regular" is `IsDistanceRegular G` together with
`IntersectionNumbersIndependent G` (the conclusion of Theorem 13.1 for regular graphs;
`Terwilliger.Notes.Ch11to13` derives it).  The intersection numbers are those at the
base vertex `x`: `cval G x i`, `aval G x i`, `bval G x i`, cast to `ℂ`.

The notes' inner product `⟨u,v⟩ = uᵀ v̄` is only applied with `v = Bⱼ` real, so we use
the bilinear `u ⬝ᵥ v`.  The vectors `Bⱼ = Ãⱼ(x̂ - ŷ)` of the notes are
`ballLt G x (j+1) - ballLt G y (j+1)`; the shift by one makes `B₋₁ = 0` automatic.

## Differences with the notes

* The notes state (xi) for `1 ≤ i ≤ D-1`; we prove it for `1 ≤ i ≤ d+1`, which
  contains `1, …, D-1` because `d ≥ D-2` (Lemma 14.1 (iii)), and is the range where it
  makes sense without that lemma (`x_{d+1}(W) = 0`, proved in `endpoint1_x_succ_diam`).
  No hypothesis `D ≥ 2` is needed.
* Statement (i) "algebraic integers in `ℚ[γ₀]`" is split into integrality
  (`endpoint1_a_isIntegral` etc.) and membership in the field `ℚ(γ₀) = ℚ[γ₀]`
  (`endpoint1_mem_adjoin`, `endpoint1_mem_algebra_adjoin`).
-/

set_option linter.unusedSectionVars false

open scoped Classical
open Matrix

noncomputable section

namespace Terwilliger

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X}

/-! ## Definition 11.1: the parenthetical facts -/

/-- The valency of a vertex `z` at distance `t` from `x` splits as
`k(z) = cₜ(x,z) + aₜ(x,z) + bₜ(x,z)`. -/
theorem valency_eq_cnum_add_anum_add_bnum {x z : X} {t : ℕ} (hz : G.dist x z = t) :
    valency G z = cnum G x z t + anum G x z t + bnum G x z t := by
  have hv : valency G z = (Finset.univ.filter fun u => G.Adj z u).card := by
    unfold valency
    congr 1
    ext u
    simp
  rw [hv, cnum, anum, bnum, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hadj : G.Adj z u
  · have h3 := hadj.diff_dist_adj (u := x)
    simp only [hadj, and_true, if_true]
    split_ifs <;> omega
  · simp [hadj]

/-- **Definition 11.1**, `c₀ = 0`. -/
theorem cval_zero (G : SimpleGraph X) (x : X) : cval G x 0 = 0 := by
  unfold cval sphereConst
  split_ifs
  · simp [cnum]
  · rfl

/-- **Definition 11.1**, `a₀ = 0`. -/
theorem aval_zero (hG : G.Connected) {x : X} (hdr : IsDistanceRegularAt G x) :
    aval G x 0 = 0 := by
  rw [aval_eq_anum hdr SimpleGraph.dist_self, anum, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  rintro z - ⟨hz, hadj⟩
  rw [hG.dist_eq_zero_iff] at hz
  subst hz
  exact hadj.ne rfl

/-- **Definition 11.1**, `b₀ = k(x)`. -/
theorem bval_zero {x : X} (hdr : IsDistanceRegularAt G x) : bval G x 0 = valency G x := by
  rw [bval_eq_bnum hdr SimpleGraph.dist_self, bnum, valency]
  congr 1
  ext z
  simp

/-- **Definition 11.1**, `c₁ = 1` (as soon as `x` has a neighbour). -/
theorem cval_one (hG : G.Connected) {x y : X} (hdr : IsDistanceRegularAt G x)
    (hy : G.dist x y = 1) : cval G x 1 = 1 := by
  rw [cval_eq_cnum hdr hy, cnum, Finset.card_eq_one]
  refine ⟨x, ?_⟩
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hz, -⟩
    exact (hG.dist_eq_zero_iff.1 (by omega)).symm
  · rintro rfl
    exact ⟨by simp, (SimpleGraph.dist_eq_one_iff_adj.1 hy).symm⟩

/-- **Definition 11.1**, `b_d = 0` at the eccentricity (more generally at any upper
bound `D` of the distances from `x`). -/
theorem bval_eq_zero_of_le {x : X} {D : ℕ} (hD : ∀ z, G.dist x z ≤ D) :
    bval G x D = 0 := by
  unfold bval sphereConst
  split_ifs
  · simp only [bnum, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro z - ⟨hz, -⟩
    have := hD z
    omega
  · rfl

/-- `cᵢ + aᵢ + bᵢ = k(z)` for any vertex `z` of the `i`-th sphere around `x`. -/
theorem cval_add_aval_add_bval {x z : X} (hdr : IsDistanceRegularAt G x) {j : ℕ}
    (hz : G.dist x z = j) : cval G x j + aval G x j + bval G x j = valency G z := by
  rw [cval_eq_cnum hdr hz, aval_eq_anum hdr hz, bval_eq_bnum hdr hz,
    valency_eq_cnum_add_anum_add_bnum hz]

/-- A graph whose intersection numbers do not depend on the base vertex is regular,
of valency `b₀`. -/
theorem valency_eq_of_indep (hdr : IsDistanceRegular G)
    (hbi : IntersectionNumbersIndependent G) (x z : X) : valency G z = bval G x 0 := by
  rw [← bval_zero (hdr z), (hbi z x 0).1]

/-- If `cⱼ ≠ 0` then the `j`-th sphere is nonempty. -/
theorem exists_dist_eq_of_cval_ne_zero {x : X} {j : ℕ} (h : cval G x j ≠ 0) :
    ∃ z, G.dist x z = j := by
  by_contra hne
  exact h (by unfold cval sphereConst; rw [dif_neg hne])

/-- `cⱼ ≠ 0` on a nonempty sphere (`j ≥ 1`). -/
theorem cval_ne_zero_of_dist (hG : G.Connected) {x z : X} (hdr : IsDistanceRegularAt G x)
    {j : ℕ} (hj : 1 ≤ j) (hz : G.dist x z = j) : cval G x j ≠ 0 := by
  rw [cval_eq_cnum hdr hz]
  exact cnum_ne_zero_of_dist hG hj hz

/-- The spheres around `x` are nonempty up to the eccentricity. -/
theorem exists_dist_eq_of_le (hG : G.Connected) {x z : X} {n j : ℕ} (hz : G.dist x z = n)
    (hj : j ≤ n) : ∃ z', G.dist x z' = j := by
  induction n generalizing z with
  | zero => exact ⟨z, by omega⟩
  | succ n ih =>
    rcases Nat.lt_or_ge j (n + 1) with hlt | hge
    · have hc := cnum_ne_zero_of_dist hG (x := x) (y := z) (j := n + 1) (by omega) hz
      rw [cnum] at hc
      obtain ⟨u, hu⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hc)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hu1 := hu.1
      exact ih (z := u) (by omega) (by omega)
    · exact ⟨z, by omega⟩

/-- Under `IntersectionNumbersIndependent`, all vertices have the same nonempty spheres. -/
theorem exists_dist_eq_of_indep (hG : G.Connected) (hdr : IsDistanceRegular G)
    (hbi : IntersectionNumbersIndependent G) {x x' : X} {j : ℕ}
    (h : ∃ z, G.dist x z = j) : ∃ z, G.dist x' z = j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨x', SimpleGraph.dist_self⟩
  · obtain ⟨z, hz⟩ := h
    apply exists_dist_eq_of_cval_ne_zero (x := x')
    rw [← (hbi x x' j).2.2]
    exact cval_ne_zero_of_dist hG (hdr x) hj hz

/-! ## Claim 1: the matrices `Ãᵢ` and the ball vectors -/

/-- The characteristic vector of the open ball `{z | ∂(x,z) < j}`; thus
`ballLt G x (i+1) = Ãᵢ x̂` and `ballLt G x 0 = 0`. -/
def ballLt (G : SimpleGraph X) (x : X) (j : ℕ) : X → ℂ :=
  fun z => if G.dist x z < j then 1 else 0

theorem ballLt_zero (G : SimpleGraph X) (x : X) : ballLt G x 0 = 0 := by
  funext z
  simp [ballLt]

theorem ballLt_one (hG : G.Connected) (x : X) : ballLt G x 1 = Pi.single x 1 := by
  funext z
  simp only [ballLt, Nat.lt_one_iff, hG.dist_eq_zero_iff, Pi.single_apply, eq_comm]

/-- `(A·1_{ball})_z` counts the neighbours of `z` in the ball. -/
theorem adj_mulVec_ballLt_apply (x z : X) (j : ℕ) :
    (adj (𝕜 := ℂ) G *ᵥ ballLt G x j) z
      = ((Finset.univ.filter fun u => G.Adj z u ∧ G.dist x u < j).card : ℂ) := by
  rw [Finset.natCast_card_filter]
  simp only [mulVec, dotProduct, adj_apply, ballLt]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h1 : G.Adj z u <;> by_cases h2 : G.dist x u < j <;> simp [h1, h2]

/-- **Claim 1 (proof of Theorem 16.1), column form.**  For a graph that is
distance-regular with respect to `x` and regular of valency `k`, and `j` at most the
eccentricity of `x`,
`A·Ãⱼx̂ = c_{j+1}Ã_{j+1}x̂ + (aⱼ - c_{j+1} + cⱼ)Ãⱼx̂ + bⱼÃ_{j-1}x̂`. -/
theorem adj_mulVec_ballLt {x : X} (hdr : IsDistanceRegularAt G x) {k : ℕ}
    (hreg : ∀ z, valency G z = k) {j : ℕ} (hj : ∃ z, G.dist x z = j) :
    adj (𝕜 := ℂ) G *ᵥ ballLt G x (j + 1)
      = (cval G x (j + 1) : ℂ) • ballLt G x (j + 2)
        + ((aval G x j : ℂ) - cval G x (j + 1) + cval G x j) • ballLt G x (j + 1)
        + (bval G x j : ℂ) • ballLt G x j := by
  obtain ⟨zj, hzj⟩ := hj
  have hk : cval G x j + aval G x j + bval G x j = k := by
    rw [cval_add_aval_add_bval hdr hzj, hreg]
  ext z
  rw [adj_mulVec_ballLt_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ballLt]
  have hdz : ∀ u, G.Adj z u →
      G.dist x u = G.dist x z ∨ G.dist x u = G.dist x z + 1 ∨
        G.dist x u = G.dist x z - 1 :=
    fun u hadj => hadj.diff_dist_adj
  rcases Nat.lt_or_ge (G.dist x z) j with h1 | h1
  · -- `∂(x,z) < j`: all neighbours of `z` are in the ball
    have hset : (Finset.univ.filter fun u => G.Adj z u ∧ G.dist x u < j + 1)
        = Finset.univ.filter fun u => G.Adj z u := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.1
      · intro hadj
        refine ⟨hadj, ?_⟩
        rcases hdz u hadj with h | h | h <;> omega
    have hcard : (Finset.univ.filter fun u => G.Adj z u).card = k := by
      rw [← hreg z, valency]
      congr 1
      ext u
      simp
    rw [hset, hcard, if_pos (by omega), if_pos (by omega), if_pos h1, ← hk]
    push_cast
    ring
  · rcases Nat.lt_or_ge j (G.dist x z) with h2 | h2
    · rcases Nat.lt_or_ge (j + 1) (G.dist x z) with h3 | h3
      · -- `∂(x,z) ≥ j + 2`: no neighbour in the ball
        have hcard : (Finset.univ.filter fun u => G.Adj z u ∧ G.dist x u < j + 1).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro u - ⟨hadj, hu⟩
          rcases hdz u hadj with h | h | h <;> omega
        rw [hcard, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        simp
      · -- `∂(x,z) = j + 1`
        have hzj1 : G.dist x z = j + 1 := by omega
        have hcard : (Finset.univ.filter fun u => G.Adj z u ∧ G.dist x u < j + 1).card
            = cnum G x z (j + 1) := by
          rw [cnum, Finset.card_filter, Finset.card_filter]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hadj : G.Adj z u
          · have := hdz u hadj
            simp only [hadj, true_and, and_true]
            split_ifs <;> omega
          · simp [hadj]
        rw [hcard, ← cval_eq_cnum hdr hzj1, if_pos (by omega), if_neg (by omega),
          if_neg (by omega)]
        ring
    · -- `∂(x,z) = j`
      have hzj' : G.dist x z = j := by omega
      have hcard : (Finset.univ.filter fun u => G.Adj z u ∧ G.dist x u < j + 1).card
          = cnum G x z j + anum G x z j := by
        rw [cnum, anum, Finset.card_filter, Finset.card_filter, Finset.card_filter,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hadj : G.Adj z u
        · have := hdz u hadj
          simp only [hadj, true_and, and_true]
          split_ifs <;> omega
        · simp [hadj]
      rw [hcard, ← cval_eq_cnum hdr hzj', ← aval_eq_anum hdr hzj', if_pos (by omega),
        if_pos (by omega), if_neg (by omega)]
      push_cast
      ring

/-- `Ãᵢ = A₀ + A₁ + ⋯ + Aᵢ` (proof of Theorem 16.1). -/
def tildeDist (G : SimpleGraph X) (i : ℕ) : Matrix X X ℂ :=
  ∑ h ∈ Finset.range (i + 1), distMatrix (𝕜 := ℂ) G h

theorem tildeDist_apply (i : ℕ) (u v : X) :
    tildeDist G i u v = ballLt G v (i + 1) u := by
  simp only [tildeDist, Matrix.sum_apply, distMatrix_apply, ballLt]
  rw [Finset.sum_ite_eq, SimpleGraph.dist_comm]
  simp [Finset.mem_range]

/-- `(A Ãᵢ)_{uv} = (A·Ãᵢ v̂)_u`. -/
theorem adj_mul_tildeDist_apply (i : ℕ) (u v : X) :
    (adj (𝕜 := ℂ) G * tildeDist G i) u v = (adj (𝕜 := ℂ) G *ᵥ ballLt G v (i + 1)) u := by
  simp only [Matrix.mul_apply, mulVec, dotProduct, tildeDist_apply]

/-- **Claim 1 (proof of Theorem 16.1)**, `i = 0`:
`AÃ₀ = c₁Ã₁ + (a₀ - c₁ + c₀)Ã₀` (with `Ã₋₁ = O`). -/
theorem adj_mul_tildeDist_zero (hdr : IsDistanceRegular G)
    (hbi : IntersectionNumbersIndependent G) (x : X) :
    adj (𝕜 := ℂ) G * tildeDist G 0
      = (cval G x 1 : ℂ) • tildeDist G 1
        + ((aval G x 0 : ℂ) - cval G x 1 + cval G x 0) • tildeDist G 0 := by
  have hreg := valency_eq_of_indep hdr hbi x
  ext u v
  rw [adj_mul_tildeDist_apply,
    adj_mulVec_ballLt (hdr v) hreg (j := 0) ⟨v, SimpleGraph.dist_self⟩]
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    tildeDist_apply, ballLt_zero, Pi.zero_apply, mul_zero, add_zero]
  rw [(hbi v x 1).2.2, (hbi v x 0).2.1, (hbi v x 0).2.2]

/-- **Claim 1 (proof of Theorem 16.1)**, `1 ≤ i ≤ D`:
`AÃᵢ = c_{i+1}Ã_{i+1} + (aᵢ - c_{i+1} + cᵢ)Ãᵢ + bᵢÃ_{i-1}`.
The notes state it for `0 ≤ i ≤ D - 1`; it holds as long as the `i`-th sphere is
nonempty (`i ≤ D`).  Written with `i + 1` in place of `i`. -/
theorem adj_mul_tildeDist_succ (hG : G.Connected) (hdr : IsDistanceRegular G)
    (hbi : IntersectionNumbersIndependent G) (x : X) {i : ℕ}
    (hi : ∃ z, G.dist x z = i + 1) :
    adj (𝕜 := ℂ) G * tildeDist G (i + 1)
      = (cval G x (i + 2) : ℂ) • tildeDist G (i + 2)
        + ((aval G x (i + 1) : ℂ) - cval G x (i + 2) + cval G x (i + 1)) • tildeDist G (i + 1)
        + (bval G x (i + 1) : ℂ) • tildeDist G i := by
  have hreg := valency_eq_of_indep hdr hbi x
  ext u v
  rw [adj_mul_tildeDist_apply,
    adj_mulVec_ballLt (hdr v) hreg (j := i + 1) (exists_dist_eq_of_indep hG hdr hbi hi)]
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    tildeDist_apply]
  rw [(hbi v x (i + 1 + 1)).2.2, (hbi v x (i + 1)).2.1, (hbi v x (i + 1)).2.2,
    (hbi v x (i + 1)).1]

/-! ## Algebraic integers -/

/-- An eigenvalue of an integral matrix is an algebraic integer (the remark in the
proof of Theorem 16.1 and the review in Lecture 17). -/
theorem isIntegral_of_intMatrix_mulVec_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℤ) {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (h : M.map (Int.castRingHom ℂ) *ᵥ v = μ • v) : IsIntegral ℤ μ := by
  refine ⟨M.charpoly, Matrix.charpoly_monic M, ?_⟩
  have hdet : (Matrix.scalar n μ - M.map (Int.castRingHom ℂ)).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, h]
    ext i
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  rw [← Polynomial.eval_map, algebraMap_int_eq, ← Matrix.charpoly_map, Matrix.eval_charpoly,
    hdet]

/-- The adjacency matrix with integer entries. -/
def adjInt (G : SimpleGraph X) : Matrix X X ℤ := Matrix.of fun u v => if G.Adj u v then 1 else 0

/-- `E*ᵢ(x)` with integer entries. -/
def subconstInt (G : SimpleGraph X) (x : X) (i : ℕ) : Matrix X X ℤ :=
  diagonal fun y => if G.dist x y = i then 1 else 0

theorem adjInt_map : (adjInt G).map (Int.castRingHom ℂ) = adj (𝕜 := ℂ) G := by
  ext u v
  simp only [adjInt, Matrix.map_apply, Matrix.of_apply, adj_apply]
  split_ifs <;> simp

theorem subconstInt_map (x : X) (i : ℕ) :
    (subconstInt G x i).map (Int.castRingHom ℂ) = subconst (𝕜 := ℂ) G x i := by
  ext u v
  simp only [subconstInt, Matrix.map_apply, subconst_apply, diagonal_apply]
  split_ifs <;> simp

/-! ## The scalars `γᵢ` and the algebra of the proof -/

/-- **(16.1)**  `γᵢ = c₂c₃⋯c_{i+1} b₂b₃⋯b_{i+1} γ₀ / (x₁x₂⋯xᵢ)` for given sequences
`c`, `b`, `x` and a given `γ₀`. -/
def endpointGamma (c b xs : ℕ → ℂ) (γ₀ : ℂ) (i : ℕ) : ℂ :=
  (∏ j ∈ Finset.range i, c (j + 2) * b (j + 2)) * γ₀ / ∏ j ∈ Finset.range i, xs (j + 1)

theorem endpointGamma_zero (c b xs : ℕ → ℂ) (γ₀ : ℂ) : endpointGamma c b xs γ₀ 0 = γ₀ := by
  simp [endpointGamma]

/-- `γ_{i+1} = c_{i+2}b_{i+2}γᵢ / x_{i+1}` (no hypothesis: `·/0 = 0`). -/
theorem endpointGamma_succ (c b xs : ℕ → ℂ) (γ₀ : ℂ) (i : ℕ) :
    endpointGamma c b xs γ₀ (i + 1)
      = c (i + 2) * b (i + 2) * endpointGamma c b xs γ₀ i / xs (i + 1) := by
  simp only [endpointGamma, Finset.prod_range_succ]
  ring

/-- The algebraic part of the proof of Theorem 16.1.  The sequences
`α m = ⟨w_{m-1}, B_{m-1}⟩` and `β m = ⟨w_{m-1}, B_m⟩` satisfy the four evaluations of
`⟨Awᵢ, Bⱼ⟩ = ⟨wᵢ, ABⱼ⟩` at `i = j-2, j-1, j, j+1`; from these, (xi) and (ai) follow. -/
theorem endpointOne_algebra {c b aD a xs α β : ℕ → ℂ} {d : ℕ}
    (hc1 : c 1 = 1)
    (hcne : ∀ j, 1 ≤ j → j ≤ d + 1 → c j ≠ 0)
    (hxne : ∀ j, 1 ≤ j → j ≤ d → xs j ≠ 0) (hxd : xs (d + 1) = 0)
    (hα1 : α 1 ≠ 0) (hβ1 : β 1 = (a 0 + 1) * α 1)
    (Fb : ∀ i, 1 ≤ i → i ≤ d → a i * α (i + 1) + xs i * β i
        = c (i + 1) * β (i + 1) + (aD i - c (i + 1) + c i) * α (i + 1))
    (Fa : ∀ i, i ≤ d → α (i + 2) + a i * β (i + 1)
        = (aD (i + 1) - c (i + 2) + c (i + 1)) * β (i + 1) + b (i + 1) * α (i + 1))
    (Fc : ∀ i, i + 1 ≤ d → β (i + 2) = b (i + 2) * β (i + 1))
    (Fd : ∀ i, i + 1 ≤ d → xs (i + 1) * α (i + 1) = c (i + 1) * α (i + 2))
    (hαd : α (d + 2) = 0) :
    (∀ i, i ≤ d → xs (i + 1) = c (i + 1) * b (i + 1)
        + endpointGamma c b xs (a 0 + 1) i * (aD (i + 1) + c (i + 1) - c (i + 2) - a i)) ∧
    (∀ i, i + 1 ≤ d → a (i + 1) = endpointGamma c b xs (a 0 + 1) (i + 1)
        - endpointGamma c b xs (a 0 + 1) i + aD (i + 1) + c (i + 1) - c (i + 2)) := by
  set γ₀ := a 0 + 1 with hγ₀
  set α₁ := α 1 with hα₁
  set P : ℕ → ℂ := fun n => ∏ j ∈ Finset.range n, xs (j + 1) with hPdef
  set C : ℕ → ℂ := fun n => ∏ j ∈ Finset.range n, c (j + 1) with hCdef
  set Bp : ℕ → ℂ := fun n => ∏ j ∈ Finset.range n, b (j + 2) with hBpdef
  set Cc : ℕ → ℂ := fun n => ∏ j ∈ Finset.range n, c (j + 2) with hCcdef
  have hPs : ∀ n, P (n + 1) = P n * xs (n + 1) := fun n => Finset.prod_range_succ _ _
  have hCs : ∀ n, C (n + 1) = C n * c (n + 1) := fun n => Finset.prod_range_succ _ _
  have hBps : ∀ n, Bp (n + 1) = Bp n * b (n + 2) := fun n => Finset.prod_range_succ _ _
  have hCcs : ∀ n, Cc (n + 1) = Cc n * c (n + 2) := fun n => Finset.prod_range_succ _ _
  have hCC : ∀ n, C (n + 1) = Cc n := by
    intro n
    simp only [hCdef, hCcdef]
    rw [Finset.prod_range_succ', hc1, mul_one]
  have hγ : ∀ n, endpointGamma c b xs γ₀ n = Cc n * Bp n * γ₀ / P n := by
    intro n
    simp only [endpointGamma, hPdef, hCcdef, hBpdef, Finset.prod_mul_distrib]
  have hP : ∀ n, n ≤ d → P n ≠ 0 := by
    intro n hn
    simp only [hPdef]
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    rw [Finset.mem_range] at hj
    exact hxne (j + 1) (by omega) (by omega)
  have hγP : ∀ n, n ≤ d → endpointGamma c b xs γ₀ n * P n = Cc n * Bp n * γ₀ := by
    intro n hn
    rw [hγ n, div_mul_cancel₀ _ (hP n hn)]
  -- closed forms for `β` and `α`
  have hB : ∀ n, n ≤ d → β (n + 1) = Bp n * γ₀ * α₁ := by
    intro n
    induction n with
    | zero => intro _; simp only [hBpdef, Finset.range_zero, Finset.prod_empty, one_mul]; exact hβ1
    | succ n ih =>
      intro hn
      rw [show n + 1 + 1 = n + 2 by omega, Fc n hn, ih (by omega), hBps]
      ring
  have hA : ∀ n, n ≤ d + 1 → α (n + 1) * C n = P n * α₁ := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [hCdef, hPdef, hα₁]
    | succ n ih =>
      intro hn
      rw [show n + 1 + 1 = n + 2 by omega]
      rcases Nat.lt_or_ge n d with hnd | hnd
      · have h1 := Fd n (by omega)
        have h2 := ih (by omega)
        rw [hCs, hPs]
        linear_combination (C n) * h1.symm + xs (n + 1) * h2
      · have hnd' : n = d := by omega
        subst hnd'
        rw [hαd, hPs, hxd]
        ring
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · -- (xi)
    have hPi := hP i hi
    have key : xs (i + 1) * (P i * α₁)
        = (c (i + 1) * b (i + 1) + endpointGamma c b xs γ₀ i
            * (aD (i + 1) + c (i + 1) - c (i + 2) - a i)) * (P i * α₁) := by
      have e1 := hPs i
      have e2 := hCs i
      have e3 := hCC i
      have e4 := hA (i + 1) (by omega)
      rw [show i + 1 + 1 = i + 2 by omega] at e4
      have e5 := hA i (by omega)
      have e6 := hB i hi
      have e7 := hγP i hi
      have hF := Fa i hi
      linear_combination (C (i + 1)) * hF - α₁ * e1 - e4 + c (i + 1) * b (i + 1) * e5
        + b (i + 1) * α (i + 1) * e2
        - (aD (i + 1) - c (i + 2) + c (i + 1) - a i) * α₁ * e7
        + Cc i * (aD (i + 1) - c (i + 2) + c (i + 1) - a i) * e6
        + β (i + 1) * (aD (i + 1) - c (i + 2) + c (i + 1) - a i) * e3
    exact mul_right_cancel₀ (mul_ne_zero hPi hα1) key
  · -- (ai)
    have hPi := hP (i + 1) hi
    have key : a (i + 1) * (P (i + 1) * α₁)
        = (endpointGamma c b xs γ₀ (i + 1) - endpointGamma c b xs γ₀ i + aD (i + 1)
            + c (i + 1) - c (i + 2)) * (P (i + 1) * α₁) := by
      have e1 := hPs i
      have e2 := hCC i
      have e3 := hCcs i
      have e4 := hA (i + 1) (by omega)
      have e6 := hB i (by omega)
      have e6' := hB (i + 1) hi
      have e7 := hγP i (by omega)
      have e7' := hγP (i + 1) hi
      have hF := Fb (i + 1) (by omega) hi
      rw [show i + 1 + 1 = i + 2 by omega] at e4 e6' hF
      linear_combination (C (i + 1)) * hF + C (i + 1) * c (i + 2) * e6'
        + (c (i + 2) * Bp (i + 1) * γ₀ * α₁ - xs (i + 1) * Bp i * γ₀ * α₁) * e2
        - α₁ * e7' - Bp (i + 1) * γ₀ * α₁ * e3 - C (i + 1) * xs (i + 1) * e6
        + endpointGamma c b xs γ₀ i * α₁ * e1 + xs (i + 1) * α₁ * e7
        - (a (i + 1) - (aD (i + 1) - c (i + 2) + c (i + 1))) * e4
    exact mul_right_cancel₀ (mul_ne_zero hPi hα1) key


/-! ## Theorem 16.1 -/

/-- The standing hypotheses of **Theorem 16.1** (`endpoint1`): `Γ` is a connected
distance-regular graph (distance-regular with respect to every vertex, with intersection
numbers independent of the base vertex), `x` is a vertex, and `W` is a thin irreducible
`T(x)`-module with endpoint `1` and diameter `d`, whose parameters are `aᵢ(W) = a i` and
`xᵢ(W) = xs i` (Lemma 9.1).  The notes also assume `D ≥ 2` and `d ∈ {D-2, D-1}`; neither
is needed for the statements below. -/
structure EndpointOneHyp (G : SimpleGraph X) (x : X) (W : Submodule ℂ (X → ℂ)) (d : ℕ)
    (a xs : ℕ → ℂ) : Prop where
  connected : G.Connected
  distReg : IsDistanceRegular G
  indep : IntersectionNumbersIndependent G
  stable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W
  irred : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W
  thin : ThinModule (𝕜 := ℂ) G x W
  endpoint : IsEndpoint (𝕜 := ℂ) G x W 1
  diam : IsDiameter (𝕜 := ℂ) G x W 1 d
  hasA : HasThinA G x W 1 a
  hasX : HasThinX G x W 1 xs

/-- **(16.1)** for the module `W`: `γᵢ = c₂⋯c_{i+1} b₂⋯b_{i+1} γ₀ / (x₁(W)⋯xᵢ(W))` with
`γ₀ = a₀(W) + 1`, the intersection numbers taken at `x`. -/
def endpointOneGamma (G : SimpleGraph X) (x : X) (a xs : ℕ → ℂ) (i : ℕ) : ℂ :=
  endpointGamma (fun j => (cval G x j : ℂ)) (fun j => (bval G x j : ℂ)) xs (a 0 + 1) i

theorem endpointOneGamma_zero (G : SimpleGraph X) (x : X) (a xs : ℕ → ℂ) :
    endpointOneGamma G x a xs 0 = a 0 + 1 :=
  endpointGamma_zero _ _ _ _

theorem endpointOneGamma_succ (G : SimpleGraph X) (x : X) (a xs : ℕ → ℂ) (i : ℕ) :
    endpointOneGamma G x a xs (i + 1)
      = (cval G x (i + 2) : ℂ) * bval G x (i + 2) * endpointOneGamma G x a xs i / xs (i + 1) :=
  endpointGamma_succ _ _ _ _ i

/-- The shifted sequence `v₀ = 0`, `v_{i+1} = wᵢ`. -/
def shiftVec (w : ℕ → X → ℂ) : ℕ → X → ℂ
  | 0 => 0
  | (i + 1) => w i

@[simp] theorem shiftVec_zero (w : ℕ → X → ℂ) : shiftVec w 0 = 0 := rfl
@[simp] theorem shiftVec_succ (w : ℕ → X → ℂ) (i : ℕ) : shiftVec w (i + 1) = w i := rfl

/-- A vector fixed by `E*ⱼ(x)` vanishes off the `j`-th sphere. -/
theorem eq_zero_of_subconst_mulVec_self {x : X} {v : X → ℂ} {j : ℕ}
    (hv : subconst (𝕜 := ℂ) G x j *ᵥ v = v) {z : X} (hz : G.dist x z ≠ j) : v z = 0 := by
  have h := congrFun hv z
  rw [subconst, Matrix.mulVec_diagonal, if_neg hz, zero_mul] at h
  exact h.symm

/-- `(Au) ⬝ v = u ⬝ (Av)`: `A` is symmetric. -/
theorem adj_mulVec_dotProduct (u v : X → ℂ) :
    (adj (𝕜 := ℂ) G *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (adj (𝕜 := ℂ) G *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, adj_transpose]

namespace EndpointOneHyp

variable {x : X} {W : Submodule ℂ (X → ℂ)} {d : ℕ} {a xs : ℕ → ℂ}

/-- `x_{d+1}(W) = 0`: `E*_{d+2}W = 0`. -/
theorem x_succ_diam (h : EndpointOneHyp G x W d a xs) : xs (d + 1) = 0 := by
  obtain ⟨w₀, hw₀, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.endpoint.1
  obtain ⟨hne, hmem, -, -, -, -⟩ :=
    thin_module_structure h.stable h.irred h.thin h.endpoint h.diam h.hasA h.hasX hw₀ hw₀ne
  set w : X → ℂ := thinVec G x 1 w₀ d with hw
  have hwW : w ∈ W := thinVec_mem_W h.stable hw₀ d
  have hAw : adj (𝕜 := ℂ) G *ᵥ w ∈ W := h.stable _ (adj_mem_subconstituentAlgebra G x) w hwW
  have hbot : subconstImage (𝕜 := ℂ) G x (1 + (d + 1)) W = ⊥ := by
    by_contra hne'
    have := (h.diam.2 _ hne').2
    omega
  have hz : subconst (𝕜 := ℂ) G x (1 + (d + 1)) *ᵥ (adj (𝕜 := ℂ) G *ᵥ w) = 0 := by
    have hm : subconst (𝕜 := ℂ) G x (1 + (d + 1)) *ᵥ (adj (𝕜 := ℂ) G *ᵥ w)
        ∈ subconstImage (𝕜 := ℂ) G x (1 + (d + 1)) W := mem_matImage.2 ⟨_, hAw, rfl⟩
    rw [hbot] at hm
    simpa using hm
  have hmem' : w ∈ subconstImage (𝕜 := ℂ) G x (1 + (d + 1) - 1) W := by
    rw [show 1 + (d + 1) - 1 = 1 + d by omega]
    exact hmem d
  have hX := h.hasX (d + 1) w (by omega) hmem'
  rw [hz, Matrix.mulVec_zero, Matrix.mulVec_zero] at hX
  have hwne : w ≠ 0 := hne d le_rfl
  exact (smul_eq_zero.1 hX.symm).resolve_right hwne

/-- `xᵢ(W) ≠ 0` for `1 ≤ i ≤ d` (indeed `xᵢ(W) > 0`, Lemma 9.1). -/
theorem x_ne_zero (h : EndpointOneHyp G x W d a xs) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ d) :
    xs i ≠ 0 := by
  obtain ⟨w₀, hw₀, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.endpoint.1
  obtain ⟨-, hpos⟩ :=
    thin_parameters_real h.stable h.irred h.thin h.endpoint h.diam h.hasA h.hasX hw₀ hw₀ne
  obtain ⟨r, hr, hxr⟩ := hpos i hi1 hi
  rw [hxr]
  exact_mod_cast hr.ne'

/-- The core of the proof of **Theorem 16.1**: the recurrences (xi) and (ai). -/
theorem recurrences (h : EndpointOneHyp G x W d a xs) :
    (∀ i, i ≤ d → xs (i + 1) = (cval G x (i + 1) : ℂ) * bval G x (i + 1)
        + endpointOneGamma G x a xs i
          * ((aval G x (i + 1) : ℂ) + cval G x (i + 1) - cval G x (i + 2) - a i)) ∧
    (∀ i, i + 1 ≤ d → a (i + 1) = endpointOneGamma G x a xs (i + 1)
        - endpointOneGamma G x a xs i + aval G x (i + 1) + cval G x (i + 1)
        - cval G x (i + 2)) := by
  have hG := h.connected
  have hdr := h.distReg
  have hbi := h.indep
  obtain ⟨w₀, hw₀, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.endpoint.1
  obtain ⟨hne, hmem, hzero, -, hA0, hAi⟩ :=
    thin_module_structure h.stable h.irred h.thin h.endpoint h.diam h.hasA h.hasX hw₀ hw₀ne
  set w : ℕ → X → ℂ := fun i => thinVec G x 1 w₀ i with hwdef
  -- supports of the `wᵢ`
  have hwsupp : ∀ i z, w i z ≠ 0 → G.dist x z = i + 1 := by
    intro i z hz
    by_contra hcon
    exact hz (eq_zero_of_subconst_mulVec_self (subconst_mulVec_self (hmem i)) (by omega))
  have hw0 : w 0 = w₀ := by
    simp only [hwdef, thinVec, Nat.add_zero, pow_zero, Matrix.one_mulVec]
    exact subconst_mulVec_self hw₀
  -- the vertex `y`
  obtain ⟨y, hy⟩ : ∃ y, w₀ y ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hw₀ne (funext hcon)
  have hxy1 : G.dist x y = 1 := by
    have := hwsupp 0 y (by rw [hw0]; exact hy)
    omega
  have hxy : G.Adj x y := SimpleGraph.dist_eq_one_iff_adj.1 hxy1
  -- regularity and nonempty spheres
  have hreg := valency_eq_of_indep hdr hbi x
  have hsph : ∀ j, j ≤ d + 1 → ∃ z, G.dist x z = j := by
    intro j hj
    obtain ⟨z, hz⟩ : ∃ z, w d z ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hne d le_rfl (funext hcon)
    exact exists_dist_eq_of_le hG (hwsupp d z hz) (by omega)
  -- the vectors `N j = B_{j-1}`
  set N : ℕ → X → ℂ := fun j => ballLt G x j - ballLt G y j with hNdef
  have hNsupp : ∀ j z, N j z ≠ 0 → G.dist x z + 1 = j ∨ G.dist x z = j := by
    intro j z hz
    have hd := hxy.diff_dist_adj (u := z)
    rw [SimpleGraph.dist_comm (u := z), SimpleGraph.dist_comm (u := z)] at hd
    simp only [hNdef, Pi.sub_apply, ballLt] at hz
    split_ifs at hz with h1 h2 h2 <;> first | omega | (exfalso; simp at hz)
  have hNrec : ∀ j, j ≤ d + 1 → adj (𝕜 := ℂ) G *ᵥ N (j + 1)
      = (cval G x (j + 1) : ℂ) • N (j + 2)
        + ((aval G x j : ℂ) - cval G x (j + 1) + cval G x j) • N (j + 1)
        + (bval G x j : ℂ) • N j := by
    intro j hj
    have hx' := adj_mulVec_ballLt (hdr x) hreg (hsph j hj)
    have hy' := adj_mulVec_ballLt (hdr y) hreg (exists_dist_eq_of_indep hG hdr hbi (hsph j hj))
    rw [(hbi y x (j + 1)).2.2, (hbi y x j).2.1, (hbi y x j).2.2, (hbi y x j).1] at hy'
    simp only [hNdef, Matrix.mulVec_sub, hx', hy', smul_sub]
    abel
  -- the shifted vectors and the recurrence for `A`
  set v : ℕ → X → ℂ := shiftVec w with hvdef
  have hvrec : ∀ i, i ≤ d → adj (𝕜 := ℂ) G *ᵥ v (i + 1)
      = v (i + 2) + a i • v (i + 1) + xs i • v i := by
    intro i hi
    rcases i with _ | n
    · simp only [hvdef, shiftVec_succ, shiftVec_zero, smul_zero, add_zero]
      exact hA0
    · simp only [hvdef, shiftVec_succ]
      have := hAi (n + 1) (by omega) hi
      rw [show n + 1 - 1 = n by omega] at this
      exact this
  -- the pairings
  set q : ℕ → ℕ → ℂ := fun i j => v i ⬝ᵥ N j with hqdef
  have hqsupp : ∀ i j, j ≠ i → j ≠ i + 1 → q i j = 0 := by
    intro i j h1 h2
    simp only [hqdef, dotProduct]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_contra hz
    obtain ⟨hvz, hNz⟩ := mul_ne_zero_iff.1 hz
    rcases i with _ | i
    · exact hvz (by simp [hvdef])
    · have h3 := hwsupp i z (by simpa [hvdef] using hvz)
      rcases hNsupp j z hNz with h4 | h4 <;> omega
  have hstar : ∀ i j, i ≤ d → j ≤ d + 1 →
      q (i + 2) (j + 1) + a i * q (i + 1) (j + 1) + xs i * q i (j + 1)
        = cval G x (j + 1) * q (i + 1) (j + 2)
          + ((aval G x j : ℂ) - cval G x (j + 1) + cval G x j) * q (i + 1) (j + 1)
          + bval G x j * q (i + 1) j := by
    intro i j hi hj
    have h1 : q (i + 2) (j + 1) + a i * q (i + 1) (j + 1) + xs i * q i (j + 1)
        = (adj (𝕜 := ℂ) G *ᵥ v (i + 1)) ⬝ᵥ N (j + 1) := by
      rw [hvrec i hi]
      simp only [hqdef, add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [h1, adj_mulVec_dotProduct, hNrec j hj]
    simp only [hqdef, dotProduct_add, dotProduct_smul, smul_eq_mul]
  -- the numbers `c₀, c₁, a₀`
  have hc0 : cval G x 0 = 0 := cval_zero G x
  have hc1 : cval G x 1 = 1 := cval_one hG (hdr x) hxy1
  have ha0 : aval G x 0 = 0 := aval_zero hG (hdr x)
  -- the hypotheses of the algebraic lemma
  have hq0 : ∀ j, q 0 j = 0 := fun j => by simp [hqdef, hvdef]
  have hα1 : q 1 1 ≠ 0 := by
    have hN1 : N 1 = Pi.single x 1 - Pi.single y 1 := by
      simp only [hNdef, ballLt_one hG]
    have hwx : w₀ x = 0 := by
      have := hwsupp 0 x
      rw [hw0] at this
      by_contra hc
      have := this hc
      simp at this
    simp only [hqdef, hvdef, shiftVec_succ, hN1, dotProduct_sub, _root_.dotProduct_single, mul_one]
    rw [hw0, hwx, zero_sub, neg_ne_zero]
    exact hy
  have hβ1 : q 1 2 = (a 0 + 1) * q 1 1 := by
    have := hstar 0 0 (Nat.zero_le d) (by omega)
    rw [hqsupp 2 1 (by omega) (by omega), hq0, hqsupp 1 0 (by omega) (by omega), hc0, hc1,
      ha0] at this
    push_cast at this
    linear_combination -this
  have hcne : ∀ j, 1 ≤ j → j ≤ d + 1 → (cval G x j : ℂ) ≠ 0 := by
    intro j hj1 hj
    obtain ⟨z, hz⟩ := hsph j hj
    exact_mod_cast cval_ne_zero_of_dist hG (hdr x) hj1 hz
  have hαd : q (d + 2) (d + 2) = 0 := by
    simp only [hqdef, hvdef, shiftVec_succ]
    rw [show w (d + 1) = 0 from hzero (d + 1) (by omega), zero_dotProduct]
  have hmain := endpointOne_algebra (c := fun j => (cval G x j : ℂ))
    (b := fun j => (bval G x j : ℂ)) (aD := fun j => (aval G x j : ℂ)) (a := a) (xs := xs)
    (α := fun m => q m m) (β := fun m => q m (m + 1)) (d := d)
    (by simp [hc1]) hcne (fun j hj1 hj => h.x_ne_zero hj1 hj) h.x_succ_diam hα1 hβ1
    (fun i hi1 hi => by
      have := hstar i i (by omega) (by omega)
      rw [hqsupp (i + 2) (i + 1) (by omega) (by omega),
        hqsupp (i + 1) i (by omega) (by omega)] at this
      linear_combination this)
    (fun i hi => by
      have := hstar i (i + 1) hi (by omega)
      rw [hqsupp i (i + 1 + 1) (by omega) (by omega),
        hqsupp (i + 1) (i + 1 + 2) (by omega) (by omega)] at this
      linear_combination this)
    (fun i hi => by
      have := hstar i (i + 2) (by omega) (by omega)
      rw [hqsupp (i + 1) (i + 2 + 1) (by omega) (by omega),
        hqsupp i (i + 2 + 1) (by omega) (by omega),
        hqsupp (i + 1) (i + 2 + 2) (by omega) (by omega)] at this
      linear_combination this)
    (fun i hi => by
      have := hstar (i + 1) i hi (by omega)
      rw [hqsupp (i + 1 + 2) (i + 1) (by omega) (by omega),
        hqsupp (i + 1 + 1) (i + 1) (by omega) (by omega),
        hqsupp (i + 1 + 1) i (by omega) (by omega)] at this
      linear_combination this)
    hαd
  exact hmain

end EndpointOneHyp

variable {x : X} {W : Submodule ℂ (X → ℂ)} {d : ℕ} {a xs : ℕ → ℂ}

/-- **Theorem 16.1 (ii), (xi)** (`endpoint1`).
`xᵢ(W) = cᵢbᵢ + γ_{i-1}(aᵢ + cᵢ - c_{i+1} - a_{i-1}(W))` for `1 ≤ i ≤ d + 1`.
(The notes: `1 ≤ i ≤ D - 1`; this range contains it since `d ≥ D - 2`.) -/
theorem endpoint1_xi (h : EndpointOneHyp G x W d a xs) {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i ≤ d + 1) :
    xs i = (cval G x i : ℂ) * bval G x i
      + endpointOneGamma G x a xs (i - 1)
        * ((aval G x i : ℂ) + cval G x i - cval G x (i + 1) - a (i - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  simpa using h.recurrences.1 n (by omega)

/-- **Theorem 16.1 (ii), (ai)** (`endpoint1`).
`aᵢ(W) = γᵢ - γ_{i-1} + aᵢ + cᵢ - c_{i+1}` for `1 ≤ i ≤ d`. -/
theorem endpoint1_ai (h : EndpointOneHyp G x W d a xs) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ d) :
    a i = endpointOneGamma G x a xs i - endpointOneGamma G x a xs (i - 1)
      + aval G x i + cval G x i - cval G x (i + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  simpa using h.recurrences.2 n (by omega)

/-- `x_{d+1}(W) = 0`. -/
theorem endpoint1_x_succ_diam (h : EndpointOneHyp G x W d a xs) : xs (d + 1) = 0 :=
  h.x_succ_diam

/-- `xᵢ(W) ≠ 0` for `1 ≤ i ≤ d`. -/
theorem endpoint1_x_ne_zero (h : EndpointOneHyp G x W d a xs) {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i ≤ d) : xs i ≠ 0 :=
  h.x_ne_zero hi1 hi

/-- `γ₀ = a₀(W) + 1` (in the notes this is proved for `γ₀ = ⟨w₀,B₁⟩/⟨w₀,B₀⟩`; here it is
the definition, and the identity `⟨w₀,B₁⟩ = (a₀(W)+1)⟨w₀,B₀⟩` is `hβ1` in the proof). -/
theorem endpoint1_gamma_zero : endpointOneGamma G x a xs 0 = a 0 + 1 :=
  endpointOneGamma_zero G x a xs

/-! ### The first step, in explicit form (used in Lectures 39–40) -/

/-- `x₁(W) = b₁ + γ₀(a₁ + 2 - c₂) - γ₀²`, with `γ₀ = a₀(W) + 1`. -/
theorem endpoint1_x_one (h : EndpointOneHyp G x W d a xs) :
    xs 1 = (bval G x 1 : ℂ) + (a 0 + 1) * ((aval G x 1 : ℂ) + 2 - cval G x 2)
      - (a 0 + 1) ^ 2 := by
  have h1 := endpoint1_xi h (i := 1) le_rfl (by omega)
  obtain ⟨w₀, hw₀, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.endpoint.1
  have hc1 : cval G x 1 = 1 := by
    obtain ⟨hne, hmem, -, -, -, -⟩ :=
      thin_module_structure h.stable h.irred h.thin h.endpoint h.diam h.hasA h.hasX hw₀ hw₀ne
    obtain ⟨y, hy⟩ : ∃ y, w₀ y ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hw₀ne (funext hcon)
    have hy1 : G.dist x y = 1 := by
      by_contra hc
      exact hy (eq_zero_of_subconst_mulVec_self (subconst_mulVec_self hw₀) hc)
    exact cval_one h.connected (h.distReg x) hy1
  rw [h1, hc1]
  simp only [Nat.sub_self, endpointOneGamma_zero, Nat.cast_one]
  ring

/-- The denominator `b₁ + γ₀(a₁ + 2 - c₂) - γ₀²` of `γ₁` is `x₁(W)`, hence nonzero as soon
as `d ≥ 1` (the only case where `γ₁` is used). -/
theorem endpoint1_x_one_ne_zero (h : EndpointOneHyp G x W d a xs) (hd : 1 ≤ d) :
    (bval G x 1 : ℂ) + (a 0 + 1) * ((aval G x 1 : ℂ) + 2 - cval G x 2) - (a 0 + 1) ^ 2 ≠ 0 := by
  rw [← endpoint1_x_one h]
  exact h.x_ne_zero le_rfl hd

/-- `γ₁ = c₂b₂γ₀ / (b₁ + γ₀(a₁ + 2 - c₂) - γ₀²)`. -/
theorem endpoint1_gamma_one (h : EndpointOneHyp G x W d a xs) :
    endpointOneGamma G x a xs 1
      = (cval G x 2 : ℂ) * bval G x 2 * (a 0 + 1)
        / ((bval G x 1 : ℂ) + (a 0 + 1) * ((aval G x 1 : ℂ) + 2 - cval G x 2)
          - (a 0 + 1) ^ 2) := by
  rw [← endpoint1_x_one h, endpointOneGamma_succ, endpointOneGamma_zero]

/-- `a₁(W) = γ₁ - γ₀ + a₁ + 1 - c₂` (for `d ≥ 1`). -/
theorem endpoint1_a_one (h : EndpointOneHyp G x W d a xs) (hd : 1 ≤ d) :
    a 1 = endpointOneGamma G x a xs 1 - (a 0 + 1) + aval G x 1 + 1 - cval G x 2 := by
  have h1 := endpoint1_ai h (i := 1) le_rfl hd
  have hc1 : (cval G x 1 : ℂ) = 1 := by
    have := endpoint1_x_one h
    obtain ⟨w₀, hw₀, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.endpoint.1
    obtain ⟨y, hy⟩ : ∃ y, w₀ y ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hw₀ne (funext hcon)
    have hy1 : G.dist x y = 1 := by
      by_contra hc
      exact hy (eq_zero_of_subconst_mulVec_self (subconst_mulVec_self hw₀) hc)
    exact_mod_cast cval_one h.connected (h.distReg x) hy1
  rw [h1, hc1]
  simp only [Nat.sub_self, endpointOneGamma_zero]

/-! ## Further consequences of the hypotheses -/

namespace EndpointOneHyp

/-- The spheres `Γⱼ(x)` are nonempty for `j ≤ d + 1`: the vector `w_d ≠ 0` lives on
`Γ_{d+1}(x)`. -/
theorem exists_dist (h : EndpointOneHyp G x W d a xs) {j : ℕ} (hj : j ≤ d + 1) :
    ∃ z, G.dist x z = j := by
  obtain ⟨w₀, hw₀, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.endpoint.1
  obtain ⟨hne, hmem, -, -, -, -⟩ :=
    thin_module_structure h.stable h.irred h.thin h.endpoint h.diam h.hasA h.hasX hw₀ hw₀ne
  obtain ⟨z, hz⟩ : ∃ z, thinVec G x 1 w₀ d z ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hne d le_rfl (funext hcon)
  have hzd : G.dist x z = 1 + d := by
    by_contra hc
    exact hz (eq_zero_of_subconst_mulVec_self (subconst_mulVec_self (hmem d)) hc)
  exact exists_dist_eq_of_le h.connected hzd (by omega)

/-- `c₁ = 1`. -/
theorem cval_one_eq (h : EndpointOneHyp G x W d a xs) : cval G x 1 = 1 := by
  obtain ⟨y, hy⟩ := h.exists_dist (j := 1) (by omega)
  exact cval_one h.connected (h.distReg x) hy

/-- `d + 1 ≤ D` whenever every vertex is within distance `D` of `x`
(half of `d ∈ {D-2, D-1}`). -/
theorem diam_succ_le (h : EndpointOneHyp G x W d a xs) {D : ℕ}
    (hD : ∀ z, G.dist x z ≤ D) : d + 1 ≤ D := by
  obtain ⟨z, hz⟩ := h.exists_dist (j := d + 1) le_rfl
  have := hD z
  omega

/-- `cⱼ ≠ 0` for `1 ≤ j ≤ d + 1`. -/
theorem cval_ne_zero (h : EndpointOneHyp G x W d a xs) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j ≤ d + 1) : (cval G x j : ℂ) ≠ 0 := by
  obtain ⟨z, hz⟩ := h.exists_dist hj
  exact_mod_cast cval_ne_zero_of_dist h.connected (h.distReg x) hj1 hz

/-- The intersection numbers `k = cⱼ + aⱼ + bⱼ` for `j ≤ d + 1`, with `k = b₀`. -/
theorem cval_add_aval_add_bval_eq (h : EndpointOneHyp G x W d a xs) {j : ℕ}
    (hj : j ≤ d + 1) :
    (cval G x j : ℂ) + aval G x j + bval G x j = bval G x 0 := by
  obtain ⟨z, hz⟩ := h.exists_dist hj
  have h1 := cval_add_aval_add_bval (h.distReg x) hz
  rw [valency_eq_of_indep h.distReg h.indep x z] at h1
  exact_mod_cast h1

end EndpointOneHyp

/-- `bⱼ ≠ 0` if the sphere `Γ_{j+1}(x)` is nonempty. -/
theorem bval_ne_zero_of_dist (hG : G.Connected) {x z : X} (hdr : IsDistanceRegularAt G x)
    {j : ℕ} (hz : G.dist x z = j + 1) : bval G x j ≠ 0 := by
  have hc := cnum_ne_zero_of_dist hG (x := x) (y := z) (j := j + 1) (by omega) hz
  rw [cnum] at hc
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hc)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  have hu1 : G.dist x u = j := by have := hu.1; omega
  rw [bval_eq_bnum hdr hu1, bnum]
  refine Finset.card_ne_zero_of_mem (a := z) ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hz, hu.2.symm⟩

/-! ## Theorem 16.1 (ii): the parameters are determined by `a₀(W)`

`endpointOneData aD c b γ₀ i = (γᵢ, aᵢ(W))` and `endpointOneX aD c b γ₀ i = x_{i+1}(W)`
compute the sequence `x₁(W), γ₁, a₁(W), x₂(W), γ₂, a₂(W), …` of the notes from `γ₀` and
the intersection numbers, by (xi), (16.1) and (ai). -/

/-- The pair `(γᵢ, aᵢ(W))` computed from `γ₀` by the recursion of Theorem 16.1 (ii). -/
def endpointOneData (aD c b : ℕ → ℂ) (γ₀ : ℂ) : ℕ → ℂ × ℂ
  | 0 => (γ₀, γ₀ - 1)
  | i + 1 =>
    let p := endpointOneData aD c b γ₀ i
    let xn := c (i + 1) * b (i + 1) + p.1 * (aD (i + 1) + c (i + 1) - c (i + 2) - p.2)
    let g := c (i + 2) * b (i + 2) * p.1 / xn
    (g, g - p.1 + aD (i + 1) + c (i + 1) - c (i + 2))

/-- `x_{i+1}(W)` computed from `γ₀` by (xi). -/
def endpointOneX (aD c b : ℕ → ℂ) (γ₀ : ℂ) (i : ℕ) : ℂ :=
  c (i + 1) * b (i + 1) + (endpointOneData aD c b γ₀ i).1
    * (aD (i + 1) + c (i + 1) - c (i + 2) - (endpointOneData aD c b γ₀ i).2)

theorem endpointOneData_zero (aD c b : ℕ → ℂ) (γ₀ : ℂ) :
    endpointOneData aD c b γ₀ 0 = (γ₀, γ₀ - 1) := rfl

theorem endpointOneData_succ_fst (aD c b : ℕ → ℂ) (γ₀ : ℂ) (i : ℕ) :
    (endpointOneData aD c b γ₀ (i + 1)).1
      = c (i + 2) * b (i + 2) * (endpointOneData aD c b γ₀ i).1 / endpointOneX aD c b γ₀ i :=
  rfl

theorem endpointOneData_succ_snd (aD c b : ℕ → ℂ) (γ₀ : ℂ) (i : ℕ) :
    (endpointOneData aD c b γ₀ (i + 1)).2
      = (endpointOneData aD c b γ₀ (i + 1)).1 - (endpointOneData aD c b γ₀ i).1
        + aD (i + 1) + c (i + 1) - c (i + 2) :=
  rfl

/-- The recursion with the intersection numbers of `Γ` at `x`. -/
abbrev endpointOneDataAt (G : SimpleGraph X) (x : X) (γ₀ : ℂ) : ℕ → ℂ × ℂ :=
  endpointOneData (fun j => (aval G x j : ℂ)) (fun j => (cval G x j : ℂ))
    (fun j => (bval G x j : ℂ)) γ₀

/-- `x_{i+1}(W)` computed with the intersection numbers of `Γ` at `x`. -/
abbrev endpointOneXAt (G : SimpleGraph X) (x : X) (γ₀ : ℂ) : ℕ → ℂ :=
  endpointOneX (fun j => (aval G x j : ℂ)) (fun j => (cval G x j : ℂ))
    (fun j => (bval G x j : ℂ)) γ₀

/-- Under `IntersectionNumbersIndependent` the recursion does not depend on the vertex. -/
theorem endpointOneDataAt_indep (hbi : IntersectionNumbersIndependent G) (x x' : X)
    (γ₀ : ℂ) : endpointOneDataAt G x' γ₀ = endpointOneDataAt G x γ₀ ∧
      endpointOneXAt G x' γ₀ = endpointOneXAt G x γ₀ := by
  have ha : ∀ j, aval G x' j = aval G x j := fun j => (hbi x' x j).2.1
  have hc : ∀ j, cval G x' j = cval G x j := fun j => (hbi x' x j).2.2
  have hb : ∀ j, bval G x' j = bval G x j := fun j => (hbi x' x j).1
  exact ⟨by simp only [endpointOneDataAt, ha, hb, hc],
    by simp only [endpointOneXAt, ha, hb, hc]⟩

theorem endpointOneDataAt_zero (G : SimpleGraph X) (x : X) (γ₀ : ℂ) :
    endpointOneDataAt G x γ₀ 0 = (γ₀, γ₀ - 1) := rfl

theorem endpointOneDataAt_succ_fst (G : SimpleGraph X) (x : X) (γ₀ : ℂ) (i : ℕ) :
    (endpointOneDataAt G x γ₀ (i + 1)).1
      = (cval G x (i + 2) : ℂ) * bval G x (i + 2) * (endpointOneDataAt G x γ₀ i).1
        / endpointOneXAt G x γ₀ i := rfl

theorem endpointOneDataAt_succ_snd (G : SimpleGraph X) (x : X) (γ₀ : ℂ) (i : ℕ) :
    (endpointOneDataAt G x γ₀ (i + 1)).2
      = (endpointOneDataAt G x γ₀ (i + 1)).1 - (endpointOneDataAt G x γ₀ i).1
        + aval G x (i + 1) + cval G x (i + 1) - cval G x (i + 2) := rfl

theorem endpointOneXAt_eq (G : SimpleGraph X) (x : X) (γ₀ : ℂ) (i : ℕ) :
    endpointOneXAt G x γ₀ i
      = (cval G x (i + 1) : ℂ) * bval G x (i + 1) + (endpointOneDataAt G x γ₀ i).1
        * ((aval G x (i + 1) : ℂ) + cval G x (i + 1) - cval G x (i + 2)
          - (endpointOneDataAt G x γ₀ i).2) := rfl

/-- **Theorem 16.1 (ii)** (`endpoint1`): `γᵢ`, `aᵢ(W)` and `x_{i+1}(W)` are given, for
`i ≤ d`, by the explicit recursion `endpointOneData`/`endpointOneX` starting from
`γ₀ = a₀(W) + 1`. -/
theorem endpoint1_eq_data (h : EndpointOneHyp G x W d a xs) {i : ℕ} (hi : i ≤ d) :
    endpointOneGamma G x a xs i = (endpointOneDataAt G x (a 0 + 1) i).1 ∧
      a i = (endpointOneDataAt G x (a 0 + 1) i).2 ∧
      xs (i + 1) = endpointOneXAt G x (a 0 + 1) i := by
  induction i with
  | zero =>
    refine ⟨endpointOneGamma_zero G x a xs, ?_, ?_⟩
    · show a 0 = a 0 + 1 - 1
      ring
    · rw [h.recurrences.1 0 (Nat.zero_le _), endpointOneXAt_eq, endpointOneGamma_zero,
        endpointOneDataAt_zero]
      dsimp only
      ring
  | succ n ih =>
    obtain ⟨hg, -, hxn⟩ := ih (by omega)
    have hg1 : endpointOneGamma G x a xs (n + 1)
        = (endpointOneDataAt G x (a 0 + 1) (n + 1)).1 := by
      rw [endpointOneGamma_succ, endpointOneDataAt_succ_fst, hg, hxn]
    have ha1 : a (n + 1) = (endpointOneDataAt G x (a 0 + 1) (n + 1)).2 := by
      rw [h.recurrences.2 n hi, endpointOneDataAt_succ_snd, ← hg1, hg]
    refine ⟨hg1, ha1, ?_⟩
    rw [h.recurrences.1 (n + 1) hi, endpointOneXAt_eq, hg1, ha1]

/-- **Theorem 16.1 (ii)**: the diameter `d` of `W` is also determined by `a₀(W)`: it is the
least `i` such that the predicted `x_{i+1}(W)` vanishes. -/
theorem endpoint1_diam_eq (h : EndpointOneHyp G x W d a xs) :
    endpointOneXAt G x (a 0 + 1) d = 0 ∧ ∀ i < d, endpointOneXAt G x (a 0 + 1) i ≠ 0 := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [← (endpoint1_eq_data h le_rfl).2.2]
    exact h.x_succ_diam
  · rw [← (endpoint1_eq_data h hi.le).2.2]
    exact h.x_ne_zero (by omega) (by omega)

/-- **Theorem 16.1 (ii)** (`endpoint1`), uniqueness form: two thin irreducible modules of
endpoint `1` (for possibly different base vertices) with the same `a₀(W)` have the same
diameter and the same parameters `aᵢ(W)` (`i ≤ d`) and `xᵢ(W)` (`1 ≤ i ≤ d + 1`). -/
theorem endpoint1_determined {x' : X} {W' : Submodule ℂ (X → ℂ)} {d' : ℕ} {a' xs' : ℕ → ℂ}
    (h : EndpointOneHyp G x W d a xs) (h' : EndpointOneHyp G x' W' d' a' xs')
    (h0 : a 0 = a' 0) :
    d = d' ∧ (∀ i, i ≤ d → a i = a' i) ∧ (∀ i, 1 ≤ i → i ≤ d + 1 → xs i = xs' i) := by
  obtain ⟨hD, hX⟩ := endpointOneDataAt_indep h.indep x x' (a 0 + 1)
  have hdiam := endpoint1_diam_eq h
  have hdiam' := endpoint1_diam_eq h'
  rw [← h0, hX] at hdiam'
  have hdd : d = d' := by
    rcases lt_trichotomy d d' with hlt | heq | hgt
    · exact absurd hdiam.1 (hdiam'.2 d hlt)
    · exact heq
    · exact absurd hdiam'.1 (hdiam.2 d' hgt)
  subst hdd
  refine ⟨rfl, fun i hi => ?_, fun i hi1 hi => ?_⟩
  · rw [(endpoint1_eq_data h hi).2.1, (endpoint1_eq_data h' hi).2.1, ← h0, hD]
  · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    rw [(endpoint1_eq_data h (by omega)).2.2, (endpoint1_eq_data h' (by omega)).2.2, ← h0, hX]

/-! ## Theorem 16.1 (i): algebraic integers in `ℚ[γ₀]` -/

/-- A complex matrix with integer entries. -/
def IsIntMatrix {n : Type*} (M : Matrix n n ℂ) : Prop :=
  ∃ N : Matrix n n ℤ, N.map (Int.castRingHom ℂ) = M

theorem IsIntMatrix.mul {n : Type*} [Fintype n] {M N : Matrix n n ℂ} (hM : IsIntMatrix M)
    (hN : IsIntMatrix N) : IsIntMatrix (M * N) := by
  obtain ⟨M', rfl⟩ := hM
  obtain ⟨N', rfl⟩ := hN
  exact ⟨M' * N', Matrix.map_mul⟩

theorem isIntMatrix_adj (G : SimpleGraph X) : IsIntMatrix (adj (𝕜 := ℂ) G) :=
  ⟨adjInt G, adjInt_map⟩

theorem isIntMatrix_subconst (G : SimpleGraph X) (x : X) (i : ℕ) :
    IsIntMatrix (subconst (𝕜 := ℂ) G x i) :=
  ⟨subconstInt G x i, subconstInt_map x i⟩

theorem IsIntMatrix.isIntegral {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : IsIntMatrix M) {v : n → ℂ} {μ : ℂ} (hv : v ≠ 0) (h : M *ᵥ v = μ • v) :
    IsIntegral ℤ μ := by
  obtain ⟨N, rfl⟩ := hM
  exact isIntegral_of_intMatrix_mulVec_eq_smul N hv h

/-- **Theorem 16.1 (i)**, first half of the proof: `aᵢ(W)` (`i ≤ d`) is an algebraic
integer, being an eigenvalue of the integral matrix `E*_{i+1}AE*_{i+1}`. -/
theorem endpoint1_a_isIntegral (h : EndpointOneHyp G x W d a xs) {i : ℕ} (hi : i ≤ d) :
    IsIntegral ℤ (a i) := by
  obtain ⟨w₀, hw₀, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.endpoint.1
  obtain ⟨hne, hmem, -, -, -, -⟩ :=
    thin_module_structure h.stable h.irred h.thin h.endpoint h.diam h.hasA h.hasX hw₀ hw₀ne
  refine ((isIntMatrix_subconst G x (1 + i)).mul (isIntMatrix_adj G) |>.mul
    (isIntMatrix_subconst G x (1 + i))).isIntegral (hne i hi) ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, subconst_mulVec_self (hmem i)]
  exact h.hasA i _ (hmem i)

/-- **Theorem 16.1 (i)**: `xᵢ(W)` (`1 ≤ i ≤ d + 1`) is an algebraic integer, being an
eigenvalue of the integral matrix `E*ᵢAE*_{i+1}AE*ᵢ`. -/
theorem endpoint1_x_isIntegral (h : EndpointOneHyp G x W d a xs) {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i ≤ d + 1) : IsIntegral ℤ (xs i) := by
  obtain ⟨w₀, hw₀, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.endpoint.1
  obtain ⟨hne, hmem, -, -, -, -⟩ :=
    thin_module_structure h.stable h.irred h.thin h.endpoint h.diam h.hasA h.hasX hw₀ hw₀ne
  have hm : thinVec G x 1 w₀ (i - 1) ∈ subconstImage (𝕜 := ℂ) G x (1 + i - 1) W := by
    rw [show 1 + i - 1 = 1 + (i - 1) by omega]
    exact hmem (i - 1)
  refine ((((isIntMatrix_subconst G x (1 + i - 1)).mul (isIntMatrix_adj G)).mul
    (isIntMatrix_subconst G x (1 + i))).mul (isIntMatrix_adj G) |>.mul
    (isIntMatrix_subconst G x (1 + i - 1))).isIntegral (hne (i - 1) (by omega)) ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, subconst_mulVec_self hm]
  exact h.hasX i _ hi1 hm

/-- **Theorem 16.1 (i)**: `γᵢ` (`i ≤ d`) is an algebraic integer, by induction using
(ai). -/
theorem endpoint1_gamma_isIntegral (h : EndpointOneHyp G x W d a xs) {i : ℕ} (hi : i ≤ d) :
    IsIntegral ℤ (endpointOneGamma G x a xs i) := by
  induction i with
  | zero =>
    rw [endpointOneGamma_zero]
    exact (endpoint1_a_isIntegral h (Nat.zero_le _)).add isIntegral_one
  | succ n ih =>
    have e := h.recurrences.2 n hi
    have : endpointOneGamma G x a xs (n + 1) = a (n + 1) + endpointOneGamma G x a xs n
        - aval G x (n + 1) - cval G x (n + 1) + cval G x (n + 2) := by
      rw [e]; ring
    rw [this]
    exact ((((endpoint1_a_isIntegral h hi).add (ih (by omega))).sub (isIntegral_natCast _)).sub
      (isIntegral_natCast _)).add (isIntegral_natCast _)

/-- **Theorem 16.1 (i)** (`endpoint1`): `γᵢ`, `aᵢ(W)` (`i ≤ d`) and `x_{i+1}(W)` lie in the
field `ℚ(γ₀)`. -/
theorem endpoint1_mem_adjoin (h : EndpointOneHyp G x W d a xs) {i : ℕ} (hi : i ≤ d) :
    endpointOneGamma G x a xs i ∈ IntermediateField.adjoin ℚ {a 0 + 1} ∧
      a i ∈ IntermediateField.adjoin ℚ {a 0 + 1} ∧
      xs (i + 1) ∈ IntermediateField.adjoin ℚ {a 0 + 1} := by
  set F := IntermediateField.adjoin ℚ {a 0 + 1} with hF
  have hγ₀ : a 0 + 1 ∈ F := IntermediateField.mem_adjoin_simple_self ℚ (a 0 + 1)
  have hn : ∀ n : ℕ, (n : ℂ) ∈ F := fun n => IntermediateField.natCast_mem F n
  have hx : ∀ n, n ≤ d → endpointOneGamma G x a xs n ∈ F → a n ∈ F → xs (n + 1) ∈ F := by
    intro n hn' hg ha
    rw [h.recurrences.1 n hn']
    exact add_mem (mul_mem (hn _) (hn _))
      (mul_mem hg (sub_mem (sub_mem (add_mem (hn _) (hn _)) (hn _)) ha))
  suffices H : endpointOneGamma G x a xs i ∈ F ∧ a i ∈ F from ⟨H.1, H.2, hx i hi H.1 H.2⟩
  induction i with
  | zero =>
    refine ⟨by rw [endpointOneGamma_zero]; exact hγ₀, ?_⟩
    have : a 0 = (a 0 + 1) - 1 := by ring
    rw [this]
    exact sub_mem hγ₀ (one_mem F)
  | succ n ih =>
    obtain ⟨hg, ha⟩ := ih (by omega)
    have hxn := hx n (by omega) hg ha
    have hg1 : endpointOneGamma G x a xs (n + 1) ∈ F := by
      rw [endpointOneGamma_succ]
      exact IntermediateField.div_mem F (mul_mem (mul_mem (hn _) (hn _)) hg) hxn
    refine ⟨hg1, ?_⟩
    rw [h.recurrences.2 n hi]
    exact sub_mem (add_mem (add_mem (sub_mem hg1 hg) (hn _)) (hn _)) (hn _)

/-- **Theorem 16.1 (i)**, as stated: `γᵢ`, `aᵢ(W)`, `x_{i+1}(W)` (`i ≤ d`) are algebraic
integers in the ring `ℚ[γ₀]` (which equals the field `ℚ(γ₀)`, `γ₀` being algebraic). -/
theorem endpoint1_mem_algebra_adjoin (h : EndpointOneHyp G x W d a xs) {i : ℕ} (hi : i ≤ d) :
    endpointOneGamma G x a xs i ∈ Algebra.adjoin ℚ {a 0 + 1} ∧
      a i ∈ Algebra.adjoin ℚ {a 0 + 1} ∧ xs (i + 1) ∈ Algebra.adjoin ℚ {a 0 + 1} := by
  have hint : IsIntegral ℤ (a 0 + 1) := by
    simpa [endpointOneGamma_zero] using endpoint1_gamma_isIntegral h (Nat.zero_le d)
  have halg : IsAlgebraic ℚ (a 0 + 1) := (hint.tower_top (A := ℚ)).isAlgebraic
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg]
  exact endpoint1_mem_adjoin h hi

/-- A rational number which is an algebraic integer is an integer. -/
theorem exists_int_of_isIntegral_of_mem_bot {z : ℂ} (hz : IsIntegral ℤ z)
    (hq : z ∈ (⊥ : IntermediateField ℚ ℂ)) : ∃ n : ℤ, z = n := by
  obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hq
  have hr : IsIntegral ℤ r := by
    rwa [← isIntegral_algHom_iff (algebraMap ℚ ℂ).toIntAlgHom (algebraMap ℚ ℂ).injective]
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hr
  refine ⟨n, ?_⟩
  rw [← hn]
  simp

/-- **Theorem 16.1 (i)**, "in particular": if `γ₀ = a₀(W) + 1` is rational, then `γᵢ`,
`aᵢ(W)` (`i ≤ d`) and `x_{i+1}(W)` are integers. -/
theorem endpoint1_int_of_rat (h : EndpointOneHyp G x W d a xs) (hq : ∃ q : ℚ, a 0 + 1 = q)
    {i : ℕ} (hi : i ≤ d) :
    (∃ n : ℤ, endpointOneGamma G x a xs i = n) ∧ (∃ n : ℤ, a i = n) ∧
      ∃ n : ℤ, xs (i + 1) = n := by
  obtain ⟨q, hq⟩ := hq
  have hbot : IntermediateField.adjoin ℚ {a 0 + 1} = ⊥ := by
    rw [IntermediateField.adjoin_simple_eq_bot_iff, hq]
    exact IntermediateField.mem_bot.2 ⟨q, rfl⟩
  obtain ⟨h1, h2, h3⟩ := endpoint1_mem_adjoin h hi
  rw [hbot] at h1 h2 h3
  exact ⟨exists_int_of_isIntegral_of_mem_bot (endpoint1_gamma_isIntegral h hi) h1,
    exists_int_of_isIntegral_of_mem_bot (endpoint1_a_isIntegral h hi) h2,
    exists_int_of_isIntegral_of_mem_bot (endpoint1_x_isIntegral h (by omega) (by omega)) h3⟩

/-! ## Examples 16.1 and 16.2 -/

/-- **Example 16.1** (`D = 2`), the formula for `x₁(W)`:
`x₁(W) = a₁a₀(W) - c₂a₀(W) + k - c₂ - a₀(W)²` with `k = b₀`.  (Valid for any `D`.) -/
theorem endpoint1_example_D2_x_one (h : EndpointOneHyp G x W d a xs) :
    xs 1 = (aval G x 1 : ℂ) * a 0 - cval G x 2 * a 0 + bval G x 0 - cval G x 2 - a 0 ^ 2 := by
  have hk := h.cval_add_aval_add_bval_eq (j := 1) (by omega)
  rw [h.cval_one_eq, Nat.cast_one] at hk
  rw [endpoint1_x_one h]
  linear_combination hk

/-- **Example 16.1** (`D = 2`): `γ₁ = 0` (because `b₂ = 0`). -/
theorem endpoint1_example_D2_gamma_one (h : EndpointOneHyp G x W d a xs)
    (hD : ∀ z, G.dist x z ≤ 2) : endpointOneGamma G x a xs 1 = 0 := by
  rw [endpointOneGamma_succ, bval_eq_zero_of_le hD]
  simp

/-- **Example 16.1** (`D = 2`): `a₁(W) = -a₀(W) + a₁ - c₂` (when `d = 1`). -/
theorem endpoint1_example_D2_a_one (h : EndpointOneHyp G x W d a xs)
    (hD : ∀ z, G.dist x z ≤ 2) (hd : 1 ≤ d) :
    a 1 = -a 0 + aval G x 1 - cval G x 2 := by
  rw [endpoint1_a_one h hd, endpoint1_example_D2_gamma_one h hD]
  ring

/-- **Example 16.1** (`D = 2`): the diameter is at most `1`, so that `A|_W` is the
`2 × 2` (or `1 × 1`) matrix of the notes. -/
theorem endpoint1_example_D2_diam (h : EndpointOneHyp G x W d a xs)
    (hD : ∀ z, G.dist x z ≤ 2) : d ≤ 1 := by
  have := h.diam_succ_le hD
  omega

/-- **Example 16.2** (`D = 3`): `x₁(W) = γ₀(a₁ - c₂ - a₀(W)) + k - a₁ + a₀(W)`. -/
theorem endpoint1_example_D3_x_one (h : EndpointOneHyp G x W d a xs) :
    xs 1 = (a 0 + 1) * ((aval G x 1 : ℂ) - cval G x 2 - a 0) + bval G x 0 - aval G x 1
      + a 0 := by
  have hk := h.cval_add_aval_add_bval_eq (j := 1) (by omega)
  rw [h.cval_one_eq, Nat.cast_one] at hk
  rw [endpoint1_x_one h]
  linear_combination hk

/-- **Example 16.2** (`D = 3`): `x₂(W) = γ₁(a₂ - c₃ - a₁(W)) + c₂(γ₀ + b₁ - a₂ + a₁(W))`
(valid as soon as `d ≥ 1`, for any `D`). -/
theorem endpoint1_example_D3_x_two (h : EndpointOneHyp G x W d a xs) (hd : 1 ≤ d) :
    xs 2 = endpointOneGamma G x a xs 1 * ((aval G x 2 : ℂ) - cval G x 3 - a 1)
      + cval G x 2 * ((a 0 + 1) + bval G x 1 - aval G x 2 + a 1) := by
  have hk1 := h.cval_add_aval_add_bval_eq (j := 1) (by omega)
  have hk2 := h.cval_add_aval_add_bval_eq (j := 2) (by omega)
  rw [h.cval_one_eq, Nat.cast_one] at hk1
  have hx2 := endpoint1_xi h (i := 2) (by omega) (by omega)
  have ha1 := endpoint1_a_one h hd
  simp only [show 2 - 1 = 1 from rfl, show 2 + 1 = 3 from rfl] at hx2
  rw [hx2]
  linear_combination -(cval G x 2 : ℂ) * ha1 + (cval G x 2 : ℂ) * hk2 - (cval G x 2 : ℂ) * hk1

/-- **Example 16.2** (`D = 3`): `a₂(W) = -γ₁ + a₂ + c₂ - c₃` (when `d = 2`; `γ₂ = 0`
because `b₃ = 0`). -/
theorem endpoint1_example_D3_a_two (h : EndpointOneHyp G x W d a xs)
    (hD : ∀ z, G.dist x z ≤ 3) (hd : 2 ≤ d) :
    a 2 = -endpointOneGamma G x a xs 1 + aval G x 2 + cval G x 2 - cval G x 3 := by
  have h2 := endpoint1_ai h (i := 2) (by omega) hd
  have hg2 : endpointOneGamma G x a xs 2 = 0 := by
    rw [endpointOneGamma_succ, bval_eq_zero_of_le hD]
    simp
  simp only [show 2 - 1 = 1 from rfl, show 2 + 1 = 3 from rfl, hg2] at h2
  rw [h2]
  ring

/-- **Example 16.2**, last remark: `γᵢ = 0` as soon as `b_{i+1} = 0`, e.g. `γ_{D-1} = 0`.
Hence the feasibility conditions involve only `γ₀, …, γ_{D-2}`. -/
theorem endpoint1_gamma_eq_zero_of_bval (h : EndpointOneHyp G x W d a xs) {i : ℕ}
    (hb : bval G x (i + 2) = 0) : endpointOneGamma G x a xs (i + 1) = 0 := by
  rw [endpointOneGamma_succ, hb]
  simp

/-! ## Lemma 16.2 -/

/-- **Lemma 16.2** (`aixigi`): if `a₀(W) = -1` (in the notes: `f_W = (k - λ)/k`), then
`γᵢ = 0` for all `i`. -/
theorem aixigi_gamma (h0 : a 0 = -1) (i : ℕ) : endpointOneGamma G x a xs i = 0 := by
  simp [endpointOneGamma, endpointGamma, h0]

/-- **Lemma 16.2** (`aixigi`): if `a₀(W) = -1` then `aᵢ(W) = aᵢ + cᵢ - c_{i+1}`
for `0 ≤ i ≤ d` (the notes: `0 ≤ i ≤ D - 1`). -/
theorem aixigi_a (h : EndpointOneHyp G x W d a xs) (h0 : a 0 = -1) {i : ℕ} (hi : i ≤ d) :
    a i = (aval G x i : ℂ) + cval G x i - cval G x (i + 1) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · show a 0 = (aval G x 0 : ℂ) + cval G x 0 - cval G x 1
    rw [h0, aval_zero h.connected (h.distReg x), cval_zero, h.cval_one_eq]
    norm_num
  · rw [endpoint1_ai h hi1 hi, aixigi_gamma h0, aixigi_gamma h0]
    ring

/-- **Lemma 16.2** (`aixigi`): if `a₀(W) = -1` then `xᵢ(W) = bᵢcᵢ` for `1 ≤ i ≤ d + 1`
(the notes: `1 ≤ i ≤ D - 1`). -/
theorem aixigi_x (h : EndpointOneHyp G x W d a xs) (h0 : a 0 = -1) {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i ≤ d + 1) : xs i = (bval G x i : ℂ) * cval G x i := by
  rw [endpoint1_xi h hi1 hi, aixigi_gamma h0]
  ring

/-- Consequence of **Lemma 16.2**: if `a₀(W) = -1` then `b_{d+1} = 0`, i.e. every vertex is
within distance `d + 1` of `x`; thus `d = D - 1`. -/
theorem aixigi_ecc (h : EndpointOneHyp G x W d a xs) (h0 : a 0 = -1) (z : X) :
    G.dist x z ≤ d + 1 := by
  by_contra hz
  push_neg at hz
  obtain ⟨z', hz'⟩ := exists_dist_eq_of_le h.connected (rfl : G.dist x z = _)
    (show d + 2 ≤ G.dist x z by omega)
  have hb := bval_ne_zero_of_dist h.connected (h.distReg x) hz'
  have hx := aixigi_x h h0 (i := d + 1) (by omega) le_rfl
  rw [h.x_succ_diam] at hx
  rcases mul_eq_zero.1 hx.symm with h1 | h1
  · exact hb (by exact_mod_cast h1)
  · exact h.cval_ne_zero (by omega) le_rfl h1

end Terwilliger
