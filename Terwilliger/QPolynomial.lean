/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.LateChapters

/-!
# The `Q`-polynomial hypothesis for the late chapters

`DRGData` (in `Terwilliger.LateChapters`) records a distance-regular graph of diameter
`D ≥ 3` with a base vertex `x` and a list of real numbers `θ*_0, …, θ*_D`, but nothing
ties those numbers to a primitive idempotent, so it does not express that `Γ` is
`Q`-polynomial.  `QPolyData Y` supplies the missing data:

* the intersection numbers do not depend on the base vertex (Theorem 13.1, which the
  library takes as a hypothesis, `IntersectionNumbersIndependent`);
* an ordering `E₀, E₁, …, E_D` of the primitive idempotents of the Bose–Mesner algebra
  `M`, with `E₀ = |X|⁻¹J` and `|X|E₁ = ∑ θ*_h A_h` (so the `θ*_h` of `Y` are the dual
  eigenvalues of `E₁`);
* the `Q`-polynomial condition in the form of Lemma 22.2 (ii): the Krein parameter
  `q^j_{1h}` vanishes when `|h - j| > 1` and is nonzero when `|h - j| = 1`.  Since
  `(E₁ ∘ E_h) E_j = |X|⁻¹ q^j_{1h} E_j`, these are stated as
  `(E₁ ∘ E_h) E_j = 0` and `(E₁ ∘ E_h) E_j ≠ 0`.

The first results derived here are the facts about `E₀, …, E_D` used in lectures 33–40:
they span `M`, `A = ∑ θ_i E_i` with distinct `θ_i`, the dual distance matrices
`A*_i = |X| diag(E_i x̂)` span `M*`, the vanishing condition `E₁ A*_i E_j = 0` for
`|i - j| > 1`, and the distinctness of the `θ*_i`.
-/

set_option linter.unusedSectionVars false

open scoped Classical
open Matrix
open scoped Pointwise
open scoped ComplexOrder

noncomputable section

namespace Terwilliger

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} {x : X} {D : ℕ}

/-- **The `Q`-polynomial hypothesis** (Definition 22.1, in the equivalent form of
Lemma 22.2 (ii)) for the graph and base vertex of `Y`. -/
structure QPolyData (Y : DRGData G x D) where
  /-- The intersection numbers do not depend on the base vertex (Theorem 13.1). -/
  hbi : IntersectionNumbersIndependent G
  /-- The primitive idempotents, in the `Q`-polynomial ordering. -/
  E : Fin (D + 1) → Matrix X X ℂ
  E_idem : ∀ i, E i * E i = E i
  E_orth : ∀ i j, i ≠ j → E i * E j = 0
  E_sum : ∑ i, E i = 1
  E_ne : ∀ i, E i ≠ 0
  E_mem : ∀ i, E i ∈ boseMesner (𝕜 := ℂ) G
  E_herm : ∀ i, (E i)ᴴ = E i
  /-- `E₀ = |X|⁻¹ J`. -/
  E_zero : (Fintype.card X : ℂ) • E 0 = allOnes
  /-- `|X| E₁ = ∑_h θ*_h A_h`: the `θ*_h` of `Y` are the dual eigenvalues of `E₁`. -/
  E_one : (Fintype.card X : ℂ) • E 1 = Y.E1m
  /-- `q^j_{1h} = 0` for `|h - j| > 1`. -/
  krein_band : ∀ h j : Fin (D + 1), (h : ℕ) + 1 < j ∨ (j : ℕ) + 1 < h →
    (E 1 ⊙ E h) * E j = 0
  /-- `q^j_{1h} ≠ 0` for `|h - j| = 1`. -/
  krein_ne : ∀ h j : Fin (D + 1), (h : ℕ) + 1 = j ∨ (j : ℕ) + 1 = h →
    (E 1 ⊙ E h) * E j ≠ 0

namespace QPolyData

variable {Y : DRGData G x D} (Q : QPolyData Y)

/-! ### The primitive idempotents span `M` -/

theorem E_mul (i j : Fin (D + 1)) : Q.E i * Q.E j = if i = j then Q.E i else 0 := by
  split_ifs with h
  · subst h; exact Q.E_idem i
  · exact Q.E_orth i j h

/-! ### Auxiliary: multiplying a combination of the `E_j` by `E_i` -/

theorem sum_smul_E_mul_E_aux (c : Fin (D + 1) → ℂ) (i : Fin (D + 1)) :
    (∑ j, c j • Q.E j) * Q.E i = c i • Q.E i := by
  rw [Finset.sum_mul]
  simp only [Matrix.smul_mul, Q.E_mul, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq' Finset.univ i (fun j => c j • Q.E j)]
  simp only [Finset.mem_univ, ite_true]

theorem E_mul_sum_smul_E_aux (c : Fin (D + 1) → ℂ) (i : Fin (D + 1)) :
    Q.E i * (∑ j, c j • Q.E j) = c i • Q.E i := by
  rw [Finset.mul_sum]
  simp only [Matrix.mul_smul, Q.E_mul, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq Finset.univ i (fun j => c j • Q.E i)]
  simp only [Finset.mem_univ, ite_true]

theorem smul_E_eq_zero_aux {c : ℂ} {i : Fin (D + 1)} (h : c • Q.E i = 0) : c = 0 :=
  (smul_eq_zero.mp h).resolve_right (Q.E_ne i)

/-! ### 1. Linear independence -/

theorem linearIndependent_E : LinearIndependent ℂ Q.E := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (· * Q.E i) hg
  simp only [Q.sum_smul_E_mul_E_aux, Matrix.zero_mul] at h
  exact Q.smul_E_eq_zero_aux h

/-! ### 2. The `E_i` span `M` -/

theorem span_E :
    (boseMesner (𝕜 := ℂ) G).toSubmodule = Submodule.span ℂ (Set.range Q.E) := by
  have hle : Submodule.span ℂ (Set.range Q.E) ≤ (boseMesner (𝕜 := ℂ) G).toSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Q.E_mem i
  have hM : Module.finrank ℂ (boseMesner (𝕜 := ℂ) G).toSubmodule = D + 1 :=
    finrank_boseMesner Y.connected Y.drg Q.hbi (by have := Y.hD; omega) Y.diamAll Y.diamExact
  have hS : Module.finrank ℂ (Submodule.span ℂ (Set.range Q.E)) = D + 1 := by
    rw [finrank_span_eq_card Q.linearIndependent_E, Fintype.card_fin]
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hS, hM])).symm

/-! ### 3. Symmetry -/

theorem E_transpose (i : Fin (D + 1)) : (Q.E i)ᵀ = Q.E i := by
  have hmem : Q.E i ∈ Submodule.span ℂ
      (Set.range fun j : Fin (D + 1) => distMatrix (𝕜 := ℂ) G j) := by
    rw [← boseMesner_eq_span_distMatrix (x := x) Y.connected Y.drg Q.hbi D
      (by have := Y.hD; omega) Y.diamAll]
    exact Q.E_mem i
  have key : ∀ m ∈ Submodule.span ℂ
      (Set.range fun j : Fin (D + 1) => distMatrix (𝕜 := ℂ) G j), mᵀ = m := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨j, rfl⟩ := hm
      exact distMatrix_transpose G j
    | zero => exact Matrix.transpose_zero
    | add a b _ _ ha hb => rw [Matrix.transpose_add, ha, hb]
    | smul c a _ ha => rw [Matrix.transpose_smul, ha]
  exact key _ hmem


theorem E_apply_comm (i : Fin (D + 1)) (u v : X) : Q.E i u v = Q.E i v u := by
  have h := congrFun (congrFun (Q.E_transpose i) v) u
  rwa [Matrix.transpose_apply] at h

/-! ### The eigenvalues `θ_i` -/

theorem exists_adj_eq_sum : ∃ c : Fin (D + 1) → ℂ, adj (𝕜 := ℂ) G = ∑ i, c i • Q.E i := by
  have h : adj (𝕜 := ℂ) G ∈ Submodule.span ℂ (Set.range Q.E) := by
    rw [← Q.span_E]
    exact adj_mem_MbSub G
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  exact ⟨c, hc.symm⟩

/-- The eigenvalue `θ_i` of `A` on `E_i V`. -/
def theta : Fin (D + 1) → ℂ := Classical.choose Q.exists_adj_eq_sum

theorem adj_eq_sum : adj (𝕜 := ℂ) G = ∑ i, Q.theta i • Q.E i :=
  Classical.choose_spec Q.exists_adj_eq_sum

/-! ### 4. `A E_i = E_i A = θ_i E_i` -/

theorem adj_mul_E (i : Fin (D + 1)) : adj (𝕜 := ℂ) G * Q.E i = Q.theta i • Q.E i := by
  rw [Q.adj_eq_sum, Q.sum_smul_E_mul_E_aux]

theorem E_mul_adj (i : Fin (D + 1)) : Q.E i * adj (𝕜 := ℂ) G = Q.theta i • Q.E i := by
  rw [Q.adj_eq_sum, Q.E_mul_sum_smul_E_aux]

/-! ### 5. The `θ_i` are distinct -/

theorem mul_E_eq_smul_aux {a b : Fin (D + 1)} (hab : Q.theta a = Q.theta b) {m : Matrix X X ℂ}
    (hm : m ∈ boseMesner (𝕜 := ℂ) G) :
    ∃ c : ℂ, m * Q.E a = c • Q.E a ∧ m * Q.E b = c • Q.E b := by
  induction hm using Algebra.adjoin_induction with
  | mem m hm =>
    rw [Set.mem_singleton_iff] at hm
    subst hm
    exact ⟨Q.theta a, Q.adj_mul_E a, by rw [hab]; exact Q.adj_mul_E b⟩
  | algebraMap r =>
    refine ⟨r, ?_, ?_⟩ <;> rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
  | add m n _ _ hm hn =>
    obtain ⟨c, hca, hcb⟩ := hm
    obtain ⟨d, hda, hdb⟩ := hn
    exact ⟨c + d, by rw [Matrix.add_mul, hca, hda, add_smul],
      by rw [Matrix.add_mul, hcb, hdb, add_smul]⟩
  | mul m n _ _ hm hn =>
    obtain ⟨c, hca, hcb⟩ := hm
    obtain ⟨d, hda, hdb⟩ := hn
    exact ⟨c * d, by rw [Matrix.mul_assoc, hda, Matrix.mul_smul, hca, smul_smul, mul_comm],
      by rw [Matrix.mul_assoc, hdb, Matrix.mul_smul, hcb, smul_smul, mul_comm]⟩

theorem theta_injective : Function.Injective Q.theta := by
  intro a b hab
  by_contra hne
  obtain ⟨c, hca, hcb⟩ := Q.mul_E_eq_smul_aux hab (Q.E_mem a)
  rw [Q.E_idem a] at hca
  rw [Q.E_orth a b hne] at hcb
  have h1 : (1 - c) • Q.E a = 0 := by rw [sub_smul, one_smul, ← hca, sub_self]
  have h0 : c • Q.E b = 0 := hcb.symm
  have hc1 := Q.smul_E_eq_zero_aux h1
  have hc0 := Q.smul_E_eq_zero_aux h0
  rw [hc0, sub_zero] at hc1
  exact one_ne_zero hc1


/-! ### The dual distance matrices `A*_i = |X| diag(E_i x̂)` -/

/-- The dual distance matrix `A*_i = A*_i(x)`. -/
def dualA (i : Fin (D + 1)) : Matrix X X ℂ :=
  (Fintype.card X : ℂ) • diagonal (fun y => Q.E i x y)


/-- The `ℂ`-linear map `m ↦ diag(m x ·)`. -/
def diagRow_aux (x : X) : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ where
  toFun m := diagonal (fun y => m x y)
  map_add' a b := by
    show diagonal (fun y => a x y + b x y) = _
    rw [← diagonal_add]
  map_smul' c a := by
    show diagonal (fun y => c * a x y) = _
    rw [RingHom.id_apply, ← diagonal_smul]
    rfl

theorem diagRow_aux_apply (x : X) (m : Matrix X X ℂ) :
    diagRow_aux x m = diagonal (fun y => m x y) := rfl

theorem diagRow_aux_distMatrix (j : ℕ) :
    diagRow_aux x (distMatrix (𝕜 := ℂ) G j) = subconst (𝕜 := ℂ) G x j := rfl

theorem diagRow_aux_one (hG : G.Connected) :
    diagRow_aux x (1 : Matrix X X ℂ) = subconst (𝕜 := ℂ) G x 0 := by
  rw [← distMatrix_zero (𝕜 := ℂ) G hG]
  rfl

theorem diagRow_aux_adj :
    diagRow_aux x (adj (𝕜 := ℂ) G) = subconst (𝕜 := ℂ) G x 1 := by
  rw [← distMatrix_one (𝕜 := ℂ) G]
  rfl

theorem dualA_eq_aux (i : Fin (D + 1)) :
    Q.dualA i = (Fintype.card X : ℂ) • diagRow_aux x (Q.E i) := rfl

theorem dualA_mem (i : Fin (D + 1)) : Q.dualA i ∈ NbSub G x := by
  have hE : Q.E i ∈ Submodule.span ℂ
      (Set.range fun j : Fin (D + 1) => distMatrix (𝕜 := ℂ) G j) := by
    rw [← boseMesner_eq_span_distMatrix (x := x) Y.connected Y.drg Q.hbi D
      (by have := Y.hD; omega) Y.diamAll]
    exact Q.E_mem i
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hE
  rw [dualA_eq_aux, ← hc, map_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => ?_)
  rw [map_smul, diagRow_aux_distMatrix]
  exact Submodule.smul_mem _ _ (subconst_mem_NbSub G x j)

theorem NbSub_le_span_dualA : NbSub G x ≤ Submodule.span ℂ (Set.range Q.dualA) := by
  set S := Submodule.span ℂ (Set.range Q.dualA) with hS
  have hcard : (Fintype.card X : ℂ) ≠ 0 := by
    have : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x⟩
    exact_mod_cast this.ne'
  have hle : Submodule.span ℂ (Set.range Q.E) ≤ S.comap (diagRow_aux x) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    have h : diagRow_aux x (Q.E i) = (Fintype.card X : ℂ)⁻¹ • Q.dualA i := by
      rw [dualA_eq_aux, smul_smul, inv_mul_cancel₀ hcard, one_smul]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [NbSub_eq_span Y.diam, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  rw [SetLike.mem_coe]
  by_cases hj : j ≤ D
  · have hmem : distMatrix (𝕜 := ℂ) G j ∈ Submodule.span ℂ (Set.range Q.E) := by
      rw [← Q.span_E]
      exact distMatrix_mem_boseMesner (x := x) Y.connected Y.drg Q.hbi j
    have := hle hmem
    rwa [Submodule.mem_comap, diagRow_aux_distMatrix] at this
  · rw [subconst_eq_zero_of_lt Y.diam (by omega)]
    exact S.zero_mem

theorem sum_dualA : ∑ i, Q.dualA i = (Fintype.card X : ℂ) • subconst (𝕜 := ℂ) G x 0 := by
  simp only [dualA_eq_aux]
  rw [← Finset.smul_sum, ← map_sum, Q.E_sum, diagRow_aux_one Y.connected]

theorem sum_theta_dualA :
    ∑ i, Q.theta i • Q.dualA i = (Fintype.card X : ℂ) • subconst (𝕜 := ℂ) G x 1 := by
  simp only [dualA_eq_aux, smul_comm (Q.theta _) (Fintype.card X : ℂ)]
  rw [← Finset.smul_sum]
  simp only [← map_smul]
  rw [← map_sum, ← Q.adj_eq_sum, diagRow_aux_adj]

theorem dualA_conjTranspose_aux (i : Fin (D + 1)) :
    (Q.dualA i)ᴴ = (Fintype.card X : ℂ) • diagonal (fun y => Q.E i y x) := by
  have hv : (star fun y => Q.E i x y) = fun y => Q.E i y x := by
    funext y
    have h := congrFun (congrFun (Q.E_herm i) y) x
    rw [conjTranspose_apply] at h
    rw [Pi.star_apply]
    exact h
  rw [dualA, conjTranspose_smul, diagonal_conjTranspose, hv, star_natCast]

theorem trace_aux (a b : X → ℂ) (M K : Matrix X X ℂ) :
    trace (M * diagonal a * K * diagonal b) = ∑ z, (∑ y, M z y * a y * K y z) * b z := by
  rw [trace]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [diag_apply, mul_diagonal, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_diagonal]

theorem E_one_dualA_E_eq_zero {i j : Fin (D + 1)} (h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) :
    Q.E 1 * Q.dualA i * Q.E j = 0 := by
  set N := Q.E 1 * Q.dualA i * Q.E j with hN
  rw [← trace_mul_conjTranspose_self_eq_zero_iff]
  set c : ℂ := (Fintype.card X : ℂ)
  have hkrein : Q.E i * (Q.E 1 ⊙ Q.E j) * Q.E i = 0 := by
    rw [mul_assoc, Q.krein_band j i h.symm, mul_zero]
  have hNN : N * Nᴴ = Q.E 1 * Q.dualA i * Q.E j * (Q.dualA i)ᴴ * Q.E 1 := by
    rw [hN, conjTranspose_mul, conjTranspose_mul, Q.E_herm, Q.E_herm,
      ← mul_assoc (Q.E 1 * Q.dualA i * Q.E j) (Q.E j), mul_assoc (Q.E 1 * Q.dualA i) (Q.E j),
      Q.E_idem, ← mul_assoc]
  have htr : trace (N * Nᴴ) = trace (Q.E 1 * Q.dualA i * Q.E j * (Q.dualA i)ᴴ) := by
    rw [hNN, trace_mul_comm, ← mul_assoc, ← mul_assoc, ← mul_assoc, Q.E_idem]
  rw [htr, dualA_conjTranspose_aux, dualA]
  simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul]
  rw [trace_aux]
  have hzero : ∑ z, (∑ y, Q.E 1 z y * Q.E i x y * Q.E j y z) * Q.E i z x = 0 := by
    have h0 := congrFun (congrFun hkrein x) x
    rw [Matrix.zero_apply] at h0
    rw [← h0]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun (y : X) _ => ?_
    rw [hadamard_apply, Q.E_apply_comm 1 z y]
    ring
  rw [hzero, smul_zero, smul_zero]


/-! ### 6. The `θ*_i` are distinct (Lemma 22.2 (iv)) -/

/-! #### Entries of `E₀` and `E₁` -/

theorem card_ne_zero_aux (y : X) : (Fintype.card X : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨y⟩).ne'

theorem E1m_apply_aux (u v : X) : Y.E1m u v = Y.thetaNat (G.dist u v) := by
  unfold DRGData.E1m
  rw [Matrix.sum_apply, Finset.sum_eq_single (G.dist u v)]
  · rw [Matrix.smul_apply, distMatrix_apply, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro i _ hi
    rw [Matrix.smul_apply, distMatrix_apply, ite_eq_right (Ne.symm hi), smul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Y.diamAll u v))) h

theorem E_one_apply_aux (u v : X) :
    Q.E 1 u v = Y.thetaNat (G.dist u v) / (Fintype.card X : ℂ) := by
  have h := congrFun (congrFun Q.E_one u) v
  rw [Matrix.smul_apply, smul_eq_mul, E1m_apply_aux] at h
  rw [eq_div_iff (card_ne_zero_aux x), mul_comm]
  exact h

theorem E_zero_apply_aux (u v : X) : Q.E 0 u v = 1 / (Fintype.card X : ℂ) := by
  have h := congrFun (congrFun Q.E_zero u) v
  rw [Matrix.smul_apply, smul_eq_mul, allOnes_apply] at h
  rw [eq_div_iff (card_ne_zero_aux x), mul_comm]
  exact h

/-! #### `M` is closed under the Hadamard product -/

theorem hadamard_distMatrix_aux (i j : ℕ) :
    distMatrix (𝕜 := ℂ) G i ⊙ distMatrix (𝕜 := ℂ) G j
      = if i = j then distMatrix (𝕜 := ℂ) G i else 0 := by
  ext u v
  rw [hadamard_apply, distMatrix_apply, distMatrix_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, distMatrix_apply]
    by_cases h : G.dist u v = i
    · rw [ite_eq_left h, mul_one]
    · rw [ite_eq_right h, mul_zero]
  · rw [ite_eq_right hij, Matrix.zero_apply]
    by_cases h : G.dist u v = i
    · rw [ite_eq_left h, ite_eq_right (fun h' => hij (h.symm.trans h')), mul_zero]
    · rw [ite_eq_right h, zero_mul]

include Q in
theorem hadamard_mem_aux {m n : Matrix X X ℂ}
    (hm : m ∈ (boseMesner (𝕜 := ℂ) G).toSubmodule)
    (hn : n ∈ (boseMesner (𝕜 := ℂ) G).toSubmodule) :
    m ⊙ n ∈ (boseMesner (𝕜 := ℂ) G).toSubmodule := by
  rw [boseMesner_eq_span_distMatrix (x := x) Y.connected Y.drg Q.hbi D
    (by have := Y.hD; omega) Y.diamAll] at hm hn ⊢
  set S := Submodule.span ℂ (Set.range fun j : Fin (D + 1) => distMatrix (𝕜 := ℂ) G j)
  have base : ∀ i j : Fin (D + 1),
      distMatrix (𝕜 := ℂ) G i ⊙ distMatrix (𝕜 := ℂ) G j ∈ S := by
    intro i j
    rw [hadamard_distMatrix_aux]
    split_ifs
    · exact Submodule.subset_span ⟨i, rfl⟩
    · exact Submodule.zero_mem S
  have key : ∀ a ∈ S, ∀ b ∈ S, a ⊙ b ∈ S := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      intro b hb
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨j, rfl⟩ := hb
        exact base i j
      | zero => rw [Matrix.hadamard_zero]; exact Submodule.zero_mem S
      | add b b' _ _ hb hb' => rw [Matrix.hadamard_add]; exact Submodule.add_mem S hb hb'
      | smul c b _ hb => rw [Matrix.hadamard_smul]; exact Submodule.smul_mem S c hb
    | zero => intro b _; rw [Matrix.zero_hadamard]; exact Submodule.zero_mem S
    | add a a' _ _ ha ha' =>
      intro b hb
      rw [Matrix.add_hadamard]
      exact Submodule.add_mem S (ha b hb) (ha' b hb)
    | smul c a _ ha =>
      intro b hb
      rw [Matrix.smul_hadamard]
      exact Submodule.smul_mem S c (ha b hb)
  exact key m hm n hn

/-- The Krein expansion `E₁ ∘ E_h = ∑_j c_j E_j`. -/
theorem exists_hadamard_eq_sum_aux (h : Fin (D + 1)) :
    ∃ c : Fin (D + 1) → ℂ, Q.E 1 ⊙ Q.E h = ∑ j, c j • Q.E j := by
  have hmem : Q.E 1 ⊙ Q.E h ∈ Submodule.span ℂ (Set.range Q.E) := by
    rw [← Q.span_E]
    exact Q.hadamard_mem_aux (Q.E_mem 1) (Q.E_mem h)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  exact ⟨c, hc.symm⟩

/-! #### The submodule of matrices with equal `(u,v)` and `(u',v')` entries -/

/-- `{m | m u v = m u' v'}` as a submodule. -/
def pairEqSub_aux (u v u' v' : X) : Submodule ℂ (Matrix X X ℂ) where
  carrier := {m | m u v = m u' v'}
  zero_mem' := by
    show (0 : Matrix X X ℂ) u v = (0 : Matrix X X ℂ) u' v'
    rw [Matrix.zero_apply, Matrix.zero_apply]
  add_mem' := by
    intro a b ha hb
    have ha' : a u v = a u' v' := ha
    have hb' : b u v = b u' v' := hb
    show (a + b) u v = (a + b) u' v'
    rw [Matrix.add_apply, Matrix.add_apply, ha', hb']
  smul_mem' := by
    intro c a ha
    have ha' : a u v = a u' v' := ha
    show (c • a) u v = (c • a) u' v'
    rw [Matrix.smul_apply, Matrix.smul_apply, ha']

theorem mem_pairEqSub_aux {u v u' v' : X} {m : Matrix X X ℂ} :
    m ∈ pairEqSub_aux u v u' v' ↔ m u v = m u' v' := Iff.rfl

/-- If `E₁` takes the same value at `(u,v)` and `(u',v')`, so does every `E_k`. -/
theorem E_mem_pairEqSub_aux {u v u' v' : X} (h1 : Q.E 1 u v = Q.E 1 u' v')
    (k : Fin (D + 1)) : Q.E k ∈ pairEqSub_aux u v u' v' := by
  have hD3 := Y.hD
  set S := pairEqSub_aux u v u' v'
  suffices hall : ∀ n : ℕ, 1 ≤ n → ∀ k : Fin (D + 1), (k : ℕ) ≤ n → Q.E k ∈ S by
    exact hall D (by omega) k (by omega)
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro k hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with hk0 | hk1
    · have hk' : k = 0 := Fin.ext (by rw [hk0, Fin.val_zero])
      rw [hk', mem_pairEqSub_aux, Q.E_zero_apply_aux, Q.E_zero_apply_aux]
    · have hk' : k = 1 := Fin.ext (by rw [hk1, Fin.val_one', Nat.mod_eq_of_lt (by omega)])
      rw [hk', mem_pairEqSub_aux]
      exact h1
  | succ n hn ih =>
    intro k hk
    by_cases hkn : (k : ℕ) ≤ n
    · exact ih k hkn
    have hkv : (k : ℕ) = n + 1 := by omega
    have hnD : n < D + 1 := by have := k.isLt; omega
    set h : Fin (D + 1) := ⟨n, hnD⟩ with hh
    obtain ⟨c, hc⟩ := Q.exists_hadamard_eq_sum_aux h
    -- `E₁ ∘ E_h ∈ S`
    have hsumS : ∑ j, c j • Q.E j ∈ S := by
      rw [← hc, mem_pairEqSub_aux, hadamard_apply, hadamard_apply, h1,
        (mem_pairEqSub_aux.mp (ih h le_rfl))]
    -- coefficient of `E_k` is nonzero
    have hck : c k ≠ 0 := by
      intro h0
      apply Q.krein_ne h k (Or.inl (by rw [hkv]))
      rw [hc, Q.sum_smul_E_mul_E_aux, h0, zero_smul]
    -- all other terms lie in `S`
    have hrest : ∀ j ∈ Finset.univ.erase k, c j • Q.E j ∈ S := by
      intro j hj
      have hjk : j ≠ k := Finset.ne_of_mem_erase hj
      by_cases hjn : (j : ℕ) ≤ n
      · exact Submodule.smul_mem S (c j) (ih j hjn)
      · have hjv : (h : ℕ) + 1 < j := by
          have : (j : ℕ) ≠ k := fun e => hjk (Fin.ext e)
          show n + 1 < (j : ℕ)
          omega
        have hz := Q.krein_band h j (Or.inl hjv)
        rw [hc, Q.sum_smul_E_mul_E_aux] at hz
        rw [hz]
        exact Submodule.zero_mem S
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hsumS
    have hk : c k • Q.E k ∈ S := (S.add_mem_iff_left (S.sum_mem hrest)).mp hsumS
    have heq : Q.E k = (c k)⁻¹ • (c k • Q.E k) := by
      rw [smul_smul, inv_mul_cancel₀ hck, one_smul]
    rw [heq]
    exact Submodule.smul_mem S _ hk

theorem boseMesner_le_pairEqSub_aux {u v u' v' : X} (h1 : Q.E 1 u v = Q.E 1 u' v')
    {m : Matrix X X ℂ} (hm : m ∈ boseMesner (𝕜 := ℂ) G) : m ∈ pairEqSub_aux u v u' v' := by
  have hm' : m ∈ Submodule.span ℂ (Set.range Q.E) := by
    rw [← Q.span_E]
    exact hm
  refine (Submodule.span_le.mpr ?_) hm'
  rintro _ ⟨k, rfl⟩
  exact Q.E_mem_pairEqSub_aux h1 k

include Q in
theorem thetaStar_injective : Function.Injective Y.thetaStar := by
  intro a b hab
  by_contra hne
  have hne' : (b : ℕ) ≠ (a : ℕ) := fun e => hne (Fin.ext e.symm)
  obtain ⟨p, q, hpq⟩ := Y.diamExact
  have ha := a.isLt
  have hb := b.isLt
  obtain ⟨v, hv⟩ := exists_dist_eq_of_dist_eq Y.connected hpq (i := (a : ℕ)) (by omega)
  obtain ⟨v', hv'⟩ := exists_dist_eq_of_dist_eq Y.connected hpq (i := (b : ℕ)) (by omega)
  have h1 : Q.E 1 p v = Q.E 1 p v' := by
    rw [Q.E_one_apply_aux, Q.E_one_apply_aux, hv, hv', DRGData.thetaNat_of_le (by omega),
      DRGData.thetaNat_of_le (by omega), Fin.eta, Fin.eta, hab]
  have hA := Q.boseMesner_le_pairEqSub_aux h1
    (distMatrix_mem_boseMesner (x := x) Y.connected Y.drg Q.hbi (a : ℕ))
  rw [mem_pairEqSub_aux, distMatrix_apply, distMatrix_apply, ite_eq_left hv, hv', ite_eq_right hne'] at hA
  exact one_ne_zero hA


/-! ### Lemma 33.2 (ii) -/

/-- The right-hand side of Lemma 33.2 (ii): `E₁M* + E₁E*₀M + E₁E*₁M`. -/
def Delta : Submodule ℂ (Matrix X X ℂ) :=
  leftMulSpan (Q.E 1) (NbSub G x) ⊔ leftMulSpan (Q.E 1 * subconst (𝕜 := ℂ) G x 0) (MbSub G)
    ⊔ leftMulSpan (Q.E 1 * subconst (𝕜 := ℂ) G x 1) (MbSub G)

theorem le_Delta_1_aux : leftMulSpan (Q.E 1) (NbSub G x) ≤ Q.Delta :=
  le_sup_left.trans le_sup_left

theorem le_Delta_2_aux :
    leftMulSpan (Q.E 1 * subconst (𝕜 := ℂ) G x 0) (MbSub G) ≤ Q.Delta :=
  le_sup_right.trans le_sup_left

theorem le_Delta_3_aux :
    leftMulSpan (Q.E 1 * subconst (𝕜 := ℂ) G x 1) (MbSub G) ≤ Q.Delta :=
  le_sup_right

/-- `E₁ A*_i ∈ Δ`. -/
theorem E_one_dualA_mem_Delta_aux (i : Fin (D + 1)) : Q.E 1 * Q.dualA i ∈ Q.Delta :=
  Q.le_Delta_1_aux (leftMulSpan_mem (Q.dualA_mem i))

/-- `E₁ E*₀ E_j ∈ Δ`. -/
theorem E_one_subconst_zero_E_mem_Delta_aux (j : Fin (D + 1)) :
    Q.E 1 * subconst (𝕜 := ℂ) G x 0 * Q.E j ∈ Q.Delta :=
  Q.le_Delta_2_aux (leftMulSpan_mem (mem_MbSub.mpr (Q.E_mem j)))

/-- `E₁ E*₁ E_j ∈ Δ`. -/
theorem E_one_subconst_one_E_mem_Delta_aux (j : Fin (D + 1)) :
    Q.E 1 * subconst (𝕜 := ℂ) G x 1 * Q.E j ∈ Q.Delta :=
  Q.le_Delta_3_aux (leftMulSpan_mem (mem_MbSub.mpr (Q.E_mem j)))

/-- `E₁ A*_i = ∑_j E₁ A*_i E_j`. -/
theorem E_one_dualA_eq_sum_aux (i : Fin (D + 1)) :
    Q.E 1 * Q.dualA i = ∑ j, Q.E 1 * Q.dualA i * Q.E j := by
  rw [← Finset.mul_sum, Q.E_sum, Matrix.mul_one]

/-- `∑_i E₁ A*_i E_j = |X| E₁ E*₀ E_j`. -/
theorem sum_E_one_dualA_E_aux (j : Fin (D + 1)) :
    ∑ i, Q.E 1 * Q.dualA i * Q.E j
      = (Fintype.card X : ℂ) • (Q.E 1 * subconst (𝕜 := ℂ) G x 0 * Q.E j) := by
  rw [← Finset.sum_mul, ← Finset.mul_sum, Q.sum_dualA, Matrix.mul_smul, Matrix.smul_mul]

/-- `∑_i θ_i E₁ A*_i E_j = |X| E₁ E*₁ E_j`. -/
theorem sum_theta_E_one_dualA_E_aux (j : Fin (D + 1)) :
    ∑ i, Q.theta i • (Q.E 1 * Q.dualA i * Q.E j)
      = (Fintype.card X : ℂ) • (Q.E 1 * subconst (𝕜 := ℂ) G x 1 * Q.E j) := by
  have h : ∀ i, Q.theta i • (Q.E 1 * Q.dualA i * Q.E j)
      = Q.E 1 * (Q.theta i • Q.dualA i) * Q.E j := by
    intro i
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [Finset.sum_congr rfl (fun i _ => h i), ← Finset.sum_mul, ← Finset.mul_sum,
    Q.sum_theta_dualA, Matrix.mul_smul, Matrix.smul_mul]

/-- The two-term extraction: if every term `i ≠ i₀` of `∑_i (θ_i - c) E₁ A*_i E_j` lies in
`Δ` and `θ_{i₀} ≠ c`, then `E₁ A*_{i₀} E_j ∈ Δ`. -/
theorem mem_Delta_of_others_aux {i₀ j : Fin (D + 1)} {c : ℂ} (hc : Q.theta i₀ ≠ c)
    (h : ∀ i, i ≠ i₀ → (Q.theta i - c) • (Q.E 1 * Q.dualA i * Q.E j) ∈ Q.Delta) :
    Q.E 1 * Q.dualA i₀ * Q.E j ∈ Q.Delta := by
  have htot : ∑ i, (Q.theta i - c) • (Q.E 1 * Q.dualA i * Q.E j) ∈ Q.Delta := by
    have heq : ∑ i, (Q.theta i - c) • (Q.E 1 * Q.dualA i * Q.E j)
        = (Fintype.card X : ℂ) • (Q.E 1 * subconst (𝕜 := ℂ) G x 1 * Q.E j)
          - c • ((Fintype.card X : ℂ) • (Q.E 1 * subconst (𝕜 := ℂ) G x 0 * Q.E j)) := by
      rw [← Q.sum_theta_E_one_dualA_E_aux, ← Q.sum_E_one_dualA_E_aux, Finset.smul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [sub_smul]
    rw [heq]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Q.E_one_subconst_one_E_mem_Delta_aux j))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Q.E_one_subconst_zero_E_mem_Delta_aux j)))
  have hrest : ∑ i ∈ Finset.univ.erase i₀, (Q.theta i - c) • (Q.E 1 * Q.dualA i * Q.E j)
      ∈ Q.Delta :=
    Submodule.sum_mem _ (fun i hi => h i (Finset.ne_of_mem_erase hi))
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun i => (Q.theta i - c) • (Q.E 1 * Q.dualA i * Q.E j)) (Finset.mem_univ i₀)
  have hi₀ : (Q.theta i₀ - c) • (Q.E 1 * Q.dualA i₀ * Q.E j) ∈ Q.Delta := by
    have h2 : (Q.theta i₀ - c) • (Q.E 1 * Q.dualA i₀ * Q.E j)
        = ∑ i, (Q.theta i - c) • (Q.E 1 * Q.dualA i * Q.E j)
          - ∑ i ∈ Finset.univ.erase i₀, (Q.theta i - c) • (Q.E 1 * Q.dualA i * Q.E j) := by
      rw [← hsplit, add_sub_cancel_right]
    rw [h2]
    exact Submodule.sub_mem _ htot hrest
  have hne : Q.theta i₀ - c ≠ 0 := sub_ne_zero.mpr hc
  have hval : Q.E 1 * Q.dualA i₀ * Q.E j
      = (Q.theta i₀ - c)⁻¹ • ((Q.theta i₀ - c) • (Q.E 1 * Q.dualA i₀ * Q.E j)) := by
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [hval]
  exact Submodule.smul_mem _ _ hi₀

/-- **Lemma 33.2 (ii), pointwise form.** `E₁ A*_i E_j ∈ Δ` for all `i, j`. -/
theorem E_one_dualA_E_mem_Delta_aux (i j : Fin (D + 1)) :
    Q.E 1 * Q.dualA i * Q.E j ∈ Q.Delta := by
  have key : ∀ n : ℕ, ∀ i j : Fin (D + 1), (i : ℕ) + j = n →
      Q.E 1 * Q.dualA i * Q.E j ∈ Q.Delta := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i j hij
      have IH : ∀ i' j' : Fin (D + 1), (i' : ℕ) + j' < i + j →
          Q.E 1 * Q.dualA i' * Q.E j' ∈ Q.Delta :=
        fun i' j' h' => ih _ (by omega) i' j' rfl
      by_cases hband : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i
      · rw [Q.E_one_dualA_E_eq_zero hband]
        exact Submodule.zero_mem _
      rcases Nat.lt_or_ge (i : ℕ) j with hlt | hge
      · -- `j = i + 1`: use `E₁ A*_i = ∑_j' E₁ A*_i E_j'`.
        have hj : (j : ℕ) = i + 1 := by omega
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun j' => Q.E 1 * Q.dualA i * Q.E j') (Finset.mem_univ j)
        have hrest : ∑ j' ∈ Finset.univ.erase j, Q.E 1 * Q.dualA i * Q.E j' ∈ Q.Delta := by
          refine Submodule.sum_mem _ (fun j' hj' => ?_)
          have hne : (j' : ℕ) ≠ j := fun h => Finset.ne_of_mem_erase hj' (Fin.ext h)
          by_cases hb : (i : ℕ) + 1 < j'
          · rw [Q.E_one_dualA_E_eq_zero (Or.inl hb)]
            exact Submodule.zero_mem _
          · exact IH i j' (by omega)
        have hval : Q.E 1 * Q.dualA i * Q.E j
            = Q.E 1 * Q.dualA i - ∑ j' ∈ Finset.univ.erase j, Q.E 1 * Q.dualA i * Q.E j' := by
          rw [eq_sub_iff_add_eq, hsplit, ← Q.E_one_dualA_eq_sum_aux i]
        rw [hval]
        exact Submodule.sub_mem _ (Q.E_one_dualA_mem_Delta_aux i) hrest
      · -- `i ∈ {j, j + 1}`.
        have hlow : ∀ (i' : Fin (D + 1)) (c : ℂ), (i' : ℕ) < j →
            (Q.theta i' - c) • (Q.E 1 * Q.dualA i' * Q.E j) ∈ Q.Delta :=
          fun i' c h' => Submodule.smul_mem _ _ (IH i' j (by omega))
        have hhigh : ∀ (i' : Fin (D + 1)) (c : ℂ), (j : ℕ) + 1 < i' →
            (Q.theta i' - c) • (Q.E 1 * Q.dualA i' * Q.E j) ∈ Q.Delta := by
          intro i' c h'
          rw [Q.E_one_dualA_E_eq_zero (Or.inr h'), smul_zero]
          exact Submodule.zero_mem _
        rcases Nat.eq_or_lt_of_le hge with heq | hgt
        · -- `i = j`
          by_cases hjD : (j : ℕ) + 1 ≤ D
          · let k : Fin (D + 1) := ⟨j + 1, by omega⟩
            have hik : i ≠ k := fun h => by
              have := congrArg Fin.val h
              simp only [k] at this
              omega
            refine Q.mem_Delta_of_others_aux (c := Q.theta k)
              (Q.theta_injective.ne hik) (fun i' hi' => ?_)
            have hi'ne : (i' : ℕ) ≠ i := fun h => hi' (Fin.ext h)
            by_cases h1 : (i' : ℕ) < j
            · exact hlow i' _ h1
            by_cases h2 : (j : ℕ) + 1 < i'
            · exact hhigh i' _ h2
            have hi'k : i' = k := Fin.ext (by simp only [k]; omega)
            rw [hi'k, sub_self, zero_smul]
            exact Submodule.zero_mem _
          · refine Q.mem_Delta_of_others_aux (c := Q.theta i + 1)
              (fun h => by
                have h' : Q.theta i + 0 = Q.theta i + 1 := by rw [add_zero]; exact h
                exact zero_ne_one (add_left_cancel h')) (fun i' hi' => ?_)
            have hi'ne : (i' : ℕ) ≠ i := fun h => hi' (Fin.ext h)
            have hi'D : (i' : ℕ) < D + 1 := i'.isLt
            exact hlow i' _ (by omega)
        · -- `i = j + 1`
          have hij' : i ≠ j := fun h => by rw [h] at hgt; exact lt_irrefl _ hgt
          refine Q.mem_Delta_of_others_aux (c := Q.theta j)
            (Q.theta_injective.ne hij') (fun i' hi' => ?_)
          have hi'ne : (i' : ℕ) ≠ i := fun h => hi' (Fin.ext h)
          by_cases h1 : (i' : ℕ) < j
          · exact hlow i' _ h1
          by_cases h2 : (j : ℕ) + 1 < i'
          · exact hhigh i' _ h2
          have hi'j : i' = j := Fin.ext (by omega)
          rw [hi'j, sub_self, zero_smul]
          exact Submodule.zero_mem _
  exact key _ i j rfl

/-- **Lemma 33.2 (ii)** (the dual of `DRGData.eonemmstar`):
`E₁M*M ⊆ E₁M* + E₁E*₀M + E₁E*₁M`. -/
theorem E_one_mul_mem_Delta {n m : Matrix X X ℂ} (hn : n ∈ NbSub G x) (hm : m ∈ MbSub G) :
    Q.E 1 * n * m ∈ Q.Delta := by
  have hn' : n ∈ Submodule.span ℂ (Set.range Q.dualA) := Q.NbSub_le_span_dualA hn
  have hm' : m ∈ Submodule.span ℂ (Set.range Q.E) := by
    rw [← Q.span_E]
    exact hm
  clear hn hm
  induction hn' using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      induction hm' using Submodule.span_induction with
      | mem w hw =>
          obtain ⟨j, rfl⟩ := hw
          exact Q.E_one_dualA_E_mem_Delta_aux i j
      | zero =>
          rw [Matrix.mul_zero]
          exact Submodule.zero_mem _
      | add u v _ _ hu hv =>
          rw [Matrix.mul_add]
          exact Submodule.add_mem _ hu hv
      | smul c u _ hu =>
          rw [Matrix.mul_smul]
          exact Submodule.smul_mem _ _ hu
  | zero =>
      rw [Matrix.mul_zero, Matrix.zero_mul]
      exact Submodule.zero_mem _
  | add u v _ _ hu hv =>
      rw [Matrix.mul_add, Matrix.add_mul]
      exact Submodule.add_mem _ hu hv
  | smul c u _ hu =>
      rw [Matrix.mul_smul, Matrix.smul_mul]
      exact Submodule.smul_mem _ _ hu


end QPolyData

end Terwilliger
