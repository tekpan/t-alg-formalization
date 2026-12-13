/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.Notes.Schemes17to23

/-!
# Chapters 24–28: balanced conditions, dual eigenvalues, and the first eigenspace

This file completes the formalization of lectures 24–28 of the notes in the
`SchemeData` idiom of `Terwilliger/Schemes2.lean`:

* **Theorem 24.1** (`balanced`), direction (ia) ⇒ (ib), (ic), for *every* pair `(i,j)`,
  together with part (ii) (the coefficient formula) and the vector form (Claim 4), and the
  nondegeneracy of the representation;
* the instance used by **Lemma 28.1** (`EV`), so that Lemma 28.1 holds for every
  `Q`-polynomial distance-regular graph without the former `BalancedVectors` hypothesis;
* the unsatisfiability of the former all-distances form of that hypothesis.

Throughout, `Y : SchemeData X D` is a symmetric scheme whose idempotents are listed in
a `Q`-polynomial order, `θ*_j = q₁(j)` (`Y.qcoef 1 j`) are the dual eigenvalues of
`E = E₁`, and `ρ(y) = E₁ŷ` is `rho (Y.E 1) y`.
-/

set_option linter.unusedSectionVars false

open scoped Classical
open Matrix

noncomputable section

namespace Terwilliger

variable {X : Type*} [Fintype X] [DecidableEq X]

namespace SchemeData

variable {D : ℕ} (Y : SchemeData X D)

/-! ### Entry computations -/

/-- `A*_j(x)` is the diagonal matrix of its diagonal entries. -/
theorem dualA_eq_diagonal (x : X) (j : Fin (D + 1)) :
    Y.dualA x j = Matrix.diagonal (fun y => Y.dualA x j y y) := by
  ext y z
  by_cases hyz : y = z
  · subst hyz; rw [Matrix.diagonal_apply, ite_eq_left rfl]
  · rw [Matrix.diagonal_apply, ite_eq_right hyz, Y.dualA_apply_of_ne x j hyz]

/-- The `(u,v)` entry of `A*A_h - A_hA*` (`A* = A*₁(x)`): `(A*_{uu} - A*_{vv})(A_h)_{uv}`. -/
theorem commutator_apply (x : X) (h : Fin (D + 1)) (u v : X) :
    (Y.dualA x 1 * Y.A h - Y.A h * Y.dualA x 1) u v
      = (Y.dualA x 1 u u - Y.dualA x 1 v v) * Y.A h u v := by
  conv_lhs => rw [Y.dualA_eq_diagonal x 1]
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- The `(u,v)` entry of `A_iA*A_j`: the sum of `A*_{zz}` over
`z ∈ P^·_{ij}(u,v) = {z ∣ (u,z) ∈ R_i, (z,v) ∈ R_j}`. -/
theorem A_mul_dualA_mul_A_apply (x : X) (i j : Fin (D + 1)) (u v : X) :
    (Y.A i * Y.dualA x 1 * Y.A j) u v
      = ∑ z ∈ Finset.univ.filter (fun z => Y.scheme.rel i u z ∧ Y.scheme.rel j z v),
          Y.dualA x 1 z z := by
  conv_lhs => rw [Y.dualA_eq_diagonal x 1]
  rw [Matrix.mul_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_diagonal, Y.A_apply, Y.A_apply]
  by_cases h1 : Y.scheme.rel i u z <;> by_cases h2 : Y.scheme.rel j z v <;> simp [h1, h2]

/-- The matrix identity of Theorem 24.1, Claim 2 (ii), for the pair `(i,j)` at the base
vertex `x`, with coefficients `r`:
`A_iA*A_j - A_jA*A_i = ∑_{h ≠ 0} r_h (A*A_h - A_hA*)`. -/
def BalancedAt (x : X) (i j : Fin (D + 1)) (r : Fin (D + 1) → ℂ) : Prop :=
  Y.A i * Y.dualA x 1 * Y.A j - Y.A j * Y.dualA x 1 * Y.A i
    = ∑ h ∈ Finset.univ.filter (fun h : Fin (D + 1) => h ≠ 0),
        r h • (Y.dualA x 1 * Y.A h - Y.A h * Y.dualA x 1)

/-- The `(u,v)` entry of `∑_{h ≠ 0} r_h (A*A_h - A_hA*)` for `(u,v) ∈ R_ℓ`, `ℓ ≠ 0`. -/
theorem balancedRHS_apply (x : X) (r : Fin (D + 1) → ℂ) {u v : X} {ℓ : Fin (D + 1)}
    (hℓ : ℓ ≠ 0) (huv : Y.scheme.rel ℓ u v) :
    (∑ h ∈ Finset.univ.filter (fun h : Fin (D + 1) => h ≠ 0),
        r h • (Y.dualA x 1 * Y.A h - Y.A h * Y.dualA x 1)) u v
      = r ℓ * (Y.dualA x 1 u u - Y.dualA x 1 v v) := by
  rw [Matrix.sum_apply, Finset.sum_eq_single ℓ]
  · rw [Matrix.smul_apply, Y.commutator_apply, Y.A_apply, if_pos huv, smul_eq_mul, mul_one]
  · intro h _ hhℓ
    rw [Matrix.smul_apply, Y.commutator_apply, Y.A_apply,
      if_neg (fun hh => hhℓ (Y.rel_unique hh huv)), mul_zero, smul_zero]
  · intro hℓ'
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hℓ⟩) hℓ'

/-! ### Theorem 24.1, Claims 1–2: the matrix identity for every pair `(i,j)` -/

/-- Chapter 24, Claim 2 (i): the `D` commutators `A*A_h - A_hA*` (`h ≠ 0`) form a basis of
the space `L`, i.e. they span `balancedSpan x`. -/
theorem span_balancedFamily_eq (hX : 0 < Fintype.card X) (hne : ∀ j, Y.E j ≠ 0)
    (hdual : ∀ h : Fin (D + 1), h ≠ 0 → Y.qcoef 1 h ≠ Y.qcoef 1 0) (x : X)
    (hband : ∀ i k : Fin (D + 1), (i : ℕ) + 2 ≤ (k : ℕ) ∨ (k : ℕ) + 2 ≤ (i : ℕ) →
      Y.E i * Y.dualA x 1 * Y.E k = 0) :
    Submodule.span ℂ (Set.range (Y.balancedFamily x)) = Y.balancedSpan x := by
  have hind := Y.linearIndependent_balancedFamily hX hne hdual x
  have hVL : Submodule.span ℂ (Set.range (Y.balancedFamily x)) ≤ Y.balancedSpan x := by
    rw [Submodule.span_le]
    rintro M ⟨h, rfl⟩
    exact Y.balancedFamily_mem hband h
  have hfrV : Module.finrank ℂ ↥(Submodule.span ℂ (Set.range (Y.balancedFamily x))) = D := by
    rw [finrank_span_eq_card hind]
    simp
  have hfrL : Module.finrank ℂ ↥(Y.balancedSpan x) ≤
      Module.finrank ℂ ↥(Submodule.span ℂ (Set.range (Y.balancedFamily x))) := by
    rw [hfrV]
    exact Y.finrank_balancedSpan_le x
  exact Submodule.eq_of_le_of_finrank_le hVL hfrL

/-- **Theorem 24.1, Claim 2 (ii)** for an arbitrary pair `(i,j)`: under the band condition
and the distinctness `θ*_h ≠ θ*_0` (`h ≠ 0`), `A_iA*A_j - A_jA*A_i` expands in the
commutators `A*A_h - A_hA*`. -/
theorem exists_balancedAt (hX : 0 < Fintype.card X) (hne : ∀ j, Y.E j ≠ 0)
    (hdual : ∀ h : Fin (D + 1), h ≠ 0 → Y.qcoef 1 h ≠ Y.qcoef 1 0) (x : X)
    (hband : ∀ i k : Fin (D + 1), (i : ℕ) + 2 ≤ (k : ℕ) ∨ (k : ℕ) + 2 ≤ (i : ℕ) →
      Y.E i * Y.dualA x 1 * Y.E k = 0) (i j : Fin (D + 1)) :
    ∃ r, Y.BalancedAt x i j r := by
  have hXmem := Y.commutator_mem_of_mem hband (Y.A i) (Y.A_mem_span_E i) (Y.A j)
    (Y.A_mem_span_E j)
  rw [← Y.span_balancedFamily_eq hX hne hdual x hband] at hXmem
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hXmem
  refine ⟨fun h => if hh : h ≠ 0 then c ⟨h, hh⟩ else 0, ?_⟩
  rw [BalancedAt, ← hc]
  rw [Finset.sum_subtype (p := fun h : Fin (D + 1) => h ≠ 0)
    (s := Finset.univ.filter (fun h : Fin (D + 1) => h ≠ 0))
    (f := fun h => (if hh : h ≠ 0 then c ⟨h, hh⟩ else 0)
      • (Y.dualA x 1 * Y.A h - Y.A h * Y.dualA x 1))
    (fun x => by simp)]
  exact Finset.sum_congr rfl fun a _ => by
    show c a • Y.balancedFamily x a
      = (if hh : (a : Fin (D + 1)) ≠ 0 then c ⟨a.1, hh⟩ else 0)
        • (Y.dualA x 1 * Y.A a.1 - Y.A a.1 * Y.dualA x 1)
    rw [dite_eq_left a.2]
    rfl

/-! ### The dual eigenvalues are distinct (any `D ≥ 1`)

`Schemes2.lean` proves `qcoef_one_injective` under an extra hypothesis `3 ≤ D` that its
proof never uses.  The two statements below are the same proofs without it. -/

/-- The powers `1, A*₁, …, A*₁^D` are linearly independent (`D ≥ 1`). -/
theorem linearIndependent_powers_dualA_of_one_le (hX : 0 < Fintype.card X)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (hne : ∀ j, Y.E j ≠ 0) (hD1 : 1 ≤ D) (hY : Y.IsQPolynomial) (x : X)
    (hvan : ∀ i k : Fin (D + 1),
      Y.E i * Y.dualA x 1 * Y.E k = 0 ↔ Y.krein 1 i k = 0) :
    LinearIndependent ℂ (fun k : Fin (D + 1) => (Y.dualA x 1) ^ (k : ℕ)) := by
  set W := Submodule.span ℂ (Set.range fun j : Fin (D + 1) => Y.dualA x j) with hW
  have hfrW : Module.finrank ℂ ↥W = D + 1 := by
    rw [finrank_span_eq_card (Y.linearIndependent_dualA hX hne x)]
    simp
  have hle : Y.powersSpan x D ≤ W := by
    rw [powersSpan, Submodule.span_le]
    rintro M ⟨k, rfl⟩
    exact Y.pow_mem_span_dualA hX hE0 hne x (k : ℕ)
  have hge : W ≤ Y.powersSpan x D := by
    rw [Submodule.span_le]
    rintro M ⟨j, rfl⟩
    refine Y.powersSpan_mono x (show (j : ℕ) ≤ D from by omega) ?_
    exact Y.dualA_mem_powers hX hE0 hne hD1 hY hvan x (j : ℕ) (by omega)
  have heq : Y.powersSpan x D = W := le_antisymm hle hge
  rw [linearIndependent_iff_card_eq_finrank_span]
  have hspan : Submodule.span ℂ (Set.range fun k : Fin (D + 1) => (Y.dualA x 1) ^ (k : ℕ))
      = Y.powersSpan x D := rfl
  rw [Set.finrank, hspan, heq, hfrW]
  simp

/-- **Lemma 22.2, (i) ⇒ (iv) (distinctness part)**: for a `Q`-polynomial ordering the dual
eigenvalues `θ*_j = q₁(j)` are pairwise distinct (any `D ≥ 1`). -/
theorem qcoef_one_injective_of_one_le (hX : 0 < Fintype.card X)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (hne : ∀ j, Y.E j ≠ 0) (hD1 : 1 ≤ D) (hY : Y.IsQPolynomial) (x : X)
    (hvan : ∀ i k : Fin (D + 1),
      Y.E i * Y.dualA x 1 * Y.E k = 0 ↔ Y.krein 1 i k = 0) :
    Function.Injective (Y.qcoef 1) := by
  have hind := Y.linearIndependent_powers_dualA_of_one_le hX hE0 hne hD1 hY x hvan
  intro a b hab
  by_contra hne_ab
  set p : Polynomial ℂ := ∏ m ∈ (Finset.univ.erase b), (Polynomial.X - Polynomial.C (Y.qcoef 1 m))
    with hp
  have hfac : ∀ m ∈ (Finset.univ.erase b),
      (Polynomial.X - Polynomial.C (Y.qcoef 1 m)) ≠ 0 := by
    intro m _
    exact Polynomial.X_sub_C_ne_zero _
  have hdeg : p.natDegree = D := by
    rw [hp, Polynomial.natDegree_prod _ _ hfac]
    rw [Finset.sum_congr rfl (fun m _ => Polynomial.natDegree_X_sub_C (Y.qcoef 1 m))]
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    simp [Finset.card_erase_of_mem (Finset.mem_univ b)]
  have heval : ∀ m : Fin (D + 1), Polynomial.eval (Y.qcoef 1 m) p = 0 := by
    intro m
    rw [hp, Polynomial.eval_prod]
    by_cases hmb : m = b
    · subst hmb
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne_ab, Finset.mem_univ a⟩) ?_
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hab]
      ring
    · refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmb, Finset.mem_univ m⟩) ?_
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      ring
  have hdiag := Y.dualA_eq_diagonal x 1
  have hzero : Polynomial.aeval (Y.dualA x 1) p = 0 := by
    ext y z
    rw [Polynomial.aeval_eq_sum_range, Matrix.sum_apply, Matrix.zero_apply]
    by_cases hyz : y = z
    · subst hyz
      obtain ⟨m, hm, -⟩ := Y.scheme.rel_total y x
      have hterm : ∀ k ∈ Finset.range (p.natDegree + 1),
          (p.coeff k • (Y.dualA x 1) ^ k) y y = p.coeff k * (Y.qcoef 1 m) ^ k := by
        intro k _
        rw [Matrix.smul_apply, smul_eq_mul, hdiag, Matrix.diagonal_pow, Matrix.diagonal_apply,
          ite_eq_left rfl, Pi.pow_apply, Y.dualA_apply_self hX (j := 1) hm]
      rw [Finset.sum_congr rfl hterm, ← Polynomial.eval_eq_sum_range, heval m]
    · refine Finset.sum_eq_zero fun k _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul, hdiag, Matrix.diagonal_pow, Matrix.diagonal_apply,
        ite_eq_right hyz, mul_zero]
  have hp_ne : p ≠ 0 := by
    rw [hp]
    exact Finset.prod_ne_zero_iff.mpr (fun m _ => Polynomial.X_sub_C_ne_zero (Y.qcoef 1 m))
  have hcoeff : p.coeff p.natDegree ≠ 0 := by
    have h := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
    rwa [Polynomial.leadingCoeff] at h
  have hdep_range : (∑ k ∈ Finset.range (D + 1), p.coeff k • (Y.dualA x 1) ^ k) = 0 := by
    have h := hzero
    rw [Polynomial.aeval_eq_sum_range] at h
    rwa [hdeg] at h
  have hdep : (∑ k : Fin (D + 1), p.coeff (k : ℕ) • (Y.dualA x 1) ^ (k : ℕ)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => p.coeff i • (Y.dualA x 1) ^ i) (D + 1), hdep_range]
  have hk := Fintype.linearIndependent_iff.mp hind (fun k : Fin (D + 1) => p.coeff (k : ℕ)) hdep
    ⟨p.natDegree, by omega⟩
  exact hcoeff (by simpa using hk)

/-- Lemma 20.3 (ii) at `j = 1`, in the form used throughout: `E_iA*₁(x)E_k = 0 ⇔ q^k_{1i} = 0`
(with `hne`, `hherm`; every class is nonempty by `hne`). -/
theorem vanishing_one (hne : ∀ j, Y.E j ≠ 0) (hherm : ∀ j, (Y.E j)ᴴ = Y.E j) (x : X) :
    ∀ i k : Fin (D + 1), Y.E i * Y.dualA x 1 * Y.E k = 0 ↔ Y.krein 1 i k = 0 := by
  intro i k
  obtain ⟨z, hz⟩ := Y.exists_rel_left hne x k
  exact (Y.vanishing_condition hne hherm x i 1 k ⟨z, (Y.symm k z x).mp hz⟩).2

/-- For a `Q`-polynomial ordering, `θ*_h ≠ θ*_0` for `h ≠ 0`. -/
theorem qcoef_one_injective_of_qPolynomial (hD1 : 1 ≤ D) (hne : ∀ j, Y.E j ≠ 0)
    (hherm : ∀ j, (Y.E j)ᴴ = Y.E j)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (hY : Y.IsQPolynomial) : Function.Injective (Y.qcoef 1) := by
  have hX := Y.card_pos_of_E_ne_zero hne
  obtain ⟨x⟩ : Nonempty X := Fintype.card_pos_iff.mp hX
  exact Y.qcoef_one_injective_of_one_le hX hE0 hne hD1 hY x (Y.vanishing_one hne hherm x)

/-- **Theorem 24.1 (ia) ⇒ Claim 2 (ii), every pair `(i,j)`.**  For a `Q`-polynomial
ordering (`D ≥ 1`), at every base vertex `x` and for every `i, j` there are `r^h_{ij}` with
`A_iA*A_j - A_jA*A_i = ∑_{h ≥ 1} r^h_{ij}(A*A_h - A_hA*)`. -/
theorem exists_balancedAt_of_qPolynomial (hD1 : 1 ≤ D) (hne : ∀ j, Y.E j ≠ 0)
    (hherm : ∀ j, (Y.E j)ᴴ = Y.E j)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (hY : Y.IsQPolynomial) (x : X) (i j : Fin (D + 1)) :
    ∃ r, Y.BalancedAt x i j r := by
  have hX := Y.card_pos_of_E_ne_zero hne
  have hinj := Y.qcoef_one_injective_of_qPolynomial hD1 hne hherm hE0 hY
  refine Y.exists_balancedAt hX hne (fun h hh hc => hh (hinj hc)) x ?_ i j
  intro a b hab
  exact Y.band_of_qpoly hY (Y.vanishing_one hne hherm x) hD1 hab

/-! ### Theorem 24.1 (ii): the coefficients (Claim 3) -/

/-- The coefficient of Theorem 24.1 (ii):
`r^h_{ij} = p^h_{ij}(θ*_i - θ*_j)/(θ*_0 - θ*_h)`, with `θ*_m = q₁(m)`. -/
def balancedCoeff (i j h : Fin (D + 1)) : ℂ :=
  (Y.scheme.p h i j : ℂ) * (Y.qcoef 1 i - Y.qcoef 1 j) / (Y.qcoef 1 0 - Y.qcoef 1 h)

/-- On `P^ℓ_{ij}(x,y)` the sum of the `A*₁(x)_{zz}` is `p^ℓ_{ij} θ*_i`. -/
theorem sum_dualA_filter_base (hX : 0 < Fintype.card X) {x y : X} {ℓ : Fin (D + 1)}
    (hxy : Y.scheme.rel ℓ x y) (i j : Fin (D + 1)) :
    (∑ z ∈ Finset.univ.filter (fun z => Y.scheme.rel i x z ∧ Y.scheme.rel j z y),
        Y.dualA x 1 z z) = (Y.scheme.p ℓ i j : ℂ) * Y.qcoef 1 i := by
  rw [Finset.sum_congr rfl (fun z hz => Y.dualA_apply_self hX (j := 1)
    ((Y.symm i x z).mp (Finset.mem_filter.mp hz).2.1)), Finset.sum_const,
    Y.scheme.p_spec ℓ i j x y hxy, nsmul_eq_mul]

/-- **Theorem 24.1, Claim 3.**  If `A_iA*A_j - A_jA*A_i = ∑_{h≠0} r_h(A*A_h - A_hA*)` at the
base vertex `x`, then `r_ℓ(θ*_0 - θ*_ℓ) = p^ℓ_{ij}(θ*_i - θ*_j)` for every `ℓ ≠ 0` (realised
at `x`). -/
theorem balancedAt_coeff (hX : 0 < Fintype.card X) {x y : X} {ℓ : Fin (D + 1)} (hℓ : ℓ ≠ 0)
    (hxy : Y.scheme.rel ℓ x y) {i j : Fin (D + 1)} {r : Fin (D + 1) → ℂ}
    (hr : Y.BalancedAt x i j r) :
    r ℓ * (Y.qcoef 1 0 - Y.qcoef 1 ℓ)
      = (Y.scheme.p ℓ i j : ℂ) * (Y.qcoef 1 i - Y.qcoef 1 j) := by
  have hent := congrFun (congrFun hr x) y
  rw [Matrix.sub_apply, Y.A_mul_dualA_mul_A_apply, Y.A_mul_dualA_mul_A_apply,
    Y.sum_dualA_filter_base hX hxy, Y.sum_dualA_filter_base hX hxy,
    Y.balancedRHS_apply x r hℓ hxy,
    Y.dualA_apply_self hX (i := 0) ((Y.scheme.rel_zero x x).mpr rfl),
    Y.dualA_apply_self hX ((Y.symm ℓ x y).mp hxy), Y.scheme.p_comm ℓ j i] at hent
  rw [← hent]
  ring

/-- The coefficients of Claim 2 (ii) are the numbers of Theorem 24.1 (ii), independently of
the base vertex. -/
theorem balancedAt_coeff_eq (hX : 0 < Fintype.card X) (hne : ∀ j, Y.E j ≠ 0)
    {x : X} {ℓ : Fin (D + 1)} (hℓ : ℓ ≠ 0) (hdual : Y.qcoef 1 ℓ ≠ Y.qcoef 1 0)
    {i j : Fin (D + 1)} {r : Fin (D + 1) → ℂ} (hr : Y.BalancedAt x i j r) :
    r ℓ = Y.balancedCoeff i j ℓ := by
  obtain ⟨y, hy⟩ := Y.exists_rel_left hne x ℓ
  have h := Y.balancedAt_coeff hX hℓ ((Y.symm ℓ y x).mp hy) hr
  have hd : Y.qcoef 1 0 - Y.qcoef 1 ℓ ≠ 0 := sub_ne_zero.mpr (Ne.symm hdual)
  rw [balancedCoeff, ← h, mul_div_assoc, div_self hd, mul_one]

/-! ### Theorem 24.1, Claim 4: the vector form -/

/-- `∑_{z : (w,z) ∈ R_i, (y,z) ∈ R_j} ρ(z)` for `ρ(z) = E ẑ`. -/
def deltaSum (E : Matrix X X ℂ) (i j : Fin (D + 1)) (w y : X) : X → ℂ :=
  ∑ z ∈ Finset.univ.filter (fun z => Y.scheme.rel i w z ∧ Y.scheme.rel j y z), rho E z

theorem rho_E_apply (k : Fin (D + 1)) (z x : X) : rho (Y.E k) z x = Y.E k z x := by
  rw [rho_def, Y.r2e_col k z]
  exact Y.r2d_E_symm_apply k x z

theorem deltaSum_apply (k i j : Fin (D + 1)) (w y x : X) :
    Y.deltaSum (Y.E k) i j w y x
      = ∑ z ∈ Finset.univ.filter (fun z => Y.scheme.rel i w z ∧ Y.scheme.rel j z y),
          Y.E k z x := by
  rw [deltaSum, Finset.sum_apply]
  have hf : Finset.univ.filter (fun z => Y.scheme.rel i w z ∧ Y.scheme.rel j y z)
      = Finset.univ.filter (fun z => Y.scheme.rel i w z ∧ Y.scheme.rel j z y) :=
    Finset.filter_congr fun z _ => and_congr_right fun _ => Y.symm j y z
  rw [hf]
  exact Finset.sum_congr rfl fun z _ => Y.rho_E_apply k z x

/-- **Theorem 24.1, Claim 4 (vector form).**  Suppose the matrix identity of Claim 2 (ii)
holds for the pair `(i,j)` at every base vertex, and `θ*_h ≠ θ*_0` (`h ≠ 0`).  Then for
`(w,y) ∈ R_h`, `h ≠ 0`,
`∑_{(w,z)∈R_i,(y,z)∈R_j} ρ(z) - ∑_{(w,z)∈R_j,(y,z)∈R_i} ρ(z) = r^h_{ij}(ρ(w) - ρ(y))`
with `r^h_{ij} = p^h_{ij}(θ*_i - θ*_j)/(θ*_0 - θ*_h)`. -/
theorem balanced_vector (hne : ∀ j, Y.E j ≠ 0)
    (hdual : ∀ h : Fin (D + 1), h ≠ 0 → Y.qcoef 1 h ≠ Y.qcoef 1 0) {i j : Fin (D + 1)}
    (hmat : ∀ x, ∃ r, Y.BalancedAt x i j r) {h : Fin (D + 1)} (hh : h ≠ 0) {w y : X}
    (hwy : Y.scheme.rel h w y) :
    Y.deltaSum (Y.E 1) i j w y - Y.deltaSum (Y.E 1) j i w y
      = Y.balancedCoeff i j h • (rho (Y.E 1) w - rho (Y.E 1) y) := by
  have hX := Y.card_pos_of_E_ne_zero hne
  have hcard : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hX)
  funext x
  obtain ⟨r, hr⟩ := hmat x
  have hrh := Y.balancedAt_coeff_eq hX hne hh (hdual h hh) hr
  have hent := congrFun (congrFun hr w) y
  rw [Matrix.sub_apply, Y.A_mul_dualA_mul_A_apply, Y.A_mul_dualA_mul_A_apply,
    Y.balancedRHS_apply x r hh hwy, hrh] at hent
  simp only [Y.r2e_dualA_apply_self] at hent
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hent
  rw [Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, Y.deltaSum_apply, Y.deltaSum_apply,
    Y.rho_E_apply, Y.rho_E_apply, smul_eq_mul]
  apply mul_left_cancel₀ hcard
  rw [mul_sub, hent]
  ring

/-- **Nondegeneracy** (Theorem 24.1 (ia) ⇒ (ib), first half): if `θ*_h ≠ θ*_0` for `h ≠ 0`
then `ρ : x ↦ E₁x̂` is injective. -/
theorem rho_injective (hX : 0 < Fintype.card X)
    (hdual : ∀ h : Fin (D + 1), h ≠ 0 → Y.qcoef 1 h ≠ Y.qcoef 1 0) :
    Function.Injective (rho (Y.E 1)) := by
  intro w y hwy
  obtain ⟨h, hh, -⟩ := Y.scheme.rel_total w y
  have hcard : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hX)
  have h1 := congrFun hwy w
  rw [Y.rho_E_apply, Y.rho_E_apply, Y.r2e_E_apply_of_rel (i := 0)
    ((Y.scheme.rel_zero w w).mpr rfl), Y.r2e_E_apply_of_rel ((Y.symm h w y).mp hh)] at h1
  have h2 : Y.qcoef 1 0 = Y.qcoef 1 h := by
    have := mul_left_cancel₀ (one_div_ne_zero hcard) h1
    exact this
  by_cases hh0 : h = 0
  · subst hh0
    exact ((Y.scheme.rel_zero w y).mp hh)
  · exact absurd h2.symm (hdual h hh0)

/-- The two `Δ`-sums agree when `w = y`. -/
theorem deltaSum_self (E : Matrix X X ℂ) (i j : Fin (D + 1)) (w : X) :
    Y.deltaSum E i j w w = Y.deltaSum E j i w w := by
  rw [deltaSum, deltaSum]
  congr 1
  exact Finset.filter_congr fun z _ => and_comm

/-! ### Theorem 24.1, statement -/

/-- The balanced condition (ib) of Theorem 24.1 for the pair `(i,j)`, in vector form:
for all `x, y`, `∑_{(x,z)∈R_i,(y,z)∈R_j} ρ(z) - ∑_{(x,z)∈R_j,(y,z)∈R_i} ρ(z) ∈ Span(ρ(x)-ρ(y))`. -/
def BalancedPair (E : Matrix X X ℂ) (i j : Fin (D + 1)) : Prop :=
  ∀ x y : X, Y.deltaSum E i j x y - Y.deltaSum E j i x y
    ∈ Submodule.span ℂ {rho E x - rho E y}

/-- **Theorem 24.1** (`balanced`), parts **(i) (ia) ⇒ (ib) ⇒ (ic)** and **(ii)**, for a
`Q`-polynomial ordering `E₀ = |X|⁻¹J, E₁ = E, …` of a symmetric scheme (`D ≥ 1`):

* `ρ : x ↦ E₁x̂` is nondegenerate (injective);
* (ib): for every pair `(i,j)` the balanced condition `BalancedPair` holds (so in
  particular (ic), the pair `(1,2)`);
* (ii): for `(w,y) ∈ R_h`, `h ≠ 0`, the coefficient is
  `p^h_{ij}(θ*_i - θ*_j)/(θ*_0 - θ*_h)`.

Differences from the notes: the scheme need not be `P`-polynomial for this direction (the
notes assume it throughout the theorem; it is used only in the converse); the hypotheses
`hne` (each `Eⱼ ≠ 0`) and `hherm` (each `Eⱼ` Hermitian) record that the `Eⱼ` are the
primitive idempotents, which `SchemeData` does not (both hold for
`SchemeData.ofScheme`, see `Terwilliger/Notes/Schemes17to23.lean`); `hE0` is `E₀ = |X|⁻¹J`
from Definition 24.1. -/
theorem balanced_theorem (hD1 : 1 ≤ D) (hne : ∀ j, Y.E j ≠ 0)
    (hherm : ∀ j, (Y.E j)ᴴ = Y.E j)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (hY : Y.IsQPolynomial) :
    Function.Injective (rho (Y.E 1)) ∧
      (∀ i j : Fin (D + 1), Y.BalancedPair (Y.E 1) i j) ∧
      (∀ (i j h : Fin (D + 1)), h ≠ 0 → ∀ w y : X, Y.scheme.rel h w y →
        Y.deltaSum (Y.E 1) i j w y - Y.deltaSum (Y.E 1) j i w y
          = Y.balancedCoeff i j h • (rho (Y.E 1) w - rho (Y.E 1) y)) := by
  have hX := Y.card_pos_of_E_ne_zero hne
  have hinj := Y.qcoef_one_injective_of_qPolynomial hD1 hne hherm hE0 hY
  have hdual : ∀ h : Fin (D + 1), h ≠ 0 → Y.qcoef 1 h ≠ Y.qcoef 1 0 :=
    fun h hh hc => hh (hinj hc)
  have hvec : ∀ (i j h : Fin (D + 1)), h ≠ 0 → ∀ w y : X, Y.scheme.rel h w y →
      Y.deltaSum (Y.E 1) i j w y - Y.deltaSum (Y.E 1) j i w y
        = Y.balancedCoeff i j h • (rho (Y.E 1) w - rho (Y.E 1) y) :=
    fun i j h hh w y hwy => Y.balanced_vector hne hdual
      (fun x => Y.exists_balancedAt_of_qPolynomial hD1 hne hherm hE0 hY x i j) hh hwy
  refine ⟨Y.rho_injective hX hdual, fun i j => ?_, hvec⟩
  intro w y
  obtain ⟨h, hh, -⟩ := Y.scheme.rel_total w y
  by_cases hh0 : h = 0
  · subst hh0
    have hwy : w = y := (Y.scheme.rel_zero w y).mp hh
    subst hwy
    rw [Y.deltaSum_self, sub_self, sub_self]
    exact zero_mem _
  · rw [hvec i j h hh0 w y hh]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-! ### Lemma 28.1 for every `Q`-polynomial distance-regular graph -/

/-- **The instance of Theorem 24.1 used in Lemma 28.1** (`BalancedVectors`), derived from
`Q`-polynomiality.  Let the scheme be the distance scheme of a connected graph `Γ`
(`(u,v) ∈ R_i ⇔ ∂(u,v) = i`), `Q`-polynomial with respect to `E₁`, `D ≥ 3`.  Then for
`∂(w,y) = 3`, `∑_{∂(w,z)=1,∂(y,z)=2} ρ(z) - ∑_{∂(w,z)=2,∂(y,z)=1} ρ(z) = r(ρ(w)-ρ(y))` with
`r = r^3_{12} = c₃(θ*₁ - θ*₂)/(θ*₀ - θ*₃) ≠ 0` (`p^3_{12} = c₃ ≠ 0`; the `θ*` are distinct). -/
theorem balancedVectors_of_qPolynomial {G : SimpleGraph X} (hD : 3 ≤ D)
    (hne : ∀ j, Y.E j ≠ 0) (hherm : ∀ j, (Y.E j)ᴴ = Y.E j)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (hY : Y.IsQPolynomial) (hconn : G.Connected)
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ)) :
    BalancedVectors G (Y.E 1) := by
  intro w y hwy
  obtain ⟨-, -, hvec⟩ := Y.balanced_theorem (by omega) hne hherm hE0 hY
  have h1 : ((1 : Fin (D + 1)) : ℕ) = 1 := one_val_of_le (by omega)
  have h2 : ((2 : Fin (D + 1)) : ℕ) = 2 := by
    show 2 % (D + 1) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have h3 : ((3 : Fin (D + 1)) : ℕ) = 3 := by
    show 3 % (D + 1) = 3
    exact Nat.mod_eq_of_lt (by omega)
  have h0 : ((0 : Fin (D + 1)) : ℕ) = 0 := rfl
  have h3ne : (3 : Fin (D + 1)) ≠ 0 := fun hc => by
    have := congrArg Fin.val hc
    rw [h3, h0] at this
    omega
  have hwy3 : Y.scheme.rel 3 w y := (hrel 3 w y).mpr (by rw [h3]; exact hwy)
  have hv := hvec 1 2 3 h3ne w y hwy3
  -- the coefficient is nonzero
  have hinj := Y.qcoef_one_injective_of_qPolynomial (by omega) hne hherm hE0 hY
  have hp : (Y.scheme.p 3 1 2 : ℂ) ≠ 0 := by
    rw [← Y.scheme.p_spec 3 1 2 w y hwy3, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero,
      Finset.card_pos]
    obtain ⟨z, hz1, hz2⟩ := exists_dist_split hconn (u := w) (v := y) hwy (k := 2)
      (by norm_num)
    refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_, ?_⟩⟩
    · exact (hrel 1 w z).mpr (by rw [h1]; omega)
    · exact (hrel 2 z y).mpr (by rw [h2]; exact hz2)
  have h12 : Y.qcoef 1 1 - Y.qcoef 1 2 ≠ 0 := by
    refine sub_ne_zero.mpr fun hc => ?_
    have := congrArg Fin.val (hinj hc)
    rw [h1, h2] at this
    omega
  have h03 : Y.qcoef 1 0 - Y.qcoef 1 3 ≠ 0 := by
    refine sub_ne_zero.mpr fun hc => ?_
    have := congrArg Fin.val (hinj hc)
    rw [h0, h3] at this
    omega
  refine ⟨Y.balancedCoeff 1 2 3, ?_, ?_⟩
  · rw [balancedCoeff]
    exact div_ne_zero (mul_ne_zero hp h12) h03
  · rw [← hv, deltaSum, deltaSum]
    congr 1
    · congr 1
      exact Finset.filter_congr fun z _ => by rw [hrel 1 w z, hrel 2 y z, h1, h2]
    · congr 1
      exact Finset.filter_congr fun z _ => by rw [hrel 2 w z, hrel 1 y z, h1, h2]

/-- **Lemma 28.1** (`EV`), first assertion, for every `Q`-polynomial distance-regular graph:
`E₁V = Span{E₁ŷ ∣ ∂(x,y) ≤ 2}`.

The graph is given through its distance scheme (`hrel`); `Q`-polynomiality with respect to
`E₁` is `Y.IsQPolynomial` together with `hE0` (Definition 24.1); `hne`, `hherm` record that
the `Eⱼ` are the primitive idempotents (automatic for `SchemeData.ofScheme`). -/
theorem range_eq_nearSpan_of_qPolynomial {G : SimpleGraph X} (x : X) (hD : 3 ≤ D)
    (hne : ∀ j, Y.E j ≠ 0) (hherm : ∀ j, (Y.E j)ᴴ = Y.E j)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (hY : Y.IsQPolynomial) (hconn : G.Connected)
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ)) :
    LinearMap.range (Y.E 1).mulVecLin = nearSpan G x (Y.E 1) :=
  le_antisymm
    (range_le_nearSpan hconn hD (fun v => Y.dist_le_of_hrel hrel x v) (Y.E 1)
      (Y.balancedVectors_of_qPolynomial hD hne hherm hE0 hY hconn hrel))
    (nearSpan_le_range G x (Y.E 1))

/-- **Lemma 28.1** (`EV`), "in particular": `dim E₁V ≤ 1 + k₁ + k₂` for every `Q`-polynomial
distance-regular graph of diameter `D ≥ 3` (hypotheses as in
`range_eq_nearSpan_of_qPolynomial`). -/
theorem eigenspace_one_dim_of_qPolynomial {G : SimpleGraph X} (x : X) (hD : 3 ≤ D)
    (hne : ∀ j, Y.E j ≠ 0) (hherm : ∀ j, (Y.E j)ᴴ = Y.E j)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (hY : Y.IsQPolynomial) (hconn : G.Connected)
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ)) :
    Module.finrank ℂ (LinearMap.range (Y.E 1).mulVecLin) ≤ 1 + Y.kval 1 + Y.kval 2 :=
  eigenspace_one_dim_scheme (x := x) Y hconn hD hrel (fun v => Y.dist_le_of_hrel hrel x v)
    (Y.balancedVectors_of_qPolynomial hD hne hherm hE0 hY hconn hrel)

end SchemeData

/-! ### The former all-distances hypothesis is unsatisfiable -/

/-- The earlier draft of `BalancedVectors`: a nonzero coefficient at *every* distance
`1 ≤ h ≤ D`.  Recorded only to document why it was replaced (see
`balancedVectorsAllDistances_rho_eq`, `not_balancedVectorsAllDistances_of_qPolynomial`). -/
def BalancedVectorsAllDistances (G : SimpleGraph X) (D : ℕ) (E : Matrix X X ℂ) : Prop :=
  ∀ (w y : X) (h : ℕ), 1 ≤ h → h ≤ D → G.dist w y = h →
    ∃ r : ℂ, r ≠ 0 ∧
      (∑ z ∈ Finset.univ.filter (fun z => G.dist w z = 1 ∧ G.dist y z = 2), rho E z)
          - (∑ z ∈ Finset.univ.filter (fun z => G.dist w z = 2 ∧ G.dist y z = 1), rho E z)
        = r • (rho E w - rho E y)

/-- Under the all-distances draft, `ρ(w) = ρ(y)` whenever `4 ≤ ∂(w,y) ≤ D`: both sums are
empty. -/
theorem balancedVectorsAllDistances_rho_eq {G : SimpleGraph X} {D : ℕ} {E : Matrix X X ℂ}
    (hconn : G.Connected) (hbal : BalancedVectorsAllDistances G D E) {w y : X}
    (h4 : 4 ≤ G.dist w y) (hD : G.dist w y ≤ D) : rho E w = rho E y := by
  obtain ⟨r, hr0, hr⟩ := hbal w y (G.dist w y) (by omega) hD rfl
  have hempty1 : Finset.univ.filter (fun z => G.dist w z = 1 ∧ G.dist y z = 2) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun z _ hz => ?_
    obtain ⟨hz1, hz2⟩ := hz
    have htri := hconn.dist_triangle (u := w) (v := z) (w := y)
    rw [SimpleGraph.dist_comm (u := z)] at htri
    omega
  have hempty2 : Finset.univ.filter (fun z => G.dist w z = 2 ∧ G.dist y z = 1) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun z _ hz => ?_
    obtain ⟨hz1, hz2⟩ := hz
    have htri := hconn.dist_triangle (u := w) (v := z) (w := y)
    rw [SimpleGraph.dist_comm (u := z)] at htri
    omega
  rw [hempty1, hempty2, Finset.sum_empty, sub_self] at hr
  have := (smul_eq_zero.mp hr.symm).resolve_left hr0
  exact sub_eq_zero.mp this

namespace SchemeData

variable {D : ℕ} (Y : SchemeData X D)

/-- **The all-distances draft fails for every `Q`-polynomial distance-regular graph of
diameter `D ≥ 4`**: there is a pair at distance `4`, and `ρ` is injective. -/
theorem not_balancedVectorsAllDistances_of_qPolynomial {G : SimpleGraph X} (hD : 4 ≤ D)
    (hne : ∀ j, Y.E j ≠ 0) (hherm : ∀ j, (Y.E j)ᴴ = Y.E j)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (hY : Y.IsQPolynomial) (hconn : G.Connected)
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ)) :
    ¬ BalancedVectorsAllDistances G D (Y.E 1) := by
  intro hbal
  obtain ⟨hinj, -, -⟩ := Y.balanced_theorem (by omega) hne hherm hE0 hY
  obtain ⟨w, y, hwy⟩ := Y.rel_exists_of_E_ne_zero hne (4 : Fin (D + 1))
  have h4 : ((4 : Fin (D + 1)) : ℕ) = 4 := by
    show 4 % (D + 1) = 4
    exact Nat.mod_eq_of_lt (by omega)
  have hd : G.dist w y = 4 := by rw [(hrel 4 w y).mp hwy, h4]
  have heq := balancedVectorsAllDistances_rho_eq hconn hbal (w := w) (y := y) (by omega) (by omega)
  have hwy' : w = y := hinj heq
  subst hwy'
  rw [SimpleGraph.dist_self] at hd
  omega

end SchemeData

/-! ## Definition 24.1: `Q`-polynomial with respect to a primitive idempotent -/

namespace SchemeData

variable {D : ℕ} (Y : SchemeData X D)

/-- Reordering the primitive idempotents of `Y` by a permutation `σ`
(`E'ᵢ = E_{σ i}`, with the eigenvalues, dual eigenvalues and Krein parameters reindexed
accordingly). -/
def reindex (σ : Equiv.Perm (Fin (D + 1))) : SchemeData X D where
  scheme := Y.scheme
  symm := Y.symm
  E i := Y.E (σ i)
  E_idem i := Y.E_idem (σ i)
  E_orth i j hij := Y.E_orth (σ i) (σ j) (σ.injective.ne hij)
  E_sum := (Equiv.sum_comp σ Y.E).trans Y.E_sum
  E_mem i := Y.E_mem (σ i)
  pcoef i j := Y.pcoef i (σ j)
  A_eq i := (Y.A_eq i).trans (Equiv.sum_comp σ (fun j => Y.pcoef i j • Y.E j)).symm
  qcoef i j := Y.qcoef (σ i) j
  E_eq i := Y.E_eq (σ i)
  krein i j h := Y.krein (σ i) (σ j) (σ h)
  hadamard i j := (Y.hadamard (σ i) (σ j)).trans (by
    rw [← Equiv.sum_comp σ (fun h => Y.krein (σ i) (σ j) h • Y.E h)])

theorem reindex_E (σ : Equiv.Perm (Fin (D + 1))) (i : Fin (D + 1)) :
    (Y.reindex σ).E i = Y.E (σ i) := rfl

theorem reindex_krein (σ : Equiv.Perm (Fin (D + 1))) (i j h : Fin (D + 1)) :
    (Y.reindex σ).krein i j h = Y.krein (σ i) (σ j) (σ h) := rfl

/-- **Definition 24.1** (`q-poly-representation`): `Y` is `Q`-polynomial with respect to the
primitive idempotent `Eⱼ` when it is `Q`-polynomial for some ordering `E_{σ0}, E_{σ1}, …` of
the primitive idempotents with `E_{σ0} = E₀` and `E_{σ1} = Eⱼ`.  (In `SchemeData` the trivial
idempotent `|X|⁻¹J` is `E₀` whenever `hE0` holds; the condition `σ 0 = 0` keeps it first.) -/
def IsQPolynomialWrt (j : Fin (D + 1)) : Prop :=
  ∃ σ : Equiv.Perm (Fin (D + 1)), σ 0 = 0 ∧ σ 1 = j ∧ (Y.reindex σ).IsQPolynomial

/-- `Q`-polynomial in the given ordering means `Q`-polynomial with respect to `E₁`. -/
theorem isQPolynomialWrt_one (hY : Y.IsQPolynomial) : Y.IsQPolynomialWrt 1 :=
  ⟨1, rfl, rfl, hY⟩

end SchemeData

/-! ## Lemma 26.1 (`dual-eigenvalues`) -/

namespace SchemeData

variable {D : ℕ} (Y : SchemeData X D)

/-- Entry of `∑ₖ cₖAₖ` at a pair in `R_h`. -/
theorem sum_smul_A_apply_of_rel {h : Fin (D + 1)} {x y : X} (hxy : Y.scheme.rel h x y)
    (c : Fin (D + 1) → ℂ) : (∑ k, c k • Y.A k) x y = c h := by
  rw [Matrix.sum_apply, Finset.sum_eq_single h]
  · simp only [Matrix.smul_apply, SchemeData.A, AssociationScheme.assocMatrix_apply, if_pos hxy,
      smul_eq_mul, mul_one]
  · intro k _ hk
    have : ¬ Y.scheme.rel k x y := fun h' => hk (Y.rel_unique h' hxy)
    simp only [Matrix.smul_apply, SchemeData.A, AssociationScheme.assocMatrix_apply, if_neg this,
      smul_eq_mul, mul_zero]
  · simp

/-- The matrix `E = |X|⁻¹ ∑ᵢ θ*ᵢ Aᵢ` of Lemma 26.1. -/
def idemOf (θs : Fin (D + 1) → ℂ) : Matrix X X ℂ :=
  (1 / (Fintype.card X : ℂ)) • ∑ i, θs i • Y.A i

theorem A_one_mul_idemOf (θs : Fin (D + 1) → ℂ) :
    Y.A 1 * Y.idemOf θs
      = (1 / (Fintype.card X : ℂ)) • ∑ h, (∑ i, (Y.scheme.p h 1 i : ℂ) * θs i) • Y.A h := by
  unfold idemOf
  rw [Matrix.mul_smul, Matrix.mul_sum]
  congr 1
  simp_rw [Matrix.mul_smul]
  simp_rw [show ∀ i, Y.A 1 * Y.A i = ∑ h, (Y.scheme.p h 1 i : ℂ) • Y.A h from
    fun i => Y.scheme.assocMatrix_mul 1 i]
  simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]

theorem trace_idemOf (hX : 0 < Fintype.card X) (θs : Fin (D + 1) → ℂ) :
    (Y.idemOf θs).trace = θs 0 := by
  have hcard : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hX.ne'
  unfold idemOf
  rw [Matrix.trace_smul, Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, Y.trace_A, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (0 : Fin (D + 1)), if_pos (Finset.mem_univ _)]
  field_simp

theorem idemOf_mem (θs : Fin (D + 1) → ℂ) : Y.idemOf θs ∈ Y.scheme.boseMesnerSubmodule :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem rank_smul_E {c : ℂ} (hc : c ≠ 0) (j : Fin (D + 1)) : (c • Y.E j).rank = Y.mult j := by
  unfold Matrix.rank SchemeData.mult
  have : (c • Y.E j).mulVecLin = c • (Y.E j).mulVecLin := by
    ext v; simp [Matrix.smul_mulVec]
  rw [this, LinearMap.range_smul _ _ hc]

/-- **Lemma 26.1 (i)** (`dual-eigenvalues`), scheme form: for `θ*₀ ≠ 0` and
`E = |X|⁻¹ ∑ θ*ᵢAᵢ`, `θ` is an eigenvalue of `A₁` with primitive idempotent `E` iff
`∑ᵢ p^h_{1i} θ*ᵢ = θ θ*_h` for all `h` (the tridiagonal system of the notes when the scheme is
`P`-polynomial, where `p^h_{1,h-1} = c_h`, `p^h_{1h} = a_h`, `p^h_{1,h+1} = b_h`) and
`θ*₀ = rank E`.  Hypotheses: all `Eⱼ ≠ 0`, and the eigenvalues `p₁(j)` of `A₁` are distinct
(`hinj`; true for a distance-regular graph, where `A₁` generates the Bose–Mesner algebra). -/
theorem dual_eigenvalues (hne : ∀ j, Y.E j ≠ 0) (hinj : Function.Injective (Y.pcoef 1))
    (θ : ℂ) (θs : Fin (D + 1) → ℂ) (h0 : θs 0 ≠ 0) :
    (∃ j, Y.pcoef 1 j = θ ∧ Y.idemOf θs = Y.E j) ↔
      ((∀ h, ∑ i, (Y.scheme.p h 1 i : ℂ) * θs i = θ * θs h) ∧
        θs 0 = ((Y.idemOf θs).rank : ℂ)) := by
  have hX := Y.card_pos_of_E_ne_zero hne
  have hcard : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hX.ne'
  have hrec_iff : Y.A 1 * Y.idemOf θs = θ • Y.idemOf θs ↔
      ∀ h, ∑ i, (Y.scheme.p h 1 i : ℂ) * θs i = θ * θs h := by
    have hθE : θ • Y.idemOf θs = (1 / (Fintype.card X : ℂ)) • ∑ h, (θ * θs h) • Y.A h := by
      unfold idemOf
      rw [smul_comm, Finset.smul_sum]
      simp_rw [smul_smul]
    rw [Y.A_one_mul_idemOf, hθE]
    constructor
    · intro hEq h
      obtain ⟨x, y, hxy⟩ := Y.rel_exists_of_E_ne_zero hne h
      have := congrFun (congrFun hEq x) y
      simp only [Matrix.smul_apply, smul_eq_mul, Y.sum_smul_A_apply_of_rel hxy] at this
      exact mul_left_cancel₀ (one_div_ne_zero hcard) this
    · intro hrec
      simp_rw [hrec]
  constructor
  · rintro ⟨j, hj, hE⟩
    refine ⟨hrec_iff.1 (by rw [hE, ← hj]; exact Y.A_mul_E 1 j), ?_⟩
    rw [← Y.trace_idemOf hX θs, hE, r2d_trace_E]
    rfl
  · rintro ⟨hrec, hrank⟩
    have hAE := hrec_iff.2 hrec
    have hmem : Y.idemOf θs ∈ Submodule.span ℂ (Set.range Y.E) := by
      rw [Y.span_E_eq]; exact Y.idemOf_mem θs
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
    -- `c k (p₁(k) - θ) = 0`
    have hcoef : (fun k => c k * Y.pcoef 1 k) = fun k => θ * c k := by
      apply Y.coeff_eq_of_sum_E_eq hne
      have h1 : Y.A 1 * Y.idemOf θs = ∑ k, (c k * Y.pcoef 1 k) • Y.E k := by
        rw [← hc, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_smul, Y.A_mul_E, smul_smul]
      have h2 : θ • Y.idemOf θs = ∑ k, (θ * c k) • Y.E k := by
        rw [← hc, Finset.smul_sum]
        simp_rw [smul_smul]
      rw [← h1, ← h2, hAE]
    have hEne : Y.idemOf θs ≠ 0 := by
      intro h; apply h0; rw [← Y.trace_idemOf hX θs, h, Matrix.trace_zero]
    obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hEne
      rw [← hc]
      simp [hall]
    have hθj : Y.pcoef 1 j = θ := by
      have := congrFun hcoef j
      rw [mul_comm θ] at this
      exact mul_left_cancel₀ hj this
    have hck : ∀ k, k ≠ j → c k = 0 := by
      intro k hk
      by_contra hck
      have := congrFun hcoef k
      rw [mul_comm θ] at this
      exact hk (hinj ((mul_left_cancel₀ hck this).trans hθj.symm))
    have hEc : Y.idemOf θs = c j • Y.E j := by
      rw [← hc, Finset.sum_eq_single j]
      · intro k _ hk; rw [hck k hk, zero_smul]
      · simp
    have hm : (Y.mult j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (r2d_mult_ne_zero Y hne j)
    have hcj : c j = 1 := by
      have htr := Y.trace_idemOf hX θs
      rw [hEc, Matrix.trace_smul, r2d_trace_E, smul_eq_mul, hrank, hEc,
        Y.rank_smul_E hj] at htr
      have : c j * (Y.mult j : ℂ) = 1 * (Y.mult j : ℂ) := by rw [one_mul]; exact htr
      exact mul_right_cancel₀ hm this
    exact ⟨j, hθj, by rw [hEc, hcj, one_smul]⟩

/-- Spectral evaluation: `g(A₁) = ∑ₖ g(p₁(k)) Eₖ` for every polynomial `g`. -/
theorem aeval_A_one (g : Polynomial ℂ) :
    Polynomial.aeval (Y.A 1) g = ∑ k, g.eval (Y.pcoef 1 k) • Y.E k := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_add, add_smul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    simp only [Polynomial.eval_monomial]
    have hpow : ∀ m : ℕ, Y.A 1 ^ m = ∑ k, Y.pcoef 1 k ^ m • Y.E k := by
      intro m
      induction m with
      | zero => simp only [pow_zero, one_smul, Y.E_sum]
      | succ m ih =>
        rw [pow_succ, ih, show Y.A 1 = ∑ k, Y.pcoef 1 k • Y.E k from Y.A_eq 1,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.sum_eq_single k]
        · rw [smul_mul_smul_comm, Y.E_idem, pow_succ]
        · intro l _ hl
          rw [smul_mul_smul_comm, Y.E_orth k l (Ne.symm hl), smul_zero]
        · simp
    rw [hpow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul]

/-- If `A₁` generates the algebra (every `Aᵢ` is a polynomial in `A₁`), its eigenvalues
`p₁(0), …, p₁(D)` are distinct.  (Used to discharge `hinj` in Lemma 26.1.) -/
theorem pcoef_one_injective_of_poly (hne : ∀ j, Y.E j ≠ 0) (f : Fin (D + 1) → Polynomial ℂ)
    (hf : ∀ i, Polynomial.aeval (Y.A 1) (f i) = Y.scheme.assocMatrix i) :
    Function.Injective (Y.pcoef 1) := by
  intro j j' hjj'
  by_contra hne'
  set c : Fin (D + 1) → ℂ := fun i => (1 / (Fintype.card X : ℂ)) * Y.qcoef j i with hc
  set d : Fin (D + 1) → ℂ := fun k => ∑ i, c i * (f i).eval (Y.pcoef 1 k) with hd
  have hE : ∑ k, (if k = j then (1 : ℂ) else 0) • Y.E k = ∑ k, d k • Y.E k := by
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Y.E_eq j, Finset.smul_sum]
    simp_rw [smul_smul, ← hf, aeval_A_one, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hd, Finset.sum_smul]
  have h := Y.coeff_eq_of_sum_E_eq hne hE
  have h1 := congrFun h j
  have h2 := congrFun h j'
  simp only [if_true, Ne.symm hne', if_false] at h1 h2
  rw [hd] at h1 h2
  simp only at h1 h2
  rw [hjj'] at h1
  rw [← h1] at h2
  exact one_ne_zero h2.symm

/-- **Lemma 26.1 (i)** (`dual-eigenvalues`) for a `P`-polynomial scheme (`IsPTriangle`, the
setting of the notes): the hypothesis `hinj` of `dual_eigenvalues` holds, since by Lemma 18.1
every `Aᵢ` is a polynomial in `A₁`. -/
theorem dual_eigenvalues_of_isPTriangle (hne : ∀ j, Y.E j ≠ 0) (hD : 1 ≤ D)
    (htri : Y.scheme.IsPTriangle) (θ : ℂ) (θs : Fin (D + 1) → ℂ) (h0 : θs 0 ≠ 0) :
    (∃ j, Y.pcoef 1 j = θ ∧ Y.idemOf θs = Y.E j) ↔
      ((∀ h, ∑ i, (Y.scheme.p h 1 i : ℂ) * θs i = θ * θs h) ∧
        θs 0 = ((Y.idemOf θs).rank : ℂ)) := by
  have hX := Y.card_pos_of_E_ne_zero hne
  haveI : Nonempty X := Fintype.card_pos_iff.mp hX
  have hnd := Y.rel_exists_of_E_ne_zero hne
  obtain ⟨f, hf⟩ := Y.scheme.exists_poly_of_rel_iff_dist Y.symm hnd hD
    (Y.scheme.relGraph_connected_of_isPTriangle Y.symm hD htri)
    (Y.scheme.rel_iff_dist_of_isPTriangle Y.symm hD htri)
  exact Y.dual_eigenvalues hne (Y.pcoef_one_injective_of_poly hne f fun i => (hf i).2) θ θs h0


/-- The polynomials `pᵢ` of Lemma 26.1 (ii), evaluated at `θ`: `p₀ = 1`, `p₁ = θ`,
`p_{i+1} = (θ - aᵢ)pᵢ - b_{i-1}cᵢp_{i-1}` (from `λpᵢ = p_{i+1} + aᵢpᵢ + b_{i-1}cᵢp_{i-1}`). -/
def dualRecPoly (a b c : ℕ → ℂ) (θ : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => θ
  | (i + 2) => (θ - a (i + 1)) * dualRecPoly a b c θ (i + 1) - b i * c (i + 1) * dualRecPoly a b c θ i

/-- **Lemma 26.1 (ii)** (`dual-eigenvalues`), division-free: if `θ*` solves the tridiagonal
system `cⱼθ*_{j-1} + aⱼθ*ⱼ + bⱼθ*_{j+1} = θθ*ⱼ` (`0 ≤ j < D`, with `c₀ = a₀ = 0`), then
`θ*ᵢ · b₀b₁⋯b_{i-1} = pᵢ(θ) θ*₀` for `0 ≤ i ≤ D` (`b₀ = k`). -/
theorem dualRec_mul_prod (D : ℕ) (a b c θs : ℕ → ℂ) (θ : ℂ) (ha0 : a 0 = 0) (hc0 : c 0 = 0)
    (hrec : ∀ j, j < D → c j * θs (j - 1) + a j * θs j + b j * θs (j + 1) = θ * θs j) :
    ∀ i, i ≤ D → θs i * ∏ l ∈ Finset.range i, b l = dualRecPoly a b c θ i * θs 0 := by
  intro i
  induction i using Nat.twoStepInduction with
  | zero => intro _; simp [dualRecPoly]
  | one =>
    intro hi
    have := hrec 0 (by omega)
    simp only [ha0, hc0, zero_mul, zero_add] at this
    simp only [Finset.prod_range_one, dualRecPoly]
    rw [mul_comm]; exact this
  | more n ih0 ih1 =>
    intro hi
    have e0 := ih0 (by omega)
    have e1 := ih1 (by omega)
    have hr := hrec (n + 1) (by omega)
    rw [show n + 1 - 1 = n by omega] at hr
    rw [Finset.prod_range_succ] at e1
    rw [Finset.prod_range_succ, Finset.prod_range_succ, dualRecPoly]
    linear_combination (∏ l ∈ Finset.range n, b l) * b n * hr + (θ - a (n + 1)) * e1
      - b n * c (n + 1) * e0

/-- **Lemma 26.1 (ii)**, the notes' ratio form:
`θ*ᵢ/θ*₀ = pᵢ(θ)/(k b₁⋯b_{i-1})` (given `b₀, …, b_{D-1} ≠ 0` and `θ*₀ ≠ 0`). -/
theorem dualRec_ratio (D : ℕ) (a b c θs : ℕ → ℂ) (θ : ℂ) (ha0 : a 0 = 0) (hc0 : c 0 = 0)
    (hrec : ∀ j, j < D → c j * θs (j - 1) + a j * θs j + b j * θs (j + 1) = θ * θs j)
    (hb : ∀ l, l < D → b l ≠ 0) (h0 : θs 0 ≠ 0) {i : ℕ} (hi : i ≤ D) :
    θs i / θs 0 = dualRecPoly a b c θ i / ∏ l ∈ Finset.range i, b l := by
  have hprod : ∏ l ∈ Finset.range i, b l ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun l hl => hb l (by rw [Finset.mem_range] at hl; omega)
  rw [div_eq_div_iff h0 hprod]
  exact dualRec_mul_prod D a b c θs θ ha0 hc0 hrec i hi

end SchemeData

/-! ## Example 27.1: classical parameters -/

theorem gaussBinom_one_eq (i : ℕ) : gaussBinom 1 i = i := by simp [gaussBinom]

/-- **Example 27.1** (`classical-parameters`), the `D`-cube: `cᵢ = i`, `bᵢ = D - i` has classical
parameters `(q, α, σ) = (1, 0, 1)`. -/
theorem classicalParameters_cube (D : ℕ) :
    SchemeData.HasClassicalParameters (D := D) (fun i => (i : ℝ)) (fun i => (D : ℝ) - i) 1 0 1 := by
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> simp [gaussBinom_one_eq]

/-- **Example 27.1**, the Johnson graph `J(D,N)`: `cᵢ = i²`, `bᵢ = (D - i)(N - D - i)` has classical
parameters `(1, 1, N - D)`. -/
theorem classicalParameters_johnson (D N : ℕ) :
    SchemeData.HasClassicalParameters (D := D) (fun i => (i : ℝ) ^ 2)
      (fun i => ((D : ℝ) - i) * ((N : ℝ) - D - i)) 1 1 ((N : ℝ) - D) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp only [gaussBinom_one_eq, one_mul]
    rcases i with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]; push_cast; ring
  · simp only [gaussBinom_one_eq, one_mul]

/-- **Example 27.1**, the `q`-Johnson graph `J_q(D,N)`: `cᵢ = [i]²`,
`bᵢ = ([D] - [i])([N-D+1] - [i+1])` has classical parameters `(q, q, [N-D+1] - 1)`. -/
theorem classicalParameters_qJohnson (q : ℝ) (D N : ℕ) :
    SchemeData.HasClassicalParameters (D := D) (fun i => gaussBinom q i ^ 2)
      (fun i => (gaussBinom q D - gaussBinom q i) * (gaussBinom q (N - D + 1) - gaussBinom q (i + 1)))
      q q (gaussBinom q (N - D + 1) - 1) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rcases i with _ | n
    · simp [gaussBinom_zero]
    · have h := gaussBinom_sub_mul_pred q (i := n + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h ⊢
      rw [sq]; congr 1; linarith
  · have h := gaussBinom_mul_eq q i
    simp only
    congr 1
    linarith

/-- The HS memo to Example 27.1: for `q ≠ 1`,
`bᵢ = q(q^D - q^i)(q^{N-D} - q^i)/(q - 1)²` (division-free form). -/
theorem qJohnson_b_closed (q : ℝ) (D N i : ℕ) :
    (gaussBinom q D - gaussBinom q i) * (gaussBinom q (N - D + 1) - gaussBinom q (i + 1))
      * (q - 1) ^ 2 = q * (q ^ D - q ^ i) * (q ^ (N - D) - q ^ i) := by
  have h1 := gaussBinom_mul_sub_one q D
  have h2 := gaussBinom_mul_sub_one q i
  have h3 := gaussBinom_mul_sub_one q (N - D + 1)
  have h4 := gaussBinom_mul_sub_one q (i + 1)
  rw [pow_succ] at h3 h4
  have e : (gaussBinom q D - gaussBinom q i) * (gaussBinom q (N - D + 1) - gaussBinom q (i + 1))
      * (q - 1) ^ 2
      = ((gaussBinom q D) * (q - 1) - (gaussBinom q i) * (q - 1))
        * ((gaussBinom q (N - D + 1)) * (q - 1) - (gaussBinom q (i + 1)) * (q - 1)) := by ring
  rw [e, h1, h2, h3, h4]
  ring

/-! ## Lemma 27.1 (i): `θ = b₁/q - 1` is an eigenvalue, `θ ≠ k` -/

/-- The closed form of Lemma 27.1 (ii) solves the tridiagonal system of Lemma 26.1:
`cᵢρ_{i-1} + (k - cᵢ - bᵢ)ρᵢ + bᵢρ_{i+1} = θρᵢ` for `0 ≤ i ≤ D`, with `θ = b₁/q - 1`, `k = b₀`
(the computation of the HS memo to Lemma 27.1). -/
theorem classicalClosedForm_rec {D : ℕ} {c b : ℕ → ℝ} {q α σ : ℝ} (hq : q ≠ 0)
    (hc : SchemeData.HasClassicalParameters (D := D) c b q α σ) (hk : b 0 ≠ 0) (i : ℕ) :
    c i * classicalClosedForm q (b 1 / q - 1) (b 0) (i - 1)
      + (b 0 - c i - b i) * classicalClosedForm q (b 1 / q - 1) (b 0) i
      + b i * classicalClosedForm q (b 1 / q - 1) (b 0) (i + 1)
      = (b 1 / q - 1) * classicalClosedForm q (b 1 / q - 1) (b 0) i := by
  have hc0 : c 0 = 0 := by rw [hc.1 0]; simp [gaussBinom_zero]
  set θ := b 1 / q - 1 with hθ
  set k := b 0 with hkk
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    have hρ1 : classicalClosedForm q θ k 1 = θ / k := classicalClosedForm_one q θ k
    have hρ0 : classicalClosedForm q θ k (0 - 1) = 1 := classicalClosedForm_zero q θ k
    have hρ0' : classicalClosedForm q θ k 0 = 1 := classicalClosedForm_zero q θ k
    simp only [hρ0, hρ0', hρ1, hc0, ← hkk]
    have hkm : k * (θ / k) = θ := by rw [mul_comm]; exact div_mul_cancel₀ θ hk
    linarith
  · have hpred := classicalClosedForm_pred_sub q θ k hq hpos
    have hsucc := classicalClosedForm_succ_sub q θ k hq i
    have hcore := classical_core (D := D) hq hc hpos
    have hz1 : q ^ (1 - (i : ℤ)) = q * q ^ (-(i : ℤ)) := zpow_one_sub_eq_mul q hq (i : ℤ)
    have hz2 : q ^ (-(i : ℤ)) * q ^ i = 1 := zpow_neg_mul_pow q hq i
    have hz1' : q ^ (1 - (i : ℤ)) - q * q ^ (-(i : ℤ)) = 0 := by rw [hz1]; ring
    have hz2' : q ^ (-(i : ℤ)) * q ^ i - 1 = 0 := by rw [hz2]; ring
    have hβk : (θ / k - 1) * k = θ - k := by
      rw [sub_mul, one_mul, div_mul_cancel₀ θ hk]
    have hβk' : (θ / k - 1) * k - (θ - k) = 0 := by rw [hβk]; ring
    have hbi : b i = q * c i + (k * q ^ i + (θ - k) * gaussBinom q i * q) := by
      have h := hcore
      rw [← hkk, ← hθ] at h
      linarith
    have step : c i * classicalClosedForm q θ k (i - 1)
          + (k - c i - b i) * classicalClosedForm q θ k i
          + b i * classicalClosedForm q θ k (i + 1)
        = c i * (classicalClosedForm q θ k (i - 1) - classicalClosedForm q θ k i)
          + b i * (classicalClosedForm q θ k (i + 1) - classicalClosedForm q θ k i)
          + k * classicalClosedForm q θ k i := by ring
    rw [step, hpred, hsucc, hbi]
    simp only [classicalClosedForm]
    linear_combination
      (-(c i * (θ / k - 1)) - (θ - k) * (θ / k - 1) * gaussBinom q i) * hz1'
      + (k * (θ / k - 1)) * hz2' + (1 : ℝ) * hβk'

namespace SchemeData

variable {D : ℕ} (Y : SchemeData X D)

/-- If `A₁M = θM` for a nonzero `M` in the Bose–Mesner algebra, then `θ` is an eigenvalue
`p₁(j)` of `A₁`. -/
theorem exists_pcoef_eq_of_A_one_mul (hne : ∀ j, Y.E j ≠ 0) {M : Matrix X X ℂ}
    (hM : M ∈ Y.scheme.boseMesnerSubmodule) (hM0 : M ≠ 0) {θ : ℂ} (h : Y.A 1 * M = θ • M) :
    ∃ j, Y.pcoef 1 j = θ := by
  rw [← Y.span_E_eq] at hM
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hM
  have hcoef : (fun k => c k * Y.pcoef 1 k) = fun k => θ * c k := by
    apply Y.coeff_eq_of_sum_E_eq hne
    have h1 : Y.A 1 * ∑ k, c k • Y.E k = ∑ k, (c k * Y.pcoef 1 k) • Y.E k := by
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_smul, Y.A_mul_E, smul_smul]
    rw [← h1, h, Finset.smul_sum]
    simp_rw [smul_smul]
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hM0 (by simp [hall])
  have := congrFun hcoef j
  rw [mul_comm θ] at this
  exact ⟨j, mul_left_cancel₀ hj this⟩

/-- **Lemma 27.1 (i)** (`classical-parameters`): in a scheme whose intersection numbers
`p^h_{1i}` are those of a distance-regular graph, `cₕ = p^h_{1,h-1}`, `aₕ = p^h_{1h} = k - cₕ - bₕ`,
`bₕ = p^h_{1,h+1}` and `0` otherwise (hypothesis `hp`), with classical parameters `(q, α, σ)`,
`θ = b₁/q - 1` is an eigenvalue `p₁(j)` of `A = A₁`, and `θ ≠ k`.  Extra hypotheses: all
`Eⱼ ≠ 0`, `q ≠ 0`, `D ≥ 1` and `b₁ ≠ 0` (true in a distance-regular graph of diameter `≥ 2`). -/
theorem classical_parameters_eigenvalue (hne : ∀ j, Y.E j ≠ 0) (hD : 1 ≤ D)
    (c b : ℕ → ℝ) (q α σ : ℝ) (hc : HasClassicalParameters (D := D) c b q α σ) (hq : q ≠ 0)
    (hb1 : b 1 ≠ 0)
    (hp : ∀ (h i : ℕ) (hh : h < D + 1) (hi : i < D + 1), (Y.scheme.p ⟨h, hh⟩ 1 ⟨i, hi⟩ : ℝ)
      = (if i + 1 = h then c h else 0) + (if i = h then b 0 - c h - b h else 0)
        + (if i = h + 1 then b h else 0)) :
    (∃ j, Y.pcoef 1 j = ((b 1 / q - 1 : ℝ) : ℂ)) ∧ b 1 / q - 1 ≠ b 0 := by
  have hX := Y.card_pos_of_E_ne_zero hne
  have h1v : ((1 : Fin (D + 1)) : ℕ) = 1 := one_val_of_le hD
  have hfin1 : (⟨1, by omega⟩ : Fin (D + 1)) = 1 := Fin.ext h1v.symm
  have hfin0 : (⟨0, by omega⟩ : Fin (D + 1)) = 0 := Fin.ext (by simp)
  -- `k = b₀ = p^0_{11} > 0`
  have hk : 0 < b 0 := by
    have e := hp 0 1 (by omega) (by omega)
    rw [hfin0, hfin1] at e
    norm_num at e
    have hpos : 0 < Y.scheme.p 0 1 1 := Nat.pos_of_ne_zero (Y.kval_ne_zero_of_rel
      (Y.rel_exists_of_E_ne_zero hne 1))
    have : (0 : ℝ) < (Y.scheme.p 0 1 1 : ℝ) := by exact_mod_cast hpos
    rw [e] at this
    exact this
  have hc0 : c 0 = 0 := by rw [hc.1 0]; simp [gaussBinom_zero]
  have hrecN := classicalClosedForm_rec (D := D) hq hc hk.ne'
  set θ : ℝ := b 1 / q - 1 with hθ
  set ρ : ℕ → ℝ := classicalClosedForm q θ (b 0) with hρ
  have hbD : b D = 0 := by rw [hc.2 D]; ring
  -- the scheme recurrence `∑ᵢ p^h_{1i} ρᵢ = θ ρ_h`
  have hrec : ∀ h : Fin (D + 1), ∑ i : Fin (D + 1), (Y.scheme.p h 1 i : ℂ) * (ρ i : ℂ)
      = (θ : ℂ) * (ρ h : ℂ) := by
    intro h
    have hsum : ∑ i : Fin (D + 1), (Y.scheme.p h 1 i : ℝ) * ρ i = θ * ρ h := by
      have hp' : ∀ i : Fin (D + 1), (Y.scheme.p h 1 i : ℝ) * ρ i
          = (if (i : ℕ) + 1 = h then c h * ρ i else 0)
            + (if i = h then (b 0 - c h - b h) * ρ i else 0)
            + (if (i : ℕ) = h + 1 then b h * ρ i else 0) := by
        intro i
        have e := hp h i h.isLt i.isLt
        simp only [Fin.eta] at e
        rw [e]
        have : (i = h) ↔ ((i : ℕ) = h) := Fin.ext_iff
        simp only [add_mul, ite_mul, zero_mul, this]
      simp_rw [hp', Finset.sum_add_distrib]
      rw [Fin.sum_univ_eq_sum_range (fun i => if i + 1 = (h : ℕ) then c h * ρ i else 0),
        Fin.sum_univ_eq_sum_range (fun i => if i = (h : ℕ) + 1 then b h * ρ i else 0)]
      have e2 : (∑ i : Fin (D + 1), if i = h then (b 0 - c h - b h) * ρ i else 0)
          = (b 0 - c h - b h) * ρ h := by
        rw [Finset.sum_ite_eq' Finset.univ h, if_pos (Finset.mem_univ _)]
      rw [e2]
      have e1 : (∑ i ∈ Finset.range (D + 1), if i + 1 = (h : ℕ) then c h * ρ i else 0)
          = c h * ρ ((h : ℕ) - 1) := by
        rcases Nat.eq_zero_or_pos (h : ℕ) with h0 | hpos
        · rw [Finset.sum_eq_zero (fun i _ => by rw [if_neg (by omega)])]
          rw [h0, hc0, zero_mul]
        · rw [Finset.sum_eq_single ((h : ℕ) - 1)]
          · rw [if_pos (by omega)]
          · intro i _ hi; rw [if_neg (by omega)]
          · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn
      have e3 : (∑ i ∈ Finset.range (D + 1), if i = (h : ℕ) + 1 then b h * ρ i else 0)
          = b h * ρ ((h : ℕ) + 1) := by
        rw [Finset.sum_ite_eq' (Finset.range (D + 1)) ((h : ℕ) + 1)]
        split_ifs with hmem
        · rfl
        · have : (h : ℕ) = D := by rw [Finset.mem_range] at hmem; omega
          rw [this, hbD, zero_mul]
      rw [e1, e3]
      have := hrecN h
      linarith
    exact_mod_cast hsum
  -- `A₁ E' = θ E'` for `E' = |X|⁻¹ ∑ ρᵢ Aᵢ`
  set θs : Fin (D + 1) → ℂ := fun i => (ρ i : ℂ) with hθs
  have hAE : Y.A 1 * Y.idemOf θs = (θ : ℂ) • Y.idemOf θs := by
    rw [Y.A_one_mul_idemOf, idemOf, smul_comm (θ : ℂ), Finset.smul_sum (r := (θ : ℂ))]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [smul_smul]
    exact congrArg (· • Y.A h) (hrec h)
  have hE0 : Y.idemOf θs ≠ 0 := by
    intro h
    have := Y.trace_idemOf hX θs
    rw [h, Matrix.trace_zero] at this
    have h1 : θs 0 = 1 := by
      simp only [hθs, Fin.val_zero, hρ, classicalClosedForm_zero, Complex.ofReal_one]
    rw [h1] at this
    exact zero_ne_one this
  refine ⟨Y.exists_pcoef_eq_of_A_one_mul hne (Y.idemOf_mem θs) hE0 hAE, ?_⟩
  -- `θ ≠ k`: otherwise `q c_D - b_D = -k q^D`, so `c_D = -k q^{D-1} < 0`
  intro hθk
  have hD2 : 2 ≤ D := by
    by_contra hlt
    have hD1 : D = 1 := by omega
    exact hb1 (hD1 ▸ hbD)
  have hb1' : 0 < b 1 := by
    have e := hp 1 2 (by omega) (by omega)
    norm_num at e
    have : (0 : ℝ) ≤ (Y.scheme.p ⟨1, by omega⟩ 1 ⟨2, by omega⟩ : ℝ) := Nat.cast_nonneg _
    rw [e] at this
    exact lt_of_le_of_ne this (Ne.symm hb1)
  have hqpos : 0 < q := by
    have h1 : 0 < b 1 / q := by linarith
    rcases lt_or_gt_of_ne hq with hneg | hpos
    · exact absurd h1 (not_lt.2 (div_nonpos_of_nonneg_of_nonpos hb1'.le hneg.le))
    · exact hpos
  have hcD : 0 ≤ c D := by
    have e := hp D (D - 1) (by omega) (by omega)
    simp only [show D - 1 + 1 = D from by omega, show D - 1 ≠ D from by omega,
      show D - 1 ≠ D + 1 from by omega, if_true, if_false, add_zero] at e
    have : (0 : ℝ) ≤ (Y.scheme.p ⟨D, by omega⟩ 1 ⟨D - 1, by omega⟩ : ℝ) := Nat.cast_nonneg _
    rw [e] at this
    simpa using this
  have hcore := classical_core (D := D) hq hc (i := D) hD
  rw [hbD, ← hθ, hθk, sub_self, zero_mul, zero_mul, add_zero] at hcore
  have h1 : 0 ≤ q * c D := mul_nonneg hqpos.le hcD
  have h2 : 0 < b 0 * q ^ D := mul_pos hk (pow_pos hqpos D)
  linarith

end SchemeData

end Terwilliger
