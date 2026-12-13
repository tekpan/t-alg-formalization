/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.Notes.Tridiagonal29to30
import Terwilliger.Notes.Ch09to10
import Terwilliger.Notes.Ch11to13

/-!
# Further results from the notes: Theorem 29.1 for all `D`

* **Theorem 29.1 (i)** (`aastar`): for semisimple `A, A*` (written `A = ∑ θᵢEᵢ`,
  `A* = ∑ θ*ᵢE*ᵢ`) whose idempotent orderings satisfy (eastare), (estaraestar), `R = D`;
* **Theorem 29.1 (ii), (iii)** in a `P`- and `Q`-polynomial scheme, for every `D ≥ 1`: both
  cubic relations (aastar) and (astara) with a common `β`, and the formulas (beta), (betastar),
  (gamma1), (gammastar), (delta), (deltastar); uniqueness of `γ*`, `δ*` for `D ≥ 3`;
* **Lemma 21.2** (`autom-of-norton-algebra`): `Aut(Y)` acts on `E_jV` by Norton-algebra
  automorphisms, as a group homomorphism, irreducibly when the relations are the orbits;
* **Proposition 13.1 (ii)** (`dim-diameter`), both cases at once (regular and biregular), and
  **Proposition 13.1 (iii)** (biregular, `d⁺` odd ⇒ regular);
* the **note after Theorem 16.1** (`pᵢ = pᵢ^W + γ_{i-1}p^W_{i-1} - cᵢ(p^W_{i-1} + γ_{i-2}p^W_{i-2})`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped Classical
open Matrix

noncomputable section

namespace Terwilliger

/-! ## Theorem 29.1 (i): `R = D` -/

section Abstract

variable {𝕜 : Type*} [Field 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- `A^m = ∑ θᵢ^m Eᵢ` for `A = ∑ θᵢEᵢ` with a complete system of orthogonal idempotents. -/
theorem pow_eq_sum_idem {D : ℕ} (A : Matrix n n 𝕜) (E : Fin (D + 1) → Matrix n n 𝕜)
    (θ : Fin (D + 1) → 𝕜) (hA : A = ∑ i, θ i • E i)
    (hE : ∀ i j, E i * E j = if i = j then E i else 0) (hEs : ∑ i, E i = 1) (m : ℕ) :
    A ^ m = ∑ i, θ i ^ m • E i := by
  induction m with
  | zero => simp [hEs]
  | succ m ih =>
    rw [pow_succ, ih, hA, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single i]
    · rw [Matrix.smul_mul, Matrix.mul_smul, hE, if_pos rfl, smul_smul, pow_succ]
    · intro j _ hji
      rw [Matrix.smul_mul, Matrix.mul_smul, hE, if_neg (Ne.symm hji), smul_zero, smul_zero]
    · simp

/-- `p(A) = ∑ p(θᵢ) Eᵢ`. -/
theorem aeval_eq_sum_idem {D : ℕ} (A : Matrix n n 𝕜) (E : Fin (D + 1) → Matrix n n 𝕜)
    (θ : Fin (D + 1) → 𝕜) (hA : A = ∑ i, θ i • E i)
    (hE : ∀ i j, E i * E j = if i = j then E i else 0) (hEs : ∑ i, E i = 1)
    (p : Polynomial 𝕜) : Polynomial.aeval A p = ∑ i, p.eval (θ i) • E i := by
  rw [Polynomial.aeval_eq_sum_range]
  simp_rw [pow_eq_sum_idem A E θ hA hE hEs, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul, Polynomial.eval_eq_sum_range]

/-- If `A = ∑_{i=0}^D θᵢEᵢ` then every power `A^R` is a combination of `A⁰, …, A^D`. -/
theorem pow_mem_span_low {D : ℕ} (A : Matrix n n 𝕜) (E : Fin (D + 1) → Matrix n n 𝕜)
    (θ : Fin (D + 1) → 𝕜) (hA : A = ∑ i, θ i • E i)
    (hE : ∀ i j, E i * E j = if i = j then E i else 0) (hEs : ∑ i, E i = 1) (R : ℕ) :
    ∃ c : ℕ → 𝕜, A ^ R = ∑ j ∈ Finset.range (D + 1), c j • A ^ j := by
  set q : Polynomial 𝕜 := ∏ i, (Polynomial.X - Polynomial.C (θ i)) with hq
  have hqm : q.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hqdeg : q.natDegree = D + 1 := by
    rw [hq, Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp
  have hq0 : Polynomial.aeval A q = 0 := by
    rw [aeval_eq_sum_idem A E θ hA hE hEs]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hq, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp), zero_smul]
  set r := (Polynomial.X ^ R : Polynomial 𝕜) %ₘ q
  have hr : Polynomial.aeval A (Polynomial.X ^ R : Polynomial 𝕜) = Polynomial.aeval A r := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div (Polynomial.X ^ R) q]
    rw [map_add, map_mul, hq0, zero_mul, add_zero]
  have hrdeg : r.natDegree < D + 1 := by
    rw [← hqdeg]
    exact Polynomial.natDegree_modByMonic_lt _ hqm (by
      intro h; have := congrArg Polynomial.natDegree h; rw [hqdeg] at this; simp at this)
  refine ⟨fun j => r.coeff j, ?_⟩
  rw [← Polynomial.aeval_X_pow (R := 𝕜) (x := A) (n := R), hr, Polynomial.aeval_eq_sum_range' hrdeg]

/-- One half of **Theorem 29.1 (i)**: if `A = ∑_{i=0}^D θᵢEᵢ` and the idempotents
`E*₀, …, E*_R` satisfy `E*ᵢA^hE*ⱼ = 0` for `h < |i-j|` and `E*_RA^RE*₀ ≠ 0`, then `R ≤ D`. -/
theorem le_of_banded {D R : ℕ} (A : Matrix n n 𝕜) (E : Fin (D + 1) → Matrix n n 𝕜)
    (θ : Fin (D + 1) → 𝕜) (hA : A = ∑ i, θ i • E i)
    (hE : ∀ i j, E i * E j = if i = j then E i else 0) (hEs : ∑ i, E i = 1)
    (F : Fin (R + 1) → Matrix n n 𝕜)
    (hF : ∀ (h : ℕ) (i j : Fin (R + 1)), h < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      F i * A ^ h * F j = 0)
    (hF' : F (Fin.last R) * A ^ R * F 0 ≠ 0) : R ≤ D := by
  by_contra hRD
  push Not at hRD
  obtain ⟨c, hc⟩ := pow_mem_span_low A E θ hA hE hEs R
  apply hF'
  rw [hc, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hF j (Fin.last R) 0 (by
    rw [Finset.mem_range] at hj
    simp only [Fin.val_last, Fin.val_zero, Nat.cast_zero, sub_zero, Int.natAbs_natCast]
    omega), smul_zero]

/-- **Theorem 29.1 (i)** (`aastar`): `R = D`.  Here `A = ∑_{i=0}^D θᵢEᵢ` and
`A* = ∑_{i=0}^R θ*ᵢE*ᵢ` for complete systems of orthogonal idempotents (this is how the
semisimplicity of `A, A*` and the two orderings of their primitive idempotents enter), and
(eastare), (estaraestar) are `h1`, `h1'`, `h2`, `h2'`.  Only the instances
`E_D A*^D E₀ ≠ 0` and `E*_R A^R E*₀ ≠ 0` of the non-vanishing halves are used, and neither
distinctness of the `θᵢ` nor `K = ℂ` is needed. -/
theorem aastar_R_eq_D {D R : ℕ} (A As : Matrix n n 𝕜) (E : Fin (D + 1) → Matrix n n 𝕜)
    (F : Fin (R + 1) → Matrix n n 𝕜) (θ : Fin (D + 1) → 𝕜) (θs : Fin (R + 1) → 𝕜)
    (hA : A = ∑ i, θ i • E i) (hAs : As = ∑ i, θs i • F i)
    (hE : ∀ i j, E i * E j = if i = j then E i else 0) (hEs : ∑ i, E i = 1)
    (hF : ∀ i j, F i * F j = if i = j then F i else 0) (hFs : ∑ i, F i = 1)
    (h1 : ∀ (h : ℕ) (i j : Fin (D + 1)), h < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      E i * As ^ h * E j = 0)
    (h1' : ∀ i j : Fin (D + 1), E i * As ^ Int.natAbs ((i : ℤ) - (j : ℤ)) * E j ≠ 0)
    (h2 : ∀ (h : ℕ) (i j : Fin (R + 1)), h < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      F i * A ^ h * F j = 0)
    (h2' : ∀ i j : Fin (R + 1), F i * A ^ Int.natAbs ((i : ℤ) - (j : ℤ)) * F j ≠ 0) :
    R = D := by
  have hR := le_of_banded A E θ hA hE hEs F h2 (by
    have := h2' (Fin.last R) 0
    simpa using this)
  have hD := le_of_banded As F θs hAs hF hFs E h1 (by
    have := h1' (Fin.last D) 0
    simpa using this)
  omega

end Abstract

/-! ## Theorem 29.1 (ii), (iii) in a `P`- and `Q`-polynomial scheme, both relations -/

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- From a single `β` satisfying the three-term recurrence
`β(θ_{i+1} - θ_{i+2}) = θᵢ - θ_{i+1} + θ_{i+2} - θ_{i+3}` (`i + 3 ≤ D`), the scalars
`γ = θ₀ - βθ₁ + θ₂`, `δ = θ₀² - βθ₀θ₁ + θ₁² - γ(θ₀ + θ₁)` satisfy (gamma1) and (delta) for
every `i` (the scalar part of the proof of Theorem 29.1 (iii)). -/
theorem exists_gamma_delta (θ : ℕ → ℂ) (D : ℕ) (β : ℂ)
    (hrec : ∀ i : ℕ, i + 3 ≤ D → β * (θ (i + 1) - θ (i + 2))
      = θ i - θ (i + 1) + θ (i + 2) - θ (i + 3)) :
    ∃ γ δ : ℂ, (∀ i : ℕ, i + 2 ≤ D → γ = θ i - β * θ (i + 1) + θ (i + 2)) ∧
      (∀ i : ℕ, i + 1 ≤ D → δ = θ i ^ 2 - β * θ i * θ (i + 1) + θ (i + 1) ^ 2
        - γ * (θ i + θ (i + 1))) := by
  set γ := θ 0 - β * θ 1 + θ 2
  have hγ : ∀ i : ℕ, i + 2 ≤ D → γ = θ i - β * θ (i + 1) + θ (i + 2) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hrec i (by omega)
      rw [show i + 1 + 1 = i + 2 by omega, show i + 1 + 2 = i + 3 by omega]
      linear_combination h1 - h2
  refine ⟨γ, θ 0 ^ 2 - β * θ 0 * θ 1 + θ 1 ^ 2 - γ * (θ 0 + θ 1), hγ, ?_⟩
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := hγ i (by omega)
    rw [show i + 1 + 1 = i + 2 by omega]
    linear_combination h1 + (θ (i + 2) - θ i) * h2

namespace SchemeData

variable {D : ℕ} (Y : SchemeData X D)

theorem dualIdem_mul_dualIdem (x : X) (i j : Fin (D + 1)) :
    Y.dualIdem x i * Y.dualIdem x j = if i = j then Y.dualIdem x i else 0 := by
  unfold dualIdem
  rw [Matrix.diagonal_mul_diagonal]
  split_ifs with hij
  · subst hij
    congr 1; funext y; split_ifs <;> simp
  · rw [← Matrix.diagonal_zero]
    congr 1; funext y
    by_cases h1 : Y.scheme.rel i x y
    · by_cases h2 : Y.scheme.rel j x y
      · exact absurd (Y.rel_unique h1 h2) hij
      · simp [h2]
    · simp [h1]

theorem dualIdem_mul_dualA (x : X) (i : Fin (D + 1)) :
    Y.dualIdem x i * Y.dualA x 1 = Y.qcoef 1 i • Y.dualIdem x i := by
  rw [dualA, Matrix.mul_sum, Finset.sum_eq_single i]
  · rw [Matrix.mul_smul, Y.dualIdem_mul_dualIdem, if_pos rfl]
  · intro m _ hm
    rw [Matrix.mul_smul, Y.dualIdem_mul_dualIdem, if_neg (Ne.symm hm), smul_zero]
  · simp

theorem dualA_mul_dualIdem (x : X) (i : Fin (D + 1)) :
    Y.dualA x 1 * Y.dualIdem x i = Y.qcoef 1 i • Y.dualIdem x i := by
  rw [dualA, Matrix.sum_mul, Finset.sum_eq_single i]
  · rw [Matrix.smul_mul, Y.dualIdem_mul_dualIdem, if_pos rfl]
  · intro m _ hm
    rw [Matrix.smul_mul, Y.dualIdem_mul_dualIdem, if_neg hm, smul_zero]
  · simp

/-- `E*ᵢ A₁ E*ⱼ = 0` for `|i - j| > 1` in a `P`-polynomial scheme. -/
theorem dualIdem_mul_A_mul_dualIdem_eq_zero (hD1 : 1 ≤ D) (htri : Y.scheme.IsPTriangle)
    (x : X) {i j : Fin (D + 1)} (hij : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) :
    Y.dualIdem x i * (Y.A 1 * Y.dualIdem x j) = 0 := by
  have h1v := one_val_of_le hD1
  rw [← Matrix.mul_assoc]
  unfold dualIdem
  ext y z
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply, Y.A_apply]
  by_cases hy : Y.scheme.rel i x y
  · by_cases hyz : Y.scheme.rel 1 y z
    · by_cases hz : Y.scheme.rel j x z
      · have hp := Y.scheme.p_ne_zero_of_mem hz hy hyz
        rcases hij with hij | hij
        · exact absurd (htri.1 j i 1 (by rw [h1v]; omega)) hp
        · exact absurd (htri.2.1 j i 1 (by rw [h1v]; omega)) hp
      · simp [hz]
    · simp [hyz]
  · simp [hy]

end SchemeData

/-- Sandwiching the cubic expression between eigen-projections of its first argument:
if `PA = aP` and `AQ = bQ` then
`P C(A, A*) Q = (a - b)(a² - βab + b² - γ(a + b) - δ) P A* Q`. -/
theorem sandwich_cubicExpr {P Q A As : Matrix X X ℂ} {a b : ℂ} (hP : P * A = a • P)
    (hQ : A * Q = b • Q) (β γ δ : ℂ) :
    P * SchemeData.cubicExpr A As β γ δ * Q
      = ((a - b) * (a ^ 2 - β * a * b + b ^ 2 - γ * (a + b) - δ)) • (P * (As * Q)) := by
  have hl : ∀ N : Matrix X X ℂ, P * (A * N) = a • (P * N) := fun N => by
    rw [← Matrix.mul_assoc, hP, Matrix.smul_mul]
  unfold SchemeData.cubicExpr
  simp only [pow_three, sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.smul_mul,
    Matrix.mul_smul, hl, hQ, smul_sub, smul_smul]
  module

/-- A matrix all of whose blocks `PᵢMPⱼ` vanish, for a resolution of the identity `∑ Pᵢ = 1`,
is zero. -/
theorem eq_zero_of_blocks {D : ℕ} (P : Fin (D + 1) → Matrix X X ℂ) (hP : ∑ i, P i = 1)
    {M : Matrix X X ℂ} (h : ∀ i j, P i * M * P j = 0) : M = 0 := by
  calc M = (∑ i, P i) * M * (∑ j, P j) := by rw [hP, Matrix.one_mul, Matrix.mul_one]
    _ = 0 := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Matrix.mul_sum]
      exact Finset.sum_eq_zero fun j _ => h i j

namespace SchemeData

variable {D : ℕ} (Y : SchemeData X D)

/-- **Theorem 29.1 (ii), (iii)** (`aastar`) in a `P`-polynomial (`IsPTriangle`) and
`Q`-polynomial symmetric scheme, for every `D ≥ 1`, with `A = A₁` and `A* = A*₁(x)`: there are
`β, γ, γ*, δ, δ*` such that both cubic relations hold,

* (aastar) `A³A* - A*A³ - (β+1)(A²A*A - AA*A²) - γ(A²A* - A*A²) - δ(AA* - A*A) = 0`,
* (astara) `A*³A - AA*³ - (β+1)(A*²AA* - A*AA*²) - γ*(A*²A - AA*²) - δ*(A*A - AA*) = 0`,

with the common `β` satisfying (beta) and (betastar) (division-free), and with (gamma1),
(gammastar), (delta), (deltastar).  Here `θᵢ = p₁(i)` (`eigN`) and `θ*ᵢ = q₁(i)` (`dualEigN`).

The `A*`-side (astara) is new here (the `A`-side is `cubic_relation_scheme`).  Proof: `β` is the
`β` of `cubic_relation_scheme` (for `D ≥ 3`; any `β` for `D ≤ 2`, where (beta), (betastar)
are vacuous); `γ, δ, γ*, δ*` are then defined from `θ₀, θ₁, θ₂` (resp. `θ*₀, θ*₁, θ*₂`) by
`exists_gamma_delta`; each relation is checked block by block, sandwiching between the
`Eᵢ` (resp. the dual idempotents `E*ᵢ(x)`): the blocks with `|i - j| ≥ 2` vanish by the
`Q`-polynomial (resp. `P`-polynomial) band condition, the diagonal blocks by the factor
`θᵢ - θⱼ`, and the blocks with `|i - j| = 1` by (delta) (resp. (deltastar)).  Unlike the
notes, the scalars are not obtained from the dimension count of Claims 2–3. -/
theorem aastar_both (hD1 : 1 ≤ D) (hne : ∀ j, Y.E j ≠ 0)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (htri : Y.scheme.IsPTriangle) (hY : Y.IsQPolynomial) (x : X) :
    ∃ β γ γs δ δs : ℂ,
      cubicExpr (Y.A 1) (Y.dualA x 1) β γ δ = 0 ∧
      cubicExpr (Y.dualA x 1) (Y.A 1) β γs δs = 0 ∧
      (∀ i : ℕ, i + 3 ≤ D → β * (Y.eigN (i + 1) - Y.eigN (i + 2))
        = Y.eigN i - Y.eigN (i + 1) + Y.eigN (i + 2) - Y.eigN (i + 3)) ∧
      (∀ i : ℕ, i + 3 ≤ D → β * (Y.dualEigN (i + 1) - Y.dualEigN (i + 2))
        = Y.dualEigN i - Y.dualEigN (i + 1) + Y.dualEigN (i + 2) - Y.dualEigN (i + 3)) ∧
      (∀ i : ℕ, i + 2 ≤ D → γ = Y.eigN i - β * Y.eigN (i + 1) + Y.eigN (i + 2)) ∧
      (∀ i : ℕ, i + 2 ≤ D → γs = Y.dualEigN i - β * Y.dualEigN (i + 1) + Y.dualEigN (i + 2)) ∧
      (∀ i : ℕ, i + 1 ≤ D → δ = Y.eigN i ^ 2 - β * Y.eigN i * Y.eigN (i + 1)
        + Y.eigN (i + 1) ^ 2 - γ * (Y.eigN i + Y.eigN (i + 1))) ∧
      (∀ i : ℕ, i + 1 ≤ D → δs = Y.dualEigN i ^ 2 - β * Y.dualEigN i * Y.dualEigN (i + 1)
        + Y.dualEigN (i + 1) ^ 2 - γs * (Y.dualEigN i + Y.dualEigN (i + 1))) := by
  have hX := Y.card_pos_of_E_ne_zero hne
  haveI : Nonempty X := Fintype.card_pos_iff.mp hX
  have hherm := Y.E_herm_of_ne hne
  -- the common `β`
  obtain ⟨β, hβ, hβs⟩ : ∃ β : ℂ,
      (∀ i : ℕ, i + 3 ≤ D → β * (Y.eigN (i + 1) - Y.eigN (i + 2))
        = Y.eigN i - Y.eigN (i + 1) + Y.eigN (i + 2) - Y.eigN (i + 3)) ∧
      (∀ i : ℕ, i + 3 ≤ D → β * (Y.dualEigN (i + 1) - Y.dualEigN (i + 2))
        = Y.dualEigN i - Y.dualEigN (i + 1) + Y.dualEigN (i + 2) - Y.dualEigN (i + 3)) := by
    by_cases hD3 : 3 ≤ D
    · have hconn := Y.scheme.relGraph_connected_of_isPTriangle Y.symm hD1 htri
      have hrel := Y.scheme.rel_iff_dist_of_isPTriangle Y.symm hD1 htri
      obtain ⟨β, γ, δ, -, hrec, hcub⟩ :=
        Y.cubic_relation_scheme hconn hrel hne hherm hE0 hY x hD3
      obtain ⟨h1, -, -⟩ := Y.aastar_formulas hne hherm hY hD1 x
        (Y.pcoef_one_injective hconn hrel hne hherm hE0 hY x hD3) hcub
      exact ⟨β, h1, hrec⟩
    · exact ⟨0, fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega)⟩
  obtain ⟨γ, δ, hγ, hδ⟩ := exists_gamma_delta Y.eigN D β hβ
  obtain ⟨γs, δs, hγs, hδs⟩ := exists_gamma_delta Y.dualEigN D β hβs
  refine ⟨β, γ, γs, δ, δs, ?_, ?_, hβ, hβs, hγ, hγs, hδ, hδs⟩
  · -- (aastar), block by block in the `Eᵢ`
    refine eq_zero_of_blocks Y.E Y.E_sum fun i j => ?_
    rw [sandwich_cubicExpr (Y.E_mul_A i 1) (Y.A_mul_E 1 j)]
    by_cases hfar : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i
    · rw [← Matrix.mul_assoc, Y.band_of_qpoly hY (Y.vanishing_one hne hherm x) hD1 hfar,
        smul_zero]
    · have hq : (Y.pcoef 1 i - Y.pcoef 1 j) * (Y.pcoef 1 i ^ 2 - β * Y.pcoef 1 i * Y.pcoef 1 j
          + Y.pcoef 1 j ^ 2 - γ * (Y.pcoef 1 i + Y.pcoef 1 j) - δ) = 0 := by
        have ei : Y.eigN i = Y.pcoef 1 i := Y.eigN_of_le (Nat.lt_succ_iff.mp i.isLt)
        have ej : Y.eigN j = Y.pcoef 1 j := Y.eigN_of_le (Nat.lt_succ_iff.mp j.isLt)
        rcases lt_trichotomy (i : ℕ) j with h | h | h
        · have hj : (j : ℕ) = i + 1 := by omega
          have := hδ i (by omega)
          rw [← hj, ei, ej] at this
          rw [this]; ring
        · rw [Fin.ext h, sub_self, zero_mul]
        · have hi : (i : ℕ) = j + 1 := by omega
          have := hδ j (by omega)
          rw [← hi, ei, ej] at this
          rw [this]; ring
      rw [hq, zero_smul]
  · -- (astara), block by block in the `E*ᵢ(x)`
    refine eq_zero_of_blocks (Y.dualIdem x) (Y.sum_dualIdem x) fun i j => ?_
    rw [sandwich_cubicExpr (Y.dualIdem_mul_dualA x i) (Y.dualA_mul_dualIdem x j)]
    by_cases hfar : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i
    · rw [Y.dualIdem_mul_A_mul_dualIdem_eq_zero hD1 htri x hfar, smul_zero]
    · have hq : (Y.qcoef 1 i - Y.qcoef 1 j) * (Y.qcoef 1 i ^ 2 - β * Y.qcoef 1 i * Y.qcoef 1 j
          + Y.qcoef 1 j ^ 2 - γs * (Y.qcoef 1 i + Y.qcoef 1 j) - δs) = 0 := by
        have ei : Y.dualEigN i = Y.qcoef 1 i := Y.dualEigN_of_le (Nat.lt_succ_iff.mp i.isLt)
        have ej : Y.dualEigN j = Y.qcoef 1 j := Y.dualEigN_of_le (Nat.lt_succ_iff.mp j.isLt)
        rcases lt_trichotomy (i : ℕ) j with h | h | h
        · have hj : (j : ℕ) = i + 1 := by omega
          have := hδs i (by omega)
          rw [← hj, ei, ej] at this
          rw [this]; ring
        · rw [Fin.ext h, sub_self, zero_mul]
        · have hi : (i : ℕ) = j + 1 := by omega
          have := hδs j (by omega)
          rw [← hi, ei, ej] at this
          rw [this]; ring
      rw [hq, zero_smul]

/-- `E*ᵢ A₁ E*ⱼ ≠ 0` for `j = i + 1` in a `P`-polynomial scheme. -/
theorem dualIdem_mul_A_mul_dualIdem_ne_zero (hne : ∀ j, Y.E j ≠ 0) (hD1 : 1 ≤ D)
    (htri : Y.scheme.IsPTriangle) (x : X) {i j : Fin (D + 1)} (hij : (i : ℕ) + 1 = j) :
    Y.dualIdem x i * (Y.A 1 * Y.dualIdem x j) ≠ 0 := by
  have h1v := one_val_of_le hD1
  obtain ⟨z, hz⟩ := Y.exists_rel_left hne x j
  have hz' : Y.scheme.rel j x z := (Y.symm j z x).mp hz
  obtain ⟨y, hy1, hy2⟩ := Y.scheme.exists_of_p_ne_zero hz'
    (htri.2.2.2.1 j i 1 (by rw [h1v]; omega))
  intro h0
  have := congrFun (congrFun h0 y) z
  rw [← Matrix.mul_assoc] at this
  unfold dualIdem at this
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply, Y.A_apply] at this
  simp [hy1, hy2, hz'] at this

/-- **Theorem 29.1 (iii)** (`aastar`), the `A*`-side formulas: whenever `β, γ*, δ*` satisfy
(astara) for `A = A₁`, `A* = A*₁(x)` in a `P`- and `Q`-polynomial scheme, they satisfy
(betastar) (division-free), (gammastar) and (deltastar). -/
theorem astar_formulas (hD1 : 1 ≤ D) (hne : ∀ j, Y.E j ≠ 0)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (htri : Y.scheme.IsPTriangle) (hY : Y.IsQPolynomial) (x : X) {β γs δs : ℂ}
    (hcub : cubicExpr (Y.dualA x 1) (Y.A 1) β γs δs = 0) :
    (∀ i : ℕ, i + 3 ≤ D → β * (Y.dualEigN (i + 1) - Y.dualEigN (i + 2))
        = Y.dualEigN i - Y.dualEigN (i + 1) + Y.dualEigN (i + 2) - Y.dualEigN (i + 3)) ∧
    (∀ i : ℕ, i + 2 ≤ D → γs = Y.dualEigN i - β * Y.dualEigN (i + 1) + Y.dualEigN (i + 2)) ∧
    (∀ i : ℕ, i + 1 ≤ D → δs = Y.dualEigN i ^ 2 - β * Y.dualEigN i * Y.dualEigN (i + 1)
        + Y.dualEigN (i + 1) ^ 2 - γs * (Y.dualEigN i + Y.dualEigN (i + 1))) := by
  have hinj := Y.qcoef_one_injective_of_qPolynomial hD1 hne (Y.E_herm_of_ne hne) hE0 hY
  have hne' : ∀ a b : ℕ, a ≤ D → b ≤ D → a ≠ b → Y.dualEigN a - Y.dualEigN b ≠ 0 := by
    intro a b ha hb hab h
    rw [Y.dualEigN_of_le ha, Y.dualEigN_of_le hb] at h
    have := hinj (sub_eq_zero.mp h)
    simp only [Fin.ext_iff] at this
    exact hab this
  have hq : ∀ i : ℕ, i + 1 ≤ D → Y.dualEigN i ^ 2 - β * Y.dualEigN i * Y.dualEigN (i + 1)
      + Y.dualEigN (i + 1) ^ 2 - γs * (Y.dualEigN i + Y.dualEigN (i + 1)) - δs = 0 := by
    intro i hi
    have hs := sandwich_cubicExpr (As := Y.A 1) (Y.dualIdem_mul_dualA x ⟨i, by omega⟩)
      (Y.dualA_mul_dualIdem x ⟨i + 1, by omega⟩) β γs δs
    rw [hcub, Matrix.mul_zero, Matrix.zero_mul] at hs
    have hM := Y.dualIdem_mul_A_mul_dualIdem_ne_zero hne hD1 htri x
      (i := ⟨i, by omega⟩) (j := ⟨i + 1, by omega⟩) rfl
    have hP := (smul_eq_zero.mp hs.symm).resolve_right hM
    rw [← Y.dualEigN_of_le (by omega), ← Y.dualEigN_of_le hi] at hP
    exact (mul_eq_zero.mp hP).resolve_left (hne' i (i + 1) (by omega) hi (by omega))
  have hgam : ∀ i : ℕ, i + 2 ≤ D →
      γs = Y.dualEigN i - β * Y.dualEigN (i + 1) + Y.dualEigN (i + 2) := by
    intro i hi
    have h1 := hq i (by omega)
    have h2 := hq (i + 1) hi
    rw [show i + 1 + 1 = i + 2 by omega] at h2
    have hfac : (Y.dualEigN i - Y.dualEigN (i + 2))
        * (Y.dualEigN i - β * Y.dualEigN (i + 1) + Y.dualEigN (i + 2) - γs) = 0 := by
      linear_combination h1 - h2
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
      (hne' i (i + 2) (by omega) hi (by omega)))).symm
  refine ⟨fun i hi => ?_, hgam, fun i hi => ?_⟩
  · have h1 := hgam i (by omega)
    have h2 := hgam (i + 1) (by omega)
    rw [show i + 1 + 1 = i + 2 by omega, show i + 1 + 2 = i + 3 by omega] at h2
    linear_combination h1 - h2
  · linear_combination -(hq i hi)

/-- **Theorem 29.1**, "in particular", `A*`-side: for `D ≥ 3` the scalars `β, γ*, δ*` of
(astara) are uniquely determined.  (With `aastar_unique` for the `A`-side and the common `β`
of `aastar_both`, all of `β, γ, γ*, δ, δ*` are unique.) -/
theorem astar_unique (hD : 3 ≤ D) (hne : ∀ j, Y.E j ≠ 0)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (htri : Y.scheme.IsPTriangle) (hY : Y.IsQPolynomial) (x : X) {β γs δs β' γs' δs' : ℂ}
    (hcub : cubicExpr (Y.dualA x 1) (Y.A 1) β γs δs = 0)
    (hcub' : cubicExpr (Y.dualA x 1) (Y.A 1) β' γs' δs' = 0) :
    β = β' ∧ γs = γs' ∧ δs = δs' := by
  obtain ⟨hb, hg, hd⟩ := Y.astar_formulas (by omega) hne hE0 htri hY x hcub
  obtain ⟨hb', hg', hd'⟩ := Y.astar_formulas (by omega) hne hE0 htri hY x hcub'
  have hinj := Y.qcoef_one_injective_of_qPolynomial (by omega) hne (Y.E_herm_of_ne hne) hE0 hY
  have hne12 : Y.dualEigN 1 - Y.dualEigN 2 ≠ 0 := by
    rw [Y.dualEigN_of_le (by omega), Y.dualEigN_of_le (by omega)]
    intro h
    have := hinj (sub_eq_zero.mp h)
    simp only [Fin.ext_iff] at this
    omega
  have hβ : β = β' := by
    have h1 := hb 0 (by omega)
    have h2 := hb' 0 (by omega)
    have : (β - β') * (Y.dualEigN 1 - Y.dualEigN 2) = 0 := by
      simp only [zero_add] at h1 h2
      linear_combination h1 - h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne12)
  have hγ : γs = γs' := by rw [hg 0 (by omega), hg' 0 (by omega), hβ]
  refine ⟨hβ, hγ, ?_⟩
  rw [hd 0 (by omega), hd' 0 (by omega), hβ, hγ]

/-! ## Lemma 21.2 (`autom-of-norton-algebra`)

`Aut(Y)` is modelled by permutations `σ` of `X` that preserve every relation; the notes'
permutation matrix of `σ` (with `σ x̂ = (σx)^`) is `Matrix.permMatrixHom σ = σ⁻¹.permMatrix`,
which acts on `V = ℂ^X` by `v ↦ v ∘ σ⁻¹` (`permMatrixHom_mulVec`).  The Norton product on
`E_jV` (Lemma 21.1) is written out as `E_j *ᵥ circleMul v w`. -/

/-- `σ ∈ Aut(Y)`: the permutation `σ` of `X` maps each `Rᵢ` onto itself. -/
def IsAut (σ : Equiv.Perm X) : Prop :=
  ∀ i x y, Y.scheme.rel i (σ x) (σ y) ↔ Y.scheme.rel i x y

/-- The notes' second description of `Aut(Y)`: `(x,y) ∈ Rᵢ → (σx,σy) ∈ Rᵢ` already gives an
automorphism (the relations partition `X × X`). -/
theorem isAut_iff_forward (σ : Equiv.Perm X) :
    (∀ i x y, Y.scheme.rel i x y → Y.scheme.rel i (σ x) (σ y)) ↔ Y.IsAut σ := by
  refine ⟨fun h i x y => ⟨fun hi => ?_, h i x y⟩, fun h i x y => (h i x y).mpr⟩
  obtain ⟨k, hk, -⟩ := Y.scheme.rel_total x y
  rwa [Y.rel_unique hi (h k x y hk)]

/-- `Aut(Y)` as a subgroup of the symmetric group on `X`. -/
def autGroup : Subgroup (Equiv.Perm X) where
  carrier := {σ | Y.IsAut σ}
  one_mem' := fun _ _ _ => Iff.rfl
  mul_mem' := fun {σ τ} hσ hτ i x y => (hσ i (τ x) (τ y)).trans (hτ i x y)
  inv_mem' := fun {σ} hσ i x y => by
    rw [← hσ i]; simp

theorem mem_autGroup {σ : Equiv.Perm X} : σ ∈ Y.autGroup ↔ Y.IsAut σ := Iff.rfl

/-- The permutation matrix `σ` (with `σ x̂ = (σx)^`) acts by `v ↦ v ∘ σ⁻¹`. -/
theorem permMatrixHom_mulVec (σ : Equiv.Perm X) (v : X → ℂ) :
    Matrix.permMatrixHom σ *ᵥ v = fun x => v (σ.symm x) := by
  rw [Matrix.permMatrixHom_apply, Matrix.permMatrix_mulVec]; rfl

/-- The notes' first description of `Aut(Y)`: the permutation matrix of `σ` commutes with every
`Aᵢ` (equivalently with every element of the Bose–Mesner algebra `M`, which they span). -/
theorem isAut_iff_commute (σ : Equiv.Perm X) :
    Y.IsAut σ ↔ ∀ i, (Matrix.permMatrixHom σ : Matrix X X ℂ) * Y.A i
      = Y.A i * Matrix.permMatrixHom σ := by
  have hP : ∀ i, (Matrix.permMatrixHom σ : Matrix X X ℂ) * Y.A i
      = (Y.A i).submatrix σ.symm id := by
    intro i
    rw [Matrix.permMatrixHom_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul]; rfl
  have hQ : ∀ i, Y.A i * (Matrix.permMatrixHom σ : Matrix X X ℂ)
      = (Y.A i).submatrix id σ := by
    intro i
    rw [Matrix.permMatrixHom_apply, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv]; rfl
  simp only [hP, hQ]
  constructor
  · intro h i
    ext x y
    simp only [Matrix.submatrix_apply, id, Y.A_apply]
    rw [← h i (σ.symm x) y]; simp
  · intro h i x y
    have := congrFun (congrFun (h i) (σ x)) y
    simp only [Matrix.submatrix_apply, id, Y.A_apply, Equiv.symm_apply_apply] at this
    by_cases h1 : Y.scheme.rel i x y <;> by_cases h2 : Y.scheme.rel i (σ x) (σ y) <;>
      simp_all

/-- Automorphisms preserve the entries of the primitive idempotents. -/
theorem E_apply_aut {σ : Equiv.Perm X} (hσ : Y.IsAut σ) (j : Fin (D + 1)) (x y : X) :
    Y.E j (σ x) (σ y) = Y.E j x y := by
  have h : ∀ c, Y.scheme.rel c (σ x) (σ y) ↔ Y.scheme.rel c x y := fun c => hσ c x y
  rw [Y.E_eq j]
  simp only [Matrix.smul_apply, Matrix.sum_apply, AssociationScheme.assocMatrix_apply, h]

/-- `σ E_j = E_j σ` on vectors. -/
theorem E_mulVec_aut {σ : Equiv.Perm X} (hσ : Y.IsAut σ) (j : Fin (D + 1)) (v : X → ℂ) :
    Y.E j *ᵥ (fun x => v (σ.symm x)) = fun x => (Y.E j *ᵥ v) (σ.symm x) := by
  funext x
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Equiv.symm_apply_apply, ← Y.E_apply_aut hσ j (σ.symm x) z, Equiv.apply_symm_apply]

/-- **Lemma 21.2 (i)** (`autom-of-norton-algebra`): `E_jV` is invariant under `Aut(Y)`
(`σ E_j v = E_j σ v`). -/
theorem eigenspace_aut_mem {σ : Equiv.Perm X} (hσ : Y.IsAut σ) (j : Fin (D + 1))
    {v : X → ℂ} (hv : v ∈ Y.eigenspace j) : (fun x => v (σ.symm x)) ∈ Y.eigenspace j := by
  obtain ⟨u, rfl⟩ := Y.r2e_mem_eigenspace.mp hv
  exact Y.r2e_mem_eigenspace.mpr ⟨fun x => u (σ.symm x), Y.E_mulVec_aut hσ j u⟩

/-- **Lemma 21.2 (ii)** (`autom-of-norton-algebra`), multiplicativity: `σ(v ∗ w) = σv ∗ σw`
for the Norton product `v ∗ w = E_j(v ∘ w)` (for all vectors `v, w`, in particular on
`E_jV`). -/
theorem norton_aut {σ : Equiv.Perm X} (hσ : Y.IsAut σ) (j : Fin (D + 1)) (v w : X → ℂ) :
    (fun x => (Y.E j *ᵥ circleMul v w) (σ.symm x))
      = Y.E j *ᵥ circleMul (fun x => v (σ.symm x)) (fun x => w (σ.symm x)) :=
  (Y.E_mulVec_aut hσ j (circleMul v w)).symm

/-- The restriction `σ|_{E_jV}` as a linear automorphism of `E_jV`. -/
def autRestrict (j : Fin (D + 1)) (σ : Y.autGroup) : Y.eigenspace j ≃ₗ[ℂ] Y.eigenspace j where
  toFun v := ⟨fun x => v.1 (σ.1.symm x), Y.eigenspace_aut_mem σ.2 j v.2⟩
  invFun v := ⟨fun x => v.1 (σ.1 x), by
    have h := Y.eigenspace_aut_mem (Y.autGroup.inv_mem σ.2) j v.2
    simp only [Equiv.Perm.inv_def, Equiv.symm_symm] at h
    exact h⟩
  map_add' v w := rfl
  map_smul' c v := rfl
  left_inv v := by ext x; simp
  right_inv v := by ext x; simp

@[simp]
theorem autRestrict_apply (j : Fin (D + 1)) (σ : Y.autGroup) (v : Y.eigenspace j) (x : X) :
    (Y.autRestrict j σ v : X → ℂ) x = v.1 (σ.1.symm x) := rfl

/-- **Lemma 21.2 (ii)** (`autom-of-norton-algebra`): `σ|_{E_jV}` is an automorphism of the
Norton algebra `N_j`: a linear bijection of `E_jV` (`autRestrict`) with
`σ(v ∗ w) = σ(v) ∗ σ(w)`. -/
theorem autRestrict_norton (j : Fin (D + 1)) (σ : Y.autGroup) (v w : Y.eigenspace j) :
    (Y.autRestrict j σ ⟨Y.E j *ᵥ circleMul v.1 w.1,
        Y.r2e_mem_eigenspace.mpr ⟨_, rfl⟩⟩ : X → ℂ)
      = Y.E j *ᵥ circleMul (Y.autRestrict j σ v : X → ℂ) (Y.autRestrict j σ w : X → ℂ) :=
  Y.norton_aut σ.2 j v.1 w.1

/-- **Lemma 21.2 (iii)** (`autom-of-norton-algebra`): `σ ↦ σ|_{E_jV}` is a group homomorphism
`Aut(Y) → GL(E_jV)`; by `autRestrict_norton` its image lies in `Aut(N_j)`. -/
def nortonRep (j : Fin (D + 1)) : Y.autGroup →* (Y.eigenspace j ≃ₗ[ℂ] Y.eigenspace j) where
  toFun σ := Y.autRestrict j σ
  map_one' := by ext v x; rfl
  map_mul' σ τ := by ext v x; rfl

theorem nortonRep_apply (j : Fin (D + 1)) (σ : Y.autGroup) :
    Y.nortonRep j σ = Y.autRestrict j σ := rfl

/-- **Lemma 21.2 (iv)** (`autom-of-norton-algebra`): if the relations `R₀, …, R_D` are the
orbits of `Aut(Y)` on `X × X` (`horb`: any two pairs in the same `Rᵢ` are related by an
automorphism), then `E_jV` is an irreducible `Aut(Y)`-module: every `Aut(Y)`-invariant subspace
`W ⊆ E_jV` is `0` or `E_jV`.

The proof differs from the notes' (which uses orthogonal projections onto `W`, `W^⊥`): for
`0 ≠ w ∈ W` the matrix `B = ∑_{σ ∈ Aut(Y)} (σw)(σw)^*` commutes with `Aut(Y)`, hence is constant
on the orbits `Rᵢ`, so `B ∈ M`; its columns lie in `W ⊆ E_jV`, so `B = E_j B = s E_j`, with
`s ≠ 0` since `B_{xx} > 0` where `w_x ≠ 0`; then `E_jV = BV ⊆ W`. -/
theorem norton_rep_irreducible
    (horb : ∀ i x y x' y', Y.scheme.rel i x y → Y.scheme.rel i x' y' →
      ∃ σ : Equiv.Perm X, Y.IsAut σ ∧ σ x = x' ∧ σ y = y')
    (j : Fin (D + 1)) (W : Submodule ℂ (X → ℂ)) (hW : W ≤ Y.eigenspace j)
    (hinv : ∀ σ : Equiv.Perm X, Y.IsAut σ → ∀ w ∈ W, (fun x => w (σ.symm x)) ∈ W) :
    W = ⊥ ∨ W = Y.eigenspace j := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  refine le_antisymm hW ?_
  obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).mp hbot
  -- the vectors σw
  let u : Y.autGroup → X → ℂ := fun σ x => w (σ.1.symm x)
  have huW : ∀ σ, u σ ∈ W := fun σ => hinv σ.1 σ.2 w hwW
  let B : Matrix X X ℂ := ∑ σ : Y.autGroup, vecMulVec (u σ) (star (u σ))
  have hB : ∀ x y, B x y = ∑ σ : Y.autGroup, w (σ.1.symm x) * star (w (σ.1.symm y)) := by
    intro x y
    simp only [B, u, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]
  -- `B` is constant on orbits
  have hBinv : ∀ τ : Y.autGroup, ∀ x y, B (τ.1 x) (τ.1 y) = B x y := by
    intro τ x y
    rw [hB, hB]
    exact Fintype.sum_equiv (Equiv.mulLeft τ⁻¹) _ _ (fun σ => by
      simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def])
  -- hence `B ∈ M`
  let c : Fin (D + 1) → ℂ := fun i =>
    if h : ∃ p : X × X, Y.scheme.rel i p.1 p.2 then B h.choose.1 h.choose.2 else 0
  have hBA : B = ∑ i, c i • Y.A i := by
    ext x y
    obtain ⟨i, hi, huniq⟩ := Y.scheme.rel_total x y
    rw [Matrix.sum_apply, Finset.sum_eq_single i]
    · have hex : ∃ p : X × X, Y.scheme.rel i p.1 p.2 := ⟨(x, y), hi⟩
      rw [Matrix.smul_apply, Y.A_apply, if_pos hi, smul_eq_mul, mul_one]
      simp only [c, dif_pos hex]
      obtain ⟨σ, hσ, h1, h2⟩ := horb i _ _ x y hex.choose_spec hi
      rw [← h1, ← h2]
      exact hBinv ⟨σ, hσ⟩ _ _
    · intro k _ hk
      rw [Matrix.smul_apply, Y.A_apply, if_neg (fun h => hk (huniq k h)), smul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  -- columns of `B` lie in `E_jV`
  have hEu : ∀ v ∈ Y.eigenspace j, Y.E j *ᵥ v = v := by
    intro v hv
    obtain ⟨t, rfl⟩ := Y.r2e_mem_eigenspace.mp hv
    rw [Matrix.mulVec_mulVec, Y.E_idem]
  have hEB : Y.E j * B = B := by
    simp only [B, Matrix.mul_sum, Matrix.mul_vecMulVec]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hEu _ (hW (huW σ))]
  set s : ℂ := ∑ i, c i * Y.pcoef i j
  have hBs : B = s • Y.E j := by
    rw [← hEB, hBA, Matrix.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Y.E_mul_A, smul_smul]
  -- `B ≠ 0`
  obtain ⟨x₀, hx₀⟩ : ∃ x, w x ≠ 0 := by
    by_contra h; push_neg at h; exact hw0 (funext h)
  have hBx : B x₀ x₀ ≠ 0 := by
    rw [hB]
    have hre : (∑ σ : Y.autGroup, w (σ.1.symm x₀) * star (w (σ.1.symm x₀)))
        = ((∑ σ : Y.autGroup, Complex.normSq (w (σ.1.symm x₀)) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun σ _ => ?_
      exact Complex.mul_conj _
    rw [hre, Complex.ofReal_ne_zero]
    apply ne_of_gt
    apply Finset.sum_pos' (fun σ _ => Complex.normSq_nonneg _)
    exact ⟨1, Finset.mem_univ _, Complex.normSq_pos.mpr hx₀⟩
  have hs : s ≠ 0 := by
    intro h; apply hBx; rw [hBs, h, zero_smul]; rfl
  -- `E_jV ⊆ W`
  intro v hv
  have hv' : v = s⁻¹ • (B *ᵥ v) := by
    rw [hBs, Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ hs, one_smul, hEu v hv]
  rw [hv']
  refine W.smul_mem _ ?_
  simp only [B, Matrix.sum_mulVec, Matrix.vecMulVec_mulVec]
  exact W.sum_mem fun σ _ => by
    rw [op_smul_eq_smul]; exact W.smul_mem _ (huW σ)

end SchemeData

/-! ## Proposition 13.1 (ii), (iii) (`dim-diameter`) -/

section Prop13

variable {G : SimpleGraph X}

open scoped ComplexOrder in
/-- `(E_θ)ₓₓ ≠ 0 ↔ E_θ x̂ ≠ 0` (`(E_θ)ₓₓ = ‖E_θ x̂‖²`). -/
theorem spectralProj_apply_self_ne_zero_iff (x : X) (θ : ℂ) :
    spectralProj (adj (𝕜 := ℂ) G) θ x x ≠ 0
      ↔ spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ Pi.single x 1 ≠ 0 := by
  rw [spectralProj_apply_self, Ne, Ne, dotProduct_star_self_eq_zero]

/-- For a graph distance-regular with respect to `x`, of eccentricity `e = d(x)` at `x`, the
measure `m_x(θ) = (E_θ)ₓₓ` of the trivial module is nonzero at exactly `e + 1` eigenvalues
(Lemma 10.2 / Proposition 13.1, proof). -/
theorem card_support_diag (hG : G.Connected) {x : X} (hdr : IsDistanceRegularAt G x) {e : ℕ}
    (he : ∀ z, G.dist x z ≤ e) (he' : ∃ z, G.dist x z = e) :
    ((eigFinset (adj (𝕜 := ℂ) G)).filter
      (fun θ => spectralProj (adj (𝕜 := ℂ) G) θ x x ≠ 0)).card = e + 1 := by
  have hdiam := trivialModule_isDiameter hG he he'
  have hend : IsEndpoint (𝕜 := ℂ) G x (trivialModule (𝕜 := ℂ) G x) 0 :=
    ⟨hdiam.1 0 le_rfl (Nat.zero_le _), fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  have hw : (Pi.single x 1 : X → ℂ)
      ∈ subconstImage (𝕜 := ℂ) G x 0 (trivialModule (𝕜 := ℂ) G x) :=
    mem_matImage.2 ⟨_, single_mem_trivialModule G x, by rw [subconst_zero_mulVec hG]; simp⟩
  have hne : (Pi.single x 1 : X → ℂ) ≠ 0 := fun h => by simpa using congrFun h x
  rw [← card_spectral_support (isStable_trivialModule G x) (trivialModule_isIrreducible hG x)
    (trivialModule_thin hdr hG) hend hdiam hw hne]
  congr 1
  exact Finset.filter_congr fun θ _ => spectralProj_apply_self_ne_zero_iff x θ

/-- Lemma 13.1 (ia) along a walk: for `θ ≠ 0`, `m_u(θ) ≠ 0 ↔ m_v(θ) ≠ 0`. -/
theorem diag_ne_zero_iff_of_walk (hG : G.Connected) (hdr : IsDistanceRegular G) {θ : ℂ}
    (hθ0 : θ ≠ 0) {u v : X} (p : G.Walk u v) :
    spectralProj (adj (𝕜 := ℂ) G) θ u u ≠ 0 ↔ spectralProj (adj (𝕜 := ℂ) G) θ v v ≠ 0 := by
  induction p with
  | nil => exact Iff.rfl
  | @cons a b c h q ih =>
    refine Iff.trans ?_ ih
    have h1 := twoPrincipal_ia hG (hdr a) (hdr b) h hθ0
    have ka := valency_ne_zero_of_adj h
    have kb := valency_ne_zero_of_adj h.symm
    constructor
    · intro ha hb; rw [hb, zero_mul] at h1
      exact ha ((mul_eq_zero.mp h1).resolve_right kb)
    · intro hb ha; rw [ha, zero_mul] at h1
      exact hb ((mul_eq_zero.mp h1.symm).resolve_right ka)

/-- Every eigenvalue `θ` has `m_y(θ) ≠ 0` at some vertex `y`. -/
theorem exists_diag_ne_zero {θ : ℂ} (hθ : θ ∈ eigFinset (adj (𝕜 := ℂ) G)) :
    ∃ y, spectralProj (adj (𝕜 := ℂ) G) θ y y ≠ 0 := by
  by_contra h
  push_neg at h
  apply spectralProj_ne_zero (adj_star G) hθ
  ext a b
  have hb := h b
  have hb' : spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ Pi.single b 1 = 0 := by
    by_contra hc; exact (spectralProj_apply_self_ne_zero_iff b θ).mpr hc hb
  have := congrFun hb' a
  rwa [mulVec_piSingle_one_apply] at this

/-- **Proposition 13.1 (ii)** (`dim-diameter`), regular and biregular cases together.  A
connected graph that is distance-regular with respect to every vertex, of diameter `D`, has
exactly `D + 1` distinct eigenvalues.  In the biregular case the diameter is
`max(d⁺, d⁻) = d⁺`, so this is the notes' "exactly `d⁺ + 1` distinct eigenvalues"; in the
regular case it is `card_eigFinset_of_regular` without the regularity hypothesis.

Proof: for `x` of eccentricity `D` the support of `m_x` has `D + 1` elements
(`card_support_diag`); by Lemma 13.1 (ia) along walks every nonzero eigenvalue lies in it, and
if `0` were an eigenvalue outside it, the support of `m_y` at a vertex `y` with `m_y(0) ≠ 0`
would have `D + 2` elements, exceeding `d(y) + 1 ≤ D + 1`. -/
theorem card_eigFinset_of_distanceRegular (hG : G.Connected) (hdr : IsDistanceRegular G)
    {D : ℕ} (hDall : ∀ a b : X, G.dist a b ≤ D) (hDex : ∃ a b : X, G.dist a b = D) :
    (eigFinset (adj (𝕜 := ℂ) G)).card = D + 1 := by
  obtain ⟨a, b, hab⟩ := hDex
  set S : X → Finset ℂ := fun y => (eigFinset (adj (𝕜 := ℂ) G)).filter
    (fun θ => spectralProj (adj (𝕜 := ℂ) G) θ y y ≠ 0) with hS
  have hSa : (S a).card = D + 1 := card_support_diag hG (hdr a) (hDall a) ⟨b, hab⟩
  -- every nonzero eigenvalue is in `S y`, for every `y`
  have hnz : ∀ y, ∀ θ ∈ eigFinset (adj (𝕜 := ℂ) G), θ ≠ 0 → θ ∈ S y := by
    intro y θ hθ hθ0
    obtain ⟨z, hz⟩ := exists_diag_ne_zero hθ
    obtain ⟨p⟩ := hG.preconnected z y
    exact Finset.mem_filter.mpr ⟨hθ, (diag_ne_zero_iff_of_walk hG hdr hθ0 p).mp hz⟩
  have hecc : ∀ y, (S y).card ≤ D + 1 := by
    intro y
    have hne : (Finset.univ : Finset X).Nonempty := ⟨a, Finset.mem_univ _⟩
    obtain ⟨z, -, hz⟩ := Finset.exists_mem_eq_sup _ hne (fun z => G.dist y z)
    have hle : ∀ w, G.dist y w ≤ G.dist y z := fun w => by
      rw [← hz]; exact Finset.le_sup (f := fun z => G.dist y z) (Finset.mem_univ w)
    rw [card_support_diag hG (hdr y) hle ⟨z, rfl⟩]
    have := hDall y z
    omega
  by_cases h0 : (0 : ℂ) ∈ eigFinset (adj (𝕜 := ℂ) G) ∧ (0 : ℂ) ∉ S a
  · exfalso
    obtain ⟨y, hy⟩ := exists_diag_ne_zero h0.1
    have hsub : insert 0 (S a) ⊆ S y := by
      intro θ hθ
      rcases Finset.mem_insert.mp hθ with rfl | hθ
      · exact Finset.mem_filter.mpr ⟨h0.1, hy⟩
      · exact hnz y θ (Finset.mem_filter.mp hθ).1 (fun h => h0.2 (h ▸ hθ))
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem h0.2, hSa] at this
    have := hecc y
    omega
  · have heq : eigFinset (adj (𝕜 := ℂ) G) = S a := by
      refine le_antisymm (fun θ hθ => ?_) (Finset.filter_subset _ _)
      by_cases hθ0 : θ = 0
      · subst hθ0
        by_contra hn
        exact h0 ⟨hθ, hn⟩
      · exact hnz a θ hθ hθ0
    rw [heq, hSa]

/-- In the biregular case (adjacent vertices have different valencies) the spectrum is
symmetric: `θ` is an eigenvalue iff `-θ` is (`Γ` is bipartite; the sign vector is
`z ↦ (-1)^{∂(a,z)}`). -/
theorem neg_mem_eigFinset_of_biregular (hG : G.Connected) (hdr : IsDistanceRegular G)
    (hbr : ∀ u v, G.Adj u v → valency G u ≠ valency G v) (a : X) {θ : ℂ}
    (hθ : θ ∈ eigFinset (adj (𝕜 := ℂ) G)) : -θ ∈ eigFinset (adj (𝕜 := ℂ) G) := by
  obtain ⟨v, hv0, hv⟩ := (isEigenvalue_iff_mem_eigFinset (adj_star G)).mpr hθ
  set s : X → ℂ := fun z => (-1) ^ G.dist a z
  have hs : ∀ u w, G.Adj u w → s w = -s u := by
    intro u w huw
    have h1 : G.dist u w = 1 := SimpleGraph.dist_eq_one_iff_adj.2 huw
    have t1 := hG.dist_triangle (u := a) (v := u) (w := w)
    have t2 := hG.dist_triangle (u := a) (v := w) (w := u)
    rw [SimpleGraph.dist_comm (u := w) (v := u)] at t2
    have hne : G.dist a u ≠ G.dist a w := fun h =>
      hbr u w huw (valency_eq_of_dist_eq hG hdr rfl rfl h.symm)
    simp only [s]
    rcases (show G.dist a w = G.dist a u + 1 ∨ G.dist a u = G.dist a w + 1 by omega) with h | h
    · rw [h, pow_succ]; ring
    · rw [h, pow_succ]; ring
  have hs2 : ∀ z, s z * s z = 1 := fun z => by
    simp only [s, ← pow_add, ← two_mul, pow_mul]; norm_num
  refine (isEigenvalue_iff_mem_eigFinset (adj_star G)).mp ⟨fun z => s z * v z, ?_, ?_⟩
  · intro h
    apply hv0
    funext z
    have := congrFun h z
    simp only [Pi.zero_apply] at this ⊢
    have := congrArg (fun t => s z * t) this
    simp only [mul_zero, ← mul_assoc, hs2, one_mul] at this
    exact this
  · funext u
    have hu := congrFun hv u
    simp only [Matrix.mulVec, dotProduct, adj_apply, Pi.smul_apply, smul_eq_mul] at hu ⊢
    have : ∀ w, (if G.Adj u w then (1 : ℂ) else 0) * (s w * v w)
        = -s u * ((if G.Adj u w then (1 : ℂ) else 0) * v w) := by
      intro w
      by_cases huw : G.Adj u w
      · rw [if_pos huw, hs u w huw]; ring
      · rw [if_neg huw]; ring
    rw [Finset.sum_congr rfl fun w _ => this w, ← Finset.mul_sum, hu]
    ring

/-- A finite set of reals (in `ℂ`) closed under negation and containing `0` has odd size. -/
theorem odd_card_of_neg_closed {S : Finset ℂ} (hreal : ∀ θ ∈ S, θ.im = 0)
    (hneg : ∀ θ ∈ S, -θ ∈ S) (h0 : (0 : ℂ) ∈ S) : Odd S.card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun θ => 0 < θ.re)
  have hsplit2 := Finset.card_filter_add_card_filter_not
    (s := S.filter (fun θ => ¬ 0 < θ.re)) (fun θ => θ.re < 0)
  have hzero : (S.filter (fun θ => ¬ 0 < θ.re)).filter (fun θ => ¬ θ.re < 0) = {0} := by
    ext θ
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hθ, h1⟩, h2⟩
      exact Complex.ext (by simp; linarith [not_lt.mp h1, not_lt.mp h2]) (by simpa using hreal θ hθ)
    · rintro rfl; simp [h0]
  have hneg_card : ((S.filter (fun θ => ¬ 0 < θ.re)).filter (fun θ => θ.re < 0)).card
      = (S.filter (fun θ => 0 < θ.re)).card := by
    apply Finset.card_nbij' (fun θ => -θ) (fun θ => -θ)
    · intro θ hθ
      simp only [Finset.mem_coe, Finset.mem_filter] at hθ ⊢
      exact ⟨hneg θ hθ.1.1, by simp; linarith [hθ.2]⟩
    · intro θ hθ
      simp only [Finset.mem_coe, Finset.mem_filter] at hθ ⊢
      exact ⟨⟨hneg θ hθ.1, by simp; linarith [hθ.2]⟩, by simp; linarith [hθ.2]⟩
    · intro θ _; simp
    · intro θ _; simp
  rw [hzero, Finset.card_singleton, hneg_card] at hsplit2
  rw [← hsplit, ← hsplit2]
  exact ⟨(S.filter (fun θ => 0 < θ.re)).card, by ring⟩

/-- **Proposition 13.1 (iii)** (`dim-diameter`): if `d⁺` is odd then `Γ` is regular.  Here `Γ`
is connected and distance-regular with respect to every vertex (so regular or biregular,
`regular_or_biregular`), and `d⁺ = max(d⁺, d⁻)` is the diameter `D`.

Proof (HS memo, simplified): in the biregular case the spectrum is symmetric
(`neg_mem_eigFinset_of_biregular`) and has `D + 1` elements (Proposition 13.1 (ii)), an even
number, so `0` is not an eigenvalue; then Lemma 13.1 (ib) with `m(0) = 0` gives `k_x = k_y` for
an edge `xy`, a contradiction. -/
theorem regular_of_odd_diameter (hG : G.Connected) (hdr : IsDistanceRegular G) {D : ℕ}
    (hDall : ∀ a b : X, G.dist a b ≤ D) (hDex : ∃ a b : X, G.dist a b = D) (hD : Odd D) :
    ∃ k, IsRegular G k := by
  rcases regular_or_biregular hG hdr with h | ⟨k₁, k₂, -, -, hbr⟩
  · exact h
  exfalso
  obtain ⟨a, b, hab⟩ := hDex
  have hcard := card_eigFinset_of_distanceRegular hG hdr hDall ⟨a, b, hab⟩
  have h0 : (0 : ℂ) ∉ eigFinset (adj (𝕜 := ℂ) G) := by
    intro h0
    have hodd := odd_card_of_neg_closed
      (fun θ hθ => by obtain ⟨t, rfl⟩ := eigenvalue_of_real (adj_star G) hθ; simp)
      (fun θ hθ => neg_mem_eigFinset_of_biregular hG hdr hbr a hθ) h0
    rw [hcard] at hodd
    obtain ⟨m, hm⟩ := hD
    obtain ⟨n, hn⟩ := hodd
    omega
  -- an edge
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
  have hlen : p.length ≠ 0 := by rw [hp, hab]; obtain ⟨m, hm⟩ := hD; omega
  obtain ⟨c, hac⟩ : ∃ c, G.Adj a c := by
    cases p with
    | nil => exact absurd rfl hlen
    | cons h _ => exact ⟨_, h⟩
  have hib := twoPrincipal_ib hG (hdr a) (hdr c) hac
  rw [spectralProj_eq_zero (adj_star G) h0, Matrix.zero_apply, Matrix.zero_apply, zero_sub,
    div_eq_div_iff (valency_ne_zero_of_adj hac) (valency_ne_zero_of_adj hac.symm)] at hib
  apply hbr a c hac
  have : (valency G a : ℂ) = valency G c := by linear_combination hib
  exact_mod_cast this

end Prop13

/-! ## The note after Theorem 16.1 (`endpoint1`)

`pᵢ = pᵢ^W + γ_{i-1}p^W_{i-1} - cᵢ(p^W_{i-1} + γ_{i-2}p^W_{i-2})` (`γ₋₁ = γ₋₂ = 0`,
`0 ≤ i ≤ d+1`), where `pᵢ` are the polynomials of the trivial module (`drgPoly`) and `pᵢ^W`
those of a thin irreducible module `W` of endpoint `1` and diameter `d` (`thinPoly a xs`).

The proof (not in the notes): `qᵢ = pᵢ^W + γ_{i-1}p^W_{i-1}` satisfies the recurrence of
`Ãᵢ = A₀ + ⋯ + Aᵢ` (Claim 1 of the proof of Theorem 16.1),
`λqᵢ = q_{i+1} + (aᵢ + cᵢ - c_{i+1})qᵢ + cᵢbᵢq_{i-1}`, by (ai), (xi) and the definition of
`γᵢ`; and then `qᵢ - cᵢq_{i-1}` satisfies the recurrence of the `pᵢ`, using
`aᵢ + bᵢ + cᵢ = k`. -/

section Note161

open Polynomial

/-- `q₀ = p₀^W = 1`, `q_{n+1} = p_{n+1}^W + γₙ pₙ^W`. -/
def noteQ (aW xW g : ℕ → ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | n + 1 => thinPoly aW xW (n + 1) + C (g n) * thinPoly aW xW n

/-- The right-hand side of the note: `R₀ = 1`, `R_{n+1} = q_{n+1} - c_{n+1} qₙ`. -/
def noteRHS (aW xW g c : ℕ → ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | n + 1 => noteQ aW xW g (n + 1) - C (c (n + 1)) * noteQ aW xW g n

/-- The `Ã`-recurrence for `qᵢ = pᵢ^W + γ_{i-1}p^W_{i-1}`, `1 ≤ i ≤ d`. -/
theorem noteQ_rec {aW xW g aT b c : ℕ → ℂ} {d : ℕ}
    (hai : ∀ i, 1 ≤ i → i ≤ d → aW i = g i - g (i - 1) + aT i + c i - c (i + 1))
    (hxi : ∀ i, 1 ≤ i → i ≤ d →
      xW i = c i * b i + g (i - 1) * (aT i + c i - c (i + 1) - aW (i - 1)))
    (hg : ∀ i, 1 ≤ i → i < d → g i * xW i = c (i + 1) * b (i + 1) * g (i - 1))
    (n : ℕ) (hn : n + 1 ≤ d) :
    Polynomial.X * noteQ aW xW g (n + 1) = noteQ aW xW g (n + 2)
      + C (aT (n + 1) + c (n + 1) - c (n + 2)) * noteQ aW xW g (n + 1)
      + C (c (n + 1) * b (n + 1)) * noteQ aW xW g n := by
  have E3 := hai (n + 1) (by omega) hn
  have E4 := hxi (n + 1) (by omega) hn
  simp only [Nat.add_sub_cancel, show n + 1 + 1 = n + 2 by omega] at E3 E4
  have E1 : thinPoly aW xW (n + 2) = Polynomial.X * thinPoly aW xW (n + 1)
      - C (aW (n + 1)) * thinPoly aW xW (n + 1) - C (xW (n + 1)) * thinPoly aW xW n := rfl
  cases n with
  | zero =>
    simp only [noteQ]
    rw [E1]
    simp only [thinPoly, zero_add, E3, E4]
    simp only [map_add, map_sub, map_mul, map_one]
    ring
  | succ m =>
    have E2 : thinPoly aW xW (m + 2) = Polynomial.X * thinPoly aW xW (m + 1)
        - C (aW (m + 1)) * thinPoly aW xW (m + 1) - C (xW (m + 1)) * thinPoly aW xW m := rfl
    have E5 := hg (m + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at E5
    have E5' : C (g (m + 1)) * C (xW (m + 1)) = C (c (m + 2)) * C (b (m + 2)) * C (g m) := by
      rw [← map_mul, ← map_mul, ← map_mul, E5]
    simp only [noteQ, show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega]
    rw [show thinPoly aW xW (m + 3) = Polynomial.X * thinPoly aW xW (m + 2)
      - C (aW (m + 2)) * thinPoly aW xW (m + 2) - C (xW (m + 2)) * thinPoly aW xW (m + 1)
      from rfl, E3, E4]
    simp only [map_add, map_sub, map_mul]
    linear_combination (-C (g (m + 1))) * E2 + thinPoly aW xW m * E5'

/-- The note after **Theorem 16.1** (`endpoint1`), algebraic form: under (ai), (xi) for
`1 ≤ i ≤ d`, the defining relation `γᵢxᵢ(W) = c_{i+1}b_{i+1}γ_{i-1}` (`1 ≤ i < d`),
`γ₀ = a₀(W) + 1`, `a₀ = c₀ = 0`, `c₁ = 1` and `aᵢ + bᵢ + cᵢ = k` (`i ≤ d`), the polynomials
`pᵢ = thinPoly a (b_{i-1}cᵢ)` of the trivial module satisfy
`pᵢ = pᵢ^W + γ_{i-1}p^W_{i-1} - cᵢ(p^W_{i-1} + γ_{i-2}p^W_{i-2})` for `0 ≤ i ≤ d + 1`. -/
theorem note_endpoint1_abstract {aW xW g aT b c : ℕ → ℂ} {d : ℕ}
    (hγ0 : g 0 = aW 0 + 1) (ha0 : aT 0 = 0) (hc0 : c 0 = 0) (hc1 : c 1 = 1)
    (hk : ∀ i, i ≤ d → aT i + b i + c i = b 0)
    (hai : ∀ i, 1 ≤ i → i ≤ d → aW i = g i - g (i - 1) + aT i + c i - c (i + 1))
    (hxi : ∀ i, 1 ≤ i → i ≤ d →
      xW i = c i * b i + g (i - 1) * (aT i + c i - c (i + 1) - aW (i - 1)))
    (hg : ∀ i, 1 ≤ i → i < d → g i * xW i = c (i + 1) * b (i + 1) * g (i - 1))
    (i : ℕ) (hi : i ≤ d + 1) :
    thinPoly aT (fun j => b (j - 1) * c j) i = noteRHS aW xW g c i := by
  set xT : ℕ → ℂ := fun j => b (j - 1) * c j
  have key : ∀ n, n ≤ d → thinPoly aT xT n = noteRHS aW xW g c n ∧
      thinPoly aT xT (n + 1) = noteRHS aW xW g c (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨rfl, ?_⟩
      simp only [thinPoly, noteRHS, noteQ, hγ0, hc1, ha0, zero_add, map_add, map_one, map_zero]
      ring
    | succ m ih =>
      intro hm
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨h2, ?_⟩
      have hP : thinPoly aT xT (m + 2) = Polynomial.X * thinPoly aT xT (m + 1)
          - C (aT (m + 1)) * thinPoly aT xT (m + 1) - C (xT (m + 1)) * thinPoly aT xT m := rfl
      rw [show m + 1 + 1 = m + 2 by omega, hP, h1, h2]
      simp only [xT, Nat.add_sub_cancel]
      have QR := noteQ_rec hai hxi hg m hm
      cases m with
      | zero =>
        have E3 := hai 1 le_rfl hm
        have E4 := hxi 1 le_rfl hm
        have H := hk 1 hm
        simp only [Nat.sub_self] at E3 E4
        simp only [noteRHS, noteQ, thinPoly, zero_add, E3, E4, hγ0, hc0, hc1, ha0, ← H, map_add,
          map_sub, map_mul, map_one, map_zero]
        ring
      | succ k =>
        have QR' := noteQ_rec hai hxi hg k (by omega)
        have Hk : C (aT (k + 2)) + C (b (k + 2)) + C (c (k + 2))
            = C (aT (k + 1)) + C (b (k + 1)) + C (c (k + 1)) := by
          rw [← map_add, ← map_add, ← map_add, ← map_add, hk (k + 2) hm, hk (k + 1) (by omega)]
        simp only [noteRHS, show k + 1 + 1 = k + 2 by omega, show k + 2 + 1 = k + 3 by omega,
          show k + 1 + 2 = k + 3 by omega] at QR QR' ⊢
        simp only [map_add, map_sub, map_mul] at QR QR' ⊢
        linear_combination QR - C (c (k + 2)) * QR'
          + C (c (k + 2)) * noteQ aW xW g (k + 1) * Hk
  rcases Nat.lt_or_ge i (d + 1) with h | h
  · exact (key i (by omega)).1
  · obtain rfl : i = d + 1 := by omega
    exact (key d le_rfl).2

/-- The note after **Theorem 16.1** (`endpoint1`):
`pᵢ = pᵢ^W + γ_{i-1}p^W_{i-1} - cᵢ(p^W_{i-1} + γ_{i-2}p^W_{i-2})` for `0 ≤ i ≤ d + 1`
(`γ₋₁ = γ₋₂ = 0`), with `pᵢ = drgPoly G x i` the polynomials of the trivial module,
`pᵢ^W = thinPoly a xs i` those of `W`, and `γᵢ = endpointOneGamma G x a xs i`. -/
theorem endpoint1_note {x : X} {W : Submodule ℂ (X → ℂ)} {d : ℕ} {a xs : ℕ → ℂ}
    (h : EndpointOneHyp G x W d a xs) {i : ℕ} (hi : i ≤ d + 1) :
    drgPoly G x i = noteRHS a xs (endpointOneGamma G x a xs) (fun j => (cval G x j : ℂ)) i := by
  have hc1 := h.cval_one_eq
  show thinPoly (drgA G x) (fun j => (bval G x (j - 1) : ℂ) * cval G x j) i = _
  refine note_endpoint1_abstract (aT := drgA G x) (b := fun j => (bval G x j : ℂ))
    (c := fun j => (cval G x j : ℂ)) (endpointOneGamma_zero G x a xs) ?_ ?_ ?_
    (fun j hj => ?_) (fun j hj1 hj => ?_) (fun j hj1 hj => ?_) (fun j hj1 hj => ?_) i hi
  · simp [drgA, aval_zero h.connected (h.distReg x)]
  · simp [cval_zero]
  · simp [hc1]
  · have h1 := h.cval_add_aval_add_bval_eq (j := j) (by omega)
    simp only [drgA]
    linear_combination h1
  · exact endpoint1_ai h hj1 hj
  · exact endpoint1_xi h hj1 (by omega)
  · have hx := endpoint1_x_ne_zero h hj1 hj.le
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    rw [endpointOneGamma_succ, div_mul_cancel₀ _ hx, Nat.add_sub_cancel]

end Note161

end Terwilliger
