/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.Notes.Ch11to13
import Terwilliger.Notes.Ch09to10

/-!
# Lectures 12–15: measures, the data of thin modules, and the extreme eigenvalues

* **Theorem 12.1 (iii)** as stated since notes commit 8638e9c, with the side condition "one of
  the two measures is nonzero" (`two_thin_modules_iii_of_or`).
* **Definition 14.1**: the measure of `Γ` at `x`, `m_x(θ) = ‖E_θx̂‖²` (`graphMeasure`), which
  is the measure of the trivial module (`thinMeasure_trivialModule`), and its constancy in
  the regular and biregular cases (`graphMeasure_eq_of_regular`,
  `graphMeasure_eq_of_biregular`).
* **Proposition 13.1 (i)**: `dim E_θV = |X| m(θ)` (regular case) and
  `|X⁺|m⁺(θ) + |X⁻|m⁻(θ)` (biregular case).
* **Lemma 14.1 (i), (ii), (iii)** (`basic-data`): the polynomial `f_W`, its uniqueness and
  realness, `deg f_W ≤ 2r` (`basic_data_ii`, `basic_data_ii_natDegree`), and its roots; the
  "in particular" bound without `hbi`.
* **Lemma 14.2** (`thin-endpoint1`), with the proof of Lecture 15: `f_W` of an endpoint-1
  module is determined by `a₀(W)` (`thin_endpoint1_poly`), the case analysis (`thin_endpoint1`)
  and the isomorphism class (`thin_endpoint1_isModuleIso`).
* **Lemma 15.1** (`sedond-and-largest-ev`) (i) for every connected graph, (ii) for
  distance-regular graphs.
* The facts on `K_n` stated after Definition 15.1.
-/

set_option linter.unusedSectionVars false

open scoped Classical
open Matrix

noncomputable section

namespace Terwilliger

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X}

/-! ## Theorem 12.1 (iii) with a weaker side condition -/

/-- **Theorem 12.1 (iii)** (`two-thin-modules`), as stated in the notes since commit 8638e9c:
for every eigenvalue `θ` with `m(θ) ≠ 0` or `m'(θ) ≠ 0`, `p(θ)p'(θ) ∈ [0, 1]`.  This weakens the
side condition of the library's `two_thin_modules_iii` ("`m(θ) ≠ 0` and `m'(θ) ≠ 0`"): if
exactly one of the measures vanishes at `θ`, (ii) forces `p(θ)p'(θ) = 0`, as in the notes' new
proof.  (When both vanish the claim fails: `two_thin_modules_iii_condition_needed`, the Note
after the theorem.) -/
theorem two_thin_modules_iii_of_or {x y : X}
    {W W' : Submodule ℂ (X → ℂ)} {w w' : X → ℂ} {p p' : Polynomial ℂ}
    (hwne : w ≠ 0) (hw'ne : w' ≠ 0) (hw : w ∈ W) (hw' : w' ∈ W')
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hstable' : IsStable (subconstituentAlgebra (𝕜 := ℂ) G y).toSubalgebra W')
    (hprojW : ∀ u ∈ W, star u ⬝ᵥ
      (w' - ((vnorm w' / vnorm w : ℝ) : ℂ) •
        ((Polynomial.aeval (R := ℂ) (adj (𝕜 := ℂ) G)) p' *ᵥ w)) = 0)
    (hprojW' : ∀ u ∈ W', star u ⬝ᵥ
      (w - ((vnorm w / vnorm w' : ℝ) : ℂ) •
        ((Polynomial.aeval (R := ℂ) (adj (𝕜 := ℂ) G)) p *ᵥ w')) = 0)
    (θ : ℂ) (hθ : IsEigenvalue (adj (𝕜 := ℂ) G) θ)
    (hM : star (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w) ⬝ᵥ
        (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w) ≠ 0 ∨
      star (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w') ⬝ᵥ
        (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w') ≠ 0) :
    ∃ t : ℝ, (p.eval θ) * (p'.eval θ) = (t : ℂ) ∧ 0 ≤ t ∧ t ≤ 1 := by
  by_cases hboth : star (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w) ⬝ᵥ
        (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w) ≠ 0 ∧
      star (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w') ⬝ᵥ
        (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w') ≠ 0
  · exact two_thin_modules_iii hwne hw'ne hw hw' hstable hstable' hprojW hprojW' θ hθ
      hboth.1 hboth.2
  obtain ⟨hraw1, hraw2⟩ :=
    two_thin_modules_ii_raw hwne hw'ne hw hw' hstable hstable' hprojW hprojW' hθ
  have ha : vnorm w ≠ 0 := vnorm_ne_zero hwne
  have ha' : vnorm w' ≠ 0 := vnorm_ne_zero hw'ne
  refine ⟨0, ?_, le_rfl, zero_le_one⟩
  rw [Complex.ofReal_zero]
  rcases hM with hM | hM'
  · -- `m'(θ) = 0`, so `E_θ w' = 0` and `p'(θ) = 0`
    have h0 : star (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w') ⬝ᵥ
        (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w') = 0 := by
      by_contra h
      exact hboth ⟨hM, h⟩
    have hu' := star_dotProduct_self_eq_zero h0
    rw [hu', dotProduct_zero] at hraw1
    have hc : ((vnorm w' / vnorm w : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (div_ne_zero ha' ha)
    have := hraw1.symm
    rw [mul_eq_zero, mul_eq_zero] at this
    rcases this with (h | h) | h
    · exact absurd h hc
    · rw [h, mul_zero]
    · exact absurd h hM
  · have h0 : star (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w) ⬝ᵥ
        (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w) = 0 := by
      by_contra h
      exact hboth ⟨h, hM'⟩
    have hu := star_dotProduct_self_eq_zero h0
    rw [hu, star_zero, zero_dotProduct] at hraw2
    have hc : ((vnorm w / vnorm w' : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (div_ne_zero ha ha')
    have := hraw2.symm
    rw [mul_eq_zero, mul_eq_zero] at this
    rcases this with (h | h) | h
    · exact absurd h hc
    · rw [star_eq_zero] at h
      rw [h, zero_mul]
    · exact absurd h hM'

/-! ## Definition 14.1: the measure of `Γ` -/

variable (G) in
/-- **Definition 14.1**: the measure `m_x` of `Γ` at `x`, the measure of the trivial
`T(x)`-module: `m_x(θ) = ‖E_θ x̂‖²` at eigenvalues, `0` elsewhere (`‖x̂‖ = 1`). -/
def graphMeasure (x : X) : ℝ → ℝ := vecMeasure G (Pi.single x 1)

theorem single_ne_zero_complex (x : X) : (Pi.single x 1 : X → ℂ) ≠ 0 := by
  intro h
  have := congrFun h x
  simp at this

theorem single_mem_subconstImage_zero (hG : G.Connected) (x : X) :
    (Pi.single x 1 : X → ℂ) ∈ subconstImage (𝕜 := ℂ) G x 0 (trivialModule (𝕜 := ℂ) G x) :=
  ⟨Pi.single x 1, single_mem_trivialModule G x, by
    show subconst (𝕜 := ℂ) G x 0 *ᵥ Pi.single x 1 = Pi.single x 1
    rw [subconst_zero_mulVec hG]
    simp⟩

/-- **Definition 14.1**: `m_x` is the measure (Definition 9.2) of the trivial module. -/
theorem thinMeasure_trivialModule (hG : G.Connected) {x : X} (hdr : IsDistanceRegularAt G x) :
    thinMeasure G x (trivialModule (𝕜 := ℂ) G x) 0 = graphMeasure G x :=
  thinMeasure_eq (trivialModule_thin hdr hG) (single_mem_subconstImage_zero hG x)
    (single_ne_zero_complex x)

/-- At an eigenvalue, `m_x(θ) = (E_θ)ₓₓ`. -/
theorem ofReal_graphMeasure (x : X) {θ : ℂ} (hθ : θ ∈ eigFinset (adj (𝕜 := ℂ) G)) :
    ((graphMeasure G x θ.re : ℝ) : ℂ) = spectralProj (adj (𝕜 := ℂ) G) θ x x := by
  rw [graphMeasure, ofReal_vecMeasure hθ, star_single_dotProduct, Pi.single_eq_same, div_one,
    ← spectralProj_apply_self]

theorem graphMeasure_eq_zero_of_not_mem (x : X) {t : ℝ}
    (ht : (t : ℂ) ∉ eigFinset (adj (𝕜 := ℂ) G)) : graphMeasure G x t = 0 := by
  rw [graphMeasure, vecMeasure, if_neg ht]

theorem graphMeasure_nonneg (x : X) (t : ℝ) : 0 ≤ graphMeasure G x t := by
  rw [graphMeasure, vecMeasure]
  split_ifs
  · positivity
  · exact le_rfl

/-- Vertices of equal valency have the same measure (Theorem 13.1, proof). -/
theorem graphMeasure_eq_of_valency_eq (hG : G.Connected) (hdr : IsDistanceRegular G)
    {x x' : X} (hk : valency G x = valency G x') : graphMeasure G x = graphMeasure G x' := by
  funext t
  by_cases ht : (t : ℂ) ∈ eigFinset (adj (𝕜 := ℂ) G)
  · apply Complex.ofReal_injective
    have h1 := ofReal_graphMeasure (G := G) x ht
    have h2 := ofReal_graphMeasure (G := G) x' ht
    rw [Complex.ofReal_re] at h1 h2
    rw [h1, h2, spectralProj]
    exact aeval_apply_eq_of_valency_eq hG hdr hk _
  · rw [graphMeasure_eq_zero_of_not_mem x ht, graphMeasure_eq_zero_of_not_mem x' ht]

/-- **Definition 14.1**, case DR: the measure `m` does not depend on `x`. -/
theorem graphMeasure_eq_of_regular (hG : G.Connected) (hdr : IsDistanceRegular G) {k : ℕ}
    (hk : IsRegular G k) (x x' : X) : graphMeasure G x = graphMeasure G x' :=
  graphMeasure_eq_of_valency_eq hG hdr ((hk x).trans (hk x').symm)

/-- **Definition 14.1**, case DBR: the measure is `m⁺` on `X⁺` and `m⁻` on `X⁻`. -/
theorem graphMeasure_eq_of_biregular (hG : G.Connected) (hdr : IsDistanceRegular G)
    (S : Set X) {kp km : ℕ} (hp : ∀ u ∈ S, valency G u = kp) (hm : ∀ u ∉ S, valency G u = km)
    {x x' : X} (hxx : x ∈ S ↔ x' ∈ S) : graphMeasure G x = graphMeasure G x' := by
  apply graphMeasure_eq_of_valency_eq hG hdr
  by_cases hx : x ∈ S
  · rw [hp x hx, hp x' (hxx.1 hx)]
  · rw [hm x hx, hm x' (fun h => hx (hxx.2 h))]

/-! ## Proposition 13.1 (i) -/

/-- `dim E_θV = trace E_θ = Σₓ (E_θ)ₓₓ`. -/
theorem finrank_range_spectralProj (θ : ℂ) :
    (Module.finrank ℂ (LinearMap.range (spectralProj (adj (𝕜 := ℂ) G) θ).mulVecLin) : ℂ)
      = ∑ x, spectralProj (adj (𝕜 := ℂ) G) θ x x := by
  by_cases hθ : θ ∈ eigFinset (adj (𝕜 := ℂ) G)
  · have hidem : IsIdempotentElem (spectralProj (adj (𝕜 := ℂ) G) θ).mulVecLin := by
      show (spectralProj (adj (𝕜 := ℂ) G) θ).mulVecLin
          * (spectralProj (adj (𝕜 := ℂ) G) θ).mulVecLin
        = (spectralProj (adj (𝕜 := ℂ) G) θ).mulVecLin
      rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, spectralProj_mul_self (star_adj G) hθ]
    have hproj : LinearMap.IsProj (LinearMap.range (spectralProj (adj (𝕜 := ℂ) G) θ).mulVecLin)
        (spectralProj (adj (𝕜 := ℂ) G) θ).mulVecLin :=
      (LinearMap.isProj_range_iff_isIdempotentElem _).mpr hidem
    have h1 := hproj.trace
    have h2 : LinearMap.trace ℂ (X → ℂ) (spectralProj (adj (𝕜 := ℂ) G) θ).mulVecLin
        = (spectralProj (adj (𝕜 := ℂ) G) θ).trace := by
      have h3 := Matrix.trace_toLin'_eq (spectralProj (adj (𝕜 := ℂ) G) θ)
      simpa only [Matrix.toLin'_apply'] using h3
    rw [h2] at h1
    rw [← h1]
    rfl
  · rw [spectralProj_eq_zero (star_adj G) hθ]
    simp

/-- **Proposition 13.1 (i)** (`dim-diameter`), regular case: `dim E_θV = |X| m(θ)`. -/
theorem finrank_eigenspace_eq_card_mul_measure (hG : G.Connected) (hdr : IsDistanceRegular G)
    {k : ℕ} (hk : IsRegular G k) (x : X) {θ : ℂ} (hθ : θ ∈ eigFinset (adj (𝕜 := ℂ) G)) :
    (Module.finrank ℂ (LinearMap.range (spectralProj (adj (𝕜 := ℂ) G) θ).mulVecLin) : ℝ)
      = Fintype.card X * graphMeasure G x θ.re := by
  apply Complex.ofReal_injective
  push_cast
  rw [finrank_range_spectralProj, ofReal_graphMeasure x hθ]
  rw [Finset.sum_congr rfl fun z _ => (show spectralProj (adj (𝕜 := ℂ) G) θ z z
      = spectralProj (adj (𝕜 := ℂ) G) θ x x by
        rw [spectralProj]
        exact aeval_apply_eq_of_valency_eq hG hdr ((hk z).trans (hk x).symm) _)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Proposition 13.1 (i)** (`dim-diameter`), biregular case:
`dim E_θV = |X⁺| m⁺(θ) + |X⁻| m⁻(θ)`. -/
theorem finrank_eigenspace_eq_biregular (hG : G.Connected) (hdr : IsDistanceRegular G)
    (S : Set X) {kp km : ℕ} (hp : ∀ u ∈ S, valency G u = kp) (hm : ∀ u ∉ S, valency G u = km)
    {xp xm : X} (hxp : xp ∈ S) (hxm : xm ∉ S) {θ : ℂ} (hθ : θ ∈ eigFinset (adj (𝕜 := ℂ) G)) :
    (Module.finrank ℂ (LinearMap.range (spectralProj (adj (𝕜 := ℂ) G) θ).mulVecLin) : ℝ)
      = (Finset.univ.filter (· ∈ S)).card * graphMeasure G xp θ.re
        + (Finset.univ.filter (· ∉ S)).card * graphMeasure G xm θ.re := by
  apply Complex.ofReal_injective
  push_cast
  rw [finrank_range_spectralProj, ofReal_graphMeasure xp hθ, ofReal_graphMeasure xm hθ,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have h1 : ∀ z ∈ Finset.univ.filter (· ∈ S), spectralProj (adj (𝕜 := ℂ) G) θ z z
      = spectralProj (adj (𝕜 := ℂ) G) θ xp xp := by
    intro z hz
    rw [Finset.mem_filter] at hz
    rw [spectralProj]
    exact aeval_apply_eq_of_valency_eq hG hdr ((hp z hz.2).trans (hp xp hxp).symm) _
  have h2 : ∀ z ∈ Finset.univ.filter (· ∉ S), spectralProj (adj (𝕜 := ℂ) G) θ z z
      = spectralProj (adj (𝕜 := ℂ) G) θ xm xm := by
    intro z hz
    rw [Finset.mem_filter] at hz
    rw [spectralProj]
    exact aeval_apply_eq_of_valency_eq hG hdr ((hm z hz.2).trans (hm xm hxm).symm) _
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul]

/-- In the regular case, `m(θ) > 0` for every eigenvalue `θ`. -/
theorem graphMeasure_pos (hG : G.Connected) (hdr : IsDistanceRegular G) {k : ℕ}
    (hk : IsRegular G k) (x : X) {θ : ℂ} (hθ : θ ∈ eigFinset (adj (𝕜 := ℂ) G)) :
    0 < graphMeasure G x θ.re := by
  have hne := spectralProj_ne_zero (star_adj G) hθ
  have hfr : Module.finrank ℂ (LinearMap.range (spectralProj (adj (𝕜 := ℂ) G) θ).mulVecLin)
      ≠ 0 := by
    intro h0
    apply hne
    have h1 : LinearMap.range (spectralProj (adj (𝕜 := ℂ) G) θ).mulVecLin = ⊥ := by
      rw [← Submodule.finrank_eq_zero]
      exact h0
    rw [LinearMap.range_eq_bot] at h1
    apply Matrix.toLin'.injective
    show Matrix.toLin' (spectralProj (adj (𝕜 := ℂ) G) θ) = Matrix.toLin' 0
    simp [Matrix.toLin'_apply', h1]
  have h := finrank_eigenspace_eq_card_mul_measure hG hdr hk x hθ
  have hpos : (0 : ℝ) < Module.finrank ℂ
      (LinearMap.range (spectralProj (adj (𝕜 := ℂ) G) θ).mulVecLin) := by
    exact_mod_cast Nat.pos_of_ne_zero hfr
  rw [h] at hpos
  have hm := graphMeasure_nonneg (G := G) x θ.re
  rcases hm.lt_or_eq with hm | hm
  · exact hm
  · rw [← hm, mul_zero] at hpos
    exact absurd hpos (lt_irrefl 0)

/-! ## Lemma 14.1 -/

theorem natDegree_lagrangePoly_le (S : Finset ℂ) {θ : ℂ} (hθ : θ ∈ S) :
    (lagrangePoly S θ).natDegree ≤ S.card - 1 := by
  unfold lagrangePoly
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  unfold specFactor
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ ψ ∈ S.erase θ, (Polynomial.X - Polynomial.C ψ).natDegree
      = ∑ ψ ∈ S.erase θ, 1 := Finset.sum_congr rfl fun ψ _ => Polynomial.natDegree_X_sub_C ψ
    _ = (S.erase θ).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ S.card - 1 := (Finset.card_erase_of_mem hθ).le

/-- Two polynomials of degree `≤ D` that agree on `D + 1` points are equal. -/
theorem poly_eq_of_eval_eq {S : Finset ℂ} {D : ℕ} (hS : S.card = D + 1) {f g : Polynomial ℂ}
    (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D) (h : ∀ θ ∈ S, f.eval θ = g.eval θ) :
    f = g := by
  apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq S _ h
  rw [hS]
  refine (Polynomial.degree_le_of_natDegree_le ((Polynomial.natDegree_sub_le f g).trans
    (max_le hf hg))).trans_lt ?_
  exact_mod_cast Nat.lt_succ_self D

/-- The interpolation property `(ib)` of `f_W`. -/
def IsBasicPoly (G : SimpleGraph X) (x : X) (W : Submodule ℂ (X → ℂ)) (r : ℕ)
    (f : Polynomial ℂ) : Prop :=
  ∀ t : ℝ, ((thinMeasure G x W r t : ℝ) : ℂ) = (graphMeasure G x t : ℂ) * f.eval (t : ℂ)

/-- **Lemma 14.1 (i)** (`basic-data`).  Let `Γ` be a distance-regular graph (connected,
regular, distance-regular at every vertex) with `D + 1` distinct eigenvalues, and `W` a thin
irreducible `T(x)`-module with endpoint `r` and measure `m_W`.  There is a unique polynomial
`f_W` with `deg f_W ≤ D` and `m_W(θ) = m(θ) f_W(θ)` for every `θ ∈ ℝ`; moreover `f_W` has
real coefficients.  (`D` is the diameter by Proposition 13.1 (ii),
`card_eigFinset_of_regular`.) -/
theorem basic_data_i (hG : G.Connected) (hdr : IsDistanceRegular G) {k : ℕ}
    (hk : IsRegular G k) {D : ℕ} (hD : (eigFinset (adj (𝕜 := ℂ) G)).card = D + 1)
    {x : X} {W : Submodule ℂ (X → ℂ)} {r : ℕ}
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r) :
    (∃! f : Polynomial ℂ, f.natDegree ≤ D ∧ IsBasicPoly G x W r f) ∧
      ∀ f : Polynomial ℂ, f.natDegree ≤ D → IsBasicPoly G x W r f → ∀ n, (f.coeff n).im = 0 := by
  set S := eigFinset (adj (𝕜 := ℂ) G) with hSdef
  have hreal : ∀ θ ∈ S, ((θ.re : ℝ) : ℂ) = θ := fun θ hθ => by
    obtain ⟨t, rfl⟩ := eigenvalue_of_real (star_adj G) hθ
    rw [Complex.ofReal_re]
  have hm0 : ∀ θ ∈ S, (graphMeasure G x θ.re : ℂ) ≠ 0 := fun θ hθ =>
    Complex.ofReal_ne_zero.2 (graphMeasure_pos hG hdr hk x hθ).ne'
  -- the values at eigenvalues determine a basic polynomial
  have hvals : ∀ f, IsBasicPoly G x W r f ↔ ∀ θ ∈ S,
      f.eval θ = (thinMeasure G x W r θ.re : ℂ) / graphMeasure G x θ.re := by
    intro f
    constructor
    · intro hf θ hθ
      rw [hf θ.re, hreal θ hθ, mul_div_cancel_left₀ _ (hm0 θ hθ)]
    · intro hf t
      by_cases ht : (t : ℂ) ∈ S
      · have h1 := hf _ ht
        rw [Complex.ofReal_re] at h1
        rw [h1, mul_div_cancel₀]
        have := hm0 _ ht
        rwa [Complex.ofReal_re] at this
      · rw [thinMeasure_eq_zero_of_not_mem hthin hend ht, graphMeasure_eq_zero_of_not_mem x ht]
        simp
  have huniq : ∀ f g : Polynomial ℂ, f.natDegree ≤ D → IsBasicPoly G x W r f →
      g.natDegree ≤ D → IsBasicPoly G x W r g → f = g := by
    intro f g hf hfb hg hgb
    exact poly_eq_of_eval_eq hD hf hg fun θ hθ => by
      rw [(hvals f).1 hfb θ hθ, (hvals g).1 hgb θ hθ]
  refine ⟨?_, ?_⟩
  · set f : Polynomial ℂ := ∑ θ ∈ S, Polynomial.C ((thinMeasure G x W r θ.re : ℂ)
      / graphMeasure G x θ.re) * lagrangePoly S θ with hf
    have hfdeg : f.natDegree ≤ D := by
      rw [hf]
      refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun θ hθ => ?_)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      have := natDegree_lagrangePoly_le S hθ
      rw [hD] at this
      simpa using this
    have hfb : IsBasicPoly G x W r f := by
      rw [hvals]
      intro ψ hψ
      rw [hf, ← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom,
        Finset.sum_eq_single ψ]
      · rw [Polynomial.eval_mul, Polynomial.eval_C, lagrangePoly_eval_self S hψ, mul_one]
      · intro θ hθ hne
        rw [Polynomial.eval_mul, lagrangePoly_eval_of_ne hψ (Ne.symm hne), mul_zero]
      · intro h
        exact absurd hψ h
    exact ⟨f, ⟨hfdeg, hfb⟩, fun g hg => huniq g f hg.1 hg.2 hfdeg hfb⟩
  · intro f hfdeg hfb n
    set g : Polynomial ℂ := f.map (starRingEnd ℂ) with hg
    have hgdeg : g.natDegree ≤ D := Polynomial.natDegree_map_le.trans hfdeg
    have hgb : IsBasicPoly G x W r g := by
      rw [hvals]
      intro θ hθ
      have h1 := (hvals f).1 hfb θ hθ
      have hconj : (starRingEnd ℂ) θ = θ := by
        rw [← hreal θ hθ, Complex.conj_ofReal]
      rw [hg, Polynomial.eval_map, ← hconj, Polynomial.eval₂_at_apply, hconj, h1, map_div₀,
        Complex.conj_ofReal, Complex.conj_ofReal]
    have hfg := huniq f g hfdeg hfb hgdeg hgb
    have h2 := congrArg (fun p : Polynomial ℂ => p.coeff n) hfg
    simp only [hg, Polynomial.coeff_map] at h2
    exact Complex.conj_eq_iff_im.1 h2.symm

/-- **Lemma 14.1 (iii)** (`basic-data`): if `E_θ W = 0` for an eigenvalue `θ`, then
`λ - θ` divides `f_W`. -/
theorem basic_data_iii (hG : G.Connected) (hdr : IsDistanceRegular G) {k : ℕ}
    (hk : IsRegular G k) {x : X} {W : Submodule ℂ (X → ℂ)} {r : ℕ}
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    {f : Polynomial ℂ} (hf : IsBasicPoly G x W r f) {θ : ℂ}
    (hθ : θ ∈ eigFinset (adj (𝕜 := ℂ) G))
    (hEW : matImage (spectralProj (adj (𝕜 := ℂ) G) θ) W = ⊥) :
    Polynomial.X - Polynomial.C θ ∣ f := by
  obtain ⟨t, rfl⟩ := eigenvalue_of_real (star_adj G) hθ
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
  obtain ⟨w₀, hw₀, hw₀ne⟩ := (Submodule.ne_bot_iff _).1 hend.1
  have hw₀W : w₀ ∈ W := by
    obtain ⟨w, hw, rfl⟩ := hw₀
    exact hstable _ (subconst_mem_subconstituentAlgebra G x r) w hw
  have hE : spectralProj (adj (𝕜 := ℂ) G) (t : ℂ) *ᵥ w₀ = 0 := by
    have h1 : spectralProj (adj (𝕜 := ℂ) G) (t : ℂ) *ᵥ w₀
        ∈ matImage (spectralProj (adj (𝕜 := ℂ) G) (t : ℂ)) W := ⟨w₀, hw₀W, rfl⟩
    rw [hEW, Submodule.mem_bot] at h1
    exact h1
  have hmW : thinMeasure G x W r t = 0 := by
    rw [thinMeasure_eq hthin hw₀ hw₀ne]
    by_contra hne
    have h2 : vecMeasure G w₀ ((t : ℂ).re) ≠ 0 := by rwa [Complex.ofReal_re]
    exact (vecMeasure_ne_zero_iff hw₀ne hθ).1 h2 hE
  have h3 := hf t
  rw [hmW, Complex.ofReal_zero] at h3
  have hm0 : (graphMeasure G x t : ℂ) ≠ 0 := by
    have := (graphMeasure_pos hG hdr hk x hθ).ne'
    rw [Complex.ofReal_re] at this
    exact Complex.ofReal_ne_zero.2 this
  exact (mul_eq_zero.1 h3.symm).resolve_left hm0

/-- **Lemma 14.1 (iii)**, "in particular" (`basic-data`): `2r − D + d ≥ 0`, here without the
library's hypothesis `IntersectionNumbersIndependent` (supplied by Theorem 13.1). -/
theorem basic_data_diam_bound_of_regular (hG : G.Connected) (hdr : IsDistanceRegular G)
    {k : ℕ} (hk : IsRegular G k) {D : ℕ} (hD1 : 1 ≤ D) (hDall : ∀ a b : X, G.dist a b ≤ D)
    (hDex : ∃ a b : X, G.dist a b = D)
    {x : X} {W : Submodule ℂ (X → ℂ)} {r d : ℕ}
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W r d) :
    D ≤ 2 * r + d :=
  basic_data_diam_bound hG hdr (intersectionNumbersIndependent_of_regular hG hdr hk) hD1 hDall
    hDex hstable hirr hthin hend hdiam

/-- In a thin module, the orthogonal projection of `ŷ` onto `W` is `c w` with
`c = \bar{w_y}/‖w‖²`, for `0 ≠ w ∈ E*_r W` and `∂(x,y) = r` (used for Lemma 14.1 (ii)). -/
theorem single_proj_thin {x y : X} {W : Submodule ℂ (X → ℂ)} {r : ℕ}
    (hthin : ThinModule (𝕜 := ℂ) G x W) {w : X → ℂ}
    (hw : w ∈ subconstImage (𝕜 := ℂ) G x r W) (hw0 : w ≠ 0) (hxy : G.dist x y = r) :
    ∀ u ∈ W, star u ⬝ᵥ (Pi.single y 1 - (star (w y) / (star w ⬝ᵥ w)) • w) = 0 := by
  intro u hu
  have hEu : subconst (𝕜 := ℂ) G x r *ᵥ u ∈ subconstImage (𝕜 := ℂ) G x r W := ⟨u, hu, rfl⟩
  obtain ⟨c, hc⟩ := exists_smul_of_mem_subconstImage hthin hw hEu hw0
  have huy : u y = c * w y := by
    have h := congrFun hc y
    rw [subconst, Matrix.mulVec_diagonal, if_pos hxy, one_mul, Pi.smul_apply, smul_eq_mul] at h
    exact h
  have hww : star w ⬝ᵥ w ≠ 0 := fun h => hw0 (star_dotProduct_self_eq_zero h)
  have huw : star u ⬝ᵥ w = star c * (star w ⬝ᵥ w) := by
    conv_lhs => rw [← subconst_mulVec_self hw]
    rw [star_mulVec_dotProduct, star_subconst, hc, star_smul, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_sub, dotProduct_smul, huw, smul_eq_mul, _root_.dotProduct_single,
    Pi.star_apply, huy, star_mul', mul_one]
  field_simp
  ring

/-- **Lemma 14.1 (ii)** (`basic-data`): `m_W = m f` for a polynomial `f` of degree at most
`2r`.  The proof is the notes' one: Theorem 12.1 (ii) applied to `W` and the trivial
`T(y)`-module, for a vertex `y` with `w_y ≠ 0`, where the projection of `w` onto `Tŷ` is
`p(A)ŷ` with `deg p ≤ 2r` (library `qb_exists_proj_poly`) and, `W` being thin, the projection
of `ŷ` onto `W` is a multiple of `w` (`single_proj_thin`).  For the polynomial `f_W` of (i)
see `basic_data_ii_natDegree`. -/
theorem basic_data_ii (hG : G.Connected) (hdr : IsDistanceRegular G) {k : ℕ}
    (hk : IsRegular G k) {x : X} {W : Submodule ℂ (X → ℂ)} {r : ℕ}
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r) :
    ∃ f : Polynomial ℂ, f.natDegree ≤ 2 * r ∧ IsBasicPoly G x W r f := by
  have hbi := intersectionNumbersIndependent_of_regular hG hdr hk
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hend.1
  have hwW : w ∈ W := by
    obtain ⟨v, hv, rfl⟩ := hw
    exact hstable _ (subconst_mem_subconstituentAlgebra G x r) v hv
  obtain ⟨y, hy⟩ : ∃ y, w y ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hw0 (funext hcon)
  have hxy : G.dist x y = r := by
    by_contra hne
    exact hy (eq_zero_of_subconst_mulVec_self (subconst_mulVec_self hw) hne)
  obtain ⟨p, -, hpdeg, hp⟩ := qb_exists_proj_poly hG hdr hbi hw hxy hy
  set e : X → ℂ := Pi.single y 1 with hedef
  have he0 : e ≠ 0 := single_ne_zero_complex y
  set a : ℝ := vnorm w with hadef
  set b : ℝ := vnorm e with hbdef
  have ha : a ≠ 0 := vnorm_ne_zero hw0
  have hb : b ≠ 0 := vnorm_ne_zero he0
  have hab : ((a / b : ℝ) : ℂ) * ((b / a : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, mul_comm a b, div_self (mul_ne_zero hb ha),
      Complex.ofReal_one]
  have hba : ((b / a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (div_ne_zero hb ha)
  set Sw : ℂ := star w ⬝ᵥ w with hSw
  have hSw0 : Sw ≠ 0 := fun h => hw0 (star_dotProduct_self_eq_zero h)
  set cc : ℂ := star (w y) / Sw with hcc
  set p₂ : Polynomial ℂ := Polynomial.C ((b / a : ℝ) : ℂ) * p with hp₂
  set p' : Polynomial ℂ := Polynomial.C (cc / ((b / a : ℝ) : ℂ)) with hp'
  have hprojW' : ∀ u ∈ trivialModule (𝕜 := ℂ) G y, star u ⬝ᵥ
      (w - ((a / b : ℝ) : ℂ) • ((Polynomial.aeval (R := ℂ) (adj (𝕜 := ℂ) G)) p₂ *ᵥ e)) = 0 := by
    intro u hu
    have h1 : ((a / b : ℝ) : ℂ) • ((Polynomial.aeval (R := ℂ) (adj (𝕜 := ℂ) G)) p₂ *ᵥ e)
        = (Polynomial.aeval (R := ℂ) (adj (𝕜 := ℂ) G)) p *ᵥ e := by
      rw [hp₂, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.one_mul, Matrix.smul_mulVec, smul_smul, hab, one_smul]
    rw [h1]
    exact hp u hu
  have hprojW : ∀ u ∈ W, star u ⬝ᵥ
      (e - ((b / a : ℝ) : ℂ) • ((Polynomial.aeval (R := ℂ) (adj (𝕜 := ℂ) G)) p' *ᵥ w)) = 0 := by
    intro u hu
    have h1 : ((b / a : ℝ) : ℂ) • ((Polynomial.aeval (R := ℂ) (adj (𝕜 := ℂ) G)) p' *ᵥ w)
        = cc • w := by
      rw [hp', Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, mul_div_cancel₀ _ hba]
    rw [h1]
    exact single_proj_thin hthin hw hw0 hxy u hu
  refine ⟨Polynomial.C (((a / b : ℝ) : ℂ) / star (w y)) * p₂.map (starRingEnd ℂ), ?_, ?_⟩
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine Polynomial.natDegree_map_le.trans ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans hpdeg
  intro t
  by_cases ht : (t : ℂ) ∈ eigFinset (adj (𝕜 := ℂ) G)
  · have hθ : IsEigenvalue (adj (𝕜 := ℂ) G) (t : ℂ) :=
      (isEigenvalue_iff_mem_eigFinset (star_adj G)).2 ht
    obtain ⟨hraw1, hraw2⟩ := two_thin_modules_ii_raw hw0 he0 hwW (single_mem_trivialModule G y)
      hstable (isStable_trivialModule G y) hprojW hprojW' hθ
    rw [hp', Polynomial.eval_C] at hraw1
    have hm : ((thinMeasure G x W r t : ℝ) : ℂ)
        = (star (spectralProj (adj (𝕜 := ℂ) G) (t : ℂ) *ᵥ w)
          ⬝ᵥ (spectralProj (adj (𝕜 := ℂ) G) (t : ℂ) *ᵥ w)) / Sw := by
      rw [thinMeasure_eq hthin hw hw0, ← ofReal_vecMeasure ht, Complex.ofReal_re]
    have hm' : ((graphMeasure G x t : ℝ) : ℂ)
        = star (spectralProj (adj (𝕜 := ℂ) G) (t : ℂ) *ᵥ e)
          ⬝ᵥ (spectralProj (adj (𝕜 := ℂ) G) (t : ℂ) *ᵥ e) := by
      have h := ofReal_graphMeasure (G := G) y ht
      rw [Complex.ofReal_re] at h
      rw [graphMeasure_eq_of_regular hG hdr hk x y, h, spectralProj_apply_self]
    have hconj : (starRingEnd ℂ) (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
    rw [hm, hm', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, ← hconj,
      Polynomial.eval₂_at_apply, hconj]
    have hwy : star (w y) ≠ 0 := star_ne_zero.2 hy
    have key := hraw1.symm.trans hraw2
    simp only [← hadef, ← hbdef] at key
    rw [mul_div_cancel₀ _ hba] at key
    have key2 : star (w y) * (star (spectralProj (adj (𝕜 := ℂ) G) (t : ℂ) *ᵥ w)
          ⬝ᵥ (spectralProj (adj (𝕜 := ℂ) G) (t : ℂ) *ᵥ w))
        = Sw * (((a / b : ℝ) : ℂ) * star (Polynomial.eval (t : ℂ) p₂)
          * (star (spectralProj (adj (𝕜 := ℂ) G) (t : ℂ) *ᵥ e)
            ⬝ᵥ (spectralProj (adj (𝕜 := ℂ) G) (t : ℂ) *ᵥ e))) := by
      rw [← key, hcc, ← mul_assoc, mul_div_cancel₀ _ hSw0]
    rw [div_eq_iff hSw0, starRingEnd_apply]
    apply mul_left_cancel₀ hwy
    rw [key2]
    field_simp
  · rw [thinMeasure_eq_zero_of_not_mem hthin hend ht, graphMeasure_eq_zero_of_not_mem x ht]
    simp

/-- **Lemma 14.1 (ii)** (`basic-data`) for the polynomial `f_W` of (i): `deg f_W ≤ 2r`. -/
theorem basic_data_ii_natDegree (hG : G.Connected) (hdr : IsDistanceRegular G) {k : ℕ}
    (hk : IsRegular G k) {D : ℕ} (hD : (eigFinset (adj (𝕜 := ℂ) G)).card = D + 1)
    {x : X} {W : Submodule ℂ (X → ℂ)} {r : ℕ}
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W r)
    {f : Polynomial ℂ} (hfD : f.natDegree ≤ D) (hf : IsBasicPoly G x W r f) :
    f.natDegree ≤ 2 * r := by
  rcases le_or_gt (2 * r) D with h | h
  · obtain ⟨g, hg, hgb⟩ := basic_data_ii hG hdr hk hstable hthin hend
    have := (basic_data_i hG hdr hk hD hthin hend).1.unique ⟨hfD, hf⟩ ⟨hg.trans h, hgb⟩
    rw [this]
    exact hg
  · omega


/-! ## The complete graph (after Definition 15.1) -/

theorem top_dist_of_ne {u v : X} (h : u ≠ v) : (⊤ : SimpleGraph X).dist u v = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.2 ((SimpleGraph.top_adj u v).2 h)

theorem top_connected [Nonempty X] : (⊤ : SimpleGraph X).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  refine ⟨x, fun v => ?_⟩
  by_cases h : x = v
  · rw [h]
  · exact ((SimpleGraph.top_adj x v).2 h).reachable

/-- The counts `cᵢ(x,y)`, `aᵢ(x,y)`, `bᵢ(x,y)` are invariant under a permutation that
preserves adjacency and the distance from `x`. -/
theorem counts_eq_of_perm {x : X} (σ : X ≃ X)
    (hσ : ∀ u v, G.Adj (σ u) (σ v) ↔ G.Adj u v) (hd : ∀ z, G.dist x (σ z) = G.dist x z)
    (y : X) (j : ℕ) :
    cnum G x (σ y) j = cnum G x y j ∧ anum G x (σ y) j = anum G x y j ∧
      bnum G x (σ y) j = bnum G x y j := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [cnum, anum, bnum]
    symm
    refine Finset.card_equiv σ fun z => ?_
    simp [hσ, hd]

/-- `K_n` is distance-regular. -/
theorem top_isDistanceRegular : IsDistanceRegular (⊤ : SimpleGraph X) := by
  intro x i y y' hy hy'
  by_cases hyx : y = x
  · subst hyx
    have : y' = y := by
      by_contra hne
      rw [SimpleGraph.dist_self] at hy
      rw [top_dist_of_ne (Ne.symm hne)] at hy'
      omega
    subst this
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · have hy'x : y' ≠ x := by
      intro h
      rw [h, SimpleGraph.dist_self] at hy'
      rw [top_dist_of_ne (Ne.symm hyx)] at hy
      omega
    set σ := Equiv.swap y y'
    have hσ : ∀ u v, (⊤ : SimpleGraph X).Adj (σ u) (σ v) ↔ (⊤ : SimpleGraph X).Adj u v := by
      intro u v
      simp only [SimpleGraph.top_adj, ne_eq, σ.injective.eq_iff]
    have hσx : σ x = x := Equiv.swap_apply_of_ne_of_ne (Ne.symm hyx) (Ne.symm hy'x)
    have hd : ∀ z, (⊤ : SimpleGraph X).dist x (σ z) = (⊤ : SimpleGraph X).dist x z := by
      intro z
      by_cases hz : z = x
      · rw [hz, hσx]
      · have hz' : σ z ≠ x := by
          intro h
          apply hz
          rw [← hσx] at h
          exact σ.injective h
        rw [top_dist_of_ne (Ne.symm hz), top_dist_of_ne (Ne.symm hz')]
    have hσy : σ y = y' := Equiv.swap_apply_left y y'
    have h := counts_eq_of_perm σ hσ hd y
    rw [hσy] at h
    exact ⟨fun j => (h j).1.symm, fun j => (h j).2.1.symm, fun j => (h j).2.2.symm⟩

/-- `K_n` has valency `k = n - 1`. -/
theorem top_valency (x : X) : valency (⊤ : SimpleGraph X) x = Fintype.card X - 1 := by
  rw [valency_eq_card_filter]
  have hc : (Finset.univ.erase x).card = Fintype.card X - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  rw [← hc]
  congr 1
  ext u
  simp [SimpleGraph.top_adj, eq_comm]

/-- `K_n` has diameter `1` (`D = 1`). -/
theorem top_dist_le_one (u v : X) : (⊤ : SimpleGraph X).dist u v ≤ 1 := by
  by_cases h : u = v
  · rw [h, SimpleGraph.dist_self]
    exact zero_le_one
  · rw [top_dist_of_ne h]

/-- `K_n` has `a₁ = n - 2`. -/
theorem top_aval_one {x y : X} (hxy : x ≠ y) :
    aval (⊤ : SimpleGraph X) x 1 = Fintype.card X - 2 := by
  rw [aval_eq_anum (top_isDistanceRegular x) (top_dist_of_ne hxy), anum]
  have hc : ((Finset.univ.erase x).erase y).card = Fintype.card X - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hxy, Finset.mem_univ y⟩),
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    omega
  rw [← hc]
  congr 1
  · ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      SimpleGraph.top_adj]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun h => h2 h.symm, fun h => ?_, trivial⟩
      rw [h, SimpleGraph.dist_self] at h1
      exact zero_ne_one h1
    · rintro ⟨h1, h2, -⟩
      exact ⟨top_dist_of_ne (Ne.symm h2), fun h => h1 h.symm⟩

/-- `(A *ᵥ v) z = Σ v - v z` for `K_n`. -/
theorem top_adj_mulVec_apply (v : X → ℂ) (z : X) :
    (adj (𝕜 := ℂ) (⊤ : SimpleGraph X) *ᵥ v) z = (∑ u, v u) - v z := by
  simp only [Matrix.mulVec, dotProduct, adj_apply, SimpleGraph.top_adj, ite_mul, one_mul,
    zero_mul]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ z)]
  rw [Finset.sum_ite, Finset.filter_true_of_mem fun u hu => (Finset.ne_of_mem_erase hu).symm,
    Finset.filter_false_of_mem fun u hu => not_not.2 (Finset.ne_of_mem_erase hu).symm]
  simp

/-- `K_n` (`n ≥ 2`) has the two distinct eigenvalues `θ₀ = n - 1 = k` and `θ₁ = -1`. -/
theorem top_eigFinset (hX : 2 ≤ Fintype.card X) :
    eigFinset (adj (𝕜 := ℂ) (⊤ : SimpleGraph X)) = {(Fintype.card X : ℂ) - 1, -1} := by
  ext θ
  rw [← isEigenvalue_iff_mem_eigFinset', Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨v, hv0, hv⟩
    by_cases hθ : θ = -1
    · exact Or.inr hθ
    left
    have hθ1 : θ + 1 ≠ 0 := fun h => hθ (by linear_combination h)
    have hz : ∀ z, v z = (∑ u, v u) / (θ + 1) := by
      intro z
      have h1 := congrFun hv z
      rw [top_adj_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h1
      rw [eq_div_iff hθ1]
      linear_combination -h1
    have hS : (∑ u, v u) ≠ 0 := by
      intro h0
      apply hv0
      funext z
      rw [hz z, h0, zero_div, Pi.zero_apply]
    have hsum : (∑ u, v u) = Fintype.card X * ((∑ u, v u) / (θ + 1)) := by
      conv_lhs => rw [Finset.sum_congr rfl fun z _ => hz z]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 : (∑ u, v u) * (θ + 1) = (Fintype.card X : ℂ) * (∑ u, v u) := by
      conv_lhs => rw [hsum]
      rw [mul_div_assoc', div_mul_cancel₀ _ hθ1]
    have : θ + 1 = Fintype.card X := by
      apply mul_left_cancel₀ hS
      rw [h2, mul_comm]
    linear_combination this
  · haveI : Nonempty X := Fintype.card_pos_iff.1 (by omega)
    rintro (rfl | rfl)
    · refine ⟨fun _ => 1, fun h => by simpa using congrFun h (Classical.arbitrary X), ?_⟩
      · funext z
        rw [top_adj_mulVec_apply, Pi.smul_apply, smul_eq_mul]
        simp
    · obtain ⟨x, y, hxy⟩ : ∃ x y : X, x ≠ y := by
        have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
        exact exists_pair_ne X
      refine ⟨Pi.single x 1 - Pi.single y 1, fun h => ?_, ?_⟩
      · have := congrFun h x
        simp [Pi.single_eq_of_ne hxy] at this
      · funext z
        rw [top_adj_mulVec_apply, Pi.smul_apply, smul_eq_mul]
        simp [Finset.sum_sub_distrib]

/-! ## Lemma 15.1 -/

/-- `⟨x̂ - ŷ, M(x̂ - ŷ)⟩ = M_{xx} - M_{xy} - M_{yx} + M_{yy}`. -/
theorem star_sub_single_dotProduct (M : Matrix X X ℂ) (x y : X) :
    star (Pi.single x (1 : ℂ) - Pi.single y 1) ⬝ᵥ (M *ᵥ (Pi.single x 1 - Pi.single y 1))
      = M x x - M x y - M y x + M y y := by
  rw [star_sub, sub_dotProduct, mulVec_sub, dotProduct_sub, dotProduct_sub,
    star_single_dotProduct, star_single_dotProduct, star_single_dotProduct,
    star_single_dotProduct, mulVec_piSingle_one_apply, mulVec_piSingle_one_apply,
    mulVec_piSingle_one_apply, mulVec_piSingle_one_apply]
  ring

/-- `⟨w, E_θ w⟩ = ‖E_θ w‖²`. -/
theorem star_dotProduct_spectralProj_mulVec {θ : ℂ} (hθ : θ ∈ eigFinset (adj (𝕜 := ℂ) G))
    (w : X → ℂ) :
    star w ⬝ᵥ (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w)
      = star (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w)
        ⬝ᵥ (spectralProj (adj (𝕜 := ℂ) G) θ *ᵥ w) := by
  conv_lhs => rw [← spectralProj_mul_self (star_adj G) hθ, ← Matrix.mulVec_mulVec]
  rw [star_mulVec_dotProduct, star_spectralProj (star_adj G) hθ]

/-- **Lemma 15.1 (i)**, key step (no distance-regularity needed, see the note after the
lemma): if every eigenvalue of a connected graph is `≥ -1`, the graph is complete. -/
theorem eq_top_of_forall_eigenvalue_ge (hG : G.Connected)
    (h : ∀ θ ∈ eigFinset (adj (𝕜 := ℂ) G), -1 ≤ θ.re) : G = ⊤ := by
  set A := adj (𝕜 := ℂ) G with hA
  have hAs : star A = A := star_adj G
  -- `A + 1 = Σ (θ + 1) E_θ`
  have hspec : A + 1 = ∑ θ ∈ eigFinset A, (θ + 1) • spectralProj A θ := by
    simp only [add_smul, one_smul, Finset.sum_add_distrib]
    rw [← spectral_theorem hAs, sum_spectralProj hAs]
  -- columns of `A + 1` agree along edges
  have hcol : ∀ x y, G.Adj x y → ∀ z, (A + 1) z x = (A + 1) z y := by
    intro x y hxy z
    set w : X → ℂ := Pi.single x 1 - Pi.single y 1 with hw
    have hq : star w ⬝ᵥ ((A + 1) *ᵥ w) = 0 := by
      rw [hw, star_sub_single_dotProduct]
      simp only [Matrix.add_apply, hA, adj_apply, Matrix.one_apply, hxy, hxy.symm,
        G.loopless.irrefl x, G.loopless.irrefl y, hxy.ne, hxy.ne.symm, if_true, if_false]
      norm_num
    -- each term `(θ+1)‖E_θ w‖²` is a nonnegative real
    have hterm : ∀ θ ∈ eigFinset A, star w ⬝ᵥ (((θ + 1) • spectralProj A θ) *ᵥ w)
        = (((θ.re + 1) * (vnorm (spectralProj A θ *ᵥ w) * vnorm (spectralProj A θ *ᵥ w)) : ℝ)
          : ℂ) := by
      intro θ hθ
      obtain ⟨t, rfl⟩ := eigenvalue_of_real hAs hθ
      rw [Matrix.smul_mulVec, dotProduct_smul, star_dotProduct_spectralProj_mulVec hθ,
        star_dotProduct_self_eq_ofReal, smul_eq_mul, Complex.ofReal_re]
      push_cast
      ring
    have hsum : ∑ θ ∈ eigFinset A,
        ((θ.re + 1) * (vnorm (spectralProj A θ *ᵥ w) * vnorm (spectralProj A θ *ᵥ w))) = 0 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_sum, ← Finset.sum_congr rfl hterm, Complex.ofReal_zero, ← hq,
        hspec, Matrix.sum_mulVec, dotProduct_sum]
    have hnn : ∀ θ ∈ eigFinset A,
        0 ≤ (θ.re + 1) * (vnorm (spectralProj A θ *ᵥ w) * vnorm (spectralProj A θ *ᵥ w)) :=
      fun θ hθ => mul_nonneg (by linarith [h θ hθ]) (mul_self_nonneg _)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum
    have hAw : (A + 1) *ᵥ w = 0 := by
      rw [hspec, Matrix.sum_mulVec]
      refine Finset.sum_eq_zero fun θ hθ => ?_
      rcases mul_eq_zero.1 (hzero θ hθ) with h1 | h1
      · obtain ⟨t, rfl⟩ := eigenvalue_of_real hAs hθ
        rw [Complex.ofReal_re] at h1
        have : (t : ℂ) + 1 = 0 := by
          rw [show (t : ℂ) + 1 = ((t + 1 : ℝ) : ℂ) by push_cast; ring, h1, Complex.ofReal_zero]
        rw [this, zero_smul, Matrix.zero_mulVec]
      · have h2 : vnorm (spectralProj A θ *ᵥ w) = 0 := mul_self_eq_zero.1 h1
        have h3 : spectralProj A θ *ᵥ w = 0 := by
          by_contra hne
          exact (vnorm_ne_zero hne) h2
        rw [Matrix.smul_mulVec, h3, smul_zero]
    have h4 := congrFun hAw z
    rw [hw, Matrix.mulVec_sub, Pi.sub_apply, mulVec_piSingle_one_apply,
      mulVec_piSingle_one_apply, Pi.zero_apply, sub_eq_zero] at h4
    exact h4
  -- hence along walks
  have hwalk : ∀ x y (p : G.Walk x y) z, (A + 1) z x = (A + 1) z y := by
    intro x y p
    induction p with
    | nil => exact fun z => rfl
    | cons hadj _ ih => exact fun z => (hcol _ _ hadj z).trans (ih z)
  ext u v
  rw [SimpleGraph.top_adj]
  constructor
  · exact fun huv => huv.ne
  · intro huv
    obtain ⟨p⟩ := hG.preconnected u v
    have h1 := hwalk u v p v
    simp only [Matrix.add_apply, hA, adj_apply, Matrix.one_apply, if_pos rfl,
      G.loopless.irrefl v, if_false, zero_add, huv.symm, if_false, add_zero] at h1
    by_contra hnadj
    rw [if_neg (fun h => hnadj h.symm)] at h1
    exact one_ne_zero h1.symm

/-- **Lemma 15.1 (i)** (`sedond-and-largest-ev`), for any connected graph with at least two
vertices (the note after the lemma: distance-regularity is not needed): the least
eigenvalue `θ_D` satisfies `θ_D ≤ -1`, with equality iff `D = 1`, i.e. iff `Γ` is
complete.  Stated as: some eigenvalue is `≤ -1`, and all eigenvalues are `≥ -1` iff
`Γ = K_n`. -/
theorem least_eigenvalue (hG : G.Connected) (hX : 2 ≤ Fintype.card X) :
    (∃ θ ∈ eigFinset (adj (𝕜 := ℂ) G), θ.re ≤ -1) ∧
      ((∀ θ ∈ eigFinset (adj (𝕜 := ℂ) G), -1 ≤ θ.re) ↔ G = ⊤) := by
  have hiff : (∀ θ ∈ eigFinset (adj (𝕜 := ℂ) G), -1 ≤ θ.re) ↔ G = ⊤ := by
    refine ⟨eq_top_of_forall_eigenvalue_ge hG, ?_⟩
    rintro rfl θ hθ
    rw [top_eigFinset hX, Finset.mem_insert, Finset.mem_singleton] at hθ
    rcases hθ with rfl | rfl
    · simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re]
      have : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast hX
      linarith
    · simp
  refine ⟨?_, hiff⟩
  by_contra hcon
  push_neg at hcon
  have htop := hiff.1 fun θ hθ => (hcon θ hθ).le
  subst htop
  have hmem : (-1 : ℂ) ∈ eigFinset (adj (𝕜 := ℂ) (⊤ : SimpleGraph X)) := by
    rw [top_eigFinset hX]
    simp
  have := hcon _ hmem
  simp at this

/-- **Lemma 15.1 (ii)** (`sedond-and-largest-ev`), for a distance-regular graph (connected,
`k`-regular, distance-regular at every vertex) with at least two vertices: the second
largest eigenvalue `θ₁` satisfies `θ₁ ≥ -1`, with equality iff `D = 1`, i.e. iff `Γ` is
complete.  Stated as: some eigenvalue `θ ≠ k` is `≥ -1`, and all eigenvalues `θ ≠ k` are
`≤ -1` iff `Γ = K_n`.  (The notes' proof: `Σ_θ m(θ)(θ+1) = 1` with `m(k) = 1/|X|`.) -/
theorem second_eigenvalue (hG : G.Connected) (hdr : IsDistanceRegular G) {k : ℕ}
    (hk : IsRegular G k) (hX : 2 ≤ Fintype.card X) :
    (∃ θ ∈ eigFinset (adj (𝕜 := ℂ) G), θ ≠ k ∧ -1 ≤ θ.re) ∧
      ((∀ θ ∈ eigFinset (adj (𝕜 := ℂ) G), θ ≠ k → θ.re ≤ -1) ↔ G = ⊤) := by
  haveI : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  set A := adj (𝕜 := ℂ) G with hA
  have hAs : star A = A := star_adj G
  have hbi := intersectionNumbersIndependent_of_regular hG hdr hk
  have hkx : (bval G x 0 : ℂ) = k := by rw [bval_zero (hdr x), hk x]
  -- `E_k = J/|X|`
  have hEk : spectralProj A (k : ℂ) = (1 / (Fintype.card X : ℂ)) • (allOnes : Matrix X X ℂ) := by
    rw [← hkx]
    exact (smul_allOnes_eq_spectralProj hG hdr hbi x (D := Finset.univ.sup fun p : X × X =>
      G.dist p.1 p.2) fun a b => Finset.le_sup (f := fun p : X × X => G.dist p.1 p.2)
        (Finset.mem_univ (a, b))).symm
  have hNne : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hkmem : (k : ℂ) ∈ eigFinset A := by
    by_contra h
    have h1 := spectralProj_eq_zero hAs h
    rw [hEk] at h1
    have h2 := congrFun (congrFun h1 x) x
    simp [allOnes, hNne] at h2
  -- the identity `Σ_θ (θ + 1) m(θ) = 1`
  have hident : ∑ θ ∈ eigFinset A, (θ + 1) * spectralProj A θ x x = 1 := by
    have h1 : ∑ θ ∈ eigFinset A, spectralProj A θ x x = 1 := by
      have h0 := congrFun (congrFun (sum_spectralProj hAs) x) x
      rw [Matrix.sum_apply, Matrix.one_apply_eq] at h0
      exact h0
    have h2 : ∑ θ ∈ eigFinset A, θ * spectralProj A θ x x = 0 := by
      have h3 := congrFun (congrFun (spectral_theorem hAs) x) x
      rw [Matrix.sum_apply] at h3
      simp only [Matrix.smul_apply, smul_eq_mul] at h3
      rw [← h3, hA, adj_apply, if_neg (G.loopless.irrefl x)]
    simp only [add_mul, one_mul, Finset.sum_add_distrib, h1, h2, zero_add]
  -- real form of the terms
  have hterm : ∀ θ ∈ eigFinset A, (θ + 1) * spectralProj A θ x x
      = (((θ.re + 1) * graphMeasure G x θ.re : ℝ) : ℂ) := by
    intro θ hθ
    obtain ⟨t, rfl⟩ := eigenvalue_of_real hAs hθ
    rw [← ofReal_graphMeasure x hθ, Complex.ofReal_re]
    push_cast
    ring
  have hidentR : ∑ θ ∈ eigFinset A, (θ.re + 1) * graphMeasure G x θ.re = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, ← Finset.sum_congr rfl hterm, hident, Complex.ofReal_one]
  have hmk : graphMeasure G x (k : ℂ).re = 1 / Fintype.card X := by
    apply Complex.ofReal_injective
    rw [ofReal_graphMeasure x hkmem, hEk]
    simp [allOnes]
  have hiff : (∀ θ ∈ eigFinset A, θ ≠ k → θ.re ≤ -1) ↔ G = ⊤ := by
    constructor
    · intro hle
      have hrest : ∑ θ ∈ (eigFinset A).erase (k : ℂ), (θ.re + 1) * graphMeasure G x θ.re ≤ 0 :=
        Finset.sum_nonpos fun θ hθ => mul_nonpos_of_nonpos_of_nonneg
          (by linarith [hle θ (Finset.mem_of_mem_erase hθ) (Finset.ne_of_mem_erase hθ)])
          (graphMeasure_nonneg x _)
      rw [← Finset.add_sum_erase _ _ hkmem, hmk] at hidentR
      have hcard : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
      have hle1 : (1 : ℝ) ≤ ((k : ℂ).re + 1) * (1 / Fintype.card X) := by linarith
      rw [Complex.natCast_re, mul_one_div, le_div_iff₀ hcard, one_mul] at hle1
      -- `k ≥ |X| - 1`, so every vertex is adjacent to all others
      ext u v
      rw [SimpleGraph.top_adj]
      refine ⟨fun h => h.ne, fun huv => ?_⟩
      have hsub : (Finset.univ.filter fun w => G.Adj u w) ⊆ Finset.univ.erase u := by
        intro w hw
        rw [Finset.mem_filter] at hw
        exact Finset.mem_erase.2 ⟨hw.2.ne.symm, Finset.mem_univ w⟩
      have hcardle : (Finset.univ.erase u).card ≤ (Finset.univ.filter fun w => G.Adj u w).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
          ← valency_eq_card_filter, hk u]
        have : (Fintype.card X : ℝ) ≤ k + 1 := hle1
        have : Fintype.card X ≤ k + 1 := by exact_mod_cast this
        omega
      have heq := Finset.eq_of_subset_of_card_le hsub hcardle
      have hv : v ∈ Finset.univ.filter fun w => G.Adj u w := by
        rw [heq]
        exact Finset.mem_erase.2 ⟨Ne.symm huv, Finset.mem_univ v⟩
      rw [Finset.mem_filter] at hv
      exact hv.2
    · rintro rfl θ hθ hθk
      rw [top_eigFinset hX, Finset.mem_insert, Finset.mem_singleton] at hθ
      rcases hθ with rfl | rfl
      · exfalso
        apply hθk
        have hkv := hk x
        rw [top_valency] at hkv
        rw [← hkv, Nat.cast_sub (by omega), Nat.cast_one]
      · simp
  refine ⟨?_, hiff⟩
  by_contra hcon
  push_neg at hcon
  have htop := hiff.1 fun θ hθ hθk => (hcon θ hθ hθk).le
  subst htop
  have hmem : (-1 : ℂ) ∈ eigFinset (adj (𝕜 := ℂ) (⊤ : SimpleGraph X)) := by
    rw [top_eigFinset hX]
    simp
  have hne : (-1 : ℂ) ≠ k := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have := hcon _ hmem hne
  simp at this

/-- **Note on Lemma 14.2** (`θ₁ > -1`, `θ_D < -1` for `D ≥ 2`): for a distance-regular graph
which is not complete, every eigenvalue `≠ k` is `> -1` for some, and `< -1` for others;
precisely: some eigenvalue is `< -1`, and some eigenvalue `≠ k` is `> -1`. -/
theorem extreme_eigenvalues_strict (hG : G.Connected) (hdr : IsDistanceRegular G) {k : ℕ}
    (hk : IsRegular G k) (hX : 2 ≤ Fintype.card X) (hne : G ≠ ⊤) :
    (∃ θ ∈ eigFinset (adj (𝕜 := ℂ) G), θ.re < -1) ∧
      (∃ θ ∈ eigFinset (adj (𝕜 := ℂ) G), θ ≠ k ∧ -1 < θ.re) := by
  constructor
  · by_contra h
    push_neg at h
    exact hne ((least_eigenvalue hG hX).2.1 h)
  · by_contra h
    push_neg at h
    exact hne ((second_eigenvalue hG hdr hk hX).2.1 h)

/-- `K_n`: the polynomial `p₂ = λ² - a₁λ - k = (λ - (n-1))(λ + 1)` of the trivial module,
whose roots are the two eigenvalues. -/
theorem top_drgPoly_two (hX : 2 ≤ Fintype.card X) (x : X) :
    drgPoly (⊤ : SimpleGraph X) x 2
      = (Polynomial.X - Polynomial.C ((Fintype.card X : ℂ) - 1)) * (Polynomial.X + 1) := by
  haveI : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨y, hxy⟩ := exists_ne x
  have hG : (⊤ : SimpleGraph X).Connected := top_connected
  have hdr := top_isDistanceRegular (X := X) x
  have ha0 := aval_zero hG hdr
  have ha1 := top_aval_one (Ne.symm hxy)
  have hb0 : bval (⊤ : SimpleGraph X) x 0 = Fintype.card X - 1 := by
    rw [bval_zero hdr, top_valency]
  have hc1 := cval_one hG hdr (top_dist_of_ne (Ne.symm hxy))
  have e1 : ((Fintype.card X - 1 : ℕ) : ℂ) = (Fintype.card X : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have e2 : ((Fintype.card X - 2 : ℕ) : ℂ) = (Fintype.card X : ℂ) - 2 := by
    rw [Nat.cast_sub hX, Nat.cast_ofNat]
  simp only [drgPoly, thinPoly, drgA, drgX, ha0, ha1, hb0, hc1, Nat.cast_zero, Nat.cast_one,
    e1, e2, Nat.sub_self, Nat.add_sub_cancel, map_zero, sub_zero, mul_one, map_one]
  simp only [map_sub, map_one, Polynomial.C_ofNat]
  ring

/-! ## Lemma 14.2 (`thin-endpoint1`), with the proof of Lecture 15 -/

/-- In a `k`-regular graph every eigenvalue satisfies `|θ| ≤ k` (used for `θ < k` when
`θ ≠ k`). -/
theorem norm_le_of_mem_eigFinset {k : ℕ} (hk : IsRegular G k) {θ : ℂ}
    (hθ : θ ∈ eigFinset (adj (𝕜 := ℂ) G)) : ‖θ‖ ≤ k := by
  obtain ⟨v, hv0, hv⟩ := isEigenvalue_iff_mem_eigFinset'.2 hθ
  obtain ⟨z0, hz0⟩ := Function.ne_iff.1 hv0
  haveI : Nonempty X := ⟨z0⟩
  obtain ⟨z, hz⟩ := Finite.exists_max (fun w => ‖v w‖)
  have hvz : 0 < ‖v z‖ := lt_of_lt_of_le (norm_pos_iff.2 hz0) (hz z0)
  have h1 : ‖θ‖ * ‖v z‖ = ‖(adj (𝕜 := ℂ) G *ᵥ v) z‖ := by
    rw [hv, Pi.smul_apply, smul_eq_mul, norm_mul]
  have h2 : ‖(adj (𝕜 := ℂ) G *ᵥ v) z‖ ≤ (k : ℝ) * ‖v z‖ := by
    rw [Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ w, ‖adj (𝕜 := ℂ) G z w * v w‖
        ≤ ∑ w, (if G.Adj z w then ‖v z‖ else 0) := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [adj_apply]
          split_ifs
          · rw [one_mul]; exact hz w
          · simp
      _ = (k : ℝ) * ‖v z‖ := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hk z,
            valency_eq_card_filter]
  exact le_of_mul_le_mul_right (h1 ▸ h2) hvz

/-- An eigenvalue `θ ≠ k` of a `k`-regular graph satisfies `θ < k`. -/
theorem re_lt_of_mem_eigFinset {k : ℕ} (hk : IsRegular G k) {θ : ℂ}
    (hθ : θ ∈ eigFinset (adj (𝕜 := ℂ) G)) (hne : θ ≠ k) : θ.re < k := by
  obtain ⟨t, rfl⟩ := eigenvalue_of_real (star_adj G) hθ
  rw [Complex.ofReal_re]
  have h := norm_le_of_mem_eigFinset hk hθ
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  have hne' : t ≠ k := fun h' => hne (by rw [h']; push_cast; rfl)
  exact lt_of_le_of_ne ((le_abs_self t).trans h) hne'

/-- `k` is an eigenvalue of a connected `k`-regular graph that is distance-regular at every
vertex (`E_k = J/|X| ≠ 0`). -/
theorem valency_mem_eigFinset (hG : G.Connected) (hdr : IsDistanceRegular G) {k : ℕ}
    (hk : IsRegular G k) {D : ℕ} (hDall : ∀ a b : X, G.dist a b ≤ D) (x : X) :
    (k : ℂ) ∈ eigFinset (adj (𝕜 := ℂ) G) := by
  have hbi := intersectionNumbersIndependent_of_regular hG hdr hk
  have hkx : (bval G x 0 : ℂ) = k := by rw [bval_zero (hdr x), hk x]
  have hEk : spectralProj (adj (𝕜 := ℂ) G) (k : ℂ)
      = (1 / (Fintype.card X : ℂ)) • (allOnes : Matrix X X ℂ) := by
    rw [← hkx]
    exact (smul_allOnes_eq_spectralProj hG hdr hbi x hDall).symm
  haveI : Nonempty X := ⟨x⟩
  by_contra h
  have h1 := spectralProj_eq_zero (star_adj G) h
  rw [hEk] at h1
  have h2 := congrFun (congrFun h1 x) x
  have hNne : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [allOnes, hNne] at h2

/-- `∑_θ q(θ) E_θ = q(A)`. -/
theorem sum_eval_smul_spectralProj {A : Matrix X X ℂ} (hA : star A = A) (q : Polynomial ℂ) :
    ∑ θ ∈ eigFinset A, q.eval θ • spectralProj A θ = Polynomial.aeval A q := by
  conv_rhs => rw [← mul_one (Polynomial.aeval A q), ← sum_spectralProj hA, Finset.mul_sum]
  exact Finset.sum_congr rfl fun θ hθ => (aeval_mul_spectralProj hA q hθ).symm

/-- The moments of the measure of `Γ`: `∑_θ q(θ) m_x(θ) = q(A)ₓₓ`. -/
theorem sum_eval_mul_graphMeasure (x : X) (q : Polynomial ℂ) :
    ∑ θ ∈ eigFinset (adj (𝕜 := ℂ) G), q.eval θ * (graphMeasure G x θ.re : ℂ)
      = Polynomial.aeval (adj (𝕜 := ℂ) G) q x x := by
  rw [← sum_eval_smul_spectralProj (star_adj G) q, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun θ hθ => ?_
  rw [ofReal_graphMeasure x hθ, Matrix.smul_apply, smul_eq_mul]

/-- `∑_θ θʲ m_x(θ) = (Aʲ)ₓₓ`. -/
theorem sum_pow_mul_graphMeasure (x : X) (j : ℕ) :
    ∑ θ ∈ eigFinset (adj (𝕜 := ℂ) G), θ ^ j * (graphMeasure G x θ.re : ℂ)
      = ((adj (𝕜 := ℂ) G) ^ j) x x := by
  have h := sum_eval_mul_graphMeasure (G := G) x (Polynomial.X ^ j)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, map_pow, Polynomial.aeval_X] at h
  exact h

/-- `(A²)_{yx} = a₁` for adjacent `x`, `y`. -/
theorem adj_sq_apply_of_adj {x y : X} (hdr : IsDistanceRegularAt G x) (hxy : G.Adj x y) :
    ((adj (𝕜 := ℂ) G) ^ 2) y x = (aval G x 1 : ℂ) := by
  rw [aval_eq_anum hdr (SimpleGraph.dist_eq_one_iff_adj.2 hxy), sq, Matrix.mul_apply, anum,
    Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [adj_apply, adj_apply]
  by_cases h1 : G.Adj y z <;> by_cases h2 : G.Adj x z <;>
    simp [h1, h2, SimpleGraph.dist_eq_one_iff_adj, G.adj_comm z x]

/-- The polynomial `f_W` of a thin irreducible module of endpoint `1` (Lemma 14.2):
`f = σ₂λ² + σ₁'λ + σ₀'` with `σ₂ = -(1 + a₀(W))/(k b₁)` (the notes' `σ₂`),
`σ₁' = (a₀(W) - σ₂ k a₁)/k`, `σ₀' = 1 - σ₂ k`.  (In the notes' basis `p₀, p₁, p₂`:
`f = p₀ + (a₀(W)/k) p₁ + σ₂ p₂`.) -/
def endpointOnePoly (k a₁ b₁ : ℕ) (a₀ : ℂ) : Polynomial ℂ :=
  Polynomial.C (-(1 + a₀) / ((k : ℂ) * b₁)) * Polynomial.X ^ 2
    + Polynomial.C ((a₀ - -(1 + a₀) / ((k : ℂ) * b₁) * k * a₁) / k) * Polynomial.X
    + Polynomial.C (1 - -(1 + a₀) / ((k : ℂ) * b₁) * k)

/-- The notes' claim in the proof of **Lemma 14.2**: `f_W = p₀ + (a₀(W)/k) p₁ + σ₂ p₂` with
`σ₂ = -(1 + a₀(W))/(k b₁)`, where `p₀ = 1`, `p₁ = λ`, `p₂ = λ² - a₁λ - k`. -/
theorem endpointOnePoly_eq (k a₁ b₁ : ℕ) (a₀ : ℂ) (hk : (k : ℂ) ≠ 0)
    (hkb : (k : ℂ) = 1 + a₁ + b₁) :
    endpointOnePoly k a₁ b₁ a₀ = 1 + Polynomial.C (a₀ / k) * Polynomial.X
      + Polynomial.C (-(1 + a₀) / ((k : ℂ) * b₁))
        * (Polynomial.X ^ 2 - Polynomial.C (a₁ : ℂ) * Polynomial.X - Polynomial.C (k : ℂ)) := by
  apply Polynomial.funext
  intro t
  simp only [endpointOnePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_sub]
  field_simp
  ring

/-- The data of the trivial module and of `W` that the proof of Lemma 14.2 needs. -/
theorem thin_endpoint1_aux (hG : G.Connected) (hdr : IsDistanceRegular G) {k : ℕ}
    (hk : IsRegular G k) {D : ℕ} (hD2 : 2 ≤ D) (hDall : ∀ a b : X, G.dist a b ≤ D)
    (hDex : ∃ a b : X, G.dist a b = D) (x : X) :
    (∃ y, G.Adj x y) ∧ (k : ℂ) ≠ 0 ∧ (bval G x 1 : ℂ) ≠ 0 ∧
      (k : ℂ) = 1 + aval G x 1 + bval G x 1 ∧
      (eigFinset (adj (𝕜 := ℂ) G)).card = D + 1 := by
  have hbi := intersectionNumbersIndependent_of_regular hG hdr hk
  obtain ⟨a, b, hab⟩ := hDex
  have hsph : ∀ j, j ≤ D → ∃ z, G.dist x z = j := fun j hj =>
    exists_dist_eq_of_indep hG hdr hbi (exists_dist_eq_of_le hG hab hj)
  obtain ⟨y, hy⟩ := hsph 1 (by omega)
  obtain ⟨z, hz⟩ := hsph 2 hD2
  have hxy : G.Adj x y := SimpleGraph.dist_eq_one_iff_adj.1 hy
  have hb1 : bval G x 1 ≠ 0 := bval_ne_zero_of_dist hG (hdr x) (j := 1) hz
  have hb0 : bval G x 0 ≠ 0 := bval_ne_zero_of_dist hG (hdr x) (j := 0) hy
  rw [bval_zero (hdr x), hk x] at hb0
  have hsum := cval_add_aval_add_bval (hdr x) hy
  rw [cval_one hG (hdr x) hy, hk y] at hsum
  refine ⟨⟨y, hxy⟩, by exact_mod_cast hb0, by exact_mod_cast hb1, ?_,
    card_eigFinset_of_regular hG hdr hk (by omega) hDall ⟨a, b, hab⟩⟩
  rw [← hsum]
  push_cast
  ring

/-- **Lemma 14.2**, first part of the proof (Lecture 15): for a thin irreducible
`T(x)`-module `W` of endpoint `1` of a distance-regular graph with `D ≥ 2`, the polynomial
`f_W` of Lemma 14.1 is `endpointOnePoly k a₁ b₁ a₀(W)`; in particular it is determined by
`a₀(W)` (the notes' claim on `σ₀, σ₁, σ₂`).  The proof uses `deg f_W ≤ 2`
(Lemma 14.1 (ii)), `E₀W = 0` (so `f_W(k) = 0`, Lemma 14.1 (iii)), and the moments
`∑_θ m(θ)θʲ = (Aʲ)ₓₓ` (`j ≤ 3`) instead of the orthogonality of `p₀, p₁, p₂`. -/
theorem thin_endpoint1_poly (hG : G.Connected) (hdr : IsDistanceRegular G) {k : ℕ}
    (hk : IsRegular G k) {D : ℕ} (hD2 : 2 ≤ D) (hDall : ∀ a b : X, G.dist a b ≤ D)
    (hDex : ∃ a b : X, G.dist a b = D) {x : X} {W : Submodule ℂ (X → ℂ)} {d : ℕ}
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W 1)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W 1 d)
    {f : Polynomial ℂ} (hfD : f.natDegree ≤ D) (hf : IsBasicPoly G x W 1 f) :
    f = endpointOnePoly k (aval G x 1) (bval G x 1) (thinScalarA G x W 1 0) := by
  obtain ⟨⟨y, hxy⟩, hk0, hb0, hkb, hD⟩ := thin_endpoint1_aux hG hdr hk hD2 hDall hDex x
  have hbi := intersectionNumbersIndependent_of_regular hG hdr hk
  set A := adj (𝕜 := ℂ) G with hA
  have hAs : star A = A := star_adj G
  set S := eigFinset A with hS
  set a₀ := thinScalarA G x W 1 0 with ha₀
  have hreal : ∀ θ ∈ S, ((θ.re : ℝ) : ℂ) = θ := fun θ hθ => by
    obtain ⟨t, rfl⟩ := eigenvalue_of_real hAs hθ
    rw [Complex.ofReal_re]
  have hmf : ∀ θ ∈ S, ((thinMeasure G x W 1 θ.re : ℝ) : ℂ)
      = f.eval θ * (graphMeasure G x θ.re : ℂ) := fun θ hθ => by
    rw [hf θ.re, hreal θ hθ, mul_comm]
  -- `E_k = J/|X|` and `E_k W = 0`
  have hkx : (bval G x 0 : ℂ) = k := by rw [bval_zero (hdr x), hk x]
  have hEk : spectralProj A (k : ℂ) = (1 / (Fintype.card X : ℂ)) • (allOnes : Matrix X X ℂ) := by
    rw [← hkx]
    exact (smul_allOnes_eq_spectralProj hG hdr hbi x hDall).symm
  have hkmem : (k : ℂ) ∈ S := valency_mem_eigFinset hG hdr hk hDall x
  have hEW : matImage (spectralProj A (k : ℂ)) W = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨w, hw, rfl⟩
    have hmem : spectralProj A (k : ℂ) *ᵥ w ∈ W := spectralProj_mulVec_mem hstable _ hw
    have h0 : subconst (𝕜 := ℂ) G x 0 *ᵥ (spectralProj A (k : ℂ) *ᵥ w) = 0 := by
      have h3 : subconst (𝕜 := ℂ) G x 0 *ᵥ (spectralProj A (k : ℂ) *ᵥ w)
          ∈ subconstImage (𝕜 := ℂ) G x 0 W := ⟨_, hmem, rfl⟩
      rw [hend.2 0 (by norm_num), Submodule.mem_bot] at h3
      exact h3
    have hx0 := congrFun h0 x
    rw [subconst, Matrix.mulVec_diagonal, if_pos SimpleGraph.dist_self, one_mul,
      Pi.zero_apply] at hx0
    have hc : ∀ u, (spectralProj A (k : ℂ) *ᵥ w) u
        = (1 / (Fintype.card X : ℂ)) * ∑ v, w v := by
      intro u
      rw [hEk]
      simp [Matrix.mulVec, dotProduct, allOnes, Finset.mul_sum]
    show spectralProj A (k : ℂ) *ᵥ w = 0
    funext u
    rw [hc u, Pi.zero_apply]
    rw [hc x] at hx0
    exact hx0
  -- `f(k) = 0` and `deg f ≤ 2`
  have hfk : f.eval (k : ℂ) = 0 := by
    have h := basic_data_iii hG hdr hk hstable hthin hend hf hkmem hEW
    rwa [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def] at h
  have hdeg : f.natDegree ≤ 2 :=
    basic_data_ii_natDegree hG hdr hk hD hstable hthin hend hfD hf
  set c0 := f.coeff 0
  set c1 := f.coeff 1
  set c2 := f.coeff 2
  have hfe : ∀ θ, f.eval θ = c2 * θ ^ 2 + c1 * θ + c0 := by
    intro θ
    rw [Polynomial.eval_eq_sum_range' (n := 3) (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
    ring
  -- the moments of `m`
  have M0 : ∑ θ ∈ S, θ ^ 0 * (graphMeasure G x θ.re : ℂ) = 1 := by
    rw [sum_pow_mul_graphMeasure, pow_zero, Matrix.one_apply_eq]
  have M1 : ∑ θ ∈ S, θ ^ 1 * (graphMeasure G x θ.re : ℂ) = 0 := by
    rw [sum_pow_mul_graphMeasure, pow_one, adj_apply, if_neg (G.loopless.irrefl x)]
  have M2 : ∑ θ ∈ S, θ ^ 2 * (graphMeasure G x θ.re : ℂ) = k := by
    rw [sum_pow_mul_graphMeasure, adj_pow_succ_self hG (hdr x) hxy 1, pow_one, adj_apply,
      if_pos hxy.symm, mul_one, hk x]
  have M3 : ∑ θ ∈ S, θ ^ 3 * (graphMeasure G x θ.re : ℂ) = k * aval G x 1 := by
    rw [sum_pow_mul_graphMeasure, adj_pow_succ_self hG (hdr x) hxy 2,
      adj_sq_apply_of_adj (hdr x) hxy, hk x]
  -- the moments of `m_W`
  have hW0 : ∑ θ ∈ S, ((thinMeasure G x W 1 θ.re : ℝ) : ℂ) = 1 := by
    have h := thin_orthogonality_measure_ib hstable hirr hthin hend hdiam
    have h' := congrArg (fun t : ℝ => (t : ℂ)) h
    simp only [Complex.ofReal_sum, Complex.ofReal_one] at h'
    exact h'
  have hW1 : ∑ θ ∈ S, θ * ((thinMeasure G x W 1 θ.re : ℝ) : ℂ) = a₀ := by
    have h := thin_orthogonality_measure hstable hirr hthin hend hdiam 1 0 (by omega)
      (by omega)
    rw [if_neg one_ne_zero] at h
    simp only [thinPoly, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_one, mul_one, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
    simp only [← hA, ← hS, ← ha₀] at h
    linear_combination h + a₀ * hW0
  -- the three equations
  have e0 : c2 * k + c0 = 1 := by
    rw [← hW0, Finset.sum_congr rfl hmf]
    simp only [hfe]
    have : ∑ θ ∈ S, (c2 * θ ^ 2 + c1 * θ + c0) * (graphMeasure G x θ.re : ℂ)
        = c2 * ∑ θ ∈ S, θ ^ 2 * (graphMeasure G x θ.re : ℂ)
          + c1 * ∑ θ ∈ S, θ ^ 1 * (graphMeasure G x θ.re : ℂ)
          + c0 * ∑ θ ∈ S, θ ^ 0 * (graphMeasure G x θ.re : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun θ _ => by ring
    rw [this, M0, M1, M2]
    ring
  have e1 : c2 * k * aval G x 1 + c1 * k = a₀ := by
    rw [← hW1, Finset.sum_congr rfl fun θ hθ => by rw [hmf θ hθ]]
    simp only [hfe]
    have : ∑ θ ∈ S, θ * ((c2 * θ ^ 2 + c1 * θ + c0) * (graphMeasure G x θ.re : ℂ))
        = c2 * ∑ θ ∈ S, θ ^ 3 * (graphMeasure G x θ.re : ℂ)
          + c1 * ∑ θ ∈ S, θ ^ 2 * (graphMeasure G x θ.re : ℂ)
          + c0 * ∑ θ ∈ S, θ ^ 1 * (graphMeasure G x θ.re : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun θ _ => by ring
    rw [this, M1, M2, M3]
    ring
  have e2 : c2 * k ^ 2 + c1 * k + c0 = 0 := by
    rw [← hfk, hfe]
  have hc2 : c2 = -(1 + a₀) / ((k : ℂ) * bval G x 1) := by
    rw [eq_div_iff (mul_ne_zero hk0 hb0)]
    linear_combination e2 - e0 - e1 - c2 * k * hkb
  have hc1 : c1 = (a₀ - c2 * k * aval G x 1) / k := by
    rw [eq_div_iff hk0]
    linear_combination e1
  have hc0 : c0 = 1 - c2 * k := by linear_combination e0
  apply Polynomial.funext
  intro t
  rw [hfe t, endpointOnePoly, ← hc2]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  rw [← hc1, ← hc0]

/-- **Lemma 14.2** (`thin-endpoint1`).  Let `Γ` be a distance-regular graph (connected,
`k`-regular, distance-regular at every vertex) of diameter `D ≥ 2`, and `W` a thin irreducible
`T(x)`-module with endpoint `1`, diameter `d` and `m_W = m f_W` (`f_W` of degree `≤ D`,
Lemma 14.1).  Then exactly one of:

* case (iii): `a₀(W) = -1`, `f_W = (k - λ)/k` and `d = D - 1`;
* `a₀(W) ≠ -1`: there is a real `β ≠ -1` with `(1 + a₀(W))(1 + β) = -b₁` (equation
  (`a0W`), i.e. `a₀(W) = -b₁/(β+1) - 1`) and `f_W = (λ - k)(λ - β)/(k(β+1))`; moreover
  either `β + 1 > 0` and `β ≥ θ` for every eigenvalue `θ ≠ k` (so `β ≥ θ₁`), or `β + 1 < 0`
  and `β ≤ θ` for every eigenvalue (so `β ≤ θ_D`); and `d = D - 2` if `β` is an eigenvalue
  other than `k` (then `β = θ₁` or `β = θ_D`: cases (i), (ii)), `d = D - 1` otherwise
  (case (iv), `β ∈ (-∞, θ_D) ∪ (θ₁, ∞)`; `β = k` is allowed by the notes' statement).

The eigenvalues are not indexed: "`β ≥ θ₁`" is stated as "`β ≥ θ` for all eigenvalues
`θ ≠ k`".  The last claim of the lemma is `thin_endpoint1_isModuleIso`. -/
theorem thin_endpoint1 (hG : G.Connected) (hdr : IsDistanceRegular G) {k : ℕ}
    (hk : IsRegular G k) {D : ℕ} (hD2 : 2 ≤ D) (hDall : ∀ a b : X, G.dist a b ≤ D)
    (hDex : ∃ a b : X, G.dist a b = D) {x : X} {W : Submodule ℂ (X → ℂ)} {d : ℕ}
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W 1)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W 1 d)
    {f : Polynomial ℂ} (hfD : f.natDegree ≤ D) (hf : IsBasicPoly G x W 1 f) :
    (thinScalarA G x W 1 0 = -1 →
      f = Polynomial.C (1 / (k : ℂ)) * (Polynomial.C (k : ℂ) - Polynomial.X) ∧ d + 1 = D) ∧
    (thinScalarA G x W 1 0 ≠ -1 → ∃ β : ℝ, β + 1 ≠ 0 ∧
      (1 + thinScalarA G x W 1 0) * (1 + β) = -(bval G x 1 : ℂ) ∧
      f = Polynomial.C (1 / ((k : ℂ) * (β + 1)))
        * ((Polynomial.X - Polynomial.C (k : ℂ)) * (Polynomial.X - Polynomial.C (β : ℂ))) ∧
      ((0 < β + 1 ∧ ∀ θ ∈ eigFinset (adj (𝕜 := ℂ) G), θ ≠ k → θ.re ≤ β) ∨
        (β + 1 < 0 ∧ ∀ θ ∈ eigFinset (adj (𝕜 := ℂ) G), β ≤ θ.re)) ∧
      (((β : ℂ) ∈ eigFinset (adj (𝕜 := ℂ) G) ∧ (β : ℂ) ≠ k) → d + 2 = D) ∧
      (¬ ((β : ℂ) ∈ eigFinset (adj (𝕜 := ℂ) G) ∧ (β : ℂ) ≠ k) → d + 1 = D)) := by
  obtain ⟨-, hk0, hb0, hkb, hD⟩ := thin_endpoint1_aux hG hdr hk hD2 hDall hDex x
  have hfeq := thin_endpoint1_poly hG hdr hk hD2 hDall hDex hstable hirr hthin hend hdiam hfD hf
  set S := eigFinset (adj (𝕜 := ℂ) G) with hS
  set a₀ := thinScalarA G x W 1 0 with ha₀
  set a₁ := aval G x 1
  set b₁ := bval G x 1
  have hreal : ∀ θ ∈ S, ((θ.re : ℝ) : ℂ) = θ := fun θ hθ => by
    obtain ⟨t, rfl⟩ := eigenvalue_of_real (star_adj G) hθ
    rw [Complex.ofReal_re]
  have hkr : (0 : ℝ) < k := by
    have : (k : ℂ) ≠ 0 := hk0
    exact_mod_cast Nat.pos_of_ne_zero (by exact_mod_cast this)
  -- the measure `m` is positive on the spectrum, so `f_W(θ) ≠ 0 ↔ m_W(θ) ≠ 0`
  have hsupp : ((S.filter fun θ => thinMeasure G x W 1 θ.re ≠ 0))
      = S.filter fun θ => f.eval θ ≠ 0 := by
    refine Finset.filter_congr fun θ hθ => ?_
    have h1 := hf θ.re
    rw [hreal θ hθ] at h1
    have hm0 : (graphMeasure G x θ.re : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (graphMeasure_pos hG hdr hk x hθ).ne'
    have hiff : thinMeasure G x W 1 θ.re ≠ 0 ↔ ((thinMeasure G x W 1 θ.re : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.symm
    rw [hiff, h1]
    constructor
    · intro h h0
      exact h (by rw [h0, mul_zero])
    · intro h h0
      exact h ((mul_eq_zero.1 h0).resolve_left hm0)
  have hcard := card_support_thinMeasure hstable hirr hthin hend hdiam
  rw [hsupp] at hcard
  have hkmem : (k : ℂ) ∈ S := valency_mem_eigFinset hG hdr hk hDall x
  refine ⟨fun h => ?_, fun h => ?_⟩
  · -- case (iii)
    have hfi : f = Polynomial.C (1 / (k : ℂ)) * (Polynomial.C (k : ℂ) - Polynomial.X) := by
      rw [hfeq]
      apply Polynomial.funext
      intro t
      simp only [endpointOnePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, h]
      field_simp
      ring
    refine ⟨hfi, ?_⟩
    have hfil : (S.filter fun θ => f.eval θ ≠ 0) = S.erase (k : ℂ) := by
      ext θ
      rw [Finset.mem_filter, Finset.mem_erase, hfi]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      constructor
      · rintro ⟨hθ, hne⟩
        refine ⟨fun h' => hne (by rw [h', sub_self, mul_zero]), hθ⟩
      · rintro ⟨hne, hθ⟩
        refine ⟨hθ, mul_ne_zero (one_div_ne_zero hk0) (sub_ne_zero.2 (Ne.symm hne))⟩
    rw [hfil, Finset.card_erase_of_mem hkmem, hD] at hcard
    omega
  · -- `a₀(W) ≠ -1`
    have h1a : (1 + a₀) ≠ 0 := fun h' => h (by linear_combination h')
    set c2 : ℂ := -(1 + a₀) / ((k : ℂ) * b₁) with hc2
    have hc2ne : c2 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1a) (mul_ne_zero hk0 hb0)
    have hrel : c2 * k * b₁ = -(1 + a₀) := by
      rw [hc2, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hk0 hb0)]
    -- `c2` is real (`f_W` has real coefficients)
    have hc2real : ((c2.re : ℝ) : ℂ) = c2 := by
      have hco := (basic_data_i hG hdr hk hD hthin hend).2 f hfD hf 2
      have : f.coeff 2 = c2 := by
        rw [hfeq, endpointOnePoly, hc2]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]
        norm_num
      rw [this] at hco
      exact Complex.ext (by simp) (by simp [hco])
    set γ : ℝ := c2.re with hγ
    have hγne : γ ≠ 0 := fun h0 => hc2ne (by rw [← hc2real, h0, Complex.ofReal_zero])
    set β : ℝ := 1 / (γ * k) - 1 with hβ
    have hβ1 : β + 1 = 1 / (γ * k) := by rw [hβ]; ring
    have hβ1ne : β + 1 ≠ 0 := by
      rw [hβ1]
      exact one_div_ne_zero (mul_ne_zero hγne hkr.ne')
    have hβc : (β : ℂ) + 1 = 1 / (c2 * k) := by
      rw [← hc2real]
      have := congrArg (fun t : ℝ => (t : ℂ)) hβ1
      push_cast at this
      exact this
    have hinv : 1 / ((k : ℂ) * ((β : ℂ) + 1)) = c2 := by
      rw [hβc]
      field_simp
    -- the factorization of `f_W`
    have hff : f = Polynomial.C (1 / ((k : ℂ) * (β + 1)))
        * ((Polynomial.X - Polynomial.C (k : ℂ)) * (Polynomial.X - Polynomial.C (β : ℂ))) := by
      have hc1' : (a₀ - c2 * k * a₁) / k = -1 / k - c2 * k + c2 := by
        rw [div_eq_iff hk0]
        have h3 : (-1 / (k : ℂ) - c2 * k + c2) * k = -1 - c2 * k * k + c2 * k := by
          rw [add_mul, sub_mul, div_mul_cancel₀ _ hk0]
        rw [h3]
        linear_combination hrel + c2 * k * hkb
      have hβv : (β : ℂ) = 1 / (c2 * k) - 1 := by linear_combination hβc
      rw [hfeq]
      apply Polynomial.funext
      intro t
      simp only [endpointOnePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub]
      rw [← hc2, hc1', hinv, hβv]
      field_simp
      ring
    -- equation (a0W)
    have ha0W : (1 + a₀) * (1 + β) = -(b₁ : ℂ) := by
      have hck : c2 * (k : ℂ) ≠ 0 := mul_ne_zero hc2ne hk0
      rw [show (1 : ℂ) + β = 1 / (c2 * k) by linear_combination hβc,
        show (1 : ℂ) + a₀ = -(b₁ * (c2 * k)) by linear_combination hrel,
        neg_mul, mul_one_div, mul_div_assoc, div_self hck, mul_one]
    -- `f_W(θ) ≥ 0` on the spectrum
    have hnonneg : ∀ θ ∈ S, 0 ≤ γ * (θ.re - k) * (θ.re - β) := by
      intro θ hθ
      have h1 := hf θ.re
      rw [hff] at h1
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X] at h1
      rw [hinv, ← hc2real] at h1
      have h2 : thinMeasure G x W 1 θ.re
          = graphMeasure G x θ.re * (γ * ((θ.re - k) * (θ.re - β))) := by
        apply Complex.ofReal_injective
        rw [h1]
        push_cast
        ring
      have hm := graphMeasure_pos hG hdr hk x hθ
      have hW := thinMeasure_nonneg (G := G) (x := x) (W := W) (r := 1) θ.re
      rw [h2] at hW
      have := (mul_nonneg_iff_of_pos_left hm).1 hW
      linarith [this]
    have hlt : ∀ θ ∈ S, θ ≠ k → θ.re - k < 0 := fun θ hθ hne =>
      sub_neg.2 (re_lt_of_mem_eigFinset hk hθ hne)
    have hsign : ∀ θ ∈ S, θ ≠ k → γ * (θ.re - β) ≤ 0 := by
      intro θ hθ hne
      by_contra hc
      push_neg at hc
      have := mul_neg_of_pos_of_neg hc (hlt θ hθ hne)
      have h3 := hnonneg θ hθ
      nlinarith
    refine ⟨β, hβ1ne, ha0W, hff, ?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hγne with hneg | hpos
      · right
        refine ⟨?_, fun θ hθ => ?_⟩
        · rw [hβ1]
          exact one_div_neg.2 (mul_neg_of_neg_of_pos hneg hkr)
        · by_cases hθk : θ = k
          · rw [hθk, Complex.natCast_re]
            have : β < 0 := by
              have : 1 / (γ * k) < 0 := one_div_neg.2 (mul_neg_of_neg_of_pos hneg hkr)
              linarith
            linarith
          · have := hsign θ hθ hθk
            nlinarith
      · left
        refine ⟨?_, fun θ hθ hθk => ?_⟩
        · rw [hβ1]
          exact one_div_pos.2 (mul_pos hpos hkr)
        · have := hsign θ hθ hθk
          nlinarith
    · rintro ⟨hβS, hβk⟩
      have hfil : (S.filter fun θ => f.eval θ ≠ 0) = (S.erase (k : ℂ)).erase (β : ℂ) := by
        ext θ
        rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_erase, hff]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
          Polynomial.eval_X, ne_eq, mul_eq_zero, not_or, sub_eq_zero]
        have hc : ¬ (1 / ((k : ℂ) * (β + 1)) = 0) := by
          rw [hinv]; exact hc2ne
        constructor
        · rintro ⟨hθ, -, hθk, hθβ⟩
          exact ⟨hθβ, hθk, hθ⟩
        · rintro ⟨hθβ, hθk, hθ⟩
          exact ⟨hθ, hc, hθk, hθβ⟩
      rw [hfil, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hβk, hβS⟩),
        Finset.card_erase_of_mem hkmem, hD] at hcard
      omega
    · intro hnot
      have hfil : (S.filter fun θ => f.eval θ ≠ 0) = S.erase (k : ℂ) := by
        ext θ
        rw [Finset.mem_filter, Finset.mem_erase, hff]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
          Polynomial.eval_X, ne_eq, mul_eq_zero, not_or, sub_eq_zero]
        have hc : ¬ (1 / ((k : ℂ) * (β + 1)) = 0) := by
          rw [hinv]; exact hc2ne
        constructor
        · rintro ⟨hθ, -, hθk, -⟩
          exact ⟨hθk, hθ⟩
        · rintro ⟨hθk, hθ⟩
          refine ⟨hθ, hc, hθk, fun hθβ => hnot ⟨hθβ ▸ hθ, hθβ ▸ hθk⟩⟩
      rw [hfil, Finset.card_erase_of_mem hkmem, hD] at hcard
      omega

/-- **Lemma 14.2** (`thin-endpoint1`), last claim: the isomorphism class of a thin
irreducible `T(x)`-module of endpoint `1` is determined by `a₀(W)` (via
`a₀(W) → β → f_W → m_W`, and Corollary 10.1, `isomorphic_iff`). -/
theorem thin_endpoint1_isModuleIso (hG : G.Connected) (hdr : IsDistanceRegular G) {k : ℕ}
    (hk : IsRegular G k) {D : ℕ} (hD2 : 2 ≤ D) (hDall : ∀ a b : X, G.dist a b ≤ D)
    (hDex : ∃ a b : X, G.dist a b = D) {x : X} {W W' : Submodule ℂ (X → ℂ)} {d d' : ℕ}
    (hstable : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hirr : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W)
    (hthin : ThinModule (𝕜 := ℂ) G x W) (hend : IsEndpoint (𝕜 := ℂ) G x W 1)
    (hdiam : IsDiameter (𝕜 := ℂ) G x W 1 d)
    (hstable' : IsStable (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W')
    (hirr' : IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W')
    (hthin' : ThinModule (𝕜 := ℂ) G x W') (hend' : IsEndpoint (𝕜 := ℂ) G x W' 1)
    (hdiam' : IsDiameter (𝕜 := ℂ) G x W' 1 d')
    (ha : thinScalarA G x W 1 0 = thinScalarA G x W' 1 0) :
    IsModuleIso (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W W' := by
  obtain ⟨-, -, -, -, hD⟩ := thin_endpoint1_aux hG hdr hk hD2 hDall hDex x
  obtain ⟨f, ⟨hfD, hf⟩, -⟩ := (basic_data_i hG hdr hk hD hthin hend).1
  obtain ⟨f', ⟨hfD', hf'⟩, -⟩ := (basic_data_i hG hdr hk hD hthin' hend').1
  have h1 := thin_endpoint1_poly hG hdr hk hD2 hDall hDex hstable hirr hthin hend hdiam hfD hf
  have h2 := thin_endpoint1_poly hG hdr hk hD2 hDall hDex hstable' hirr' hthin' hend' hdiam'
    hfD' hf'
  have hff : f = f' := by rw [h1, h2, ha]
  have hm : thinMeasure G x W 1 = thinMeasure G x W' 1 := by
    funext t
    apply Complex.ofReal_injective
    rw [hf t, hf' t, hff]
  exact ((isomorphic_iff hstable hirr hthin hend hdiam hstable' hirr' hthin' hend'
    hdiam').1.2 ⟨rfl, hm⟩)

end Terwilliger
