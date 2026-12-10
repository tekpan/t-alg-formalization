/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.DimFive
import Terwilliger.Injection38

/-!
# Lectures 39 and 40 with the `Q`-polynomial hypothesis

Lemma 39.3, Lemma 39.4 and Theorem 40.1, restated under the standing hypotheses of
lectures 38–40: `Γ` is `Q`-polynomial (`QPolyData`), thin with respect to every vertex, and
`D ≥ 5`.  They are still open in the library; each docstring says where the proof stops.

What is now available for them: Lemma 33.4 (`QPolyData.e1star_te1star_span`,
`e1star_te1star_entry_symm`), Theorem 35.1 (ii) (`QPolyData.finrank_e1TE1_le_five`), Lemma
38.1 (i) and (ii) (`QPolyData.e11_to_e22_injective`, `QPolyData.exists_far_neighbour`) and
Lemma 31.1 (`existsUnique_raising_inverse`).
-/

set_option linter.unusedSectionVars false

open scoped Classical
open Matrix
open scoped Pointwise

noncomputable section

namespace Terwilliger

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} {x : X} {D : ℕ}

namespace QPolyData

variable {Y : DRGData G x D} (Q : QPolyData Y)

/-- `A⁺ = R⁻¹E*₂A₂E*₁ - ΨE*₁` (Lemma 39.3 (i)). -/
def aplus (Rinv : Matrix X X ℂ) (Ψ : ℂ) : Matrix X X ℂ :=
  Rinv * subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 2 * subconst (𝕜 := ℂ) G x 1
    - Ψ • subconst (𝕜 := ℂ) G x 1

/-- `A⁻ = ÃA⁺ - (a₂/c₂ - Ψ)E*₁ + Ψ(J̃ - Ã - E*₁)` (Lemma 39.3 (ii)). -/
def aminus (Y : DRGData G x D) (Rinv : Matrix X X ℂ) (Ψ : ℂ) : Matrix X X ℂ :=
  Y.tildeA * aplus (G := G) (x := x) Rinv Ψ
    - (((aval G x 2 : ℂ) / (cval G x 2 : ℂ)) - Ψ) • subconst (𝕜 := ℂ) G x 1
    + Ψ • (Y.tildeJ - Y.tildeA - subconst (𝕜 := ℂ) G x 1)

include Q in
/-- **Lemma 39.3** (`aplus-aminus`).  With `R⁻¹` the partial inverse of Lemma 31.1 (it kills
`ker L` and inverts `R` on `RLV`; `existsUnique_raising_inverse`), there is a constant `Ψ`
(the notes' `Ψ(x,y)`, shown in Lemma 39.2 not to depend on the edge `xy`) such that `A⁺` and
`A⁻` have zero diagonal and are generalized adjacency matrices of the first subconstituent.
The zero diagonal pins `Ψ` down.

Restated from the earlier `DRGData.aplus_aminus_generalized`, which took thinness only at `x`,
no `Q`-polynomial structure, a free `Ψ`, and an `R⁻¹` with `R⁻¹R = 1 - E*_D`; that identity is
not the notes' `R⁻¹`, and it cannot hold when `R` fails to be injective on `E*_{D-1}V`.

NOT PROVED.  The mathematics is complete in the notes once Lemma 38.1 (ii) is known, and that
is now `exists_far_neighbour`.  What is missing is the formal `δ⁺` calculus of lectures 38–39:
that `R⁻¹δ₂₂ ∈ E*₁V` is a preimage of `δ₂₂ = E*₂A₂E*₁ŷ` under `R` (thin modules of endpoint
`≤ 1`), Lemma 38.2 (i)–(v) (`Ψ(x,y) = Ψ(y,x)` via `e11_to_e22_injective`), Lemma 39.1
(`δ⁻₁₁`), and Lemma 39.2 (constancy of `Ψ(x,·)`: the case `∂(y,z) = 2` from
`e1star_te1star_entry_symm`, the case `y ∼ z` through `exists_far_neighbour`). -/
theorem aplus_aminus_generalized
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    (hD5 : 5 ≤ D) (Rinv : Matrix X X ℂ)
    (hRinv₁ : ∀ v : X → ℂ, lowering (𝕜 := ℂ) G x D *ᵥ v = 0 → Rinv *ᵥ v = 0)
    (hRinv₂ : ∀ v : X → ℂ, Rinv *ᵥ (raising (𝕜 := ℂ) G x D *ᵥ (lowering (𝕜 := ℂ) G x D *ᵥ v))
      = lowering (𝕜 := ℂ) G x D *ᵥ v) :
    ∃ Ψ : ℂ,
      (∀ u, aplus (G := G) (x := x) Rinv Ψ u u = 0) ∧
      DRGData.IsGeneralizedAdjacencyFirstSubconst Y (aplus (G := G) (x := x) Rinv Ψ) ∧
      (∀ u, aminus Y Rinv Ψ u u = 0) ∧
      DRGData.IsGeneralizedAdjacencyFirstSubconst Y (aminus Y Rinv Ψ) := by
  sorry

include Q in
/-- **Lemma 39.4** (`tyx-equals-txy`).  If `∂(x,y) = 1` then `T(y)x̂ = T(x)ŷ`.

Restated from `DRGData.tyx_eq_txy` by adding the `Q`-polynomial hypothesis, which the notes
assume throughout lecture 39.

NOT PROVED.  The notes' proof writes `T(x)ŷ = Mx̂ + M·E*₁T(x)E*₁ŷ` (thinness) and then uses
the "Fact" `E*₁T(x)E*₁ = Span(J̃, E*₁, Ã, A⁺, A⁻)`, which the notes state without proof (only
`dim E*₁T(x)E*₁ ≤ 5`, `finrank_e1TE1_le_five`, is proved there and here).  The Fact is a real
gap: it says that `A⁺` and `A⁻` (together with `J̃, E*₁, Ã`) separate the at most four
eigenvalues of `Ã` on `E*₁V ∩ 𝟙^⊥`, and neither the notes nor the library give a reason. -/
theorem tyx_eq_txy {y : X} (hy : G.Adj x y)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    (hD5 : 5 ≤ D) :
    cyclicModule G y (Pi.single x 1) = cyclicModule G x (Pi.single y 1) := by
  sorry

include Q in
/-- **Theorem 40.1** (`zi`).  For `2 ≤ i ≤ D`, the number
`zᵢ = #{w | w ∼ x, w ∼ y, ∂(z,w) = i-1}` does not depend on `x, y, z` subject to
`∂(x,y) = 1`, `∂(y,z) = i-1`, `∂(x,z) = i`.

Restated from `DRGData.zi_independent` by adding the `Q`-polynomial hypothesis.

NOT PROVED.  `DRGData.ziDelta_apply` identifies `zᵢ(x,y,z)` with the `(z,x)`-entry of
`Δ = E*_{i-1}(y)A_{i-1}E*₁(y)AE*₁(y)`, and `zi_independent_of_triangleFree` covers the
triangle-free case.  The notes then read this entry off `T(y)x̂ = T(x)ŷ` (Lemma 39.4, open, see
above) and the constants of lecture 39, and Lemma 40.2's nonsingularity claim is marked "not
completed" in the notes. -/
theorem zi_independent
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    (hD5 : 5 ≤ D)
    (i : ℕ) (hi : 2 ≤ i) (hiD : i ≤ D) (x' y' z' x'' y'' z'' : X)
    (hx'y' : G.Adj x' y') (hy'z' : G.dist y' z' = i - 1) (hx'z' : G.dist x' z' = i)
    (hx''y'' : G.Adj x'' y'') (hy''z'' : G.dist y'' z'' = i - 1) (hx''z'' : G.dist x'' z'' = i) :
    (Finset.univ.filter fun w => G.Adj x' w ∧ G.Adj y' w ∧ G.dist z' w = i - 1).card =
      (Finset.univ.filter fun w => G.Adj x'' w ∧ G.Adj y'' w ∧ G.dist z'' w = i - 1).card := by
  sorry

end QPolyData

end Terwilliger
