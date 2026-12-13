/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.DimFive
import Terwilliger.Injection38
import Terwilliger.Notes.TwoVertex38
import Terwilliger.Notes.Lecture40

/-!
# Lectures 39 and 40 with the `Q`-polynomial hypothesis

Lemma 39.3, Lemma 39.4 and Theorem 40.1, stated under the standing hypotheses of
lectures 38–40: `Γ` is `Q`-polynomial (`QPolyData`), thin with respect to every vertex, and
`D ≥ 5`.  All three are proved; the proofs are in `Terwilliger/Notes/TwoVertex38.lean`
(Lemmas 38.2–39.3), `Terwilliger/Notes/Fact39.lean` (the Fact and Lemma 39.4) and
`Terwilliger/Notes/Lecture40.lean` (Lemmas 40.2, 40.3 and Theorem 40.1).

Lemma 39.3 is restated: the notes' version (and the earlier Lean version) asks for nonzero
matrices in `adjoin{Ã, J̃}`, which fails whenever `a₁ = 0` (`DRGData.lemma39_3_old_false`); here
`A⁺, A⁻` are shown to lie in `E*₁T(x)E*₁` with the support of a generalized adjacency matrix of
`Γ(x)` (`DRGData.IsGenAdjFirstSubconst'`).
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
(the notes' `Ψ(x,y)`, shown in Lemma 39.2 not to depend on the edge `xy`,
`QPolyData.psiXY_eq_psiXY`) such that `A⁺` and `A⁻` have zero diagonal and are generalized
adjacency matrices of the first subconstituent.  The zero diagonal pins `Ψ` down.

Restated with the corrected relativization `DRGData.IsGenAdjFirstSubconst'` of Definition 37.1
(support in `S₁(x) × S₁(x)` on the diagonal and the edges, membership in
`E*₁T(x)E*₁ = Span(E*₁, J̃, Ã, Ã², …)`, no `B ≠ O`).  The earlier conclusion
`DRGData.IsGeneralizedAdjacencyFirstSubconst` asked for `B ≠ O` and `B ∈ Algebra.adjoin ℂ {Ã, J̃}`
(whose unit is `I`, not `E*₁`); it is false when `a₁ = 0`, e.g. for the `5`-cube
(`DRGData.lemma39_3_old_false`).  The proof is `QPolyData.aplusMat_aminusMat_generalized`
(`Terwilliger/Notes/TwoVertex38.lean`), after identifying `Rinv` with `raisingInv` by the
uniqueness in Lemma 31.1 (`eq_raisingInv`). -/
theorem aplus_aminus_generalized
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    (hD5 : 5 ≤ D) (Rinv : Matrix X X ℂ)
    (hRinv₁ : ∀ v : X → ℂ, lowering (𝕜 := ℂ) G x D *ᵥ v = 0 → Rinv *ᵥ v = 0)
    (hRinv₂ : ∀ v : X → ℂ, Rinv *ᵥ (raising (𝕜 := ℂ) G x D *ᵥ (lowering (𝕜 := ℂ) G x D *ᵥ v))
      = lowering (𝕜 := ℂ) G x D *ᵥ v) :
    ∃ Ψ : ℂ,
      (∀ u, aplus (G := G) (x := x) Rinv Ψ u u = 0) ∧
      Y.IsGenAdjFirstSubconst' (aplus (G := G) (x := x) Rinv Ψ) ∧
      (∀ u, aminus Y Rinv Ψ u u = 0) ∧
      Y.IsGenAdjFirstSubconst' (aminus Y Rinv Ψ) := by
  obtain rfl := eq_raisingInv hRinv₁ hRinv₂
  exact Q.aplusMat_aminusMat_generalized hD5 hthin

include Q in
/-- **Lemma 39.4** (`tyx-equals-txy`).  If `∂(x,y) = 1` then `T(y)x̂ = T(x)ŷ`.

Restated from `DRGData.tyx_eq_txy` by adding the `Q`-polynomial hypothesis, which the notes
assume throughout lecture 39.

The proof is `QPolyData.cyclicModule_single_eq` (`Terwilliger/Notes/Fact39.lean`), which follows
the notes: `E*₁T(x)ŷ = E*₁T(x)E*₁ŷ` by thinness, and every element of `E*₁T(x)E*₁` is a
combination of `J̃, E*₁, Ã, A⁺, A⁻` (the "Fact", `QPolyData.e1TE1_eq_span_aplus_aminus`), whose
actions on `ŷ` are computed from `T(y)x̂`.  The notes state the Fact without proof; it is proved
there from the Theorem 16.1 relation for `A⁺` on the eigenvectors of `Ã` and an interpolation
argument (`exists_fact_interp`). -/
theorem tyx_eq_txy {y : X} (hy : G.Adj x y)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    (hD5 : 5 ≤ D) :
    cyclicModule G y (Pi.single x 1) = cyclicModule G x (Pi.single y 1) :=
  Q.cyclicModule_single_eq hD5 hthin hy

include Q in
/-- **Theorem 40.1** (`zi`).  For `2 ≤ i ≤ D`, the number
`zᵢ = #{w | w ∼ x, w ∼ y, ∂(z,w) = i-1}` does not depend on `x, y, z` subject to
`∂(x,y) = 1`, `∂(y,z) = i-1`, `∂(x,z) = i`.

Restated from `DRGData.zi_independent` by adding the `Q`-polynomial hypothesis.  The hypothesis
`i ≤ D` is not used.

The proof is `QPolyData.ziCount_independent` (`Terwilliger/Notes/Lecture40.lean`).  It does not
go through Lemma 40.2 (ii) (base-vertex independence of the local eigenvalues `m̃_j`), on which
the notes' proof rests.  Independence of `z` is Lemma 40.3 (i) at base `y`
(`QPolyData.ziCount_eq_of_adj`, via `DRGData.ziDelta_apply`).  The sum of `zᵢ(x,y,z)` over `z`
is a diagonal entry of elements of `E*₁(y)T(y)E*₁(y)` and of `E*₁(x)T(x)E*₁(x)`, which are
constant on the first subconstituent by the Fact.  Connectivity and a triangle then make it
constant on edges (`exists_edge_const`); the triangle-free case is
`zi_independent_of_triangleFree`. -/
theorem zi_independent
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    (hD5 : 5 ≤ D)
    (i : ℕ) (hi : 2 ≤ i) (_hiD : i ≤ D) (x' y' z' x'' y'' z'' : X)
    (hx'y' : G.Adj x' y') (hy'z' : G.dist y' z' = i - 1) (hx'z' : G.dist x' z' = i)
    (hx''y'' : G.Adj x'' y'') (hy''z'' : G.dist y'' z'' = i - 1) (hx''z'' : G.dist x'' z'' = i) :
    (Finset.univ.filter fun w => G.Adj x' w ∧ G.Adj y' w ∧ G.dist z' w = i - 1).card =
      (Finset.univ.filter fun w => G.Adj x'' w ∧ G.Adj y'' w ∧ G.dist z'' w = i - 1).card :=
  Q.ziCount_independent hD5 hthin hi hx'y' hy'z' hx'z' hx''y'' hy''z'' hx''z''

end QPolyData

end Terwilliger
