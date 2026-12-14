/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.Notes.Ch05to08
import Terwilliger.QPolynomial

/-!
# Conjecture 36.1

**Conjecture 36.1** (`q-polynomial`) as a `Prop` (not proved).  It needs isomorphism of
`T`-modules (`IsModuleIso`, Definition 5.1, `Terwilliger/Notes/Ch05to08.lean`), which is why
it has a file of its own.  Conjectures 36.2 and 36.3 are in
`Terwilliger/Notes/Lectures33to37.lean`.
-/

set_option linter.unusedSectionVars false

open scoped Classical
open Matrix

noncomputable section

namespace Terwilliger

/-- **Conjecture 36.1** (`q-polynomial`), stated, not proved.

Let `Γ` be a thin distance-regular graph of diameter `D ≥ 3` (connected, distance-regular with
intersection numbers independent of the base vertex, every distance `≤ D` and some distance
`= D`, every irreducible `T(z)`-module thin), let `E₀, …, E_D` be its primitive idempotents
(`E₀ = |X|⁻¹J`) and let `E = E_j`, `j ≠ 0`.  Then (i) ⟺ (ii):

(i) for every vertex `x`: no irreducible `T(x)`-module `W` with endpoint `r > 2` has
`EW ≠ 0`; there is at most one irreducible `T(x)`-module with endpoint `2` and `EW ≠ 0`; there
are at most three irreducible `T(x)`-modules with endpoint `1` and `EW ≠ 0`;

(ii) `Γ` is `Q`-polynomial with respect to `E`: there is `Q`-polynomial data (`QPolyData`,
the library's encoding of the `Q`-polynomial property) whose `E₁` is `E`.

"At most one" and "at most three" are read up to isomorphism of `T(x)`-modules
(`IsModuleIso`): any two such modules of endpoint `2` are isomorphic, and among any four such
modules of endpoint `1` two are isomorphic.  (Counted literally, a module of multiplicity
`> 1` would give infinitely many submodules.) -/
def QPolynomialCharacterizationConjecture : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (G : SimpleGraph X) (D : ℕ),
    G.Connected → IsDistanceRegular G → IntersectionNumbersIndependent G →
    (∀ a b : X, G.dist a b ≤ D) → (∃ a b : X, G.dist a b = D) → 3 ≤ D →
    (∀ (z : X) (W : Submodule ℂ (X → ℂ)),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W) →
    ∀ (E : Fin (D + 1) → Matrix X X ℂ),
      (∀ i, E i * E i = E i) → (∀ i j, i ≠ j → E i * E j = 0) → ∑ i, E i = 1 →
      (∀ i, E i ≠ 0) → (∀ i, E i ∈ boseMesner (𝕜 := ℂ) G) →
      (Fintype.card X : ℂ) • E 0 = allOnes →
    ∀ j : Fin (D + 1), j ≠ 0 →
      ((∀ x : X,
          (∀ (W : Submodule ℂ (X → ℂ)) (r : ℕ),
            IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W →
            IsEndpoint (𝕜 := ℂ) G x W r → 2 < r → matImage (E j) W = ⊥) ∧
          (∀ W W' : Submodule ℂ (X → ℂ),
            IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W →
            IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W' →
            IsEndpoint (𝕜 := ℂ) G x W 2 → IsEndpoint (𝕜 := ℂ) G x W' 2 →
            matImage (E j) W ≠ ⊥ → matImage (E j) W' ≠ ⊥ →
            IsModuleIso (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W W') ∧
          (∀ U : Fin 4 → Submodule ℂ (X → ℂ),
            (∀ k, IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra (U k) ∧
              IsEndpoint (𝕜 := ℂ) G x (U k) 1 ∧ matImage (E j) (U k) ≠ ⊥) →
            ∃ k k', k ≠ k' ∧
              IsModuleIso (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra (U k) (U k'))) ↔
        ∃ (x : X) (Y : DRGData G x D) (Q : QPolyData Y), Q.E 1 = E j)

end Terwilliger
