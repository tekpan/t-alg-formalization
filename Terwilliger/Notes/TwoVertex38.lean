/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.Notes.Lectures31to32
import Terwilliger.Injection38
import Terwilliger.DimFive
import Terwilliger.FirstSubconstituent
import Terwilliger.CubicRelation

/-!
# Lectures 38–39: the two-vertex vectors `δ_{ij}`, `δ⁺`, `δ⁻₁₁` and the constant `Ψ`

Throughout, `x ∼ y`, `E*_{ij} = E*_i(x)E*_j(y)` (`subconstij`), `ŷ = Pi.single y 1`.

* `deltaij G x y i j` is `δ_{ij} = E*_{ij}δ` (`δ` the all-ones vector).
* `deltaPlus G x D y` is `R⁻¹E*₂A₂E*₁ŷ` (= `R⁻¹δ₂₂`, `deltaPlus_eq_raisingInv_mulVec`),
  `deltaPlusComp G x D y j` its component `δ⁺_{1j} = E*_{1j}δ⁺`, and
  `psiXY G x D y = δ⁺(y)` is `Ψ(x,y)` (**Definition 38.1**, `Psi`: `δ⁺₁₀ = Ψŷ`).
* The preimage lemma `Rδ⁺ = δ₂₂` (`QPolyData.raising_mulVec_deltaPlus`) and `δ⁺₁₂ = 0`
  (`QPolyData.deltaPlusComp_two_eq_zero`), so `δ⁺ = Ψŷ + δ⁺₁₁`
  (`QPolyData.deltaPlus_eq_psi_add`).
* **Lemma 38.2** (`map-e11star-to-e22star`) (i)–(v).
* **Lemma 39.1** (`delta-minus11`) (i), (ii) for `δ⁻₁₁` (`deltaMinus11`).
* **Lemma 39.2** (`psi`): `Ψ(u,v)` does not depend on the edge `uv`
  (`QPolyData.psiXY_eq_psiXY`).
* **Definition 37.1** relativized to the first subconstituent,
  `DRGData.IsGenAdjFirstSubconst'`, which is the notes' definition for the induced subgraph
  `Γ₁` (`QPolyData.isGenAdjFirstSubconst'_iff`); why the notes (since commit 8638e9c) allow
  `B = O` (`DRGData.lemma39_3_with_nonzero_false`); and **Lemma 39.3** (`aplus-aminus`)
  (`QPolyData.aplusMat_aminusMat_generalized`).

The base vertex of a `QPolyData` is the base vertex of its `DRGData`; to use a lemma at
`y` instead of `x` we move the data to `y` with `DRGData.rebase`/`QPolyData.rebase` (all
fields of these structures are global except the eccentricity bound, which follows from
`diamAll`).
-/

set_option linter.unusedSectionVars false

open scoped Classical
open Matrix

noncomputable section

namespace Terwilliger

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ## Moving the base vertex -/

namespace DRGData

variable {G : SimpleGraph X} {x : X} {D : ℕ}

/-- The same distance-regular data, based at the vertex `y` instead of `x`. -/
def rebase (Y : DRGData G x D) (y : X) : DRGData G y D where
  connected := Y.connected
  drg := Y.drg
  diam := fun z => Y.diamAll y z
  diamAll := Y.diamAll
  diamExact := Y.diamExact
  hD := Y.hD
  thetaStar := Y.thetaStar

end DRGData

namespace QPolyData

variable {G : SimpleGraph X} {x : X} {D : ℕ}

/-- The same `Q`-polynomial data, based at the vertex `y` instead of `x`. -/
def rebase {Y : DRGData G x D} (Q : QPolyData Y) (y : X) : QPolyData (Y.rebase y) where
  hbi := Q.hbi
  E := Q.E
  E_idem := Q.E_idem
  E_orth := Q.E_orth
  E_sum := Q.E_sum
  E_ne := Q.E_ne
  E_mem := Q.E_mem
  E_herm := Q.E_herm
  E_zero := Q.E_zero
  E_one := Q.E_one
  krein_band := Q.krein_band
  krein_ne := Q.krein_ne

end QPolyData

/-! ## Elementary helpers -/

namespace TwoVertex

variable {G : SimpleGraph X}

theorem mulVec_single_one_apply (M : Matrix X X ℂ) (u v : X) :
    (M *ᵥ (Pi.single v (1 : ℂ) : X → ℂ)) u = M u v := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem mulVec_apply' (M : Matrix X X ℂ) (v : X → ℂ) (u : X) :
    (M *ᵥ v) u = ∑ w, M u w * v w := rfl

theorem dist_le_of_adj (hG : G.Connected) {u w : X} (h : G.Adj u w) (a : X) :
    G.dist a u ≤ G.dist a w + 1 := by
  have h1 : G.dist w u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h.symm
  have h2 := hG.dist_triangle (u := a) (v := w) (w := u)
  omega

theorem eq_of_dist_eq_zero (hG : G.Connected) {u v : X} (h : G.dist u v = 0) : u = v :=
  (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h).resolve_right
    (fun h' => h' (hG.preconnected u v))

/-- Two neighbours of `x` are at distance at most `2`. -/
theorem dist_le_two_of_dist_one (hG : G.Connected) {x u v : X} (hu : G.dist x u = 1)
    (hv : G.dist x v = 1) : G.dist u v ≤ 2 := by
  have h1 := hG.dist_triangle (u := u) (v := x) (w := v)
  have h2 : G.dist u x = G.dist x u := SimpleGraph.dist_comm
  omega

/-- For `y ∼ x`, every vertex at distance `1` from `x` is at distance `0`, `1` or `2`
from `y`. -/
theorem dist_cases (hG : G.Connected) {x y u : X} (hy : G.dist x y = 1)
    (hu : G.dist x u = 1) : u = y ∨ G.dist y u = 1 ∨ G.dist y u = 2 := by
  have h := dist_le_two_of_dist_one hG hy hu
  rcases Nat.lt_or_ge (G.dist y u) 1 with h0 | h0
  · left; exact (eq_of_dist_eq_zero hG (by omega)).symm
  · right; omega

theorem adj_mulVec_single_apply (u y : X) :
    (adj (𝕜 := ℂ) G *ᵥ (Pi.single y (1 : ℂ) : X → ℂ)) u = if G.Adj u y then 1 else 0 := by
  rw [mulVec_single_one_apply, adj_apply]

theorem adj_iff_dist_eq_one {u y : X} : G.Adj u y ↔ G.dist y u = 1 := by
  rw [SimpleGraph.dist_comm, SimpleGraph.dist_eq_one_iff_adj]

end TwoVertex

open TwoVertex

/-! ## Definition 38.1: `δ_{ij}`, `δ⁺`, its components and `Ψ` -/

/-- **Definition 38.1** (`Psi`, the notation before it): `δ_{ij} = E*_{ij}δ`, the
characteristic vector of `{u : ∂(x,u) = i, ∂(y,u) = j}` (`subconstij_mulVec_allOnes`). -/
def deltaij (G : SimpleGraph X) (x y : X) (i j : ℕ) : X → ℂ :=
  fun u => if G.dist x u = i ∧ G.dist y u = j then 1 else 0

section Defs

variable (G : SimpleGraph X) (x : X)

/-- `δ⁺ = R⁻¹E*₂A₂E*₁ŷ` (before **Definition 38.1** (`Psi`); for `x ∼ y` it is `R⁻¹δ₂₂`,
`deltaPlus_eq_raisingInv_mulVec`).  Here `R⁻¹` is the unique matrix of Lemma 31.1,
`raisingInv`. -/
def deltaPlus (D : ℕ) (y : X) : X → ℂ :=
  (raisingInv G x D * subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 2
    * subconst (𝕜 := ℂ) G x 1) *ᵥ (Pi.single y (1 : ℂ) : X → ℂ)

/-- **Definition 38.1** (`Psi`): `Ψ(x,y)`, defined by `δ⁺₁₀ = Ψ(x,y)ŷ`, i.e. the value
of `δ⁺` at `y`. -/
def psiXY (D : ℕ) (y : X) : ℂ := deltaPlus G x D y y

/-- The component `δ⁺_{1j} = E*_{1j}δ⁺` (`deltaPlusComp_eq`). -/
def deltaPlusComp (D : ℕ) (y : X) (j : ℕ) : X → ℂ :=
  fun u => if G.dist x u = 1 ∧ G.dist y u = j then deltaPlus G x D y u else 0

/-- `δ⁻₁₁`, the `E*_{11}`-component of `Ãδ⁺₁₁` (**Lemma 39.1** (`delta-minus11`);
`deltaMinus11_eq_subconstij` shows it is `E*_{11}Ãδ⁺₁₁`). -/
def deltaMinus11 (D : ℕ) (y : X) : X → ℂ :=
  fun u => if G.dist x u = 1 ∧ G.dist y u = 1 then
    (adj (𝕜 := ℂ) G *ᵥ deltaPlusComp G x D y 1) u else 0

end Defs

section Basic

variable {G : SimpleGraph X} {x : X} {D : ℕ}

theorem subconstij_mulVec_allOnes (x y : X) (i j : ℕ) :
    subconstij G x y i j *ᵥ (fun _ => (1 : ℂ)) = deltaij G x y i j := by
  funext u
  rw [subconstij_mulVec_apply]
  unfold deltaij
  by_cases h1 : G.dist x u = i <;> by_cases h2 : G.dist y u = j <;> simp [h1, h2]

theorem deltaij_swap (x y : X) (i j : ℕ) : deltaij G y x j i = deltaij G x y i j := by
  funext u
  unfold deltaij
  by_cases h1 : G.dist x u = i <;> by_cases h2 : G.dist y u = j <;> simp [h1, h2]

theorem deltaPlusComp_eq (y : X) (j : ℕ) :
    deltaPlusComp G x D y j = subconstij G x y 1 j *ᵥ deltaPlus G x D y := by
  funext u
  rw [subconstij_mulVec_apply]
  unfold deltaPlusComp
  by_cases h1 : G.dist x u = 1 <;> by_cases h2 : G.dist y u = j <;> simp [h1, h2]

theorem subconstij_mulVec_deltaPlusComp (y : X) :
    subconstij G x y 1 1 *ᵥ deltaPlusComp G x D y 1 = deltaPlusComp G x D y 1 := by
  funext u
  rw [subconstij_mulVec_apply]
  unfold deltaPlusComp
  by_cases h1 : G.dist x u = 1 <;> by_cases h2 : G.dist y u = 1 <;> simp [h1, h2]

theorem subconstij_mulVec_deltaPlusComp_swap (y : X) :
    subconstij G x y 1 1 *ᵥ deltaPlusComp G y D x 1 = deltaPlusComp G y D x 1 := by
  funext u
  rw [subconstij_mulVec_apply]
  unfold deltaPlusComp
  by_cases h1 : G.dist x u = 1 <;> by_cases h2 : G.dist y u = 1 <;> simp [h1, h2]

theorem subconstij_comm (x y : X) (i j : ℕ) : subconstij G x y i j = subconstij G y x j i :=
  subconst_mul_subconst_comm x y i j

theorem raisingInv_mul_subconst_two (hD : ∀ y, G.dist x y ≤ D) :
    raisingInv G x D * subconst (𝕜 := ℂ) G x 2
      = subconst (𝕜 := ℂ) G x 1 * raisingInv G x D :=
  raisingInv_mul_subconst_succ hD 1

/-- `δ⁺ ∈ E*₁V`. -/
theorem subconst_one_mulVec_deltaPlus (hD : ∀ y, G.dist x y ≤ D) (y : X) :
    subconst (𝕜 := ℂ) G x 1 *ᵥ deltaPlus G x D y = deltaPlus G x D y := by
  unfold deltaPlus
  rw [Matrix.mulVec_mulVec, raisingInv_mul_subconst_two hD]
  simp only [← mul_assoc, subconst_mul_self]

theorem deltaPlus_apply_of_dist_ne_one (hD : ∀ y, G.dist x y ≤ D) (y : X) {u : X}
    (hu : G.dist x u ≠ 1) : deltaPlus G x D y u = 0 := by
  rw [← subconst_one_mulVec_deltaPlus hD y, DRGData.subconst_mulVec_apply, if_neg hu,
    zero_mul]

/-- The column of `R⁻¹E*₂A₂E*₁` at a vertex outside `Γ(x)` vanishes. -/
theorem deltaPlus_of_dist_ne_one {v : X} (hv : G.dist x v ≠ 1) : deltaPlus G x D v = 0 := by
  unfold deltaPlus
  rw [← Matrix.mulVec_mulVec, DRGData.subconst_mulVec_single, if_neg hv, zero_smul,
    Matrix.mulVec_zero]

/-- `E*₂A₂E*₁ŷ = δ₂₂`. -/
theorem subconst_two_distMatrix_two_single {y : X} (hy : G.Adj x y) :
    (subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 2 * subconst (𝕜 := ℂ) G x 1)
      *ᵥ (Pi.single y (1 : ℂ) : X → ℂ) = deltaij G x y 2 2 := by
  have hd : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hy
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, DRGData.subconst_mulVec_single,
    if_pos hd, one_smul]
  funext u
  rw [DRGData.subconst_mulVec_apply, mulVec_single_one_apply, distMatrix_apply]
  unfold deltaij
  have hc : G.dist u y = G.dist y u := SimpleGraph.dist_comm
  by_cases h1 : G.dist x u = 2 <;> by_cases h2 : G.dist y u = 2 <;> simp [h1, h2, hc]

/-- `δ⁺ = R⁻¹δ₂₂` for `x ∼ y` (the form in which lecture 38 introduces `δ⁺`). -/
theorem deltaPlus_eq_raisingInv_mulVec {y : X} (hy : G.Adj x y) :
    deltaPlus G x D y = raisingInv G x D *ᵥ deltaij G x y 2 2 := by
  rw [← subconst_two_distMatrix_two_single hy, Matrix.mulVec_mulVec]
  unfold deltaPlus
  simp only [mul_assoc]

/-- `Ãv` at `u`, for `v ∈ E*₁V`. -/
theorem tildeA_mulVec_apply {Y : DRGData G x D} {v : X → ℂ}
    (hv : ∀ w, G.dist x w ≠ 1 → v w = 0) (u : X) :
    (Y.tildeA *ᵥ v) u = (if G.dist x u = 1 then 1 else 0) * (adj (𝕜 := ℂ) G *ᵥ v) u := by
  have hE : subconst (𝕜 := ℂ) G x 1 *ᵥ v = v := by
    funext w
    rw [DRGData.subconst_mulVec_apply]
    by_cases h : G.dist x w = 1
    · simp [h]
    · simp [h, hv w h]
  rw [DRGData.tildeA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hE,
    DRGData.subconst_mulVec_apply]

end Basic

/-! ## Lemma 38.2 and Lemma 39.1 -/

namespace QPolyData

variable {G : SimpleGraph X} {x : X} {D : ℕ}
variable {Y : DRGData G x D} (Q : QPolyData Y)

include Q in
theorem distMatrix_mem_T (i : ℕ) :
    distMatrix (𝕜 := ℂ) G i ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
  boseMesner_le_subconstituentAlgebra (𝕜 := ℂ) G x
    (distMatrix_mem_boseMesner (x := x) Y.connected Y.drg Q.hbi i)

theorem adj_mem_T :
    adj (𝕜 := ℂ) G ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
  StarSubalgebra.mem_toSubalgebra.mpr (adj_mem_subconstituentAlgebra (𝕜 := ℂ) G x)

theorem subconst_mem_T (i : ℕ) :
    subconst (𝕜 := ℂ) G x i ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
  StarSubalgebra.mem_toSubalgebra.mpr (subconst_mem_subconstituentAlgebra (𝕜 := ℂ) G x i)

include Q in
theorem allOnes_mem_T :
    (allOnes : Matrix X X ℂ) ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra := by
  rw [← sum_distMatrix (𝕜 := ℂ) G D Y.diamAll]
  exact Subalgebra.sum_mem _ fun i _ => Q.distMatrix_mem_T i

include Q in
/-- **The preimage lemma** (used in the proof of Lemma 38.2 (i)): `Rδ⁺ = δ₂₂`, i.e.
`R R⁻¹E*₂A₂E*₁ŷ = E*₂A₂E*₁ŷ`.  It needs every irreducible `T(x)`-module to be thin
(`raising_mul_raisingInv_sandwich`).  It replaces the hypothesis
`R R⁻¹ = 1 - E*₀` of the earlier `aplus_apply_eq_zero_of_dist_eq_two`, which is too
strong. -/
theorem raising_mulVec_deltaPlus
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {y : X} (hy : G.Adj x y) :
    raising (𝕜 := ℂ) G x D *ᵥ deltaPlus G x D y = deltaij G x y 2 2 := by
  have h := raising_mul_raisingInv_sandwich (G := G) (x := x) (D := D) Y.diam hthin
    (i := 2) (k := 1) (by norm_num) (Q.distMatrix_mem_T 2)
  unfold deltaPlus
  rw [Matrix.mulVec_mulVec]
  have e : raising (𝕜 := ℂ) G x D * (raisingInv G x D * subconst (𝕜 := ℂ) G x 2
      * distMatrix (𝕜 := ℂ) G 2 * subconst (𝕜 := ℂ) G x 1)
      = raising (𝕜 := ℂ) G x D * raisingInv G x D * (subconst (𝕜 := ℂ) G x 2
        * distMatrix (𝕜 := ℂ) G 2 * subconst (𝕜 := ℂ) G x 1) := by
    simp only [mul_assoc]
  rw [e, h]
  exact subconst_two_distMatrix_two_single hy

include Q in
/-- `E*₂(x)Aδ⁺ = δ₂₂`. -/
theorem subconst_two_mulVec_adj_deltaPlus
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {y : X} (hy : G.Adj x y) :
    subconst (𝕜 := ℂ) G x 2 *ᵥ (adj (𝕜 := ℂ) G *ᵥ deltaPlus G x D y) = deltaij G x y 2 2 := by
  have h := raising_mulVec_eq (j := 1) Y.diam (subconst_one_mulVec_deltaPlus Y.diam y)
  exact h.symm.trans (Q.raising_mulVec_deltaPlus hthin hy)

include Q in
theorem adj_mulVec_deltaPlus_apply
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {y u : X} (hy : G.Adj x y) (hu : G.dist x u = 2) :
    (adj (𝕜 := ℂ) G *ᵥ deltaPlus G x D y) u = if G.dist y u = 2 then 1 else 0 := by
  have h := congrFun (Q.subconst_two_mulVec_adj_deltaPlus hthin hy) u
  rw [DRGData.subconst_mulVec_apply, if_pos hu, one_mul] at h
  rw [h]
  unfold deltaij
  simp [hu]

include Q in
/-- `δ⁺₁₂ = 0` (used in lecture 39, Lemma 39.3; the notes leave it implicit in
`R⁻¹E*₂A₂E*₁ŷ = δ⁺₁₀ + δ⁺₁₁`).  `δ⁺₁₂ ∈ E*₂(y)V` and `R(y)δ⁺₁₂ = E*₃(y)Aδ⁺₁₂ = 0`, and
`R(y)` is injective on `E*₂(y)V` when `2·2 < D` (Lemma 32.1 (iii), thinness at `y`). -/
theorem deltaPlusComp_two_eq_zero (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) : deltaPlusComp G x D y 2 = 0 := by
  have hd : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hy
  have hd' : G.dist y x = 1 := by rw [SimpleGraph.dist_comm]; exact hd
  set v := deltaPlusComp G x D y 2 with hvdef
  have hv : subconst (𝕜 := ℂ) G y 2 *ᵥ v = v := by
    funext u
    rw [DRGData.subconst_mulVec_apply, hvdef]
    unfold deltaPlusComp
    by_cases h1 : G.dist x u = 1 <;> by_cases h2 : G.dist y u = 2 <;> simp [h1, h2]
  have hAv : ∀ u, G.dist y u = 3 → (adj (𝕜 := ℂ) G *ᵥ v) u = 0 := by
    intro u hu
    have hterm : ∀ w, adj (𝕜 := ℂ) G u w * v w
        = adj (𝕜 := ℂ) G u w * deltaPlus G x D y w := by
      intro w
      by_cases hadj : G.Adj u w
      · have h1 := dist_le_of_adj Y.connected hadj y
        by_cases hxw : G.dist x w = 1
        · have h2 := Y.connected.dist_triangle (u := y) (v := x) (w := w)
          have h3 : G.dist y w = 2 := by omega
          simp [hvdef, deltaPlusComp, hxw, h3]
        · simp [hvdef, deltaPlusComp, hxw, deltaPlus_apply_of_dist_ne_one Y.diam y hxw]
      · simp [adj_apply, hadj]
    have hA : (adj (𝕜 := ℂ) G *ᵥ deltaPlus G x D y) u = 0 := by
      by_cases hxu : G.dist x u = 2
      · rw [Q.adj_mulVec_deltaPlus_apply (hthin x) hy hxu, if_neg (show ¬ G.dist y u = 2 by omega)]
      · rw [mulVec_apply']
        refine Finset.sum_eq_zero fun w _ => ?_
        by_cases hadj : G.Adj u w
        · by_cases hxw : G.dist x w = 1
          · exfalso
            have h1 := dist_le_of_adj Y.connected hadj x
            have h2 := Y.connected.dist_triangle (u := y) (v := x) (w := u)
            omega
          · rw [deltaPlus_apply_of_dist_ne_one Y.diam y hxw, mul_zero]
        · simp [adj_apply, hadj]
    rw [mulVec_apply', Finset.sum_congr rfl fun w _ => hterm w, ← mulVec_apply', hA]
  have hRv : raising (𝕜 := ℂ) G y D *ᵥ v = 0 := by
    rw [raising_mulVec_eq (fun z => Y.diamAll y z) hv]
    funext u
    rw [DRGData.subconst_mulVec_apply, Pi.zero_apply]
    by_cases h3 : G.dist y u = 2 + 1
    · rw [hAv u h3, mul_zero]
    · rw [if_neg h3, zero_mul]
  exact raising_injective_of_lt (G := G) (x := y) (D := D) Y.connected Y.drg Q.hbi
    (by omega) Y.diamAll Y.diamExact (hthin y) (i := 2) (by omega) hv hRv

include Q in
/-- `δ⁺ = Ψŷ + δ⁺₁₁` (lecture 38, after Lemma 38.1: `R⁻¹E*₂A₂E*₁ŷ = δ⁺₁₀ + δ⁺₁₁`). -/
theorem deltaPlus_eq_psi_add (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) :
    deltaPlus G x D y = psiXY G x D y • (Pi.single y (1 : ℂ) : X → ℂ)
      + deltaPlusComp G x D y 1 := by
  have hd : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hy
  have h12 := Q.deltaPlusComp_two_eq_zero h5 hthin hy
  funext u
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hxu : G.dist x u = 1
  · rcases dist_cases Y.connected hd hxu with rfl | h1 | h2
    · simp [psiXY, deltaPlusComp, Pi.single_apply]
    · have hne : u ≠ y := by rintro rfl; simp at h1
      simp [deltaPlusComp, hxu, h1, hne, Pi.single_apply]
    · have hne : u ≠ y := by rintro rfl; simp at h2
      have := congrFun h12 u
      simp only [deltaPlusComp, hxu, h2, and_self, if_true, Pi.zero_apply] at this
      simp [deltaPlusComp, hxu, h2, hne, this, Pi.single_apply]
  · have hne : u ≠ y := by rintro rfl; exact hxu hd
    simp [deltaPlusComp, hxu, hne, deltaPlus_apply_of_dist_ne_one Y.diam y hxu, Pi.single_apply]

include Q in
/-- `E*₂(x)Aδ⁺₁₁ = δ₂₂ - Ψδ₂₁`, entrywise (the computation behind Lemma 38.2 (i), (ii)). -/
theorem adj_mulVec_deltaPlusComp_apply_of_dist_two (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y u : X} (hy : G.Adj x y) (hu : G.dist x u = 2) :
    (adj (𝕜 := ℂ) G *ᵥ deltaPlusComp G x D y 1) u
      = (if G.dist y u = 2 then 1 else 0) - psiXY G x D y * (if G.dist y u = 1 then 1 else 0) := by
  have h := Q.adj_mulVec_deltaPlus_apply (hthin x) hy hu
  rw [Q.deltaPlus_eq_psi_add h5 hthin hy, Matrix.mulVec_add, Matrix.mulVec_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, adj_mulVec_single_apply] at h
  simp only [adj_iff_dist_eq_one] at h
  linear_combination h

include Q in
/-- **Lemma 38.2 (i)** (`map-e11star-to-e22star`): `E*₂₂Aδ⁺₁₁ = δ₂₂`.  (The notes write
`E*₂₂AE*₁₁δ⁺₁₁`; `E*₁₁δ⁺₁₁ = δ⁺₁₁`, `subconstij_mulVec_deltaPlusComp`.) -/
theorem subconstij_adj_deltaPlusComp_e22 (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) :
    subconstij G x y 2 2 *ᵥ (adj (𝕜 := ℂ) G *ᵥ deltaPlusComp G x D y 1)
      = deltaij G x y 2 2 := by
  funext u
  rw [subconstij_mulVec_apply]
  unfold deltaij
  by_cases h1 : G.dist x u = 2
  · rw [Q.adj_mulVec_deltaPlusComp_apply_of_dist_two h5 hthin hy h1]
    by_cases h2 : G.dist y u = 2 <;> simp [h1, h2]
  · simp [h1]

include Q in
/-- **Lemma 38.2 (ii)** (`map-e11star-to-e22star`): `E*₂₁Aδ⁺₁₁ = -Ψδ₂₁`. -/
theorem subconstij_adj_deltaPlusComp_e21 (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) :
    subconstij G x y 2 1 *ᵥ (adj (𝕜 := ℂ) G *ᵥ deltaPlusComp G x D y 1)
      = (-psiXY G x D y) • deltaij G x y 2 1 := by
  funext u
  rw [subconstij_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  unfold deltaij
  by_cases h1 : G.dist x u = 2
  · rw [Q.adj_mulVec_deltaPlusComp_apply_of_dist_two h5 hthin hy h1]
    by_cases h2 : G.dist y u = 1 <;> simp [h1, h2]
  · simp [h1]

/-! ### Lemma 38.2 (iii): the counting -/

include Q in
/-- `b₁ ≠ 0` and `c₂ ≠ 0` (`D ≥ 2`). -/
theorem bval_one_cval_two_ne_zero :
    (bval G x 1 : ℂ) ≠ 0 ∧ (cval G x 2 : ℂ) ≠ 0 := by
  obtain ⟨z, hz⟩ := Q.exists_dist_eq_aux (k := 2) (by have := Y.hD; omega)
  obtain ⟨w, hxw, hwz⟩ := exists_dist_split Y.connected hz (k := 1) (by norm_num)
  have hxw' : G.dist x w = 1 := by simpa using hxw
  have hadj : G.Adj w z := SimpleGraph.dist_eq_one_iff_adj.mp hwz
  constructor
  · rw [bval_eq_bnum (Y.drg x) hxw', bnum]
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨z, by simp [hz, hadj]⟩).ne'
  · rw [cval_eq_cnum (Y.drg x) hz, cnum]
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨w, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rw [hxw'], hadj.symm⟩⟩).ne'

include Q in
/-- `b₁ ∑_w δ⁺(w) = ∑_u δ₂₂(u)`: the notes' `⟨Rδ⁺, E*₂δ⟩ = ⟨δ⁺, LE*₂δ⟩ = b₁⟨δ⁺, E*₁δ⟩`. -/
theorem bval_mul_sum_deltaPlus
    (hthin : ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra W → ThinModule G x W)
    {y : X} (hy : G.Adj x y) :
    (bval G x 1 : ℂ) * ∑ w, deltaPlus G x D y w = ∑ u, deltaij G x y 2 2 u := by
  have hE : ∀ u, deltaij G x y 2 2 u
      = (if G.dist x u = 2 then 1 else 0) * (adj (𝕜 := ℂ) G *ᵥ deltaPlus G x D y) u := by
    intro u
    rw [← Q.subconst_two_mulVec_adj_deltaPlus hthin hy, DRGData.subconst_mulVec_apply]
  calc (bval G x 1 : ℂ) * ∑ w, deltaPlus G x D y w
      = ∑ w, (adj (𝕜 := ℂ) G *ᵥ sphereSum (𝕜 := ℂ) G x 2) w * deltaPlus G x D y w := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : G.dist x w = 1
        · have hb : bnum G x w (2 - 1) = bval G x 1 := (bval_eq_bnum (Y.drg x) hw).symm
          rw [adj_mulVec_sphereSum_apply, filter_card_eq_bnum (i := 2) (by norm_num), hb]
        · rw [deltaPlus_apply_of_dist_ne_one Y.diam y hw, mul_zero, mul_zero]
    _ = ∑ w, ∑ u, adj (𝕜 := ℂ) G w u * sphereSum (𝕜 := ℂ) G x 2 u * deltaPlus G x D y w := by
        simp only [mulVec_apply', Finset.sum_mul]
    _ = ∑ u, ∑ w, adj (𝕜 := ℂ) G w u * sphereSum (𝕜 := ℂ) G x 2 u * deltaPlus G x D y w :=
        Finset.sum_comm
    _ = ∑ u, deltaij G x y 2 2 u := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hE u, mulVec_apply', Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [sphereSum_apply, adj_apply, adj_apply, G.adj_comm w u]
        ring

include Q in
/-- `c₂ p¹₂₂ = a₂ b₁`, where `p¹₂₂ = ∑_u δ₂₂(u) = |Γ₂(x) ∩ Γ₂(y)|` (the notes' HS memo
uses `k₁p¹₂₂ = k₂p²₁₂`; here it is read off `AA₁ = b₀A₀ + a₁A₁ + c₂A₂` at `(y, ·)` applied
to the characteristic vector of `Γ₂(x)`). -/
theorem cval_two_mul_sum_deltaij {y : X} (hy : G.Adj x y) :
    (cval G x 2 : ℂ) * ∑ u, deltaij G x y 2 2 u = (aval G x 2 : ℂ) * bval G x 1 := by
  have hd : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hy
  set s := sphereSum (𝕜 := ℂ) G x 2 with hs
  have hrel := adj_mul_distMatrix (𝕜 := ℂ) (x := x) Y.connected Y.drg Q.hbi (i := 1) le_rfl
  simp only [Nat.sub_self, Nat.reduceAdd, distMatrix_one, distMatrix_zero G Y.connected] at hrel
  have h := congrFun (congrArg (fun M => M *ᵥ s) hrel) y
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec] at h
  have hs_y : s y = 0 := by rw [hs, sphereSum_apply, if_neg (show ¬ G.dist x y = 2 by omega)]
  have hAs : ∀ w, G.dist x w = 1 → (adj (𝕜 := ℂ) G *ᵥ s) w = bval G x 1 := by
    intro w hw
    have hb : bnum G x w (2 - 1) = bval G x 1 := (bval_eq_bnum (Y.drg x) hw).symm
    rw [hs, adj_mulVec_sphereSum_apply, filter_card_eq_bnum (i := 2) (by norm_num), hb]
  have hA2s : (distMatrix (𝕜 := ℂ) G 2 *ᵥ s) y = ∑ u, deltaij G x y 2 2 u := by
    rw [mulVec_apply']
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [distMatrix_apply, hs, sphereSum_apply]
    unfold deltaij
    by_cases h1 : G.dist x u = 2 <;> by_cases h2 : G.dist y u = 2 <;> simp [h1, h2]
  have hexp := adj_mulVec_sphereSum (𝕜 := ℂ) (Y.drg x) (i := 2) (by norm_num)
  simp only [Nat.reduceSub, Nat.reduceAdd] at hexp
  have e1 : ((sphereConst G x 1 fun y => bnum G x y 1 : ℕ) : ℂ) = bval G x 1 := rfl
  have e2 : ((sphereConst G x 2 fun y => anum G x y 2 : ℕ) : ℂ) = aval G x 2 := rfl
  have c1 : (adj (𝕜 := ℂ) G *ᵥ sphereSum (𝕜 := ℂ) G x 1) y = aval G x 1 := by
    rw [adj_mulVec_sphereSum_apply, filter_card_eq_anum, aval_eq_anum (Y.drg x) hd]
  have c3 : (adj (𝕜 := ℂ) G *ᵥ sphereSum (𝕜 := ℂ) G x 3) y = 0 := by
    rw [adj_mulVec_sphereSum_apply]
    have : (Finset.univ.filter fun u => G.Adj y u ∧ G.dist x u = 3) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro u - ⟨hyu, hxu⟩
      have := dist_le_of_adj Y.connected hyu.symm x
      omega
    rw [this]
    simp
  have hAAs : (adj (𝕜 := ℂ) G *ᵥ (adj (𝕜 := ℂ) G *ᵥ s)) y
      = (bval G x 1 : ℂ) * aval G x 1 + aval G x 2 * bval G x 1 := by
    rw [hs, hexp]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [e1, e2, c1, c3, ← hs, hAs y hd]
    ring
  rw [hAAs, hs_y, hAs y hd, hA2s] at h
  linear_combination -h

include Q in
/-- **Lemma 38.2 (iii)** (`map-e11star-to-e22star`), sum form:
`∑_u δ⁺₁₁(u) = a₂/c₂ - Ψ`. -/
theorem sum_deltaPlusComp_one (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) :
    ∑ u, deltaPlusComp G x D y 1 u = (aval G x 2 : ℂ) / cval G x 2 - psiXY G x D y := by
  have hsum : ∑ w, deltaPlus G x D y w = psiXY G x D y + ∑ w, deltaPlusComp G x D y 1 w := by
    rw [Q.deltaPlus_eq_psi_add h5 hthin hy]
    simp [Finset.sum_add_distrib, Pi.single_apply]
  have hb := Q.bval_one_cval_two_ne_zero.1
  have hc := Q.bval_one_cval_two_ne_zero.2
  have h1 := Q.bval_mul_sum_deltaPlus (hthin x) hy
  rw [hsum] at h1
  have h2 := Q.cval_two_mul_sum_deltaij hy
  rw [eq_sub_iff_add_eq, eq_div_iff hc]
  apply mul_left_cancel₀ hb
  linear_combination (cval G x 2 : ℂ) * h1 + h2

theorem dotProduct_deltaij_eq_sum (y : X) :
    deltaPlusComp G x D y 1 ⬝ᵥ deltaij G x y 1 1 = ∑ u, deltaPlusComp G x D y 1 u := by
  rw [dotProduct]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold deltaPlusComp deltaij
  by_cases h1 : G.dist x u = 1 <;> by_cases h2 : G.dist y u = 1 <;> simp [h1, h2]

include Q in
/-- **Lemma 38.2 (iii)** (`map-e11star-to-e22star`): `⟨δ⁺₁₁, δ₁₁⟩ = a₂/c₂ - Ψ(x,y)`
(`δ₁₁` is real, so the bilinear and the Hermitean product agree). -/
theorem deltaPlusComp_dotProduct (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) :
    deltaPlusComp G x D y 1 ⬝ᵥ deltaij G x y 1 1
      = (aval G x 2 : ℂ) / cval G x 2 - psiXY G x D y := by
  rw [dotProduct_deltaij_eq_sum, Q.sum_deltaPlusComp_one h5 hthin hy]

/-! ### Lemma 38.2 (iv), (v) -/

include Q in
/-- **Lemma 38.2 (iv)** (`map-e11star-to-e22star`), first half: `δ⁺₁₁(y,x) = δ⁺₁₁(x,y)`
(the notes' `δ⁺'₁₁ = δ⁺₁₁`, via the injectivity of Lemma 38.1 (i)). -/
theorem deltaPlusComp_one_swap (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) :
    deltaPlusComp G y D x 1 = deltaPlusComp G x D y 1 := by
  have hinj := Q.e11_to_e22_injective h5 hy (hthin y)
  have hmem : ∀ v : X → ℂ, subconstij G x y 1 1 *ᵥ v = v →
      v ∈ matImage (subconstij G x y 1 1) ⊤ :=
    fun v hv => mem_matImage.2 ⟨v, Submodule.mem_top, hv⟩
  have key : ∀ v : X → ℂ, subconst (𝕜 := ℂ) G x 2 *ᵥ (subconst (𝕜 := ℂ) G y 2
      *ᵥ (adj (𝕜 := ℂ) G *ᵥ v)) = subconstij G x y 2 2 *ᵥ (adj (𝕜 := ℂ) G *ᵥ v) := by
    intro v
    simp only [subconstij, Matrix.mulVec_mulVec, mul_assoc]
  have e1 := Q.subconstij_adj_deltaPlusComp_e22 h5 hthin hy
  have e2 := (Q.rebase y).subconstij_adj_deltaPlusComp_e22 h5 hthin hy.symm
  have h : (⟨deltaPlusComp G y D x 1, hmem _ (subconstij_mulVec_deltaPlusComp_swap (D := D) y)⟩ :
      ↥(matImage (subconstij G x y 1 1) ⊤))
      = ⟨deltaPlusComp G x D y 1, hmem _ (subconstij_mulVec_deltaPlusComp (D := D) y)⟩ := hinj (by
      show subconst (𝕜 := ℂ) G x 2 *ᵥ (subconst (𝕜 := ℂ) G y 2
        *ᵥ (adj (𝕜 := ℂ) G *ᵥ deltaPlusComp G y D x 1)) = subconst (𝕜 := ℂ) G x 2
        *ᵥ (subconst (𝕜 := ℂ) G y 2 *ᵥ (adj (𝕜 := ℂ) G *ᵥ deltaPlusComp G x D y 1))
      rw [key, key, e1, subconstij_comm, e2, deltaij_swap])
  exact congrArg Subtype.val h

include Q in
/-- **Lemma 38.2 (iv)** (`map-e11star-to-e22star`): `Ψ(x,y) = Ψ(y,x)`. -/
theorem psiXY_swap (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) : psiXY G y D x = psiXY G x D y := by
  have h1 := Q.sum_deltaPlusComp_one h5 hthin hy
  have h2 := (Q.rebase y).sum_deltaPlusComp_one h5 hthin hy.symm
  rw [Q.deltaPlusComp_one_swap h5 hthin hy] at h2
  obtain ⟨-, ha, hc⟩ := Q.hbi y x 2
  rw [ha, hc] at h2
  linear_combination h2 - h1

include Q in
/-- **Lemma 38.2 (v)** (`map-e11star-to-e22star`): `E*₁₂Aδ⁺₁₁ = -Ψδ₁₂`. -/
theorem subconstij_adj_deltaPlusComp_e12 (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) :
    subconstij G x y 1 2 *ᵥ (adj (𝕜 := ℂ) G *ᵥ deltaPlusComp G x D y 1)
      = (-psiXY G x D y) • deltaij G x y 1 2 := by
  have h := (Q.rebase y).subconstij_adj_deltaPlusComp_e21 h5 hthin hy.symm
  rw [Q.deltaPlusComp_one_swap h5 hthin hy, Q.psiXY_swap h5 hthin hy, ← subconstij_comm,
    deltaij_swap] at h
  exact h

include Q in
/-- Entry form of Lemma 38.2 (v). -/
theorem adj_mulVec_deltaPlusComp_apply_e12 (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y u : X} (hy : G.Adj x y) (hxu : G.dist x u = 1) (hyu : G.dist y u = 2) :
    (adj (𝕜 := ℂ) G *ᵥ deltaPlusComp G x D y 1) u = -psiXY G x D y := by
  have h := congrFun (Q.subconstij_adj_deltaPlusComp_e12 h5 hthin hy) u
  rw [subconstij_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h
  unfold deltaij at h
  simpa [hxu, hyu] using h

theorem adj_mulVec_deltaPlusComp_apply_self (y : X) :
    (adj (𝕜 := ℂ) G *ᵥ deltaPlusComp G x D y 1) y = ∑ w, deltaPlusComp G x D y 1 w := by
  rw [mulVec_apply']
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hadj : G.Adj y w
  · simp [adj_apply, hadj]
  · have : G.dist y w ≠ 1 := fun h => hadj (SimpleGraph.dist_eq_one_iff_adj.mp h)
    simp [adj_apply, hadj, deltaPlusComp, this]

/-! ### Lemma 39.1 -/

theorem deltaMinus11_eq_subconstij (y : X) :
    deltaMinus11 G x D y
      = subconstij G x y 1 1 *ᵥ (Y.tildeA *ᵥ deltaPlusComp G x D y 1) := by
  funext u
  rw [subconstij_mulVec_apply, tildeA_mulVec_apply (Y := Y) (v := deltaPlusComp G x D y 1)
    (fun w hw => by simp [deltaPlusComp, hw])]
  unfold deltaMinus11
  by_cases h1 : G.dist x u = 1 <;> by_cases h2 : G.dist y u = 1 <;> simp [h1, h2]

include Q in
/-- **Lemma 39.1 (i)** (`delta-minus11`):
`δ⁻₁₁ = Ãδ⁺₁₁ - (a₂/c₂ - Ψ)ŷ + Ψδ₁₂`, and `δ⁻₁₁ ∈ E*₁₁V` (`subconstij_mulVec_deltaMinus11`). -/
theorem deltaMinus11_eq (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) :
    deltaMinus11 G x D y = Y.tildeA *ᵥ deltaPlusComp G x D y 1
      - ((aval G x 2 : ℂ) / cval G x 2 - psiXY G x D y) • (Pi.single y (1 : ℂ) : X → ℂ)
      + psiXY G x D y • deltaij G x y 1 2 := by
  have hd : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hy
  funext u
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [tildeA_mulVec_apply (Y := Y) (v := deltaPlusComp G x D y 1)
    (fun w hw => by simp [deltaPlusComp, hw])]
  unfold deltaMinus11 deltaij
  by_cases hxu : G.dist x u = 1
  · rcases dist_cases Y.connected hd hxu with rfl | h1 | h2
    · rw [adj_mulVec_deltaPlusComp_apply_self, Q.sum_deltaPlusComp_one h5 hthin hy]
      simp [hxu]
    · have hne : u ≠ y := by rintro rfl; simp at h1
      simp [hxu, h1, hne, Pi.single_apply]
    · have hne : u ≠ y := by rintro rfl; simp at h2
      rw [Q.adj_mulVec_deltaPlusComp_apply_e12 h5 hthin hy hxu h2]
      simp [hxu, h2, hne, Pi.single_apply]
  · have hne : u ≠ y := by rintro rfl; exact hxu hd
    simp [hxu, hne, Pi.single_apply]

theorem subconstij_mulVec_deltaMinus11 (y : X) :
    subconstij G x y 1 1 *ᵥ deltaMinus11 G x D y = deltaMinus11 G x D y := by
  funext u
  rw [subconstij_mulVec_apply]
  unfold deltaMinus11
  by_cases h1 : G.dist x u = 1 <;> by_cases h2 : G.dist y u = 1 <;> simp [h1, h2]

include Q in
/-- **Lemma 39.1 (ii)** (`delta-minus11`): `δ⁻₁₁(x,y) = δ⁻₁₁(y,x)`. -/
theorem deltaMinus11_swap (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y : X} (hy : G.Adj x y) : deltaMinus11 G y D x = deltaMinus11 G x D y := by
  funext u
  unfold deltaMinus11
  rw [Q.deltaPlusComp_one_swap h5 hthin hy]
  by_cases h1 : G.dist x u = 1 <;> by_cases h2 : G.dist y u = 1 <;> simp [h1, h2]

/-! ## Lemma 39.2: `Ψ` does not depend on the edge -/

include Q in
/-- `(Ãδ⁺(x,y))(z) = -Ψ(x,y)` for `z ∈ Γ(x)` with `∂(y,z) = 2` (the notes'
`⟨Δŷ, ẑ⟩ = -Ψ(x,y)`). -/
theorem tildeA_mulVec_deltaPlus_apply (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y z : X} (hy : G.Adj x y) (hz : G.dist x z = 1) (hyz : G.dist y z = 2) :
    (Y.tildeA *ᵥ deltaPlus G x D y) z = -psiXY G x D y := by
  rw [tildeA_mulVec_apply (Y := Y) (v := deltaPlus G x D y)
    (fun w hw => deltaPlus_apply_of_dist_ne_one Y.diam y hw), if_pos hz,
    one_mul, Q.deltaPlus_eq_psi_add h5 hthin hy, Matrix.mulVec_add, Matrix.mulVec_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, adj_mulVec_single_apply,
    Q.adj_mulVec_deltaPlusComp_apply_e12 h5 hthin hy hz hyz]
  have : ¬ G.Adj z y := fun h => by rw [adj_iff_dist_eq_one] at h; omega
  simp [this]

include Q in
/-- **Lemma 39.2** (`psi`), the case `∂(y,z) = 2`: `Ψ(x,y) = Ψ(x,z)`, via the symmetry of
`Δ = ÃR⁻¹E*₂A₂E*₁ ∈ E*₁TE*₁` (Lemma 33.4 (iv), `e1star_te1star_entry_symm`). -/
theorem psiXY_eq_of_dist_two (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y z : X} (hy : G.Adj x y) (hz : G.Adj x z) (hyz : G.dist y z = 2) :
    psiXY G x D y = psiXY G x D z := by
  have hdy : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hy
  have hdz : G.dist x z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hz
  have hzy : G.dist z y = 2 := by rw [SimpleGraph.dist_comm]; exact hyz
  set P := raisingInv G x D * subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 2
    * subconst (𝕜 := ℂ) G x 1 with hP
  set M := adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1
    * (raisingInv G x D * subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 2) with hM
  have hMmem : M ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ adj_mem_T (subconst_mem_T 1))
      (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ raisingInv_mem (subconst_mem_T 2))
        (Q.distMatrix_mem_T 2))
  have hΔ : Y.tildeA * P = subconst (𝕜 := ℂ) G x 1 * M * subconst (𝕜 := ℂ) G x 1 := by
    simp only [hP, hM, DRGData.tildeA, mul_assoc]
  have hent : ∀ a b, (Y.tildeA * P) a b = (Y.tildeA *ᵥ deltaPlus G x D b) a := by
    intro a b
    rw [← mulVec_single_one_apply (Y.tildeA * P) a b, ← Matrix.mulVec_mulVec]
    rfl
  have hsymm := Q.e1star_te1star_entry_symm hMmem y z
  rw [← hΔ, hent, hent, Q.tildeA_mulVec_deltaPlus_apply h5 hthin hy hdz hyz,
    Q.tildeA_mulVec_deltaPlus_apply h5 hthin hz hdy hzy] at hsymm
  linear_combination hsymm

include Q in
/-- **Lemma 39.2** (`psi`), the case `y ∼ z`: through a vertex `w ∼ x` at distance `2`
from `y` and `z` (Lemma 38.1 (ii), `exists_far_neighbour`, at the base `y`). -/
theorem psiXY_eq_of_adj_adj (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y z : X} (hy : G.Adj x y) (hz : G.Adj x z) (hyz : G.Adj y z) :
    psiXY G x D y = psiXY G x D z := by
  have hyx : G.dist y x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hy.symm
  have hzx : G.dist z x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hz.symm
  obtain ⟨w, hwy, hwz, hwx⟩ :=
    (Q.rebase y).exists_far_neighbour h5 (y := z) (z := x) hyz (hthin z) hyx hzx
  have hyw : G.dist y w = 2 := by rw [SimpleGraph.dist_comm]; exact hwy
  rw [Q.psiXY_eq_of_dist_two h5 hthin hy hwx.symm hyw,
    Q.psiXY_eq_of_dist_two h5 hthin hwx.symm hz hwz]

include Q in
/-- **Lemma 39.2** (`psi`) at a fixed base vertex: `Ψ(x,y) = Ψ(x,z)` for `y, z ∈ Γ(x)`. -/
theorem psiXY_eq_of_adj_of_adj (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {y z : X} (hy : G.Adj x y) (hz : G.Adj x z) : psiXY G x D y = psiXY G x D z := by
  by_cases hyz : y = z
  · rw [hyz]
  by_cases hadj : G.Adj y z
  · exact Q.psiXY_eq_of_adj_adj h5 hthin hy hz hadj
  have hdy : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hy
  have hdz : G.dist x z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hz
  have h2 := dist_le_two_of_dist_one Y.connected hdy hdz
  have h0 : G.dist y z ≠ 0 := fun h => hyz (eq_of_dist_eq_zero Y.connected h)
  have h1 : G.dist y z ≠ 1 := fun h => hadj (SimpleGraph.dist_eq_one_iff_adj.mp h)
  exact Q.psiXY_eq_of_dist_two h5 hthin hy hz (by omega)

include Q in
/-- **Lemma 39.2** (`psi`): `Ψ(a,b) = Ψ(c,d)` for any two edges `ab`, `cd` (`Γ` is
connected). -/
theorem psiXY_eq_psiXY (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {a b c d : X} (hab : G.Adj a b) (hcd : G.Adj c d) : psiXY G a D b = psiXY G c D d := by
  have key : ∀ (u v : X) (p : G.Walk u v) (b b' : X), G.Adj u b → G.Adj v b' →
      psiXY G u D b = psiXY G v D b' := by
    intro u v p
    induction p with
    | nil =>
      intro b b' hb hb'
      exact (Q.rebase _).psiXY_eq_of_adj_of_adj h5 hthin hb hb'
    | @cons u m v hum p ih =>
      intro b b' hb hb'
      calc psiXY G u D b = psiXY G u D m := (Q.rebase u).psiXY_eq_of_adj_of_adj h5 hthin hb hum
        _ = psiXY G m D u := ((Q.rebase u).psiXY_swap h5 hthin hum).symm
        _ = psiXY G v D b' := ih u b' hum.symm hb'
  exact key a c (Y.connected.preconnected a c).some b d hab hcd

end QPolyData

/-! ## Definition 37.1 relativized to the first subconstituent, and Lemma 39.3 -/

namespace DRGData

variable {G : SimpleGraph X} {x : X} {D : ℕ}

/-- `Span(E*₁, J̃, Ã, Ã², …)`: the subalgebra of `E*₁Mat_X(ℂ)E*₁` (unit `E*₁`) generated
by `Ã` and `J̃` — it is closed under products because `J̃Ãⁱ = a₁ⁱJ̃` and `J̃² = k J̃`
(`tildeJ_mul_tildeA_pow`).  Viewed on the vertex set `S₁(x)`, this is the algebra of
Definition 37.1 for the graph induced on the first subconstituent. -/
def firstSubconstSpan (Y : DRGData G x D) : Submodule ℂ (Matrix X X ℂ) :=
  Submodule.span ℂ ((fun n : ℕ => (Y.tildeA) ^ (n + 1)) '' Set.univ
    ∪ ({Y.tildeJ, subconst (𝕜 := ℂ) G x 1} : Set (Matrix X X ℂ)))

/-- **Definition 37.1** (`generalized-adjacency-matrix`), relativized to the graph `Γ₁` induced
on the first subconstituent `S₁(x)`, as Lemmas 37.2 and 39.3 use it.
`B` is supported on `S₁(x) × S₁(x)`, on the diagonal and the edges, and lies in the
algebra generated by `Ã` and `J̃` *with unit `E*₁`* (`firstSubconstSpan`).

Since notes commit 8638e9c, Definition 37.1 allows `B = O` and says that the subalgebra
contains the identity (for `Γ₁`, the identity of `Mat_{Γ(x)}`, which is `E*₁` here).  So
this predicate is the notes' definition for `Γ₁`, with matrices on `Γ(x)` extended by zero
to `X`: `QPolyData.isGenAdjFirstSubconst'_iff` shows that, besides the support conditions,
membership in `firstSubconstSpan` is the same as being `E*₁ p E*₁` for some `p` in the
algebra generated by `Ã` and `J̃` in `Mat_X(ℂ)`.  (A literal `Algebra.adjoin ℂ {Ã, J̃}` in
`Mat_X(ℂ)`, whose unit is `I`, would be wrong: `subconst_not_mem_adjoin_of_tildeA_eq_zero`.) -/
def IsGenAdjFirstSubconst' (Y : DRGData G x D) (B : Matrix X X ℂ) : Prop :=
  (∀ u v, B u v ≠ 0 → u = v ∨ G.Adj u v) ∧
    (∀ u v, B u v ≠ 0 → G.dist x u = 1 ∧ G.dist x v = 1) ∧
    B ∈ Y.firstSubconstSpan

/-- If `Ã = 0` (no edges inside `S₁(x)`), every matrix with zero diagonal satisfying the
relativized Definition 37.1 (`IsGenAdjFirstSubconst'`) is `O`: its support lies on the edges
of `Γ₁`, and there are none. -/
theorem eq_zero_of_isGenAdjFirstSubconst'_of_tildeA_eq_zero (Y : DRGData G x D)
    (hA : Y.tildeA = 0) {B : Matrix X X ℂ} (hdiag : ∀ u, B u u = 0)
    (hB : Y.IsGenAdjFirstSubconst' B) : B = 0 := by
  obtain ⟨hsupp, hsub, -⟩ := hB
  ext u v
  rw [Matrix.zero_apply]
  by_contra h
  rcases hsupp u v h with rfl | hadj
  · exact h (hdiag u)
  · obtain ⟨hu, hv⟩ := hsub u v h
    have := congrFun (congrFun hA u) v
    rw [tildeA_apply, if_pos hu, if_pos hv, if_pos hadj] at this
    simp at this

/-- `a₁ = 0` gives `Ã = 0`. -/
theorem tildeA_eq_zero_of_aval_one_eq_zero (Y : DRGData G x D) (h : aval G x 1 = 0) :
    Y.tildeA = 0 := by
  ext u v
  rw [tildeA_apply, Matrix.zero_apply]
  by_cases hu : G.dist x u = 1
  · by_cases hv : G.dist x v = 1
    · by_cases hadj : G.Adj u v
      · exfalso
        rw [aval_eq_anum (Y.drg x) hu, anum] at h
        exact (Finset.card_pos.mpr ⟨v, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hv, hadj⟩⟩).ne' h
      · simp [hadj]
    · simp [hv]
  · simp [hu]

/-- **Why Definition 37.1 now allows `B = O`** (notes commit 8638e9c): requiring `B ≠ O`
would make Lemma 39.3 (`aplus-aminus`) false whenever `a₁ = 0`.  For any `R⁻¹` and any `Ψ`,
if `A⁺ = R⁻¹E*₂A₂E*₁ - ΨE*₁` has zero diagonal and satisfies the relativized Definition 37.1
(`IsGenAdjFirstSubconst'`), then `A⁺ = O`.  The `5`-cube is thin, `Q`-polynomial, of
diameter `5` and has `a₁ = 0` (`HammingQPoly.hammingQPolyData`,
`HammingQPoly.hamming5_aplus_aminus_generalized`), so Lemma 39.3 with `B ≠ O` added fails
there.  This does not refute the current notes: their Lemma 39.3 is
`QPolyData.aplusMat_aminusMat_generalized`. -/
theorem lemma39_3_with_nonzero_false (Y : DRGData G x D) (h : aval G x 1 = 0)
    (Rinv : Matrix X X ℂ) :
    ¬ ∃ Ψ : ℂ, (∀ u, (Rinv * subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 2
        * subconst (𝕜 := ℂ) G x 1 - Ψ • subconst (𝕜 := ℂ) G x 1) u u = 0) ∧
      Y.IsGenAdjFirstSubconst' (Rinv * subconst (𝕜 := ℂ) G x 2
        * distMatrix (𝕜 := ℂ) G 2 * subconst (𝕜 := ℂ) G x 1 - Ψ • subconst (𝕜 := ℂ) G x 1) ∧
      Rinv * subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 2 * subconst (𝕜 := ℂ) G x 1
        - Ψ • subconst (𝕜 := ℂ) G x 1 ≠ 0 := by
  rintro ⟨Ψ, hdiag, hgen, hne⟩
  exact hne (Y.eq_zero_of_isGenAdjFirstSubconst'_of_tildeA_eq_zero
    (Y.tildeA_eq_zero_of_aval_one_eq_zero h) hdiag hgen)

end DRGData

section Lemma39_3

variable {G : SimpleGraph X} {x : X} {D : ℕ}

variable (G x D) in
/-- `A⁺ = R⁻¹E*₂A₂E*₁ - ΨE*₁` (**Lemma 39.3 (i)**, `aplus-aminus`), with the unique `R⁻¹`. -/
def aplusMat (Ψ : ℂ) : Matrix X X ℂ :=
  raisingInv G x D * subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 2
    * subconst (𝕜 := ℂ) G x 1 - Ψ • subconst (𝕜 := ℂ) G x 1

/-- `A⁻ = ÃA⁺ - (a₂/c₂ - Ψ)E*₁ + Ψ(J̃ - Ã - E*₁)` (**Lemma 39.3 (ii)**, `aplus-aminus`). -/
def aminusMat (Y : DRGData G x D) (Ψ : ℂ) : Matrix X X ℂ :=
  Y.tildeA * aplusMat G x D Ψ
    - (((aval G x 2 : ℂ) / (cval G x 2 : ℂ)) - Ψ) • subconst (𝕜 := ℂ) G x 1
    + Ψ • (Y.tildeJ - Y.tildeA - subconst (𝕜 := ℂ) G x 1)

/-- `(J̃ - Ã - E*₁)v̂ = δ₁₂(x,v)` for `v ∈ Γ(x)`, and `0` otherwise. -/
theorem tildeJ_sub_mulVec_single (Y : DRGData G x D) (v : X) :
    (Y.tildeJ - Y.tildeA - subconst (𝕜 := ℂ) G x 1) *ᵥ (Pi.single v (1 : ℂ) : X → ℂ)
      = if G.dist x v = 1 then deltaij G x v 1 2 else 0 := by
  funext u
  by_cases hv : G.dist x v = 1
  · rw [if_pos hv, mulVec_single_one_apply, Matrix.sub_apply, Matrix.sub_apply,
      DRGData.tildeJ_apply, DRGData.tildeA_apply, subconst_apply]
    unfold deltaij
    by_cases hu : G.dist x u = 1
    · rcases dist_cases Y.connected hv hu with rfl | h1 | h2
      · simp [hu]
      · have hne : u ≠ v := by rintro rfl; simp at h1
        have hadj : G.Adj u v := adj_iff_dist_eq_one.mpr h1
        simp [hu, hv, h1, hne, hadj]
      · have hne : u ≠ v := by rintro rfl; simp at h2
        have hadj : ¬ G.Adj u v := fun h => by rw [adj_iff_dist_eq_one] at h; omega
        simp [hu, hv, h2, hne, hadj]
    · have hne : u ≠ v := by rintro rfl; exact hu hv
      simp [hu, hne]
  · rw [if_neg hv, mulVec_single_one_apply, Matrix.sub_apply, Matrix.sub_apply,
      DRGData.tildeJ_apply, DRGData.tildeA_apply, subconst_apply, Pi.zero_apply]
    by_cases hne : u = v
    · subst hne; simp [hv]
    · simp [hv, hne]

namespace QPolyData

variable {Y : DRGData G x D} (Q : QPolyData Y)

include Q in
/-- `E*₁ M E*₁ ∈ Span(E*₁, J̃, Ã, Ã², …)` for `M ∈ T` (Lemma 33.4 (iii)). -/
theorem sandwich_mem_firstSubconstSpan {M : Matrix X X ℂ}
    (hM : M ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra) :
    subconst (𝕜 := ℂ) G x 1 * M * subconst (𝕜 := ℂ) G x 1 ∈ Y.firstSubconstSpan := by
  have h := e1_sandwich_mem_aux5D Y (Q.e1star_te1star_span M hM)
  have key : subconst (𝕜 := ℂ) G x 1 * (subconst (𝕜 := ℂ) G x 1 * M * subconst (𝕜 := ℂ) G x 1)
      * subconst (𝕜 := ℂ) G x 1 = subconst (𝕜 := ℂ) G x 1 * M * subconst (𝕜 := ℂ) G x 1 := by
    calc _ = (subconst (𝕜 := ℂ) G x 1 * subconst (𝕜 := ℂ) G x 1) * M
          * (subconst (𝕜 := ℂ) G x 1 * subconst (𝕜 := ℂ) G x 1) := by simp only [mul_assoc]
      _ = _ := by rw [subconst_mul_self]
  rw [key] at h
  exact h

theorem tildeA_mem_firstSubconstSpan : Y.tildeA ∈ Y.firstSubconstSpan :=
  Submodule.subset_span (Or.inl ⟨0, Set.mem_univ 0, pow_one _⟩)

theorem tildeJ_mem_firstSubconstSpan : Y.tildeJ ∈ Y.firstSubconstSpan :=
  Submodule.subset_span (Or.inr (Set.mem_insert _ _))

theorem subconst_mem_firstSubconstSpan :
    subconst (𝕜 := ℂ) G x 1 ∈ Y.firstSubconstSpan :=
  Submodule.subset_span (Or.inr (Set.mem_insert_of_mem _ rfl))

include Q in
/-- **Definition 37.1** (`generalized-adjacency-matrix`) relativized to `Γ₁` is
`IsGenAdjFirstSubconst'`.  The algebra generated by the adjacency matrix `Ã` and the all-ones
matrix `J̃` of the induced subgraph `Γ₁` on `Γ(x)`, inside `Mat_{Γ(x)}(ℂ)` (unit `E*₁` once
extended by zero to `X`), is the image of the algebra generated by `Ã` and `J̃` in `Mat_X(ℂ)`
under `p ↦ E*₁ p E*₁`.  So, besides the support conditions (i) of Definition 37.1 and
`B = E*₁BE*₁`, condition (ii) for `Γ₁` reads `∃ p ∈ Algebra.adjoin ℂ {Ã, J̃}, B = E*₁ p E*₁`,
and this is equivalent to `B ∈ firstSubconstSpan`.  Hence `IsGenAdjFirstSubconst'` coincides
with the notes' relativization of Definition 37.1 in Lemmas 37.2 and 39.3 (with `B = O`
allowed, as in the notes since commit 8638e9c). -/
theorem isGenAdjFirstSubconst'_iff {B : Matrix X X ℂ} :
    Y.IsGenAdjFirstSubconst' B ↔
      (∀ u v, B u v ≠ 0 → u = v ∨ G.Adj u v) ∧
        (∀ u v, B u v ≠ 0 → G.dist x u = 1 ∧ G.dist x v = 1) ∧
        ∃ p ∈ Algebra.adjoin ℂ ({Y.tildeA, Y.tildeJ} : Set (Matrix X X ℂ)),
          B = subconst (𝕜 := ℂ) G x 1 * p * subconst (𝕜 := ℂ) G x 1 := by
  have hE := subconst_mul_self (𝕜 := ℂ) G x 1
  have hAT : Y.tildeA ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
    mul_mem (mul_mem (subconst_mem_T 1) adj_mem_T) (subconst_mem_T 1)
  have hJT : Y.tildeJ ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
    mul_mem (mul_mem (subconst_mem_T 1) Q.allOnes_mem_T) (subconst_mem_T 1)
  have hadjT : Algebra.adjoin ℂ ({Y.tildeA, Y.tildeJ} : Set (Matrix X X ℂ))
      ≤ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    rintro M (rfl | hM)
    · exact hAT
    · rw [Set.mem_singleton_iff] at hM
      subst hM
      exact hJT
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    clear h1 h2
    induction h3 using Submodule.span_induction with
    | mem M hM =>
      rcases hM with ⟨n, -, rfl⟩ | hM
      · refine ⟨Y.tildeA ^ (n + 1), pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) _, ?_⟩
        rw [DRGData.e1star_mul_tildeA_pow_succ, DRGData.tildeA_pow_succ_mul_e1star]
      · rcases hM with rfl | rfl
        · refine ⟨Y.tildeJ, Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl), ?_⟩
          rw [(DRGData.tildeJ_mul_e1star Y).2, (DRGData.tildeJ_mul_e1star Y).1]
        · exact ⟨1, Subalgebra.one_mem _, by rw [mul_one, hE]⟩
    | zero => exact ⟨0, Subalgebra.zero_mem _, by simp⟩
    | add M N _ _ hM hN =>
      obtain ⟨p, hp, rfl⟩ := hM
      obtain ⟨q, hq, rfl⟩ := hN
      exact ⟨p + q, Subalgebra.add_mem _ hp hq, by rw [mul_add, add_mul]⟩
    | smul c M _ hM =>
      obtain ⟨p, hp, rfl⟩ := hM
      exact ⟨c • p, Subalgebra.smul_mem _ hp c, by rw [Matrix.mul_smul, Matrix.smul_mul]⟩
  · rintro ⟨h1, h2, p, hp, rfl⟩
    exact ⟨h1, h2, Q.sandwich_mem_firstSubconstSpan (hadjT hp)⟩

include Q in
/-- The column `A⁺v̂`: `δ⁺₁₁(x,v)` for `v ∈ Γ(x)` (with `Ψ = Ψ(x,v)`), `0` otherwise. -/
theorem aplusMat_apply (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {Ψ : ℂ} (hΨ : ∀ v, G.Adj x v → psiXY G x D v = Ψ) (u v : X) :
    aplusMat G x D Ψ u v = if G.dist x v = 1 then deltaPlusComp G x D v 1 u else 0 := by
  rw [← mulVec_single_one_apply (aplusMat G x D Ψ) u v, aplusMat, Matrix.sub_mulVec,
    Matrix.smul_mulVec, DRGData.subconst_mulVec_single]
  change (deltaPlus G x D v - Ψ • ((if G.dist x v = 1 then (1 : ℂ) else 0)
    • (Pi.single v (1 : ℂ) : X → ℂ))) u = _
  by_cases hv : G.dist x v = 1
  · have hadj : G.Adj x v := SimpleGraph.dist_eq_one_iff_adj.mp hv
    rw [if_pos hv, if_pos hv, one_smul, Q.deltaPlus_eq_psi_add h5 hthin hadj, hΨ v hadj]
    simp
  · rw [if_neg hv, if_neg hv, zero_smul, smul_zero, sub_zero, deltaPlus_of_dist_ne_one hv,
      Pi.zero_apply]

include Q in
/-- The column `A⁻v̂`: `δ⁻₁₁(x,v)` for `v ∈ Γ(x)`, `0` otherwise. -/
theorem aminusMat_apply (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W)
    {Ψ : ℂ} (hΨ : ∀ v, G.Adj x v → psiXY G x D v = Ψ) (u v : X) :
    aminusMat Y Ψ u v = if G.dist x v = 1 then deltaMinus11 G x D v u else 0 := by
  have hcol : aplusMat G x D Ψ *ᵥ (Pi.single v (1 : ℂ) : X → ℂ)
      = if G.dist x v = 1 then deltaPlusComp G x D v 1 else 0 := by
    funext w
    rw [mulVec_single_one_apply, Q.aplusMat_apply h5 hthin hΨ]
    split_ifs <;> rfl
  rw [← mulVec_single_one_apply (aminusMat Y Ψ) u v, aminusMat, Matrix.add_mulVec,
    Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, DRGData.subconst_mulVec_single, tildeJ_sub_mulVec_single, hcol]
  by_cases hv : G.dist x v = 1
  · have hadj : G.Adj x v := SimpleGraph.dist_eq_one_iff_adj.mp hv
    simp only [if_pos hv, one_smul]
    rw [Q.deltaMinus11_eq h5 hthin hadj, hΨ v hadj]
  · simp only [if_neg hv, zero_smul, smul_zero, Matrix.mulVec_zero, sub_zero, add_zero,
      Pi.zero_apply]

include Q in
theorem aplusMat_mem (Ψ : ℂ) : aplusMat G x D Ψ ∈ Y.firstSubconstSpan := by
  have e : raisingInv G x D * subconst (𝕜 := ℂ) G x 2 * distMatrix (𝕜 := ℂ) G 2
      * subconst (𝕜 := ℂ) G x 1 = subconst (𝕜 := ℂ) G x 1
        * (raisingInv G x D * distMatrix (𝕜 := ℂ) G 2) * subconst (𝕜 := ℂ) G x 1 := by
    rw [raisingInv_mul_subconst_two Y.diam]
    simp only [mul_assoc]
  rw [aplusMat, e]
  exact Submodule.sub_mem _
    (Q.sandwich_mem_firstSubconstSpan (Subalgebra.mul_mem _ raisingInv_mem (Q.distMatrix_mem_T 2)))
    (Submodule.smul_mem _ _ subconst_mem_firstSubconstSpan)

include Q in
theorem aminusMat_mem (Ψ : ℂ) : aminusMat Y Ψ ∈ Y.firstSubconstSpan := by
  have e : Y.tildeA * aplusMat G x D Ψ
      = subconst (𝕜 := ℂ) G x 1 * (adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1
          * (subconst (𝕜 := ℂ) G x 1 * (raisingInv G x D * distMatrix (𝕜 := ℂ) G 2)))
          * subconst (𝕜 := ℂ) G x 1
        - Ψ • (subconst (𝕜 := ℂ) G x 1 * (adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1)
          * subconst (𝕜 := ℂ) G x 1) := by
    rw [aplusMat, raisingInv_mul_subconst_two Y.diam, mul_sub, Matrix.mul_smul]
    simp only [DRGData.tildeA, mul_assoc]
  have hm1 : adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1
      * (subconst (𝕜 := ℂ) G x 1 * (raisingInv G x D * distMatrix (𝕜 := ℂ) G 2))
      ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ adj_mem_T (subconst_mem_T 1))
      (Subalgebra.mul_mem _ (subconst_mem_T 1)
        (Subalgebra.mul_mem _ raisingInv_mem (Q.distMatrix_mem_T 2)))
  have hm2 : adj (𝕜 := ℂ) G * subconst (𝕜 := ℂ) G x 1
      ∈ (subconstituentAlgebra (𝕜 := ℂ) G x).toSubalgebra :=
    Subalgebra.mul_mem _ adj_mem_T (subconst_mem_T 1)
  rw [aminusMat, e]
  refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
    (Q.sandwich_mem_firstSubconstSpan hm1)
    (Submodule.smul_mem _ _ (Q.sandwich_mem_firstSubconstSpan hm2)))
    (Submodule.smul_mem _ _ subconst_mem_firstSubconstSpan)) (Submodule.smul_mem _ _ ?_)
  exact Submodule.sub_mem _ (Submodule.sub_mem _ tildeJ_mem_firstSubconstSpan
    tildeA_mem_firstSubconstSpan) subconst_mem_firstSubconstSpan

include Q in
/-- **Lemma 39.3** (`aplus-aminus`), with Definition 37.1 relativized to `Γ₁` as
`IsGenAdjFirstSubconst'` (unit `E*₁`; `B = O` allowed, as in the notes since commit 8638e9c,
`isGenAdjFirstSubconst'_iff`) and the unique `R⁻¹`
of Lemma 31.1: for `Ψ` the common value of `Ψ(x,y)` (Lemma 39.2), `A⁺` and `A⁻` have zero
diagonal and are generalized adjacency matrices of the first subconstituent.  Their columns
are `A⁺v̂ = δ⁺₁₁(x,v)` and `A⁻v̂ = δ⁻₁₁(x,v)` for `v ∈ Γ(x)` (`aplusMat_apply`,
`aminusMat_apply`). -/
theorem aplusMat_aminusMat_generalized (h5 : 5 ≤ D)
    (hthin : ∀ z : X, ∀ W : Submodule ℂ (X → ℂ),
      IsIrreducible (subconstituentAlgebra (𝕜 := ℂ) G z).toSubalgebra W → ThinModule G z W) :
    ∃ Ψ : ℂ,
      (∀ u, aplusMat G x D Ψ u u = 0) ∧ Y.IsGenAdjFirstSubconst' (aplusMat G x D Ψ) ∧
      (∀ u, aminusMat Y Ψ u u = 0) ∧ Y.IsGenAdjFirstSubconst' (aminusMat Y Ψ) := by
  obtain ⟨y0, hy0⟩ := Q.exists_adj
  set Ψ := psiXY G x D y0
  have hΨ : ∀ v, G.Adj x v → psiXY G x D v = Ψ := fun v hv =>
    Q.psiXY_eq_of_adj_of_adj h5 hthin hv hy0
  have hP := Q.aplusMat_apply h5 hthin hΨ
  have hM := Q.aminusMat_apply h5 hthin hΨ
  refine ⟨Ψ, fun u => ?_, ⟨fun u v h => ?_, fun u v h => ?_, Q.aplusMat_mem Ψ⟩,
    fun u => ?_, ⟨fun u v h => ?_, fun u v h => ?_, Q.aminusMat_mem Ψ⟩⟩
  · rw [hP]; simp [deltaPlusComp]
  · rw [hP] at h
    by_cases hv : G.dist x v = 1
    · rw [if_pos hv] at h
      unfold deltaPlusComp at h
      by_cases hc : G.dist x u = 1 ∧ G.dist v u = 1
      · exact Or.inr (adj_iff_dist_eq_one.mpr hc.2)
      · exact absurd (by simp only [hc, ↓reduceIte]) h
    · simp [hv] at h
  · rw [hP] at h
    by_cases hv : G.dist x v = 1
    · rw [if_pos hv] at h
      unfold deltaPlusComp at h
      by_cases hc : G.dist x u = 1 ∧ G.dist v u = 1
      · exact ⟨hc.1, hv⟩
      · exact absurd (by simp only [hc, ↓reduceIte]) h
    · simp [hv] at h
  · rw [hM]; simp [deltaMinus11]
  · rw [hM] at h
    by_cases hv : G.dist x v = 1
    · rw [if_pos hv] at h
      unfold deltaMinus11 at h
      by_cases hc : G.dist x u = 1 ∧ G.dist v u = 1
      · exact Or.inr (adj_iff_dist_eq_one.mpr hc.2)
      · exact absurd (by simp only [hc, ↓reduceIte]) h
    · simp [hv] at h
  · rw [hM] at h
    by_cases hv : G.dist x v = 1
    · rw [if_pos hv] at h
      unfold deltaMinus11 at h
      by_cases hc : G.dist x u = 1 ∧ G.dist v u = 1
      · exact ⟨hc.1, hv⟩
      · exact absurd (by simp only [hc, ↓reduceIte]) h
    · simp [hv] at h

end QPolyData

end Lemma39_3

end Terwilliger
