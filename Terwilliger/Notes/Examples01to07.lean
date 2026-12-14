/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.Notes.Ch01to04
import Terwilliger.Hamming

/-!
# Terwilliger Algebra

A Lean 4 formalization of results from
*Lecture Note on Terwilliger Algebra*
by P. Terwilliger, edited by H. Suzuki.

Original notes:
https://icu-hsuzuki.github.io/t-algebra/

Original source repository: CC0-1.0.
-/

/-!
# Worked examples of Chapters 1–7

Concrete checks of the worked examples:

* Examples 1.1, 1.2: the four-vertex graph and its adjacency matrix;
* Examples 3.1–3.3: three Cayley graphs (adjacency described explicitly, valencies);
* Example 3.4: the characters of the cyclic group of order 3;
* Example 4.1: the character values `ω^i + ω^{-i}` for the cyclic group of order 6;
* Example 4.2: `H(D,2)` as a Cayley graph of `(ℤ/2)^D`;
* Example 7.1: the spectrum of `J(2,4)`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

open Matrix

noncomputable section

namespace Terwilliger

/-! ## Examples 1.1 and 1.2 -/

/-- The edge set of **Example 1.1** (`four-vertex-graph`), with `a, b, c, d` labelled
`0, 1, 2, 3`: `E = {ab, ac, bc, bd}` (both orientations listed). -/
def exEdges11 : Finset (Fin 4 × Fin 4) :=
  {(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1), (1, 3), (3, 1)}

/-- **Example 1.1** (`four-vertex-graph`): the graph with `X = {a, b, c, d}` and
`E = {ab, ac, bc, bd}`. -/
def exGraph11 : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun u v => (u, v) ∈ exEdges11

/-- Adjacency in the graph of **Example 1.1** is decidable. -/
instance : DecidableRel exGraph11.Adj := fun u v =>
  decidable_of_iff (u ≠ v ∧ ((u, v) ∈ exEdges11 ∨ (v, u) ∈ exEdges11))
    (SimpleGraph.fromRel_adj (fun u v => (u, v) ∈ exEdges11) u v).symm

/-- **Example 1.2** (`adjacency-matrix`): the adjacency matrix of the graph of Example 1.1
(rows and columns ordered `a, b, c, d`). -/
theorem exGraph11_adj :
    adj (𝕜 := ℝ) exGraph11 = !![0, 1, 1, 0; 1, 0, 1, 1; 1, 1, 0, 0; 0, 1, 0, 0] := by
  ext i j
  rw [adj_apply]
  fin_cases i <;> fin_cases j <;> simp [exGraph11, exEdges11]

/-- The vertex `b` of Example 1.1 has valency `3`, `d` has valency `1`. -/
theorem exGraph11_degree : exGraph11.degree 1 = 3 ∧ exGraph11.degree 3 = 1 := by
  constructor <;>
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    decide

/-! ## Examples 3.1–3.3: Cayley graphs -/

/-- The cyclic group `⟨a | a⁶ = 1⟩`, written multiplicatively, `a = ofAdd 1`. -/
abbrev C6 := Multiplicative (ZMod 6)

/-- **Example 3.1** (`cyclic6`): `Γ(G, Δ)` for `G = ⟨a | a⁶ = 1⟩`, `Δ = {a, a⁻¹}`. -/
def exGraph31 : SimpleGraph C6 :=
  cayleyGraph ({Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)} : Set C6)

/-- **Example 3.1** (`cyclic6`): `Γ(G, {a, a⁻¹})` is the hexagon: `aⁱ ∼ aʲ` iff
`j - i = ±1 (mod 6)`. -/
theorem exGraph31_adj (u v : C6) :
    exGraph31.Adj u v ↔
      (Multiplicative.toAdd v - Multiplicative.toAdd u = 1 ∨
        Multiplicative.toAdd u - Multiplicative.toAdd v = 1) := by
  rw [exGraph31, cayleyGraph_eq_mulCayley, SimpleGraph.mulCayley_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert u v
  decide

/-- **Example 3.2** (`k6minus1`): `Γ(G, Δ)` for `G = ⟨a | a⁶ = 1⟩`,
`Δ = {a, a⁻¹, a², a⁻²}`. -/
def exGraph32 : SimpleGraph C6 :=
  cayleyGraph ({Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1), Multiplicative.ofAdd 2,
    Multiplicative.ofAdd (-2)} : Set C6)

/-- **Example 3.2** (`k6minus1`): `Γ(G, {a^{±1}, a^{±2}})` is `K₆` minus a perfect matching:
`aⁱ ∼ aʲ` iff `j - i ∉ {0, 3} (mod 6)`. -/
theorem exGraph32_adj (u v : C6) :
    exGraph32.Adj u v ↔
      (Multiplicative.toAdd v - Multiplicative.toAdd u ≠ 0 ∧
        Multiplicative.toAdd v - Multiplicative.toAdd u ≠ 3) := by
  rw [exGraph32, cayleyGraph_eq_mulCayley, SimpleGraph.mulCayley_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert u v
  decide

/-- The group `⟨a, b | a⁶ = 1 = b², ab = ba⟩`, written multiplicatively. -/
abbrev C6C2 := Multiplicative (ZMod 6 × ZMod 2)

/-- **Example 3.3** (`d6`): `Γ(G, Δ)` for `G = ⟨a, b | a⁶ = 1 = b², ab = ba⟩`,
`Δ = {a, a⁻¹, b}`. -/
def exGraph33 : SimpleGraph C6C2 :=
  cayleyGraph ({Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (-1, 0),
    Multiplicative.ofAdd (0, 1)} : Set C6C2)

/-- **Example 3.3** (`d6`): `Γ(G, {a, a⁻¹, b})` is the hexagonal prism: `g ∼ h` iff
`g⁻¹h ∈ {a, a⁻¹, b}`. -/
theorem exGraph33_adj (u v : C6C2) :
    exGraph33.Adj u v ↔
      (Multiplicative.toAdd v - Multiplicative.toAdd u = (1, 0) ∨
        Multiplicative.toAdd v - Multiplicative.toAdd u = (-1, 0) ∨
        Multiplicative.toAdd v - Multiplicative.toAdd u = (0, 1)) := by
  rw [exGraph33, cayleyGraph_eq_mulCayley, SimpleGraph.mulCayley_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert u v
  decide

/-- The Cayley graphs of Examples 3.1–3.3 are vertex transitive (Definition 3.3). -/
theorem exGraphs3_isVertexTransitive :
    IsVertexTransitive exGraph31 ∧ IsVertexTransitive exGraph32 ∧
      IsVertexTransitive exGraph33 :=
  ⟨cayley_isVertexTransitive _, cayley_isVertexTransitive _, cayley_isVertexTransitive _⟩

/-! ## Example 3.4: the characters of the cyclic group of order 3 -/

/-- **Example 3.4** (`cyclic3`): `G = ⟨a | a³ = 1⟩` has exactly three characters. -/
theorem exCyclic3_card : Nat.card (Multiplicative (ZMod 3) →* ℂˣ) = 3 := by
  rw [card_charactergroup,
    Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod 3) ≃ ZMod 3), Nat.card_zmod]

/-- **Example 3.4** (`cyclic3`): `ω = (-1 + √-3)/2` satisfies `1 + ω + ω² = 0` (so it is a
primitive cube root of `1`). -/
theorem exCyclic3_omega :
    1 + (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2 + ((-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2) ^ 2
      = 0 := by
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  linear_combination (Complex.I ^ 2 / 4) * h3 + (3 / 4 : ℂ) * Complex.I_sq

/-- **Example 3.4** (`cyclic3`): for any primitive cube root of unity `ω`,
`1 + ω + ω² = 0`, and `ω³ = 1`. -/
theorem exCyclic3_primitive {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    1 + ω + ω ^ 2 = 0 ∧ ω ^ 3 = 1 := by
  refine ⟨?_, hω.pow_eq_one⟩
  have h := hω.geom_sum_eq_zero (by norm_num)
  simpa [Finset.sum_range_succ, add_assoc] using h

/-! ## Example 4.1: the cyclic group of order 6 -/

/-- **Example 4.1** (`character-cyclic6`): with `ω = (1 + √-3)/2`, a primitive sixth root of
`1`, the values `Δ_φ = φ(a) + φ(a)⁻¹` of the characters `φ = θⁱ` (`θ(a) = ω`) are
`2, 1, -1, -2, -1, 1` for `i = 0, …, 5`; in particular `ω + ω⁻¹ = 1`. -/
theorem exCyclic6_values :
    let ω : ℂ := (1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2
    ω ^ 6 = 1 ∧ ω ≠ 1 ∧
    (ω ^ 0 + (ω ^ 0)⁻¹ = 2 ∧ ω ^ 1 + (ω ^ 1)⁻¹ = 1 ∧ ω ^ 2 + (ω ^ 2)⁻¹ = -1 ∧
      ω ^ 3 + (ω ^ 3)⁻¹ = -2 ∧ ω ^ 4 + (ω ^ 4)⁻¹ = -1 ∧ ω ^ 5 + (ω ^ 5)⁻¹ = 1) := by
  intro ω
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  -- `ω² - ω + 1 = 0`
  have hq : ω ^ 2 - ω + 1 = 0 := by
    simp only [ω]
    linear_combination (Complex.I ^ 2 / 4) * h3 + (3 / 4 : ℂ) * Complex.I_sq
  have h3' : ω ^ 3 = -1 := by linear_combination (ω + 1) * hq
  have h6 : ω ^ 6 = 1 := by
    have : ω ^ 6 = (ω ^ 3) ^ 2 := by ring
    rw [this, h3']
    norm_num
  have hinv : ω⁻¹ = 1 - ω := by
    have h1 : ω * (1 - ω) = 1 := by linear_combination -hq
    exact inv_eq_of_mul_eq_one_right h1
  have hw1 : ω ≠ 1 := by
    intro h
    rw [h] at hq
    norm_num at hq
  refine ⟨h6, hw1, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_one, hinv]
    ring
  · rw [← inv_pow, hinv]
    linear_combination 2 * hq
  · rw [h3']
    norm_num
  · have h4 : ω ^ 4 = -ω := by linear_combination ω * h3'
    rw [h4, inv_neg, hinv]
    ring
  · have h5 : ω ^ 5 = -ω ^ 2 := by linear_combination ω ^ 2 * h3'
    rw [h5, inv_neg, ← inv_pow, hinv]
    linear_combination -2 * hq

/-! ## Example 4.2: `H(D,2)` as a Cayley graph -/

/-- The bijection `Bool ≃ ZMod 2` (`true ↦ 1`), used to identify the vertices of `H(D,2)`
with the elementary abelian group `(ℤ/2)^D` of **Example 4.2**. -/
def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> rfl
  right_inv z := by revert z; decide

/-- The vertices of `H(D,2)` as the group `G = G₁ ⊕ ⋯ ⊕ G_D` of **Example 4.2**, written
multiplicatively. -/
def hammingToCube (D : ℕ) : (Fin D → Bool) ≃ Multiplicative (Fin D → ZMod 2) :=
  (Equiv.piCongrRight fun _ => boolEquivZMod2).trans Multiplicative.ofAdd

/-- The generating set `Δ = {a₁, …, a_D}` of **Example 4.2**: `aᵢ` is the generator of the
`i`-th summand. -/
def cubeGenerators (D : ℕ) : Set (Multiplicative (Fin D → ZMod 2)) :=
  Set.range fun i : Fin D => Multiplicative.ofAdd (Pi.single i (1 : ZMod 2))

/-- Helper for **Example 4.2** (`hd2`): `u⁻¹ v` corresponds to the coordinatewise difference. -/
theorem hammingToCube_inv_mul {D : ℕ} (u v : Fin D → Bool) :
    Multiplicative.toAdd ((hammingToCube D u)⁻¹ * hammingToCube D v)
      = fun j => if u j = v j then (0 : ZMod 2) else 1 := by
  funext j
  show -(if u j then (1 : ZMod 2) else 0) + (if v j then 1 else 0) = if u j = v j then 0 else 1
  generalize u j = p
  generalize v j = q
  revert p q
  decide

/-- Helper for **Example 4.2** (`hd2`): `v - u = e_i` iff `u, v` differ exactly in
coordinate `i`. -/
theorem single_eq_diff_iff {D : ℕ} {u v : Fin D → Bool} (i : Fin D) :
    Pi.single i (1 : ZMod 2) = (fun j => if u j = v j then (0 : ZMod 2) else 1) ↔
      u i ≠ v i ∧ ∀ j, j ≠ i → u j = v j := by
  rw [funext_iff]
  constructor
  · intro h
    refine ⟨fun hi => ?_, fun j hj => ?_⟩
    · have := h i
      rw [Pi.single_eq_same, if_pos hi] at this
      exact absurd this (by decide)
    · have := h j
      rw [Pi.single_apply, if_neg hj] at this
      by_contra hne
      rw [if_neg hne] at this
      exact absurd this (by decide)
  · rintro ⟨hi, hrest⟩ j
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same, if_neg hi]
    · rw [Pi.single_apply, if_neg hj, if_pos (hrest j hj)]

/-- **Example 4.2** (`hd2`): the `D`-cube `H(D,2)` (vertices `{±1}^D`, here `Bool^D`, adjacent
when they differ in exactly one coordinate) is the Cayley graph `Γ(G, Δ)` with
`G = G₁ ⊕ ⋯ ⊕ G_D`, `Gᵢ = ⟨aᵢ | aᵢ² = 1⟩` (here `Multiplicative (Fin D → ZMod 2)`) and
`Δ = {a₁, …, a_D}`. -/
def hammingCayleyIso (D : ℕ) : hammingGraph D ≃g cayleyGraph (cubeGenerators D) where
  toEquiv := hammingToCube D
  map_rel_iff' := fun {u v} => by
    show (cayleyGraph (cubeGenerators D)).Adj (hammingToCube D u) (hammingToCube D v) ↔
      (hammingGraph D).Adj u v
    have hmem : ∀ a b : Fin D → Bool,
        (hammingToCube D a)⁻¹ * hammingToCube D b ∈ cubeGenerators D ↔
          ∃ i, a i ≠ b i ∧ ∀ j, j ≠ i → a j = b j := by
      intro a b
      rw [cubeGenerators, Set.mem_range]
      refine exists_congr fun i => ?_
      rw [← single_eq_diff_iff]
      constructor
      · intro h
        have := congrArg Multiplicative.toAdd h
        rw [hammingToCube_inv_mul] at this
        exact this
      · intro h
        apply Multiplicative.toAdd.injective
        rw [hammingToCube_inv_mul]
        exact h
    rw [cayleyGraph_eq_mulCayley, SimpleGraph.mulCayley_adj, hammingGraph_adj_iff, hmem, hmem]
    constructor
    · rintro ⟨-, h | ⟨i, hi, hr⟩⟩
      · exact h
      · exact ⟨i, fun h => hi h.symm, fun j hj => (hr j hj).symm⟩
    · intro h
      refine ⟨?_, Or.inl h⟩
      obtain ⟨i, hi, -⟩ := h
      intro heq
      exact hi (congrFun ((hammingToCube D).injective heq) i)

/-- **Example 4.2** (`hd2`), as a statement: `H(D,2)` is isomorphic to a Cayley graph of
`(ℤ/2)^D`, hence (Theorem 3.1 (i)) vertex transitive. -/
theorem exHamming_isVertexTransitive (D : ℕ) : IsVertexTransitive (hammingGraph D) := by
  intro x y
  obtain ⟨σ, hσ⟩ := cayley_isVertexTransitive (cubeGenerators D) (hammingCayleyIso D x)
    (hammingCayleyIso D y)
  refine ⟨((hammingCayleyIso D).trans σ).trans (hammingCayleyIso D).symm, ?_⟩
  simp [hσ]

/-! ## Example 7.1: `J(2,4)` -/

/-- **Example 7.1** (`j42`): the characteristic polynomial of `J(2,4)` is
`(X - 4) X³ (X + 2)²`; i.e. its eigenvalues are `4, 0, -2` with multiplicities `1, 3, 2`.
(Specialization of `johnson_eigenvalues`.) -/
theorem exJ42_charpoly :
    (adj (𝕜 := ℂ) (johnsonGraph 2 4)).charpoly
      = (Polynomial.X - Polynomial.C 4) * Polynomial.X ^ 3
        * (Polynomial.X - Polynomial.C (-2)) ^ 2 := by
  rw [johnson_eigenvalues 2 4 (by norm_num) (by norm_num)]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  norm_num [Nat.choose] <;> ring

end Terwilliger
