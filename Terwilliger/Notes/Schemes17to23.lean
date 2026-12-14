/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.LateChapters

/-!
# Chapters 17–23: schemes from graphs, the `SchemeData` constructor, and representations

This file supplements `Terwilliger/AssociationScheme.lean` and `Terwilliger/Schemes2.lean`:

* **Example 17.1** (`dr`): the distance scheme of a distance-regular graph
  (`AssociationScheme.ofDRG`);
* the constructor `SchemeData.ofScheme` building the `SchemeData` of the notes
  (primitive idempotents, eigenvalues `p_i(j)`, dual eigenvalues `q_i(j)`, Krein
  parameters) from a symmetric association scheme with nonempty relations, together with
  the facts `Eⱼ ≠ 0`, `Eⱼᴴ = Eⱼ`, `E₀ = |X|⁻¹J` that the chapter 20–27 statements of
  `Schemes2.lean` carry as hypotheses `hne`, `hherm`, `hE0`;
* `SchemeData.E_herm_of_ne`: `hherm` is a consequence of `hne`;
* further items of chapters 20–23.
-/

set_option linter.unusedSectionVars false

open scoped Classical
open Matrix
open scoped ComplexOrder

noncomputable section

namespace Terwilliger

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ## Example 17.1: the distance scheme of a distance-regular graph -/

section DistanceScheme

variable (G : SimpleGraph X)

/-- `|{z ∣ ∂(x,z) = i, ∂(z,y) = j}|`. -/
def pathCount (i j : ℕ) (x y : X) : ℕ :=
  (Finset.univ.filter fun z => G.dist x z = i ∧ G.dist z y = j).card

theorem pathCount_comm (i j : ℕ) (x y : X) : pathCount G i j x y = pathCount G j i y x := by
  unfold pathCount
  congr 1
  refine Finset.filter_congr fun z _ => ?_
  rw [SimpleGraph.dist_comm (u := z) (v := x), SimpleGraph.dist_comm (u := y) (v := z)]
  exact and_comm

/-- The `(x,y)` entry of `AᵢAⱼ` counts the paths `x - z - y` of shape `(i,j)`. -/
theorem distMatrix_mul_apply (i j : ℕ) (x y : X) :
    (distMatrix (𝕜 := ℂ) G i * distMatrix (𝕜 := ℂ) G j) x y = (pathCount G i j x y : ℂ) := by
  rw [Matrix.mul_apply, pathCount, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [distMatrix_apply, distMatrix_apply]
  by_cases h1 : G.dist x z = i <;> by_cases h2 : G.dist z y = j <;> simp [h1, h2]

/-- In a distance-regular graph (with base-free intersection numbers) the number of paths
`x - z - y` of shape `(i,j)` depends only on `∂(x,y)`: `AᵢAⱼ` lies in the span of the
distance matrices. -/
theorem pathCount_eq_of_dist_eq {D : ℕ} (hG : G.Connected) (hdr : IsDistanceRegular G)
    (hbi : IntersectionNumbersIndependent G) (hD1 : 1 ≤ D) (hD : ∀ a b : X, G.dist a b ≤ D)
    (i j : ℕ) {x y x' y' : X} (h : G.dist x y = G.dist x' y') :
    pathCount G i j x y = pathCount G i j x' y' := by
  obtain ⟨x₀⟩ : Nonempty X := ⟨x⟩
  have hmem : distMatrix (𝕜 := ℂ) G i * distMatrix (𝕜 := ℂ) G j
      ∈ Submodule.span ℂ (Set.range fun h : Fin (D + 1) => distMatrix (𝕜 := ℂ) G h) := by
    rw [← boseMesner_eq_span_distMatrix (x := x₀) hG hdr hbi D hD1 hD]
    exact Subalgebra.mul_mem _ (distMatrix_mem_boseMesner (x := x₀) hG hdr hbi i)
      (distMatrix_mem_boseMesner (x := x₀) hG hdr hbi j)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  have hent : ∀ u v : X, (pathCount G i j u v : ℂ) = c ⟨G.dist u v, Nat.lt_succ_of_le (hD u v)⟩ := by
    intro u v
    rw [← distMatrix_mul_apply, ← hc, Matrix.sum_apply,
      Finset.sum_eq_single ⟨G.dist u v, Nat.lt_succ_of_le (hD u v)⟩]
    · rw [Matrix.smul_apply, distMatrix_apply, if_pos rfl, smul_eq_mul, mul_one]
    · intro b _ hb
      rw [Matrix.smul_apply, distMatrix_apply, if_neg (fun hc => hb (Fin.ext hc.symm)), smul_zero]
    · intro hb
      exact absurd (Finset.mem_univ _) hb
  have h1 := hent x y
  have h2 := hent x' y'
  have hfin : (⟨G.dist x y, Nat.lt_succ_of_le (hD x y)⟩ : Fin (D + 1))
      = ⟨G.dist x' y', Nat.lt_succ_of_le (hD x' y')⟩ := Fin.ext h
  rw [hfin, ← h2] at h1
  exact_mod_cast h1

/-- The intersection number `p^h_{ij}` of a graph: the number of paths `x - z - y` of shape
`(i,j)` for one (any) pair `(x,y)` at distance `h`, and `0` when there is no such pair. -/
def pDist (h i j : ℕ) : ℕ :=
  if hh : ∃ x y : X, G.dist x y = h then
    pathCount G i j (Classical.choose hh) (Classical.choose (Classical.choose_spec hh))
  else 0

theorem pDist_spec {D : ℕ} (hG : G.Connected) (hdr : IsDistanceRegular G)
    (hbi : IntersectionNumbersIndependent G) (hD1 : 1 ≤ D) (hD : ∀ a b : X, G.dist a b ≤ D)
    (h i j : ℕ) {x y : X} (hxy : G.dist x y = h) : pathCount G i j x y = pDist G h i j := by
  have hh : ∃ x y : X, G.dist x y = h := ⟨x, y, hxy⟩
  rw [pDist, dif_pos hh]
  refine pathCount_eq_of_dist_eq G hG hdr hbi hD1 hD i j ?_
  rw [hxy, Classical.choose_spec (Classical.choose_spec hh)]

/-- **Example 17.1** (`dr`).  The distance relations `R_i = {(x,y) ∣ ∂(x,y) = i}` of a
distance-regular graph of diameter (at most) `D ≥ 1` form a (symmetric, see
`ofDRG_isSymmetric`) association scheme, whose association matrices are the distance matrices
(`ofDRG_assocMatrix`).

The base-free intersection numbers `hbi` (Theorem 13.1 of the notes, assumed throughout the
library) and `D ≥ 1` are used to obtain `p^h_{ij}` from the Bose–Mesner algebra. -/
def AssociationScheme.ofDRG {D : ℕ} (hG : G.Connected) (hdr : IsDistanceRegular G)
    (hbi : IntersectionNumbersIndependent G) (hD1 : 1 ≤ D) (hD : ∀ a b : X, G.dist a b ≤ D) :
    AssociationScheme X D where
  rel i x y := G.dist x y = (i : ℕ)
  rel_zero x y := by
    show G.dist x y = 0 ↔ x = y
    exact hG.dist_eq_zero_iff
  rel_total x y := ⟨⟨G.dist x y, Nat.lt_succ_of_le (hD x y)⟩, rfl,
    fun j hj => Fin.ext hj.symm⟩
  rel_symm i := ⟨i, fun x y => by rw [SimpleGraph.dist_comm]⟩
  p h i j := pDist G h i j
  p_spec h i j x y hxy := by
    have := pDist_spec G hG hdr hbi hD1 hD h i j hxy
    unfold pathCount at this
    convert this
  p_comm h i j := by
    by_cases hh : ∃ x y : X, G.dist x y = (h : ℕ)
    · obtain ⟨x, y, hxy⟩ := hh
      have hyx : G.dist y x = (h : ℕ) := by rw [SimpleGraph.dist_comm]; exact hxy
      rw [← pDist_spec G hG hdr hbi hD1 hD h i j hxy, pathCount_comm,
        pDist_spec G hG hdr hbi hD1 hD h j i hyx]
    · rw [pDist, pDist, dif_neg hh, dif_neg hh]

theorem AssociationScheme.ofDRG_rel {D : ℕ} (hG : G.Connected) (hdr : IsDistanceRegular G)
    (hbi : IntersectionNumbersIndependent G) (hD1 : 1 ≤ D) (hD : ∀ a b : X, G.dist a b ≤ D)
    (i : Fin (D + 1)) (x y : X) :
    (AssociationScheme.ofDRG G hG hdr hbi hD1 hD).rel i x y ↔ G.dist x y = (i : ℕ) :=
  Iff.rfl

/-- **Example 17.1**: the distance scheme is symmetric. -/
theorem AssociationScheme.ofDRG_isSymmetric {D : ℕ} (hG : G.Connected) (hdr : IsDistanceRegular G)
    (hbi : IntersectionNumbersIndependent G) (hD1 : 1 ≤ D) (hD : ∀ a b : X, G.dist a b ≤ D) :
    (AssociationScheme.ofDRG G hG hdr hbi hD1 hD).IsSymmetric := fun i x y => by
  show G.dist x y = (i : ℕ) ↔ G.dist y x = (i : ℕ)
  rw [SimpleGraph.dist_comm]

/-- **Example 17.1**: the `i`-th association matrix is the `i`-th distance matrix. -/
theorem AssociationScheme.ofDRG_assocMatrix {D : ℕ} (hG : G.Connected)
    (hdr : IsDistanceRegular G) (hbi : IntersectionNumbersIndependent G) (hD1 : 1 ≤ D)
    (hD : ∀ a b : X, G.dist a b ≤ D) (i : Fin (D + 1)) :
    (AssociationScheme.ofDRG G hG hdr hbi hD1 hD).assocMatrix i = distMatrix (𝕜 := ℂ) G i := by
  ext x y
  rw [AssociationScheme.assocMatrix_apply, distMatrix_apply]
  exact if_congr Iff.rfl rfl rfl

/-- When `D` is the diameter (`∂(a,b) = D` for some pair) every distance relation is
nonempty. -/
theorem AssociationScheme.ofDRG_rel_nonempty {D : ℕ} (hG : G.Connected)
    (hdr : IsDistanceRegular G) (hbi : IntersectionNumbersIndependent G) (hD1 : 1 ≤ D)
    (hD : ∀ a b : X, G.dist a b ≤ D) (hdiam : ∃ a b : X, G.dist a b = D) (i : Fin (D + 1)) :
    ∃ x y, (AssociationScheme.ofDRG G hG hdr hbi hD1 hD).rel i x y := by
  obtain ⟨a, b, hab⟩ := hdiam
  obtain ⟨y, hy⟩ := exists_dist_eq_of_dist_eq hG hab (i := (i : ℕ)) (Nat.lt_succ_iff.mp i.isLt)
  exact ⟨a, y, hy⟩

end DistanceScheme

/-! ## The constructor `SchemeData.ofScheme` (chapter 19) -/

namespace AssociationScheme

variable {D : ℕ} (Y : AssociationScheme X D) (hnd : ∀ i, ∃ x y, Y.rel i x y)

/-- The primitive idempotents `E₀, …, E_D` of Lemma 19.1 (a choice). -/
def primIdem : Fin (D + 1) → Matrix X X ℂ :=
  Classical.choose (Y.exists_primitive_idempotents (Nat.succ_pos D) hnd)

theorem primIdem_mul (i j : Fin (D + 1)) :
    Y.primIdem hnd i * Y.primIdem hnd j = if i = j then Y.primIdem hnd i else 0 :=
  (Classical.choose_spec (Y.exists_primitive_idempotents (Nat.succ_pos D) hnd)).1 i j

theorem primIdem_sum : ∑ i, Y.primIdem hnd i = 1 :=
  (Classical.choose_spec (Y.exists_primitive_idempotents (Nat.succ_pos D) hnd)).2.1

theorem primIdem_mem (i : Fin (D + 1)) : Y.primIdem hnd i ∈ Y.boseMesnerSubmodule :=
  (Classical.choose_spec (Y.exists_primitive_idempotents (Nat.succ_pos D) hnd)).2.2.1 i

theorem primIdem_idem (i : Fin (D + 1)) : Y.primIdem hnd i * Y.primIdem hnd i = Y.primIdem hnd i :=
  (Classical.choose_spec (Y.exists_primitive_idempotents (Nat.succ_pos D) hnd)).2.2.2.1 i

theorem primIdem_ne (i : Fin (D + 1)) : Y.primIdem hnd i ≠ 0 :=
  (Classical.choose_spec (Y.exists_primitive_idempotents (Nat.succ_pos D) hnd)).2.2.2.2.1 i

theorem primIdem_span :
    Submodule.span ℂ (Set.range (Y.primIdem hnd)) = Y.boseMesnerSubmodule :=
  (Classical.choose_spec (Y.exists_primitive_idempotents (Nat.succ_pos D) hnd)).2.2.2.2.2.1

theorem primIdem_zero :
    Y.primIdem hnd 0 = (1 / (Fintype.card X : ℂ)) • allOnesMat :=
  (Classical.choose_spec (Y.exists_primitive_idempotents (Nat.succ_pos D) hnd)).2.2.2.2.2.2.1

theorem primIdem_star (i : Fin (D + 1)) : star (Y.primIdem hnd i) = Y.primIdem hnd i :=
  (Classical.choose_spec (Y.exists_primitive_idempotents (Nat.succ_pos D) hnd)).2.2.2.2.2.2.2 i

theorem primIdem_herm (i : Fin (D + 1)) : (Y.primIdem hnd i)ᴴ = Y.primIdem hnd i := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Y.primIdem_star hnd i

theorem exists_pcoef (i : Fin (D + 1)) :
    ∃ c : Fin (D + 1) → ℂ, Y.assocMatrix i = ∑ j, c j • Y.primIdem hnd j := by
  have hmem : Y.assocMatrix i ∈ Submodule.span ℂ (Set.range (Y.primIdem hnd)) := by
    rw [Y.primIdem_span hnd]
    exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  exact ⟨c, hc.symm⟩

theorem exists_qcoef (i : Fin (D + 1)) :
    ∃ c : Fin (D + 1) → ℂ, Y.primIdem hnd i = ∑ j, c j • Y.assocMatrix j := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (Y.primIdem_mem hnd i)
  exact ⟨c, hc.symm⟩

theorem exists_kreinParams :
    ∃ q : Fin (D + 1) → Fin (D + 1) → Fin (D + 1) → ℝ,
      ∀ i j, (fun x y => Y.primIdem hnd i x y * Y.primIdem hnd j x y)
        = (1 / (Fintype.card X : ℂ)) • ∑ h, (q i j h : ℂ) • Y.primIdem hnd h := by
  refine Y.exists_krein_parameters (Y.primIdem hnd) (Y.primIdem_mul hnd) (Y.primIdem_sum hnd)
    (Y.primIdem_mem hnd) (fun a ha => ?_) (Y.primIdem_herm hnd)
  rw [← Y.primIdem_span hnd] at ha
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp ha
  exact ⟨c, hc.symm⟩

omit hnd in
theorem card_pos_of_nonempty_rel (Y : AssociationScheme X D) (hnd : ∀ i, ∃ x y, Y.rel i x y) :
    0 < Fintype.card X := by
  obtain ⟨x, -, -⟩ := hnd 0
  exact Fintype.card_pos_iff.mpr ⟨x⟩

end AssociationScheme

namespace SchemeData

/-- **The `SchemeData` of a symmetric association scheme** (chapter 19): the primitive
idempotents of Lemma 19.1, the eigenvalues `p_i(j)` (`Aᵢ = ∑ⱼ p_i(j)Eⱼ`), the dual
eigenvalues `q_i(j)` (`Eᵢ = |X|⁻¹ ∑ⱼ q_i(j)Aⱼ`) and the (real) Krein parameters
(`Eᵢ ∘ Eⱼ = |X|⁻¹ ∑ₕ q^h_{ij}Eₕ`).  The relations must be nonempty (`hnd`, part of
Definition 17.1 in the notes). -/
def ofScheme {D : ℕ} (Y : AssociationScheme X D) (hsymm : Y.IsSymmetric)
    (hnd : ∀ i, ∃ x y, Y.rel i x y) : SchemeData X D where
  scheme := Y
  symm := hsymm
  E := Y.primIdem hnd
  E_idem := Y.primIdem_idem hnd
  E_orth i j hij := by rw [Y.primIdem_mul hnd i j, if_neg hij]
  E_sum := Y.primIdem_sum hnd
  E_mem := Y.primIdem_mem hnd
  pcoef i := Classical.choose (Y.exists_pcoef hnd i)
  A_eq i := Classical.choose_spec (Y.exists_pcoef hnd i)
  qcoef i j := (Fintype.card X : ℂ) * Classical.choose (Y.exists_qcoef hnd i) j
  E_eq i := by
    have hcard : (Fintype.card X : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Y.card_pos_of_nonempty_rel hnd).ne'
    conv_lhs => rw [Classical.choose_spec (Y.exists_qcoef hnd i)]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, one_div, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  krein i j h := (Classical.choose (Y.exists_kreinParams hnd) i j h : ℂ)
  hadamard i j := Classical.choose_spec (Y.exists_kreinParams hnd) i j

variable {D : ℕ} (Y : AssociationScheme X D) (hsymm : Y.IsSymmetric)
  (hnd : ∀ i, ∃ x y, Y.rel i x y)

theorem ofScheme_scheme : (ofScheme Y hsymm hnd).scheme = Y := rfl

theorem ofScheme_E : (ofScheme Y hsymm hnd).E = Y.primIdem hnd := rfl

/-- For `SchemeData.ofScheme`, every `Eⱼ` is nonzero (hypothesis `hne` of `Schemes2.lean`). -/
theorem ofScheme_ne (j : Fin (D + 1)) : (ofScheme Y hsymm hnd).E j ≠ 0 := Y.primIdem_ne hnd j

/-- For `SchemeData.ofScheme`, every `Eⱼ` is Hermitian (hypothesis `hherm`). -/
theorem ofScheme_herm (j : Fin (D + 1)) : ((ofScheme Y hsymm hnd).E j)ᴴ = (ofScheme Y hsymm hnd).E j :=
  Y.primIdem_herm hnd j

/-- For `SchemeData.ofScheme`, `E₀ = |X|⁻¹J` (hypothesis `hE0`). -/
theorem ofScheme_E0 :
    (ofScheme Y hsymm hnd).E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ) :=
  Y.primIdem_zero hnd

/-- The Krein parameters of `SchemeData.ofScheme` are real (lecture 19). -/
theorem ofScheme_krein_real (i j h : Fin (D + 1)) :
    ((ofScheme Y hsymm hnd).krein i j h).im = 0 := Complex.ofReal_im _

end SchemeData

/-! ## General facts about `SchemeData` -/

namespace SchemeData

variable {D : ℕ} (Y : SchemeData X D)

/-- The `Eᵢ` span the Bose–Mesner algebra. -/
theorem span_E_eq : Submodule.span ℂ (Set.range Y.E) = Y.scheme.boseMesnerSubmodule := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro M ⟨i, rfl⟩
    exact Y.E_mem i
  · rw [show Y.scheme.boseMesnerSubmodule = Submodule.span ℂ (Set.range (fun i => Y.A i)) from rfl,
      Submodule.span_le]
    rintro M ⟨i, rfl⟩
    exact Y.A_mem_span_E i

/-- `Eₖ (∑ⱼ cⱼEⱼ) = cₖEₖ`. -/
theorem E_mul_sum_smul (c : Fin (D + 1) → ℂ) (k : Fin (D + 1)) :
    Y.E k * (∑ j, c j • Y.E j) = c k • Y.E k := by
  rw [Finset.mul_sum, Finset.sum_eq_single k]
  · rw [Matrix.mul_smul, Y.E_idem]
  · intro j _ hjk
    rw [Matrix.mul_smul, Y.E_orth k j (Ne.symm hjk), smul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- The association matrices are self-adjoint (real `0/1` entries, symmetric scheme). -/
theorem A_conjTranspose (j : Fin (D + 1)) : (Y.A j)ᴴ = Y.A j := by
  ext x y
  rw [Matrix.conjTranspose_apply, Y.A_apply, Y.A_apply]
  by_cases h : Y.scheme.rel j y x
  · rw [if_pos h, if_pos ((Y.symm j x y).mpr h), star_one]
  · rw [if_neg h, if_neg (fun h' => h ((Y.symm j x y).mp h')), star_zero]

/-- **The `Eⱼ` are Hermitian as soon as they are nonzero.**  The hypothesis `hherm` of the
chapter 20–27 statements of `Schemes2.lean` is therefore implied by `hne`.

Proof: `Eᵢᴴ` lies in the Bose–Mesner algebra, so `Eᵢᴴ = ∑ τₖEₖ`; it is idempotent, so each
`τₖ ∈ {0,1}`; `EᵢEᵢᴴ ≠ 0` gives `τᵢ = 1`; and `tr Eᵢᴴ = mᵢ = ∑ τₖmₖ` with all `mₖ > 0`
forces `τₖ = 0` for `k ≠ i`. -/
theorem E_herm_of_ne (hne : ∀ j, Y.E j ≠ 0) (i : Fin (D + 1)) : (Y.E i)ᴴ = Y.E i := by
  -- `Eᵢᴴ ∈ M`
  have hmem : (Y.E i)ᴴ ∈ Submodule.span ℂ (Set.range Y.E) := by
    rw [Y.span_E_eq, Y.E_eq i, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => ?_)
    rw [Matrix.conjTranspose_smul]
    refine Submodule.smul_mem _ _ ?_
    have := Y.A_conjTranspose j
    rw [show (Y.scheme.assocMatrix j)ᴴ = (Y.A j)ᴴ from rfl, this]
    exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨τ, hτ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  -- `Eₖ Eᵢᴴ = τₖ Eₖ`
  have hmulk : ∀ k, Y.E k * (Y.E i)ᴴ = τ k • Y.E k := by
    intro k
    rw [← hτ, Y.E_mul_sum_smul]
  -- `τₖ² = τₖ`
  have hidem : (Y.E i)ᴴ * (Y.E i)ᴴ = (Y.E i)ᴴ := by
    rw [← Matrix.conjTranspose_mul, Y.E_idem]
  have hsq : ∀ k, τ k * τ k = τ k := by
    intro k
    have h1 : Y.E k * ((Y.E i)ᴴ * (Y.E i)ᴴ) = (τ k * τ k) • Y.E k := by
      rw [← Matrix.mul_assoc, hmulk, Matrix.smul_mul, hmulk, smul_smul]
    rw [hidem, hmulk] at h1
    have h2 : (τ k - τ k * τ k) • Y.E k = 0 := by rw [sub_smul, h1, sub_self]
    have h3 := (smul_eq_zero.mp h2).resolve_right (hne k)
    exact (sub_eq_zero.mp h3).symm
  have h01 : ∀ k, τ k = 0 ∨ τ k = 1 := by
    intro k
    have h := hsq k
    have : τ k * (τ k - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  -- `τᵢ = 1`
  have hτi : τ i = 1 := by
    rcases h01 i with h0 | h1
    · exfalso
      have h := hmulk i
      rw [h0, zero_smul] at h
      exact hne i (Matrix.self_mul_conjTranspose_eq_zero.mp h)
    · exact h1
  -- traces: `mᵢ = ∑ₖ τₖ mₖ`
  have htr : (Y.mult i : ℂ) = ∑ k, τ k * (Y.mult k : ℂ) := by
    have h1 : ((Y.E i)ᴴ).trace = (Y.mult i : ℂ) := by
      rw [Matrix.trace_conjTranspose, Y.r2d_trace_E, Complex.star_def, Complex.conj_natCast]
    rw [← h1, ← hτ, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.trace_smul, Y.r2d_trace_E, smul_eq_mul]
  have hzero : ∀ k, k ≠ i → τ k = 0 := by
    have hsplit : ∑ k, τ k * (Y.mult k : ℂ)
        = (Y.mult i : ℂ) + ∑ k ∈ Finset.univ.erase i, τ k * (Y.mult k : ℂ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hτi, one_mul]
    rw [hsplit] at htr
    have hrest : ∑ k ∈ Finset.univ.erase i, τ k * (Y.mult k : ℂ) = 0 := by
      linear_combination -htr
    have hnat : ∑ k ∈ Finset.univ.erase i, τ k * (Y.mult k : ℂ)
        = ((∑ k ∈ Finset.univ.erase i, (if τ k = 1 then Y.mult k else 0) : ℕ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases h01 k with h0 | h1
      · rw [h0, zero_mul, if_neg (by norm_num)]
      · rw [h1, one_mul, if_pos rfl]
    rw [hnat, Nat.cast_eq_zero, Finset.sum_eq_zero_iff] at hrest
    intro k hk
    rcases h01 k with h0 | h1
    · exact h0
    · exfalso
      have := hrest k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
      rw [if_pos h1] at this
      exact Y.r2d_mult_ne_zero hne k this
  rw [← hτ, Finset.sum_eq_single i]
  · rw [hτi, one_smul]
  · intro k _ hki
    rw [hzero k hki, zero_smul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end SchemeData

/-! ## The bridge from `SchemeData` to `DRGData` -/

namespace SchemeData

variable {D : ℕ} (Y : SchemeData X D) {G : SimpleGraph X}

/-- In the distance scheme of a graph every pair of vertices is within distance `D`. -/
theorem dist_le_of_hrel
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ))
    (u v : X) : G.dist u v ≤ D := by
  obtain ⟨i, hi, -⟩ := Y.scheme.rel_total u v
  rw [(hrel i u v).mp hi]
  exact Nat.lt_succ_iff.mp i.isLt

/-- The path counts of a distance scheme are its intersection numbers. -/
theorem pathCount_eq_p
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ))
    {a b : ℕ} (ha : a < D + 1) (hb : b < D + 1) (u v : X) :
    pathCount G a b u v
      = Y.scheme.p ⟨G.dist u v, Nat.lt_succ_of_le (Y.dist_le_of_hrel hrel u v)⟩ ⟨a, ha⟩ ⟨b, hb⟩ := by
  rw [← Y.scheme.p_spec _ ⟨a, ha⟩ ⟨b, hb⟩ u v ((hrel _ u v).mpr rfl)]
  unfold pathCount
  congr 1
  refine Finset.filter_congr fun z _ => ?_
  exact and_congr (hrel ⟨a, ha⟩ u z).symm (hrel ⟨b, hb⟩ z v).symm

theorem pathCount_eq_zero_left
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ))
    {a b : ℕ} (ha : D < a) (u v : X) : pathCount G a b u v = 0 := by
  unfold pathCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro z - ⟨h1, -⟩
  have := Y.dist_le_of_hrel hrel u z
  omega

theorem pathCount_eq_zero_right
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ))
    {a b : ℕ} (hb : D < b) (u v : X) : pathCount G a b u v = 0 := by
  unfold pathCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro z - ⟨-, h2⟩
  have := Y.dist_le_of_hrel hrel z v
  omega

/-- In a distance scheme, path counts depend only on the distance of the endpoints. -/
theorem pathCount_congr
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ))
    (a b : ℕ) {u v u' v' : X} (h : G.dist u v = G.dist u' v') :
    pathCount G a b u v = pathCount G a b u' v' := by
  by_cases ha : a < D + 1
  · by_cases hb : b < D + 1
    · rw [Y.pathCount_eq_p hrel ha hb, Y.pathCount_eq_p hrel ha hb]
      have hfin : (⟨G.dist u v, Nat.lt_succ_of_le (Y.dist_le_of_hrel hrel u v)⟩ : Fin (D + 1))
          = ⟨G.dist u' v', Nat.lt_succ_of_le (Y.dist_le_of_hrel hrel u' v')⟩ := Fin.ext h
      rw [hfin]
    · rw [Y.pathCount_eq_zero_right hrel (by omega), Y.pathCount_eq_zero_right hrel (by omega)]
  · rw [Y.pathCount_eq_zero_left hrel (by omega), Y.pathCount_eq_zero_left hrel (by omega)]

theorem anum_eq_pathCount (x y : X) (j : ℕ) : anum G x y j = pathCount G j 1 x y := by
  unfold anum pathCount
  congr 1
  refine Finset.filter_congr fun z _ => ?_
  rw [SimpleGraph.dist_eq_one_iff_adj, SimpleGraph.adj_comm]

theorem bnum_eq_pathCount (x y : X) (j : ℕ) : bnum G x y j = pathCount G (j + 1) 1 x y := by
  unfold bnum pathCount
  congr 1
  refine Finset.filter_congr fun z _ => ?_
  rw [SimpleGraph.dist_eq_one_iff_adj, SimpleGraph.adj_comm]

theorem cnum_eq_pathCount (x y : X) (j : ℕ) :
    cnum G x y j = if j = 0 then 0 else pathCount G (j - 1) 1 x y := by
  unfold cnum pathCount
  split_ifs with hj
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro z - ⟨h1, -⟩
    omega
  · congr 1
    refine Finset.filter_congr fun z _ => ?_
    rw [SimpleGraph.dist_eq_one_iff_adj, SimpleGraph.adj_comm]
    exact and_congr_left' (by omega)

/-- **Example 17.1, converse direction** (`dr`): a graph whose distance relations form a
(symmetric) association scheme is distance-regular. -/
theorem isDistanceRegular_of_hrel
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ)) :
    IsDistanceRegular G := by
  intro x i y y' hy hy'
  have h : G.dist x y = G.dist x y' := hy.trans hy'.symm
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [cnum_eq_pathCount, cnum_eq_pathCount, Y.pathCount_congr hrel _ _ h]
  · rw [anum_eq_pathCount, anum_eq_pathCount, Y.pathCount_congr hrel _ _ h]
  · rw [bnum_eq_pathCount, bnum_eq_pathCount, Y.pathCount_congr hrel _ _ h]

/-- In a distance scheme with nonempty relations, every sphere of radius `≤ D` around every
vertex is nonempty. -/
theorem exists_dist_eq_of_hrel
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ))
    (hnd : ∀ i, ∃ x y, Y.scheme.rel i x y) (u : X) {i : ℕ} (hi : i ≤ D) :
    ∃ y, G.dist u y = i := by
  have hpos : 0 < (Finset.univ.filter fun y => Y.scheme.rel ⟨i, Nat.lt_succ_of_le hi⟩ u y).card := by
    rw [Y.card_rel_row]
    exact Nat.pos_of_ne_zero (Y.kval_ne_zero_of_rel (hnd _))
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  exact ⟨y, (hrel _ u y).mp (Finset.mem_filter.mp hy).2⟩

theorem sphereConst_congr
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ))
    (hnd : ∀ i, ∃ x y, Y.scheme.rel i x y) {f : X → X → ℕ}
    (hf : ∀ u y u' y', G.dist u y = G.dist u' y' → f u y = f u' y') (u u' : X) (i : ℕ) :
    sphereConst G u i (f u) = sphereConst G u' i (f u') := by
  unfold sphereConst
  by_cases hi : i ≤ D
  · have h1 := Y.exists_dist_eq_of_hrel hrel hnd u hi
    have h2 := Y.exists_dist_eq_of_hrel hrel hnd u' hi
    rw [dif_pos h1, dif_pos h2]
    exact hf _ _ _ _ ((Classical.choose_spec h1).trans (Classical.choose_spec h2).symm)
  · have h1 : ¬ ∃ y, G.dist u y = i := fun ⟨y, hy⟩ => hi (hy ▸ Y.dist_le_of_hrel hrel u y)
    have h2 : ¬ ∃ y, G.dist u' y = i := fun ⟨y, hy⟩ => hi (hy ▸ Y.dist_le_of_hrel hrel u' y)
    rw [dif_neg h1, dif_neg h2]

/-- The intersection numbers of a graph whose distance relations form a scheme (with nonempty
relations) do not depend on the base vertex. -/
theorem intersectionNumbersIndependent_of_hrel
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ))
    (hnd : ∀ i, ∃ x y, Y.scheme.rel i x y) : IntersectionNumbersIndependent G := by
  intro x x' j
  refine ⟨?_, ?_, ?_⟩
  · refine Y.sphereConst_congr hrel hnd (f := fun u y => bnum G u y j) (fun u y u' y' h => ?_) x x' j
    rw [bnum_eq_pathCount, bnum_eq_pathCount, Y.pathCount_congr hrel _ _ h]
  · refine Y.sphereConst_congr hrel hnd (f := fun u y => anum G u y j) (fun u y u' y' h => ?_) x x' j
    rw [anum_eq_pathCount, anum_eq_pathCount, Y.pathCount_congr hrel _ _ h]
  · refine Y.sphereConst_congr hrel hnd (f := fun u y => cnum G u y j) (fun u y u' y' h => ?_) x x' j
    rw [cnum_eq_pathCount, cnum_eq_pathCount, Y.pathCount_congr hrel _ _ h]

/-- The `i`-th association matrix of a distance scheme is the `i`-th distance matrix. -/
theorem A_eq_distMatrix
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ))
    (i : Fin (D + 1)) : Y.A i = distMatrix (𝕜 := ℂ) G i := by
  ext u v
  rw [Y.A_apply, distMatrix_apply]
  exact if_congr (hrel i u v) rfl rfl

/-- The dual eigenvalues `q_j(i)` are real when the `Eⱼ` are Hermitian and the relations are
nonempty. -/
theorem qcoef_conj (hherm : ∀ j, (Y.E j)ᴴ = Y.E j) (hnd : ∀ i, ∃ x y, Y.scheme.rel i x y)
    (j i : Fin (D + 1)) : (starRingEnd ℂ) (Y.qcoef j i) = Y.qcoef j i := by
  obtain ⟨u, v, huv⟩ := hnd i
  have hX : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨u⟩).ne'
  have h := Y.r2e_E_apply_of_rel (j := j) huv
  have hq : Y.qcoef j i = (Fintype.card X : ℂ) * Y.E j u v := by
    rw [h, ← mul_assoc, mul_one_div_cancel hX, one_mul]
  rw [hq, map_mul, Complex.conj_natCast, Y.r2d_E_conj hherm]

theorem qcoef_re (hherm : ∀ j, (Y.E j)ᴴ = Y.E j) (hnd : ∀ i, ∃ x y, Y.scheme.rel i x y)
    (j i : Fin (D + 1)) : ((Y.qcoef j i).re : ℂ) = Y.qcoef j i :=
  Complex.conj_eq_iff_re.mp (Y.qcoef_conj hherm hnd j i)

/-- **The `DRGData` of a distance scheme** (the bridge from the scheme idiom of chapters
17–27 to the graph idiom of chapters 28–40): base vertex `x`, diameter `D ≥ 3`, and dual
eigenvalues `θ*_h = q₁(h)` (real parts; they are real by `qcoef_re`). -/
def toDRGData (hconn : G.Connected)
    (hrel : ∀ (i : Fin (D + 1)) (u v : X), Y.scheme.rel i u v ↔ G.dist u v = (i : ℕ))
    (hnd : ∀ i, ∃ x y, Y.scheme.rel i x y) (x : X) (hD : 3 ≤ D) : DRGData G x D where
  connected := hconn
  drg := Y.isDistanceRegular_of_hrel hrel
  diam y := Y.dist_le_of_hrel hrel x y
  diamAll := Y.dist_le_of_hrel hrel
  diamExact := by
    obtain ⟨u, v, h⟩ := hnd (Fin.last D)
    exact ⟨u, v, by rw [(hrel _ u v).mp h, Fin.val_last]⟩
  hD := hD
  thetaStar h := (Y.qcoef 1 h).re

end SchemeData

/-! ## Lemma 19.1 (iv), second half: `Eᵢᵀ = E_î` -/

namespace AssociationScheme

variable {D : ℕ} (Y : AssociationScheme X D) (hnd : ∀ i, ∃ x y, Y.rel i x y)

/-- `Aᵢᵀ = A_{i'}` (Definition 17.2 (iii')). -/
theorem assocMatrix_transpose_mem (i : Fin (D + 1)) :
    ∃ j, (Y.assocMatrix i)ᵀ = Y.assocMatrix j := by
  obtain ⟨j, hj⟩ := Y.rel_symm i
  refine ⟨j, ?_⟩
  ext x y
  rw [Matrix.transpose_apply, assocMatrix_apply, assocMatrix_apply, hj y x]

/-- The Bose–Mesner algebra is closed under transposition. -/
theorem transpose_mem_boseMesner {B : Matrix X X ℂ} (hB : B ∈ Y.boseMesnerSubmodule) :
    Bᵀ ∈ Y.boseMesnerSubmodule := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hB
  rw [Matrix.transpose_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Matrix.transpose_smul]
  obtain ⟨j, hj⟩ := Y.assocMatrix_transpose_mem i
  rw [hj]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- `Eⱼ B` is a multiple of `Eⱼ` for every `B` in the Bose–Mesner algebra. -/
theorem primIdem_mul_mem (j : Fin (D + 1)) {B : Matrix X X ℂ} (hB : B ∈ Y.boseMesnerSubmodule) :
    ∃ c : ℂ, Y.primIdem hnd j * B = c • Y.primIdem hnd j := by
  rw [← Y.primIdem_span hnd] at hB
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hB
  refine ⟨c j, ?_⟩
  rw [Matrix.mul_sum, Finset.sum_eq_single j]
  · rw [Matrix.mul_smul, Y.primIdem_mul hnd, if_pos rfl]
  · intro k _ hk
    rw [Matrix.mul_smul, Y.primIdem_mul hnd, if_neg (Ne.symm hk), smul_zero]
  · simp

/-- **Lemma 19.1 (iv)**, second half (`primitive-idempotents`): the transpose of a primitive
idempotent is again a primitive idempotent, `Eᵢᵀ = E_î`.  (The first half,
`Eᵢᵀ = \overline{Eᵢ}`, is `primIdem_star`.)  Stated for any commutative scheme with nonempty
relations; for a symmetric scheme `î = i` (`SchemeData.r2d_E_transpose`). -/
theorem primIdem_transpose (i : Fin (D + 1)) : ∃ j, (Y.primIdem hnd i)ᵀ = Y.primIdem hnd j := by
  set F := (Y.primIdem hnd i)ᵀ with hFdef
  have hFmem : F ∈ Y.boseMesnerSubmodule := Y.transpose_mem_boseMesner (Y.primIdem_mem hnd i)
  have hFne : F ≠ 0 := by
    intro h
    apply Y.primIdem_ne hnd i
    rw [← Matrix.transpose_transpose (Y.primIdem hnd i), ← hFdef, h, Matrix.transpose_zero]
  have hFF : F * F = F := by
    rw [hFdef, ← Matrix.transpose_mul, Y.primIdem_idem hnd]
  have hmem' := hFmem
  rw [← Y.primIdem_span hnd] at hmem'
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem'
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hFne
    rw [← hc]
    simp [hall]
  refine ⟨j, ?_⟩
  -- `Eⱼ F = c_j Eⱼ`
  have h1 : Y.primIdem hnd j * F = c j • Y.primIdem hnd j := by
    rw [← hc, Matrix.mul_sum, Finset.sum_eq_single j]
    · rw [Matrix.mul_smul, Y.primIdem_mul hnd, if_pos rfl]
    · intro k _ hk
      rw [Matrix.mul_smul, Y.primIdem_mul hnd, if_neg (Ne.symm hk), smul_zero]
    · simp
  -- transpose: `Eᵢ Eⱼᵀ = c_j Eⱼᵀ`
  have h2 : Y.primIdem hnd i * (Y.primIdem hnd j)ᵀ = c j • (Y.primIdem hnd j)ᵀ := by
    have := congrArg Matrix.transpose h1
    rwa [Matrix.transpose_mul, hFdef, Matrix.transpose_transpose, Matrix.transpose_smul] at this
  obtain ⟨d, hd⟩ := Y.primIdem_mul_mem hnd i
    (Y.transpose_mem_boseMesner (Y.primIdem_mem hnd j))
  -- `Eⱼᵀ = (d / c_j) Eᵢ`, so `Eⱼ = t F`
  set t := d / c j with ht
  have h3 : Y.primIdem hnd j = t • F := by
    have h4 : (Y.primIdem hnd j)ᵀ = t • Y.primIdem hnd i := by
      rw [h2] at hd
      rw [ht, div_eq_inv_mul, mul_smul, ← hd, smul_smul, inv_mul_cancel₀ hj, one_smul]
    rw [← Matrix.transpose_transpose (Y.primIdem hnd j), h4, Matrix.transpose_smul]
  have ht0 : t ≠ 0 := by
    intro h0
    apply Y.primIdem_ne hnd j
    rw [h3, h0, zero_smul]
  have ht1 : t = 1 := by
    have hidem := Y.primIdem_idem hnd j
    rw [h3, Matrix.smul_mul, Matrix.mul_smul, hFF, smul_smul] at hidem
    have h5 : (t * t - t) • F = 0 := by rw [sub_smul, hidem, sub_self]
    rcases smul_eq_zero.1 h5 with h | h
    · have : t * (t - 1) = 0 := by rw [mul_sub, mul_one]; exact h
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' ht0
      · exact sub_eq_zero.1 h'
    · exact absurd h hFne
  rw [h3, ht1, one_smul]

end AssociationScheme

/-! ## Lemmas 20.2 (ii), 20.4, 21.1 (i)–(iii), 22.1, 23.1 (iv); Definition 23.2 -/

namespace SchemeData

variable {D : ℕ} (Y : SchemeData X D)

/-- **Lemma 20.2 (ii)** (`phijqhij`), symmetric case (`i' = i`):
`k_h p^h_{ij} = k_j p^j_{ih} = k_i p^i_{hj}`.  The first equality is `p_symmetry`; the second
is added here. -/
theorem kval_mul_p_eq (hX : 0 < Fintype.card X) (h i j : Fin (D + 1)) :
    Y.kval h * Y.scheme.p h i j = Y.kval j * Y.scheme.p j i h ∧
      Y.kval h * Y.scheme.p h i j = Y.kval i * Y.scheme.p i h j := by
  have e1 := (Y.p_symmetry hX).2 i j h
  have e2 := (Y.p_symmetry hX).2 j i h
  rw [Y.scheme.p_comm h j i, Y.scheme.p_comm i j h] at e2
  exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩

/-- **Lemma 20.4 (i)** (`vector-function-product`), symmetric case (`ĵ = j`):
`A*ⱼ(x) v = |X| (Eⱼ x̂ ∘ v)`. -/
theorem dualA_mulVec (x : X) (j : Fin (D + 1)) (v : X → ℂ) :
    Y.dualA x j *ᵥ v
      = (Fintype.card X : ℂ) • circleMul (Y.E j *ᵥ Pi.single x 1) v := by
  have hcard := r2e_card_ne_zero x
  have h1 : Y.dualA x j = (Fintype.card X : ℂ) • diagonal (fun z => Y.E j z x) := by
    rw [r2e_diagonal_col_eq Y x j, smul_smul, mul_one_div_cancel hcard, one_smul]
  rw [h1, Matrix.smul_mulVec, r2e_col, r2e_circleMul_eq_diagonal]

/-- `Eₕ (Eᵢa ∘ Eⱼb) = 0` when `q^h_{ij} = 0` (the claim in the proof of Lemma 20.4 (ii)). -/
theorem E_mulVec_circleMul_eq_zero (hne : ∀ j, Y.E j ≠ 0) {i j h : Fin (D + 1)}
    (hq : Y.krein i j h = 0) (a b : X → ℂ) :
    Y.E h *ᵥ circleMul (Y.E i *ᵥ a) (Y.E j *ᵥ b) = 0 := by
  have hX := Y.card_pos_of_E_ne_zero hne
  have hherm := Y.E_herm_of_ne hne
  have hq' : Y.krein h j i = 0 := by
    rw [Y.r2d_krein_swap hX hne h j i, Y.r2d_krein_zero_perm hX hne j h i,
      Y.r2d_krein_swap hX hne j i h]
    exact hq
  have hstep : ∀ c : X, Y.E h * Y.dualA c i * Y.E j = 0 :=
    fun c => r2d_krein_zero_implies Y hX hherm c h i j hq'
  have hdiag : Matrix.diagonal (Y.E i *ᵥ a)
      = ∑ c, (a c * (1 / (Fintype.card X : ℂ))) • Y.dualA c i := by
    have hdiag1 : Matrix.diagonal (Y.E i *ᵥ a)
        = ∑ c, a c • Matrix.diagonal (fun z => Y.E i z c) := by
      ext z z'
      simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hz : z = z'
      · subst hz
        simp only [if_true, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun c _ => mul_comm _ _
      · simp only [ite_eq_right hz, if_neg hz, mul_zero, Finset.sum_const_zero]
    rw [hdiag1]
    exact Finset.sum_congr rfl fun c _ => by rw [r2e_diagonal_col_eq Y c i, smul_smul]
  have hzero : (∑ c, (a c * (1 / (Fintype.card X : ℂ))) •
      (Y.E h * Y.dualA c i * Y.E j)) = 0 := by
    rw [Finset.sum_congr rfl (fun c (_ : c ∈ Finset.univ) => by rw [hstep c, smul_zero])]
    simp
  calc Y.E h *ᵥ circleMul (Y.E i *ᵥ a) (Y.E j *ᵥ b)
      = (Y.E h * Matrix.diagonal (Y.E i *ᵥ a)) *ᵥ (Y.E j *ᵥ b) := by
        rw [r2e_circleMul_eq_diagonal, Matrix.mulVec_mulVec]
    _ = (∑ c, (a c * (1 / (Fintype.card X : ℂ))) • (Y.E h * Y.dualA c i)) *ᵥ (Y.E j *ᵥ b) := by
        rw [hdiag, Matrix.mul_sum]
        simp only [Matrix.mul_smul]
    _ = (∑ c, (a c * (1 / (Fintype.card X : ℂ))) • (Y.E h * Y.dualA c i * Y.E j)) *ᵥ b := by
        rw [Matrix.mulVec_mulVec, Matrix.sum_mul]
        simp only [Matrix.smul_mul]
    _ = 0 := by rw [hzero, zero_mulVec]

/-- **Lemma 20.4 (ii)** (`vector-function-product`), symmetric case:
`EᵢV ∘ EⱼV ⊆ ∑_{h : q^h_{ij} ≠ 0} EₕV`, written as a decomposition of `u ∘ v` into components
`wₕ ∈ EₕV` that vanish whenever `q^h_{ij} = 0`.  Hypothesis `hne` (all `Eₕ ≠ 0`); `hherm` is
derived from it (`E_herm_of_ne`). -/
theorem circleMul_mem_sum_eigenspace (hne : ∀ j, Y.E j ≠ 0) {i j : Fin (D + 1)}
    {u v : X → ℂ} (hu : u ∈ Y.eigenspace i) (hv : v ∈ Y.eigenspace j) :
    ∃ w : Fin (D + 1) → (X → ℂ), (∀ h, w h ∈ Y.eigenspace h) ∧
      (∀ h, Y.krein i j h = 0 → w h = 0) ∧ circleMul u v = ∑ h, w h := by
  obtain ⟨a, rfl⟩ := (r2e_mem_eigenspace Y).mp hu
  obtain ⟨b, rfl⟩ := (r2e_mem_eigenspace Y).mp hv
  refine ⟨fun h => Y.E h *ᵥ circleMul (Y.E i *ᵥ a) (Y.E j *ᵥ b),
    fun h => (r2e_mem_eigenspace Y).mpr ⟨_, rfl⟩,
    fun h hq => Y.E_mulVec_circleMul_eq_zero hne hq a b, ?_⟩
  rw [← Matrix.sum_mulVec, Y.E_sum, Matrix.one_mulVec]

/-- The span `Span(v ∘ w ∣ v ∈ EᵢV, w ∈ EⱼV)`, written `EᵢV ∘ EⱼV` in the notes. -/
def circSpan (i j : Fin (D + 1)) : Submodule ℂ (X → ℂ) :=
  Submodule.span ℂ {w | ∃ u ∈ Y.eigenspace i, ∃ v ∈ Y.eigenspace j, w = circleMul u v}

/-- **Lemma 20.4 (ii)**, span form: `Eₕ(EᵢV ∘ EⱼV) = 0` when `q^h_{ij} = 0`. -/
theorem map_circSpan_eq_bot (hne : ∀ j, Y.E j ≠ 0) {i j h : Fin (D + 1)}
    (hq : Y.krein i j h = 0) : (Y.circSpan i j).map (Y.E h).mulVecLin = ⊥ := by
  rw [eq_bot_iff, Submodule.map_le_iff_le_comap, circSpan, Submodule.span_le]
  rintro w ⟨u, hu, v, hv, rfl⟩
  obtain ⟨a, rfl⟩ := (r2e_mem_eigenspace Y).mp hu
  obtain ⟨b, rfl⟩ := (r2e_mem_eigenspace Y).mp hv
  simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_bot, Matrix.mulVecLin_apply]
  exact Y.E_mulVec_circleMul_eq_zero hne hq a b

/-- **Lemma 20.4 (iii)** (`vector-function-product`): `Eₕ(EᵢV ∘ EⱼV) = EₕV` when
`q^h_{ij} ≠ 0`.  Only `|X| > 0` is needed. -/
theorem map_circSpan_eq (hX : 0 < Fintype.card X) {i j h : Fin (D + 1)}
    (hq : Y.krein i j h ≠ 0) : (Y.circSpan i j).map (Y.E h).mulVecLin = Y.eigenspace h := by
  have hcard : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hX.ne'
  refine le_antisymm (LinearMap.map_le_range) ?_
  rintro _ ⟨c, rfl⟩
  -- `∑_y c_y (Eᵢŷ ∘ Eⱼŷ) = (Eᵢ ∘ Eⱼ) c`
  set s : X → ℂ := ∑ y, c y • circleMul (Y.E i *ᵥ Pi.single y 1) (Y.E j *ᵥ Pi.single y 1)
    with hs
  have hsmem : s ∈ Y.circSpan i j :=
    Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, (r2e_mem_eigenspace Y).mpr ⟨_, rfl⟩, _, (r2e_mem_eigenspace Y).mpr ⟨_, rfl⟩, rfl⟩)
  have hs' : s = (fun x y => Y.E i x y * Y.E j x y) *ᵥ c := by
    funext z
    simp only [hs, Finset.sum_apply, Pi.smul_apply, r2e_col, circleMul, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hEs : Y.E h *ᵥ s = ((1 / (Fintype.card X : ℂ)) * Y.krein i j h) • (Y.E h *ᵥ c) := by
    rw [hs', Y.hadamard i j, Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.mul_sum,
      Finset.sum_eq_single h]
    · rw [Matrix.mul_smul, Y.E_idem, Matrix.smul_mulVec, Matrix.smul_mulVec,
        smul_smul]
    · intro k _ hk
      rw [Matrix.mul_smul, Y.E_orth h k (Ne.symm hk), smul_zero]
    · simp
  refine ⟨((1 / (Fintype.card X : ℂ)) * Y.krein i j h)⁻¹ • s,
    Submodule.smul_mem _ _ hsmem, ?_⟩
  rw [LinearMap.map_smul, Matrix.mulVecLin_apply, hEs, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero (one_div_ne_zero hcard) hq), one_smul, Matrix.mulVecLin_apply]

/-- The Norton product `v ∗ w = Eⱼ(v ∘ w)` of Lemma 21.1. -/
def nortonMul (j : Fin (D + 1)) (v w : X → ℂ) : X → ℂ := Y.E j *ᵥ circleMul v w

/-- The Norton product takes values in `EⱼV`. -/
theorem nortonMul_mem (j : Fin (D + 1)) (v w : X → ℂ) : Y.nortonMul j v w ∈ Y.eigenspace j :=
  (r2e_mem_eigenspace Y).mpr ⟨_, rfl⟩

/-- **Lemma 21.1 (i)** (`norton-algebra`): `v ∗ w = w ∗ v` (for all `v, w ∈ V`, in particular
on `EⱼV`). -/
theorem nortonMul_comm (j : Fin (D + 1)) (v w : X → ℂ) : Y.nortonMul j v w = Y.nortonMul j w v := by
  unfold nortonMul circleMul
  congr 1
  funext z
  exact mul_comm _ _

/-- **Lemma 21.1 (ii)**: `v ∗ (w + w') = v ∗ w + v ∗ w'`. -/
theorem nortonMul_add (j : Fin (D + 1)) (v w w' : X → ℂ) :
    Y.nortonMul j v (w + w') = Y.nortonMul j v w + Y.nortonMul j v w' := by
  unfold nortonMul
  rw [← Matrix.mulVec_add]
  congr 1
  funext z
  simp only [circleMul, Pi.add_apply]
  ring

/-- **Lemma 21.1 (iii)**: `(αv) ∗ w = α(v ∗ w)`. -/
theorem nortonMul_smul (j : Fin (D + 1)) (α : ℂ) (v w : X → ℂ) :
    Y.nortonMul j (α • v) w = α • Y.nortonMul j v w := by
  unfold nortonMul
  rw [← Matrix.mulVec_smul]
  congr 1
  funext z
  simp only [circleMul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Linear independence of the `Eₕ` used as coefficient comparison. -/
theorem coeff_eq_of_sum_E_eq (hne : ∀ j, Y.E j ≠ 0) {c d : Fin (D + 1) → ℂ}
    (h : ∑ k, c k • Y.E k = ∑ k, d k • Y.E k) : c = d := by
  have hli := Fintype.linearIndependent_iff.mp (Y.linearIndependent_E hne) (fun k => c k - d k)
  funext k
  have : c k - d k = 0 := hli (by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]) k
  exact sub_eq_zero.mp this

/-- **Lemma 22.1 (i)** (`phijqhij2`): `p^h_{0j} = p^h_{j0} = δ_{hj}` (for a relation `R_h` that
is nonempty; the scheme axioms do not constrain `p^h_{ij}` otherwise). -/
theorem p_zero_left (h j : Fin (D + 1)) (hh : ∃ x y, Y.scheme.rel h x y) :
    Y.scheme.p h 0 j = (if h = j then 1 else 0) ∧ Y.scheme.p h j 0 = (if h = j then 1 else 0) := by
  obtain ⟨x, y, hxy⟩ := hh
  have key : Y.scheme.p h 0 j = if h = j then 1 else 0 := by
    rw [← Y.scheme.p_spec h 0 j x y hxy]
    have hfil : (Finset.univ.filter fun z => Y.scheme.rel 0 x z ∧ Y.scheme.rel j z y)
        = if Y.scheme.rel j x y then {x} else ∅ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Y.scheme.rel_zero]
      by_cases hj : Y.scheme.rel j x y
      · simp only [hj, if_true, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, -⟩; rfl
        · rintro rfl; exact ⟨rfl, hj⟩
      · simp only [hj, if_false, Finset.notMem_empty, iff_false, not_and]
        rintro rfl; exact hj
    rw [hfil]
    by_cases hhj : h = j
    · subst hhj; simp [hxy]
    · have : ¬ Y.scheme.rel j x y := fun hj => hhj (Y.rel_unique hxy hj)
      simp [this, hhj]
  exact ⟨key, by rw [Y.scheme.p_comm]; exact key⟩

/-- **Lemma 22.1 (ii)** (`phijqhij2`): `p^0_{ij} = δ_{ij'}kᵢ`; here the scheme is symmetric, so
`j' = j`.  Needs `X ≠ ∅` (otherwise the `p^0_{ij}` are unconstrained). -/
theorem p_zero_eq (hX : 0 < Fintype.card X) (i j : Fin (D + 1)) :
    Y.scheme.p 0 i j = if i = j then Y.kval i else 0 := by
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl]; rfl
  · rw [if_neg hij]
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp hX
    rw [← Y.scheme.p_spec 0 i j x x ((Y.scheme.rel_zero x x).2 rfl), Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    rintro z - ⟨h1, h2⟩
    exact hij (Y.rel_unique h1 ((Y.symm j z x).mp h2))

/-- **Lemma 22.1 (v)**: `∑ⱼ p^h_{ij} = kᵢ` (for a nonempty relation `R_h`). -/
theorem sum_p_eq_kval (h i : Fin (D + 1)) (hh : ∃ x y, Y.scheme.rel h x y) :
    ∑ j, Y.scheme.p h i j = Y.kval i := by
  obtain ⟨x, y, hxy⟩ := hh
  rw [← Y.card_rel_row i x]
  simp_rw [← Y.scheme.p_spec h i _ x y hxy, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  obtain ⟨k, hk, hku⟩ := Y.scheme.rel_total z y
  rw [Finset.sum_eq_single k]
  · by_cases hz : Y.scheme.rel i x z <;> simp [hz, hk]
  · intro m _ hm
    have : ¬ Y.scheme.rel m z y := fun h' => hm (hku m h')
    simp [this]
  · simp

/-- **Lemma 22.1 (iii)**: `q^h_{0j} = q^h_{j0} = δ_{hj}`. -/
theorem krein_zero_left (hne : ∀ j, Y.E j ≠ 0)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ)) (j h : Fin (D + 1)) :
    Y.krein 0 j h = (if h = j then 1 else 0) ∧ Y.krein j 0 h = (if h = j then 1 else 0) := by
  have hX := Y.card_pos_of_E_ne_zero hne
  have hcard : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hX.ne'
  have hEj : Y.E j = ∑ k, (if k = j then (1 : ℂ) else 0) • Y.E k := by
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl, one_smul]
    · intro k _ hk; rw [if_neg hk, zero_smul]
    · simp
  have hcancel : ∀ c : Fin (D + 1) → ℂ,
      (1 / (Fintype.card X : ℂ)) • Y.E j = (1 / (Fintype.card X : ℂ)) • ∑ k, c k • Y.E k →
      c = fun k => if k = j then 1 else 0 := by
    intro c hc
    have hc' : Y.E j = ∑ k, c k • Y.E k := by
      have := congrArg (fun M => (Fintype.card X : ℂ) • M) hc
      simpa only [smul_smul, mul_one_div_cancel hcard, one_smul] using this
    exact (Y.coeff_eq_of_sum_E_eq hne (hc'.symm.trans hEj))
  have hl : (fun x y => Y.E 0 x y * Y.E j x y) = (1 / (Fintype.card X : ℂ)) • Y.E j := by
    funext x y; rw [hE0]; simp [allOne]
  have hr : (fun x y => Y.E j x y * Y.E 0 x y) = (1 / (Fintype.card X : ℂ)) • Y.E j := by
    funext x y; rw [hE0]; simp [allOne, mul_comm]
  have e1 := hcancel _ ((hl.symm.trans (Y.hadamard 0 j)))
  have e2 := hcancel _ ((hr.symm.trans (Y.hadamard j 0)))
  exact ⟨congrFun e1 h, congrFun e2 h⟩

/-- **Lemma 22.1 (iv)**: `q^0_{ij} = δ_{ij} mᵢ` (symmetric case, `î = i`). -/
theorem krein_zero_right (hne : ∀ j, Y.E j ≠ 0)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ)) (i j : Fin (D + 1)) :
    Y.krein i j 0 = if i = j then (Y.mult i : ℂ) else 0 := by
  have hX := Y.card_pos_of_E_ne_zero hne
  have hcard : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hX.ne'
  set N : Matrix X X ℂ := fun x y => Y.E i x y * Y.E j x y with hN
  -- `tr(E₀ N) = |X|⁻¹ q^0_{ij} tr E₀ = |X|⁻¹ q^0_{ij}`
  have htrE0 : (Y.E 0).trace = 1 := by
    rw [hE0, Matrix.trace_smul]
    simp [Matrix.trace, allOne, hcard]
  have h1 : (Y.E 0 * N).trace = (1 / (Fintype.card X : ℂ)) * Y.krein i j 0 := by
    rw [hN, Y.hadamard i j, Matrix.mul_smul, Matrix.mul_sum, Finset.sum_eq_single 0]
    · rw [Matrix.mul_smul, Y.E_idem, Matrix.trace_smul, Matrix.trace_smul, htrE0, smul_eq_mul,
        smul_eq_mul, mul_one]
    · intro k _ hk
      rw [Matrix.mul_smul, Y.E_orth 0 k (Ne.symm hk), smul_zero]
    · simp
  -- `tr(E₀ N) = |X|⁻¹ ∑_{x,y} N x y = |X|⁻¹ tr(Eᵢ Eⱼ)`
  have h2 : (Y.E 0 * N).trace = (1 / (Fintype.card X : ℂ)) * (Y.E i * Y.E j).trace := by
    rw [hE0, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, allOne, one_mul, hN]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← r2d_E_transpose Y j, Matrix.transpose_apply, r2d_E_transpose Y j]
    simp [allOne]
  have h3 : Y.krein i j 0 = (Y.E i * Y.E j).trace := by
    have := h1.symm.trans h2
    exact mul_left_cancel₀ (one_div_ne_zero hcard) this
  rw [h3]
  by_cases hij : i = j
  · subst hij; rw [Y.E_idem, if_pos rfl, r2d_trace_E]
  · rw [Y.E_orth i j hij, Matrix.trace_zero, if_neg hij]

/-- **Lemma 22.1 (vi)**: `∑ⱼ q^h_{ij} = mᵢ`. -/
theorem sum_krein_eq_mult (hne : ∀ j, Y.E j ≠ 0) (i h : Fin (D + 1)) :
    ∑ j, Y.krein i j h = (Y.mult i : ℂ) := by
  have hX := Y.card_pos_of_E_ne_zero hne
  have hcard : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hX.ne'
  -- `∑ⱼ Eᵢ ∘ Eⱼ = Eᵢ ∘ I = |X|⁻¹ mᵢ I`
  have hdiag : ∀ x : X, Y.E i x x = (1 / (Fintype.card X : ℂ)) * (Y.mult i : ℂ) := by
    intro x
    rw [r2e_E_apply_of_rel Y ((Y.scheme.rel_zero x x).2 rfl), qcoef_zero_col Y hX]
  have hsum : ∑ j, (fun x y => Y.E i x y * Y.E j x y : Matrix X X ℂ)
      = ((1 / (Fintype.card X : ℂ)) * (Y.mult i : ℂ)) • ∑ k, Y.E k := by
    rw [Y.E_sum]
    ext x y
    have hs : ∑ j, Y.E j x y = (1 : Matrix X X ℂ) x y := by
      rw [← Matrix.sum_apply, Y.E_sum]
    have hl : (∑ j, (fun x y => Y.E i x y * Y.E j x y : Matrix X X ℂ)) x y
        = Y.E i x y * ∑ j, Y.E j x y := by
      rw [Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    rw [hl, hs, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp [hdiag]
    · simp [hxy]
  have hsum' : ∑ j, (fun x y => Y.E i x y * Y.E j x y : Matrix X X ℂ)
      = (1 / (Fintype.card X : ℂ)) • ∑ k, (∑ j, Y.krein i j k) • Y.E k := by
    rw [Finset.sum_congr rfl fun j _ => Y.hadamard i j]
    simp only [Finset.smul_sum, Finset.sum_smul]
    exact Finset.sum_comm
  have hfin : ∑ k, (∑ j, Y.krein i j k) • Y.E k = ∑ k, (Y.mult i : ℂ) • Y.E k := by
    have h2 : (1 / (Fintype.card X : ℂ)) • ∑ k, (∑ j, Y.krein i j k) • Y.E k
        = (1 / (Fintype.card X : ℂ)) • ∑ k, (Y.mult i : ℂ) • Y.E k := by
      rw [← hsum', hsum, ← Finset.smul_sum, smul_smul]
    exact smul_right_injective _ (one_div_ne_zero hcard) h2
  exact congrFun (Y.coeff_eq_of_sum_E_eq hne hfin) h

/-- Columns of `Eⱼ` at `R_i`-related points agree iff `qⱼ(i) = qⱼ(0)`. -/
theorem col_eq_iff (hne : ∀ j, Y.E j ≠ 0) (j : Fin (D + 1)) {i : Fin (D + 1)} {x y : X}
    (hxy : Y.scheme.rel i x y) :
    Y.E j *ᵥ Pi.single x 1 = Y.E j *ᵥ Pi.single y 1 ↔ Y.qcoef j i = Y.qcoef j 0 := by
  have hX := Y.card_pos_of_E_ne_zero hne
  have hcard : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hX.ne'
  have hherm := Y.E_herm_of_ne hne
  have hyx : Y.scheme.rel i y x := (Y.symm i x y).mp hxy
  have exx : Y.E j x x = (1 / (Fintype.card X : ℂ)) * Y.qcoef j 0 :=
    r2e_E_apply_of_rel Y ((Y.scheme.rel_zero x x).2 rfl)
  have eyy : Y.E j y y = (1 / (Fintype.card X : ℂ)) * Y.qcoef j 0 :=
    r2e_E_apply_of_rel Y ((Y.scheme.rel_zero y y).2 rfl)
  have exy : Y.E j x y = (1 / (Fintype.card X : ℂ)) * Y.qcoef j i := r2e_E_apply_of_rel Y hxy
  have eyx : Y.E j y x = (1 / (Fintype.card X : ℂ)) * Y.qcoef j i := r2e_E_apply_of_rel Y hyx
  rw [r2e_col, r2e_col]
  constructor
  · intro h
    have := congrFun h x
    rw [exx, exy] at this
    exact (mul_left_cancel₀ (one_div_ne_zero hcard) this).symm
  · intro hq
    have hconj : ∀ a b : X, starRingEnd ℂ (Y.E j a b) = Y.E j b a := by
      intro a b
      have := congrFun (congrFun (hherm j) b) a
      rwa [Matrix.conjTranspose_apply] at this
    set f : X → ℂ := fun z => Y.E j z x - Y.E j z y with hf
    have hsum : ∑ z, starRingEnd ℂ (f z) * f z = 0 := by
      have e : ∑ z, starRingEnd ℂ (f z) * f z
          = (Y.E j * Y.E j) x x - (Y.E j * Y.E j) x y - (Y.E j * Y.E j) y x
            + (Y.E j * Y.E j) y y := by
        simp only [hf, map_sub, hconj, Matrix.mul_apply, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [e, Y.E_idem, exx, eyy, exy, eyx, hq]
      ring
    have hsum' : ∑ z, Complex.normSq (f z) = 0 := by
      have : (∑ z, (Complex.normSq (f z) : ℂ)) = 0 := by
        rw [← hsum]
        exact Finset.sum_congr rfl fun z _ => by rw [Complex.normSq_eq_conj_mul_self]
      exact_mod_cast this
    funext z
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => Complex.normSq_nonneg (f z))).mp
      hsum' z (Finset.mem_univ z)
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hz)

/-- **Lemma 23.1 (iv)** (`rep-of-scheme`): the representation `x ↦ Eⱼx̂` is nondegenerate
(injective, Definition 23.1) iff `qⱼ(i) ≠ qⱼ(0)` for `1 ≤ i ≤ D`.  Hypothesis `hne` (all
`Eₖ ≠ 0`), which also makes every relation nonempty. -/
theorem injective_col_iff (hne : ∀ j, Y.E j ≠ 0) (j : Fin (D + 1)) :
    Function.Injective (fun x : X => Y.E j *ᵥ Pi.single x 1) ↔
      ∀ i : Fin (D + 1), i ≠ 0 → Y.qcoef j i ≠ Y.qcoef j 0 := by
  constructor
  · intro hinj i hi hq
    obtain ⟨x, y, hxy⟩ := Y.rel_exists_of_E_ne_zero hne i
    have hxy' : x ≠ y := fun h => hi (Y.rel_unique hxy ((Y.scheme.rel_zero x y).2 h))
    exact hxy' (hinj ((Y.col_eq_iff hne j hxy).2 hq))
  · intro hq x y h
    obtain ⟨i, hi, -⟩ := Y.scheme.rel_total x y
    by_contra hne'
    have hi0 : i ≠ 0 := fun h0 => hne' ((Y.scheme.rel_zero x y).1 (h0 ▸ hi))
    exact hq i hi0 ((Y.col_eq_iff hne j hi).1 h)

/-- **Definition 23.2** (`equivalence-of-representation`): representations with Gram matrices
`E`, `E'` are equivalent when `E' ∈ Span E`. -/
def RepEquivalent (E E' : Matrix X X ℂ) : Prop := E' ∈ Submodule.span ℂ {E}

theorem repEquivalent_iff (E E' : Matrix X X ℂ) :
    RepEquivalent E E' ↔ ∃ c : ℂ, c • E = E' := Submodule.mem_span_singleton

/-- Equivalence of (nonzero) representations is symmetric. -/
theorem RepEquivalent.symm {E E' : Matrix X X ℂ} (h : RepEquivalent E E') (hE' : E' ≠ 0) :
    RepEquivalent E' E := by
  obtain ⟨c, rfl⟩ := (repEquivalent_iff E E').1 h
  have hc : c ≠ 0 := by rintro rfl; exact hE' (zero_smul ℂ E)
  exact (repEquivalent_iff _ _).2 ⟨c⁻¹, by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]⟩

end SchemeData

/-! ## Lemma 18.1: `P`-polynomial (metric) symmetric schemes -/

/-- On a geodesic, `∂(x,y) = i + j` splits as `∂(x,z) = i`, `∂(z,y) = j`. -/
theorem exists_split_of_dist_eq {G : SimpleGraph X} (hG : G.Connected) {x y : X} {i j : ℕ}
    (hxy : G.dist x y = i + j) : ∃ z, G.dist x z = i ∧ G.dist z y = j := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
  have hlen : p.length = i + j := by rw [hp, hxy]
  have h1 : G.dist x (p.getVert i) ≤ i := by
    calc G.dist x (p.getVert i) ≤ (p.take i).length := SimpleGraph.dist_le _
      _ = min i p.length := SimpleGraph.Walk.take_length p i
      _ ≤ i := min_le_left _ _
  have h2 : G.dist (p.getVert i) y ≤ j := by
    have := SimpleGraph.dist_le (p.drop i)
    rw [SimpleGraph.Walk.drop_length, hlen] at this
    omega
  have h3 : G.dist x y ≤ G.dist x (p.getVert i) + G.dist (p.getVert i) y := hG.dist_triangle
  exact ⟨p.getVert i, by omega, by omega⟩

namespace AssociationScheme

variable {D : ℕ} (S : AssociationScheme X D)

/-- The graph `Γ = (X, R₁)` of a symmetric scheme (Lemma 18.1). -/
def relGraph (hsymm : S.IsSymmetric) : SimpleGraph X where
  Adj x y := x ≠ y ∧ S.rel 1 x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, (hsymm 1 _ _).1 h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem relGraph_adj_iff (hsymm : S.IsSymmetric) (hD : 1 ≤ D) (x y : X) :
    (S.relGraph hsymm).Adj x y ↔ S.rel 1 x y := by
  refine ⟨fun h => h.2, fun h => ⟨fun hxy => ?_, h⟩⟩
  subst hxy
  have h01 : (0 : Fin (D + 1)) = 1 := (S.rel_total x x).unique ((S.rel_zero x x).2 rfl) h
  have := congrArg Fin.val h01
  rw [SchemeData.one_val_of_le hD] at this
  exact absurd this (by simp)

/-- Condition (iii) of Lemma 18.1 on the intersection numbers `p^h_{ij}` (`P`-polynomial
triangle condition): `p^h_{ij} = 0` if one of `h, i, j` exceeds the sum of the other two, and
`p^h_{ij} ≠ 0` if one of them equals the sum of the other two. -/
def IsPTriangle : Prop :=
  (∀ h i j : Fin (D + 1), (i : ℕ) + (j : ℕ) < (h : ℕ) → S.p h i j = 0) ∧
    (∀ h i j : Fin (D + 1), (h : ℕ) + (j : ℕ) < (i : ℕ) → S.p h i j = 0) ∧
    (∀ h i j : Fin (D + 1), (h : ℕ) + (i : ℕ) < (j : ℕ) → S.p h i j = 0) ∧
    (∀ h i j : Fin (D + 1), (i : ℕ) + (j : ℕ) = (h : ℕ) → S.p h i j ≠ 0) ∧
    (∀ h i j : Fin (D + 1), (h : ℕ) + (j : ℕ) = (i : ℕ) → S.p h i j ≠ 0) ∧
    (∀ h i j : Fin (D + 1), (h : ℕ) + (i : ℕ) = (j : ℕ) → S.p h i j ≠ 0)

theorem exists_of_p_ne_zero {h i j : Fin (D + 1)} {x y : X} (hxy : S.rel h x y)
    (hp : S.p h i j ≠ 0) : ∃ z, S.rel i x z ∧ S.rel j z y := by
  rw [← S.p_spec h i j x y hxy] at hp
  obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hp)
  exact ⟨z, (Finset.mem_filter.1 hz).2⟩

theorem p_ne_zero_of_mem {h i j : Fin (D + 1)} {x y z : X} (hxy : S.rel h x y)
    (hxz : S.rel i x z) (hzy : S.rel j z y) : S.p h i j ≠ 0 := by
  rw [← S.p_spec h i j x y hxy]
  exact Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxz, hzy⟩)

/-- Under (iii), `(x,y) ∈ R_n` gives an `R₁`-walk of length `n`. -/
theorem walk_of_rel (hsymm : S.IsSymmetric) (hD : 1 ≤ D) (htri : S.IsPTriangle) :
    ∀ (n : ℕ) (hn : n < D + 1) (x y : X), S.rel ⟨n, hn⟩ x y →
      ∃ w : (S.relGraph hsymm).Walk x y, w.length = n := by
  intro n
  induction n with
  | zero =>
    intro hn x y h
    have : x = y := (S.rel_zero x y).1 (by simpa using h)
    subst this
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ n ih =>
    intro hn x y h
    have h1 : ((1 : Fin (D + 1)) : ℕ) = 1 := SchemeData.one_val_of_le hD
    have hp : S.p ⟨n + 1, hn⟩ ⟨n, by omega⟩ 1 ≠ 0 :=
      htri.2.2.2.1 _ _ _ (by simp only [h1])
    obtain ⟨z, hxz, hzy⟩ := S.exists_of_p_ne_zero h hp
    obtain ⟨w, hw⟩ := ih (by omega) x z hxz
    refine ⟨w.concat ((S.relGraph_adj_iff hsymm hD z y).2 hzy), ?_⟩
    rw [SimpleGraph.Walk.length_concat, hw]

/-- Under (iii), an `R₁`-walk of length `m` from `x` to `y` forces `(x,y) ∈ R_h` with `h ≤ m`. -/
theorem rel_le_of_walk (hsymm : S.IsSymmetric) (hD : 1 ≤ D) (htri : S.IsPTriangle) {x y : X}
    (w : (S.relGraph hsymm).Walk x y) : ∃ h : Fin (D + 1), (h : ℕ) ≤ w.length ∧ S.rel h x y := by
  induction w with
  | nil => exact ⟨0, by simp, (S.rel_zero _ _).2 rfl⟩
  | @cons u v y' hadj w ih =>
    obtain ⟨h, hh, hrel⟩ := ih
    obtain ⟨h', hh', -⟩ := S.rel_total u y'
    have h1 : ((1 : Fin (D + 1)) : ℕ) = 1 := SchemeData.one_val_of_le hD
    have hp : S.p h' 1 h ≠ 0 :=
      S.p_ne_zero_of_mem hh' ((S.relGraph_adj_iff hsymm hD u v).1 hadj) hrel
    have hle : (h' : ℕ) ≤ 1 + h := by
      by_contra hlt
      exact hp (htri.1 h' 1 h (by rw [h1]; omega))
    exact ⟨h', by rw [SimpleGraph.Walk.length_cons]; omega, hh'⟩

/-- Under (iii), the relations are the distance relations of `Γ = (X, R₁)`. -/
theorem rel_iff_dist_of_isPTriangle (hsymm : S.IsSymmetric) (hD : 1 ≤ D)
    (htri : S.IsPTriangle) (i : Fin (D + 1)) (x y : X) :
    S.rel i x y ↔ (S.relGraph hsymm).dist x y = i := by
  have key : ∀ (i : Fin (D + 1)) (x y : X), S.rel i x y → (S.relGraph hsymm).dist x y = i := by
    intro i x y h
    obtain ⟨w, hw⟩ := S.walk_of_rel hsymm hD htri i i.isLt x y (by simpa using h)
    have hle : (S.relGraph hsymm).dist x y ≤ i := hw ▸ SimpleGraph.dist_le w
    obtain ⟨w', hw'⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist
      (show (S.relGraph hsymm).Reachable x y from ⟨w⟩)
    obtain ⟨h', hh, hrel⟩ := S.rel_le_of_walk hsymm hD htri w'
    have : h' = i := (S.rel_total x y).unique hrel h
    subst this
    omega
  refine ⟨key i x y, fun hd => ?_⟩
  obtain ⟨h, hh, -⟩ := S.rel_total x y
  have : h = i := Fin.ext ((key h x y hh).symm.trans hd)
  exact this ▸ hh

theorem relGraph_connected_of_isPTriangle (hsymm : S.IsSymmetric) (hD : 1 ≤ D)
    (htri : S.IsPTriangle) [Nonempty X] : (S.relGraph hsymm).Connected := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨h, hh, -⟩ := S.rel_total x y
  obtain ⟨w, -⟩ := S.walk_of_rel hsymm hD htri h h.isLt x y (by simpa using hh)
  exact ⟨w⟩

/-- **Lemma 18.1 (iii) ⇒ (i)** (`dr-scheme`): if the intersection numbers satisfy the triangle
condition, then `Γ = (X, R₁)` is connected and distance-regular (with intersection numbers
independent of the base vertex), and `R_i = {(x,y) ∣ ∂(x,y) = i}`.  Hypotheses: `Y` symmetric,
relations nonempty (`hnd`, part of Definition 17.1), `D ≥ 1`. -/
theorem drScheme_of_isPTriangle (hsymm : S.IsSymmetric) (hnd : ∀ i, ∃ x y, S.rel i x y)
    (hD : 1 ≤ D) (htri : S.IsPTriangle) :
    (S.relGraph hsymm).Connected ∧ IsDistanceRegular (S.relGraph hsymm) ∧
      IntersectionNumbersIndependent (S.relGraph hsymm) ∧
      ∀ (i : Fin (D + 1)) (x y : X), S.rel i x y ↔ (S.relGraph hsymm).dist x y = i := by
  haveI : Nonempty X := by obtain ⟨x, -, -⟩ := hnd 0; exact ⟨x⟩
  have hrel := S.rel_iff_dist_of_isPTriangle hsymm hD htri
  exact ⟨S.relGraph_connected_of_isPTriangle hsymm hD htri,
    (SchemeData.ofScheme S hsymm hnd).isDistanceRegular_of_hrel hrel,
    (SchemeData.ofScheme S hsymm hnd).intersectionNumbersIndependent_of_hrel hrel hnd, hrel⟩

/-- **Lemma 18.1 (i) ⇒ (iii)** (`dr-scheme`): if `Γ = (X, R₁)` is connected and
`R_i = {(x,y) ∣ ∂(x,y) = i}`, then the triangle condition holds.  (Distance-regularity of
`Γ` is then automatic.)  Hypotheses: `Y` symmetric with nonempty relations. -/
theorem isPTriangle_of_rel_iff_dist (hsymm : S.IsSymmetric) (hnd : ∀ i, ∃ x y, S.rel i x y)
    {G : SimpleGraph X} (hG : G.Connected)
    (hrel : ∀ (i : Fin (D + 1)) (x y : X), S.rel i x y ↔ G.dist x y = i) : S.IsPTriangle := by
  set Y := SchemeData.ofScheme S hsymm hnd with hY
  have hX : 0 < Fintype.card X := S.card_pos_of_nonempty_rel hnd
  -- the "= sum" clause
  have c4 : ∀ h i j : Fin (D + 1), (i : ℕ) + (j : ℕ) = (h : ℕ) → S.p h i j ≠ 0 := by
    intro h i j hij
    obtain ⟨x, y, hxy⟩ := hnd h
    obtain ⟨z, hz1, hz2⟩ := exists_split_of_dist_eq hG (((hrel h x y).1 hxy).trans hij.symm)
    exact S.p_ne_zero_of_mem hxy ((hrel i x z).2 hz1) ((hrel j z y).2 hz2)
  have c5 : ∀ h i j : Fin (D + 1), (h : ℕ) + (j : ℕ) = (i : ℕ) → S.p h i j ≠ 0 := by
    intro h i j hij hp
    have e := (Y.kval_mul_p_eq hX h i j).2
    have hk : Y.kval i ≠ 0 := Y.kval_ne_zero_of_rel (hnd i)
    have hp' : S.p i h j ≠ 0 := c4 i h j hij
    change Y.kval h * S.p h i j = Y.kval i * S.p i h j at e
    rw [hp, mul_zero] at e
    exact Nat.mul_ne_zero hk hp' e.symm
  refine ⟨?_, ?_, ?_, c4, c5, fun h i j hij => by rw [S.p_comm]; exact c5 h j i hij⟩
  · intro h i j hij
    obtain ⟨x, y, hxy⟩ := hnd h
    rw [← S.p_spec h i j x y hxy, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro z - ⟨h1, h2⟩
    have t : G.dist x y ≤ G.dist x z + G.dist z y := hG.dist_triangle
    rw [(hrel h x y).1 hxy, (hrel i x z).1 h1, (hrel j z y).1 h2] at t
    omega
  · intro h i j hij
    obtain ⟨x, y, hxy⟩ := hnd h
    rw [← S.p_spec h i j x y hxy, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro z - ⟨h1, h2⟩
    have t : G.dist x z ≤ G.dist x y + G.dist y z := hG.dist_triangle
    rw [SimpleGraph.dist_comm (u := y), (hrel h x y).1 hxy, (hrel i x z).1 h1,
      (hrel j z y).1 h2] at t
    omega
  · intro h i j hij
    obtain ⟨x, y, hxy⟩ := hnd h
    rw [← S.p_spec h i j x y hxy, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro z - ⟨h1, h2⟩
    have t : G.dist z y ≤ G.dist z x + G.dist x y := hG.dist_triangle
    rw [SimpleGraph.dist_comm (u := z) (v := x), (hrel h x y).1 hxy, (hrel i x z).1 h1,
      (hrel j z y).1 h2] at t
    omega

/-- **Lemma 18.1 (i) ⇒ (ii)** (`dr-scheme`): if `Γ = (X, R₁)` is connected and the relations are
its distance relations, then `Aᵢ = fᵢ(A₁)` for polynomials `fᵢ` of degree exactly `i`. -/
theorem exists_poly_of_rel_iff_dist (hsymm : S.IsSymmetric) (hnd : ∀ i, ∃ x y, S.rel i x y)
    (hD : 1 ≤ D) {G : SimpleGraph X} (hG : G.Connected)
    (hrel : ∀ (i : Fin (D + 1)) (x y : X), S.rel i x y ↔ G.dist x y = i) :
    ∃ f : Fin (D + 1) → Polynomial ℂ, ∀ i, (f i).natDegree = i ∧
      Polynomial.aeval (S.assocMatrix 1) (f i) = S.assocMatrix i := by
  obtain ⟨x, -, -⟩ := hnd 0
  have hdr := (SchemeData.ofScheme S hsymm hnd).isDistanceRegular_of_hrel hrel
  have hbi := (SchemeData.ofScheme S hsymm hnd).intersectionNumbersIndependent_of_hrel hrel hnd
  have hA : ∀ i : Fin (D + 1), S.assocMatrix i = distMatrix (𝕜 := ℂ) G i := by
    intro i; ext u v; rw [assocMatrix_apply, distMatrix_apply]; simp only [hrel]
  have hA1 : S.assocMatrix 1 = adj (𝕜 := ℂ) G := by
    rw [hA, SchemeData.one_val_of_le hD, distMatrix_one]
  refine ⟨fun i => Classical.choose (distMatrix_eq_polynomial (x := x) hG hdr hbi (i : ℕ)), fun i => ?_⟩
  obtain ⟨hdeg, heq⟩ := Classical.choose_spec (distMatrix_eq_polynomial (x := x) hG hdr hbi (i : ℕ))
  exact ⟨hdeg, by rw [hA1, hA, ← heq]⟩

/-- The expansion step behind **Lemma 18.1 (ii) ⇒ (iii)**: if `Aₖ = fₖ(A₁)` with
`deg fₖ = k`, then every polynomial `g` of degree `≤ n ≤ D` satisfies
`g(A₁) = ∑ₖ dₖ Aₖ` with `dₖ = 0` for `k > n` and `dₙ = gₙ / lc(fₙ)`. -/
theorem exists_coeff_of_poly (hnd : ∀ i, ∃ x y, S.rel i x y) (f : Fin (D + 1) → Polynomial ℂ)
    (hf : ∀ i, (f i).natDegree = i ∧ Polynomial.aeval (S.assocMatrix 1) (f i) = S.assocMatrix i) :
    ∀ (n : ℕ) (hn : n ≤ D) (g : Polynomial ℂ), g.natDegree ≤ n →
      ∃ d : Fin (D + 1) → ℂ, (∀ k : Fin (D + 1), n < (k : ℕ) → d k = 0) ∧
        d ⟨n, by omega⟩ = g.coeff n / (f ⟨n, by omega⟩).leadingCoeff ∧
        Polynomial.aeval (S.assocMatrix 1) g = ∑ k, d k • S.assocMatrix k := by
  have hfne : ∀ m, f m ≠ 0 := fun m h0 => by
    have h := (hf m).2
    rw [h0, map_zero] at h
    exact (S.linearIndependent_assocMatrix hnd).ne_zero m h.symm
  intro n
  induction n with
  | zero =>
    intro hn g hg
    set m : Fin (D + 1) := ⟨0, by omega⟩ with hm
    set c : ℂ := g.coeff 0 / (f m).leadingCoeff with hc
    have hlead : (f m).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hfne m)
    have hfm : (f m).natDegree = 0 := (hf m).1
    have hg' : g = c • f m := by
      rw [Polynomial.eq_C_of_natDegree_le_zero hg,
        Polynomial.eq_C_of_natDegree_le_zero (le_of_eq hfm), Polynomial.smul_C, smul_eq_mul]
      congr 1
      have : (f m).leadingCoeff = (f m).coeff 0 := by
        rw [Polynomial.leadingCoeff, hfm]
      rw [hc, ← this, div_mul_cancel₀ _ hlead]
    refine ⟨fun k => if k = m then c else 0, fun k hk => ?_, by simp, ?_⟩
    · have hkm : k ≠ m := by intro h; rw [h] at hk; simp [hm] at hk
      simp only [hkm, if_false]
    · rw [hg', map_smul, (hf m).2]
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  | succ n ih =>
    intro hn g hg
    set m : Fin (D + 1) := ⟨n + 1, by omega⟩ with hm
    set c : ℂ := g.coeff (n + 1) / (f m).leadingCoeff with hc
    have hlead : (f m).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hfne m)
    have hfm : (f m).natDegree = n + 1 := (hf m).1
    set r : Polynomial ℂ := g - c • f m with hr
    have hrdeg : r.natDegree ≤ n + 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le hg ?_)
      exact (Polynomial.natDegree_smul_le _ _).trans hfm.le
    have hrcoef : r.coeff (n + 1) = 0 := by
      rw [hr, Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul]
      have : (f m).coeff (n + 1) = (f m).leadingCoeff := by
        rw [Polynomial.leadingCoeff, hfm]
      rw [this, hc, div_mul_cancel₀ _ hlead, sub_self]
    have hr' : r.natDegree ≤ n := by
      have := Polynomial.natDegree_le_pred hrdeg hrcoef
      simpa using this
    obtain ⟨d', hd'0, -, hd'⟩ := ih (by omega) r hr'
    have hd'm : d' m = 0 := hd'0 m (by simp [hm])
    refine ⟨fun k => if k = m then c else d' k, fun k hk => ?_, by simp, ?_⟩
    · have hkm : k ≠ m := by intro h; rw [h] at hk; simp [hm] at hk
      simp only [hkm, if_false]
      exact hd'0 k (by omega)
    · have hg' : g = r + c • f m := by rw [hr, sub_add_cancel]
      rw [hg', map_add, map_smul, (hf m).2, hd']
      have : ∀ k, (if k = m then c else d' k) • S.assocMatrix k
          = d' k • S.assocMatrix k + (if k = m then c else 0) • S.assocMatrix k := by
        intro k
        by_cases hk : k = m
        · subst hk; simp [hd'm]
        · simp [hk]
      rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_add_distrib]
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **Lemma 18.1 (ii) ⇒ (iii)** (`dr-scheme`): if `Aᵢ = fᵢ(A₁)` for polynomials `fᵢ` of degree
exactly `i`, then the intersection numbers satisfy the triangle condition (iii)
(`IsPTriangle`).  The relations must be nonempty (`hnd`, part of Definition 17.1) and the
scheme symmetric (as throughout chapter 18). -/
theorem isPTriangle_of_poly (hsymm : S.IsSymmetric) (hnd : ∀ i, ∃ x y, S.rel i x y)
    (f : Fin (D + 1) → Polynomial ℂ)
    (hf : ∀ i, (f i).natDegree = i ∧ Polynomial.aeval (S.assocMatrix 1) (f i) = S.assocMatrix i) :
    S.IsPTriangle := by
  have hfne : ∀ m, f m ≠ 0 := fun m h0 => by
    have h := (hf m).2
    rw [h0, map_zero] at h
    exact (S.linearIndependent_assocMatrix hnd).ne_zero m h.symm
  -- the key computation: for `i + j ≤ D`, `p^h_{ij} = 0` for `h > i + j` and
  -- `p^{i+j}_{ij} ≠ 0`
  have key : ∀ i j : Fin (D + 1), ∀ hij : (i : ℕ) + j ≤ D,
      (∀ h : Fin (D + 1), (i : ℕ) + j < h → S.p h i j = 0) ∧
        S.p ⟨i + j, by omega⟩ i j ≠ 0 := by
    intro i j hij
    have hg : (f i * f j).natDegree ≤ (i : ℕ) + j := by
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [(hf i).1, (hf j).1]
    obtain ⟨d, hd0, hdtop, hd⟩ := S.exists_coeff_of_poly hnd f hf _ hij (f i * f j) hg
    rw [map_mul, (hf i).2, (hf j).2, S.assocMatrix_mul] at hd
    have hcoef : ∀ h, (S.p h i j : ℂ) = d h := by
      have := sub_eq_zero.mpr hd
      rw [← Finset.sum_sub_distrib] at this
      simp_rw [← sub_smul] at this
      intro h
      exact sub_eq_zero.mp
        (Fintype.linearIndependent_iff.mp (S.linearIndependent_assocMatrix hnd) _ this h)
    refine ⟨fun h hh => ?_, fun h0 => ?_⟩
    · have := hcoef h
      rw [hd0 h hh] at this
      exact_mod_cast this
    · have := hcoef ⟨i + j, by omega⟩
      rw [h0, hdtop] at this
      have hc : (f i * f j).coeff ((i : ℕ) + j) ≠ 0 := by
        have e := Polynomial.coeff_mul_degree_add_degree (f i) (f j)
        rw [(hf i).1, (hf j).1] at e
        rw [e]
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hfne i))
          (Polynomial.leadingCoeff_ne_zero.mpr (hfne j))
      have hl := Polynomial.leadingCoeff_ne_zero.mpr (hfne ⟨i + j, by omega⟩)
      exact (div_ne_zero hc hl) (by exact_mod_cast this.symm)
  -- symmetry `kₕ p^h_{ij} = kⱼ p^j_{ih} = kᵢ p^i_{hj}`
  set Y := SchemeData.ofScheme S hsymm hnd with hY
  have hX := card_pos_of_nonempty_rel S hnd
  have hk : ∀ h, Y.kval h ≠ 0 := fun h => Y.kval_ne_zero_of_rel (hnd h)
  have hsym := fun h i j => Y.kval_mul_p_eq hX h i j
  have zero1 : ∀ h i j : Fin (D + 1), (i : ℕ) + (j : ℕ) < (h : ℕ) → S.p h i j = 0 :=
    fun h i j hlt => (key i j (by omega)).1 h hlt
  have ne1 : ∀ h i j : Fin (D + 1), (i : ℕ) + (j : ℕ) = (h : ℕ) → S.p h i j ≠ 0 := by
    intro h i j heq
    have := (key i j (by omega)).2
    have hh : (⟨i + j, by omega⟩ : Fin (D + 1)) = h := Fin.ext heq
    rwa [hh] at this
  refine ⟨zero1, fun h i j hlt => ?_, fun h i j hlt => ?_, ne1, fun h i j heq => ?_,
    fun h i j heq => ?_⟩
  · -- `kₕ p^h_{ij} = kᵢ p^i_{hj}` and `p^i_{hj} = 0`
    have e := (hsym h i j).2
    change Y.kval h * S.p h i j = Y.kval i * S.p i h j at e
    rw [zero1 i h j (by omega), mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (hk h)
  · have e := (hsym h i j).1
    change Y.kval h * S.p h i j = Y.kval j * S.p j i h at e
    rw [zero1 j i h (by omega), mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (hk h)
  · intro h0
    have e := (hsym h i j).2
    change Y.kval h * S.p h i j = Y.kval i * S.p i h j at e
    rw [h0, mul_zero] at e
    exact mul_ne_zero (hk i) (ne1 i h j (by omega)) e.symm
  · intro h0
    have e := (hsym h i j).1
    change Y.kval h * S.p h i j = Y.kval j * S.p j i h at e
    rw [h0, mul_zero] at e
    exact mul_ne_zero (hk j) (ne1 j i h (by omega)) e.symm

end AssociationScheme

/-! ## Example 17.2 and Exercise 17.1: orbit schemes of generously transitive actions -/

section OrbitScheme

variable (Γ : Type*) [Group Γ] [MulAction Γ X]

/-- The orbit of `(x, y)` under the diagonal action `g(x,y) = (gx, gy)` of `Γ` on `X × X`. -/
def orbitClass (x y : X) : MulAction.orbitRel.Quotient Γ (X × X) :=
  Quotient.mk (MulAction.orbitRel Γ (X × X)) (x, y)

theorem orbitClass_eq_iff (x y x' y' : X) :
    orbitClass Γ x y = orbitClass Γ x' y' ↔ ∃ g : Γ, g • x = x' ∧ g • y = y' := by
  unfold orbitClass
  rw [Quotient.eq]
  change (x, y) ∈ MulAction.orbit Γ (x', y') ↔ _
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    rw [Prod.smul_mk, Prod.mk.injEq] at hg
    exact ⟨g⁻¹, by rw [← hg.1, inv_smul_smul], by rw [← hg.2, inv_smul_smul]⟩
  · rintro ⟨g, h1, h2⟩
    exact ⟨g⁻¹, by rw [Prod.smul_mk, ← h1, ← h2, inv_smul_smul, inv_smul_smul]⟩

theorem orbitClass_smul (g : Γ) (x y : X) : orbitClass Γ (g • x) (g • y) = orbitClass Γ x y :=
  (orbitClass_eq_iff Γ _ _ _ _).2 ⟨g⁻¹, inv_smul_smul g x, inv_smul_smul g y⟩

/-- Every orbit is the class of some pair. -/
theorem orbitClass_out (o : MulAction.orbitRel.Quotient Γ (X × X)) :
    orbitClass Γ (Quotient.out o).1 (Quotient.out o).2 = o := by
  unfold orbitClass
  exact Quotient.out_eq o

/-- A group action is *generously transitive* (Example 17.2) when any two points can be
swapped by a group element. -/
def GenerouslyTransitive : Prop := ∀ x y : X, ∃ g : Γ, g • x = y ∧ g • y = x

theorem GenerouslyTransitive.isPretransitive {Γ} [Group Γ] [MulAction Γ X]
    (hgt : GenerouslyTransitive (X := X) Γ) : MulAction.IsPretransitive Γ X :=
  ⟨fun x y => (hgt x y).imp fun _ h => h.1⟩

/-- **Example 17.2 (i)**: for a transitive action the diagonal `{(x,x)}` is one orbit. -/
theorem orbitClass_eq_diag_iff [MulAction.IsPretransitive Γ X] (x u v : X) :
    orbitClass Γ u v = orbitClass Γ x x ↔ u = v := by
  rw [orbitClass_eq_iff]
  constructor
  · rintro ⟨g, h1, h2⟩
    rw [← h1] at h2
    exact (smul_left_cancel g h2).symm
  · rintro rfl
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Γ u x
    exact ⟨g, hg, hg⟩

/-- **Example 17.2 (iii)**: generous transitivity makes every orbit symmetric, `R_iᵀ = R_i`. -/
theorem orbitClass_swap {Γ} [Group Γ] [MulAction Γ X] (hgt : GenerouslyTransitive (X := X) Γ)
    (x y : X) : orbitClass Γ y x = orbitClass Γ x y := by
  obtain ⟨g, h1, h2⟩ := hgt x y
  exact (orbitClass_eq_iff Γ _ _ _ _).2 ⟨g, h2, h1⟩

/-- `|{z ∣ (x,z) ∈ a, (z,y) ∈ b}|` for orbits `a, b` of `Γ` on `X × X`. -/
def orbitCount (a b : MulAction.orbitRel.Quotient Γ (X × X)) (x y : X) : ℕ :=
  (Finset.univ.filter fun z => orbitClass Γ x z = a ∧ orbitClass Γ z y = b).card

theorem orbitCount_smul (a b : MulAction.orbitRel.Quotient Γ (X × X)) (g : Γ) (x y : X) :
    orbitCount Γ a b (g • x) (g • y) = orbitCount Γ a b x y := by
  unfold orbitCount
  refine Finset.card_equiv (MulAction.toPerm g⁻¹) fun z => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, MulAction.toPerm_apply]
  rw [← orbitClass_smul Γ g x (g⁻¹ • z), ← orbitClass_smul Γ g (g⁻¹ • z) y, smul_inv_smul]

/-- **Example 17.2 (iv)**: `p^h_{ij} = |{z ∣ (x,z) ∈ R_i, (z,y) ∈ R_j}|` depends only on the
orbit `R_h` of `(x, y)`. -/
theorem orbitCount_eq (a b : MulAction.orbitRel.Quotient Γ (X × X)) {x y x' y' : X}
    (h : orbitClass Γ x y = orbitClass Γ x' y') :
    orbitCount Γ a b x y = orbitCount Γ a b x' y' := by
  obtain ⟨g, rfl, rfl⟩ := (orbitClass_eq_iff Γ _ _ _ _).1 h
  exact (orbitCount_smul Γ a b g x y).symm

/-- **Example 17.2 (v)**: under generous transitivity, `p^h_{ij} = p^h_{ji}`. -/
theorem orbitCount_comm {Γ} [Group Γ] [MulAction Γ X] (hgt : GenerouslyTransitive (X := X) Γ)
    (a b : MulAction.orbitRel.Quotient Γ (X × X)) (x y : X) :
    orbitCount Γ a b x y = orbitCount Γ b a x y := by
  rw [orbitCount_eq Γ b a (orbitClass_swap hgt x y).symm]
  unfold orbitCount
  congr 1
  refine Finset.filter_congr fun z _ => ?_
  rw [orbitClass_swap hgt x z, orbitClass_swap hgt z y]
  exact and_comm

/-- **Example 17.2** (`gen-tr`): the orbits of a generously transitive action on `X × X`,
listed through a bijection `e` with `{0, …, D}` that sends the diagonal orbit to `0`, form a
symmetric association scheme.  (The notes list the orbits as `R₀, …, R_D`; `e` is that
listing.) -/
def _root_.Terwilliger.AssociationScheme.ofAction {Γ} [Group Γ] [MulAction Γ X]
    (hgt : GenerouslyTransitive (X := X) Γ) {D : ℕ}
    (e : MulAction.orbitRel.Quotient Γ (X × X) ≃ Fin (D + 1))
    (he : ∀ x, e (orbitClass Γ x x) = 0) : AssociationScheme X D where
  rel i x y := e (orbitClass Γ x y) = i
  rel_zero x y := by
    haveI := hgt.isPretransitive
    rw [← he x, e.apply_eq_iff_eq, orbitClass_eq_diag_iff]
  rel_total x y := ⟨_, rfl, fun _ h => h.symm⟩
  rel_symm i := ⟨i, fun x y => by rw [orbitClass_swap hgt x y]⟩
  p h i j := orbitCount Γ (e.symm i) (e.symm j) (Quotient.out (e.symm h)).1
    (Quotient.out (e.symm h)).2
  p_spec h i j x y hxy := by
    have hxy' : e (orbitClass Γ x y) = h := hxy
    have key : orbitCount Γ (e.symm i) (e.symm j) x y = orbitCount Γ (e.symm i) (e.symm j)
        (Quotient.out (e.symm h)).1 (Quotient.out (e.symm h)).2 :=
      orbitCount_eq Γ _ _ (by rw [orbitClass_out, ← hxy', Equiv.symm_apply_apply])
    rw [← key, orbitCount]
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [e.apply_eq_iff_eq_symm_apply, e.apply_eq_iff_eq_symm_apply]
  p_comm h i j := orbitCount_comm hgt _ _ _ _

theorem _root_.Terwilliger.AssociationScheme.ofAction_rel {Γ} [Group Γ] [MulAction Γ X]
    (hgt : GenerouslyTransitive (X := X) Γ) {D : ℕ}
    (e : MulAction.orbitRel.Quotient Γ (X × X) ≃ Fin (D + 1))
    (he : ∀ x, e (orbitClass Γ x x) = 0) (i : Fin (D + 1)) (x y : X) :
    (AssociationScheme.ofAction hgt e he).rel i x y ↔ e (orbitClass Γ x y) = i := Iff.rfl

/-- The scheme of Example 17.2 is symmetric. -/
theorem _root_.Terwilliger.AssociationScheme.ofAction_isSymmetric {Γ} [Group Γ]
    [MulAction Γ X] (hgt : GenerouslyTransitive (X := X) Γ) {D : ℕ}
    (e : MulAction.orbitRel.Quotient Γ (X × X) ≃ Fin (D + 1))
    (he : ∀ x, e (orbitClass Γ x x) = 0) (i : Fin (D + 1)) (x y : X) :
    (AssociationScheme.ofAction hgt e he).rel i x y ↔
      (AssociationScheme.ofAction hgt e he).rel i y x := by
  change _ = i ↔ _ = i
  rw [orbitClass_swap hgt x y]

/-- The permutation matrix of `g ∈ Γ`, with `g x̂ = (gx)^`. -/
def actionPermMatrix (g : Γ) : Matrix X X ℂ := fun x y => if x = g • y then 1 else 0

theorem mul_actionPermMatrix_apply (B : Matrix X X ℂ) (g : Γ) (x y : X) :
    (B * actionPermMatrix Γ g : Matrix X X ℂ) x y = B x (g • y) := by
  rw [Matrix.mul_apply]
  simp [actionPermMatrix]

theorem actionPermMatrix_mul_apply (B : Matrix X X ℂ) (g : Γ) (x y : X) :
    (actionPermMatrix Γ g * B : Matrix X X ℂ) x y = B (g⁻¹ • x) y := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (g⁻¹ • x)]
  · simp [actionPermMatrix]
  · intro z _ hz
    have : ¬ x = g • z := fun h => hz (by rw [h, inv_smul_smul])
    simp [actionPermMatrix, this]
  · simp

/-- `B` commutes with every `g` iff `B` is constant on the orbits of `Γ` on `X × X`. -/
theorem commute_actionPermMatrix_iff (B : Matrix X X ℂ) :
    (∀ g : Γ, B * actionPermMatrix Γ g = actionPermMatrix Γ g * B) ↔
      ∀ (g : Γ) (x y : X), B (g • x) (g • y) = B x y := by
  constructor
  · intro h g x y
    have := congrFun (congrFun (h g) (g • x)) y
    rw [mul_actionPermMatrix_apply, actionPermMatrix_mul_apply, inv_smul_smul] at this
    exact this
  · intro h g
    ext x y
    rw [mul_actionPermMatrix_apply, actionPermMatrix_mul_apply, ← h g (g⁻¹ • x) y, smul_inv_smul]

/-- **Exercise 17.1** (`gen-tr-case`): in Example 17.2 the Bose–Mesner algebra is the commuting
algebra `{B ∣ Bg = gB for all g ∈ Γ}` of `Γ` on `X`. -/
theorem _root_.Terwilliger.AssociationScheme.ofAction_boseMesner_iff {Γ} [Group Γ]
    [MulAction Γ X] (hgt : GenerouslyTransitive (X := X) Γ) {D : ℕ}
    (e : MulAction.orbitRel.Quotient Γ (X × X) ≃ Fin (D + 1))
    (he : ∀ x, e (orbitClass Γ x x) = 0) (B : Matrix X X ℂ) :
    B ∈ (AssociationScheme.ofAction hgt e he).boseMesnerSubmodule ↔
      ∀ g : Γ, B * actionPermMatrix Γ g = actionPermMatrix Γ g * B := by
  rw [commute_actionPermMatrix_iff]
  constructor
  · intro hB g x y
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hB
    simp only [Matrix.sum_apply, Matrix.smul_apply, AssociationScheme.assocMatrix_apply,
      AssociationScheme.ofAction_rel, orbitClass_smul]
  · intro hB
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
      ⟨fun i => B (Quotient.out (e.symm i)).1 (Quotient.out (e.symm i)).2, ?_⟩
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, AssociationScheme.assocMatrix_apply,
      AssociationScheme.ofAction_rel, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true, Equiv.symm_apply_apply]
    obtain ⟨g, h1, h2⟩ := (orbitClass_eq_iff Γ _ _ _ _).1 (orbitClass_out Γ (orbitClass Γ x y))
    refine (hB g _ _).symm.trans ?_
    rw [h1, h2]

end OrbitScheme

/-! ## Example 17.3: the conjugacy-class scheme of a finite group -/

section ConjugacyScheme

variable {K : Type*} [Group K] [Fintype K] [DecidableEq K]

/-- `(x, y) ∈ R_C` iff `x⁻¹y ∈ C`, for a conjugacy class `C` (Example 17.3). -/
def conjRel (c : ConjClasses K) (x y : K) : Prop := ConjClasses.mk (x⁻¹ * y) = c

theorem conjClasses_mk_conj (g u : K) : ConjClasses.mk (g * u * g⁻¹) = ConjClasses.mk u :=
  ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨g⁻¹, by group⟩)

/-- **Example 17.3 (i)**: `R_{\{1\}}` is the diagonal. -/
theorem conjRel_one_iff (x y : K) : conjRel (ConjClasses.mk 1) x y ↔ x = y := by
  unfold conjRel
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left, inv_mul_eq_one]

/-- **Example 17.3 (iii)**: `R_Cᵀ = R_{C'}` with `C' = {g⁻¹ ∣ g ∈ C}`. -/
theorem conjRel_transpose (g x y : K) :
    conjRel (ConjClasses.mk g) x y ↔ conjRel (ConjClasses.mk g⁻¹) y x := by
  unfold conjRel
  rw [ConjClasses.mk_eq_mk_iff_isConj, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff, isConj_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [← hc]; group⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have : (c * (y⁻¹ * x) * c⁻¹)⁻¹ = g := by rw [hc, inv_inv]
    rw [← this]; group

/-- `|{z ∣ (x,z) ∈ R_a, (z,y) ∈ R_b}|`. -/
def conjCount (a b : ConjClasses K) (x y : K) : ℕ :=
  (Finset.univ.filter fun z => conjRel a x z ∧ conjRel b z y).card

/-- **Example 17.3 (iv)**: `p^h_{ij}` depends only on the class of `x⁻¹y`
(via the bijection `z ↦ x'gx⁻¹zg⁻¹`). -/
theorem conjCount_eq (a b c : ConjClasses K) {x y x' y' : K} (h : conjRel c x y)
    (h' : conjRel c x' y') : conjCount a b x y = conjCount a b x' y' := by
  unfold conjRel at h h'
  rw [← h', ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at h
  obtain ⟨g, hg⟩ := h
  have hy' : y' = x' * (g * (x⁻¹ * y) * g⁻¹) := by rw [hg]; group
  subst hy'
  unfold conjCount
  refine Finset.card_equiv ((Equiv.mulLeft (x' * g * x⁻¹)).trans (Equiv.mulRight g⁻¹))
    fun z => ?_
  rw [Finset.mem_filter_univ, Finset.mem_filter_univ]
  simp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight]
  unfold conjRel
  rw [show x'⁻¹ * (x' * g * x⁻¹ * z * g⁻¹) = g * (x⁻¹ * z) * g⁻¹ by group,
    show (x' * g * x⁻¹ * z * g⁻¹)⁻¹ * (x' * (g * (x⁻¹ * y) * g⁻¹)) = g * (z⁻¹ * y) * g⁻¹ by group,
    conjClasses_mk_conj, conjClasses_mk_conj]

/-- **Example 17.3 (v)**: `p^h_{ij} = p^h_{ji}` (via the bijection `z ↦ xz⁻¹y`); the scheme is
commutative. -/
theorem conjCount_comm (a b : ConjClasses K) (x y : K) :
    conjCount a b x y = conjCount b a x y := by
  unfold conjCount
  refine Finset.card_equiv ⟨fun z => x * z⁻¹ * y, fun w => y * w⁻¹ * x,
    fun z => by simp only; group, fun w => by simp only; group⟩ fun z => ?_
  rw [Finset.mem_filter_univ, Finset.mem_filter_univ]
  simp only [Equiv.coe_fn_mk]
  unfold conjRel
  rw [show x⁻¹ * (x * z⁻¹ * y) = z⁻¹ * y by group,
    show (x * z⁻¹ * y)⁻¹ * y = (y⁻¹ * x) * (x⁻¹ * z) * (y⁻¹ * x)⁻¹ by group,
    conjClasses_mk_conj]
  exact and_comm

/-- **Example 17.3** (`centralizer-alg`): the conjugacy classes `C₀ = {1}, C₁, …, C_D` of a
finite group, listed through a bijection `e` with `{0, …, D}` sending `{1}` to `0`, give a
commutative association scheme on `X = K` with `R_i = {(x,y) ∣ x⁻¹y ∈ C_i}`. -/
def _root_.Terwilliger.AssociationScheme.ofConjClasses {D : ℕ} (e : ConjClasses K ≃ Fin (D + 1))
    (he : e (ConjClasses.mk 1) = 0) : AssociationScheme K D where
  rel i x y := conjRel (e.symm i) x y
  rel_zero x y := by rw [← he, Equiv.symm_apply_apply, conjRel_one_iff]
  rel_total x y := ⟨e (ConjClasses.mk (x⁻¹ * y)), by simp [conjRel], fun j hj => by
    unfold conjRel at hj; rw [hj, Equiv.apply_symm_apply]⟩
  rel_symm i := by
    obtain ⟨g, hg⟩ := ConjClasses.mk_surjective (e.symm i)
    exact ⟨e (ConjClasses.mk g⁻¹), fun x y => by
      rw [← hg, Equiv.symm_apply_apply, conjRel_transpose]⟩
  p h i j := conjCount (e.symm i) (e.symm j) 1 (Quotient.out (e.symm h))
  p_spec h i j x y hxy := by
    change conjCount (e.symm i) (e.symm j) x y = _
    refine conjCount_eq _ _ (e.symm h) hxy ?_
    unfold conjRel
    rw [inv_one, one_mul]
    exact Quotient.out_eq _
  p_comm h i j := conjCount_comm _ _ _ _

end ConjugacyScheme

/-! ## Example 23.1: a representation of the hypercube `H(D,2)` -/

section Hypercube

/-- `ρ(x) = (a₁, …, a_D)` with `aₖ = -1` if `xₖ = 1` and `aₖ = 1` otherwise (Example 23.1). -/
def hypercubeRep {D : ℕ} (x : Fin D → Bool) : Fin D → ℤ := fun k => if x k then -1 else 1

/-- **Example 23.1** (`representation-of-hd2`), axiom R2: `⟨ρ(x), ρ(y)⟩ = D - 2∂(x,y)` depends
only on the Hamming distance `∂(x,y)`. -/
theorem hypercubeRep_inner {D : ℕ} (x y : Fin D → Bool) :
    ∑ k, hypercubeRep x k * hypercubeRep y k = (D : ℤ) - 2 * hammingDist x y := by
  have h : ∀ k, hypercubeRep x k * hypercubeRep y k = 1 - 2 * (if x k ≠ y k then 1 else 0) := by
    intro k
    unfold hypercubeRep
    cases x k <;> cases y k <;> simp
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp [hammingDist]

/-- **Example 23.1**, axiom R3 for `D = 3`: `∑_{∂(x,y) = i} ρ(y) = (C(D-1,i) - C(D-1,i-1)) ρ(x)`
(with `C(D-1,-1) = 0`), checked for every `x` and `i`. -/
theorem hypercubeRep_sphere_three :
    ∀ (x : Fin 3 → Bool) (i : Fin 4) (k : Fin 3),
      ∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Bool => hammingDist x y = i), hypercubeRep y k
        = ((Nat.choose 2 i : ℤ) - (if (i : ℕ) = 0 then 0 else (Nat.choose 2 (i - 1) : ℤ)))
          * hypercubeRep x k := by
  decide

end Hypercube

end Terwilliger
