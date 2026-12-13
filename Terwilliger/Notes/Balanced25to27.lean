/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.Notes.Tridiagonal29to30

/-!
# Lectures 22 and 24–26: `Q`-polynomial conditions and the converse of the balanced set theorem

This file completes, in the `SchemeData` idiom of `Terwilliger/Schemes2.lean`:

* **Lemma 22.2** (`q-conditions`): all four conditions (i) `Q`-polynomial, (ii) the band
  condition on `q^h_{1j}`, (iii) `A*ᵢ = f*ᵢ(A*₁)` with `deg f*ᵢ = i`, (iv) the `E*ᵢV` are the
  eigenspaces of `A*₁` and `EᵢA*₁Eⱼ = 0` for `|i - j| > 1`, are equivalent;
* the HS memo to lecture 25: for a symmetric scheme with `θ*₀ ≠ θ*_h` (`h ≠ 0`) the
  centralizer of `A*` in the Bose–Mesner algebra is `Span I` and the representation diagram
  `D_E` is connected; for `D = 2` this already forces `Q`-polynomiality, so the
  "Note" there (whether `θ*₁ = θ*₂` can occur) is settled: it cannot;
* **Theorem 24.1** (`balanced`), the converse (ic) ⇒ (ia) of lectures 25–26 (Claims 1–6),
  and the full equivalence (ia) ⇔ (ib) ⇔ (ic).  The case `θ*₁ = θ*₂`, which the notes'
  Claim 3 silently excludes (and which the HS memo flags), is handled: there every node of
  `D_E` has at most one neighbour, which with connectivity again gives a path, so the
  conclusion holds and, a posteriori, `θ*₁ ≠ θ*₂`.

Throughout, `θ*ⱼ = q₁(j)` (`Y.qcoef 1 j`) are the dual eigenvalues of `E = E₁`,
`A* = A*₁(x)` (`Y.dualA x 1`), and `ρ(y) = E₁ŷ` (`rho (Y.E 1) y`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped Classical
open Matrix

noncomputable section

namespace Terwilliger

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ## A generic expansion lemma -/

/-- If `B₀, …, B_D` are linearly independent and `B_k = f_k(M)` with `deg f_k = k`, every
polynomial `g` of degree `≤ n ≤ D` satisfies `g(M) = ∑ₖ dₖ Bₖ` with `dₖ = 0` for `k > n` and
`dₙ = gₙ / lc(fₙ)`.  (The same argument as `AssociationScheme.exists_coeff_of_poly`, for an
arbitrary family.) -/
theorem exists_coeff_of_polyFamily {D : ℕ} (M : Matrix X X ℂ) (B : Fin (D + 1) → Matrix X X ℂ)
    (hB : LinearIndependent ℂ B) (f : Fin (D + 1) → Polynomial ℂ)
    (hf : ∀ i, (f i).natDegree = i ∧ Polynomial.aeval M (f i) = B i) :
    ∀ (n : ℕ) (hn : n ≤ D) (g : Polynomial ℂ), g.natDegree ≤ n →
      ∃ d : Fin (D + 1) → ℂ, (∀ k : Fin (D + 1), n < (k : ℕ) → d k = 0) ∧
        d ⟨n, by omega⟩ = g.coeff n / (f ⟨n, by omega⟩).leadingCoeff ∧
        Polynomial.aeval M g = ∑ k, d k • B k := by
  have hfne : ∀ m, f m ≠ 0 := fun m h0 => by
    have h := (hf m).2
    rw [h0, map_zero] at h
    exact hB.ne_zero m h.symm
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
      simp only [hkm, ite_false]
    · rw [hg', map_smul, (hf m).2]
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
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
      simp only [hkm, ite_false]
      exact hd'0 k (by omega)
    · have hg' : g = r + c • f m := by rw [hr, sub_add_cancel]
      rw [hg', map_add, map_smul, (hf m).2, hd']
      have : ∀ k, (if k = m then c else d' k) • B k
          = d' k • B k + (if k = m then c else 0) • B k := by
        intro k
        by_cases hk : k = m
        · subst hk; simp [hd'm]
        · simp [hk]
      rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_add_distrib]
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ## A path lemma for diagrams

Used for the representation diagram `D_E` of lectures 25–26: a connected graph on the nodes
`0, …, n` in which the node `0` has exactly one neighbour and every node has at most two
neighbours is a path starting at `0`.  The ordering is read off from the distance to `0`. -/

namespace PathOrder

variable {n : ℕ} (G : SimpleGraph (Fin (n + 1)))

/-- In a connected graph every node `u ≠ 0` has a neighbour one step closer to `0`. -/
theorem exists_pred (hconn : G.Connected) {u : Fin (n + 1)} (hu : u ≠ 0) :
    ∃ w, G.Adj w u ∧ G.dist 0 w + 1 = G.dist 0 u := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u 0
  obtain ⟨w, hw, q, rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hu p
  have h1 : G.dist w 0 ≤ q.length := SimpleGraph.dist_le q
  rw [SimpleGraph.Walk.length_cons] at hp
  have h2 : G.dist u 0 ≤ G.dist u w + G.dist w 0 := hconn.dist_triangle
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hw] at h2
  refine ⟨w, hw.symm, ?_⟩
  rw [SimpleGraph.dist_comm (u := 0), SimpleGraph.dist_comm (u := 0) (v := u)]
  omega

/-- **Path lemma.**  Let `G` be a connected graph on `Fin (n+1)` such that `0` is adjacent
exactly to `a`, and no node has three distinct neighbours.  Then there is an ordering
`σ` of the nodes with `σ 0 = 0`, `σ 1 = a` and `σ i ∼ σ k ⇔ |i - k| = 1`. -/
theorem exists_path_order (hconn : G.Connected) {a : Fin (n + 1)}
    (h0 : ∀ k, G.Adj 0 k ↔ k = a)
    (hdeg : ∀ i u v w, G.Adj i u → G.Adj i v → G.Adj i w → u = v ∨ u = w ∨ v = w) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), σ 0 = 0 ∧ (∀ k : Fin (n + 1), (k : ℕ) = 1 → σ k = a) ∧
      ∀ i k, G.Adj (σ i) (σ k) ↔ ((i : ℕ) + 1 = k ∨ (k : ℕ) + 1 = i) := by
  set f : Fin (n + 1) → ℕ := fun u => G.dist 0 u with hf
  have hf0 : ∀ u, f u = 0 ↔ u = 0 := by
    intro u
    rw [hf]
    exact (hconn.dist_eq_zero_iff).trans eq_comm
  have hlayer : ∀ m u v, f u = m → f v = m → u = v := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro u v hu hv
      rcases m with _ | _ | m
      · exact ((hf0 u).1 hu).trans ((hf0 v).1 hv).symm
      · have hau := (h0 u).1 (SimpleGraph.dist_eq_one_iff_adj.mp hu)
        have hav := (h0 v).1 (SimpleGraph.dist_eq_one_iff_adj.mp hv)
        rw [hau, hav]
      · have hu0 : u ≠ 0 := fun h => by rw [← hf0 u] at h; omega
        have hv0 : v ≠ 0 := fun h => by rw [← hf0 v] at h; omega
        obtain ⟨u', hu'u, hu'⟩ := exists_pred G hconn hu0
        obtain ⟨v', hv'v, hv'⟩ := exists_pred G hconn hv0
        have he : u' = v' := ih (m + 1) (by omega) u' v' (by simp only [hf] at hu ⊢; omega)
          (by simp only [hf] at hv ⊢; omega)
        subst he
        have hw0 : u' ≠ 0 := fun h => by
          rw [← hf0 u'] at h; simp only [hf] at hu h; omega
        obtain ⟨w', hw'w, hw'⟩ := exists_pred G hconn hw0
        rcases hdeg u' w' u v hw'w.symm hu'u hv'v with h | h | h
        · subst h; simp only [hf] at hu hw' hu'; omega
        · subst h; simp only [hf] at hv hw' hu'; omega
        · exact h
  have hinj : Function.Injective f := fun u v h => hlayer (f u) u v rfl h.symm
  have hdown : ∀ u, ∀ k ≤ f u, ∃ v, f v = f u - k := by
    intro u k
    induction k with
    | zero => intro _; exact ⟨u, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨v, hv⟩ := ih (by omega)
      have hv0 : v ≠ 0 := fun h => by rw [← hf0 v] at h; omega
      obtain ⟨w, -, hw⟩ := exists_pred G hconn hv0
      exact ⟨w, by simp only [hf] at hv hw ⊢; omega⟩
  have hbound : ∀ u, f u ≤ n := by
    intro u
    choose g hg using fun m : Fin (f u + 1) => hdown u (f u - m) (by omega)
    have hginj : Function.Injective g := by
      intro m m' h
      have e1 := hg m
      have e2 := hg m'
      rw [h] at e1
      apply Fin.ext
      have := m.isLt
      have := m'.isLt
      omega
    have := Fintype.card_le_of_injective g hginj
    simp only [Fintype.card_fin] at this
    omega
  set e : Fin (n + 1) → Fin (n + 1) := fun u => ⟨f u, by have := hbound u; omega⟩ with he
  have heinj : Function.Injective e := fun u v h => hinj (by simpa [he] using congrArg Fin.val h)
  have hebij : Function.Bijective e := Finite.injective_iff_bijective.mp heinj
  set σ : Equiv.Perm (Fin (n + 1)) := (Equiv.ofBijective e hebij).symm with hσ
  have hfσ : ∀ i, f (σ i) = i := by
    intro i
    have := Equiv.ofBijective_apply_symm_apply e hebij i
    rw [← hσ] at this
    exact congrArg Fin.val this
  have hσe : ∀ u, σ (e u) = u := fun u => Equiv.ofBijective_symm_apply_apply e hebij u
  refine ⟨σ, ?_, ?_, ?_⟩
  · have : e 0 = 0 := Fin.ext (by simp [he, hf])
    conv_lhs => rw [← this]
    exact hσe 0
  · intro k hk
    have hda : f a = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr ((h0 a).2 rfl)
    have : e a = k := Fin.ext (by simp only [he]; rw [hda, hk])
    rw [← this, hσe]
  · intro i k
    have hi := hfσ i
    have hk := hfσ k
    constructor
    · intro hadj
      have hne : σ i ≠ σ k := hadj.ne
      have hik : (i : ℕ) ≠ k := fun h => hne (congrArg σ (Fin.ext h))
      rcases hadj.diff_dist_adj (u := 0) with h | h | h <;> simp only [hf] at hi hk <;> omega
    · intro hik
      rcases hik with hik | hik
      · have hk0 : σ k ≠ 0 := fun h => by rw [← hf0] at h; omega
        obtain ⟨w, hw, hwd⟩ := exists_pred G hconn hk0
        have : w = σ i := hinj (by simp only [hf] at hwd hi hk ⊢; omega)
        rwa [this] at hw
      · have hi0 : σ i ≠ 0 := fun h => by rw [← hf0] at h; omega
        obtain ⟨w, hw, hwd⟩ := exists_pred G hconn hi0
        have : w = σ k := hinj (by simp only [hf] at hwd hi hk ⊢; omega)
        rw [this] at hw
        exact hw.symm

end PathOrder

namespace SchemeData

variable {D : ℕ} (Y : SchemeData X D)

/-! ## Lemma 22.2 (`q-conditions`) -/

/-- Condition **(ii)** of Lemma 22.2: `q^j_{1h} = 0` for `|h - j| > 1` and `≠ 0` for
`|h - j| = 1` (`Y.krein 1 h j = q^j_{1h}`; the condition is symmetric in `h, j`, so this is
the notes' `q^h_{1j}` condition with the roles of `h, j` exchanged). -/
def KreinBand : Prop :=
  (∀ h j : Fin (D + 1), (h : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (h : ℕ) → Y.krein 1 h j = 0) ∧
    (∀ h j : Fin (D + 1), (h : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (h : ℕ) → Y.krein 1 h j ≠ 0)

/-- Condition **(iii)** of Lemma 22.2 at the base vertex `x`: there are polynomials `f*ᵢ` of
degree exactly `i` with `A*ᵢ(x) = f*ᵢ(A*₁(x))`. -/
def DualPolyCond (x : X) : Prop :=
  ∃ f : Fin (D + 1) → Polynomial ℂ, ∀ i, (f i).natDegree = i ∧
    Polynomial.aeval (Y.dualA x 1) (f i) = Y.dualA x i

/-- Condition **(iv)** of Lemma 22.2 at the base vertex `x`: the `E*ᵢ(x)V` are the maximal
eigenspaces of `A*₁(x)` — i.e. the eigenvalues `q₁(0), …, q₁(D)` of `A*₁(x)` on them are
distinct (every `E*ᵢ(x)V` is nonzero when all `Eⱼ ≠ 0`) — and `EᵢA*₁(x)Eⱼ = 0` for
`|i - j| > 1`. -/
def DualEigCond (x : X) : Prop :=
  Function.Injective (Y.qcoef 1) ∧
    ∀ i j : Fin (D + 1), (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) →
      Y.E i * Y.dualA x 1 * Y.E j = 0

/-- **Lemma 22.2, (i) ⇒ (ii)** (`q_polynomial_iff`, restated with `KreinBand`). -/
theorem kreinBand_of_qPolynomial (hY : Y.IsQPolynomial) : Y.KreinBand :=
  Y.q_polynomial_iff hY

/-- `A*₁(x) A*ₘ(x) = q^{m-1}_{1m} A*_{m-1} + q^m_{1m} A*_m + q^{m+1}_{1m} A*_{m+1}` under the
band condition (for `1 ≤ m ≤ D - 1`, written with `m = n + 1`). -/
theorem dualA_one_mul_of_band (hX : 0 < Fintype.card X)
    (hzero : ∀ h j : Fin (D + 1), (h : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (h : ℕ) →
      Y.krein 1 h j = 0) (x : X) (n : ℕ) (hn : n + 2 ≤ D) :
    Y.dualA x 1 * Y.dualA x ⟨n + 1, by omega⟩
      = Y.krein 1 ⟨n + 1, by omega⟩ ⟨n + 2, by omega⟩ • Y.dualA x ⟨n + 2, by omega⟩
        + Y.krein 1 ⟨n + 1, by omega⟩ ⟨n + 1, by omega⟩ • Y.dualA x ⟨n + 1, by omega⟩
        + Y.krein 1 ⟨n + 1, by omega⟩ ⟨n, by omega⟩ • Y.dualA x ⟨n, by omega⟩ := by
  rw [Y.dualA_mul_dualA hX x 1 ⟨n + 1, by omega⟩]
  have hsub : ({⟨n + 2, by omega⟩, ⟨n + 1, by omega⟩, ⟨n, by omega⟩} :
      Finset (Fin (D + 1))) ⊆ Finset.univ := Finset.subset_univ _
  have hzero_out : ∀ k ∈ (Finset.univ : Finset (Fin (D + 1))),
      k ∉ ({⟨n + 2, by omega⟩, ⟨n + 1, by omega⟩, ⟨n, by omega⟩} :
        Finset (Fin (D + 1))) →
      Y.krein 1 ⟨n + 1, by omega⟩ k • Y.dualA x k = 0 := by
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hk
    rw [hzero _ k (by simp only; omega), zero_smul]
  rw [← Finset.sum_subset hsub hzero_out]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  abel

/-- **Lemma 22.2, (ii) ⇒ (iii)**: under the band condition each `A*ⱼ(x)` is a polynomial of
degree exactly `j` in `A*₁(x)`.  Hypotheses: `X` nonempty, `E₀ = |X|⁻¹J`, all `Eⱼ ≠ 0`
(so that `A*₀ = I`), and `D ≥ 1`. -/
theorem dualPolyCond_of_kreinBand (hX : 0 < Fintype.card X)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (hne : ∀ j, Y.E j ≠ 0) (hD1 : 1 ≤ D) (hB : Y.KreinBand) (x : X) : Y.DualPolyCond x := by
  have h1v := one_val_of_le (D := D) hD1
  set P : ℕ → Prop := fun j => ∀ hj : j ≤ D, ∃ g : Polynomial ℂ, g.natDegree = j ∧
    Polynomial.aeval (Y.dualA x 1) g = Y.dualA x ⟨j, by omega⟩ with hP
  have h0 : P 0 := fun _ => ⟨1, by simp, by
    rw [map_one]; exact (Y.dualA_zero hX hE0 hne x).symm⟩
  have h1 : P 1 := fun _ => ⟨Polynomial.X, by simp, by
    rw [Polynomial.aeval_X]; congr 1; exact Fin.ext (by simp only [Fin.val_mk]; omega)⟩
  have hstep : ∀ n, P n → P (n + 1) → P (n + 2) := by
    intro n hn hn1 hj
    obtain ⟨g0, hg0d, hg0⟩ := hn (by omega)
    obtain ⟨g1, hg1d, hg1⟩ := hn1 (by omega)
    set c := Y.krein 1 ⟨n + 1, by omega⟩ ⟨n + 2, by omega⟩ with hc
    set a := Y.krein 1 ⟨n + 1, by omega⟩ ⟨n + 1, by omega⟩ with ha
    set b := Y.krein 1 ⟨n + 1, by omega⟩ ⟨n, by omega⟩ with hb
    have hc0 : c ≠ 0 := hB.2 _ _ (Or.inl (by simp))
    have hrec := Y.dualA_one_mul_of_band hX hB.1 x n hj
    refine ⟨Polynomial.C c⁻¹ * (Polynomial.X * g1 - Polynomial.C a * g1 - Polynomial.C b * g0),
      ?_, ?_⟩
    · have hg1ne : g1 ≠ 0 := by
        intro h; rw [h, Polynomial.natDegree_zero] at hg1d; omega
      have hX1 : (Polynomial.X * g1).natDegree = n + 2 := by
        rw [Polynomial.natDegree_X_mul hg1ne, hg1d]
      have hA : (Polynomial.C a * g1).natDegree < (Polynomial.X * g1).natDegree := by
        rw [hX1]
        exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by omega)
      have hBd : (Polynomial.C b * g0).natDegree
          < (Polynomial.X * g1 - Polynomial.C a * g1).natDegree := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hA, hX1]
        exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by omega)
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hc0),
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt hBd,
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt hA, hX1]
    · have key : c • Y.dualA x ⟨n + 2, by omega⟩ = Y.dualA x 1 * Y.dualA x ⟨n + 1, by omega⟩
          - a • Y.dualA x ⟨n + 1, by omega⟩ - b • Y.dualA x ⟨n, by omega⟩ := by
        rw [hrec]; abel
      simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hg0, hg1,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rw [← key, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hall : ∀ n, P n ∧ P (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih => exact ⟨ih.2, hstep n ih.1 ih.2⟩
  refine ⟨fun i => Classical.choose ((hall i).1 (by omega)), fun i => ?_⟩
  obtain ⟨hd, he⟩ := Classical.choose_spec ((hall i).1 (by omega))
  exact ⟨hd, by rw [he]⟩

/-- **Lemma 22.2, (iii) ⇒ (i)**: if every `A*ᵢ(x)` is a polynomial of degree exactly `i` in
`A*₁(x)`, the scheme is `Q`-polynomial (all six clauses of Definition 22.1).  The notes'
argument: `f*ᵢf*ⱼ = ∑ₕ q^h_{ij} f*ₕ` has degree `i + j`; the remaining clauses follow from
`m_h q^h_{ij} = m_j q^j_{ih} = m_i q^i_{hj}`.  Hypotheses: `X` nonempty and all `Eⱼ ≠ 0`. -/
theorem qPolynomial_of_dualPolyCond (hX : 0 < Fintype.card X) (hne : ∀ j, Y.E j ≠ 0) (x : X)
    (hP : Y.DualPolyCond x) : Y.IsQPolynomial := by
  obtain ⟨f, hf⟩ := hP
  have hLI := Y.linearIndependent_dualA hX hne x
  have hfne : ∀ m, f m ≠ 0 := fun m h0 => by
    have h := (hf m).2
    rw [h0, map_zero] at h
    exact hLI.ne_zero m h.symm
  have key : ∀ i j : Fin (D + 1), ∀ hij : (i : ℕ) + j ≤ D,
      (∀ h : Fin (D + 1), (i : ℕ) + j < h → Y.krein i j h = 0) ∧
        Y.krein i j ⟨i + j, by omega⟩ ≠ 0 := by
    intro i j hij
    have hg : (f i * f j).natDegree ≤ (i : ℕ) + j := by
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [(hf i).1, (hf j).1]
    obtain ⟨d, hd0, hdtop, hd⟩ :=
      exists_coeff_of_polyFamily (Y.dualA x 1) (Y.dualA x) hLI f hf _ hij (f i * f j) hg
    rw [map_mul, (hf i).2, (hf j).2, Y.dualA_mul_dualA hX x i j] at hd
    have hcoef : ∀ h, Y.krein i j h = d h := by
      have := sub_eq_zero.mpr hd
      rw [← Finset.sum_sub_distrib] at this
      simp_rw [← sub_smul] at this
      intro h
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hLI _ this h)
    refine ⟨fun h hh => by rw [hcoef h, hd0 h hh], fun h0 => ?_⟩
    rw [hcoef, hdtop] at h0
    have hc : (f i * f j).coeff ((i : ℕ) + j) ≠ 0 := by
      have e := Polynomial.coeff_mul_degree_add_degree (f i) (f j)
      rw [(hf i).1, (hf j).1] at e
      rw [e]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hfne i))
        (Polynomial.leadingCoeff_ne_zero.mpr (hfne j))
    exact div_ne_zero hc (Polynomial.leadingCoeff_ne_zero.mpr (hfne _)) h0
  have zero1 : ∀ h i j : Fin (D + 1), (i : ℕ) + (j : ℕ) < (h : ℕ) → Y.krein i j h = 0 :=
    fun h i j hlt => (key i j (by omega)).1 h hlt
  have ne1 : ∀ h i j : Fin (D + 1), (i : ℕ) + (j : ℕ) = (h : ℕ) → Y.krein i j h ≠ 0 := by
    intro h i j heq
    have := (key i j (by omega)).2
    have hh : (⟨i + j, by omega⟩ : Fin (D + 1)) = h := Fin.ext heq
    rwa [hh] at this
  refine ⟨zero1, fun h i j hlt => ?_, fun h i j hlt => ?_, ne1, fun h i j heq => ?_,
    fun h i j heq => ?_⟩
  · rw [Y.r2d_krein_swap hX hne, Y.r2d_krein_zero_perm hX hne]
    exact zero1 i j h (by omega)
  · rw [Y.r2d_krein_zero_perm hX hne]
    exact zero1 j i h (by omega)
  · rw [Y.r2d_krein_swap hX hne, Ne, Y.r2d_krein_zero_perm hX hne]
    exact ne1 i j h (by omega)
  · rw [Ne, Y.r2d_krein_zero_perm hX hne]
    exact ne1 j i h (by omega)

/-- If the eigenvalues `q₁(0), …, q₁(D)` of `A*₁(x)` are distinct, the powers
`1, A*₁(x), …, A*₁(x)^D` are linearly independent (a nonzero polynomial of degree `≤ D` cannot
vanish at `D + 1` points). -/
theorem linearIndependent_powers_of_injective (hX : 0 < Fintype.card X) (hne : ∀ j, Y.E j ≠ 0)
    (x : X) (hinj : Function.Injective (Y.qcoef 1)) :
    LinearIndependent ℂ (fun k : Fin (D + 1) => (Y.dualA x 1) ^ (k : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set p : Polynomial ℂ := ∑ k : Fin (D + 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ) with hp
  have hcoef : ∀ k : Fin (D + 1), p.coeff k = c k := by
    intro k
    rw [hp, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro l _ hl
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hl (Fin.ext h.symm))]
    · simp
  have hdeg : p.natDegree < Fintype.card (Fin (D + 1)) := by
    rw [Fintype.card_fin]
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := D) ?_) (by omega)
    intro k _
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have heval : ∀ m : Fin (D + 1), p.eval (Y.qcoef 1 m) = 0 := by
    intro m
    obtain ⟨z, hz⟩ := Y.exists_rel_left hne x m
    have h1 := congrFun (congrFun hc z) z
    rw [Matrix.sum_apply, Matrix.zero_apply] at h1
    rw [← h1, hp, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, Y.dualA_eq_diagonal x 1, Matrix.diagonal_pow,
      Matrix.diagonal_apply, if_pos rfl, Pi.pow_apply, Y.dualA_apply_self hX (j := 1) hz,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hp0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hinj heval hdeg
  intro k
  rw [← hcoef k, hp0, Polynomial.coeff_zero]

/-- **Lemma 22.2, (iv) ⇒ (ii)**.  If `q₁(0), …, q₁(D)` are distinct and `EᵢA*₁(x)Eⱼ = 0` for
`|i - j| > 1`, the band condition holds.  As in the notes: if `q^{m+1}_{1m} = 0`, then
`span{A*₀, …, A*ₘ}` (dimension `≤ m + 1 ≤ D`) contains `I` and is stable under `A*₁`, hence
contains `1, A*₁, …, A*₁^D`, which are independent.  Hypotheses: `X` nonempty, `E₀ = |X|⁻¹J`,
all `Eⱼ ≠ 0` (the Hermitian property needed for Lemma 20.3 follows, `E_herm_of_ne`). -/
theorem kreinBand_of_dualEigCond (hX : 0 < Fintype.card X)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (hne : ∀ j, Y.E j ≠ 0) (x : X) (hC : Y.DualEigCond x) : Y.KreinBand := by
  have hvan := Y.vanishing_one hne (Y.E_herm_of_ne hne) x
  have hzero : ∀ h j : Fin (D + 1), (h : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (h : ℕ) →
      Y.krein 1 h j = 0 := fun h j hhj => (hvan h j).1 (hC.2 h j hhj)
  refine ⟨hzero, ?_⟩
  -- it suffices to treat `q^{m+1}_{1m}`, i.e. `krein 1 m (m+1)`
  suffices hmain : ∀ m : ℕ, ∀ hm : m + 1 ≤ D,
      Y.krein 1 ⟨m, by omega⟩ ⟨m + 1, by omega⟩ ≠ 0 by
    intro h j hhj
    rcases hhj with hhj | hhj
    · have := hmain h (by omega)
      have e : (⟨(h : ℕ) + 1, by omega⟩ : Fin (D + 1)) = j := Fin.ext hhj
      rwa [e] at this
    · have := hmain j (by omega)
      have e : (⟨(j : ℕ) + 1, by omega⟩ : Fin (D + 1)) = h := Fin.ext hhj
      rw [e] at this
      rwa [Ne, Y.r2d_krein_zero_perm hX hne] at this
  intro m hm h0
  set W : Submodule ℂ (Matrix X X ℂ) :=
    Submodule.span ℂ (Set.range fun k : Fin (m + 1) => Y.dualA x ⟨k, by omega⟩) with hW
  have hgen : ∀ k : ℕ, ∀ hk : k ≤ m, Y.dualA x ⟨k, by omega⟩ ∈ W :=
    fun k hk => Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩
  have hmulW : ∀ v ∈ W, Y.dualA x 1 * v ∈ W := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
        obtain ⟨k, rfl⟩ := hw
        rw [Y.dualA_mul_dualA hX x 1]
        refine Submodule.sum_mem _ fun l _ => ?_
        by_cases hl : (l : ℕ) ≤ m
        · exact Submodule.smul_mem _ _ (hgen l hl)
        · have hkl : Y.krein 1 ⟨k, by omega⟩ l = 0 := by
            by_cases hl2 : (k : ℕ) + 1 < (l : ℕ)
            · exact hzero _ _ (Or.inl hl2)
            · have hk : (k : ℕ) = m := by omega
              have e1 : (⟨k, by omega⟩ : Fin (D + 1)) = ⟨m, by omega⟩ := Fin.ext hk
              have e2 : l = ⟨m + 1, by omega⟩ := Fin.ext (by simp only; omega)
              rw [e1, e2]; exact h0
          rw [hkl, zero_smul]; exact Submodule.zero_mem _
    | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
    | add u w _ _ hu hw => rw [Matrix.mul_add]; exact Submodule.add_mem _ hu hw
    | smul c w _ hw => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hw
  have hpow : ∀ n : ℕ, (Y.dualA x 1) ^ n ∈ W := by
    intro n
    induction n with
    | zero =>
        rw [pow_zero, ← Y.dualA_zero hX hE0 hne x]
        exact hgen 0 (by omega)
    | succ n ih => rw [pow_succ']; exact hmulW _ ih
  have hLI := Y.linearIndependent_powers_of_injective hX hne x hC.1
  have hle : Submodule.span ℂ (Set.range fun k : Fin (D + 1) => (Y.dualA x 1) ^ (k : ℕ)) ≤ W := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hpow k
  have h1 := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hLI, Fintype.card_fin] at h1
  have h2 : Module.finrank ℂ ↥W ≤ m + 1 := by
    have := finrank_span_le_card (R := ℂ)
      (Set.range fun k : Fin (m + 1) => Y.dualA x ⟨k, by omega⟩)
    refine this.trans ?_
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans (by simp)
  omega

/-- **Lemma 22.2, (i) ⇒ (iv)**: the dual eigenvalues of a `Q`-polynomial ordering are distinct
and `EᵢA*₁Eⱼ = 0` for `|i - j| > 1` (`D ≥ 1`). -/
theorem dualEigCond_of_qPolynomial (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (hne : ∀ j, Y.E j ≠ 0) (hD1 : 1 ≤ D) (hY : Y.IsQPolynomial) (x : X) : Y.DualEigCond x := by
  have hherm := Y.E_herm_of_ne hne
  refine ⟨Y.qcoef_one_injective_of_qPolynomial hD1 hne hherm hE0 hY, fun i j hij => ?_⟩
  exact Y.band_of_qpoly hY (Y.vanishing_one hne hherm x) hD1 (by omega)

/-- **Lemma 22.2** (`q-conditions`).  For a symmetric scheme (`SchemeData`) with `E₀ = |X|⁻¹J`,
all `Eⱼ ≠ 0` and `D ≥ 1`, and any base vertex `x`, the following are equivalent:
(i) `Y` is `Q`-polynomial (`IsQPolynomial`); (ii) the band condition on `q^h_{1j}`
(`KreinBand`); (iii) `A*ᵢ(x) = f*ᵢ(A*₁(x))` with `deg f*ᵢ = i` (`DualPolyCond x`);
(iv) the `E*ᵢ(x)V` are the eigenspaces of `A*₁(x)` and `EᵢA*₁(x)Eⱼ = 0` for `|i - j| > 1`
(`DualEigCond x`).  Stated as the chain (i) ⇔ (ii), (ii) ⇔ (iii), (iii) ⇔ (iv). -/
theorem q_conditions (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (hne : ∀ j, Y.E j ≠ 0) (hD1 : 1 ≤ D) (x : X) :
    (Y.IsQPolynomial ↔ Y.KreinBand) ∧ (Y.KreinBand ↔ Y.DualPolyCond x) ∧
      (Y.DualPolyCond x ↔ Y.DualEigCond x) := by
  have hX := Y.card_pos_of_E_ne_zero hne
  have i2 : Y.KreinBand → Y.IsQPolynomial := fun hB =>
    Y.qPolynomial_of_dualPolyCond hX hne x (Y.dualPolyCond_of_kreinBand hX hE0 hne hD1 hB x)
  refine ⟨⟨Y.kreinBand_of_qPolynomial, i2⟩,
    ⟨fun hB => Y.dualPolyCond_of_kreinBand hX hE0 hne hD1 hB x,
      fun hP => Y.kreinBand_of_qPolynomial (Y.qPolynomial_of_dualPolyCond hX hne x hP)⟩,
    ⟨fun hP => Y.dualEigCond_of_qPolynomial hE0 hne hD1
      (Y.qPolynomial_of_dualPolyCond hX hne x hP) x,
      fun hC => Y.dualPolyCond_of_kreinBand hX hE0 hne hD1
        (Y.kreinBand_of_dualEigCond hX hE0 hne x hC) x⟩⟩

/-! ## The HS memo to lecture 25: centralizer of `A*` and the diagram `D_E` -/

/-- **HS memo (lecture 25), (iii)**: if `θ*_h ≠ θ*₀` for `h ≠ 0`, the centralizer of
`A* = A*₁(x)` in the Bose–Mesner algebra is `Span I`. -/
theorem centralizer_dualA (hne : ∀ j, Y.E j ≠ 0)
    (hdual : ∀ h : Fin (D + 1), h ≠ 0 → Y.qcoef 1 h ≠ Y.qcoef 1 0) (x : X)
    {L : Matrix X X ℂ} (hL : L ∈ Y.scheme.boseMesnerSubmodule)
    (hc : L * Y.dualA x 1 = Y.dualA x 1 * L) : ∃ c : ℂ, L = c • (1 : Matrix X X ℂ) := by
  have hX := Y.card_pos_of_E_ne_zero hne
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hL
  set F : Fin (D + 1) → Matrix X X ℂ :=
    fun h => α h • (Y.dualA x 1 * Y.A h - Y.A h * Y.dualA x 1) with hF
  have hsumF : ∑ h, F h = 0 := by
    have : ∑ h, F h = Y.dualA x 1 * L - L * Y.dualA x 1 := by
      rw [← hα, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      show α h • (Y.dualA x 1 * Y.A h - Y.A h * Y.dualA x 1) = _
      rw [smul_sub, Matrix.mul_smul, Matrix.smul_mul]
      rfl
    rw [this, hc, sub_self]
  have hF0 : F 0 = 0 := by
    show α 0 • (Y.dualA x 1 * Y.A 0 - Y.A 0 * Y.dualA x 1) = 0
    rw [show Y.A 0 = 1 from Y.scheme.assocMatrix_zero, Matrix.mul_one, Matrix.one_mul,
      sub_self, smul_zero]
  have hsub : ∑ h : {h : Fin (D + 1) // h ≠ 0}, α h.1 • Y.balancedFamily x h = 0 := by
    have e := Fintype.sum_subtype_add_sum_subtype (fun h : Fin (D + 1) => h ≠ 0) F
    have e2 : ∑ h : {h : Fin (D + 1) // ¬ h ≠ 0}, F h.1 = 0 := by
      refine Finset.sum_eq_zero fun h _ => ?_
      have : h.1 = 0 := not_not.mp h.2
      rw [this, hF0]
    rw [e2, add_zero, hsumF] at e
    exact e
  have hzero := Fintype.linearIndependent_iff.mp
    (Y.linearIndependent_balancedFamily hX hne hdual x) _ hsub
  refine ⟨α 0, ?_⟩
  rw [← hα, Finset.sum_eq_single 0]
  · rw [show Y.scheme.assocMatrix 0 = 1 from Y.scheme.assocMatrix_zero]
  · intro h _ hh
    rw [hzero ⟨h, hh⟩, zero_smul]
  · simp

/-- The representation diagram `D_E` of lectures 25–26 for `E = E₁`: distinct nodes `i, k`
are joined when `q^k_{1i} ≠ 0` or `q^i_{1k} ≠ 0` (for nonzero `Eⱼ` these are equivalent, and
equivalent to the notes' `q^1_{ik} ≠ 0`, by `r2d_krein_zero_perm`; the disjunction makes the
relation symmetric without hypotheses). -/
def diagram : SimpleGraph (Fin (D + 1)) where
  Adj i k := i ≠ k ∧ (Y.krein 1 i k ≠ 0 ∨ Y.krein 1 k i ≠ 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem diagram_adj_iff (hne : ∀ j, Y.E j ≠ 0) (i k : Fin (D + 1)) :
    Y.diagram.Adj i k ↔ i ≠ k ∧ Y.krein 1 i k ≠ 0 := by
  have hX := Y.card_pos_of_E_ne_zero hne
  have e : Y.krein 1 k i ≠ 0 ↔ Y.krein 1 i k ≠ 0 :=
    (Y.r2d_krein_ne_zero_perm hX hne 1 k i)
  show i ≠ k ∧ (Y.krein 1 i k ≠ 0 ∨ Y.krein 1 k i ≠ 0) ↔ _
  rw [e, or_self]

/-- In `D_E` the node `0` is adjacent to the node `1` and to no other node
(`q^k_{10} = δ_{1k}`, Lemma 22.1 (iii)). -/
theorem diagram_adj_zero (hne : ∀ j, Y.E j ≠ 0)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ)) (hD1 : 1 ≤ D)
    (k : Fin (D + 1)) : Y.diagram.Adj 0 k ↔ k = 1 := by
  rw [Y.diagram_adj_iff hne, (Y.krein_zero_left hne hE0 1 k).2]
  have h10 : (1 : Fin (D + 1)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; rw [one_val_of_le hD1] at this; simp at this
  constructor
  · rintro ⟨-, h⟩; by_contra hk; exact h (if_neg hk)
  · rintro rfl; exact ⟨h10.symm, by rw [if_pos rfl]; exact one_ne_zero⟩

/-- `EᵢA*₁(x)Eₖ ≠ 0` for adjacent nodes of `D_E` (Lemma 20.3 (ii)). -/
theorem E_mul_dualA_mul_E_ne_zero_of_adj (hne : ∀ j, Y.E j ≠ 0) (x : X) {i k : Fin (D + 1)}
    (hik : Y.diagram.Adj i k) : Y.E i * Y.dualA x 1 * Y.E k ≠ 0 := by
  have hvan := Y.vanishing_one hne (Y.E_herm_of_ne hne) x
  exact fun h => ((Y.diagram_adj_iff hne i k).1 hik).2 ((hvan i k).1 h)

/-- **HS memo (lecture 25), (ii)** — the notes' Claim 5: if `θ*_h ≠ θ*₀` for `h ≠ 0`, the
diagram `D_E` is connected.  As in the notes: for the set `Δ` of nodes reachable from `0`,
`f = ∑_{i∈Δ} Eᵢ` commutes with `A*`, hence `f ∈ Span I`, hence `Δ` is everything. -/
theorem diagram_connected (hne : ∀ j, Y.E j ≠ 0)
    (hdual : ∀ h : Fin (D + 1), h ≠ 0 → Y.qcoef 1 h ≠ Y.qcoef 1 0) : Y.diagram.Connected := by
  have hX := Y.card_pos_of_E_ne_zero hne
  obtain ⟨x⟩ : Nonempty X := Fintype.card_pos_iff.mp hX
  have hvan := Y.vanishing_one hne (Y.E_herm_of_ne hne) x
  set G := Y.diagram with hG
  set S : Finset (Fin (D + 1)) := Finset.univ.filter (fun k => G.Reachable 0 k) with hS
  have hmemS : ∀ k, k ∈ S ↔ G.Reachable 0 k := fun k => by simp [hS]
  -- off-diagonal blocks vanish
  have hoff : ∀ i k, i ∈ S → k ∉ S →
      Y.E i * Y.dualA x 1 * Y.E k = 0 ∧ Y.E k * Y.dualA x 1 * Y.E i = 0 := by
    intro i k hi hk
    have hik : i ≠ k := fun h => hk (h ▸ hi)
    have hnadj : ¬ G.Adj i k := fun h => hk ((hmemS k).2 (((hmemS i).1 hi).trans h.reachable))
    have h1 : Y.krein 1 i k = 0 := by
      by_contra h; exact hnadj ((Y.diagram_adj_iff hne i k).2 ⟨hik, h⟩)
    have h2 : Y.krein 1 k i = 0 := by
      by_contra h; exact hnadj (((Y.diagram_adj_iff hne k i).2 ⟨hik.symm, h⟩).symm)
    exact ⟨(hvan i k).2 h1, (hvan k i).2 h2⟩
  set f : Matrix X X ℂ := ∑ i ∈ S, Y.E i with hf
  set T : Matrix X X ℂ := ∑ i ∈ S, ∑ k ∈ S, Y.E i * Y.dualA x 1 * Y.E k with hT
  have hsplit : ∀ M : Matrix X X ℂ, M = ∑ k ∈ S, M * Y.E k + ∑ k ∈ Finset.univ.filter (· ∉ S),
      M * Y.E k := by
    intro M
    have : M = ∑ k, M * Y.E k := by rw [← Matrix.mul_sum, Y.E_sum, Matrix.mul_one]
    conv_lhs => rw [this]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    congr 1
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have hsplit' : ∀ M : Matrix X X ℂ, M = ∑ k ∈ S, Y.E k * M + ∑ k ∈ Finset.univ.filter (· ∉ S),
      Y.E k * M := by
    intro M
    have : M = ∑ k, Y.E k * M := by rw [← Matrix.sum_mul, Y.E_sum, Matrix.one_mul]
    conv_lhs => rw [this]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    congr 1
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have hfA : f * Y.dualA x 1 = T := by
    rw [hf, Finset.sum_mul, hT]
    refine Finset.sum_congr rfl fun i hi => ?_
    conv_lhs => rw [hsplit (Y.E i * Y.dualA x 1)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ S)) fun k hk =>
      (hoff i k hi (Finset.mem_filter.1 hk).2).1, add_zero]
  have hAf : Y.dualA x 1 * f = T := by
    rw [hf, Matrix.mul_sum, hT, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    conv_lhs => rw [hsplit' (Y.dualA x 1 * Y.E k)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ S)) fun i hi =>
      by rw [← Matrix.mul_assoc]; exact (hoff k i hk (Finset.mem_filter.1 hi).2).2, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_assoc]
  have hfmem : f ∈ Y.scheme.boseMesnerSubmodule :=
    Submodule.sum_mem _ fun i _ => Y.E_mem i
  obtain ⟨c, hc⟩ := Y.centralizer_dualA hne hdual x hfmem (hfA.trans hAf.symm)
  have hEf : ∀ k, Y.E k * f = if k ∈ S then Y.E k else 0 := by
    intro k
    rw [hf, Matrix.mul_sum]
    split_ifs with hk
    · rw [Finset.sum_eq_single k (fun i _ hik => Y.E_orth k i (Ne.symm hik)) (fun h => absurd hk h),
        Y.E_idem]
    · exact Finset.sum_eq_zero fun i hi => Y.E_orth k i (fun h => hk (h ▸ hi))
  have h0S : (0 : Fin (D + 1)) ∈ S := (hmemS 0).2 (SimpleGraph.Reachable.refl 0)
  have hc1 : c = 1 := by
    have h := hEf 0
    rw [if_pos h0S, hc, Matrix.mul_smul, Matrix.mul_one] at h
    have : (c - 1) • Y.E 0 = 0 := by rw [sub_smul, h, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right (hne 0))
  have hall : ∀ k, k ∈ S := by
    intro k
    by_contra hk
    have h := hEf k
    rw [if_neg hk, hc, hc1, one_smul, Matrix.mul_one] at h
    exact hne k h
  rw [SimpleGraph.connected_iff]
  exact ⟨fun u v => ((hmemS u).1 (hall u)).symm.trans ((hmemS v).1 (hall v)), ⟨0⟩⟩

/-- `IsQPolynomialWrt 1` forces the dual eigenvalues `θ*ᵢ = q₁(i)` to be distinct. -/
theorem qcoef_one_injective_of_wrt_one (hD1 : 1 ≤ D) (hne : ∀ j, Y.E j ≠ 0)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (hW : Y.IsQPolynomialWrt 1) : Function.Injective (Y.qcoef 1) := by
  obtain ⟨σ, hσ0, hσ1, hQ⟩ := hW
  have hne' : ∀ j, (Y.reindex σ).E j ≠ 0 := fun j => hne (σ j)
  have hE0' : (Y.reindex σ).E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ) := by
    show Y.E (σ 0) = _; rw [hσ0, hE0]
  have h := (Y.reindex σ).qcoef_one_injective_of_qPolynomial hD1 hne'
    ((Y.reindex σ).E_herm_of_ne hne') hE0' hQ
  have e : (Y.reindex σ).qcoef 1 = Y.qcoef 1 := by
    funext j; show Y.qcoef (σ 1) j = _; rw [hσ1]
  rwa [e] at h

/-- If the diagram `D_E` is connected, `0` is adjacent only to `1`, and no node of `D_E` has
three distinct neighbours, then `Y` is `Q`-polynomial with respect to `E₁` (Definition 24.1):
`D_E` is a path `0 - 1 - σ2 - ⋯ - σD`, the reordered scheme satisfies the band condition, and
Lemma 22.2 (ii) ⇒ (i) applies. -/
theorem qPolynomialWrt_one_of_diagram (hD1 : 1 ≤ D) (hne : ∀ j, Y.E j ≠ 0)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (hconn : Y.diagram.Connected)
    (hdeg : ∀ i u v w, Y.diagram.Adj i u → Y.diagram.Adj i v → Y.diagram.Adj i w →
      u = v ∨ u = w ∨ v = w) : Y.IsQPolynomialWrt 1 := by
  have : Nonempty X := Fintype.card_pos_iff.mp (Y.card_pos_of_E_ne_zero hne)
  obtain ⟨σ, hσ0, hσ1, hσadj⟩ := PathOrder.exists_path_order Y.diagram hconn
    (Y.diagram_adj_zero hne hE0 hD1) hdeg
  have hσ1' : σ 1 = 1 := hσ1 1 (one_val_of_le hD1)
  refine ⟨σ, hσ0, hσ1', ?_⟩
  have hne' : ∀ j, (Y.reindex σ).E j ≠ 0 := fun j => hne (σ j)
  have hE0' : (Y.reindex σ).E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ) := by
    show Y.E (σ 0) = _; rw [hσ0, hE0]
  have hkr : ∀ h j, (Y.reindex σ).krein 1 h j = Y.krein 1 (σ h) (σ j) := by
    intro h j; show Y.krein (σ 1) (σ h) (σ j) = _; rw [hσ1']
  have hB : (Y.reindex σ).KreinBand := by
    refine ⟨fun h j hhj => ?_, fun h j hhj => ?_⟩
    · rw [hkr]
      have hnadj : ¬ Y.diagram.Adj (σ h) (σ j) := fun had => by
        have := (hσadj h j).1 had; omega
      have hhj' : σ h ≠ σ j := fun e => by
        have := σ.injective e; subst this; omega
      by_contra hk
      exact hnadj ((Y.diagram_adj_iff hne _ _).2 ⟨hhj', hk⟩)
    · rw [hkr]
      exact ((Y.diagram_adj_iff hne _ _).1 ((hσadj h j).2 hhj)).2
  exact ((Y.reindex σ).q_conditions hE0' hne' hD1 (Classical.arbitrary X)).1.2 hB

/-- **HS memo (lecture 25), the case `D = 2`** (and trivially `D = 1`): if `θ*₀ ≠ θ*₁, θ*₂`,
then `Y` is `Q`-polynomial with respect to `E = E₁`.  (Connectivity of `D_E` suffices, since
a node can have at most two neighbours among three nodes.) -/
theorem qPolynomialWrt_one_of_le_two (hD1 : 1 ≤ D) (hD2 : D ≤ 2) (hne : ∀ j, Y.E j ≠ 0)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (hdual : ∀ h : Fin (D + 1), h ≠ 0 → Y.qcoef 1 h ≠ Y.qcoef 1 0) : Y.IsQPolynomialWrt 1 := by
  refine Y.qPolynomialWrt_one_of_diagram hD1 hne hE0 (Y.diagram_connected hne hdual) ?_
  intro i u v w hu hv hw
  have h1 := hu.ne; have h2 := hv.ne; have h3 := hw.ne
  simp only [ne_eq, Fin.ext_iff] at h1 h2 h3 ⊢
  have := i.isLt; have := u.isLt; have := v.isLt; have := w.isLt
  omega

/-- **The "Note" of the HS memo to lecture 25, settled.**  For `D = 2` and `θ*₀ ≠ θ*₁, θ*₂`,
necessarily `θ*₁ ≠ θ*₂`: the scheme is then `Q`-polynomial with respect to `E₁`, and the dual
eigenvalues of a `Q`-polynomial ordering are distinct.  So the case `θ*₁ = θ*₂` the memo asks
about does not occur. -/
theorem theta_one_ne_theta_two_of_D_eq_two (hD : D = 2) (hne : ∀ j, Y.E j ≠ 0)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (hdual : ∀ h : Fin (D + 1), h ≠ 0 → Y.qcoef 1 h ≠ Y.qcoef 1 0) :
    Function.Injective (Y.qcoef 1) :=
  Y.qcoef_one_injective_of_wrt_one (by omega) hne hE0
    (Y.qPolynomialWrt_one_of_le_two (by omega) (by omega) hne hE0 hdual)

/-! ## Theorem 24.1, (ic) ⇒ (ia) -/

/-- The eigenvalues of `A_aA_b = ∑_h p^h_{ab}A_h` on `Eᵢ`:
`pₐ(i) p_b(i) = ∑_h p^h_{ab} p_h(i)`. -/
theorem pcoef_mul_pcoef (hne : ∀ j, Y.E j ≠ 0) (a b i : Fin (D + 1)) :
    Y.pcoef a i * Y.pcoef b i = ∑ h, (Y.scheme.p h a b : ℂ) * Y.pcoef h i := by
  have h1 : Y.E i * (Y.A a * Y.A b) = (Y.pcoef a i * Y.pcoef b i) • Y.E i := by
    rw [← Matrix.mul_assoc, Y.E_mul_A, Matrix.smul_mul, Y.E_mul_A, smul_smul]
  have h2 : Y.E i * (Y.A a * Y.A b)
      = (∑ h, (Y.scheme.p h a b : ℂ) * Y.pcoef h i) • Y.E i := by
    rw [show Y.A a * Y.A b = ∑ h, (Y.scheme.p h a b : ℂ) • Y.A h from
      Y.scheme.assocMatrix_mul a b, Matrix.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Matrix.mul_smul, Y.E_mul_A, smul_smul]
  have h3 : (Y.pcoef a i * Y.pcoef b i - ∑ h, (Y.scheme.p h a b : ℂ) * Y.pcoef h i)
      • Y.E i = 0 := by
    rw [sub_smul, ← h1, ← h2, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right (hne i))

/-- **Theorem 24.1, (ic) ⇒ (ia), Claims 1–2 of lecture 25**, for an arbitrary pair `(i,j)`:
if the balanced condition (`BalancedPair`) holds for `(i,j)` and `θ*_h ≠ θ*₀` (`h ≠ 0`),
then at every base vertex `w`
`A_iA*A_j - A_jA*A_i = ∑_{h≠0} r^h_{ij}(A*A_h - A_hA*)` with
`r^h_{ij} = p^h_{ij}(θ*_i - θ*_j)/(θ*₀ - θ*_h)` (`balancedCoeff`). -/
theorem balancedAt_of_balancedPair (hne : ∀ j, Y.E j ≠ 0)
    (hdual : ∀ h : Fin (D + 1), h ≠ 0 → Y.qcoef 1 h ≠ Y.qcoef 1 0) {i j : Fin (D + 1)}
    (hP : Y.BalancedPair (Y.E 1) i j) (w : X) : Y.BalancedAt w i j (Y.balancedCoeff i j) := by
  have hX := Y.card_pos_of_E_ne_zero hne
  have hcard : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hX)
  unfold BalancedAt
  ext x y
  obtain ⟨h, hxy, -⟩ := Y.scheme.rel_total x y
  by_cases hh : h = 0
  · subst hh
    have hxy' : x = y := (Y.scheme.rel_zero x y).mp hxy
    subst hxy'
    rw [Matrix.sub_apply, Y.A_mul_dualA_mul_A_apply, Y.A_mul_dualA_mul_A_apply, Matrix.sum_apply]
    have e1 : Finset.univ.filter (fun z => Y.scheme.rel i x z ∧ Y.scheme.rel j z x)
        = Finset.univ.filter (fun z => Y.scheme.rel j x z ∧ Y.scheme.rel i z x) :=
      Finset.filter_congr fun z _ => by rw [Y.symm i x z, Y.symm j z x]; exact and_comm
    rw [e1, sub_self]
    symm
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [Matrix.smul_apply, Y.commutator_apply, sub_self, zero_mul, smul_zero]
  · rw [Matrix.sub_apply, Y.A_mul_dualA_mul_A_apply, Y.A_mul_dualA_mul_A_apply,
      Y.balancedRHS_apply w _ hh hxy]
    simp only [Y.r2e_dualA_apply_self]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp (hP x y)
    have hx := congrFun hα x
    have hw := congrFun hα w
    rw [Pi.smul_apply, Pi.sub_apply, Pi.sub_apply, Y.deltaSum_apply, Y.deltaSum_apply,
      Y.rho_E_apply, Y.rho_E_apply, smul_eq_mul] at hx hw
    have hsum : ∀ a b : Fin (D + 1),
        ∑ z ∈ Finset.univ.filter (fun z => Y.scheme.rel a x z ∧ Y.scheme.rel b z y), Y.E 1 z x
          = (Y.scheme.p h a b : ℂ) * (1 / (Fintype.card X : ℂ) * Y.qcoef 1 a) := by
      intro a b
      rw [Finset.sum_congr rfl (fun z hz => Y.r2e_E_apply_of_rel (j := 1)
        ((Y.symm a x z).mp (Finset.mem_filter.mp hz).2.1)), Finset.sum_const,
        Y.scheme.p_spec h a b x y hxy, nsmul_eq_mul]
    rw [hsum, hsum, Y.r2e_E_apply_of_rel (i := 0) ((Y.scheme.rel_zero x x).mpr rfl),
      Y.r2e_E_apply_of_rel ((Y.symm h x y).mp hxy), Y.scheme.p_comm h j i] at hx
    have hαeq : α = Y.balancedCoeff i j h := by
      have hd : Y.qcoef 1 0 - Y.qcoef 1 h ≠ 0 := sub_ne_zero.mpr (Ne.symm (hdual h hh))
      rw [balancedCoeff, eq_div_iff hd]
      apply mul_left_cancel₀ (one_div_ne_zero hcard)
      linear_combination hx
    rw [← hαeq]
    linear_combination (-(Fintype.card X : ℂ)) * hw

/-- Sandwiching the identity of Claim 2 between `E_a` and `E_k`:
`(p_i(a)p_j(k) - p_j(a)p_i(k)) E_aA*E_k = (∑_{h≠0} r_h(p_h(k) - p_h(a))) E_aA*E_k`. -/
theorem sandwich_of_balancedAt (x : X) {i j : Fin (D + 1)} {r : Fin (D + 1) → ℂ}
    (hr : Y.BalancedAt x i j r) (a k : Fin (D + 1)) :
    (Y.pcoef i a * Y.pcoef j k - Y.pcoef j a * Y.pcoef i k)
        • (Y.E a * Y.dualA x 1 * Y.E k)
      = (∑ h ∈ Finset.univ.filter (fun h : Fin (D + 1) => h ≠ 0),
          r h * (Y.pcoef h k - Y.pcoef h a)) • (Y.E a * Y.dualA x 1 * Y.E k) := by
  have key : ∀ m n, Y.E a * (Y.A m * Y.dualA x 1 * Y.A n) * Y.E k
      = (Y.pcoef m a * Y.pcoef n k) • (Y.E a * Y.dualA x 1 * Y.E k) := by
    intro m n
    calc _ = (Y.E a * Y.A m) * Y.dualA x 1 * (Y.A n * Y.E k) := by
            simp only [Matrix.mul_assoc]
      _ = _ := by
            rw [Y.E_mul_A, Y.A_mul_E]
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            rw [mul_comm]
  have key2 : ∀ h, Y.E a * (Y.dualA x 1 * Y.A h - Y.A h * Y.dualA x 1) * Y.E k
      = (Y.pcoef h k - Y.pcoef h a) • (Y.E a * Y.dualA x 1 * Y.E k) := by
    intro h
    have e1 : Y.E a * (Y.dualA x 1 * Y.A h) * Y.E k
        = Y.pcoef h k • (Y.E a * Y.dualA x 1 * Y.E k) := by
      calc _ = Y.E a * Y.dualA x 1 * (Y.A h * Y.E k) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [Y.A_mul_E, Matrix.mul_smul]
    have e2 : Y.E a * (Y.A h * Y.dualA x 1) * Y.E k
        = Y.pcoef h a • (Y.E a * Y.dualA x 1 * Y.E k) := by
      calc _ = (Y.E a * Y.A h) * Y.dualA x 1 * Y.E k := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [Y.E_mul_A]; simp only [Matrix.smul_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, e1, e2, sub_smul]
  have h1 := congrArg (fun M => Y.E a * M * Y.E k) hr
  rw [Matrix.mul_sub, Matrix.sub_mul, key, key, ← sub_smul, Matrix.mul_sum,
    Matrix.sum_mul] at h1
  rw [h1, Finset.sum_smul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, key2, smul_smul]

/-- A quadratic `At² + Bt + C` with three distinct roots is zero. -/
theorem quadratic_three_roots {A B C t₁ t₂ t₃ : ℂ} (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃)
    (h23 : t₂ ≠ t₃) (e1 : A * t₁ ^ 2 + B * t₁ + C = 0) (e2 : A * t₂ ^ 2 + B * t₂ + C = 0)
    (e3 : A * t₃ ^ 2 + B * t₃ + C = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have g12 : A * (t₁ + t₂) + B = 0 := by
    have : (t₁ - t₂) * (A * (t₁ + t₂) + B) = 0 := by linear_combination e1 - e2
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h12)
  have g13 : A * (t₁ + t₃) + B = 0 := by
    have : (t₁ - t₃) * (A * (t₁ + t₃) + B) = 0 := by linear_combination e1 - e3
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h13)
  have hA : A = 0 := by
    have : (t₂ - t₃) * A = 0 := by linear_combination g12 - g13
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h23)
  have hB : B = 0 := by rw [hA] at g12; simpa using g12
  refine ⟨hA, hB, ?_⟩
  rw [hA, hB] at e1; simpa using e1

/-- The scalar heart of Claim 6 (lecture 26), in the form used here.  Let
`s = θᵢ, t = θₖ` (`θ = p₁`), `uᵢ = p₂(i)`, `vᵢ = p₃(i)` etc., with
`s² = κ + as + c₂uᵢ`, `suᵢ = bs + euᵢ + c₃vᵢ` (`κ = p^0_{11}`, `a = p^1_{11}`,
`c₂ = p^2_{11}`, `b = p^1_{12}`, `e = p^2_{12}`, `c₃ = p^3_{12}`), and suppose the sandwiched
identity `suₖ - uᵢt = r₁(t-s) + r₂(uₖ-uᵢ) + r₃(vₖ-vᵢ)` holds with `s ≠ t`.  Then `t` is a root
of the quadratic `r₃t² + Bt + C` with `B, C` depending only on `s`. -/
theorem quadratic_of_sandwich {κ a c₂ b e c₃ r₁ r₂ r₃ s t uᵢ uₖ vᵢ vₖ : ℂ} (hst : s ≠ t)
    (Rs : s * s = κ + a * s + c₂ * uᵢ) (Rt : t * t = κ + a * t + c₂ * uₖ)
    (Ss : s * uᵢ = b * s + e * uᵢ + c₃ * vᵢ) (St : t * uₖ = b * t + e * uₖ + c₃ * vₖ)
    (hE : s * uₖ - uᵢ * t = r₁ * (t - s) + r₂ * (uₖ - uᵢ) + r₃ * (vₖ - vᵢ)) :
    r₃ * t ^ 2 + (r₃ * s - r₃ * (a + e) + c₃ * r₂ - c₃ * s) * t
      + (r₃ * s ^ 2 - (r₃ * (a + e) - c₃ * r₂) * s + r₃ * (a * e - κ - b * c₂)
        - c₃ * r₂ * a + c₂ * c₃ * r₁ - c₃ * κ) = 0 := by
  have hPi : c₂ * uᵢ = s ^ 2 - a * s - κ := by linear_combination (-1 : ℂ) * Rs
  have hPk : c₂ * uₖ = t ^ 2 - a * t - κ := by linear_combination (-1 : ℂ) * Rt
  have hQi : c₂ * c₃ * vᵢ = s * (c₂ * uᵢ) - b * c₂ * s - e * (c₂ * uᵢ) := by
    linear_combination (-c₂) * Ss
  have hQk : c₂ * c₃ * vₖ = t * (c₂ * uₖ) - b * c₂ * t - e * (c₂ * uₖ) := by
    linear_combination (-c₂) * St
  have key : (t - s) * (r₃ * t ^ 2 + (r₃ * s - r₃ * (a + e) + c₃ * r₂ - c₃ * s) * t
      + (r₃ * s ^ 2 - (r₃ * (a + e) - c₃ * r₂) * s + r₃ * (a * e - κ - b * c₂)
        - c₃ * r₂ * a + c₂ * c₃ * r₁ - c₃ * κ)) = 0 := by
    linear_combination (-(c₂ * c₃)) * hE + (c₃ * r₂ + r₃ * (s - e) - c₃ * t) * hPi
      + (-c₃ * r₂ - r₃ * (t - e) + c₃ * s) * hPk + r₃ * hQi - r₃ * hQk
  exact (mul_eq_zero.mp key).resolve_left (sub_ne_zero.mpr hst.symm)

theorem two_val_of_le {D : ℕ} (hD : 2 ≤ D) : ((2 : Fin (D + 1)) : ℕ) = 2 := by
  show 2 % (D + 1) = 2; exact Nat.mod_eq_of_lt (by omega)

theorem three_val_of_le {D : ℕ} (hD : 3 ≤ D) : ((3 : Fin (D + 1)) : ℕ) = 3 := by
  show 3 % (D + 1) = 3; exact Nat.mod_eq_of_lt (by omega)

/-- A sum over `Fin (D+1)` whose terms vanish beyond `3`. -/
theorem sum_eq_four {D : ℕ} (hD : 3 ≤ D) (f : Fin (D + 1) → ℂ)
    (hf : ∀ h : Fin (D + 1), 3 < (h : ℕ) → f h = 0) :
    ∑ h, f h = f 0 + f 1 + f 2 + f 3 := by
  have v1 := one_val_of_le (show 1 ≤ D by omega)
  have v2 := two_val_of_le (show 2 ≤ D by omega)
  have v3 := three_val_of_le hD
  rw [← Finset.sum_subset (Finset.subset_univ ({0, 1, 2, 3} : Finset (Fin (D + 1))))
    (fun h _ hh => hf h (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, v1, v2, v3,
        Fin.val_zero] at hh
      omega))]
  have n01 : (0 : Fin (D + 1)) ≠ 1 := fun e => by
    have := congrArg Fin.val e; rw [v1] at this; simp at this
  have n02 : (0 : Fin (D + 1)) ≠ 2 := fun e => by
    have := congrArg Fin.val e; rw [v2] at this; simp at this
  have n03 : (0 : Fin (D + 1)) ≠ 3 := fun e => by
    have := congrArg Fin.val e; rw [v3] at this; simp at this
  have n12 : (1 : Fin (D + 1)) ≠ 2 := fun e => by
    have := congrArg Fin.val e; rw [v1, v2] at this; simp at this
  have n13 : (1 : Fin (D + 1)) ≠ 3 := fun e => by
    have := congrArg Fin.val e; rw [v1, v3] at this; simp at this
  have n23 : (2 : Fin (D + 1)) ≠ 3 := fun e => by
    have := congrArg Fin.val e; rw [v2, v3] at this; simp at this
  rw [Finset.sum_insert (by simp [n01, n02, n03]), Finset.sum_insert (by simp [n12, n13]),
    Finset.sum_insert (by simp [n23]), Finset.sum_singleton]
  ring

/-- **Theorem 24.1, (ic) ⇒ (ia), Claim 6 (lecture 26)**: for `D ≥ 3`, a `P`-polynomial scheme
(`IsPTriangle`) with `θ*_h ≠ θ*₀` (`h ≠ 0`) satisfying the matrix identity of Claim 2 for the
pair `(1,2)`: no node of `D_E` has three distinct neighbours.

Proof (differs from the notes): instead of the cubic relation of Claim 4, which the notes
derive from Claim 3 using `θ*₁ ≠ θ*₂` (an assumption the notes do not justify, cf. the HS memo
of lecture 25), we sandwich the identity of Claim 2 between `Eᵢ` and `Eₖ` directly and use
the three-term recurrences for `A₂, A₃`.  For each neighbour `k` of `i` this puts `θₖ` among
the roots of a quadratic whose leading coefficient is `r^3_{12}`; if this quadratic vanished
identically then `r^3_{12} = 0`, so `θ*₁ = θ*₂`, so all `r^h_{12} = 0`, and the quadratic
reduces to `-c₃(θᵢt + k)`, which is not identically zero. -/
theorem diagram_deg_le_two (hD : 3 ≤ D) (hne : ∀ j, Y.E j ≠ 0)
    (htri : Y.scheme.IsPTriangle) (hinj : Function.Injective (Y.pcoef 1))
    (hdual : ∀ h : Fin (D + 1), h ≠ 0 → Y.qcoef 1 h ≠ Y.qcoef 1 0)
    (hbal : ∀ w, Y.BalancedAt w 1 2 (Y.balancedCoeff 1 2)) :
    ∀ i u v w, Y.diagram.Adj i u → Y.diagram.Adj i v → Y.diagram.Adj i w →
      u = v ∨ u = w ∨ v = w := by
  have hX := Y.card_pos_of_E_ne_zero hne
  obtain ⟨x⟩ : Nonempty X := Fintype.card_pos_iff.mp hX
  have v1 := one_val_of_le (show 1 ≤ D by omega)
  have v2 := two_val_of_le (show 2 ≤ D by omega)
  have v3 := three_val_of_le hD
  have n10 : (1 : Fin (D + 1)) ≠ 0 := fun e => by
    have := congrArg Fin.val e; rw [v1] at this; simp at this
  have n20 : (2 : Fin (D + 1)) ≠ 0 := fun e => by
    have := congrArg Fin.val e; rw [v2] at this; simp at this
  have n30 : (3 : Fin (D + 1)) ≠ 0 := fun e => by
    have := congrArg Fin.val e; rw [v3] at this; simp at this
  have n12 : (1 : Fin (D + 1)) ≠ 2 := fun e => by
    have := congrArg Fin.val e; rw [v1, v2] at this; simp at this
  -- the parameters
  set κ : ℂ := (Y.scheme.p 0 1 1 : ℂ) with hκ
  set a : ℂ := (Y.scheme.p 1 1 1 : ℂ)
  set c₂ : ℂ := (Y.scheme.p 2 1 1 : ℂ)
  set b : ℂ := (Y.scheme.p 1 1 2 : ℂ)
  set e : ℂ := (Y.scheme.p 2 1 2 : ℂ)
  set c₃ : ℂ := (Y.scheme.p 3 1 2 : ℂ) with hc₃
  set r₁ := Y.balancedCoeff 1 2 1 with hr₁
  set r₂ := Y.balancedCoeff 1 2 2 with hr₂
  set r₃ := Y.balancedCoeff 1 2 3 with hr₃
  have hκ0 : κ ≠ 0 := Nat.cast_ne_zero.mpr
    (Y.kval_ne_zero_of_rel (Y.rel_exists_of_E_ne_zero hne 1))
  have hc₃0 : c₃ ≠ 0 := Nat.cast_ne_zero.mpr (htri.2.2.2.1 3 1 2 (by rw [v1, v2, v3]))
  -- the recurrences
  have Rs : ∀ i, Y.pcoef 1 i * Y.pcoef 1 i = κ + a * Y.pcoef 1 i + c₂ * Y.pcoef 2 i := by
    intro i
    rw [Y.pcoef_mul_pcoef hne, sum_eq_four hD _ (fun h hh => by
      rw [htri.1 h 1 1 (by rw [v1]; omega), Nat.cast_zero, zero_mul]),
      htri.1 3 1 1 (by rw [v1, v3]; omega), Y.pcoef_zero_row hne]
    push_cast; ring
  have Ss : ∀ i, Y.pcoef 1 i * Y.pcoef 2 i
      = b * Y.pcoef 1 i + e * Y.pcoef 2 i + c₃ * Y.pcoef 3 i := by
    intro i
    rw [Y.pcoef_mul_pcoef hne, sum_eq_four hD _ (fun h hh => by
      rw [htri.1 h 1 2 (by rw [v1, v2]; omega), Nat.cast_zero, zero_mul]),
      Y.p_zero_of_ne hX n12]
    push_cast; ring
  -- the sandwiched identity for neighbours
  have hE : ∀ i k, Y.diagram.Adj i k →
      Y.pcoef 1 i * Y.pcoef 2 k - Y.pcoef 2 i * Y.pcoef 1 k
        = r₁ * (Y.pcoef 1 k - Y.pcoef 1 i) + r₂ * (Y.pcoef 2 k - Y.pcoef 2 i)
          + r₃ * (Y.pcoef 3 k - Y.pcoef 3 i) := by
    intro i k hik
    have hM := Y.E_mul_dualA_mul_E_ne_zero_of_adj hne x hik
    have h1 := Y.sandwich_of_balancedAt x (hbal x) i k
    have h2 : (Y.pcoef 1 i * Y.pcoef 2 k - Y.pcoef 2 i * Y.pcoef 1 k
        - ∑ h ∈ Finset.univ.filter (fun h : Fin (D + 1) => h ≠ 0),
          Y.balancedCoeff 1 2 h * (Y.pcoef h k - Y.pcoef h i))
          • (Y.E i * Y.dualA x 1 * Y.E k) = 0 := by rw [sub_smul, h1, sub_self]
    rw [sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hM), Finset.sum_filter,
      sum_eq_four hD _ (fun h hh => by
        have h0 : h ≠ 0 := fun e => by rw [e] at hh; simp at hh
        rw [if_pos h0, balancedCoeff, htri.1 h 1 2 (by rw [v1, v2]; omega)]
        simp),
      if_neg (not_not.mpr rfl), if_pos n10, if_pos n20, if_pos n30, zero_add]
  -- each neighbour gives a root of the same quadratic
  have hroot : ∀ i k, Y.diagram.Adj i k →
      r₃ * Y.pcoef 1 k ^ 2 + (r₃ * Y.pcoef 1 i - r₃ * (a + e) + c₃ * r₂ - c₃ * Y.pcoef 1 i)
          * Y.pcoef 1 k
        + (r₃ * Y.pcoef 1 i ^ 2 - (r₃ * (a + e) - c₃ * r₂) * Y.pcoef 1 i
          + r₃ * (a * e - κ - b * c₂) - c₃ * r₂ * a + c₂ * c₃ * r₁ - c₃ * κ) = 0 := by
    intro i k hik
    exact quadratic_of_sandwich (fun hst => hik.ne (hinj hst)) (Rs i) (Rs k) (Ss i) (Ss k)
      (hE i k hik)
  intro i u v w hu hv hw
  by_contra hcon
  push Not at hcon
  obtain ⟨huv, huw, hvw⟩ := hcon
  obtain ⟨hA, hB, hC⟩ := quadratic_three_roots (fun h => huv (hinj h))
    (fun h => huw (hinj h)) (fun h => hvw (hinj h)) (hroot i u hu) (hroot i v hv) (hroot i w hw)
  -- `r₃ = 0` forces `θ*₁ = θ*₂`, hence `r₁ = r₂ = 0`
  have hd3 : Y.qcoef 1 0 - Y.qcoef 1 3 ≠ 0 := sub_ne_zero.mpr (Ne.symm (hdual 3 n30))
  have h12 : Y.qcoef 1 1 - Y.qcoef 1 2 = 0 := by
    rw [hr₃, balancedCoeff, div_eq_zero_iff] at hA
    rcases hA with hA | hA
    · exact (mul_eq_zero.mp hA).resolve_left hc₃0
    · exact absurd hA hd3
  have hr10 : r₁ = 0 := by rw [hr₁, balancedCoeff, h12, mul_zero, zero_div]
  have hr20 : r₂ = 0 := by rw [hr₂, balancedCoeff, h12, mul_zero, zero_div]
  rw [hA, hr20] at hB
  have hs : Y.pcoef 1 i = 0 := by
    have : c₃ * Y.pcoef 1 i = 0 := by linear_combination -hB
    exact (mul_eq_zero.mp this).resolve_left hc₃0
  rw [hA, hr10, hr20, hs] at hC
  have : c₃ * κ = 0 := by linear_combination -hC
  exact mul_ne_zero hc₃0 hκ0 this

/-- `P`-polynomial schemes have distinct eigenvalues `θᵢ = p₁(i)` (via Lemma 18.1). -/
theorem pcoef_one_injective_of_isPTriangle (hD1 : 1 ≤ D) (hne : ∀ j, Y.E j ≠ 0)
    (htri : Y.scheme.IsPTriangle) : Function.Injective (Y.pcoef 1) := by
  have hX := Y.card_pos_of_E_ne_zero hne
  haveI : Nonempty X := Fintype.card_pos_iff.mp hX
  have hnd := Y.rel_exists_of_E_ne_zero hne
  obtain ⟨f, hf⟩ := Y.scheme.exists_poly_of_rel_iff_dist Y.symm hnd hD1
    (Y.scheme.relGraph_connected_of_isPTriangle Y.symm hD1 htri)
    (Y.scheme.rel_iff_dist_of_isPTriangle Y.symm hD1 htri)
  exact Y.pcoef_one_injective_of_poly hne f fun i => (hf i).2

/-- **Theorem 24.1** (`balanced`), **(ic) ⇒ (ia)**, for `E = E₁`.  Let `Y` be `P`-polynomial
(`IsPTriangle`, i.e. `(X,R₁)` distance-regular with `R_i` the distance-`i` relation), and
suppose the representation `ρ : x ↦ E₁x̂` is nondegenerate and the balanced condition holds
for the pair `(1,2)`.  Then `Y` is `Q`-polynomial with respect to `E₁` (Definition 24.1).

Differences from the notes: `hne` (each `Eⱼ ≠ 0`) and `hE0` (`E₀ = |X|⁻¹J`) record that the
`Eⱼ` are the primitive idempotents with the trivial one first.  The notes' proof of Claim 6
(via Claim 3 and Claim 4) uses `θ*₁ ≠ θ*₂` without justification; here Claim 6 is proved by
`diagram_deg_le_two` without that assumption, and `θ*₁ ≠ θ*₂` is then a consequence
(`theta_one_ne_theta_two_of_balanced`).  The case `D ≤ 2` (the HS memo) needs only
nondegeneracy (`qPolynomialWrt_one_of_le_two`). -/
theorem qPolynomialWrt_one_of_balanced (hD1 : 1 ≤ D) (hne : ∀ j, Y.E j ≠ 0)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (htri : Y.scheme.IsPTriangle) (hnd : Function.Injective (rho (Y.E 1)))
    (hbal : Y.BalancedPair (Y.E 1) 1 2) : Y.IsQPolynomialWrt 1 := by
  have hdual : ∀ h : Fin (D + 1), h ≠ 0 → Y.qcoef 1 h ≠ Y.qcoef 1 0 :=
    (Y.injective_col_iff hne 1).mp hnd
  by_cases hD : D ≤ 2
  · exact Y.qPolynomialWrt_one_of_le_two hD1 hD hne hE0 hdual
  · push Not at hD
    exact Y.qPolynomialWrt_one_of_diagram hD1 hne hE0 (Y.diagram_connected hne hdual)
      (Y.diagram_deg_le_two hD hne htri (Y.pcoef_one_injective_of_isPTriangle hD1 hne htri)
        hdual (Y.balancedAt_of_balancedPair hne hdual hbal))

/-- Terwilliger's claim recorded in the HS memo of lecture 25 (March 7, 1995): under (ic),
`θ*₁ = θ*₂` does not occur.  In fact all of `θ*₀, …, θ*_D` are then distinct. -/
theorem theta_injective_of_balanced (hD1 : 1 ≤ D) (hne : ∀ j, Y.E j ≠ 0)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (htri : Y.scheme.IsPTriangle) (hnd : Function.Injective (rho (Y.E 1)))
    (hbal : Y.BalancedPair (Y.E 1) 1 2) : Function.Injective (Y.qcoef 1) :=
  Y.qcoef_one_injective_of_wrt_one hD1 hne hE0
    (Y.qPolynomialWrt_one_of_balanced hD1 hne hE0 htri hnd hbal)

/-- The special case `θ*₁ ≠ θ*₂` of `theta_injective_of_balanced` (needs `D ≥ 2`). -/
theorem theta_one_ne_theta_two_of_balanced (hD : 2 ≤ D) (hne : ∀ j, Y.E j ≠ 0)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (htri : Y.scheme.IsPTriangle) (hnd : Function.Injective (rho (Y.E 1)))
    (hbal : Y.BalancedPair (Y.E 1) 1 2) : Y.qcoef 1 1 ≠ Y.qcoef 1 2 := by
  intro h
  have := Y.theta_injective_of_balanced (by omega) hne hE0 htri hnd hbal h
  have := congrArg Fin.val this
  rw [one_val_of_le (by omega), two_val_of_le hD] at this
  omega

/-- **Theorem 24.1** (`balanced`), **part (i), the full equivalence** (ia) ⇔ (ib) ⇔ (ic), for
`E = E₁` in a `P`-polynomial symmetric scheme (`D ≥ 1`):

* (ia) `Y` is `Q`-polynomial with respect to `E₁`;
* (ib) `ρ` is nondegenerate and the balanced condition holds for every pair `(i,j)`;
* (ic) `ρ` is nondegenerate and the balanced condition holds for `(1,2)`.

(ia) ⇒ (ib) is `balanced_theorem` (applied to the reordering witnessing (ia)), (ib) ⇒ (ic) is
trivial, (ic) ⇒ (ia) is `qPolynomialWrt_one_of_balanced`. -/
theorem balanced_iff (hD1 : 1 ≤ D) (hne : ∀ j, Y.E j ≠ 0)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (htri : Y.scheme.IsPTriangle) :
    (Y.IsQPolynomialWrt 1 ↔
      (Function.Injective (rho (Y.E 1)) ∧ ∀ i j, Y.BalancedPair (Y.E 1) i j)) ∧
    ((Function.Injective (rho (Y.E 1)) ∧ ∀ i j, Y.BalancedPair (Y.E 1) i j) ↔
      (Function.Injective (rho (Y.E 1)) ∧ Y.BalancedPair (Y.E 1) 1 2)) := by
  have hab : Y.IsQPolynomialWrt 1 →
      (Function.Injective (rho (Y.E 1)) ∧ ∀ i j, Y.BalancedPair (Y.E 1) i j) := by
    rintro ⟨σ, hσ0, hσ1, hQ⟩
    have hne' : ∀ j, (Y.reindex σ).E j ≠ 0 := fun j => hne (σ j)
    have hE0' : (Y.reindex σ).E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ) := by
      show Y.E (σ 0) = _; rw [hσ0, hE0]
    have h := (Y.reindex σ).balanced_theorem hD1 hne' ((Y.reindex σ).E_herm_of_ne hne') hE0' hQ
    have hE1 : (Y.reindex σ).E 1 = Y.E 1 := by show Y.E (σ 1) = _; rw [hσ1]
    rw [hE1] at h
    exact ⟨h.1, fun i j => h.2.1 i j⟩
  have hca : (Function.Injective (rho (Y.E 1)) ∧ Y.BalancedPair (Y.E 1) 1 2) →
      Y.IsQPolynomialWrt 1 := fun h =>
    Y.qPolynomialWrt_one_of_balanced hD1 hne hE0 htri h.1 h.2
  refine ⟨⟨hab, fun h => hca ⟨h.1, h.2 1 2⟩⟩, ⟨fun h => ⟨h.1, h.2 1 2⟩,
    fun h => hab (hca h)⟩⟩

/-- Reindexing twice is reindexing once. -/
theorem reindex_reindex (τ σ : Equiv.Perm (Fin (D + 1))) :
    (Y.reindex τ).reindex σ = Y.reindex (σ.trans τ) := rfl

/-- `IsQPolynomialWrt` is invariant under reorderings fixing `E₀`. -/
theorem isQPolynomialWrt_reindex_iff (τ : Equiv.Perm (Fin (D + 1))) (hτ0 : τ 0 = 0)
    (j : Fin (D + 1)) : (Y.reindex τ).IsQPolynomialWrt j ↔ Y.IsQPolynomialWrt (τ j) := by
  constructor
  · rintro ⟨σ, hσ0, hσ1, hQ⟩
    refine ⟨σ.trans τ, by simp [hσ0, hτ0], by simp [hσ1], ?_⟩
    rw [← Y.reindex_reindex]; exact hQ
  · rintro ⟨σ, hσ0, hσ1, hQ⟩
    refine ⟨σ.trans τ.symm, ?_, ?_, ?_⟩
    · simp only [Equiv.trans_apply, hσ0]; rw [Equiv.symm_apply_eq, hτ0]
    · simp only [Equiv.trans_apply, hσ1, Equiv.symm_apply_apply]
    · have e : (σ.trans τ.symm).trans τ = σ := by ext; simp
      rw [Y.reindex_reindex, e]; exact hQ

/-- **Theorem 24.1** (`balanced`), **part (i)** for an arbitrary primitive idempotent `E = Eⱼ`
of a `P`-polynomial symmetric scheme (`D ≥ 1`), with `ρ : x ↦ Eⱼx̂`:
(ia) `Y` is `Q`-polynomial with respect to `Eⱼ` ⇔ (ib) ⇔ (ic).
For `j = 0` all three conditions fail (`ρ` is constant); for `j ≠ 0` reorder the idempotents
by the transposition `(1 j)` and apply `balanced_iff`. -/
theorem balanced_iff_wrt (hD1 : 1 ≤ D) (hne : ∀ j, Y.E j ≠ 0)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (htri : Y.scheme.IsPTriangle) (j : Fin (D + 1)) :
    (Y.IsQPolynomialWrt j ↔
      (Function.Injective (rho (Y.E j)) ∧ ∀ i i', Y.BalancedPair (Y.E j) i i')) ∧
    ((Function.Injective (rho (Y.E j)) ∧ ∀ i i', Y.BalancedPair (Y.E j) i i') ↔
      (Function.Injective (rho (Y.E j)) ∧ Y.BalancedPair (Y.E j) 1 2)) := by
  have hX := Y.card_pos_of_E_ne_zero hne
  have n10 : (1 : Fin (D + 1)) ≠ 0 := fun e => by
    have := congrArg Fin.val e; rw [one_val_of_le hD1] at this; simp at this
  by_cases hj : j = 0
  · subst hj
    have hk : ∀ j, Y.kval j ≠ 0 := fun j =>
      Y.kval_ne_zero_of_rel (Y.rel_exists_of_E_ne_zero hne j)
    have hni : ¬ Function.Injective (rho (Y.E 0)) := fun h =>
      (Y.injective_col_iff hne 0).mp h 1 n10
        (by rw [Y.qcoef_zero_row hX hE0 hk, Y.qcoef_zero_row hX hE0 hk])
    have hnq : ¬ Y.IsQPolynomialWrt 0 := by
      rintro ⟨σ, hσ0, hσ1, -⟩
      exact n10 (σ.injective (hσ1.trans hσ0.symm))
    refine ⟨⟨fun h => absurd h hnq, fun h => absurd h.1 hni⟩,
      ⟨fun h => absurd h.1 hni, fun h => absurd h.1 hni⟩⟩
  · set τ := Equiv.swap (1 : Fin (D + 1)) j with hτ
    have hτ0 : τ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Ne.symm n10) (Ne.symm hj)
    have hτ1 : τ 1 = j := Equiv.swap_apply_left 1 j
    have hne' : ∀ i, (Y.reindex τ).E i ≠ 0 := fun i => hne (τ i)
    have hE0' : (Y.reindex τ).E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ) := by
      show Y.E (τ 0) = _; rw [hτ0, hE0]
    have h := (Y.reindex τ).balanced_iff hD1 hne' hE0' htri
    have hE1 : (Y.reindex τ).E 1 = Y.E j := by show Y.E (τ 1) = _; rw [hτ1]
    rw [hE1, Y.isQPolynomialWrt_reindex_iff τ hτ0, hτ1] at h
    exact h

/-! ## Lemma 23.1 (v): every representation is equivalent to some `x ↦ Eⱼx̂` -/

/-- The Gram matrix `(⟨ρ(x), ρ(y)⟩)_{x,y ∈ X}` of a map `ρ : X → ℂ^ι`, with the Hermitian
product `⟨u, v⟩ = ūᵀv` of the notes. -/
def gramOf {ι : Type*} [Fintype ι] (ρ : X → ι → ℂ) : Matrix X X ℂ :=
  fun x y => star (ρ x) ⬝ᵥ ρ y

open scoped ComplexOrder in
/-- **Lemma 23.1 (v)** (`rep-of-scheme`): every representation `(ρ, H)` of `Y`
(Definition 23.1) is equivalent (Definition 23.2, `RepEquivalent`) to the representation
`x ↦ Eⱼx̂` of Lemma 23.1 (i) for some `j`, and `j` is unique.

Lean statement: `H` is modelled as `ℂ^ι` with the standard Hermitian product (any finite
dimensional Hermitian space is isometric to one of these); R2 and R3 are the notes' conditions
(in R3 the scalar may depend on `x`, as in the notes); `H ≠ 0` together with R1 is replaced
by the weaker `ρ ≢ 0` (R1 is not needed); the scheme is symmetric (`SchemeData`) rather
than commutative.  The proof is the one given at the start of lecture 24. -/
theorem rep_equivalent_existsUnique (hne : ∀ j, Y.E j ≠ 0) {ι : Type*} [Fintype ι]
    (ρ : X → ι → ℂ)
    (hR2 : ∀ i, ∃ σ : ℂ, ∀ x y, Y.scheme.rel i x y → star (ρ x) ⬝ᵥ ρ y = σ)
    (hR3 : ∀ x i, ∃ α : ℂ,
      ∑ y ∈ Finset.univ.filter (fun y => Y.scheme.rel i y x), ρ y = α • ρ x)
    (hH : ∃ x, ρ x ≠ 0) :
    ∃! j, RepEquivalent (Y.E j) (gramOf ρ) := by
  choose σ hσ using hR2
  set G := gramOf ρ with hGdef
  obtain ⟨x₀, hx₀⟩ := hH
  have hrel0 : ∀ x, Y.scheme.rel 0 x x := fun x => (Y.scheme.rel_zero x x).mpr rfl
  have hσ0 : σ 0 ≠ 0 := by
    intro h0
    apply hx₀
    apply dotProduct_star_self_eq_zero.mp
    rw [hσ 0 x₀ x₀ (hrel0 x₀), h0]
  -- R3 with a scalar independent of `x`
  have hα : ∀ i x, ∑ y ∈ Finset.univ.filter (fun y => Y.scheme.rel i y x), ρ y
      = ((Y.kval i : ℂ) * σ i / σ 0) • ρ x := by
    intro i x
    obtain ⟨α, hαx⟩ := hR3 x i
    have h1 : star (ρ x) ⬝ᵥ (∑ y ∈ Finset.univ.filter (fun y => Y.scheme.rel i y x), ρ y)
        = (Y.kval i : ℂ) * σ i := by
      rw [dotProduct_sum, Finset.sum_congr rfl (fun y hy => hσ i x y
        ((Y.symm i y x).mp (Finset.mem_filter.mp hy).2)), Finset.sum_const, nsmul_eq_mul]
      congr 1
      have : Finset.univ.filter (fun y => Y.scheme.rel i y x)
          = Finset.univ.filter (fun y => Y.scheme.rel i x y) :=
        Finset.filter_congr fun y _ => Y.symm i y x
      rw [this, Y.card_rel_row]
    rw [hαx, dotProduct_smul, smul_eq_mul, hσ 0 x x (hrel0 x)] at h1
    rw [hαx, ← h1, mul_div_assoc, div_self hσ0, mul_one]
  -- `G Aᵢ = αᵢ G`
  have hGA : ∀ i, G * Y.scheme.assocMatrix i = ((Y.kval i : ℂ) * σ i / σ 0) • G := by
    intro i
    ext z x
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    have : ∑ y, G z y * Y.scheme.assocMatrix i y x
        = star (ρ z) ⬝ᵥ ∑ y ∈ Finset.univ.filter (fun y => Y.scheme.rel i y x), ρ y := by
      rw [dotProduct_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Y.scheme.assocMatrix_apply]
      split_ifs <;> simp [hGdef, gramOf]
    rw [this, hα, dotProduct_smul, smul_eq_mul]
    rfl
  -- `G` lies in the Bose–Mesner algebra
  have hGsum : G = ∑ i, σ i • Y.A i := by
    ext x y
    obtain ⟨h, hxy, -⟩ := Y.scheme.rel_total x y
    rw [Matrix.sum_apply, Finset.sum_eq_single h]
    · rw [Matrix.smul_apply, Y.A_apply, if_pos hxy, smul_eq_mul, mul_one]
      exact hσ h x y hxy
    · intro i _ hi
      rw [Matrix.smul_apply, Y.A_apply, if_neg (fun h' => hi (Y.rel_unique h' hxy)), smul_zero]
    · simp
  have hGE : ∀ j, G * Y.E j = (∑ i, σ i * Y.pcoef i j) • Y.E j := by
    intro j
    rw [hGsum, Matrix.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mul, Y.A_mul_E, smul_smul]
  have hGE' : ∀ j, ∃ c : ℂ, G * Y.E j = c • G := by
    intro j
    refine ⟨(1 / (Fintype.card X : ℂ)) * ∑ i, Y.qcoef j i * ((Y.kval i : ℂ) * σ i / σ 0), ?_⟩
    rw [Y.E_eq j, Matrix.mul_smul, Matrix.mul_sum]
    simp_rw [Matrix.mul_smul, hGA, smul_smul, ← Finset.sum_smul, smul_smul]
  have hG0 : G ≠ 0 := by
    intro h
    have := congrFun (congrFun h x₀) x₀
    rw [Matrix.zero_apply] at this
    exact hσ0 ((hσ 0 x₀ x₀ (hrel0 x₀)).symm.trans this)
  -- some `τⱼ ≠ 0`
  obtain ⟨j, hj⟩ : ∃ j, (∑ i, σ i * Y.pcoef i j) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hG0
    calc G = G * ∑ j, Y.E j := by rw [Y.E_sum, Matrix.mul_one]
      _ = 0 := by
        rw [Matrix.mul_sum]
        exact Finset.sum_eq_zero fun j _ => by rw [hGE j, hcon j, zero_smul]
  obtain ⟨c, hc⟩ := hGE' j
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, hGE j] at hc
    exact hne j ((smul_eq_zero.mp hc).resolve_left hj)
  have hkey : ((∑ i, σ i * Y.pcoef i j) / c) • Y.E j = G := by
    rw [div_eq_inv_mul, ← smul_smul, ← hGE j, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  refine ⟨j, (repEquivalent_iff _ _).2 ⟨_, hkey⟩, ?_⟩
  intro k hk
  by_contra hkj
  obtain ⟨c', hc'⟩ := (repEquivalent_iff _ _).1 hk
  have e1 : G * Y.E k = c' • Y.E k := by rw [← hc', Matrix.smul_mul, Y.E_idem]
  have e2 : G * Y.E k = 0 := by
    rw [← hkey, Matrix.smul_mul, Y.E_orth j k (Ne.symm hkj), smul_zero]
  rw [e2] at e1
  have hc'0 : c' = 0 := (smul_eq_zero.mp e1.symm).resolve_right (hne k)
  exact hG0 (by rw [← hc', hc'0, zero_smul])

/-! ## Theorem 23.1 (`q-polynomial-space`)

The standard module `V = ℂ^X` is an algebra under the entrywise product `∘` (`circleMul`,
which is the product of the Pi algebra `X → ℂ`).  For subspaces `U, W` the product `U * W`
of submodules is the notes' `U ∘ W = Span(u ∘ w)`, and `(E₁V)^m` is the span of the `m`-fold
products.  We write `eigSum n = E₀V + ⋯ + EₙV` and `powSum n = ∑_{m ≤ n} (E₁V)^m`; the
summand `m = 0` is `(E₁V)⁰ = Span(1) = E₀V` (`eigenspace_zero_eq_one`), so `powSum n` is the
notes' `E₀V + E₁V + (E₁V)² + ⋯ + (E₁V)ⁿ`. -/

/-- `E₀V + E₁V + ⋯ + EₙV`. -/
def eigSum (n : ℕ) : Submodule ℂ (X → ℂ) :=
  ⨆ (k : Fin (D + 1)) (_ : (k : ℕ) ≤ n), Y.eigenspace k

/-- `(E₁V)⁰ + (E₁V)¹ + ⋯ + (E₁V)ⁿ` (with `(E₁V)⁰ = Span(1) = E₀V`). -/
def powSum (n : ℕ) : Submodule ℂ (X → ℂ) :=
  ⨆ (m : ℕ) (_ : m ≤ n), (Y.eigenspace 1) ^ m

/-- `E₀V = Span(1)`: the constant functions (`E₀ = |X|⁻¹J`). -/
theorem eigenspace_zero_eq_one (hX : 0 < Fintype.card X)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ)) :
    Y.eigenspace 0 = 1 := by
  have hcard : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hX.ne'
  have hmul : ∀ a : X → ℂ, Y.E 0 *ᵥ a
      = ((1 / (Fintype.card X : ℂ)) * ∑ y, a y) • (1 : X → ℂ) := by
    intro a
    funext z
    simp [hE0, Matrix.mulVec, dotProduct, Matrix.smul_apply, allOne, Finset.mul_sum]
  rw [Submodule.one_eq_span]
  ext v
  rw [Y.r2e_mem_eigenspace, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨_, (hmul a).symm⟩
  · rintro ⟨c, rfl⟩
    refine ⟨c • (1 : X → ℂ), ?_⟩
    rw [hmul]
    congr 1
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp

theorem E_mulVec_E_mulVec (h k : Fin (D + 1)) (a : X → ℂ) :
    Y.E h *ᵥ (Y.E k *ᵥ a) = if h = k then Y.E k *ᵥ a else 0 := by
  rw [Matrix.mulVec_mulVec]
  split_ifs with hhk
  · subst hhk; rw [Y.E_idem]
  · rw [Y.E_orth h k hhk, Matrix.zero_mulVec]

/-- Membership in `E₀V + ⋯ + EₙV`: `v` is killed by every `E_h` with `h > n`. -/
theorem mem_eigSum_iff (n : ℕ) (v : X → ℂ) :
    v ∈ Y.eigSum n ↔ ∀ h : Fin (D + 1), n < (h : ℕ) → Y.E h *ᵥ v = 0 := by
  constructor
  · intro hv
    have hle : Y.eigSum n ≤ ⨅ (h : Fin (D + 1)) (_ : n < (h : ℕ)),
        LinearMap.ker (Y.E h).mulVecLin := by
      refine iSup₂_le fun k hk => le_iInf₂ fun h hh => ?_
      rintro _ ⟨a, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        Y.E_mulVec_E_mulVec, if_neg (fun e => by rw [e] at hh; omega)]
    have := hle hv
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
    exact this
  · intro hv
    have hsum : v = ∑ h, Y.E h *ᵥ v := by
      rw [← Matrix.sum_mulVec, Y.E_sum, Matrix.one_mulVec]
    rw [hsum]
    refine Submodule.sum_mem _ fun h _ => ?_
    by_cases hh : (h : ℕ) ≤ n
    · exact (le_iSup₂ (f := fun (k : Fin (D + 1)) (_ : (k : ℕ) ≤ n) => Y.eigenspace k) h hh)
        ((Y.r2e_mem_eigenspace).mpr ⟨v, rfl⟩)
    · rw [hv h (by omega)]; exact zero_mem _

theorem eigSum_mono {n n' : ℕ} (h : n ≤ n') : Y.eigSum n ≤ Y.eigSum n' :=
  iSup₂_le fun k hk => le_iSup₂ (f := fun (k : Fin (D + 1)) (_ : (k : ℕ) ≤ n') =>
    Y.eigenspace k) k (hk.trans h)

theorem eigenspace_le_eigSum {k : Fin (D + 1)} {n : ℕ} (h : (k : ℕ) ≤ n) :
    Y.eigenspace k ≤ Y.eigSum n :=
  le_iSup₂ (f := fun (k : Fin (D + 1)) (_ : (k : ℕ) ≤ n) => Y.eigenspace k) k h

theorem pow_le_powSum {m n : ℕ} (h : m ≤ n) : (Y.eigenspace 1) ^ m ≤ Y.powSum n :=
  le_iSup₂ (f := fun (m : ℕ) (_ : m ≤ n) => (Y.eigenspace 1) ^ m) m h

theorem powSum_mono {n n' : ℕ} (h : n ≤ n') : Y.powSum n ≤ Y.powSum n' :=
  iSup₂_le fun m hm => Y.pow_le_powSum (hm.trans h)

theorem powSum_zero : Y.powSum 0 = 1 := by
  refine le_antisymm (iSup₂_le fun m hm => ?_) ?_
  · rw [Nat.le_zero.mp hm, pow_zero]
  · have := Y.pow_le_powSum (m := 0) (n := 0) le_rfl
    rwa [pow_zero] at this

/-- `E₁V ∘ (E₀V + ⋯ + (E₁V)ⁿ) ⊆ E₀V + ⋯ + (E₁V)ⁿ⁺¹`. -/
theorem mul_powSum_le (n : ℕ) : Y.eigenspace 1 * Y.powSum n ≤ Y.powSum (n + 1) := by
  rw [Submodule.mul_le]
  intro u hu v hv
  have hle : Y.powSum n ≤ (Y.powSum (n + 1)).comap (LinearMap.mulLeft ℂ u) := by
    refine iSup₂_le fun m hm => ?_
    intro w hw
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
    refine Y.pow_le_powSum (m := m + 1) (by omega) ?_
    rw [Submodule.pow_succ, Submodule.mul_comm]
    exact Submodule.mul_mem_mul hu hw
  exact hle hv

/-- `E₀V + ⋯ + (E₁V)ⁿ⁺¹ ⊆ Span(1) + E₁V ∘ (E₀V + ⋯ + (E₁V)ⁿ)`. -/
theorem powSum_succ_le (n : ℕ) :
    Y.powSum (n + 1) ≤ 1 ⊔ Y.eigenspace 1 * Y.powSum n := by
  refine iSup₂_le fun m hm => ?_
  rcases m with _ | m
  · rw [pow_zero]; exact le_sup_left
  · refine le_sup_of_le_right ?_
    rw [Submodule.pow_succ, Submodule.mul_comm, Submodule.mul_le]
    intro u hu w hw
    exact Submodule.mul_mem_mul hu (Y.pow_le_powSum (m := m) (by omega) hw)

/-- The key step of Theorem 23.1 (Lemma 20.4 (ii)): if `q^h_{1k} = 0` for all `k ≤ n`, then
`E_h` kills `E₁V ∘ (E₀V + ⋯ + EₙV)`. -/
theorem mul_eigSum_le_ker (hne : ∀ j, Y.E j ≠ 0) (n : ℕ) (h : Fin (D + 1))
    (hband : ∀ k : Fin (D + 1), (k : ℕ) ≤ n → Y.krein 1 k h = 0) :
    Y.eigenspace 1 * Y.eigSum n ≤ LinearMap.ker (Y.E h).mulVecLin := by
  rw [Submodule.mul_le]
  intro u hu v hv
  obtain ⟨a, rfl⟩ := (Y.r2e_mem_eigenspace).mp hu
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hv' := (Y.mem_eigSum_iff n v).mp hv
  have hsum : v = ∑ k, Y.E k *ᵥ v := by rw [← Matrix.sum_mulVec, Y.E_sum, Matrix.one_mulVec]
  have hmul : (Y.E 1 *ᵥ a) * v = ∑ k, circleMul (Y.E 1 *ᵥ a) (Y.E k *ᵥ v) := by
    conv_lhs => rw [hsum]
    rw [Finset.mul_sum]
    rfl
  rw [hmul, Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : (k : ℕ) ≤ n
  · exact Y.E_mulVec_circleMul_eq_zero hne (hband k hk) a v
  · rw [hv' k (by omega)]
    have : circleMul (Y.E 1 *ᵥ a) (0 : X → ℂ) = 0 := by funext z; simp [circleMul]
    rw [this, Matrix.mulVec_zero]

/-- Equation (23.1) of the proof: under the band condition `q^h_{1k} = 0` (`h > k+1`),
`E₁V ∘ (E₀V + ⋯ + EₙV) ⊆ E₀V + ⋯ + Eₙ₊₁V`. -/
theorem mul_eigSum_le (hne : ∀ j, Y.E j ≠ 0) (n : ℕ)
    (hband : ∀ k h : Fin (D + 1), (k : ℕ) + 1 < (h : ℕ) → Y.krein 1 k h = 0) :
    Y.eigenspace 1 * Y.eigSum n ≤ Y.eigSum (n + 1) := by
  intro w hw
  rw [Y.mem_eigSum_iff]
  intro h hh
  have := Y.mul_eigSum_le_ker hne n h (fun k hk => hband k h (by omega)) hw
  rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this

/-- The Claim in the proof of Theorem 23.1, (i) ⇒ (ii):
`E_{k+1}V ⊆ E₁V ∘ EₖV + (E₀V + ⋯ + EₖV)` when `q^{k+1}_{1k} ≠ 0` (Lemma 20.4 (iii)). -/
theorem eigenspace_succ_le (hne : ∀ j, Y.E j ≠ 0)
    (hband : ∀ k h : Fin (D + 1), (k : ℕ) + 1 < (h : ℕ) → Y.krein 1 k h = 0)
    {k k' : Fin (D + 1)} (hk' : (k' : ℕ) = k + 1) (hq : Y.krein 1 k k' ≠ 0) :
    Y.eigenspace k' ≤ Y.eigenspace 1 * Y.eigenspace k ⊔ Y.eigSum k := by
  have hX := Y.card_pos_of_E_ne_zero hne
  intro v hv
  rw [← Y.map_circSpan_eq hX hq] at hv
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
  have hu1 : u ∈ Y.eigenspace 1 * Y.eigenspace k := by
    refine (Submodule.span_le.mpr ?_) hu
    rintro _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩
    exact Submodule.mul_mem_mul hu₁ hv₁
  have hu2 : u ∈ Y.eigSum (k + 1) :=
    Y.mul_eigSum_le hne k hband
      ((Submodule.mul_le.mpr fun a ha b hb => Submodule.mul_mem_mul ha
        (Y.eigenspace_le_eigSum le_rfl hb)) hu1)
  have hw : u - (Y.E k').mulVecLin u ∈ Y.eigSum k := by
    rw [Y.mem_eigSum_iff]
    intro h hh
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_sub, Y.E_mulVec_E_mulVec]
    by_cases hhk : h = k'
    · rw [if_pos hhk, hhk, sub_self]
    · rw [if_neg hhk, sub_zero]
      exact (Y.mem_eigSum_iff _ u).mp hu2 h (by
        have : (h : ℕ) ≠ k' := fun e => hhk (Fin.ext e)
        omega)
  have : (Y.E k').mulVecLin u = u - (u - (Y.E k').mulVecLin u) := by abel
  rw [this]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left hu1) (Submodule.mem_sup_right hw)

theorem eq_zero_of_mulVec_eq_zero {M : Matrix X X ℂ} (h : ∀ a, M *ᵥ a = 0) : M = 0 := by
  ext x y
  have := congrFun (h (Pi.single y 1)) x
  simpa [Matrix.mulVec_single] using this

/-- **Theorem 23.1** (`q-polynomial-space`): a symmetric scheme is `Q`-polynomial with
respect to the ordering `E₀, E₁, …, E_D` iff for all `0 ≤ i ≤ D`
`E₀V + E₁V + (E₁V)² + ⋯ + (E₁V)ⁱ = E₀V + E₁V + ⋯ + EᵢV`.

Lean statement: `powSum i = eigSum i` (see the section docstring for the identification of
`powSum` with the notes' left side).  Hypotheses `hne` (each `Eⱼ ≠ 0`), `hE0` (`E₀ = |X|⁻¹J`)
and `D ≥ 1` (for `D = 0` the index `1` does not name an idempotent).  The proof follows the
notes, via Lemma 20.4 (ii), (iii) and Lemma 22.2 ((i) ⇔ the Krein band condition). -/
theorem q_polynomial_space (hD1 : 1 ≤ D) (hne : ∀ j, Y.E j ≠ 0)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ)) :
    Y.IsQPolynomial ↔ ∀ i : ℕ, i ≤ D → Y.powSum i = Y.eigSum i := by
  have hX := Y.card_pos_of_E_ne_zero hne
  obtain ⟨x₀⟩ : Nonempty X := Fintype.card_pos_iff.mp hX
  have hone := Y.eigenspace_zero_eq_one hX hE0
  have heig0 : Y.eigSum 0 = 1 := by
    refine le_antisymm (iSup₂_le fun k hk => ?_) ?_
    · rw [show k = 0 from Fin.ext (Nat.le_zero.mp hk), hone]
    · rw [← hone]; exact Y.eigenspace_le_eigSum (k := 0) le_rfl
  have hperm : ∀ h j : Fin (D + 1), Y.krein 1 h j = 0 ↔ Y.krein 1 j h = 0 :=
    fun h j => Y.r2d_krein_zero_perm hX hne 1 h j
  rw [(Y.q_conditions hE0 hne hD1 x₀).1]
  constructor
  · -- (i) ⇒ (ii)
    intro hB
    have hband : ∀ k h : Fin (D + 1), (k : ℕ) + 1 < (h : ℕ) → Y.krein 1 k h = 0 :=
      fun k h hkh => hB.1 k h (Or.inl hkh)
    intro i hi
    induction i with
    | zero => rw [Y.powSum_zero, heig0]
    | succ n ih =>
      have ih := ih (by omega)
      refine le_antisymm ?_ ?_
      · refine (Y.powSum_succ_le n).trans (sup_le ?_ ?_)
        · rw [← hone]; exact Y.eigenspace_le_eigSum (k := 0) (Nat.zero_le _)
        · rw [ih]; exact Y.mul_eigSum_le hne n hband
      · refine iSup₂_le fun k hk => ?_
        by_cases hkn : (k : ℕ) ≤ n
        · have h1 := Y.powSum_mono (Nat.le_succ n)
          rw [ih] at h1
          exact (Y.eigenspace_le_eigSum hkn).trans h1
        · have hn : n < D + 1 := by omega
          have hk' : (k : ℕ) = ((⟨n, hn⟩ : Fin (D + 1)) : ℕ) + 1 := by
            show (k : ℕ) = n + 1; omega
          have hq : Y.krein 1 ⟨n, hn⟩ k ≠ 0 := hB.2 ⟨n, hn⟩ k (Or.inl hk'.symm)
          refine (Y.eigenspace_succ_le hne hband hk' hq).trans (sup_le ?_ ?_)
          · have h2 : Y.eigenspace ⟨n, hn⟩ ≤ Y.powSum n := by
              rw [ih]; exact Y.eigenspace_le_eigSum (k := ⟨n, hn⟩) le_rfl
            refine le_trans ?_ (Y.mul_powSum_le n)
            rw [Submodule.mul_le]
            intro u hu w hw
            exact Submodule.mul_mem_mul hu (h2 hw)
          · show Y.eigSum n ≤ _
            rw [← ih]; exact Y.powSum_mono (Nat.le_succ n)
  · -- (ii) ⇒ (i)
    intro hP
    -- Claim 1
    have claim1 : ∀ i j : Fin (D + 1), (i : ℕ) + 1 < (j : ℕ) → Y.krein 1 i j = 0 := by
      intro i j hij
      by_contra hq
      have hker : Y.eigenspace 1 * Y.eigenspace i ≤ LinearMap.ker (Y.E j).mulVecLin := by
        intro w hw
        have h1 : w ∈ Y.eigenspace 1 * Y.powSum i :=
          (Submodule.mul_le.mpr fun a ha b hb => Submodule.mul_mem_mul ha
            (by rw [hP i (by omega)]; exact Y.eigenspace_le_eigSum le_rfl hb)) hw
        have h2 := Y.mul_powSum_le i h1
        rw [hP (i + 1) (by omega)] at h2
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        exact (Y.mem_eigSum_iff _ w).mp h2 j hij
      apply hne j
      apply eq_zero_of_mulVec_eq_zero
      intro a
      have ha : Y.E j *ᵥ a ∈ Y.eigenspace j := (Y.r2e_mem_eigenspace).mpr ⟨a, rfl⟩
      rw [← Y.map_circSpan_eq hX hq] at ha
      obtain ⟨u, hu, hua⟩ := Submodule.mem_map.mp ha
      have hu1 : u ∈ Y.eigenspace 1 * Y.eigenspace i := by
        refine (Submodule.span_le.mpr ?_) hu
        rintro _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩
        exact Submodule.mul_mem_mul hu₁ hv₁
      have := hker hu1
      rw [LinearMap.mem_ker] at this
      rw [← hua, this]
    -- Claim 2
    have claim2 : ∀ i j : Fin (D + 1), (i : ℕ) + 1 = (j : ℕ) → Y.krein 1 i j ≠ 0 := by
      intro i j hij hq
      have hband : ∀ k : Fin (D + 1), (k : ℕ) ≤ i → Y.krein 1 k j = 0 := by
        intro k hk
        by_cases hki : k = i
        · rw [hki]; exact hq
        · exact claim1 k j (by have : (k : ℕ) ≠ i := fun e => hki (Fin.ext e); omega)
      have hker : Y.eigSum j ≤ LinearMap.ker (Y.E j).mulVecLin := by
        rw [← hP j (by omega), ← hij]
        refine (Y.powSum_succ_le i).trans (sup_le ?_ ?_)
        · rw [← hone]
          rintro _ ⟨a, rfl⟩
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
            Y.E_mulVec_E_mulVec, if_neg (fun e => by rw [e] at hij; simp at hij)]
        · rw [hP i (by omega)]
          exact Y.mul_eigSum_le_ker hne i j hband
      apply hne j
      apply eq_zero_of_mulVec_eq_zero
      intro a
      have := hker (Y.eigenspace_le_eigSum (k := j) le_rfl
        ((Y.r2e_mem_eigenspace).mpr ⟨a, rfl⟩))
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Y.E_mulVec_E_mulVec, if_pos rfl] at this
      exact this
    refine ⟨fun h j hhj => ?_, fun h j hhj => ?_⟩
    · rcases hhj with hhj | hhj
      · exact claim1 h j hhj
      · exact (hperm h j).2 (claim1 j h hhj)
    · rcases hhj with hhj | hhj
      · exact claim2 h j hhj
      · exact fun e => claim2 j h hhj ((hperm h j).1 e)

/-! ## Corollary 26.1 (`beta`), the notes' proof -/

/-- The key identity of the proof of **Corollary 26.1** (`beta`): in a `P`-polynomial
(`IsPTriangle`) scheme which is `Q`-polynomial in the given ordering (`D ≥ 3`),
`σ = (θ*_{i+1} - θ*_{i+2})/(θ*ᵢ - θ*_{i+3})` does not depend on `i`; in division-free form
`(θ*_{i+1} - θ*_{i+2})(θ*₀ - θ*₃) = (θ*₁ - θ*₂)(θ*ᵢ - θ*_{i+3})` for `0 ≤ i ≤ D-3`.

Proof as in the notes: take `(x,y) ∈ R₃` and `w` with `(x,w) ∈ R_{i+3}`, `(y,w) ∈ R_i`,
and evaluate the balanced identity (Theorem 24.1 (ii), `balanced_theorem`) for the pair
`(1,2)` at the coordinate `w` (the notes' inner product with `ρ(w)`). -/
theorem sigma_independent (hD : 3 ≤ D) (hne : ∀ j, Y.E j ≠ 0)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (htri : Y.scheme.IsPTriangle) (hY : Y.IsQPolynomial) (i : ℕ) (hi : i + 3 ≤ D) :
    (Y.dualEigN (i + 1) - Y.dualEigN (i + 2)) * (Y.dualEigN 0 - Y.dualEigN 3)
      = (Y.dualEigN 1 - Y.dualEigN 2) * (Y.dualEigN i - Y.dualEigN (i + 3)) := by
  have hX := Y.card_pos_of_E_ne_zero hne
  have hcard : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hX.ne'
  have hherm := Y.E_herm_of_ne hne
  have hinj := Y.qcoef_one_injective_of_qPolynomial (by omega) hne hherm hE0 hY
  have v1 := one_val_of_le (show 1 ≤ D by omega)
  have v2 := two_val_of_le (show 2 ≤ D by omega)
  have v3 := three_val_of_le hD
  set I0 : Fin (D + 1) := ⟨i, by omega⟩
  set I1 : Fin (D + 1) := ⟨i + 1, by omega⟩
  set I2 : Fin (D + 1) := ⟨i + 2, by omega⟩
  set I3 : Fin (D + 1) := ⟨i + 3, by omega⟩
  have hd : ∀ k (hk : k ≤ D), Y.dualEigN k = Y.qcoef 1 ⟨k, by omega⟩ :=
    fun k hk => Y.dualEigN_of_le hk
  have hd1 : Y.dualEigN 1 = Y.qcoef 1 1 := by
    rw [hd 1 (by omega)]; congr 1; exact Fin.ext v1.symm
  have hd2 : Y.dualEigN 2 = Y.qcoef 1 2 := by
    rw [hd 2 (by omega)]; congr 1; exact Fin.ext v2.symm
  have hd3 : Y.dualEigN 3 = Y.qcoef 1 3 := by
    rw [hd 3 (by omega)]; congr 1; exact Fin.ext v3.symm
  have hd0 : Y.dualEigN 0 = Y.qcoef 1 0 := hd 0 (by omega)
  rw [hd0, hd1, hd2, hd3, hd i (by omega), hd (i + 1) (by omega), hd (i + 2) (by omega),
    hd (i + 3) (by omega)]
  -- the configuration
  obtain ⟨x, w, hxw⟩ := Y.rel_exists_of_E_ne_zero hne I3
  obtain ⟨y, hxy, hyw⟩ := Y.scheme.exists_of_p_ne_zero hxw
    (htri.2.2.2.1 I3 3 I0 (by simp only [I3, I0, v3]; omega))
  have n30 : (3 : Fin (D + 1)) ≠ 0 := fun e => by
    have := congrArg Fin.val e; rw [v3] at this; simp at this
  have hvec := (Y.balanced_theorem (by omega) hne hherm hE0 hY).2.2 1 2 3 n30 x y hxy
  have hw := congrFun hvec w
  rw [Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, Y.deltaSum_apply, Y.deltaSum_apply,
    Y.rho_E_apply, Y.rho_E_apply, smul_eq_mul] at hw
  have hz1 : ∀ z ∈ Finset.univ.filter (fun z => Y.scheme.rel 1 x z ∧ Y.scheme.rel 2 z y),
      Y.E 1 z w = 1 / (Fintype.card X : ℂ) * Y.qcoef 1 I2 := by
    intro z hz
    obtain ⟨hxz, hzy⟩ := (Finset.mem_filter.mp hz).2
    obtain ⟨h, hzw, -⟩ := Y.scheme.rel_total z w
    have p1 := Y.scheme.p_ne_zero_of_mem hxw hxz hzw
    have p2 := Y.scheme.p_ne_zero_of_mem hyw ((Y.symm 2 z y).mp hzy) hzw
    have hh : h = I2 := by
      apply Fin.ext
      by_contra hne'
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
      · exact p1 (htri.1 I3 1 h (by simp only [I3, v1]; simp only [I2] at hlt; omega))
      · exact p2 (htri.2.2.1 I0 2 h (by simp only [I0, v2]; simp only [I2] at hgt; omega))
    rw [hh] at hzw
    exact Y.r2e_E_apply_of_rel hzw
  have hz2 : ∀ z ∈ Finset.univ.filter (fun z => Y.scheme.rel 2 x z ∧ Y.scheme.rel 1 z y),
      Y.E 1 z w = 1 / (Fintype.card X : ℂ) * Y.qcoef 1 I1 := by
    intro z hz
    obtain ⟨hxz, hzy⟩ := (Finset.mem_filter.mp hz).2
    obtain ⟨h, hzw, -⟩ := Y.scheme.rel_total z w
    have p1 := Y.scheme.p_ne_zero_of_mem hxw hxz hzw
    have p2 := Y.scheme.p_ne_zero_of_mem hyw ((Y.symm 1 z y).mp hzy) hzw
    have hh : h = I1 := by
      apply Fin.ext
      by_contra hne'
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
      · exact p1 (htri.1 I3 2 h (by simp only [I3, v2]; simp only [I1] at hlt; omega))
      · exact p2 (htri.2.2.1 I0 1 h (by simp only [I0, v1]; simp only [I1] at hgt; omega))
    rw [hh] at hzw
    exact Y.r2e_E_apply_of_rel hzw
  rw [Finset.sum_congr rfl hz1, Finset.sum_congr rfl hz2, Finset.sum_const, Finset.sum_const,
    Y.scheme.p_spec 3 1 2 x y hxy, Y.scheme.p_spec 3 2 1 x y hxy, Y.scheme.p_comm 3 2 1,
    nsmul_eq_mul, nsmul_eq_mul, Y.r2e_E_apply_of_rel hxw, Y.r2e_E_apply_of_rel hyw] at hw
  set c : ℂ := 1 / (Fintype.card X : ℂ)
  set c₃ : ℂ := (Y.scheme.p 3 1 2 : ℂ)
  have hc : c ≠ 0 := one_div_ne_zero hcard
  have hc₃ : c₃ ≠ 0 := Nat.cast_ne_zero.mpr (htri.2.2.2.1 3 1 2 (by rw [v1, v2, v3]))
  have hd03 : Y.qcoef 1 0 - Y.qcoef 1 3 ≠ 0 := by
    intro h; have := hinj (sub_eq_zero.mp h)
    have := congrArg Fin.val this; rw [v3] at this; simp at this
  have hr : Y.balancedCoeff 1 2 3 * (Y.qcoef 1 0 - Y.qcoef 1 3)
      = c₃ * (Y.qcoef 1 1 - Y.qcoef 1 2) := by
    rw [balancedCoeff, div_mul_cancel₀ _ hd03]
  have key : c₃ * c * ((Y.qcoef 1 I2 - Y.qcoef 1 I1) * (Y.qcoef 1 0 - Y.qcoef 1 3)
      - (Y.qcoef 1 1 - Y.qcoef 1 2) * (Y.qcoef 1 I3 - Y.qcoef 1 I0)) = 0 := by
    linear_combination (Y.qcoef 1 0 - Y.qcoef 1 3) * hw
      + c * (Y.qcoef 1 I3 - Y.qcoef 1 I0) * hr
  have key' := (mul_eq_zero.mp key).resolve_left (mul_ne_zero hc₃ hc)
  linear_combination -key'

/-- **Corollary 26.1** (`beta`), with the notes' proof (via the balanced set condition,
`sigma_independent`).  In a `P`-polynomial (`IsPTriangle`) symmetric scheme that is
`Q`-polynomial in the given ordering (`D ≥ 3`),
`β = (θ*ᵢ - θ*_{i+1} + θ*_{i+2} - θ*_{i+3})/(θ*_{i+1} - θ*_{i+2})` is independent of
`i` (`0 ≤ i ≤ D-3`): it equals `(θ*₀ - θ*₁ + θ*₂ - θ*₃)/(θ*₁ - θ*₂)`.  (The same statement
was obtained in `beta_ratio_independent` through Theorem 29.1; the hypotheses here are the
notes' `P`-polynomial condition instead of a distance graph.) -/
theorem beta_cor (hD : 3 ≤ D) (hne : ∀ j, Y.E j ≠ 0)
    (hE0 : Y.E 0 = (1 / (Fintype.card X : ℂ)) • (allOne : Matrix X X ℂ))
    (htri : Y.scheme.IsPTriangle) (hY : Y.IsQPolynomial) (i : ℕ) (hi : i + 3 ≤ D) :
    (Y.dualEigN i - Y.dualEigN (i + 1) + Y.dualEigN (i + 2) - Y.dualEigN (i + 3))
        / (Y.dualEigN (i + 1) - Y.dualEigN (i + 2))
      = (Y.dualEigN 0 - Y.dualEigN 1 + Y.dualEigN 2 - Y.dualEigN 3)
        / (Y.dualEigN 1 - Y.dualEigN 2) := by
  have hinj := Y.qcoef_one_injective_of_qPolynomial (by omega) hne (Y.E_herm_of_ne hne) hE0 hY
  have hden : ∀ k : ℕ, k + 3 ≤ D → Y.dualEigN (k + 1) - Y.dualEigN (k + 2) ≠ 0 := by
    intro k hk h
    rw [Y.dualEigN_of_le (by omega), Y.dualEigN_of_le (by omega)] at h
    have := hinj (sub_eq_zero.mp h)
    simp only [Fin.ext_iff] at this
    omega
  have h0 := hden 0 (by omega)
  have hi' := hden i hi
  have hs := Y.sigma_independent hD hne hE0 htri hY i hi
  rw [div_eq_div_iff hi' h0]
  linear_combination (-1 : ℂ) * hs

end SchemeData

end Terwilliger
