import Mathlib
import Terwilliger.FirstSubconstituent

set_option linter.unusedSectionVars false

open scoped Classical
open Matrix
open scoped Pointwise
open scoped ComplexOrder

noncomputable section

namespace Terwilliger

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} {x : X} {D : ℕ}

namespace QPolyData

variable {Y : DRGData G x D} (Q : QPolyData Y)

/-! ### `A*` as a diagonal matrix -/

theorem Astar_eq_diagonal_aux :
    Y.Astar = diagonal (fun y => Y.thetaNat (G.dist x y)) := by
  ext u v
  rw [DRGData.Astar, Matrix.sum_apply, diagonal_apply]
  simp only [Matrix.smul_apply, subconst_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv
    simp only [ite_true]
    have hu : G.dist x u < D + 1 := Nat.lt_succ_of_le (Y.diam u)
    rw [Finset.sum_eq_single ⟨G.dist x u, hu⟩]
    · rw [ite_eq_left rfl, mul_one, DRGData.thetaNat_of_le (Y.diam u)]
    · intro b _ hb
      have : G.dist x u ≠ (b : ℕ) := fun e => hb (Fin.ext e.symm)
      rw [ite_eq_right this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [ite_eq_right huv, mul_zero, Finset.sum_const_zero]

theorem Astar_eq_dualA_one : Y.Astar = Q.dualA 1 := by
  rw [Astar_eq_diagonal_aux, dualA]
  rw [← diagonal_smul]
  congr 1
  funext y
  rw [Pi.smul_apply, Q.E_one_apply_aux, smul_eq_mul, mul_div_cancel₀ _ (card_ne_zero_aux x)]

/-! ### The diagonal of an element of `M` is constant -/

include Q in
theorem diag_const_aux {m : Matrix X X ℂ} (hm : m ∈ boseMesner (𝕜 := ℂ) G) (u v : X) :
    m u u = m v v := by
  have h1 : Q.E 1 u u = Q.E 1 v v := by
    rw [Q.E_one_apply_aux, Q.E_one_apply_aux, SimpleGraph.dist_self, SimpleGraph.dist_self]
  exact mem_pairEqSub_aux.mp (Q.boseMesner_le_pairEqSub_aux h1 hm)

include Q in
theorem diag_eq_trace_aux {m : Matrix X X ℂ} (hm : m ∈ boseMesner (𝕜 := ℂ) G) (u : X) :
    (Fintype.card X : ℂ) * m u u = trace m := by
  rw [trace]
  simp only [diag_apply]
  rw [Finset.sum_congr rfl (fun v _ => Q.diag_const_aux hm v u), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

/-! ### Item 1: `E_i A* E_j = 0` for `|i - j| > 1` -/

theorem trace_hadamard_mul_aux (a b c : Matrix X X ℂ) :
    trace ((a ⊙ b) * c) = ∑ u, ∑ v, a u v * b u v * c v u := by
  rw [trace]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hadamard_apply]

theorem trace_hadamard_E_eq_zero_aux {i j : Fin (D + 1)} (h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) :
    trace ((Q.E i ⊙ Q.E j) * Q.E 1) = 0 := by
  have h0 : trace ((Q.E 1 ⊙ Q.E i) * Q.E j) = 0 := by
    rw [Q.krein_band i j h, trace_zero]
  rw [← h0, trace_hadamard_mul_aux, trace_hadamard_mul_aux]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Q.E_apply_comm 1 v u, Q.E_apply_comm j v u]
  ring

theorem E_mul_Astar_mul_E_eq_zero {i j : Fin (D + 1)} (h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) :
    Q.E i * Y.Astar * Q.E j = 0 := by
  rw [Q.Astar_eq_dualA_one]
  set N := Q.E i * Q.dualA 1 * Q.E j with hN
  rw [← trace_mul_conjTranspose_self_eq_zero_iff]
  have hNN : N * Nᴴ = Q.E i * Q.dualA 1 * Q.E j * (Q.dualA 1)ᴴ * Q.E i := by
    rw [hN, conjTranspose_mul, conjTranspose_mul, Q.E_herm, Q.E_herm,
      ← mul_assoc (Q.E i * Q.dualA 1 * Q.E j) (Q.E j), mul_assoc (Q.E i * Q.dualA 1) (Q.E j),
      Q.E_idem, ← mul_assoc]
  have htr : trace (N * Nᴴ) = trace (Q.E i * Q.dualA 1 * Q.E j * (Q.dualA 1)ᴴ) := by
    rw [hNN, trace_mul_comm, ← mul_assoc, ← mul_assoc, ← mul_assoc, Q.E_idem]
  rw [htr, dualA_conjTranspose_aux, dualA]
  simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul]
  rw [trace_aux]
  -- the sum is the `(x,x)` entry of `K = E₁ (E_i ∘ E_j) E₁ ∈ M`
  set K := Q.E 1 * (Q.E i ⊙ Q.E j) * Q.E 1 with hK
  have hKmem : K ∈ boseMesner (𝕜 := ℂ) G := by
    have hh : Q.E i ⊙ Q.E j ∈ boseMesner (𝕜 := ℂ) G :=
      Q.hadamard_mem_aux (Q.E_mem i) (Q.E_mem j)
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Q.E_mem 1) hh) (Q.E_mem 1)
  have hKtr : trace K = 0 := by
    rw [hK, trace_mul_comm, ← mul_assoc, Q.E_idem, trace_mul_comm,
      Q.trace_hadamard_E_eq_zero_aux h]
  have hKxx : K x x = 0 := by
    have := Q.diag_eq_trace_aux hKmem x
    rw [hKtr] at this
    exact (mul_eq_zero.mp this).resolve_left (card_ne_zero_aux x)
  have hzero : ∑ z, (∑ y, Q.E i z y * Q.E 1 x y * Q.E j y z) * Q.E 1 z x = 0 := by
    rw [← hKxx, hK, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun (y : X) _ => ?_
    rw [hadamard_apply, Q.E_apply_comm i z y]
    ring
  rw [hzero, smul_zero, smul_zero]

/-! ### Item 2: `E*_{i+h} A^h E*_i ≠ 0` -/

theorem distMatrix_sq_apply_aux (k : ℕ) (u : X) :
    (distMatrix (𝕜 := ℂ) G k * distMatrix (𝕜 := ℂ) G k) u u
      = ((Finset.univ.filter (fun w => G.dist u w = k)).card : ℂ) := by
  rw [Matrix.mul_apply, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [distMatrix_apply, distMatrix_apply, SimpleGraph.dist_comm (u := w) (v := u)]
  by_cases hw : G.dist u w = k
  · rw [ite_eq_left hw, mul_one]
  · rw [ite_eq_right hw, mul_zero]

include Q in
/-- `x` has eccentricity `D`: some vertex is at distance `D` from `x`. -/
theorem exists_dist_eq_D_aux : ∃ w, G.dist x w = D := by
  obtain ⟨a, b, hab⟩ := Y.diamExact
  have hmem : distMatrix (𝕜 := ℂ) G D * distMatrix (𝕜 := ℂ) G D ∈ boseMesner (𝕜 := ℂ) G :=
    Subalgebra.mul_mem _ (distMatrix_mem_boseMesner (x := x) Y.connected Y.drg Q.hbi D)
      (distMatrix_mem_boseMesner (x := x) Y.connected Y.drg Q.hbi D)
  have h := Q.diag_const_aux hmem x a
  rw [distMatrix_sq_apply_aux, distMatrix_sq_apply_aux] at h
  have hpos : 0 < (Finset.univ.filter (fun w => G.dist a w = D)).card :=
    Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩⟩
  have hpos' : 0 < (Finset.univ.filter (fun w => G.dist x w = D)).card := by
    have h' : (Finset.univ.filter (fun w => G.dist x w = D)).card
        = (Finset.univ.filter (fun w => G.dist a w = D)).card := by exact_mod_cast h
    rw [h']
    exact hpos
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos'
  exact ⟨w, (Finset.mem_filter.mp hw).2⟩

include Q in
theorem exists_dist_eq_aux {k : ℕ} (hk : k ≤ D) : ∃ z, G.dist x z = k := by
  obtain ⟨w, hw⟩ := Q.exists_dist_eq_D_aux
  exact exists_dist_eq_of_dist_eq Y.connected hw hk

theorem adj_eq_adjMatrix_aux : adj (𝕜 := ℂ) G = G.adjMatrix ℂ := by
  ext a b
  rw [adj_apply, SimpleGraph.adjMatrix_apply]

theorem adj_pow_apply_ne_zero_aux {u v : X} {h : ℕ} (p : G.Walk u v) (hp : p.length = h) :
    (adj (𝕜 := ℂ) G ^ h) u v ≠ 0 := by
  rw [adj_eq_adjMatrix_aux, SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
  exact Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨⟨p, hp⟩⟩).ne'

include Q in
theorem subconst_mul_adj_pow_mul_subconst_ne_zero {i h : ℕ} (hih : i + h ≤ D) :
    subconst (𝕜 := ℂ) G x (i + h) * adj (𝕜 := ℂ) G ^ h * subconst (𝕜 := ℂ) G x i ≠ 0 := by
  obtain ⟨z, hz⟩ := Q.exists_dist_eq_aux hih
  obtain ⟨q, hq⟩ := Y.connected.exists_walk_length_eq_dist z x
  have hqlen : q.length = i + h := by rw [hq, SimpleGraph.dist_comm, hz]
  set y := q.getVert h with hy
  have h1 : (q.take h).length = h := by
    rw [SimpleGraph.Walk.take_length, hqlen]
    omega
  have h2 : (q.drop h).length = i := by
    rw [SimpleGraph.Walk.drop_length, hqlen]
    omega
  have hzy : G.dist z y ≤ h := h1 ▸ SimpleGraph.dist_le (q.take h)
  have hyx : G.dist y x ≤ i := h2 ▸ SimpleGraph.dist_le (q.drop h)
  have htri : G.dist z x ≤ G.dist z y + G.dist y x := Y.connected.dist_triangle
  have hzx : G.dist z x = i + h := by rw [SimpleGraph.dist_comm, hz]
  have hxy : G.dist x y = i := by
    rw [SimpleGraph.dist_comm]
    omega
  intro h0
  have he := congrFun (congrFun h0 z) y
  rw [Matrix.zero_apply, mul_subconst_apply, subconst_mul_apply, ite_eq_left hz,
    ite_eq_left hxy, one_mul, mul_one] at he
  exact adj_pow_apply_ne_zero_aux (q.take h) h1 he

/-- The vanishing half of the band property (Lemma 4.1 (i), iterated). -/
theorem subconst_mul_adj_pow_mul_subconst_eq_zero_aux {i j h : ℕ} (hij : j + h < i ∨ i + h < j) :
    subconst (𝕜 := ℂ) G x i * adj (𝕜 := ℂ) G ^ h * subconst (𝕜 := ℂ) G x j = 0 :=
  subconst_mul_adj_pow_mul_subconst_eq_zero hij

/-! ### Item 3: the cubic relation (Theorem 29.1, the `A`-side) -/

/-! #### `A*` against `E*_s` -/

theorem Astar_mul_subconst_aux (s : ℕ) :
    Y.Astar * subconst (𝕜 := ℂ) G x s = Y.thetaNat s • subconst (𝕜 := ℂ) G x s := by
  rw [Astar_eq_diagonal_aux, subconst, diagonal_mul_diagonal, ← diagonal_smul]
  congr 1
  funext y
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hy : G.dist x y = s
  · rw [ite_eq_left hy, hy]
  · rw [ite_eq_right hy, mul_zero, mul_zero]

theorem subconst_mul_Astar_aux (s : ℕ) :
    subconst (𝕜 := ℂ) G x s * Y.Astar = Y.thetaNat s • subconst (𝕜 := ℂ) G x s := by
  rw [Astar_eq_diagonal_aux, subconst, diagonal_mul_diagonal, ← diagonal_smul]
  congr 1
  funext y
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hy : G.dist x y = s
  · rw [ite_eq_left hy, hy, one_mul, mul_one]
  · rw [ite_eq_right hy, zero_mul, mul_zero]

/-! #### Sandwiching a word `A^a M A^b` between `E*_t` and `E*_s` -/

theorem term_eq_zero_aux {t a r b s : ℕ} (h : s + b < r ∨ r + a < t) :
    subconst (𝕜 := ℂ) G x t * adj (𝕜 := ℂ) G ^ a * subconst (𝕜 := ℂ) G x r
      * adj (𝕜 := ℂ) G ^ b * subconst (𝕜 := ℂ) G x s = 0 := by
  rcases h with h | h
  · have h0 : subconst (𝕜 := ℂ) G x r * adj (𝕜 := ℂ) G ^ b * subconst (𝕜 := ℂ) G x s = 0 :=
      subconst_mul_adj_pow_mul_subconst_eq_zero (Or.inl h)
    calc _ = subconst (𝕜 := ℂ) G x t * adj (𝕜 := ℂ) G ^ a
          * (subconst (𝕜 := ℂ) G x r * adj (𝕜 := ℂ) G ^ b * subconst (𝕜 := ℂ) G x s) := by
          simp only [mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero]
  · have h0 : subconst (𝕜 := ℂ) G x t * adj (𝕜 := ℂ) G ^ a * subconst (𝕜 := ℂ) G x r = 0 :=
      subconst_mul_adj_pow_mul_subconst_eq_zero (Or.inl h)
    rw [h0, Matrix.zero_mul, Matrix.zero_mul]

include Q in
theorem expand_aux {M : Matrix X X ℂ} {c : ℕ → ℂ}
    (hM : ∀ r, M * subconst (𝕜 := ℂ) G x r = c r • subconst (𝕜 := ℂ) G x r) (t a b s : ℕ) :
    subconst (𝕜 := ℂ) G x t * adj (𝕜 := ℂ) G ^ a * M * adj (𝕜 := ℂ) G ^ b
        * subconst (𝕜 := ℂ) G x s
      = ∑ r ∈ Finset.range (s + b + D + 1), c r • (subconst (𝕜 := ℂ) G x t
          * adj (𝕜 := ℂ) G ^ a * subconst (𝕜 := ℂ) G x r * adj (𝕜 := ℂ) G ^ b
          * subconst (𝕜 := ℂ) G x s) := by
  have hN : ∀ y, G.dist x y ≤ s + b + D := fun y => (Y.diam y).trans (by omega)
  have h1 := sum_subconst_eq_one (𝕜 := ℂ) G x (s + b + D) hN
  calc _ = subconst (𝕜 := ℂ) G x t * adj (𝕜 := ℂ) G ^ a
          * (M * ∑ r ∈ Finset.range (s + b + D + 1), subconst (𝕜 := ℂ) G x r)
          * adj (𝕜 := ℂ) G ^ b * subconst (𝕜 := ℂ) G x s := by rw [h1, Matrix.mul_one]
    _ = ∑ r ∈ Finset.range (s + b + D + 1), subconst (𝕜 := ℂ) G x t * adj (𝕜 := ℂ) G ^ a
          * (M * subconst (𝕜 := ℂ) G x r) * adj (𝕜 := ℂ) G ^ b * subconst (𝕜 := ℂ) G x s := by
        simp only [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hM r, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]

theorem sum_single_aux (c : ℕ → ℂ) (a b s : ℕ) :
    ∑ r ∈ Finset.range (s + b + D + 1), c r • (subconst (𝕜 := ℂ) G x (s + a + b)
          * adj (𝕜 := ℂ) G ^ a * subconst (𝕜 := ℂ) G x r * adj (𝕜 := ℂ) G ^ b
          * subconst (𝕜 := ℂ) G x s)
      = c (s + b) • (subconst (𝕜 := ℂ) G x (s + a + b)
          * adj (𝕜 := ℂ) G ^ a * subconst (𝕜 := ℂ) G x (s + b) * adj (𝕜 := ℂ) G ^ b
          * subconst (𝕜 := ℂ) G x s) := by
  refine Finset.sum_eq_single (s + b) (fun r _ hr => ?_)
    (fun h => absurd (Finset.mem_range.mpr (by omega)) h)
  rw [term_eq_zero_aux (by omega), smul_zero]

include Q in
/-- `E*_t A^a A* A^b E*_s = 0` for `t > s + a + b`. -/
theorem sandwich_zero_aux {t a b s : ℕ} (ht : s + a + b < t) :
    subconst (𝕜 := ℂ) G x t * (adj (𝕜 := ℂ) G ^ a * Y.Astar * adj (𝕜 := ℂ) G ^ b)
      * subconst (𝕜 := ℂ) G x s = 0 := by
  rw [show subconst (𝕜 := ℂ) G x t * (adj (𝕜 := ℂ) G ^ a * Y.Astar * adj (𝕜 := ℂ) G ^ b)
      * subconst (𝕜 := ℂ) G x s = subconst (𝕜 := ℂ) G x t * adj (𝕜 := ℂ) G ^ a * Y.Astar
      * adj (𝕜 := ℂ) G ^ b * subconst (𝕜 := ℂ) G x s by simp only [mul_assoc],
    Q.expand_aux Astar_mul_subconst_aux]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [term_eq_zero_aux (by omega), smul_zero]

include Q in
/-- `E*_{s+a+b} A^a A* A^b E*_s = θ*_{s+b} E*_{s+a+b} A^{a+b} E*_s`. -/
theorem sandwich_eval_aux {t a b s r p : ℕ} (ht : t = s + a + b) (hr : r = s + b)
    (hp : p = a + b) :
    subconst (𝕜 := ℂ) G x t * (adj (𝕜 := ℂ) G ^ a * Y.Astar * adj (𝕜 := ℂ) G ^ b)
      * subconst (𝕜 := ℂ) G x s
      = Y.thetaNat r • (subconst (𝕜 := ℂ) G x t * adj (𝕜 := ℂ) G ^ p
          * subconst (𝕜 := ℂ) G x s) := by
  subst ht hr hp
  have e1 : subconst (𝕜 := ℂ) G x (s + a + b) * (adj (𝕜 := ℂ) G ^ a * Y.Astar
      * adj (𝕜 := ℂ) G ^ b) * subconst (𝕜 := ℂ) G x s
      = subconst (𝕜 := ℂ) G x (s + a + b) * adj (𝕜 := ℂ) G ^ a * Y.Astar
      * adj (𝕜 := ℂ) G ^ b * subconst (𝕜 := ℂ) G x s := by simp only [mul_assoc]
  have e2 : subconst (𝕜 := ℂ) G x (s + a + b) * adj (𝕜 := ℂ) G ^ (a + b)
      * subconst (𝕜 := ℂ) G x s
      = subconst (𝕜 := ℂ) G x (s + a + b) * adj (𝕜 := ℂ) G ^ a * (1 : Matrix X X ℂ)
      * adj (𝕜 := ℂ) G ^ b * subconst (𝕜 := ℂ) G x s := by
    rw [pow_add, Matrix.mul_one]
    simp only [mul_assoc]
  have hone : ∀ r, (1 : Matrix X X ℂ) * subconst (𝕜 := ℂ) G x r
      = (fun _ => (1 : ℂ)) r • subconst (𝕜 := ℂ) G x r := fun r => by
    rw [Matrix.one_mul, one_smul]
  rw [e1, Q.expand_aux Astar_mul_subconst_aux, sum_single_aux, e2, Q.expand_aux hone,
    sum_single_aux, one_smul]

/-! #### The space `L` -/

/-- `L = Span{E_{j} A* E_{j+1} - E_{j+1} A* E_{j}}`. -/
def Lsp : Submodule ℂ (Matrix X X ℂ) :=
  Submodule.span ℂ (Set.range fun j : Fin D =>
    Q.E j.castSucc * Y.Astar * Q.E j.succ - Q.E j.succ * Y.Astar * Q.E j.castSucc)

theorem E_comm_mem_Lsp (k l : Fin (D + 1)) :
    Q.E k * Y.Astar * Q.E l - Q.E l * Y.Astar * Q.E k ∈ Q.Lsp := by
  by_cases hkl : k = l
  · subst hkl
    rw [sub_self]
    exact Submodule.zero_mem _
  by_cases h1 : (k : ℕ) + 1 = l
  · have hk : (k : ℕ) < D := by have := l.isLt; omega
    obtain ⟨j, rfl, rfl⟩ : ∃ j : Fin D, j.castSucc = k ∧ j.succ = l :=
      ⟨⟨k, hk⟩, Fin.ext rfl, Fin.ext (by rw [Fin.val_succ]; exact h1)⟩
    exact Submodule.subset_span ⟨j, rfl⟩
  by_cases h2 : (l : ℕ) + 1 = k
  · have hl : (l : ℕ) < D := by have := k.isLt; omega
    obtain ⟨j, rfl, rfl⟩ : ∃ j : Fin D, j.castSucc = l ∧ j.succ = k :=
      ⟨⟨l, hl⟩, Fin.ext rfl, Fin.ext (by rw [Fin.val_succ]; exact h2)⟩
    rw [← neg_sub]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  · have hne : (k : ℕ) ≠ l := fun e => hkl (Fin.ext e)
    have hb : (k : ℕ) + 1 < l ∨ (l : ℕ) + 1 < k := by omega
    rw [Q.E_mul_Astar_mul_E_eq_zero hb, Q.E_mul_Astar_mul_E_eq_zero hb.symm, sub_self]
    exact Submodule.zero_mem _

theorem comm_mem_Lsp {m n : Matrix X X ℂ} (hm : m ∈ Submodule.span ℂ (Set.range Q.E))
    (hn : n ∈ Submodule.span ℂ (Set.range Q.E)) :
    m * Y.Astar * n - n * Y.Astar * m ∈ Q.Lsp := by
  induction hm using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k, rfl⟩ := hz
    induction hn using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨l, rfl⟩ := hw
      exact Q.E_comm_mem_Lsp k l
    | zero =>
      simp only [Matrix.mul_zero, Matrix.zero_mul, sub_self]
      exact Submodule.zero_mem _
    | add u v _ _ hu hv =>
      have e : Q.E k * Y.Astar * (u + v) - (u + v) * Y.Astar * Q.E k
          = (Q.E k * Y.Astar * u - u * Y.Astar * Q.E k)
            + (Q.E k * Y.Astar * v - v * Y.Astar * Q.E k) := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
        abel
      rw [e]
      exact Submodule.add_mem _ hu hv
    | smul c u _ hu =>
      have e : Q.E k * Y.Astar * (c • u) - (c • u) * Y.Astar * Q.E k
          = c • (Q.E k * Y.Astar * u - u * Y.Astar * Q.E k) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_sub]
      rw [e]
      exact Submodule.smul_mem _ _ hu
  | zero =>
    simp only [Matrix.mul_zero, Matrix.zero_mul, sub_self]
    exact Submodule.zero_mem _
  | add u v _ _ hu hv =>
    have e : (u + v) * Y.Astar * n - n * Y.Astar * (u + v)
        = (u * Y.Astar * n - n * Y.Astar * u) + (v * Y.Astar * n - n * Y.Astar * v) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
      abel
    rw [e]
    exact Submodule.add_mem _ hu hv
  | smul c u _ hu =>
    have e : (c • u) * Y.Astar * n - n * Y.Astar * (c • u)
        = c • (u * Y.Astar * n - n * Y.Astar * u) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_sub]
    rw [e]
    exact Submodule.smul_mem _ _ hu

theorem pow_mem_spanE_aux (k : ℕ) :
    adj (𝕜 := ℂ) G ^ k ∈ Submodule.span ℂ (Set.range Q.E) := by
  rw [← Q.span_E]
  exact Subalgebra.pow_mem _ (mem_MbSub.mp (adj_mem_MbSub G)) k

theorem one_mem_spanE_aux : (1 : Matrix X X ℂ) ∈ Submodule.span ℂ (Set.range Q.E) := by
  rw [← Q.span_E]
  exact Subalgebra.one_mem _

/-- `B_j = A^{j+1} A* - A* A^{j+1}`, `j = 0, …, D-1`. -/
def Bvec_aux (Y : DRGData G x D) (j : Fin D) : Matrix X X ℂ :=
  adj (𝕜 := ℂ) G ^ ((j : ℕ) + 1) * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ ((j : ℕ) + 1)

theorem Bvec_mem_Lsp (j : Fin D) : Bvec_aux Y j ∈ Q.Lsp := by
  have h := Q.comm_mem_Lsp (Q.pow_mem_spanE_aux ((j : ℕ) + 1)) Q.one_mem_spanE_aux
  rw [Matrix.mul_one, Matrix.one_mul] at h
  exact h

theorem subconst_comm_subconst_zero_aux (t k : ℕ) :
    subconst (𝕜 := ℂ) G x t * (adj (𝕜 := ℂ) G ^ k * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ k)
      * subconst (𝕜 := ℂ) G x 0
      = (Y.thetaNat 0 - Y.thetaNat t)
          • (subconst (𝕜 := ℂ) G x t * adj (𝕜 := ℂ) G ^ k * subconst (𝕜 := ℂ) G x 0) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_smul]
  congr 1
  · rw [show subconst (𝕜 := ℂ) G x t * (adj (𝕜 := ℂ) G ^ k * Y.Astar) * subconst (𝕜 := ℂ) G x 0
        = subconst (𝕜 := ℂ) G x t * adj (𝕜 := ℂ) G ^ k * (Y.Astar * subconst (𝕜 := ℂ) G x 0)
        by simp only [mul_assoc], Astar_mul_subconst_aux, Matrix.mul_smul]
  · rw [show subconst (𝕜 := ℂ) G x t * (Y.Astar * adj (𝕜 := ℂ) G ^ k) * subconst (𝕜 := ℂ) G x 0
        = subconst (𝕜 := ℂ) G x t * Y.Astar * adj (𝕜 := ℂ) G ^ k * subconst (𝕜 := ℂ) G x 0
        by simp only [mul_assoc], subconst_mul_Astar_aux, Matrix.smul_mul, Matrix.smul_mul]

include Q in
/-- **Claims 3–4 (descending sandwich argument).**  If `∑ c_j B_j = Z` and
`E*_t Z E*_0 = 0` for `k < t ≤ D`, then `c_j = 0` for `j ≥ k`. -/
theorem coeff_eq_zero_aux (c : Fin D → ℂ) {Z : Matrix X X ℂ}
    (hZ : ∑ j, c j • Bvec_aux Y j = Z) (k : ℕ)
    (hk : ∀ t, k < t → t ≤ D → subconst (𝕜 := ℂ) G x t * Z * subconst (𝕜 := ℂ) G x 0 = 0) :
    ∀ j : Fin D, k ≤ (j : ℕ) → c j = 0 := by
  have key : ∀ n : ℕ, ∀ j : Fin D, k ≤ (j : ℕ) → D ≤ (j : ℕ) + n → c j = 0 := by
    intro n
    induction n with
    | zero =>
      intro j _ hj
      exact absurd j.isLt (by omega)
    | succ n ih =>
      intro j hkj hj
      by_cases hjn : D ≤ (j : ℕ) + n
      · exact ih j hkj hjn
      have hsand := hk ((j : ℕ) + 1) (by omega) (by omega)
      rw [← hZ, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j] at hsand
      · rw [Matrix.mul_smul, Matrix.smul_mul, Bvec_aux, subconst_comm_subconst_zero_aux,
          smul_smul] at hsand
        rcases smul_eq_zero.mp hsand with h | h
        · rcases mul_eq_zero.mp h with h | h
          · exact h
          · exfalso
            have := DRGData.thetaNat_injective Q.thetaStar_injective (h := 0)
              (h' := (j : ℕ) + 1) (by omega) (by omega) (sub_eq_zero.mp h)
            omega
        · exfalso
          have hne := Q.subconst_mul_adj_pow_mul_subconst_ne_zero (i := 0) (h := (j : ℕ) + 1)
            (by omega)
          rw [zero_add] at hne
          exact hne h
      · intro i _ hij
        rw [Matrix.mul_smul, Matrix.smul_mul]
        have hne : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
        by_cases hlt : (i : ℕ) < j
        · rw [Bvec_aux, subconst_comm_subconst_zero_aux,
            subconst_mul_adj_pow_mul_subconst_eq_zero (Or.inl (by omega)), smul_zero, smul_zero]
        · rw [ih i (by omega) (by omega), zero_smul]
      · intro h
        exact absurd (Finset.mem_univ j) h
  intro j hj
  exact key D j hj (by omega)

include Q in
theorem linearIndependent_Bvec_aux : LinearIndependent ℂ (Bvec_aux Y) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  exact Q.coeff_eq_zero_aux g hg 0 (fun t _ _ => by rw [Matrix.mul_zero, Matrix.zero_mul]) j
    (Nat.zero_le _)

theorem span_Bvec_eq_Lsp : Submodule.span ℂ (Set.range (Bvec_aux Y)) = Q.Lsp := by
  have hle : Submodule.span ℂ (Set.range (Bvec_aux Y)) ≤ Q.Lsp := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Q.Bvec_mem_Lsp j
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  rw [finrank_span_eq_card Q.linearIndependent_Bvec_aux, Fintype.card_fin]
  have h := finrank_range_le_card (R := ℂ) (fun j : Fin D =>
    Q.E j.castSucc * Y.Astar * Q.E j.succ - Q.E j.succ * Y.Astar * Q.E j.castSucc)
  rw [Fintype.card_fin] at h
  exact h

/-! #### The theorem -/

include Q in
/-- **Theorem 29.1, the `A`-side.**  There are `β, γ, δ` with `β + 1 ≠ 0`, the recurrence
`β(θ*_{i+1} - θ*_{i+2}) = θ*_i - θ*_{i+1} + θ*_{i+2} - θ*_{i+3}`, and the cubic relation
`[A, A²A* - βAA*A + A*A² - γ(AA* + A*A) - δA*] = 0` (expanded). -/
theorem cubic_relation : ∃ β γ δ : ℂ, β + 1 ≠ 0 ∧
    (∀ i : ℕ, i + 3 ≤ D → β * (Y.thetaNat (i + 1) - Y.thetaNat (i + 2))
        = Y.thetaNat i - Y.thetaNat (i + 1) + Y.thetaNat (i + 2) - Y.thetaNat (i + 3)) ∧
    adj (𝕜 := ℂ) G ^ 3 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 3
      - (β + 1) • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar * adj (𝕜 := ℂ) G
          - adj (𝕜 := ℂ) G * Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - γ • (adj (𝕜 := ℂ) G ^ 2 * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G ^ 2)
      - δ • (adj (𝕜 := ℂ) G * Y.Astar - Y.Astar * adj (𝕜 := ℂ) G) = 0 := by
  have hD3 := Y.hD
  -- notation
  set A := adj (𝕜 := ℂ) G with hA
  set As := Y.Astar with hAs
  set Es : ℕ → Matrix X X ℂ := fun t => subconst (𝕜 := ℂ) G x t with hEs
  have hEs' : ∀ t, subconst (𝕜 := ℂ) G x t = Es t := fun t => rfl
  set θ := Y.thetaNat with hθ
  have hθinj : ∀ {a b : ℕ}, a ≤ D → b ≤ D → θ a = θ b → a = b := fun ha hb h =>
    DRGData.thetaNat_injective Q.thetaStar_injective ha hb h
  -- sandwich values of the words
  have v_zero : ∀ {t a b s : ℕ}, s + a + b < t → Es t * (A ^ a * As * A ^ b) * Es s = 0 :=
    fun h => Q.sandwich_zero_aux h
  have v_eval : ∀ {t a b s r p : ℕ}, t = s + a + b → r = s + b → p = a + b →
      Es t * (A ^ a * As * A ^ b) * Es s = θ r • (Es t * A ^ p * Es s) :=
    fun h1 h2 h3 => Q.sandwich_eval_aux h1 h2 h3
  have v_ne : ∀ {i h : ℕ}, i + h ≤ D → Es (i + h) * A ^ h * Es i ≠ 0 :=
    fun h => Q.subconst_mul_adj_pow_mul_subconst_ne_zero h
  have v_band : ∀ {i j h : ℕ}, j + h < i → Es i * A ^ h * Es j = 0 :=
    fun h => subconst_mul_adj_pow_mul_subconst_eq_zero (Or.inl h)
  -- `A² A* A - A A* A² ∈ L = span B`
  have hZL : A ^ 2 * As * A - A * As * A ^ 2 ∈ Q.Lsp := by
    have h := Q.comm_mem_Lsp (Q.pow_mem_spanE_aux 2) (Q.pow_mem_spanE_aux 1)
    rw [pow_one] at h
    exact h
  rw [← Q.span_Bvec_eq_Lsp] at hZL
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hZL
  -- Claim 4: `α_j = 0` for `j ≥ 3`
  have hα0 : ∀ j : Fin D, 3 ≤ (j : ℕ) → α j = 0 := by
    refine Q.coeff_eq_zero_aux α hα 3 (fun t ht _ => ?_)
    have e1 := v_zero (t := t) (a := 2) (b := 1) (s := 0) (by omega)
    have e2 := v_zero (t := t) (a := 1) (b := 2) (s := 0) (by omega)
    rw [pow_one] at e1 e2
    rw [Matrix.mul_sub, Matrix.sub_mul, e1, e2, sub_self]
  -- reduce to three terms
  have h0D : 0 < D := by omega
  have h1D : 1 < D := by omega
  have h2D : 2 < D := by omega
  set a1 := α ⟨0, h0D⟩ with ha1
  set a2 := α ⟨1, h1D⟩ with ha2
  set a3 := α ⟨2, h2D⟩ with ha3
  have hZ3 : A ^ 2 * As * A - A * As * A ^ 2
      = a1 • (A * As - As * A) + a2 • (A ^ 2 * As - As * A ^ 2)
        + a3 • (A ^ 3 * As - As * A ^ 3) := by
    rw [← hα]
    set f : ℕ → Matrix X X ℂ := fun n =>
      if h : n < D then α ⟨n, h⟩ • (A ^ (n + 1) * As - As * A ^ (n + 1)) else 0 with hf
    have hsum : ∑ j : Fin D, α j • Bvec_aux Y j = ∑ n ∈ Finset.range D, f n := by
      rw [← Fin.sum_univ_eq_sum_range f D]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hf]
      dsimp only
      rw [dite_eq_left j.isLt, Fin.eta, Bvec_aux]
    have hsub : ∀ n ∈ Finset.range D, n ∉ Finset.range 3 → f n = 0 := by
      intro n hn hn3
      rw [Finset.mem_range] at hn hn3
      rw [hf]
      dsimp only
      rw [dite_eq_left hn, hα0 ⟨n, hn⟩ (by show 3 ≤ n; omega), zero_smul]
    rw [hsum, ← Finset.sum_subset (Finset.range_subset_range.mpr hD3) hsub,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, hf]
    dsimp only
    rw [dite_eq_left h0D, dite_eq_left h1D, dite_eq_left h2D, zero_add, pow_one]
  -- Claim 5: `θ*_1 - θ*_2 = α₃ (θ*_0 - θ*_3)`
  have hN3 : Es 3 * A ^ 3 * Es 0 ≠ 0 := by
    have h := v_ne (i := 0) (h := 3) (by omega)
    rw [zero_add] at h
    exact h
  have hclaim5 : θ 1 - θ 2 = a3 * (θ 0 - θ 3) := by
    have e := congrArg (fun M => Es 3 * M * Es 0) hZ3
    have e1 := v_eval (t := 3) (a := 2) (b := 1) (s := 0) (r := 1) (p := 3) rfl rfl rfl
    have e2 := v_eval (t := 3) (a := 1) (b := 2) (s := 0) (r := 2) (p := 3) rfl rfl rfl
    rw [pow_one] at e1 e2
    have f1 := subconst_comm_subconst_zero_aux (Y := Y) 3 1
    have f2 := subconst_comm_subconst_zero_aux (Y := Y) 3 2
    have f3 := subconst_comm_subconst_zero_aux (Y := Y) 3 3
    rw [pow_one] at f1
    have z1 : Es 3 * A ^ 1 * Es 0 = 0 := v_band (by omega)
    have z2 : Es 3 * A ^ 2 * Es 0 = 0 := v_band (by omega)
    rw [pow_one] at z1
    rw [Matrix.mul_sub, Matrix.sub_mul, e1, e2, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul,
      Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.smul_mul] at e
    simp only [← hEs', ← hθ] at f1 f2 f3 z1 z2
    rw [f1, f2, f3, z1, z2, smul_zero, smul_zero, smul_zero, zero_add, zero_add, ← sub_smul,
      smul_smul] at e
    have e' : (θ 1 - θ 2 - a3 * (θ 0 - θ 3)) • (Es 3 * A ^ 3 * Es 0) = 0 := by
      rw [sub_smul, e, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp e').resolve_right hN3)
  have ha3ne : a3 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, sub_eq_zero] at hclaim5
    have := hθinj (by omega) (by omega) hclaim5
    omega
  -- the cubic relation
  have hcubic : A ^ 3 * As - As * A ^ 3
      - (a3⁻¹ - 1 + 1) • (A ^ 2 * As * A - A * As * A ^ 2)
      - (-(a2 / a3)) • (A ^ 2 * As - As * A ^ 2)
      - (-(a1 / a3)) • (A * As - As * A) = 0 := by
    rw [hZ3, show a3⁻¹ - 1 + 1 = a3⁻¹ by ring]
    set P1 := A * As - As * A
    set P2 := A ^ 2 * As - As * A ^ 2
    set P3 := A ^ 3 * As - As * A ^ 3
    have e : P3 - a3⁻¹ • (a1 • P1 + a2 • P2 + a3 • P3) - (-(a2 / a3)) • P2
        - (-(a1 / a3)) • P1 = (1 - a3⁻¹ * a3) • P3 := by
      module
    rw [e, inv_mul_cancel₀ ha3ne, sub_self, zero_smul]
  refine ⟨a3⁻¹ - 1, -(a2 / a3), -(a1 / a3), ?_, ?_, hcubic⟩
  · rw [sub_add_cancel]
    exact inv_ne_zero ha3ne
  · intro i hi
    set β := a3⁻¹ - 1
    set γ := -(a2 / a3)
    set δ := -(a1 / a3)
    have e := congrArg (fun M => Es (i + 3) * M * Es i) hcubic
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_zero, Matrix.zero_mul] at e
    have w1 := v_eval (t := i + 3) (a := 3) (b := 0) (s := i) (r := i) (p := 3)
      (by omega) (by omega) (by omega)
    have w2 := v_eval (t := i + 3) (a := 0) (b := 3) (s := i) (r := i + 3) (p := 3)
      (by omega) (by omega) (by omega)
    have w3 := v_eval (t := i + 3) (a := 2) (b := 1) (s := i) (r := i + 1) (p := 3)
      (by omega) (by omega) (by omega)
    have w4 := v_eval (t := i + 3) (a := 1) (b := 2) (s := i) (r := i + 2) (p := 3)
      (by omega) (by omega) (by omega)
    have w5 := v_zero (t := i + 3) (a := 2) (b := 0) (s := i) (by omega)
    have w6 := v_zero (t := i + 3) (a := 0) (b := 2) (s := i) (by omega)
    have w7 := v_zero (t := i + 3) (a := 1) (b := 0) (s := i) (by omega)
    have w8 := v_zero (t := i + 3) (a := 0) (b := 1) (s := i) (by omega)
    simp only [pow_zero, pow_one, Matrix.mul_one, Matrix.one_mul] at w1 w2 w3 w4 w5 w6 w7 w8
    rw [w1, w2, w3, w4, w5, w6, w7, w8] at e
    have hN := v_ne (i := i) (h := 3) hi
    have e' : (θ i - θ (i + 3) - (β + 1) * (θ (i + 1) - θ (i + 2)))
        • (Es (i + 3) * A ^ 3 * Es i) = 0 := by
      rw [← e]
      module
    have hs := (smul_eq_zero.mp e').resolve_right hN
    linear_combination -hs

end QPolyData

end Terwilliger
