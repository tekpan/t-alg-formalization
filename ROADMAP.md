# Roadmap

The lecture note has 40 chapters and 133 labelled environments.  Every chapter is
represented in this library: all definitions are formalized and every labelled
result has a Lean statement.  **3 statements are `sorry`**, all in
`Lecture39.lean` (Lemma 39.3, Lemma 39.4 and Theorem 40.1).  This file says what
each one still needs, and what else in the notes is not yet formalized.  Numbers
are those of the rendered notes, followed by the label in the source; see
[COVERAGE.md](COVERAGE.md).

## The `Q`-polynomial hypothesis

From Chapter 33 on the notes assume that `Γ` is `Q`-polynomial.  `DRGData` carries
the dual eigenvalues `θ*` as a bare function, so this is the separate structure
`QPolyData Y` (`QPolynomial.lean`): the primitive idempotents in a `Q`-polynomial
ordering, `|X|E₁ = ∑θ*ᵢAᵢ`, and the Krein condition
`q^1_{ij} = 0` for `|i - j| > 1`.  Every result of Chapters 33–40 that the notes prove
under this hypothesis is stated with `(Q : QPolyData Y)`.

## The 3 remaining `sorry`s

They are stated under the standing hypotheses of Lectures 38–40: `QPolyData`, thinness
with respect to every vertex, and `5 ≤ D`.  Each docstring says where the proof stops.

| Statement | Status |
| --- | --- |
| `QPolyData.aplus_aminus_generalized`, Lemma 39.3 (`aplus-aminus`) | `R⁻¹` is the partial inverse of Lemma 31.1 (it kills `ker L` and inverts `R` on `RLV`), and the conclusion is that some `Ψ` makes `A⁺` and `A⁻` zero-diagonal generalized adjacency matrices of `S₁(x)`.  The inputs it needs are proved: Lemma 33.4, Theorem 35.1 (ii) and Lemma 38.1 (i), (ii).  What is missing is the `δ⁺` calculus of Lectures 38–39: Lemma 38.2, Lemma 39.1 and Lemma 39.2 (constancy of `Ψ`), together with `R⁻¹δ₂₂` being a preimage of `δ₂₂` under `R` |
| `QPolyData.tyx_eq_txy`, Lemma 39.4 (`tyx-equals-txy`) | the notes' proof uses the "Fact" `E*₁TE*₁ = Span(J̃, E*₁, Ã, A⁺, A⁻)`, which they state without proof; only `dim E*₁TE*₁ ≤ 5` is proved, in the notes and here.  The Fact says that `A⁺` and `A⁻` separate the at most four eigenvalues of `Ã` on `E*₁V ∩ 𝟙^⊥`, and no argument for it is given |
| `QPolyData.zi_independent`, Theorem 40.1 (`zi`) | proved for triangle-free (in particular bipartite) graphs; in general reduced to constancy of one entry of `Δ = E*_{i-1}(y)A_{i-1}E*₁(y)AE*₁(y)` (`ziDelta_apply`).  The notes read that entry off Lemma 39.4, and mark Lemma 40.2's nonsingularity claim "not completed" |

No other theorem depends on a `sorry`, and the library declares no axioms.

## Results not yet formalized

These have no Lean statement beyond what [COVERAGE.md](COVERAGE.md) records.

* Chapter 3: Theorem 3.1 (`cayley-graph`) (ii).
* Chapters 5–8: Theorem 5.1 (`hd2-modules`) beyond diameter and thinness,
  Theorem 6.1 (`hd2-modules2`), Definition 6.2 (`q-polynomial-graph`),
  Lemma 8.1 (`property-g`).
* Chapters 11–16: Lemmas 11.1, 11.2, Lemma 13.1, Proposition 13.1,
  Lemma 14.1 (`basic-data`) (i), (ii), Lemma 14.2 (`thin-endpoint1`),
  Definition 15.1, Lemma 15.1, Theorem 16.1 (`endpoint1`), Lemma 16.2 (`aixigi`).
  Theorem 16.1 needs algebraic integers (`IsIntegral` in Mathlib).
* Chapters 17–27: Lemma 18.1 (`dr-scheme`), the converse half of Theorem 24.1
  (`balanced`), which the notes prove in Lecture 25, Corollary 26.1 and
  Lemma 26.1, Theorem 27.1 (`p-and-q`).
* Chapter 36: the conjectures following Definition 36.1 (`dual-endpoint`).

## Notes on the formalization choices

* The notes assume a connected graph of order `≥ 2` from Chapter 1 onwards.  Here
  connectivity is an explicit hypothesis (`G.Connected`) wherever the notes use
  it, so the definitions remain meaningful for arbitrary finite graphs.
* `T(x)` is a `StarSubalgebra`.  This is not cosmetic: Lemma 1.2 (ii) is false
  for an arbitrary subalgebra of `Mat_X(𝕜)`, and the notes' proof uses exactly the
  fact that the generators are symmetric.
* Subconstituent projections are indexed by `ℕ`, with `Eᵢ*(x) = 0` for `i` larger
  than the eccentricity, rather than by `Fin (d(x)+1)`.
* Distances come from `SimpleGraph.dist`.  For a connected graph this is the graph
  metric of the notes; `dist_eq_one_iff_adj` and `Adj.diff_dist_adj` do most of the
  combinatorial work.
* The Hermitian form is `star u ⬝ᵥ v`, which is linear in the second argument.  The
  notes' `⟨u, v⟩ = uᵀ v̄` is linear in the first, so the two are complex conjugates
  of each other; statements such as Theorem 12.1 (ii) are conjugated accordingly.
* From Chapter 20 onwards the notes work inside a commutative association scheme
  with a chosen spectral decomposition.  `SchemeData` and `DRGData` make those
  hypotheses explicit: the primitive idempotents, the eigenvalues `θᵢ`, the dual
  eigenvalues `θ*ᵢ` and the Krein parameters are fields of the structure.  These
  are exactly the running assumptions of the second half of the book.
