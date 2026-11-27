# Roadmap

The lecture note has 40 chapters and 133 labelled environments.  Every chapter is
represented in this library: all definitions are formalized and every labelled
result has a Lean statement.  **7 statements are `sorry`**, all in
`LateChapters.lean` (Chapters 33–40).  This file says where they are, what each
one still needs, and what else in the notes is not yet formalized.  Numbers are
those of the rendered notes, followed by the label in the source; see
[COVERAGE.md](COVERAGE.md).

## The 7 remaining `sorry`s

Each of them is restated so that it is not refuted by a small example, and its
docstring names the missing input.  One structural point is shared by all of them:
`DRGData` has no field saying that the ordering of the primitive idempotents is
`Q`-polynomial, so where the notes assume it, the statements take the hypothesis
`hθ : Function.Injective Y.thetaStar` (or an explicit `Q`-polynomial hypothesis)
instead.

| Statement | Status |
| --- | --- |
| `e1star_te1star_span`, Lemma 33.4 (`e1starte1star`) (iii) | reduced to `e1star_te1star_span_of_adjoin`, and that in turn to a single right-`A`-closure input; Lemma 33.2 (`eonemmstar`) (i), which it needs, is proved, and the primitive idempotents it needs are in the library (`drg_idempotent_basis`) |
| `module_of_endpoint_one`, Lemma 34.2 (`tv`) | the `Ã` identity, the `v⁻` lemmas and the `M`-half of Lemma 34.1 (`mvplusmstarvstar`) (v) are proved; what remains is a single `cyclicModule`-stability input |
| `dim_e1star_te1star_le_five`, Theorem 35.1 (`dim5`) (ii) | Claim 1 of the proof (`E*₁ME*₁ = Span(J̃, E*₁, Ã)`), the `p^h_{ij}` calculus and the reduction to four structure coefficients are proved; the case split at the end of the proof remains |
| `thin_of_dim_two_eq_one`, Lemma 37.1 (`1-thin-condition`) | restated with the `Q`-polynomial hypothesis and `dim E*₁W = 1` explicit; without them it is refuted by a 7-vertex example (`thin_of_dim_two_eq_one_draft_false`); the gap is Corollary 30.1 (`fr2lr2r2l`) (i), (iii) |
| `aplus_aminus_generalized`, Lemma 39.3 (`aplus-aminus`) | restated around `IsGeneralizedAdjacencyFirstSubconst`; the generating set in the membership conjunct is `{Ã, J̃, E*₁}`, because `E*₁ ∉ adjoin{Ã, J̃}` (proved); the two-vertex `E*_{ij}` calculus, the `S₁(x)×S₁(x)` support of `A±` and the reduction of (ii) to two explicit inputs are proved |
| `tyx_eq_txy`, Lemma 39.4 (`tyx-equals-txy`) | stated as in the polished notes, `T(y)x̂ = T(x)ŷ`, with thinness at every vertex and `5 ≤ D`; the proof needs Lemma 33.4 (iii), Theorem 35.1 (ii), Lemma 39.3 and Lemmas 39.1, 39.2 (`δ^±`, `Ψ`) |
| `zi_independent`, Theorem 40.1 (`zi`) | proved for triangle-free (in particular bipartite) graphs; in general reduced to constancy of one entry of `Δ = E*_{i-1}(y)A_{i-1}E*₁(y)AE*₁(y)` (`ziDelta_apply`); the gap is Lemma 39.2 (`psi`) |

Two further theorems are proved from Lemma 33.4 (iii) and so inherit its `sorry`:
`e1star_te1star_transpose` and `e1star_te1star_entry_symm` (Lemma 33.4 (iv)).  No other
theorem depends on a `sorry` (checked with `Lean.collectAxioms` over all 1238 theorems
of the library), and the library declares no axioms.

A natural order is the order of the book: 33.4 (iii), then 34.2 and 35.1 (ii),
then Corollary 30.1 (i), (iii) and 37.1, then 39.1–39.3, 39.4 and 40.1.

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
