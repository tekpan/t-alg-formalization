/-
Copyright (c) 2026 Yushan Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yushan Pan
-/

import Mathlib
import Terwilliger.Basic
import Terwilliger.Hermitian
import Terwilliger.Spectral
import Terwilliger.Subconstituent
import Terwilliger.PerronFrobenius
import Terwilliger.CollatzWielandt
import Terwilliger.Cayley
import Terwilliger.Hamming
import Terwilliger.DistanceRegular
import Terwilliger.Thin
import Terwilliger.TwoThin
import Terwilliger.DistanceMatrix
import Terwilliger.AssociationScheme
import Terwilliger.Schemes2
import Terwilliger.RFL
import Terwilliger.LateChapters
import Terwilliger.QPolynomial
import Terwilliger.FirstSubconstituent
import Terwilliger.EndpointOne
import Terwilliger.CubicRelation
import Terwilliger.TridiagonalRelations
import Terwilliger.ThinCondition
import Terwilliger.DimFive
import Terwilliger.Injection38
import Terwilliger.Lecture39
import Terwilliger.Notes.Ch01to04
import Terwilliger.Notes.Ch05to08
import Terwilliger.Notes.Ch09to10
import Terwilliger.Notes.Examples01to07
import Terwilliger.Notes.Ch11to13
import Terwilliger.Notes.Ch14to15
import Terwilliger.Notes.Endpoint1
import Terwilliger.Notes.Schemes17to23
import Terwilliger.Notes.Balanced24to28
import Terwilliger.Notes.Balanced25to27
import Terwilliger.Notes.Tridiagonal29to30
import Terwilliger.Notes.SchemesExtra
import Terwilliger.Notes.Lectures31to32
import Terwilliger.Notes.Lectures33to37
import Terwilliger.Notes.Lectures31to37Extra
import Terwilliger.Notes.Conjecture36
import Terwilliger.Notes.TwoVertex38
import Terwilliger.Notes.Lecture40Local
import Terwilliger.Notes.Fact39
import Terwilliger.Notes.Lecture40
import Terwilliger.Notes.HammingQPoly
import Terwilliger.Notes.FinalGaps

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
# Terwilliger algebras

A Lean 4 formalization of P. Terwilliger's *Lecture Note on Terwilliger Algebra*
(edited by H. Suzuki, <https://icu-hsuzuki.github.io/t-algebra/>), modulo
Mathlib.  All forty chapters are represented, and nothing is `sorry`; see
`COVERAGE.md` for the status of each labelled statement and `ROADMAP.md` for what
remains.  Where a statement of the notes is false, the corrected statement is proved,
and a theorem whose name ends in `_false` gives the counterexample (for Corollary 30.1 (iv)
at `j = 1` the counterexample is argued in a docstring only).

The library, in the order of the notes:

* `Terwilliger.Basic` — Chapter 1: the adjacency matrix, the subconstituent
  projections `Eᵢ*(x)`, the algebras `M`, `M*(x)`, `T(x)`, `T`-modules,
  irreducibility, and Lemma 1.2 (i)–(iii).
* `Terwilliger.Hermitian` — the Hermitian pairing `star u ⬝ᵥ v`, Cauchy–Schwarz,
  and orthogonal decompositions.
* `Terwilliger.Spectral` — the spectral projections of a self-adjoint matrix.
* `Terwilliger.PerronFrobenius` — Chapter 2: reducible/bipartite matrices, the
  Perron–Frobenius theorem.
* `Terwilliger.CollatzWielandt` — Chapter 2: the variational half of
  Perron–Frobenius: the compactness of the nonnegative unit sphere, the
  first-order condition at a maximiser of the quadratic form, and the strict
  positivity of such a maximiser for an irreducible matrix.
* `Terwilliger.Cayley` — Chapter 3: Cayley graphs, vertex transitivity, characters.
* `Terwilliger.Subconstituent` — Chapter 4: `Eᵢ* A Eⱼ* = 0` for `|i - j| > 1`,
  endpoints and diameters, commutativity of `M` and `M*(x)`.
* `Terwilliger.Hamming` — Chapters 5–8: `H(D,2)`, `J(D,N)` and the thin condition
  `(TH) ⇔ (C) ⇐ (S) ⇐ (G)`.
* `Terwilliger.Thin` — Chapters 9–10: the parameters `aᵢ(W)`, `xᵢ(W)` of a thin
  module, the basis `wᵢ = Eᵢ* Aⁱ w₀`, and the orthogonality relations.
* `Terwilliger.TwoThin` — Chapter 12: Theorem 12.1 on two thin modules.
* `Terwilliger.DistanceRegular` — Chapters 11–13: intersection numbers,
  distance-regularity, the trivial module, and Lemma 12.1.
* `Terwilliger.DistanceMatrix` — Chapter 16: the distance matrices `Aᵢ`.
* `Terwilliger.AssociationScheme` — Chapters 17–19: association schemes,
  association matrices, the Bose–Mesner algebra.
* `Terwilliger.Schemes2` — Chapters 20–27: the vanishing conditions, the Krein
  parameters, Norton algebras, `Q`-polynomial schemes, representations and the
  balanced conditions.
* `Terwilliger.RFL` — Chapters 30–31: the raising, flat and lowering matrices and
  the partial inverse of `R`.
* `Terwilliger.LateChapters` — Chapters 28–40: the tridiagonal pair theorem, the
  modules of endpoint one, generalized adjacency matrices, `Ψ`, `A⁺`/`A⁻` and the
  constants `zᵢ`.
* `Terwilliger.QPolynomial` — the `Q`-polynomial structure `QPolyData` (primitive
  idempotents in a `Q`-polynomial ordering, with the Krein band condition).
* `Terwilliger.FirstSubconstituent` — Chapter 33: Lemma 33.4 (iii), (iv).
* `Terwilliger.EndpointOne` — Chapter 34: Lemma 34.2 (`Tv` for an `Ã`-eigenvector `v`).
* `Terwilliger.CubicRelation` — Chapter 29: Theorem 29.1, the cubic relation.
* `Terwilliger.TridiagonalRelations` — Chapter 30: Theorem 30.1 (i), (iii), Lemma 30.1 and
  Corollary 30.1 (i), (iii).
* `Terwilliger.ThinCondition` — Chapter 37: Lemma 37.1.
* `Terwilliger.DimFive` — Chapter 35: Theorem 35.1 (ii), `dim E*₁TE*₁ ≤ 5`.
* `Terwilliger.Injection38` — Chapter 38: Lemma 38.1 (i), (ii).
* `Terwilliger.Lecture39` — Chapters 39–40: Lemma 39.3 (with the corrected predicate
  `IsGenAdjFirstSubconst'`), Lemma 39.4 and Theorem 40.1, stated with the
  `Q`-polynomial hypothesis and proved from the files below.

The directory `Terwilliger.Notes` completes the coverage, chapter by chapter:

* `Terwilliger.Notes.Ch01to04` — Chapters 1–4: Definition 1.6, Lemma 1.1 without
  connectivity, Theorem 2.1 with the notes' hypotheses, Sabidussi's theorem,
  Theorem 4.1, Lemma 4.1.
* `Terwilliger.Notes.Examples01to07` — the worked examples of Chapters 1–7.
* `Terwilliger.Notes.Ch05to08` — Chapters 5–8: isomorphism of `T`-modules,
  `Q`-polynomiality of `H(D,2)`, Theorem 7.1 over `ℂ`, Lemma 8.1.
* `Terwilliger.Notes.Ch09to10` — Chapters 5–10: Theorems 5.1, 6.1, dual thin modules,
  Lemma 9.1, Corollary 9.1, Lemmas 10.1, 10.2, Corollary 10.1.
* `Terwilliger.Notes.Ch11to13` — Chapters 11–13: Lemmas 11.1, 11.2, 13.1, Theorem 13.1.
* `Terwilliger.Notes.Ch14to15` — Chapters 12–15: Proposition 13.1, Lemmas 14.1, 14.2, 15.1.
* `Terwilliger.Notes.Endpoint1` — Chapter 16: Theorem 16.1, Lemma 16.2.
* `Terwilliger.Notes.Schemes17to23` — Chapters 17–23: example schemes, Lemma 18.1,
  `SchemeData.ofScheme`, Lemmas 20.4, 22.1.
* `Terwilliger.Notes.SchemesExtra` — Theorem 29.1 for every `D`, Lemma 21.2,
  Proposition 13.1 (ii), (iii).
* `Terwilliger.Notes.Balanced24to28` — Chapters 24–28: Theorem 24.1 (ia) ⇒ (ib),
  Lemma 26.1, Lemma 27.1 (i), Lemma 28.1 for every `Q`-polynomial graph.
* `Terwilliger.Notes.Balanced25to27` — Chapters 22–26: Lemma 22.2, Theorem 23.1, the
  converse of Theorem 24.1, Corollary 26.1.
* `Terwilliger.Notes.Tridiagonal29to30` — Chapters 26–30: `SchemeData.toQPolyData`,
  Theorem 30.1 (ii), Lemma 30.1, Corollary 30.1 (ii), (iv).
* `Terwilliger.Notes.Lectures31to32`, `Terwilliger.Notes.Lectures33to37`,
  `Terwilliger.Notes.Lectures31to37Extra` — Chapters 31–37: the unique `R⁻¹`,
  Lemmas 31.1–34.3, Theorem 35.1 (i), Lemma 37.2 (corrected).
* `Terwilliger.Notes.Conjecture36` — Conjecture 36.1 as a `Prop`.
* `Terwilliger.Notes.TwoVertex38` — Chapters 38–39: `Ψ`, Lemmas 38.2, 39.1, 39.2, 39.3.
* `Terwilliger.Notes.Fact39` — the Fact of Lecture 39 and Lemma 39.4.
* `Terwilliger.Notes.Lecture40Local` — the Terwilliger polynomial and Lemma 40.1.
* `Terwilliger.Notes.Lecture40` — Lemmas 40.2, 40.3 and Theorem 40.1.
* `Terwilliger.Notes.HammingQPoly` — `H(D,2)` satisfies the hypotheses of
  Chapters 33–40.
* `Terwilliger.Notes.FinalGaps` — Theorem 12.1 (iii) counterexample, Theorem 27.1 in
  part, Lemma 34.3, the dual lemmas of Lecture 36.
-/
