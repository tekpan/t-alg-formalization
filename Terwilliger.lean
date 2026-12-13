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
Mathlib.  All forty chapters are represented; see `COVERAGE.md` for the status of
each labelled statement and `ROADMAP.md` for what remains.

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
* `Terwilliger.Lecture39` — Chapters 39–40: Lemma 39.3, Lemma 39.4 and Theorem 40.1,
  stated with the `Q`-polynomial hypothesis (`sorry`).
-/
