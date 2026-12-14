# Roadmap

The lecture note has 40 chapters and 134 labelled environments (Lemma `five-span` of
lecture 40 was added at commit 8638e9c of the notes' source).  Every chapter is
represented in this library: all definitions are formalized and every labelled
result has a Lean statement.  **There is no `sorry`**, and the library declares no
axioms: every declaration depends only on `propext`, `Classical.choice` and
`Quot.sound`.  The notes' statements that the library had refuted were corrected in the
notes at commit 8638e9c (Theorem 2.1 (iv), Theorem 12.1 (iii), Corollary 30.1 (iv),
Definition 37.1 with Lemmas 37.2 and 39.3), and the library proves them as the notes now
state them; where a statement
is only partly formalized, the reason is given below.  Numbers are those of the
rendered notes, followed by the label in the source; see [COVERAGE.md](COVERAGE.md)
for the status of every chapter.

## The `Q`-polynomial hypothesis

From Chapter 33 on the notes assume that `Γ` is `Q`-polynomial.  `DRGData` carries
the dual eigenvalues `θ*` as a bare function, so this is the separate structure
`QPolyData Y` (`QPolynomial.lean`): the primitive idempotents in a `Q`-polynomial
ordering, `|X|E₁ = ∑θ*ᵢAᵢ`, and the Krein condition
`q^1_{ij} = 0` for `|i - j| > 1`.  Every result of Chapters 33–40 that the notes prove
under this hypothesis is stated with `(Q : QPolyData Y)`.

Two facts make these hypotheses harmless.  The hypothesis
`hbi : IntersectionNumbersIndependent G` carried by `DRGData` follows from
distance-regularity for regular graphs (Theorem 13.1,
`intersectionNumbersIndependent_of_regular`).  And the hypotheses of Lectures 33–40
are satisfiable: `Notes/HammingQPoly.lean` builds `QPolyData` for the hypercube
`H(D,2)`, `D ≥ 3` (`hammingQPolyData`), shows it is thin, and applies Lemma 39.3,
Lemma 39.4 and Theorem 40.1 to the 5-cube (`hamming5_hypotheses`).

## What remains

None of the items below is a `sorry`: each is either absent or stated in a weaker
form, as recorded in [COVERAGE.md](COVERAGE.md).

* **Theorem 27.1 (`p-and-q`)**: the equations (cibi1) in (i) ⇒ (ii), and (iii) ⇒ (i);
  so Lemma 27.1 (iii) is proved only up to its last step (`lemma27_1_iii` gives
  condition (ii) of Theorem 27.1).  The notes cite Theorem 2.1 of P. Terwilliger,
  *A new inequality for distance-regular graphs*, Discrete Math. 137 (1995)
  319–332, without proof; only its abstract was available, and the result cannot be
  derived from the notes.  Needed: that paper's argument.
* **Lecture 36**: the counts of thin irreducible modules by `(r, r*)` ("by dual
  argument"), and the open Problem.  The dual lemmas are proved (`BandSystem`,
  `Notes/FinalGaps.lean`), so the counts are the next step.
* **Chapters 19–23 for commutative, non-symmetric schemes.**  `SchemeData` is
  symmetric.  The schemes used from Chapter 22 on are symmetric, so nothing later
  depends on this.
* **Lemma 12.1** over `ℂ` and without `|X| ≥ 2`, and the Note after it (a 7-vertex
  example).
* **The Note on Corollary 30.1 (iv) at `j = 1`** (the 7-cycle, added to the notes at
  8638e9c, whose (iv) now excludes `j = 1`) is in a docstring only: refuting the `j = 1`
  case of the library statement also needs its hypotheses for `C₇`, the cubic relation with
  the irrational dual eigenvalues `2cos(2πi/7)`.
* **Example 23.1**: axiom R3 for general `D` (done for `D = 3`).
* **Lemma 34.3 (iv)**: the description of `ℓ` as a degree of a minimal polynomial.
* **Definition 32.1**: orthogonality of the decomposition `V = ∑ Vᵢ`.
* **An explicit formula for `zᵢ`** in the intersection numbers and `Ψ` (independence of
  `x, y, z`, which is Theorem 40.1, is proved; since 8638e9c the notes do not give the
  formula either).
* **The Note after Theorem 35.1** (`Φᵢ` up to scalars; roots for classical
  parameters).
* **Conjectures** 28.1 and 36.1–36.3 are stated as `Prop`s, by design.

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
  `SchemeData.ofScheme` builds the structure from an association scheme, and
  `SchemeData.toQPolyData` passes from a `Q`-polynomial scheme to `QPolyData`.
* Where a statement of the notes (or an earlier Lean transcription) is false, the
  counterexample is a theorem whose name ends in `_false`, next to the corrected
  statement.  After the notes' corrections at 8638e9c the remaining ones refute
  earlier Lean drafts (`..._draft_false`) or show why a condition of the notes is needed
  (`lemma37_2_with_nonzero_false`, `lemma39_3_with_nonzero_false`,
  `two_thin_modules_iii_condition_needed`).  The former `pf_iv_false`,
  `two_thin_modules_iii_false`, `lemma37_2_old_false` and `lemma39_3_old_false` refuted
  versions of the notes from before 8638e9c and were removed or renamed.
