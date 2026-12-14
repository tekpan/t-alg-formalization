# Terwilliger algebras in Lean 4

A formalization of P. Terwilliger's *Lecture Note on Terwilliger Algebra*
(edited by H. Suzuki), <https://icu-hsuzuki.github.io/t-algebra/>, carried out
modulo Mathlib.

The library builds against Lean `v4.36.0` and Mathlib `v4.36.0`.  It is about
56500 lines.  **All forty chapters are represented**: every labelled definition of
the notes is formalized, and every labelled result has a Lean statement.  **There
is no `sorry`**, and no axiom beyond `propext`, `Classical.choice` and
`Quot.sound`.  The statements the library had refuted (Theorem 2.1 (iv), Theorem 12.1
(iii), Corollary 30.1 (iv) at `j = 1`, and Definition 37.1 with Lemmas 37.2 and 39.3) were
corrected in the notes at commit 8638e9c of their source, and the library now proves
them as the notes state them; the counterexamples that motivated the corrections are kept
where they document the notes' new Notes or conditions
(`two_thin_modules_iii_condition_needed`, `lemma37_2_with_nonzero_false`,
`lemma39_3_with_nonzero_false`).
[COVERAGE.md](COVERAGE.md) records the status of each of the 134 labelled
environments of the book; [ROADMAP.md](ROADMAP.md) lists what is still not
formalized, and why.

Theorem numbers follow the rendered notes, where bookdown numbers each kind of
environment separately within a chapter (so Lemma 12.1 and Theorem 12.1 are
different results).  Each citation also gives the environment's label in the
source, for example "Theorem 12.1 (`two-thin-modules`)".  Statements were checked
against the polished source of the notes, branch `revision-2026-11` of
<https://github.com/tekpan/t-algebra-HS>, at commit 8638e9c.  That commit adds Lemma
`five-span` to lecture 40; once the book is rebuilt it is Lemma 40.2 and `tilde-mi`, `h`
become Lemmas 40.3, 40.4.  The library keeps the numbers of the rendered book (40.2 =
`tilde-mi`, 40.3 = `h`).

```
lake exe cache get   # optional: download prebuilt Mathlib
lake build
```

```lean
import Terwilliger
open Terwilliger
```

## Files

| File | Chapters | Content |
| --- | --- | --- |
| `Terwilliger/Basic.lean` | 1 | adjacency matrix `A`, valency, spheres, the subconstituent projections `Eᵢ*(x)`, the Bose–Mesner algebra `M = ⟨A⟩`, the dual Bose–Mesner algebra `M*(x)`, the subconstituent algebra `T(x)`, `T`-modules, irreducibility, orthogonal complements |
| `Terwilliger/Hermitian.lean` | — | the pairing `star u ⬝ᵥ v`, Cauchy–Schwarz, the band lemma `Eᵢ* Aᵐ Eⱼ* = 0` for `|i-j| > m`, orthogonal decompositions |
| `Terwilliger/Spectral.lean` | — | the spectral projections of a self-adjoint matrix and the spectral theorem in the form used by the notes |
| `Terwilliger/PerronFrobenius.lean` | 2 | reducible and bipartite matrices, Perron–Frobenius |
| `Terwilliger/CollatzWielandt.lean` | 2 | the variational half of Perron–Frobenius: `K` compact, the first-order condition `first_order_general`, and `maximizer_pos` |
| `Terwilliger/Cayley.lean` | 3 | the Cayley graph `Γ(G,Δ)`, left multiplication is an automorphism, characters |
| `Terwilliger/Subconstituent.lean` | 4 | `Eᵢ*(x) A Eⱼ*(x) = 0` for `|i-j| > 1`; `M*(x)` commutative |
| `Terwilliger/Hamming.lean` | 5–8 | `H(D,2)`, `J(D,N)`, and the thin condition `(TH) ⇔ (C) ⇐ (S) ⇐ (G)` |
| `Terwilliger/Thin.lean` | 9–10 | the parameters `aᵢ(W)`, `xᵢ(W)`, the polynomials `pᵢ`, orthogonality |
| `Terwilliger/DistanceRegular.lean` | 11–14 | intersection numbers `cᵢ, aᵢ, bᵢ`, distance-regularity, the trivial module, Lemma 12.1, Lemma 14.1 (iii) |
| `Terwilliger/TwoThin.lean` | 12 | Theorem 12.1 on two thin modules |
| `Terwilliger/DistanceMatrix.lean` | 16 | the distance matrices `Aᵢ` and Lemma 16.1 |
| `Terwilliger/AssociationScheme.lean` | 17–19 | association schemes, association matrices, `AᵢAⱼ = ∑ₕ p^h_{ij}Aₕ` |
| `Terwilliger/Schemes2.lean` | 20–27 | vanishing conditions, Krein parameters, Norton algebras, `Q`-polynomial schemes, representations, balanced conditions, classical parameters |
| `Terwilliger/RFL.lean` | 30–31 | the raising, flat and lowering matrices `R, F, L` and the partial inverse of `R` |
| `Terwilliger/LateChapters.lean` | 28–40 | `DRGData`, Lemma 28.1 (with the distance-3 hypothesis `BalancedVectors`), the tridiagonal pair theorem, modules of endpoint one, generalized adjacency matrices, `A⁺`/`A⁻`, the constants `zᵢ` |
| `Terwilliger/QPolynomial.lean` | 22, 33 | the `Q`-polynomial structure `QPolyData` and Lemma 33.2 (ii) |
| `Terwilliger/CubicRelation.lean` | 29 | Theorem 29.1, the cubic relation |
| `Terwilliger/TridiagonalRelations.lean` | 30 | Theorem 30.1 (i), (iii), Lemma 30.1 for `e⁺ᵢ` and `g⁺ᵢ`, Corollary 30.1 (i), (iii) |
| `Terwilliger/FirstSubconstituent.lean` | 33 | Lemma 33.4 |
| `Terwilliger/EndpointOne.lean` | 34 | Lemma 34.2 |
| `Terwilliger/DimFive.lean` | 35 | Theorem 35.1 (ii), `dim E*₁TE*₁ ≤ 5` |
| `Terwilliger/ThinCondition.lean` | 37 | Lemma 37.1 |
| `Terwilliger/Injection38.lean` | 38 | Lemma 38.1 (i), (ii) |
| `Terwilliger/Lecture39.lean` | 39–40 | Lemma 39.3, Lemma 39.4, Theorem 40.1, as stated in the notes' setting (proofs in `Notes/`) |

The directory `Terwilliger/Notes/` completes the coverage of the notes, chapter by
chapter:

| File | Chapters | Content |
| --- | --- | --- |
| `Notes/Ch01to04.lean` | 1–4 | Definition 1.6 as generated algebra, Lemma 1.1 without connectivity, Theorem 2.1 (i)–(iv) with the notes' hypotheses (irreducible means `n ≥ 2`), `not_isIrreducibleMatrix_fin_one`, Sabidussi's theorem (Theorem 3.1 (ii)), Theorem 4.1 (ii) "precisely", Lemma 4.1 in full |
| `Notes/Examples01to07.lean` | 1–7 | the worked examples: Examples 1.1, 1.2, 3.1–3.4, 4.1, 4.2 (`H(D,2)` as a Cayley graph), 7.1 |
| `Notes/Ch05to08.lean` | 5–8 | isomorphism of `T`-modules (Definition 5.1), Definition 6.2 and `Q`-polynomiality of `H(D,2)`, `J(D,N)`, Theorem 7.1 over `ℂ`, Lemma 8.1 |
| `Notes/Ch09to10.lean` | 4–10 | the spectrum of `H(D,2)`, Theorems 5.1 and 6.1 in full, dual thin modules, Definition 9.1 unconditionally, Lemma 9.1, Corollary 9.1, Lemmas 10.1, 10.2, Corollary 10.1 |
| `Notes/Ch11to13.lean` | 11–13 | Lemmas 11.1, 11.2, Example 11.1, Lemma 13.1, Theorem 13.1 (so `hbi` holds for regular graphs), the `P₃` counterexample to the library's `hbi` without regularity |
| `Notes/Ch14to15.lean` | 12–15 | Theorem 12.1 (iii) as in the notes (one nonzero measure), Proposition 13.1, Definition 14.1, Lemmas 14.1, 14.2, 15.1 |
| `Notes/Endpoint1.lean` | 11, 16 | Theorem 16.1 (endpoint-1 thin modules, algebraic integers), Examples 16.1, 16.2, Lemma 16.2 |
| `Notes/Schemes17to23.lean` | 17–23 | Examples 17.1–17.3, Lemma 18.1, the constructor `SchemeData.ofScheme`, Lemmas 20.2, 20.4, 22.1, Lemma 23.1 (iv), Example 23.1 |
| `Notes/SchemesExtra.lean` | 13, 16, 19, 21, 29 | Theorem 29.1 for every `D` in the abstract setting, Lemma 21.2, Proposition 13.1 (ii), (iii), the Note after Theorem 16.1 |
| `Notes/Balanced24to28.lean` | 24–28 | Theorem 24.1 (ia) ⇒ (ib), (ii), Lemma 26.1, Example 27.1, Lemma 27.1 (i), Lemma 28.1 for every `Q`-polynomial graph |
| `Notes/Balanced25to27.lean` | 22–26 | Lemma 22.2 in full, Theorem 23.1, Lemma 23.1 (v), the converse of Theorem 24.1 without `θ*₁ ≠ θ*₂`, Corollary 26.1 |
| `Notes/Tridiagonal29to30.lean` | 26–30 | `SchemeData.toQPolyData`, Theorem 29.1 in a `Q`-polynomial scheme, Theorem 30.1 (ii), Lemma 30.1, Corollary 30.1 (ii), (iv), Conjecture 28.1 |
| `Notes/Lectures31to32.lean` | 31–32 | the unique `R⁻¹` (Lemma 31.1) and Lemma 32.1 for it |
| `Notes/Lectures33to37.lean` | 32–37 | Lemmas 32.2, 33.2–33.4, 34.1, 34.2 as equalities, Definition 36.1 and Conjectures 36.2, 36.3, Example 37.1 |
| `Notes/Lectures31to37Extra.lean` | 31–37 | Lemmas 31.1 (iii), 32.2, 32.3, 33.1, 34.1, 34.3 (i)–(iii), Theorem 35.1 (i) and its Claim 5, Lemma 37.2 and `lemma37_2_with_nonzero_false` |
| `Notes/Conjecture36.lean` | 36 | Conjecture 36.1 as a `Prop` |
| `Notes/TwoVertex38.lean` | 38–39 | `δᵢⱼ`, `δ⁺`, `Ψ`, Lemmas 38.2, 39.1, 39.2, Definition 37.1 for `Γ₁` (`IsGenAdjFirstSubconst'`, `isGenAdjFirstSubconst'_iff`), Lemma 39.3 and `lemma39_3_with_nonzero_false` |
| `Notes/Fact39.lean` | 39 | the Fact `E*₁TE*₁ = Span(J̃, E*₁, Ã, A⁺, A⁻)` and Lemma 39.4 |
| `Notes/Lecture40Local.lean` | 35, 40 | explicit coefficients of Claim 3 of Theorem 35.1, the base-vertex-independent Terwilliger polynomial, Lemma 40.1 |
| `Notes/Lecture40.lean` | 40 | Lemma `five-span`, Lemmas 40.2, 40.3 and Theorem 40.1 |
| `Notes/HammingQPoly.lean` | 33–40 | `H(D,2)` as a `QPolyData` (`D ≥ 3`): the hypotheses of Lectures 33–40 are satisfiable |
| `Notes/FinalGaps.lean` | 12, 27, 34, 36 | the Note after Theorem 12.1 (`two_thin_modules_iii_condition_needed`), Theorem 27.1 in part ((ii) ⇒ (iii), checks for `i = 1, 2`), Lemma 27.1 (iii) in part, Lemma 34.3 (i) converse and (iv), the dual lemmas of Lecture 36 (`BandSystem`) |

## The design

* **Vertices are a `Fintype`.**  A graph is a `SimpleGraph X`; `Mat_X(K)` becomes
  `Matrix X X 𝕜` and the standard module `V = K^X` becomes `X → 𝕜`, so that
  `A *ᵥ v` is `Matrix.mulVec`.
* **The field is `RCLike 𝕜`**, i.e. `ℝ` or `ℂ` — exactly the two fields the notes
  allow.  The Hermitian form is written directly as `w̄ ᵀ v`.
* **`T(x)` is a `StarSubalgebra`,** generated by the self-adjoint matrices `A` and
  `Eᵢ*(x)`.  This makes Lemma 1.2 (i) (`a ∈ T ⇒ a* ∈ T`) true by construction and
  lets Lemma 1.2 (ii) be proved from `StarMemClass.star_mem`.
* **The spectral decomposition is a hypothesis record.**  The notes begin
  Chapters 20 and 28 by fixing the primitive idempotents of the Bose–Mesner
  algebra.  The primitive idempotents, the eigenvalues `θᵢ`, the dual eigenvalues
  `θ*ᵢ` and the Krein parameters are bundled into `SchemeData` (Chapters 20–27)
  and `DRGData` (Chapters 28–40), and every theorem of those chapters is stated
  relative to that bundle, which is the running assumption of the notes.
  `DRGData` has no field asserting that the ordering is `Q`-polynomial; results
  that need it take it as a hypothesis.

## What is proved, precisely

* `adj_transpose`, `star_adj`: `A` is symmetric and self-adjoint.
* `adj_mulVec_single`: `A x̂ = ∑_{y ∼ x} ŷ`.
* `subconst_mul_subconst`: `Eᵢ* Eⱼ* = δᵢⱼ Eᵢ*`; `sum_subconst_eq_one`: `∑ᵢ Eᵢ* = 1`.
* `isStable_orthCompl`, `isStable_orthCompl_subconstituent`: **Lemma 1.2 (ii)**;
  `exists_orthogonal_irreducible_decomposition`: **Lemma 1.2 (iii)**.
* `subconst_mul_adj_mul_subconst_eq_zero`: **Lemma 4.1 (i)**.
* `commute_of_mem_dualBoseMesner`: `M*(x)` is commutative.
* `isReducibleMatrix_sq_of_isBipartiteMatrix`: a bipartite matrix has reducible square (Chapter 2).
* `cayley_adj`, `cayley_left_mul_adj`, `cayley_vertexTransitive`,
  `cayley_stabilizer_trivial`, `cayley_leftRegular_injective`: **Theorem 3.1 (i)**.
* `adj_mulVec_sphereSum`: **Lemma 12.1**,
  `A Sᵢ = b_{i-1}S_{i-1} + aᵢSᵢ + c_{i+1}S_{i+1}`.
* `symmetric_implies_commutative`: the implication `(S) ⇒ (C)` of **Theorem 7.1**.
* `distMatrix_zero`, `distMatrix_one`, `sum_distMatrix`, `distMatrix_transpose`.
* `assocMatrix_mul`: **Definition 17.2 (iv')**, `AᵢAⱼ = ∑ₕ p^h_{ij}Aₕ`.
* `perron_frobenius`: **the Perron–Frobenius theorem** (Theorem 2.1 (i), (ii); irreducible
  matrices have `n ≥ 2` and are nonzero, `IsIrreducibleMatrix.ne_zero`),
  proved by Collatz–Wielandt — `quad C v = v ⬝ᵥ (C *ᵥ v)` is maximised over the
  nonnegative unit sphere (`isCompact_K`, `exists_maximizer`), the first-order
  condition (`first_order_general`) forces a maximiser to be strictly positive
  (`maximizer_pos`), to solve the eigenvector equation (`maximizer_eigen`), to have
  a positive eigenvalue (`quad_pos_of_ne_zero`), to dominate every eigenvalue
  (`eigenvalue_le_quad`), and to be unique up to scale (`eigenvector_unique`).
* `isIrreducible_adj`, `largest_eigenvalue_le_max_valency`: **Lemma 1.1 (i)**, via
  Perron–Frobenius applied to the adjacency matrix of a connected graph (whose
  irreducibility is the `mem_of_reachable` closure argument).
* `largest_eigenvalue_eq_valency`: **Lemma 1.1 (ii)** — for a connected regular
  graph the spectral radius is exactly the valency.
* `sphereSpan_isStable`, `trivialModule_le_sphereSpan`, `trivialModule_thin`,
  `trivialModule_thin_of_distanceRegular`, `linearIndependent_sphereSum`:
  **Lemma 12.1, (iii) ⇒ (i) and (ii)** — for a graph distance-regular at `x`,
  the sphere sums span the trivial `T(x)`-module, are linearly independent on
  nonempty spheres, and the trivial module is thin.
* `exists_perron_data`, `krylov`, `exists_eigenvector_mem_krylov`,
  `perron_mem_trivialModule`: the Perron vector of a connected graph with at
  least two vertices lies in the trivial `T(x)`-module for every `x` (a
  Krylov-space argument: otherwise `v ↦ Av - θ₀v` is injective, hence
  surjective, and pairing `x̂ = Av - θ₀v` with `δ` contradicts `δ > 0`).
* `exists_smul_of_finrank_le_one`, `subconst_mulVec_apply`, `exists_adj`,
  `perron_const_on_neighbors`, `perron_const_of_even_walk`,
  `perron_const_on_sphere`, `subconst_mulVec_perron`: **Lemma 12.1,
  (i) ⇒ (ii), first half** — thinness at every vertex makes `E₁*(w)δ` a
  multiple of `Aŵ`, so the Perron vector is constant on neighbourhoods, hence
  along even walks, hence on spheres, and `Eᵢ*(x)δ = cᵢ Sᵢ(x)`.
* `sphereSum_mem_trivialModule_perron`, `sphereSpan_le_trivialModule_perron`,
  `mulVec_sum_subconst`, `trivialModule_le_sphereSpan_perron`:
  **Lemma 12.1, (i) ⇒ (ii), second half** — the sphere sums lie in the trivial
  module, and conversely the subconstituent projections decompose every
  element of the trivial module into pieces of the thin lines through
  `Eᵢ*(x)δ ≠ 0`, which are multiples of the sphere sums.
* `ConstantOnSpheres`, `isDistanceRegularAt_of_adj_mem_sphereSpan`,
  `isDistanceRegular_of_sphereSpan_eq`: **Lemma 12.1, (ii) ⇒ (iii)** — if
  `A` maps every sphere sum into the sphere span, its value at `z` counts the
  neighbours of `z` in each sphere, so the intersection numbers depend only on
  the sphere: distance-regularity.
* `sphereSpan_eq_trivialModule_of_thin`, `lemma12_1_i_iff_ii`, `lemma12_1_iff`:
  **Lemma 12.1 in full** — for a connected graph with at least two vertices,
  thinness of the trivial module at every vertex, the sphere sums spanning the
  trivial module at every vertex, and distance-regularity are equivalent.
* `isStable_trivialModule`, `sphereSum_eq_sum_single`.
* `Hermitian.lean`: the Hermitian pairing layer — `star_mulVec_dotProduct`,
  `selfAdj_star_dotProduct`, `vnorm` with Cauchy–Schwarz
  (`abs_star_dotProduct_le_vnorm`, transported from `EuclideanSpace` without
  creating an instance on `X → ℂ`), disjoint-support orthogonality, the band
  lemma `Eᵢ* Aᵐ Eⱼ* = 0` for `|i-j| > m`, and the hand-rolled orthogonal
  decomposition `exists_orthogonal_decomp`.
* `Spectral.lean`: the spectral projections of a self-adjoint matrix —
  `IsEigenvalue`, `eigFinset` (eigenvalues real), the squarefree annihilator,
  `spectralProj` (the Lagrange projection, a polynomial in `A`) with its full
  package, `star_aeval`, and the named spectral theorem forms:
  `spectral_theorem` (`A = ∑θ θ • E_θ`), `exists_orthonormal_eigenbasis`,
  `eigFinset_sq`.
* **Lemma 9.1** (`Thin.lean`): `thin_parameters_real` (`aᵢ ∈ ℝ`, `xᵢ > 0`),
  `thin_module_structure` (the `wᵢ = E*_{r+i}Aⁱw₀` basis with the tridiagonal
  action `A wᵢ = w_{i+1} + aᵢ wᵢ + xᵢ w_{i-1}`), `thinPoly_aeval`,
  `thinPoly_monic_degree`.
* **Theorem 12.1** (`two-thin-modules`, `TwoThin.lean`): `two_thin_modules_i`
  (the two projection formulas with the sharp degree bounds),
  `two_thin_modules_ii` (the eigenvalue identities with the spectral measures;
  Lean's pairing `star u ⬝ᵥ v` is the complex conjugate of the notes' `⟨u, v⟩`,
  so the statement is the conjugate of the notes' display, multiplied through by
  `‖w‖‖w'‖`), `two_thin_modules_iii` (`p(θ)p'(θ) ∈ [0,1]` at eigenvalues where
  both measures are nonzero; `two_thin_modules_iii_of_or` is the notes' (iii), for
  eigenvalues where at least one measure is nonzero; when both vanish the claim fails, the
  Note after the theorem, `two_thin_modules_iii_condition_needed`).

## Chapter status

| Ch. | Topic | Status |
| --- | --- | --- |
| 1–4 | Subconstituent algebra, Perron–Frobenius, Cayley graphs, examples | **all labelled results proved**; Theorem 2.1 (iv) as corrected in the notes at 8638e9c (irreducible means `n ≥ 2`), with no `C ≠ 0` hypothesis |
| 5–8 | `H(D,2)`, `J(D,N)`, thin graphs | **all labelled results proved**, Theorem 7.1 over `ℂ` as in the notes |
| 9–10 | Thin `T`-modules | **all labelled results proved** |
| 11–16 | Distance-regularity, parameters of thin modules | **all labelled results proved**; Theorem 12.1 (iii) as corrected in the notes at 8638e9c (one measure nonzero), with the cube Note machine-checked; Lemma 12.1 over `ℝ` with `\|X\| ≥ 2` |
| 17–23 | Association schemes, Norton algebras, `Q`-polynomial schemes, representations | **all labelled results proved, for symmetric schemes** (the notes allow commutative ones in 19–23) |
| 24–28 | Balanced conditions, representation diagrams, classical parameters, first eigenspace | **Theorem 24.1 in full** (the converse without the notes' unproved `θ*₁ ≠ θ*₂`), Corollary 26.1, Lemma 26.1, Lemma 28.1 for every `Q`-polynomial graph; **Theorem 27.1 and Lemma 27.1 (iii) in part** (the cited Terwilliger 1995 argument is missing) |
| 29–35 | Tridiagonal pairs, `R, F, L`, `R⁻¹`, endpoint one, `dim ≤ 5` | **all labelled results proved**; Corollary 30.1 (iv) on `2 ≤ j ≤ D`, as in the notes since 8638e9c (the 7-cycle Note for `j = 1` is argued in a docstring) |
| 36 | Dual endpoint | Definition 36.1 and its claim, the dual lemmas, Conjectures 36.1–36.3 stated; the counts by `(r, r*)` not formalized |
| 37–40 | Generalized adjacency, `Ψ`, `A±`, `zᵢ` | **all labelled results proved**, including Lemma `five-span` added at 8638e9c; Definition 37.1 allows `B = O` as in the notes since 8638e9c, so Lemmas 37.2 and 39.3 hold as stated (requiring `B ≠ O` would fail when `a₁ = 0`: `lemma37_2_with_nonzero_false`, `lemma39_3_with_nonzero_false`) |

A per-statement inventory is in [COVERAGE.md](COVERAGE.md); what remains is listed in
[ROADMAP.md](ROADMAP.md).

## License

The formalization is released under the Apache 2.0 license; see [LICENSE](LICENSE).
The lecture note it formalizes is P. Terwilliger, *Lecture Note on Terwilliger
Algebra* (ed. H. Suzuki), <https://icu-hsuzuki.github.io/t-algebra/>, whose source
repository is released under CC0-1.0.
