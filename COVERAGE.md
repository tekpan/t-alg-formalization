# Coverage of the lecture note

Every labelled definition and result of <https://icu-hsuzuki.github.io/t-algebra/>
(40 chapters, 133 labelled environments), with the corresponding status in this
library.  Statuses: *proved* (checked by Lean), *`sorry`* (stated, proof missing),
*formalized* (for definitions), *not formalized*.

Numbers are those of the rendered notes (bookdown numbers each kind of environment
separately within a chapter), followed by the environment's label in the source, so
"Theorem 12.1 (`two-thin-modules`)".  The statements were checked against the
polished source of the notes, branch `revision-2026-11` of
<https://github.com/tekpan/t-algebra-HS>; the polish changed no numbering.

| Ch. | Title | Labelled statements | Status |
| --- | --- | --- | --- |
| 1 | Subconstituent Algebra of a Graph | `four-vertex-graph` · `adjacency-matrix` · `regular` · `largestev` · `path` · `distance` · `connected` · `diameter` · `t-algebra` · `module` · `complete-reducibility` | Definitions 1.1–1.7 formalized (`Basic.lean`); **Lemma 1.1 (`largestev`) (i), (ii) proved** (`CollatzWielandt.lean`, `DistanceRegular.lean`); **Lemma 1.2 (`complete-reducibility`) (i)–(iii) proved** (`Basic.lean`) |
| 2 | Perron-Frobenius Theorem | `reducible` · `bipartite-mat` · `pf` · `pfl` · `bipartite` · `spec` | Definitions 2.1–2.3 formalized; **Theorem 2.1 (`pf`) (i)–(iv) and Lemma 2.1 (`pfl`) proved** (`CollatzWielandt.lean`, `PerronFrobenius.lean`); (iv) carries the extra hypothesis `C ≠ 0` (the 1×1 zero matrix is a counterexample to the notes' (iv)) |
| 3 | Cayley Graphs | `isom` · `auto` · `transitive` · `cayley` · `cyclic6` · `k6minus1` · `d6` · `cayley-graph` · `character` · `cyclic3` · `charactergroup` | **Definition 3.4 (`cayley`), Theorem 3.1 (`cayley-graph`) (i) and Lemma 3.1 (`charactergroup`) proved** (`Cayley.lean`); Theorem 3.1 (ii) not formalized |
| 4 | Examples | `charcter-group` · `character-cyclic6` · `hd2` · `rd` · `irreducible` | Definition 4.1 (`rd`) formalized; **Theorem 4.1 (`charcter-group`) (ii) (with `1 ∉ Δ`) and Lemma 4.1 (`irreducible`) (i) proved** (`Cayley.lean`, `Subconstituent.lean`) |
| 5 | $T$-Modules of $H(D,2)$, I | `isomorphic-modules` · `hd2-modules` | `H(D,2)` defined; **Theorem 5.1 (`hd2-modules`) proved in part** (diameter `D - 2r` and thinness; isomorphism class and multiplicity not formalized; `Hamming.lean`) |
| 6 | $T$-Modules of $H(D,2)$, II | `hd2-modules2` · `thin-dualthin` · `q-polynomial-graph` | Definition 6.1 (`thin-dualthin`) formalized; Theorem 6.1 (`hd2-modules2`) and Definition 6.2 (`q-polynomial-graph`) not formalized (`Hamming.lean`) |
| 7 | The Johnson Graph $J(D,N)$ | `johnson` · `j42` · `ev-johnson` · `thin-condition` | `J(D,N)` defined; **Lemma 7.1 (`ev-johnson`) (charpoly factorization, ℤ-cast) and Theorem 7.1 (`thin-condition`) (all implications) proved** (`Hamming.lean`) |
| 8 | Thin Graphs | `property-g` | Lemma 8.1 (`property-g`) not formalized; the implication **(G) ⇒ (S) of Theorem 7.1 proved** (with the swap clause and (S) over ℝ; `Hamming.lean`) |
| 9 | Thin $T$-Module, I | `thin-module-structure` · `thin-is-dualthin` · `measure-wi` · `measure` | **Lemma 9.1 (`thin-module-structure`) and Lemma 9.2 (`measure-wi`) proved** (`thin_parameters_real`, `thin_module_structure`, `thinPoly_aeval`, `thin_measure_wi`; `Thin.lean`) |
| 10 | Thin $T$-Module, II | `orthogonality` · `determined-by-m` · `isomorphic` | **Lemma 10.1 (`orthogonality`) proved (restated)** (`Thin.lean`) |
| 11 | Examples of $T$-Module | `principal-module` · `baiparite-principal` · `distance-regular` | Definition 11.1 (`distance-regular`) formalized; Lemmas 11.1, 11.2 not formalized (`DistanceRegular.lean`) |
| 12 | Distance-Regular | `distance-reguarity` · `two-thin-modules` | **Lemma 12.1 (`distance-reguarity`) and Theorem 12.1 (`two-thin-modules`) proved in full** (`DistanceRegular.lean`, `TwoThin.lean`; Theorem 12.1 is stated in the `star u ⬝ᵥ v` convention, and (iii) carries the measure-nonvanishing side condition the notes' own proof uses) |
| 13 | Modules of a DRG | `two-principal-modules` · `distance-regular-x` · `dim-diameter` | Theorem 13.1 (`distance-regular-x`): the base-point independence of the intersection numbers is used in `DistanceMatrix.lean`; Lemma 13.1, Proposition 13.1 not formalized |
| 14 | Parameters of Thin Modules, I | `basic-data` · `thin-endpoint1` | **Lemma 14.1 (`basic-data`) (iii) proved** (`basic_data_diam_bound`, the diameter bound `D ≤ 2r+d`, with the attained-diameter hypothesis `hDex`); Lemma 14.1 (i), (ii) and Lemma 14.2 (`thin-endpoint1`) not formalized |
| 15 | Parameters of Thin Modules, II | `complete-graph` · `sedond-and-largest-ev` | Definition 15.1, Lemma 15.1 not formalized |
| 16 | Thin Modoles of a DRG | `ith-incidence` · `incidence-matrices` · `endpoint1` · `aixigi` | Definition 16.1 (`ith-incidence`) formalized; **Lemma 16.1 (`incidence-matrices`) (i)–(iii) proved** (`DistanceMatrix.lean`); Theorem 16.1 (`endpoint1`), Lemma 16.2 (`aixigi`) not formalized |
| 17 | Association Schemes | `association-scheme` · `incidencemat-of-as` · `dr` · `gen-tr` · `gen-tr-case` · `centralizer-alg` | Definitions 17.1, 17.2 formalized; `AᵢAⱼ = ∑ p A` proved (`AssociationScheme.lean`) |
| 18 | Polynomial Schemes | `dr-scheme` | Lemma 18.1 not formalized |
| 19 | Commutative Association Schemes | `ei` · `dual-bose-mesner` | **Lemma 19.1 (`ei`) (strengthened, via `exists_isIdemBasis` + the spectral machinery) and the Krein parameters (with `hspan`/`hherm`) proved** (`AssociationScheme.lean`) |
| 20 | Vanishing Conditions | `pij-qij` · `phijqhij` · `vanishing-condition` · `qhij` · `vector-function-product` | **Lemmas 20.1–20.3 and Corollary 20.1 (`qhij`) proved** (with the `kval` definition and the `hne`/`hherm`/`hrel` hypotheses; `Schemes2.lean`) |
| 21 | Norton Algebras | `norton-algebra` · `autom-of-norton-algebra` | **Lemma 21.1 (`norton-algebra`) proved in part** (Norton vanishing; `Schemes2.lean`) |
| 22 | $Q$-Polynomial Schemes | `phijqhij2` · `q-polynomial` · `q-conditions` | Definition 22.1 (`q-polynomial`) formalized; **Lemma 22.2 (`q-conditions`) (i) ⇒ (ii) proved**; Q-orthogonality and `qcoef_one_injective` proved |
| 23 | Representation of a Scheme | `q-polynomial-space` · `representation-of-y` · `representation-of-hd2` · `equivalence-of-representation` · `rep-of-scheme` | Definition 23.1 (`representation-of-y`) formalized (Gram-matrix form); **Lemma 23.1 (`rep-of-scheme`) proved** |
| 24 | Balanced Conditions, I | `q-poly-representation` · `balanced` | **Theorem 24.1 (`balanced`), (ia) ⇒ (ic) proved** (`Schemes2.lean`); the converse, proved in Lecture 25 of the notes, is not formalized |
| 25 | Balanced Conditions, II | — | proof of Theorem 24.1 continued — no separate statement in the notes |
| 26 | Representation Diagrams | `beta` · `dual-eigenvalues` | Corollary 26.1, Lemma 26.1 not formalized |
| 27 | $P$-and $Q$-Polynomial Schemes | `p-and-q` · `qbinomial` · `classical` · `classical-parameters` · `classical-parameters` | Definitions 27.1 (`qbinomial`), 27.2 (`classical`) formalized; **Lemma 27.1 (`classical-parameters`) (ii) proved (restated)** (the hypothesis-free version is refuted by the one-point scheme); Theorem 27.1 (`p-and-q`) not formalized |
| 28 | The First Eigenspace of a $Q$-DRG | `EV` | **Lemma 28.1 (`EV`) proved (restated; the context-free version is refuted on C₈), using the balanced identity of Theorem 24.1** (`LateChapters.lean`) |
| 29 | Tridiagonal Pair $A, A^*$ | `aastar` | **Theorem 29.1 (`aastar`) proved (restated with explicit hypotheses; the context-free version is refuted)** |
| 30 | $R, F, L$ Matrices | `rfl-relations` · `epm-gpm` · `fr2lr2r2l` | R, F, L defined; **A = R+F+L and the memberships proved; Theorem 30.1 (`rfl-relations`) (ii) proved (restated under a balanced-type hypothesis `hbal`; the direct transcription is refuted on the dodecahedron)** |
| 31 | The "Inverse" of $R$ | `inverse-of-r` | **Lemma 31.1 (`inverse-of-r`) (i), (iv) proved at general RCLike** (`RFL.lean`) |
| 32 | Irreducible Modules of Endpoint $i$ | `action-of-r` · `vix` · `action-on-estar1v-new` · `generator-endpoint1-mod` | Definition 32.1 (`vix`) formalized; **Lemma 32.1 (`action-of-r`) proved (restated with stability/thinness/diameter)**, and the `E*₄(y)A³` injectivity used in Lecture 38 |
| 33 | Algebra on First Subconstitutent | `mezerostarm` · `eonemmstar` · `tildej-tildea` · `e1starte1star` | **Lemma 33.3 and Lemma 33.2 (i) (`eonemmstar`) proved**; Lemma 33.4 (iii) `sorry`, reduced to a single right-`A`-closure input; Lemma 33.4 (iv) (the entry symmetry `e1star_te1star_entry_symm`, the input to Lemma 39.2) and `e1star_te1star_transpose` are derived from (iii), so they depend on its `sorry` |
| 34 | Modules of Endpoint One | `mvplusmstarvstar` · `tv` · `tv-thin` | Lemmas 34.1–34.3: Lemma 34.1 (i) and the `M`-half of 34.1 (v) proved; Lemma 34.2 (`tv`) `sorry`, reduced to a single `cyclicModule`-stability input |
| 35 | $\dim E$~1~^\*^$TE$~1~^\*^ $\leq 5$ | `dim5` | Theorem 35.1 (`dim5`) (ii) restated, `sorry`; Claim 1 (`E*₁ME*₁ = Span(J̃, E*₁, Ã)`), the `p^h_{ij}` calculus and the quartic-annihilator reduction proved; the case split remains |
| 36 | Dual Endpoint | `dual-endpoint` | Definition 36.1 (`dual-endpoint`) formalized; the three conjectures not formalized |
| 37 | Generalized Adjacency Matrix | `1-thin-condition` · `generalized-adjacency-matrix` · `generalized-adjacecy-matrix` · `generalized-adjacecy-matrix` | Definition 37.1 (`generalized-adjacency-matrix`) formalized; Lemma 37.1 (`1-thin-condition`) restated with the `Q`-polynomial hypothesis and `dim E*₁W = 1` explicit, `sorry` (needs `fr2lr2r2l` (i), (iii)); the version without these hypotheses is refuted by a machine-checked 7-vertex example (`thin_of_dim_two_eq_one_draft_false`) |
| 38 | An Injection from E~11~^\*^  to E~22~^\*^ | `e11star-to-e22star` · `Psi` · `map-e11star-to-e22star` | **Lemma 38.1 (`e11star-to-e22star`) (i) proved (restated; the hypothesis-free version is false for every graph)**; Definition 38.1 (`Psi`) discussed |
| 39 | $A^+$ and $A^-$ | `delta-minus11` · `psi` · `aplus-aminus` · `tyx-equals-txy` | Lemma 39.3 (`aplus-aminus`) restated, `sorry`; **Lemma 39.4 (`tyx-equals-txy`) restated as in the polished notes (`T(y)x̂ = T(x)ŷ`), `sorry`**; the `E*_{ij}` two-vertex level calculus, the `S₁(x)×S₁(x)` support of `A±`, the reduction of Lemma 39.3 (ii) to two explicit inputs and the `E*₁ ∉ adjoin{Ã,J̃}` witness proved |
| 40 | Structure of 1-Thin DRG | `endpoint-at-most-one` · `tilde-mi` · `h` · `zi` | Theorem 40.1 (`zi`) restated, `sorry`; the entry-vs-count identification `ziDelta_apply`, the level dichotomy and the triangle-free/bipartite cases proved; the general case needs the `δ^±`/`Ψ` machinery |
