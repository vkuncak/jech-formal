# Checkpoint 021: Boolean isomorphisms, completed stationary theory and sigma-saturation

Chapters 1–4, 6 and 8 have complete inventoried mathematical scope.
The final Chapter 8 source and reader review also covers historical context.
Chapter 1's fifteen Lean files and approved HTML preserve the exact baseline.
Chapter 5 retains every numbered result, equation and all twenty-nine exercises;
the named Zorn applications remain pending. Chapter 11 now has its first
checked module and reader, with every later obligation retained explicitly.

## Chapter 7

Included reader modules: 115.

Full Exercise 7.28 now constructs a Boolean Cantor–Bernstein isomorphism from embeddings into complete principal ideals, including the actual iteration, countable join and pasted inverse graph. Full Exercise 7.22 constructs the actual back-and-forth isomorphism between countable atomless Boolean algebras. Both new constructions need no internal Choice assumption. Earlier complete algebra, filter, representation, generation and completion-extension results remain included.

Remaining obligations:

- Exercise 7.32 with every subpart.
- Actual first-order provability and Lindenbaum construction, and remaining surrounding applications.
- Historical notes and final source-qualification review.

## Chapter 8

Included reader modules: 54.

The complete inventoried Chapter 8 is now included: all numbered results and displays, intervening mathematical claims, all nineteen exercises with visible statements and folded solutions, exact source qualifications, and historical context. The final batch proves Exercise 8.5 with actual closed-range constructions and the corrected induction for arbitrary countable order types. The local closure convention and globally closed successor-length variant are distinguished explicitly.

No inventoried chapter obligations remain.

## Chapter 9

Included reader modules: 56.

Theorem 9.7 (Dushnik–Miller) is now proved for every infinite cardinal under the explicit Choice hypothesis, including the actual singular-cardinal block construction and gluing. A precise tree-property interface and its exact tree-carrier size, cofinal-chain and full-branch bridges are included for the forthcoming weak-compactness equivalence. Earlier partition exercises, specialization, delta, almost disjoint and Kurepa results remain included.

Remaining obligations:

- Remaining partition results, including Erdos–Rado with all source hypotheses.
- Suslin-line normalization and tree equivalence, Suslin/Aronszajn existence and the two directions of the weak-compactness/tree-property equivalence.
- Exercises 9.2 and 9.8 with every subpart.
- Remaining source constructions and historical exposition.

## Chapter 10

Included reader modules: 27.

The exact sigma-saturation condition is proved for null ideals under explicit Countable Choice. Finite internal sums, finite-family measure addition and the positive-threshold finiteness bound are constructed without additional Choice. Actual positive restrictions and pushforwards of ideals prove the full Lemma 10.5(ii). The Chapter 4 and Chapter 10 pushforward graphs are identified exactly. The earlier atom, normalization, least-measure, least-ultrafilter and inaccessible results remain included.

Remaining obligations:

- Theorem 10.1, Lemma 10.6 and Corollary 10.7, including exact arbitrary indexed sums and countable positive support.
- The bridge between literal disjoint-family sigma-saturation and Boolean quotient antichains.
- Real-valued measurability, splitting and halving trees, Ulam matrices and scale constructions.
- Measurable-tree, normal quotient, Mahlo and Ramsey results 10.18–10.22.
- Strong compactness/supercompactness and fine normal measures 10.23–10.24 with all stated consequences.
- All seven exercises, remaining displayed constructions and historical exposition.

## Chapter 11

Included reader modules: 1.

The opening checked batch constructs compatible complete metrics and countable bases on actual Polish carriers, proves the closed-subspace result and the exact continuous Baire-space parametrization in Lemma 11.1, including the empty-space boundary. This batch needs no additional Choice. The complete source inventory records all remaining numbered statements, displays, exercises, intervening constructions and history.

Remaining obligations:

- Literal closed-ball scheme in (11.1), remaining Polish preliminaries and Borel hierarchy/universal-set constructions through 11.3.
- Analytic projections, actual Suslin schemes and separation in 11.4–11.11.
- Lebesgue envelopes, Fubini, Baire property and category quotient results 11.12–11.17.
- Analytic regularity and perfect sets in 11.18–11.20 with every subpart.
- All eight exercises, remaining numbered displays and unnumbered constructions, and historical exposition.

## Verification and source control

Every included chapter source is selected by its reader manifest. Unfinished
drafts are excluded from this immutable snapshot. Release requires a clean
cumulative build, compiled and source dependency audits, the independent
finite-fragment audit, tooling tests, exact reader source/math coverage,
archive integrity and Chapter 1 preservation. The source audit rejects
duplicate qualified public names. Browser checks are separately linked to
the immutable archive hash. The source, renderer, scripts and instructions
are included and can be inspected directly.

## Excluded active Lean files at the lock

- `Jech/Chapter07/BooleanPartitionProducts.lean`
- `Jech/Chapter07/CardinalityStableBooleanParts.lean`
- `Jech/Chapter07/RelativeBooleanAtoms.lean`
- `Jech/Chapter09/ColoringTreeStep.lean`
- `Jech/Chapter09/OrdinalSequenceTrees.lean`
- `Jech/Chapter09/RegularTreeBounds.lean`
- `Jech/Chapter10/IndexedNonnegativeSums.lean`
- `Jech/Chapter11/BorelOperations.lean`

## Reader-title correction for revision 1

The first 021 candidate passed compilation, source/dependency audits, renderer
coverage, archive integrity and Chapter 1 preservation. Its browser check found
a 416-pixel document at a 390-pixel viewport in Chapter 7. The cause was the
unspaced module title FinitePartialBooleanIsomorphisms, not a mathematical
formula or proof failure. Revision 1 gives all fourteen recent Boolean-module
headings readable English titles. The Lean sources and renderer assets are
identical to the first candidate. The revised archive receives its own immutable
name and verification evidence; the earlier candidate is not the released link.
