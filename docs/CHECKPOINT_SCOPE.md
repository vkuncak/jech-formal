# Checkpoint 022: Boolean logic and countable powers, the tree property, Ulam matrices and Borel sets

Chapters 1–4, 6 and 8 have complete inventoried mathematical scope.
Chapter 1's fifteen Lean files and approved HTML preserve the exact baseline.
Chapter 5 retains every numbered result, equation and all twenty-nine exercises;
the named Zorn applications remain pending. Chapter 7 retains the two explicit
subalgebra counterexamples described below. Chapters 9–11 contain the checked
scope below; every remaining obligation is retained explicitly.

## Chapter 7

Included reader modules: 129.

The reader includes all thirty-three Chapter 7 exercises and all subparts. Two explicit counterexamples concerning complete subalgebras and ambient maximality remain pending after final source comparison. The final batches construct the partition-product and atomic/atomless decomposition for Exercise 7.32, the actual first-order syntax and finite proof codes, the Boolean algebra of provable-equivalence classes, and the exact Borel null/meager examples. Historical notes distinguish the cited Comfort–Hager sigma-complete strengthening from the exercise theorem actually formalized. The source retains explicit Choice assumptions and all internal carrier constructions.

Remaining obligations:

- Explicit counterexample: an abstractly complete Boolean subalgebra need not preserve ambient suprema.
- Explicit counterexample: an internally maximal antichain need not remain maximal in the ambient Boolean algebra; final source review after the shared example.

## Chapter 9

Included reader modules: 67.

Both directions of Lemma 9.26 and the exact equivalence of weak compactness with inaccessibility plus the tree property are now checked. The construction includes actual ordinal sequence trees, coloring trees, lexicographic orders, large cones, cofinal chains and full-size branches, with explicit AC. The full Dushnik–Miller theorem and earlier partition, tree and exercise developments remain included.

Remaining obligations:

- Higher finite-arity consequences following Lemma 9.26 and remaining partition results including Erdos–Rado with all source hypotheses.
- Suslin-line normalization and tree equivalence, Suslin/Aronszajn existence and all associated constructions.
- Exercises 9.2 and 9.8 with every subpart.
- Remaining source constructions and historical exposition.

## Chapter 10

Included reader modules: 42.

Arbitrary indexed nonnegative sums are actual suprema of finite subsums. Exact reindexing and series bridges, countable positive support, complete additivity, Lemma 10.6, Corollary 10.7, real-valued measurability and regularity are checked. Full Exercise 10.4 requires no additional Choice. Actual Ulam matrices prove Lemmas10.12–10.14 and Corollary 10.15, including the finite predecessor boundary. AC is explicit in the Ulam selection and union bound; CountableChoice is explicit in general positive-support arguments.

Remaining obligations:

- Theorem 10.1, Lemma 10.9 and Corollary 10.10 with actual splitting trees, branch-null partitions and induced atomless measures.
- Literal-disjoint sigma-saturation versus Boolean quotient antichains.
- Exact halving trees, Lebesgue extension, scale matrix and Lemma 10.16/Corollary 10.17.
- Measurable-tree, normal quotient, Mahlo and Ramsey results 10.18–10.22.
- Strong compactness and supercompactness with fine normal measures 10.23–10.24 and stated consequences.
- Exercises 10.1–10.3 and 10.5–10.7, remaining displayed constructions, continuity and historical exposition.

## Chapter 11

Included reader modules: 8.

The checked reader now includes the actual Borel operations and hierarchy, all four rank inclusions, Borel-rank exhaustion under CountableChoice, binary Polish products, finite/countable pointclass closure, exact-rank continuous preimages, sections and diagonals, and a constructed universal open set with the rank-one strictness consequence. Polish preliminaries and Lemma 11.1 remain included. The higher-rank universal-set induction and subsequent analytic theory remain explicit obligations.

Remaining obligations:

- Literal closed-ball scheme in (11.1), finite-product iteration, and the higher-rank universal-set induction for full Lemma 11.2/Corollary 11.3.
- Analytic projections, actual Suslin schemes and separation in 11.4–11.11.
- Lebesgue envelopes, Fubini, Baire property and category quotient results11.12–11.17.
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

- `Jech/Chapter09/ConfigurationProfiles.lean`
- `Jech/Chapter09/FiniteArityWeakCompact.lean`
- `Jech/Chapter09/FiniteConfigurationEnds.lean`
- `Jech/Chapter09/FiniteProfileReduction.lean`
- `Jech/Chapter09/LocalTreeBounds.lean`
- `Jech/Chapter09/LocallyBoundedColorings.lean`
- `Jech/Chapter09/PointColorings.lean`
- `Jech/Chapter09/PointPartitionBounds.lean`
- `Jech/Chapter10/LebesgueTranslations.lean`
- `Jech/Chapter10/MeasurableFamilySums.lean`
- `Jech/Chapter10/RealTranslations.lean`
- `Jech/Chapter10/VitaliRepresentatives.lean`
- `Jech/Chapter10/VitaliTranslations.lean`
- `Jech/Chapter11/BaireCoordinates.lean`
- `Jech/Chapter11/BorelSchedules.lean`
- `Jech/Chapter11/BorelStrictPolish.lean`
- `Jech/Chapter11/BorelSubspaces.lean`
- `Jech/Chapter11/UniversalBorel.lean`
- `Jech/Chapter11/UniversalUnion.lean`
