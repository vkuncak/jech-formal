# Checkpoint 023: Complete Boolean inventory, Erdos–Rado, Vitali sets and universal Borel sets

Chapters 1–4 and 6–8 have complete inventoried mathematical scope.
Chapter 1's fifteen Lean files and approved HTML preserve the exact baseline.
Chapter 5 retains every numbered result, equation and all twenty-nine exercises;
the named Zorn applications remain pending. Chapter 7 now includes both explicit
subalgebra counterexamples, closing its mathematical inventory. Chapters 9–11 contain the checked
scope below; every remaining obligation is retained explicitly.

## Chapter 7

Included reader modules: 130.

The complete inventoried mathematical development contains all numbered definitions, results, displays, and all thirty-three exercises with their subparts. The final actual Stone-space counterexample proves both that an abstractly complete Boolean subalgebra need not preserve ambient suprema and that an internally maximal antichain need not be maximal in its ambient algebra. The arbitrary-language first-order Lindenbaum construction, Borel null/meager ideals, exact completeness terminology, and all earlier filter, ultrafilter and Boolean-algebra constructions are retained. Historical metatheoretic reports and the cited Comfort–Hager sigma-complete strengthening remain explicitly bibliographic; the complete-algebra Exercise 7.32 is proved.

No inventoried chapter obligations remain.

## Chapter 9

Included reader modules: 81.

The full finite-arity Erdos–Rado theorem is proved using actual reflection closures, reflected endpoint graphs, the lifting argument, and finite binary-power induction. Exercise 9.2, the exact continuum threshold for the uncountable pair relation, one-point/cofinality boundaries, and all higher finite-arity consequences of weak compactness are included. The full Dushnik–Miller theorem and both directions of the weak-compactness/tree-property equivalence remain included. All selection and cardinal-normalization hypotheses remain explicit.

Remaining obligations:

- Suslin-line normalization and the Suslin line/tree equivalence, the actual Aronszajn construction, and all associated source constructions.
- Exercise 9.8 with every subpart and exact strict-upper-bound requirements.
- Final comparison of every numbered display and unnumbered assertion, and remaining historical exposition.

## Chapter 10

Included reader modules: 53.

The actual interval-cover construction proves translation invariance of Lebesgue outer measure and the measurable-set/measure graph. Zorn constructs maximal rationally separated unit subsets; bounded rational translates prove full Exercise 10.1 and existence of a non-Lebesgue-measurable unit subset. A separate local argument proves that no total probability on the unit interval can satisfy translation invariance: actual dyadic translates force separated sets to be null, and clipped rational translates form a countable null cover of the interval. This argument never evaluates a hypothetical unit measure outside its carrier and does not assume agreement with Lebesgue measure. Earlier additivity, Ulam matrix and weak-inaccessibility results remain included.

Remaining obligations:

- Theorem 10.1, Lemma 10.9 and Corollary 10.10 with actual splitting trees, branch-null partitions and induced atomless measures.
- Literal-disjoint sigma-saturation versus Boolean quotient antichains.
- Exact halving trees, Lebesgue extension, scale matrix and Lemma 10.16/Corollary 10.17.
- Measurable-tree, normal quotient, Mahlo and Ramsey results 10.18–10.22.
- Strong compactness and supercompactness with fine normal measures 10.23–10.24 and stated consequences.
- Exercises 10.2–10.3 and 10.5–10.7, remaining displayed constructions, continuity and historical exposition.

## Chapter 11

Included reader modules: 14.

Full Lemma 11.2 and Corollary 11.3 are proved at every positive countable rank in Baire space, with actual successor and cofinal-limit universal-set constructions realizing (11.6)–(11.7). Same-rank subspace extension transfers strictness to every uncountable Polish space. All earlier Borel rank, closure, continuous-preimage, product and section constructions remain included. The separate parenthetical assertion of universal sets on every uncountable Polish square, and the subsequent analytic theory, remain explicit obligations.

Remaining obligations:

- Literal closed-ball scheme in (11.1), finite-product iteration, and the parenthetical universal-set statement on arbitrary uncountable Polish squares.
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

- `Jech/Chapter05/FieldVectorSpaces.lean`
- `Jech/Chapter05/FiniteCharacter.lean`
- `Jech/Chapter05/LinearIndependence.lean`
- `Jech/Chapter05/LinearSpans.lean`
- `Jech/Chapter05/OneVectorExtensions.lean`
- `Jech/Chapter10/CompleteUltrafilterUnions.lean`
- `Jech/Chapter10/MeasurableTreeProperty.lean`
- `Jech/Chapter10/MeasuredTreeCones.lean`
- `Jech/Chapter11/AnalyticPreimages.lean`
- `Jech/Chapter11/AnalyticSets.lean`
- `Jech/Chapter11/BaireUnionParameters.lean`
- `Jech/Chapter11/BorelAnalytic.lean`
- `Jech/Chapter11/ClosedProjectionOperations.lean`
- `Jech/Chapter11/ProductMaps.lean`
