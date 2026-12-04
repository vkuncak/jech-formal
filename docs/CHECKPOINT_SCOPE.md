# Checkpoint 025: Hahn–Banach, special Aronszajn trees, normal-measure applications and projective sets

Chapters 1–4 and 6–8 have complete inventoried mathematical scope.
Chapter 1's fifteen Lean files and approved HTML preserve the exact baseline.
Chapter 5 retains every numbered result, equation and all twenty-nine exercises;
actual bases and compact products are joined by the real Hahn–Banach application.
Algebraic closure remains explicitly pending. Chapter 9 adds the rational-valued
special-Aronszajn construction. Chapter 10 adds the Mahlo and Ramsey consequences,
regressive finite colorings, fine normal measures and Exercises 10.6–10.7.
Chapter 11 adds full analytic separation and the actual projective hierarchy,
including strictness, closure and Exercises 11.1–11.3. Every remaining obligation
through Chapter 11 is retained explicitly.

## Chapter 5

Included reader modules: 61.

Every numbered result 5.1–5.22, equation (5.1)–(5.23), and all twenty-nine exercises remain checked. Actual arbitrary-field vector-space bases and arbitrary compact products are retained. The Hahn–Banach application now proves the real dominated extension theorem and its seminorm/norm corollaries, with an actual operator-norm construction and an exactly norm-preserving extension. The zero-domain boundary is included and completeness of the vector space is unnecessary. This is the real-scalar formulation; a complex-scalar variant is not claimed. Algebraic closure and uniqueness up to base-field isomorphism remain explicit obligations.

Remaining obligations:

- Named Zorn application: algebraic closure and uniqueness up to base-field isomorphism, with actual field-extension constructions.

## Chapter 9

Included reader modules: 93.

The actual Aronszajn tree and the real-valued Exercise 9.8 map are retained. A separate exact-supremum rational-sequence construction now proves the unnumbered special-Aronszajn refinement: an actual Aronszajn tree has a strictly order-preserving rational-valued graph. Countable limit construction schedules both earlier levels and rational bounds. All source exercises and the earlier partition and weak-compactness results remain checked. The Suslin line/tree equivalence and its source convention normalization remain explicit obligations.

Remaining obligations:

- Theorems 9.13–9.14: Suslin-line normalization and the Suslin line/tree equivalence, with the Chapter 4 source convention normalized explicitly.
- Final comparison of all displays and unnumbered assertions, and remaining historical exposition.

## Chapter 10

Included reader modules: 70.

Lemma 10.21 now proves that singular cardinals are null for a normal measure, regular and inaccessible cardinals form large sets, and every measurable cardinal is Mahlo. Theorem 10.22 constructs one large set homogeneous at all finite arities and derives the Ramsey property. Exercise 10.6 gives the full regressive-coloring version with the exact minimum equivalence and empty-configuration boundary. Fine measures use the actual small-subset space; small-cone fineness, nonprincipality and both directions of the generalized normality criterion are proved. Exercise 10.7 constructs a normal fine measure by pushing a normal measure along the actual ordinal-point graph. All earlier measure, additivity, Ulam, Vitali, tree-property and normalization developments remain included.

Remaining obligations:

- Theorem 10.1, Lemma 10.9 and Corollary 10.10 with actual splitting trees, branch-null partitions and induced atomless measures.
- Literal-disjoint sigma-saturation versus Boolean quotient antichains.
- Exact halving trees, Lebesgue extension, the scale matrix and Lemma 10.16/Corollary 10.17.
- Strong compactness and supercompactness 10.23–10.24, the canonical fine cone filter, and their stated consequences.
- Exercises 10.2–10.3, remaining displayed constructions, continuity and historical exposition.

## Chapter 11

Included reader modules: 44.

Analytic separation now proves Lemma 11.11, the analytic/coanalytic form of Theorem 11.10, the exact child-union scheme (11.17), and Exercises 11.1–11.3. The actual internal-natural-indexed projective hierarchy realizes (11.12)–(11.14), Lemma 11.8 and Corollary 11.9, continuous-preimage and section preservation, countable and finite closure, all four strict adjacent inclusions, and the literal Delta-one-one=Borel equality and sigma algebra. Earlier positive-rank universal Borel sets, analytic projections and Suslin representations remain included. The later regularity, perfect-set and remaining exercise developments stay explicit.

Remaining obligations:

- Literal closed-ball scheme in (11.1), finite-product iteration, and the parenthetical universal-set statement on arbitrary uncountable Polish squares.
- Lebesgue envelopes, Fubini, Baire property and category quotient results 11.12–11.17.
- Analytic regularity and perfect sets in 11.18–11.20 with every subpart.
- Exercises 11.4–11.8, remaining numbered displays and unnumbered constructions, and historical exposition.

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

- `Jech/Chapter05/FieldPoints.lean`
- `Jech/Chapter05/FieldPolynomialCodes.lean`
- `Jech/Chapter05/FieldPolynomialRing.lean`
- `Jech/Chapter05/PolynomialCoefficients.lean`
- `Jech/Chapter05/PolynomialDegrees.lean`
- `Jech/Chapter05/PolynomialDivision.lean`
- `Jech/Chapter05/PolynomialFactors.lean`
- `Jech/Chapter05/PolynomialRing.lean`
- `Jech/Chapter09/CountableTreeLevels.lean`
- `Jech/Chapter09/PrunedSuslinTrees.lean`
- `Jech/Chapter09/SuslinSplittingLevels.lean`
- `Jech/Chapter09/TreeSplitting.lean`
- `Jech/Chapter10/SingularCompleteness.lean`
- `Jech/Chapter11/CategoryBasics.lean`
