# Chapter 11 — Borel and Analytic Sets

## Source, scope, and verification policy

**Status: the complete source has been inventoried. The Polish preliminaries,
Lemma 11.1 statement, Borel recursion (11.2), countable-rank coverage (11.3),
level closure, continuous inverse images, sections, and the actual universal
open set (11.5) are frozen and checked. The full universal-set induction,
Lemma 11.2, Corollary 11.3, and strictness on every uncountable Polish space
are frozen after warning-as-error checks, narrow builds, a compiled dependency
audit, and strict reader validation. The twelve-module analytic/Suslin batch is also frozen through Lemmas
11.6–11.7 and analytic Suslin closure after all build, compiled dependency,
source, and strict reader gates passed. Theorem 11.10, Lemma 11.11, display (11.17), and Exercises 11.1–11.3 also
are frozen in a subsequent eight-module batch after its narrow build,
compiled/source audits, and strict standalone/cumulative readers passed.
The ten-module projective hierarchy batch is frozen through the exact
Delta-one-one identity, all adjacent strict inclusions on Baire space, and
countable/finite closure, after its narrow build, compiled/source audits,
and strict standalone/cumulative readers passed.
The later regularity development checks the marked items below.**
The inventories distinguish the concrete line and plane measures from the
hypotheses used for arbitrary measures on Polish spaces.

The supplied Springer PDF is the specification. Chapter 11 occupies **printed
pages 139–153, one-based PDF pages 141–155**. All fifteen pages were rendered
and visually inspected, including formulas, proof displays, exercises, and
historical notes. Chapter 12 begins at printed p.155 / PDF p.156; the blank
printed p.154 is absent. This offset was verified directly rather than inferred
from preceding chapters. The local extraction and page images are in
`tmp/chapter11_inventory`.

There are **20 numbered definitions/results, 18 numbered displays, and eight
exercises**. The unnumbered claims below are also part of the mathematical
scope. Statements that the source supplies without proof, especially the
null-section and category-section theorems, still require proofs here. Later
consistency claims and historical attributions remain attributed narrative.

The ambient sets, relations, functions, and spaces use the same canonical
`V` with `[SetTheory V]`. The development reuses Chapter 4's actual Baire,
Cantor, real, and Polish spaces, actual topology and Borel families, and
internally constructed Lebesgue measure. There is no replacement primitive
universe, new axiom, proof hole, or unproved measure/pointclass interface.
Chapter 11 states **ZF plus Countable Choice** as its standing theory. Therefore
countable witness selections use `CountableChoice V` explicitly; the stronger
`AxiomOfChoice V` is reserved for results where the source invokes it.
Canonical least natural witnesses will be used where they avoid a Choice
premise. Countable Choice must not silently be replaced by Dependent Choice.

## Section map

| Section | Printed pages | PDF pages | Dependencies |
|---|---:|---:|---|
| Polish preliminaries and parametrization | 139 | 141 | Complete separable metrics, closed balls, Baire cylinders, continuous internal graphs |
| Borel Sets | 140–141 | 142–143 | Sigma algebras, countable ordinals, bounded recursion, countable rank bounds, Baire coordinate coding |
| Analytic Sets | 142–143 | 144–145 | Products, projections, closed graphs, Polish subspaces, continuous images |
| The Suslin Operation | 143–144 | 145–146 | Finite sequences, branch restrictions, closed schemes, countable products of Baire space |
| A Hierarchy of Projective Sets | 144–146 | 146–148 | Analytic projections, recursive pointclasses, universality, diagonalization, Borel separation |
| Lebesgue Measure | 146–148 | 148–150 | Euclidean finite products, outer measure, regular approximation, product null sections, Boolean quotients |
| The Property of Baire | 148–150 | 150–152 | Generic Polish category, meager ideal, open approximation, regular opens, category sections |
| Analytic regularity and perfect sets | 150–152 | 152–154 | Envelopes, Suslin schemes, countable tree derivatives, compact Cantor copies |
| Exercises | 152–153 | 154–155 | All preceding groups; the Vitali construction from Chapter 10 |
| Historical Notes | 153 | 155 | Attributed exposition and later consistency context |

## Boundary decisions and source corrections

1. **Empty Polish spaces.** A continuous image of the nonempty Baire space is
   nonempty. Lemma 11.1 is stated for a nonempty Polish space, with a separate
   exact equivalence explaining this boundary. The empty Polish space remains
   permitted elsewhere.
2. **The empty analytic set.** Definition 11.4's literal continuous-image
   wording omits the empty set. The pointclass includes the empty set, so that
   every closed set is analytic and the projection characterizations and
   closure statements hold. The nonempty case is exactly the source's
   continuous-image definition. No phantom surjection onto the empty set is
   introduced.
3. **The root and diameters in (11.1).** The root region is the whole space and
   may be unbounded; the positive-length regions satisfy shrinking diameter
   bounds. The expression `1/n` is not used at length zero. The printed child cover uses the closed sets themselves. Along with its
   shrinking and center conditions this forces nesting, and a usual
   Euclidean disk boundary obstructs a countable cover by strictly smaller
   nested disks. `PolishBallSchemes.lean` proves the forced nesting and
   constructs the corrected cover of each open companion by open children,
   keeping closed children inside the open parent.
4. **Borel levels start at one.** In (11.2), the lower ranks in the recursive
   clauses are positive and strictly below the current rank; no level zero
   was defined in the source. At a limit stage a fixed increasing cofinal
   rank sequence needs an explicit padding/reindexing argument to represent
   an arbitrary countable list of lower ranks.
5. **Universal-set indexing.** The induction on printed p.141 says the earlier
   universal sets have ranks at most the current rank, but the construction
   uses ranks strictly below it. The formal induction has the strict bound.
   Level-one universality includes an empty basis element, allowing the empty
   open set. Baire coordinate transformations are actual internal
   homeomorphisms, not informal identifications.
6. **Hierarchy strictness depends on the space.** The explicit diagonal
   witnesses live in Baire space. Every subset of a countable Polish space
   is already an F-sigma set. Claims for uncountable Polish spaces require
   a proved transport through an appropriate closed perfect subspace.
7. **Finite-dimensional measure.** Euclidean spaces and their rectangle
   volumes are actual finite product carriers. The assertion that every
   singleton is null assumes positive dimension; zero-dimensional Euclidean
   space is a singleton of total measure one. One-dimensional measure alone
   does not discharge the full measure review or Lemma 11.12 on the plane.
8. **Quotients are compared by maps.** The expressions equating the Borel and
   measurable, or Borel and Baire-property, quotients are implemented as
   canonical Boolean isomorphisms. Their independently formed class carriers
   need not be literally equal. Saturation and completeness need their
   actual ideal and family proofs.
9. **Lemma 11.17 has a confirmed printed slip.** On p.149 the countable union
   argument proves `S \\ D(S)` meager, while the next clause prints
   `X \\ D(S)`. The latter is false, for example when `S` is empty in a
   nonempty Baire space. The p.150 formula is correctly `U ∩ Z ≠ ∅` in the
   page image; a contrary extraction was not a source error.
10. **The perfect-image argument uses injectivity and compactness.** Continuity
    alone does not preserve absence of isolated points. In 11.18(iii) the
    constructed map is injective on a compact Cantor copy; its image is
    homeomorphic to that copy in the Hausdorff target. The proof explicitly
    uses that theorem.
11. **Exercise 11.4 has a nonincreasing budget sequence.** The source allows
    equal consecutive terms. Its conclusion is a union cover by finite
    unions of intervals, with each individual measure below its assigned
    budget; it does not say that each finite union covers the null set.
12. **Later consistency and vague generality.** The source's reference to a
    model of ZF+DC where every real set is measurable is contextual. Its
    reference to reasonable measures on Polish spaces is expressed through
    explicit proved sufficient hypotheses, with the Cantor product measure
    as a concrete example; it is not an unspecified axiom schema.

## Numbered definitions and results

| Item | Printed / PDF | Exact obligation, paraphrased | Status |
|---|---|---|---|
| Lemma 11.1 | 139 / 141 | Every nonempty Polish space is the range of an actual continuous function from Baire space, with the empty-space boundary explicit. The literal proof scheme is tracked separately as (11.1). | Checked: `PolishPreliminaries.lean` |
| Lemma 11.2 | 140–141 / 142–143 | For every positive countable ordinal alpha, construct a Sigma-zero-alpha subset of Baire square whose sections enumerate every Sigma-zero-alpha subset of Baire space. | Checked and frozen in `UniversalBorel.lean`, using the coordinate, padding, and schedule modules |
| Corollary 11.3 | 141 / 143 | For each positive countable alpha there is a Sigma-zero-alpha set of Baire space outside Pi-zero-alpha, using the universal-set diagonal. | Checked and frozen: full positive-countable-rank existence in `UniversalBorel.lean` |
| Definition 11.4 | 142 / 144 | Analytic subsets of a Polish space, including the empty-set convention and the exact nonempty continuous-image characterization. | Checked and frozen in `AnalyticSets.lean` |
| Definition 11.5 | 142 / 144 | Projection of an actual subset of a product onto its first factor, with exact element and subset laws. | Checked and frozen in `AnalyticSets.lean` |
| Lemma 11.6(i–iv) | 142–143 / 144–145 | Equivalence of analytic, continuous image of a Borel subset of a Polish space, projection of a Borel subset of a Polish product, and projection of a closed subset of X times Baire space. Include both directions and all empty cases. | Checked and frozen in `BorelAnalytic.lean`, with the actual closed-projection construction |
| Lemma 11.7 | 144 / 146 | Analytic subsets of a Polish space are exactly Suslin operations applied to actual closed-set schemes. | Checked and frozen in `SuslinRepresentation.lean`, including normalization, the literal continuous image/closure schemes, and the empty case |
| Lemma 11.8 | 145 / 147 | For every positive natural level n construct a universal Sigma-one-n subset of Baire square. | Checked and frozen in `UniversalProjective.lean`, with exact internal-natural recursion and explicit interleaving witness maps; projective batch frozen |
| Corollary 11.9 | 145 / 147 | For every positive natural n construct a Sigma-one-n set outside Pi-one-n by diagonalization. | Checked and frozen in `UniversalProjective.lean`; projective batch frozen |
| Theorem 11.10 (Suslin) | 145 / 147 | An analytic set with analytic complement is Borel; consequently Delta-one-one is exactly the Borel sigma algebra. | Main analytic/complement equivalence checked and frozen in `AnalyticSeparation.lean`; the exact named projective-family equality is also checked and frozen in `ProjectiveBorel.lean`. The separation batch is frozen |
| Lemma 11.11 (separation) | 146 / 148 | Any two disjoint analytic subsets of a Polish space admit a Borel separator. Include the double-countable separator construction and least bad-child recursion. | Compiled in `AnalyticSeparation.lean`, using `BorelSeparation`, `BairePrefixLimits`, and `SeparationBranches`; the separation batch is frozen |
| Lemma 11.12 | 148 / 150 | A Lebesgue measurable subset of the real plane is null exactly when its vertical section is null outside a null exceptional set. Prove the theorem although the source does not. | Checked in `PlaneFubini.lean`: countable rectangle-cover estimates in the forward direction, and compact positive subsets with finite section covers in the converse direction |
| Lemma 11.13 | 148 / 150 | Every subset of positive-dimensional Euclidean space has a measurable envelope whose measurable portions outside the original set are null; include infinite outer measure via sigma finiteness. | Checked for the actual line, plane, and every positive finite Euclidean product in `MeasurableEnvelopes.lean`, `PlaneMeasurability.lean`, and `FiniteEuclideanLebesgue.lean` |
| Definition 11.14 | 148 / 150 | Baire property means differing from an open set by a meager set, relative to the actual ambient carrier. | Checked in `BaireProperty.lean` on the actual topology carrier |
| Lemma 11.15 | 149 / 151 | The Baire-property subsets of a Polish space form a sigma algebra and contain all Borel sets. | Checked in `BaireProperty.lean`, with the sigma-algebra and Borel inclusion |
| Lemma 11.16 | 149 / 151 | A subset of the real plane with the Baire property is meager exactly when its vertical sections are meager outside a meager exceptional set. Prove the theorem although the source does not. | Checked in `KuratowskiUlam.lean` for the real plane and in the second-countable product form |
| Lemma 11.17 | 149–150 / 151–152 | Every subset S of a Polish space has a Baire-property envelope A such that every Baire-property subset of A minus S is meager. Construct the local nonmeagerness locus D(S) and correct the source slip. | Checked in `CategoryEnvelopes.lean`, with the actual closed local locus and the corrected excess |
| Theorem 11.18(i) | 150–151 / 152–153 | Every analytic real set, and the stated Euclidean/general measure extension under explicit sufficient hypotheses, is measurable. Use measurable envelopes and the Suslin spill-set containment. | Checked for real Lebesgue measure, every positive finite Euclidean product with its actual rectangle-cover measure, Cantor product measure, and under stated sufficient hypotheses on Polish-space measures |
| Theorem 11.18(ii) | 150–151 / 152–153 | Every analytic subset of a Polish space has the Baire property. Give the category-envelope proof in full. | Checked in `AnalyticRegularity.lean` by the category envelope and Suslin spill argument |
| Theorem 11.18(iii) | 150–152 / 152–154 | Every uncountable analytic subset of a Polish space contains a nonempty perfect subset. Construct the countable-tree derivative, stabilization, and injective compact Cantor image. | Checked in `AnalyticPerfectSets.lean` using the internal derivative and injective compact Cantor image |
| Corollary 11.19 | 150 / 152 | Every coanalytic real set is Lebesgue measurable and has the Baire property. | Checked in `AnalyticRegularity.lean` by complementation |
| Corollary 11.20 | 150 / 152 | Every analytic subset of a Polish space, in particular every Borel set, is at most countable or has the cardinality of the continuum. Prove the ambient upper bound as well as the perfect-set lower bound. | Checked in `AnalyticPerfectSets.lean`, including the Borel special case and the ambient upper bound |

The three rows for Theorem 11.18 are subparts of one numbered theorem; the
numbered-item count remains twenty.

## Numbered displays and constructions

| Display | Printed / PDF | Obligation | Status |
|---|---|---|---|
| (11.1) | 139 / 141 | A finite-sequence-indexed family of closed balls/regions with root X, positive-length shrinking diameters, child cover, and descendant-center containment; prove branch uniqueness, continuity, and surjectivity. | Checked in `PolishBallSchemes.lean` with covering by open companions, exact reciprocal diameters, and the continuous surjection. A separate theorem shows the printed closed cover would force nesting |
| (11.2) | 140 / 142 | Actual Borel hierarchy: open/closed level one; higher Sigma levels are countable unions of lower positive Pi levels, with dual Pi clause. | Checked: `BorelOperations.lean` and `BorelHierarchy.lean` |
| (11.3) | 140 / 142 | The unions of all positive countable Sigma and Pi levels both equal the existing Borel family. | Checked: `BorelRanks.lean`, with explicit CountableChoice and actual rank selection/bounding |
| (11.4) | 140 / 142 | Exact section equation for universal Borel sets. | Checked in `BorelSections.lean`: actual sections, membership equation, and precise universal property |
| (11.5) | 141 / 143 | Universal open set from a natural enumeration of a countable basis with an empty element. | Checked in `UniversalOpen.lean`: actual enumeration, product-open set, and every open section |
| (11.6) | 141 / 143 | Successor universal set obtained by taking the countable union of complements of coordinate sections, with actual Gamma-based coordinate decoding. | Checked and frozen: `universalSuccessorSet`, its exact membership formula, and `universalBorelSigma_successor` |
| (11.7) | 141 / 143 | Limit universal set using a fixed positive increasing cofinal sequence and a proved schedule for lower-rank pieces. | Checked and frozen: `universalBorelSigma_limit_construction` returns both internal graphs, the increasing cofinal property, and actual universality; finite padding is proved in `UniversalUnion.lean` |
| (11.8) | 141 / 143 | Diagonal pullback of the universal Borel set; prove the contradiction if its complement were at the same Sigma level. | Checked in `BorelSections.lean`; full positive-countable-rank instantiation checked in `UniversalBorel.lean` |
| (11.9) | 143 / 145 | Suslin operation as the union over Baire branches of the relative intersection of all prefix-indexed values, including the empty prefix. | Checked and frozen in `SuslinOperation.lean` |
| (11.10) | 143 / 145 | Normalize a scheme by finite prefix intersections without changing its Suslin value. | Checked and frozen in `SuslinOperation.lean`: exact finite prefix family, branch equality, and closed/Borel preservation |
| (11.11) | 144 / 146 | For a continuous Baire map, the intersections of its prefix-cylinder images and of their closures are both the singleton image of the branch. | Checked and frozen in `ContinuousImageSchemes.lean`, with the exact two singleton intersection identities |
| (11.12) | 144 / 146 | Actual projective hierarchy: analytic level one, complements, projections of the preceding complementary level, and Delta intersections. | Checked in `ProjectiveHierarchy.lean` using two internal omega sequences for the successive products with Baire space and their level families. |
| (11.13) | 145 / 147 | Explicit universal projective set through a Baire-square homeomorphism and a preceding universal set. | Checked and frozen in `ProjectiveUniversalMaps.lean` and `UniversalProjective.lean`; projective batch frozen |
| (11.14) | 145 / 147 | Closed/proper projective predecessor projection normal form used to prove universality. | Both exact predecessor cases used in the checked and frozen `UniversalProjective.lean` proof; projective batch frozen |
| (11.15)(i) | 147 / 149 | Euclidean intervals are measurable with their rectangle volume, including endpoint conventions. | Checked for every positive finite dimension with exact half-open rectangle volume in `FiniteRectangleCalibration.lean`. The line and plane also have the endpoint-independent formula |
| (11.15)(ii) | 147 / 149 | Measurable subsets form a sigma algebra containing Borel sets. | Checked for the finite Euclidean spaces in `FiniteEuclideanLebesgue.lean` |
| (11.15)(iii) | 147 / 149 | Countable additivity on disjoint measurable families, using the actual extended nonnegative sum. | Checked in `FiniteEuclideanLebesgue.lean` through the actual Carathéodory measure |
| (11.15)(iv) | 147 / 149 | Sigma finiteness through explicit finite-measure pieces. | Checked in `FiniteEuclideanLebesgue.lean` using bounded rational boxes |
| (11.15)(v) | 147 / 149 | All null subsets are measurable; null sets form a sigma ideal and contain singletons in positive dimension. | Pending |
| (11.15)(vi) | 147 / 149 | Measure equals the supremum of measures of compact subsets for every measurable set, including infinite measure. | Checked on the actual plane in `PlaneInnerRegularity.lean`, with an explicit finite exhaustion and the supremum over compact subsets |
| (11.15)(vii) | 147 / 149 | Every measurable set lies between an F-sigma subset and a G-delta superset with null gap. | Checked for the actual line and plane in `OpenCoverApproximation.lean`, including infinite outer measure through finite-measure exhaustion |
| (11.16) | 150 / 152 | An analytic image is the Suslin value both of its cylinder-image scheme and of the closure scheme. | Checked and frozen in `ContinuousImageSchemes.lean`: exact range equality for both actual schemes |
| (11.17) | 150 / 152 | Every cylinder image is the union of all one-coordinate extensions. | Compiled in `CylinderImageChildren.lean`; separate the separation batch is frozen |
| (11.18) | 151 / 153 | The root value minus a Suslin value is contained in the union of all parent-minus-children spill sets; build a witnessing branch using least natural choices. | Checked in `SuslinSpill.lean`, with the canonical least-successor branch |

Display (11.15) has seven tracked subparts but is one numbered display.

## Unnumbered mathematical obligations

| Printed / PDF | Obligation | Status |
|---|---|---|
| 139 / 141 | A Polish space has a compatible complete metric on its original carrier, a countable basis, and the T1 and Hausdorff properties. | Checked with bounded ordinal-real distance graphs and ordinal rational ball radii in `OrdinalPolishPreliminaries.lean`. `PolishPreliminaries.lean` keeps the existing metric API through exact comparisons. |
| 139 / 141 | Closed subspaces of Polish spaces are Polish, including the empty subspace and the full homeomorphism-based definition. | Checked: `PolishPreliminaries.lean` |
| 139 / 141 | Finite products of Polish spaces are Polish, with actual product topology and metric transport. | Checked in `FinitePolishProducts.lean` by internal finite iteration of the ordinary product construction |
| 140 / 142 | Every open set of a metric/Polish space is F-sigma and every closed set is G-delta. | Checked: `BorelOperations.lean` |
| 140 / 142 | Every subset of a countable Polish space is F-sigma, including finite and empty spaces. | Checked: `BorelOperations.lean` |
| 140 / 142 | For positive alpha below beta, all four same/opposite Borel-level inclusions hold. | Checked: `BorelHierarchy.lean` |
| 140 / 142 | Each positive Borel level is closed under finite unions and intersections. Sigma levels are closed under countable unions and Pi levels under countable intersections. | Checked in `BorelClosure.lean`, including empty finite families and explicit CountableChoice for countable witness selection |
| 140 / 142 | Continuous inverse images preserve each positive Borel level. | Checked in `BorelClosure.lean`; no additional Choice premise |
| 140–141 / 142–143 | Countable families of countable ranks have a countable upper bound under Countable Choice; this justifies the sigma-algebra union of the hierarchy. | Checked: `BorelRanks.lean` |
| 140–141 / 142–143 | Same-rank subspace extension and homeomorphic transport needed to transfer Borel witnesses. | Checked and frozen in `BorelSubspaces.lean`, with explicit CountableChoice for selecting countably many ambient extensions |
| 141 / 143 | The Borel hierarchy is strict on every uncountable Polish space, with a proved transport from the Baire/perfect-space construction; explain the countable-space exception. | Checked and frozen in `BorelStrictPolish.lean`: unary Baire-to-Cantor transport, actual closed Cantor copy, and strict successive Sigma levels |
| 140 / 142 | The parenthetical extension of Lemma 11.2: every uncountable Polish X admits a universal Sigma-alpha subset of X times X, not only strictness witnesses. | Checked in `UniversalPolishParameters.lean` and `UniversalPolishSquares.lean` with actual universal sets on the specified square |
| 142 / 144 | All Borel subsets of a Polish space are analytic; analytic sets are closed under countable unions and intersections, continuous images, and continuous inverse images. | Checked and frozen throughout the analytic foundations, including `BorelAnalytic.lean` and `AnalyticPreimages.lean`; exact CountableChoice boundary retained |
| 142–143 / 144–145 | A continuous graph into a Hausdorff space is closed; projections are continuous; binary products and closed subspaces used in 11.6 are Polish. | Checked: `PolishProducts.lean` and `PolishPreliminaries.lean` |
| 143 / 145 | Closed projections are closed under countable unions and intersections, with explicit Baire coding of countably many witnesses. | Checked and frozen in `ClosedProjectionOperations.lean` |
| 143–144 / 145–146 | Suslin operation preserves analyticity; closed and Borel schemes give analytic values. | Checked and frozen in `SuslinClosed.lean` and `SuslinAnalytic.lean`, through actual point-branch relations and analytic level-rectangle decomposition |
| 144–145 / 146–147 | Projective-level inclusions, finite union/intersection closure, continuous inverse-image closure, and strictness in Baire space. | Checked and frozen across `ProjectiveInclusions`, `ProjectiveClosure`, `ProjectiveFiniteOperations`, `ProjectivePreimages`, and `ProjectiveStrictness`, including countable closure and all four proper inclusions; projective batch frozen |
| 145 / 147 | Delta-one-one is a sigma algebra containing the Borel sets, before its equality is derived from separation. | Checked and frozen independently of separation in `ProjectiveBorel.lean`, followed by the exact equality from separation; projective batch frozen |
| 146 / 148 | If each pair A_n,B_m has a Borel separator, their countable unions have one; select the countable separator family with Countable Choice. | Compiled in `BorelSeparation.lean`, with an actual selected array and separator formed by a union of row intersections; the separation batch is frozen |
| 146–147 / 148–149 | Build finite-dimensional Lebesgue outer measure from actual countable rectangular covers and volume sums, including infinity; define measurable sets by the Caratheodory splitting equality. | Checked in `FiniteRectangleOuterMeasure.lean`, `FiniteRectangleMeasurability.lean`, and `FiniteEuclideanLebesgue.lean`, including actual internal volumes, measurable coordinate cuts, and the finite exhaustion |
| 147 / 149 | A set is measurable exactly when it differs from a Borel set by a null set. | Checked for the actual real line in `BorelMeasureHull.lean` |
| 147 / 149 | Canonical Borel/null and measurable/null quotient isomorphism; sigma completeness, sigma saturation, and full completeness. | Checked for the actual real line in `LebesgueQuotients.lean` and `LebesgueQuotientCompleteness.lean` |
| 147 / 149 | Under full Choice, the Vitali and Bernstein examples are nonmeasurable; the Bernstein argument includes the positive-measure compact subset and perfect-subset step. | Pending |
| 148 / 150 | Extend the regularity argument to explicit sufficient measure hypotheses on Polish spaces; instantiate it with the existing Cantor product measure. | Checked in `AnalyticRegularity.lean` for a complete outer measure with the stated upper approximation and exhaustion hypotheses, including the Cantor product measure |
| 148 / 150 | Generic Polish Baire category: countable dense-open intersections are dense, and every nonempty open set is nonmeager. | Checked in `PolishBaireCategory.lean`, with a least-coded nested-ball state graph and its complete-metric limit |
| 148 / 150 | Equivalent nowhere-density definitions through dense-open complements, local disjoint subopens, and closure; all required ambient subset hypotheses. | Pending |
| 148 / 150 | The meager subsets form a sigma ideal. Countable subsets are meager in the perfect spaces R^n (positive dimension), Baire space, and Cantor space. | Pending |
| 149 / 151 | Open, closed, and meager sets have the Baire property; the boundary of an open set is nowhere dense; complements and countable unions preserve the property. | Checked in `BaireProperty.lean`, including the closed-boundary argument and the countable closure |
| 149 / 151 | Baire property is equivalent to being Borel modulo a meager set; the two quotient Boolean algebras are canonically isomorphic. | Checked in `CategoryQuotients.lean`, with the canonical trace of classes and the Borel representatives |
| 149 / 151 | Nonzero classes of a countable basis are dense in the category quotient, proving sigma saturation and completeness. | Checked in `CategoryQuotients.lean`, with an actual countable dense family, antichain bound, and arbitrary supremum |
| 149 / 151 | Under full Choice the Vitali and Bernstein examples lack the Baire property. The Bernstein argument is placed after the perfect-set theorem to avoid circularity. | Pending |
| 149–150 / 151–152 | The local nonmeagerness locus D(S) is closed and S minus D(S) is meager; S union D(S) is a category envelope. | Checked in `CategoryEnvelopes.lean`, including the corrected local excess inclusion |
| 150–151 / 152–153 | Choose countably many envelopes between each cylinder image and its closure; every spill set is negligible; prove both measure and category versions. | Checked in `AnalyticEnvelopeTransfer.lean` and `AnalyticRegularity.lean` for both outer measure and category |
| 151–152 / 153–154 | Actual image-sensitive derivative of a countable tree, decreasing ordinal iteration, stabilization below omega one, and countability of all removed image pieces. | Checked in `AnalyticTreeDerivative.lean` and `AnalyticBinarySplit.lean`, with countable stabilization and the countable image case |
| 152 / 154 | A surviving tree supports an injective compact Cantor image; prove target closedness, perfectness, and the cardinal lower bound. | Checked in `AnalyticBinarySplit.lean`, `AnalyticCantorBranches.lean`, and `AnalyticPerfectSets.lean` |

## Exercise register

| Exercise | Printed / PDF | Full obligation, paraphrased | Status |
|---|---|---|---|
| 11.1 | 152 / 154 | Express countable union and countable intersection as explicit Suslin operations, with the empty-prefix value handled. | Compiled in `SuslinBasicExercises.lean`, including actual normalized schemes; the separation batch is frozen |
| 11.2 | 152 / 154 | A normalized Borel scheme with disjoint siblings has a Borel Suslin value; prove equality with the intersection of the unions at each finite level. | Compiled in `DisjointSuslinSchemes.lean`: exact level formula and canonical least-successor branch, with no Choice premise; the separation batch is frozen |
| 11.3 | 152 / 154 | A pairwise disjoint countable family of analytic sets has a pairwise disjoint countable family of Borel supersets. | Compiled in `DisjointAnalyticSupersets.lean`, with explicit CountableChoice and finite-initial-segment disjointification; the separation batch is frozen |
| 11.4 | 152 / 154 | For a null real set and a nonincreasing positive sequence tending to zero, construct a union cover by finite unions of open rational-endpoint intervals, with the nth measure strictly below its prescribed budget. | Checked in `BudgetedNullCovers.lean`, with an actual sequence of finite unions of open rational intervals and strict individual budgets |
| 11.5 | 152 / 154 | Every Baire-property set is between a G-delta subset and an F-sigma superset whose difference is meager. | Checked in `BaireApproximations.lean` using actual closed nowhere dense covers |
| 11.6 | 152 / 154 | Every Baire-property set has exactly one regular open representative modulo the meager ideal; regular means equal to the interior of its closure. | Checked in `BaireApproximations.lean` for the original carrier of any Polish space |
| 11.7 | 152 / 154 | The Vitali set constructed in Exercise 10.1 does not have the Baire property. Prove and use translation invariance and rational translates, with the source's full Choice boundary. | Checked in `VitaliCategory.lean` using translation invariance of meagerness and the actual rational translate family |
| 11.8 | 153 / 155 | Construct a null set of reals with meager complement, using explicit dense open covers of the rationals with arbitrarily small total measure. | Checked in `NullComeager.lean` using small dense open rational covers and their G-delta intersection |

## Historical and contextual narrative

The completed reader will include all attributions on printed p.153: Borel and
Lebesgue (1905); Suslin's discovery and 1917 analytic-set work; Luzin and
Sierpinski on projective sets; Addison's 1959 notation and its relation to
Kleene's 1955 hierarchy; Luzin's universal and separation results; Lebesgue's
1902 measure construction and the reference to Halmos; Baire's 1899 category
notions; Marczewski's envelope arguments; Kuratowski–Ulam; the three sources
of analytic regularity; and the earlier perfect-set results of Young,
Hausdorff, and Aleksandrov. The later ZF+DC measurability consistency statement
will remain an attributed pointer. **Status: Pending reader module.**

## Dependency-ordered implementation plan and ownership

1. **`PolishPreliminaries.lean` and `PolishProducts.lean`**: reuse the checked
   Baire parametrization, carry the Polish definition back to a complete
   metric on the actual carrier, prove closed subspace/product/base facts,
   and record the precise shrinking-scheme obligation.
2. **`BorelOperations.lean`, `BorelHierarchy.lean`, `UniversalBorel.lean`**:
   countable-operation families, recursion on positive ordinals, metric
   F-sigma approximation, rank bounds using Countable Choice, universal
   Baire sections and diagonal witnesses.
3. **`AnalyticSets.lean`, `AnalyticProjections.lean`, `SuslinOperation.lean`**:
   actual continuous images/projections, empty convention, closed
   representations, normalized schemes, and Exercises 11.1–11.2.
4. **`ProjectiveHierarchy.lean`, `AnalyticSeparation.lean`**: higher
   pointclasses/universality, separation, Suslin's theorem, Exercise 11.3.
5. **Category modules**: generic Polish category, Baire property/envelopes,
   section theorem, quotient comparison, regular-open representative and
   Exercises 11.5–11.7.
6. **Measure modules**: finite Euclidean products/rectangular measure,
   regular approximation, Fubini null sections, envelopes, quotient
   comparison, and Exercises 11.4/11.8. Reuse and extend, without changing,
   frozen Chapters 4 and 10 measure constructions.
7. **Analytic regularity/perfect-set modules**: common envelope argument,
   image-sensitive tree derivative, exact stabilization/compact image,
   Theorem 11.18 and its corollaries, then the deferred Bernstein examples.
8. **Historical notes and complete-reader audit**: verify every source row,
   all eight visible exercises and folded solutions, exact Lean coverage,
   source/import/axiom audit, and strict mathematical rendering.

All new Chapter 11 files and this local inventory are owned by
`chapter02_inventory`. Root owns central imports, manifests, cumulative
status and release artifacts. Each checked batch will be frozen separately;
later drafts are excluded from checkpoints until their own gates pass.
