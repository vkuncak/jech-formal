# Chapter 10 — Measurable Cardinals

## Source, scope and current status

The supplied Third Millennium Edition is the specification. Chapter 10 is
**printed pp.125–138, one-based PDF pages 127–140**. All fourteen pages have
been rendered and visually inspected against the text extraction. Chapter 11
starts at printed p.139 / PDF p.141. The chapter has **24 numbered definitions
or results, 15 numbered equations, and seven exercises**.

**Status: the numbered results, splitting and scale constructions, and listed exercises are checked.** This inventory records
the complete target, including the constructions and unnumbered claims.
Pending rows are obligations, not assumed theorems. Each completed batch
will receive a cumulative build and dependency audit before release.

All measures, ultrafilters, maps, partitions, trees, function classes and
quotient relations remain actual objects of the existing `SetTheory V`.
The Chapter 4 real and measure constructions, Chapter 7 filter/Boolean
interfaces and Chapter 8 stationary/normal-filter interfaces are reused.
There is no assertion that a measurable or stronger cardinal exists.
Choice and large-cardinal assumptions appear explicitly in the relevant
statements. Main-text prose is in Lean comments; exercise statements remain
visible and English solutions and Lean code remain folded by default.

## Section map

| Source section | Printed pages | PDF pages |
| --- | --- | --- |
| The Measure Problem | 125–127 | 127–129 |
| Measurable and Real-Valued Measurable Cardinals | 127–134 | 129–136 |
| Measurable Cardinals | 134 | 136 |
| Normal Measures | 134–136 | 136–138 |
| Strongly Compact and Supercompact Cardinals | 136–137 | 138–139 |
| Exercises | 137 | 139 |
| Historical Notes | 137–138 | 139–140 |

## Numbered definitions and results

| Item | Printed page | Full obligation | Status |
| --- | --- | --- | --- |
| Theorem 10.1 (Ulam) | 126,133 | From a nontrivial countably additive measure on S, obtain either a two-valued measure on S with an inaccessible cardinal at most its size, or an atomless measure on the continuum with a weakly inaccessible cardinal at most the continuum. Include the least-cardinal consequences. | Checked in `UlamDichotomy.lean`, with actual two-valued and atomless measure witnesses and the cardinal consequences |
| Lemma 10.2 | 127 | On the least cardinal carrying a nonprincipal countably complete ultrafilter, every such ultrafilter is kappa-complete; construct the smaller-carrier pushforward if completeness fails. | Checked in `LeastMeasurable.lean`: actual least-failure map, smaller nonempty-fibre partition, nonprincipal countably complete pushforward and minimality contradiction; no additional Choice |
| Definition 10.3 | 127 | Measurable means uncountable cardinal with a nonprincipal kappa-complete ultrafilter on itself. | Checked in `CardinalMeasures.lean`: actual nonprincipal kappa-complete ultrafilter witness; no existence assumption |
| Lemma 10.4 | 127–128 | Every measurable cardinal is regular and strong limit, hence inaccessible; retain the binary-coordinate argument. | Checked in `MeasurableInaccessible.lean`: actual binary-coordinate argument; uniformity and regularity are in `CardinalMeasures.lean`; explicit AC for strong-limit comparison |
| Lemma 10.5(i) | 128–129 | The null ideal of a measure on the least cardinal carrying a nontrivial countably additive measure is kappa-complete; use an actual normalized pushforward. | Checked in `LeastMeasure.lean`: actual first-containing-index graph and small nonempty-fibre partition from `SmallIdealCovers.lean`, positive restricted mass, exact normalized pushforward and minimality contradiction; no additional Choice |
| Lemma 10.5(ii) | 128–129 | A countably complete sigma-saturated ideal on the least carrier cardinal is kappa-complete; construct the induced ideal. | Checked in `LeastSaturatedIdeal.lean`, `IdealRestrictions.lean` and `IdealPushforwards.lean`: actual positive restriction, small null-fibre map, sigma-saturated smaller ideal and minimality contradiction; no additional Choice |
| Lemma 10.6 | 129 | A measure is kappa-additive when its null ideal is kappa-complete; prove the countable-positive-support and arbitrary-sum bridges. | Checked in `KappaAdditiveMeasures.lean`: actual finite-subsum supremum, countable positive support, zero-padded series, positive/null decomposition and exact ordinal-indexed addition; CountableChoice is explicit |
| Corollary 10.7 | 130 | A measure on the least measure-carrying cardinal is kappa-additive. | Checked in `KappaAdditiveMeasures.lean` using Lemma 10.5(i) and Lemma 10.6; CountableChoice is explicit |
| Definition 10.8 | 130 | An uncountable cardinal is real-valued measurable if it carries a nontrivial kappa-additive measure. | Checked in `RealValuedMeasurable.lean`: actual nontrivial kappa-additive measure witness; small-null, positive-full-size and regularity consequences proved |
| Lemma 10.9(i) | 130 | Construct from an atomless measure a null partition with at most continuum many parts and the induced nontrivial measure on its index cardinal. | Checked in `NullBranchPartitions.lean` and `UlamDichotomy.lean`, with the positive binary tree, exhaustive null partition, and induced measure |
| Lemma 10.9(ii) | 130 | A countably complete sigma-saturated ideal has a prime positive restriction, or induces such an ideal on a cardinal at most the continuum. | Checked in `UlamDichotomy.lean`, including the prime restriction and smaller-carrier induced ideal |
| Corollary 10.10 | 131 | A real-valued measurable cardinal is measurable or at most the continuum; include the more general complete sigma-saturated ideal version. | Checked in `UlamDichotomy.lean` for both real-valued measurable cardinals and complete sigma-saturated ideals |
| Definition 10.11 | 131 | Actual Ulam matrix on omega one, with pairwise disjoint columns and co-countable row unions. | Checked in `UlamMatrices.lean`: actual graph of row graphs, disjoint columns and the exact row-complement size bound; omega-one specialization has countable complements |
| Lemma 10.12 | 132 | Construct the Ulam matrix from an actual bounded family of countable enumerations. | Checked in `UlamMatrices.lean`: bounded actual Choice family of covering functions, exact entry formula (10.13), and both matrix properties |
| Lemma 10.13 | 132 | No nontrivial countably additive measure, and no countably complete sigma-saturated ideal, exists on omega one. | Checked in `UlamConsequences.lean`: countable completeness converted to omega-one completeness, complete saturated-ideal obstruction, and full nontrivial-measure conclusion |
| Lemma 10.14 | 132 | Generalize the matrix and obstruction to successor kappa=lambda-plus and a kappa-complete sigma-saturated ideal. | Checked in `UlamSaturation.lean`: actual countable positive-index families, small union bound, all-null row and small complement; includes finite predecessor boundary |
| Corollary 10.15 | 132 | Every real-valued measurable cardinal is weakly inaccessible. | Checked in `UlamConsequences.lean`: combines proved regularity with the successor obstruction to obtain full weak inaccessibility; AC is explicit |
| Lemma 10.16 | 133 | A cardinal admitting the specified strict eventual-domination scale is not real-valued measurable; include the actual matrix and positive-measure bounded set. | Checked in `ScaleMeasures.lean`, with least cutoffs, a half-mass intersection, and the eventual-domination contradiction |
| Corollary 10.17 | 133–134 | A measure on the continuum implies the continuum exceeds aleph one; construct the omega-one scale under CH. | Checked in `ContinuumScale.lean`, with the actual omega-one scale under CH and the measure obstruction |
| Lemma 10.18 | 134 | Every measurable cardinal is weakly compact; construct the cofinal branch of each kappa-tree from the transported measure. | Checked in CompleteUltrafilterUnions.lean, MeasuredTreeCones.lean, and MeasurableTreeProperty.lean: actual bijective transport, small initial levels, large successor cones, the maximal cofinal branch, and the established tree-property equivalence; AC explicit |
| Lemma 10.19 | 134 | Every member of a normal measure is stationary. | Checked in NormalMeasures.lean: dual-ideal regressive characterization, all final segments and clubs large, and an actual club-meeting point |
| Theorem 10.20 | 134–135 | Every nonprincipal kappa-complete ultrafilter on an uncountable cardinal admits a normal-measure pushforward; build the actual function quotient well-order and least unbounded class. | Checked in MeasureFunctionOrder.lean, MeasureFunctionWellFounded.lean, MeasureFunctionQuotient.lean, UnboundedMeasureFunctions.lean, and NormalMeasureConstruction.lean: actual function quotient well-order and constructed minimal graph, nonprincipal complete pushforward, and full normality; DC explicit at minimality |
| Lemma 10.21 | 135 | Every measurable cardinal is Mahlo; the regular cardinals form a normal-measure member, and the strong-limit club completes the argument. | Checked in NormalMeasureCofinality.lean and MeasurableMahlo.lean: actual cofinal graphs and normal fibres, singulars null, regular and inaccessible large sets, and full Mahloness; AC explicit |
| Theorem 10.22 | 136 | Every partition of finite subsets into fewer than kappa pieces is homogeneous by arity on some normal-measure member; conclude the Ramsey-cardinal property. | Checked in NormalPartitionTools.lean and NormalMeasureRamsey.lean: local colouring graphs, small colour fibre, diagonal gluing, full simultaneous finite-arity homogeneity, and the actual Ramsey-cardinal conclusion; AC explicit |
| Definition 10.23 | 136 | Strong compactness via extension of every kappa-complete filter on every set; prove the stated measurability consequence and fine-measure existence. | Checked in `StrongCompactness.lean`, deriving regularity and measurability and constructing the canonical cone filter and fine measures. The filter-extension converse is also checked |
| Definition 10.24 | 136 | Supercompactness via normal fine measures on every sufficiently large small-subset space. | Checked in `Supercompactness.lean`, with normal fine measures, the supremum pushforward showing measurability, and the implication to strong compactness |

## Equations and associated constructions

| Equation | Full obligation | Status |
| --- | --- | --- |
| (10.1) | Exact internal nontrivial probability-measure graph, empty/whole values, monotonicity, null singletons and disjoint countable additivity. Connect to the established Chapter 4 measure interface. | Checked in `TotalMeasures.lean` and `MeasureArithmetic.lean`: exact equivalence of all source clauses and finite real-valuedness |
| (10.2) | Translation invariance, the Lebesgue example on measurable unit-interval subsets, and the impossibility of an invariant extension to all subsets. | Checked in the frozen LebesgueTranslations, LocalTranslations, InvariantNullSets and TranslationObstruction development: actual restricted Lebesgue translations and the local translation-invariance obstruction; source interval boundaries are explicit |
| (10.3) | The measure-one family of a two-valued measure is a nonprincipal countably complete ultrafilter. | Checked in `TwoValuedMeasures.lean` and `MeasureNullIdeals.lean`: actual full-measure family, ultrafilterhood, countable completeness and nonprincipality |
| (10.4) | The indicator graph of a nonprincipal countably complete ultrafilter is a nontrivial two-valued measure; both constructions are inverse. | Checked in `TwoValuedMeasures.lean`: actual indicator graph, countable additivity and both inverse identities; nonprincipality explicit |
| (10.5) | The full-measure-inside-an-atom family is a nonprincipal countably complete ultrafilter on the original carrier. | Checked in `AtomUltrafilters.lean`: literal separated family, exact inclusion-pushforward identity, nonprincipality, countable completeness and actual two-valued measure on the original carrier |
| (10.6) | The smaller-carrier pushforward and its exact inverse-image membership equation, countable completeness and nonprincipality. | Checked in `CompleteFilterTransport.lean` and `LeastMeasurable.lean`: exact inverse-image family, both completeness transfers, first-failure map and nonprincipal smaller pushforward |
| (10.7) | The actual null ideal, containing every singleton and closed under countable unions. | Checked in `MeasureNullIdeals.lean`: actual null ideal, countable completeness, all singletons and nonprincipality |
| (10.8) | Disjoint positive sets form an at most countable family; exact source sigma-saturation predicate and its relation to quotient antichains. | Checked in `MeasureSaturation.lean` and `SaturatedQuotients.lean`, with the disjoint refinement and countable quotient antichain equivalence |
| (10.9) | Restriction to a positive set and normalization by its nonzero mass, followed by pushforward. | Checked in `MeasureRestrictions.lean`, `PositiveSeriesScaling.lean`, `MeasureNormalization.lean`, `MeasurePushforwards.lean` and `NormalizedPushforwards.lean`: actual graphs, exact reciprocal formula, full countable additivity, finite positive denominator and null-fibre equivalence |
| (10.10) | Arbitrary nonnegative indexed sums as suprema of finite subsums; at most countable positive support for finite sums. | `FiniteNonnegativeSums.lean` gives each finite subsum by evaluating the unique sum graph on the power set of the indices. `FiniteSumTransport.lean` and `IndexedSumTransport.lean` reindex through internal direct images. The series bridge and countable positive-support theorem remain checked. |
| (10.11) | Exact ordinal-indexed kappa-additivity and its equivalence with small null-union closure. | Checked in `KappaAdditiveMeasures.lean`, `CountableMeasureFamilies.lean`, `SmallDisjointMeasureFamilies.lean` and `DisjointIndexedFamilies.lean`: exact ordinal-indexed definition and equivalence with null-ideal completeness; CountableChoice only in the general completeness-to-additivity direction |
| (10.12)–(10.13) | Actual Ulam matrix entries and all row/column properties. | Checked in `UlamMatrices.lean`: exact selected covering functions, separated entry sets, disjoint columns and co-countable omega-one rows |
| (10.14) | The full successor-cardinal Ulam matrix with its exact smaller-complement bound. | Checked in `UlamMatrices.lean` and `UlamSaturation.lean`: full infinite-successor construction, exact complement size bound and ideal contradiction |
| (10.15) | The scale-value matrix, countable row partitions, selected finite row segments and the positive-measure intersection. | Checked in `ScaleMeasures.lean`, with the internal row graph, its exact prefix memberships, and the positive intersection |

## Unnumbered obligations

| Obligation | Status |
| --- | --- |
| Nonnegative and at-most-one measure values, finite additivity, monotonicity, continuity along increasing/decreasing sequences, restriction, normalization and pushforward. | Bounds, finite additivity and monotonicity checked in `MeasureArithmetic.lean`; total outer-measure bridge checked in `TotalMeasures.lean`; restriction, normalization and pushforward checked in the new transport modules; finite-prefix continuity and the increasing-union bound checked in `MeasureContinuity.lean` |
| No countable carrier supports a nontrivial measure; countable-completeness partition criterion for ultrafilters. | Checked in `TotalMeasures.lean` and `TwoValuedMeasures.lean`: countable-null theorem and countable union membership criterion; no additional Choice |
| Atoms and atomlessness; positive sets split into two positive disjoint pieces exactly in the atomless case. | Checked in `MeasureAtoms.lean`: exact definitions and both directions of the actual positive-splitting characterization |
| A measurable-cardinal measure is uniform; every small subset is null for a kappa-additive nontrivial measure; resulting regularity. | Checked in `CardinalMeasures.lean` and `RealValuedMeasurable.lean`: full small-null, positive-full-size and regularity results for kappa-additive nontrivial measures |
| The splitting-tree construction, positive levels, countable branch lengths, branch cardinal bound, exhaustive disjoint null fibres and the induced measure/ideal. | Checked in `NullBranchPartitions.lean` and `UlamDichotomy.lean`, including exclusion of coherent branches of length omega one |
| Extension of an atomless measure from a smaller carrier to the continuum. | Checked in `UlamDichotomy.lean`, with the exact intersection pushforward and the continuum-size transport |
| Exact binary halving tree, its Cantor-space measure, binary-expansion pushforward, agreement with Lebesgue measure on Borel and all Lebesgue measurable sets. | Checked in `FairCantorMeasure.lean`, `BinaryExpansionMeasure.lean`, `LebesgueExtension.lean`, and `WholeRealLebesgueExtension.lean`, with exact dyadic calibration and agreement on all Lebesgue measurable subsets of the real line |
| Actual quotient of natural kappa-valued functions modulo the measure, order invariance and well-foundedness, least unbounded function class and normalizing graph. | Checked in the function-order, well-foundedness, quotient, unbounded-function and normal-construction modules; the carrier and relation are actual internal sets, with DC explicit |
| Regressive-function characterization of normal measures, normal fine measures and their diagonal-intersection characterization. | Checked in NormalMeasures.lean, NormalMeasureConstruction.lean and FineMeasures.lean: both ordinary and generalized fine-measure diagonal/regressive formulations, with actual totalized graphs |
| Strongly compact implies measurable; fine-measure existence from strong compactness. The converse deferred to Part II is exposition only. | Checked in `StrongCompactness.lean`, including the converse stated here and deferred in the source to Part II |
| Historical attributions and explicit references to later consistency and large-cardinal developments. | Pending exposition |

## Exercises

| Exercise | Complete statement to be implemented | Status |
| --- | --- | --- |
| 10.1 (Vitali) | A maximal subset M of the unit interval whose distinct points have irrational difference is not Lebesgue measurable. Include existence of a maximal representative set, disjoint rational translates, and the unit-interval/three-unit-interval bounds. | Checked in the frozen VitaliRepresentatives, VitaliTranslations, VitaliCoverBounds and VitaliNonmeasurability development: actual maximal representatives, rational translates and the bounded-measure contradiction; explicit Choice boundaries |
| 10.2 | Prove directly that the measure induced by the null-branch partition in Lemma 10.9(i) is atomless; retain the positive-intersection branch argument. | Checked in `UlamDichotomy.lean` by following the positive intersections along the actual tree |
| 10.3 | Every atomless probability measure has a set of mass one half; more generally every subset has a subset of half its mass, including zero mass. | Checked in `AtomlessDivisibility.lean` by transfinite descent to each prescribed mass, including one half and zero |
| 10.4 | A two-valued measure is kappa-additive iff its measure-one ultrafilter is kappa-complete. | Checked in `TwoValuedAdditivity.lean`: exact full-measure/null-ideal duality and finite positive support prove both directions without additional Choice; actual indicator graph gives measurable implies real-valued measurable |
| 10.5 | A measure is normal iff the identity/diagonal function represents the least class unbounded above every constant modulo the measure. | Checked in DiagonalNormality.lean: both directions of the comparison statement and literal leastness of the actual diagonal quotient class; no additional Choice |
| 10.6 | For a finite-subset map with value zero or below the minimum, obtain one normal-measure member on which the map is constant separately at every finite arity. | Checked in RegressiveFiniteColorings.lean: the exact nonempty minimum equivalence, actual local regressive colour graphs, pressing down and simultaneous countable intersection; the empty-configuration boundary is explicit |
| 10.7 | A measurable cardinal carries a normal fine measure on its own small-subset space. | Checked in NormalFineMeasures.lean: the actual ordinal-point graph into P_kappa(kappa), its complete fine pushforward, and full generalized diagonal normality |

## Source qualifications and dependency decisions

1. **Nontrivial means null singletons.** A point ultrafilter gives a two-valued
   probability measure but not a nontrivial one in (10.1). The converse around
   (10.4) must include nonprincipality when its conclusion uses the chapter's
   word “measure.” General probability and nontrivial probability are kept
   distinct, and no singleton is evaluated outside the measure's actual domain.
2. **Finite real values are proved.** Chapter 4 uses extended nonnegative
   values. Probability and monotonicity force every value below one, proving
   that this interface is exactly real-valued in the present chapter.
3. **Atoms have positive mass.** The normalization in (10.9) is used only
   after proving its denominator positive. The empty carrier cannot carry
   a probability measure, and zero-mass restrictions are not normalized.
4. **Sigma-saturation has its exact source meaning.** Here it includes the
   null-singleton condition and countability of disjoint positive families.
   The disjoint-refinement argument in `SaturatedQuotients.lean` proves the
   corresponding quotient chain condition using countable ideal completeness.
5. **The halving display on printed p.131 contains a typo.** It prints the
   last factor as the mass of the zero child. The intended and consistent
   equation makes both child masses one half of the parent mass. The actual
   disjoint-union and mass equations use that correction explicitly.
6. **Ulam-matrix inequalities are distinctness conditions.** In (10.12)(i)
   and (10.14)(i), column disjointness is for distinct rows. The extracted
   text loses the slash in the printed not-equal symbols; the page images
   have been checked.
7. **Homogeneity for all finite subsets is by arity.** The color may depend
   on the finite size, as in Chapter 9. The zero-arity case is a singleton
   domain; no minimum of the empty set is presumed in Exercise 10.6.
8. **Normality ignores a possible zero input.** Regressive arguments first
   remove the zero singleton using nonprincipality. Equality modulo a measure
   compares actual functions; “least function” in 10.20/10.5 means its quotient
   class, not a selected global representative of every class.
9. **Tree carriers and branch witnesses are actual sets.** The proof of
   10.18 must first justify the tree-carrier size and transport completeness
   to it. Existence of a branch is proved, not included in the tree predicate.
10. **Strong compactness does not assume regularity by wording alone.**
    Definition 10.23 says uncountable cardinal. The measurability consequence
    must justify regularity or handle singularity explicitly before using
    the co-small filter or small-subset cone filter as kappa-complete.
11. **Later-theory statements stay separate.** Relative consistency claims and the later
    Part II theory remain source-based exposition. The fine-measure
    converse stated in this chapter has a direct filter pushforward proof.

## Implementation sequence

Build reusable measure arithmetic and exact probability bridges; complete
ultrafilter transport and measurable-cardinal consequences; construct null
ideals and arbitrary sums; prove least-cardinal and Ulam-matrix theorems;
implement the atomless splitting and scale constructions; build quotient
normalization and homogeneous-set arguments; finish fine measures and every
exercise. The reader may present the statements in source order while Lean
imports follow the proved dependency order.
