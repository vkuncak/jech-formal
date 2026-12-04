# Chapter 7 source inventory and completion boundary

**Source:** the supplied Third Millennium Edition, revised and expanded,
printed pp. 73–89, one-based PDF pages 78–94. The chapter contains
**16 numbered definitions/results, 28 numbered equations, and 33 exercises**.
The complete text has been inventoried; the filter section (pp.73–77)
and the exercise pages 86–87 have also been visually checked against
the supplied PDF. The Boolean-algebra section, its exercise hints,
and the historical page were visually reviewed during their implementation;
the final review checked the two inclusion cautions on pp.83–84 again.

**Current status: complete within the stated source and bibliographic boundaries.** All 16 numbered definitions/results, 28 equations, all 33 exercises, and the surrounding formal obligations are checked. The final additions include the arbitrary-language Lindenbaum construction with actual sentence and proof codes, the exact Borel sigma-ideal examples, and both inclusion counterexamples: the Stone range of the power-set algebra of omega is complete internally, but its singleton-image antichain loses maximality in the ambient power set and its inclusion fails to preserve a supremum. The counterexample uses explicit AC. Historical exposition is supplied with the metatheoretic and bibliographic boundaries stated below; these references are not claimed as new formal theorems.

An item marked pending is a remaining obligation, not an axiom or a
placeholder proof. Lean remains the primary textbook source. Default
visible narrative contains the statements and motivation; English
proofs and Lean code are folded in the generated reader.

## Source hierarchy

| Section | Printed pages |
| --- | --- |
| Filters and ultrafilters | 73–76 |
| Ultrafilters on omega | 76–77 |
| Kappa-complete filters and ideals | 77 |
| Boolean algebras | 78–79 |
| Ideals and filters on Boolean algebras | 80–81 |
| Complete Boolean algebras | 81–83 |
| Complete and regular subalgebras | 83–84 |
| Saturation | 84–85 |
| Distributivity | 85–86 |
| Exercises | 86–88 |
| Historical notes | 89 |

## Numbered results

| Item | Obligation | Status |
| --- | --- | --- |
| Definition 7.1 | Proper filters and ideals on an internal nonempty carrier; all closure and carrier clauses. | Checked |
| Lemma 7.2(i) | A nonempty intersection of filters on the same carrier is a filter. | Checked |
| Lemma 7.2(ii) | A nonempty inclusion-chain of filters has a filter as its union. | Checked with the explicit nonempty qualification |
| Lemma 7.2(iii) | A finitely consistent family generates a proper filter; include leastness and the intersection-of-all-extensions characterization. | Checked |
| Definition 7.3 | Ultrafilters decide all carrier subsets; prime ideals are dual. | Checked |
| Lemma 7.4 | Ultrafilter iff maximal proper filter. | Checked in both directions, without AC |
| Theorem 7.5 | Every proper filter has an ultrafilter extension. | Checked using explicit AC and the proved Zorn theorem |
| Theorem 7.6 | Exactly two-to-the-two-to-kappa uniform ultrafilters on every infinite cardinal kappa. | Checked in `UniformFilters.lean`, `UniformGenerators.lean`, `UniformUltrafilterCount.lean`: actual uniform-ultrafilter family and double-power-set bijection, including singular cardinals; explicit AC |
| Lemma 7.7 | An independent family of subsets of kappa of size two-to-kappa; use the explicit finite-pair construction and its carrier-size bridge. | Checked in `IndependentPatterns.lean` and `IndependentFamilies.lean`: exact finite-test carrier, actual pattern injections and family-size bijection; no additional Choice |
| Theorem 7.8 | CH implies existence of a Ramsey ultrafilter on omega. | Checked in `CHRamsey.lean` and five supporting modules: actual enumeration and transfinite tower, proper finite-error filter, exact Ramsey property and p-point consequence; AC and CH explicit |
| Definition 7.9 | A nontrivial Boolean algebra with actual set carrier, constants and operations satisfying every listed law. | Checked in `BooleanAlgebras.lean`, including actual internal operation graphs |
| Theorem 7.10 | Extend an ideal in a Boolean algebra to a prime ideal. | Checked in `BooleanUltrafilters.lean` using actual chain unions, maximality and explicit AC through Zorn |
| Theorem 7.11 | Stone representation by a field of subsets of the set of ultrafilters; actual injective homomorphism and image algebra. | Checked in `StoneRepresentation.lean`; actual point carrier, image family and internal isomorphism graph |
| Lemma 7.12 | A completion is unique up to the isomorphism fixing its embedded original algebra. | Checked in `BooleanDenseSubsets.lean` and `BooleanCompletionUniqueness.lean`: actual canonical graph, inverse, Boolean operation laws, extension and graph-level uniqueness; no additional Choice |
| Theorem 7.13 | Construct a completion from regular cuts, with all Boolean operations, completeness and density proved. | Checked in `BooleanCuts.lean`, `RegularCutAlgebra.lean` and `BooleanCompletion.lean`: actual carrier, every algebra law, arbitrary bounds and the principal-cut dense embedding; no additional Choice |
| Definition 7.14 | Antichains, partitions, and regular subalgebras with the source's nonzero conventions. | Checked in `BooleanAntichains.lean` and `RegularSubalgebras.lean`, including maximality iff supremum one, complete/dense inclusions are regular, actual open dense families below partitions, and maximal extension under explicit AC |
| Theorem 7.15 | The saturation cardinal of an infinite complete Boolean algebra is regular and uncountable. | Checked in `BooleanSaturationRegularity.lean`, with actual stable partitions, trace cardinal comparisons, cofinality-indexed refinement unions, and the distinct-successor-value construction for source Case II; uncountability uses the actual antichain from `CountableBooleanAntichains.lean`. AC is explicit |
| Lemma 7.16 | Equivalence of kappa-distributivity, dense intersections of kappa open dense sets, and common refinements of kappa partitions. | Checked through `BooleanDistributivityArrays.lean`: all three implications, actual graphs and labelled arrays, positive partitions, and explicit AC for the partition/branch selections |

## Displayed equations and constructions

| Equations | Obligation | Status |
| --- | --- | --- |
| (7.1)–(7.2) | All proper filter and ideal axioms; complementation exchanges them. | Checked |
| (7.3) | Complementary decision property and exclusion of both alternatives. | Checked |
| (7.4) | Every finite positive/negative intersection in an independent family has cardinality kappa, including empty lists. | Checked in `IndependentFamilies.lean`, including empty positive and negative families and actual full-size cells |
| (7.5) | Co-small requirements plus a binary sign assignment yield distinct uniform ultrafilter extensions. | Checked in `UniformGenerators.lean`, including exact binary-function fibres and distinct prescribed extensions |
| (7.6) | The eventual-cofinite-on-blocks filter is proper and all its ultrafilter extensions fail the p-point condition. | Checked in `NonPPointFilter.lean`, including the exact indexed formula, an actual partition of omega, and non-p-point existence |
| (7.7)–(7.8) | Countable and strict-cardinal family closure, duality, and equivalence to the source's internal sequence-indexed formulas. | Checked in `FilterCompleteness.lean` and `IndexedCompleteness.lean`: definitions, duality, and all four indexed equivalences; no additional Choice |
| (7.9) | Every Boolean-algebra axiom, with nontriviality. | Checked; derived identities are proved from the exact source axioms |
| (7.10) | Equivalent Boolean order criteria, partial order, meet and join. | Checked in `BooleanOrder.lean` |
| (7.11)–(7.12) | Subalgebra closure and all homomorphism equations; injectivity and isomorphism criteria. | Checked, including the corrected bijective-order converse, internal inverse and composition in `BooleanIsomorphisms.lean` |
| (7.13)–(7.14) | Boolean ideals and filters, properness, closure, duality. | Checked in `BooleanIdeals.lean`, with the original set-ideal/filter interfaces reused |
| (7.15)–(7.18) | Homomorphism kernels, symmetric-difference congruence, actual quotient operations, quotient homomorphism. | Checked through `BooleanIdealQuotients.lean`; actual P(S)/I specialization in `SetIdealQuotients.lean` |
| (7.19) | Prime ideals and maximality. | Checked in `BooleanUltrafilters.lean`; exact two-element quotient characterization in `BooleanPrimeQuotients.lean` |
| (7.20)–(7.21) | Actual ultrafilter carrier and representation family. | Checked in `StoneRepresentation.lean` |
| (7.22) | Arbitrary suprema/infima, including empty values and finite conventions. | Checked via universal properties, unique totalized notation, empty/singleton bounds and internal finite-family induction; the finite-list normal forms and their exact internal finite-sequence bridges are checked in `BooleanNormalForms.lean` and `BooleanNormalFormSequences.lean` |
| (7.23) | The canonical completion isomorphism as the supremum of old elements below each point. | Checked in `BooleanCompletionUniqueness.lean`, including the exact old-element comparison equivalence and reverse-transfer surjectivity |
| (7.24)–(7.25) | Downward cuts, regularity, regularization, and the principal-cut embedding. | Checked, including equivalence with the source regularity condition, the density formula for regularization, arbitrary intersections, and every principal-cut operation law |
| (7.26) | Complete homomorphisms preserve all suprema and infima. | Definition, actual sum/product equations and every-isomorphism-is-complete assertion checked in `BooleanIsomorphisms.lean`; complete embeddings and actual complete-subalgebra inclusion graphs checked in `CompleteSubalgebras.lean` |
| (7.27) | The least infinite saturation cardinal and its existence. | Checked in `BooleanSaturation.lean`: Hartogs existence, global ordinal leastness, uniqueness, inheritance and exact lower-cardinal antichain witnesses; the complete-algebra equivalence with the source's partition wording is checked in `BooleanPartitions.lean` |
| (7.28) | Full distributivity identity for internal indexed families and choice functions; include zero and empty-index cases. | Checked in `BooleanIndexedBounds.lean` through `SetBooleanDistributivity.lean`: exact array/row equivalence, unconditional reverse inequality, actual complete set-algebra example, empty indices give one and an empty row gives zero |

## Surrounding claims and examples

| Obligation | Status |
| --- | --- |
| Dual-family image formula and double-dual identity. | Checked |
| Trivial and principal filters; arbitrary completeness; every filter on a finite carrier is principal. | Checked |
| Finite-subset ideal and nonprincipal Fréchet filter. | Checked |
| Finite-subset tail filter, nonprincipality on an infinite ground set, and its singleton-cone generators. | Checked in `TailFilters.lean`, including Exercise 7.2 |
| Density-zero ideal on omega, using the actual limit condition. | Checked in `DensityCounts.lean`, `DensityZero.lean` and `DensityConvergence.lean`: actual finite bijections, proper ideal laws and exact internal real-metric limit equivalence |
| Principal ultrafilters are precisely point ultrafilters; finite carriers have only these. | Checked |
| Infinite carriers have nonprincipal ultrafilters under AC; an extension of the Fréchet filter is nonprincipal. | Checked |
| Double-power-set upper bound for the number of ultrafilters. | Checked in `UniformUltrafilterCount.lean`: actual separated ultrafilter family, carrier inclusion and the exact cardinality theorem |
| P-points, Ramsey ultrafilters, and Ramsey implies p-point. | Checked in `UltrafilterSelections.lean`; exact one-point partition selectors and explicit nonprincipality |
| Countable completeness equals aleph-one completeness. | Checked in `CompleteFilterExamples.lean` under explicit AC |
| Every countably complete filter on a countable carrier is principal. | Checked in `CompleteFilterExamples.lean`, without AC |
| Countable-subset sigma-ideal on an uncountable carrier. | Checked in `CompleteFilterExamples.lean` with explicit CountableChoice for countable unions |
| The less-than-kappa ideal on a sufficiently large carrier is kappa-complete for regular kappa, and is the least such ideal containing the singletons. | Checked in `CompleteFilterExamples.lean`, with precise cardinal hypotheses and explicit AC |
| Atomic and atomless algebras; atom order, relative algebras, fields of sets, and the source's examples. | Definitions and positive-splitting equivalence, distinct-atom incompatibility, actual atom family, singleton atoms of power-set algebras, and complete atomic representation checked in `BooleanAtoms.lean`/`FiniteAtomicAlgebras.lean`. Relative algebras, all inherited laws/order, complete/countable/cardinal-bounded closure and actual projection checked in `RelativeBooleanAlgebras.lean`. The arbitrary-language first-order provability/Lindenbaum example is checked through `FirstOrderSyntax.lean`, `FirstOrderSyntaxCodes.lean`, `FirstOrderCalculus.lean`, `ProvableEquivalence.lean`, `SingletonFirstOrderModel.lean` and `LindenbaumAlgebra.lean`: actual syntax/proof carriers, finite truth-table reduction, singleton-model soundness, exact provable-iff classes and every Boolean law; no internal Choice premise |
| Generated Boolean subalgebras; subalgebra size bounds; order/isomorphism criteria. | Actual generated intersection, minimality and monotonicity checked in `BooleanSubalgebras.lean`; corrected bijective-order criterion checked; finite-expression description and actual finite sequence bridge checked in `BooleanNormalForms.lean`/`BooleanNormalFormSequences.lean`, exact finite-generator bound in `FiniteBooleanGeneration.lean`; `InfiniteBooleanGeneration.lean` proves the general infinite-cardinal upper bound, exact infinite-generator equinumerosity and countable-generation consequence, with explicit AC for general cardinal comparisons |
| Trivial and principal Boolean ideals/filters, finite intersection property, least generated filters, intersection and nonempty-chain union. | Checked in `BooleanSums.lean`, `BooleanGeneratedFilters.lean` and `BooleanPrincipalFilters.lean` |
| Complete power-set algebras and complete algebras of sets; small sums and products in ideal quotients. | Checked in `BooleanSetCompleteness.lean`, `BooleanQuotientCompleteness.lean` and `SetQuotientCompleteness.lean`; supplied representative families need no AC, while arbitrary class-family completeness exposes AC |
| Completeness, complete subalgebras, regular subalgebras, dense subsets and completions; saturation and distributivity examples. | Completeness, complete/regular subalgebras, actual complete generation by intersection, dense subsets/completions, the universal two-sum law and full indexed distributivity checked. Least saturation, c.c.c. and its aleph-one form, complete-algebra partition equivalence, exact ideal/quotient antichain bridges, and full Theorem 7.15 checked. `BooleanDescendingChains.lean` proves the exact infinite-cardinal chain characterization through actual difference and tail-sum graphs, with no internal AC |
| Borel-null and Borel-meager Boolean sigma-ideals; completeness and the dual filter convention on p.82. | Checked in `BorelBooleanIdeals.lean` and `BooleanCompletenessTerminology.lean`: actual Borel restrictions, exact measure/category membership, Boolean sum closure, both completeness dualities, and the algebra/ideal/filter aleph-one bridges with explicit hypotheses |
| An abstractly complete subalgebra need not be an ambient-complete subalgebra (p.83). | Checked in `NonregularBooleanInclusions.lean`: actual Stone representation of the power set of omega, proved transport of abstract completeness, and a supremum whose ordinary ambient union omits an exhibited nonprincipal ultrafilter; explicit AC |
| An antichain maximal in a subalgebra need not remain maximal in the ambient algebra (p.84). | Checked by the same actual singleton-image family in `NonregularBooleanInclusions.lean`: maximality in the Stone range, a missing ambient point, and failure of ambient maximality |
| Historical attributions on p.89 and the stated independence/large-cardinal context. | Explained in `HistoricalNotes.lean`; historical and metatheoretic references are exposition. The cited Comfort–Hager sigma-complete strengthening of Exercise 7.32 is bibliographic, not an additional checked theorem |

## Exercises

| Exercise | Exact mathematical obligation | Status |
| --- | --- | --- |
| 7.1 | Restrict a filter to a member X by intersecting its family with the power set of X. | Checked in `FilterMaps.lean` |
| 7.2 | The finite-subset tail filter is generated by singleton cones. | Checked in `TailFilters.lean` |
| 7.3 | Membership of a binary union in an ultrafilter implies membership of one summand; prove the converse too. | Checked |
| 7.4 | The Fubini product of an ultrafilter with itself is an ultrafilter on the square. | Checked in `FilterMaps.lean`, including the stronger two-carrier Fubini product |
| 7.5 | The pushforward along any internal function is an ultrafilter. | Checked in `FilterMaps.lean`; no injection or surjection hypothesis |
| 7.6 | Every bounded real sequence has a unique ultrafilter limit, with the exact epsilon-neighborhood condition. | Checked in `UltrafilterLimits.lean`: exact epsilon condition, actual compactness argument and uniqueness |
| 7.7 | P-point iff every descending sequence of filter members has a filter pseudointersection. | Checked in `Pseudointersections.lean`, including the stronger arbitrary-sequence forward implication |
| 7.8 | A p-point on a countable linear order contains a set of order type omega or reverse omega. | Checked in `FinitePredecessorOrders.lean` and `PPointOrders.lean`: actual order isomorphisms in both alternatives; no additional Choice |
| 7.9 | Ramsey iff every function from omega to omega is constant or injective on a filter member. | Checked in `FunctionPartitions.lean` and `SelectiveUltrafilters.lean`; explicit nonprincipality and exact transversals |
| 7.10 | An ultrafilter invariant under pushforward by f contains the fixed-point set of f. | Checked in `NaturalOrdinalDynamics.lean`, `NaturalOrdinalOrbitParity.lean` and `InvariantUltrafilters.lean` using internal orbit graphs, least ordinal representatives, and parity on omega. |
| 7.11 | Mutual Rudin–Keisler reduction implies equivalence by a permutation. | Checked through `RudinKeislerEquivalence.lean`: actual permutation extension; `RudinKeislerOrder.lean` constructs the quotient carrier and all partial-order laws |
| 7.12 | A nonprincipal ultrafilter is minimal in the Rudin–Keisler order iff it is Ramsey. | Checked in `RudinKeislerMinimality.lean`: both implications with exact principal-image and large-injective alternatives; no additional Choice |
| 7.13 | Every kappa-complete ideal on a singular cardinal kappa is principal. | Checked in `SingularIdeals.lean`; the cofinal-cover proof needs no additional Choice |
| 7.14 | Lebesgue-null subsets of the reals form a proper sigma-ideal. | Checked in `NullIdeals.lean` for the actual Lebesgue measure; explicit CountableChoice |
| 7.15 | Meager subsets of the reals form a proper sigma-ideal. | Checked in `MeagerIdeals.lean` using actual nowhere-dense decompositions and explicit CountableChoice |
| 7.16 | The tail filter on the less-than-kappa subsets of A is kappa-complete for regular uncountable kappa and cardinality of A at least kappa. | Checked in `TailFilters.lean`, including the stronger regular-infinite-cardinal case |
| 7.17 | Symmetric difference and Boolean multiplication give a ring with zero and unit. | Checked in `BooleanRing.lean`: every commutative ring law and actual operation graphs, derived from finite Boolean identities without AC; visible statement and folded solution |
| 7.18 | Disjunctive normal form for the generated Boolean subalgebra. | Checked in `BooleanNormalForms.lean` and `BooleanNormalFormSequences.lean`: actual finite-family image carriers equal the generated algebra, with a proved two-way bridge to actual finite sequences of finite literal sequences; only finite choice, no internal AC |
| 7.19 | Normal form for adjoining one element to a subalgebra. | Checked in `BooleanAdjoining.lean`: exact internal image equals the generated algebra, all operation formulas and equality criterion; visible statement and folded solution |
| 7.20 | A Boolean algebra generated by k elements has at most two-to-the-two-to-k elements. | Checked in `FiniteBooleanGeneration.lean`: finiteness, actual generator-pattern injection of atoms, and exact internal binary-function-space bound including k=0; no internal AC |
| 7.21 | Finite Boolean algebras are atomic and isomorphic to the power set of their atoms. | Checked in `FiniteAtomicAlgebras.lean`, including exact internal binary-function-space cardinality two to n, visible statement and folded solution; no additional Choice |
| 7.22 | Any two countable atomless Boolean algebras are isomorphic. | Checked in `FiniteBooleanSplitting.lean`, `FiniteBooleanExtensions.lean`, `FinitePartialBooleanIsomorphisms.lean`, `BooleanBackAndForth.lean` and `CountableAtomlessAlgebras.lean`: actual finite atom splitting, injective one-generator extensions, least-index candidate graphs, internal omega-state sequence and the union isomorphism. No internal AC, countable Choice or dependent Choice; visible exercise statement and folded solution |
| 7.23 | A relative algebra is the quotient by the principal ideal below the complement. | Checked in `BooleanFirstIsomorphism.lean`: exact kernel, representative-free quotient-to-relative graph and its inverse; visible statement and folded solution; no additional Choice |
| 7.24 | An element outside a subalgebra is separated by two ultrafilters agreeing on that subalgebra. | Checked in `BooleanUltrafilterSeparation.lean`: actual proper obstruction ideal, lifted filter and two compatible ultrafilter extensions; exact equality of intersections with the subalgebra, with explicit AC |
| 7.25 | An infinite Boolean algebra has at least as many ultrafilters as elements. | Checked in `BooleanUltrafilterCount.lean`: actual selector graph on distinct ultrafilter pairs, generated separating subalgebra equals the whole carrier, and an actual injection into the internal ultrafilter set; explicit AC |
| 7.26 | Existence of every supremum implies completeness. | Checked in `BooleanCompleteness.lean`, including the source's actual lower-bound-family construction |
| 7.27 | Both infinitary distributive laws and both De Morgan laws. | Checked in `BooleanInfinitaryLaws.lean`: all four exact value equations, existence from each supplied bound, empty-family conventions, visible statement and folded solution |
| 7.28 | The relative-isomorphism Cantor–Bernstein theorem for sigma-complete Boolean algebras. | Checked in `BooleanCornerEmbeddings.lean`, `BooleanCornerIteration.lean`, `BooleanCornerPasting.lean` and `BooleanCantorBernstein.lean`: exact relative-range/order bridge, actual omega-iteration graph, countable orbit supremum, compatibility equation and explicit pasted isomorphism with verified inverse. Includes zero/unit splitting parts and requires no internal Choice; countable completeness of one algebra already suffices |
| 7.29 | Extend a homomorphism into a complete algebra after adjoining one generator. | Checked in `BooleanExtensionBounds.lean` and `BooleanOneGeneratorExtension.lean`: corrected supremum/infimum bounds, presentation independence, actual graph, all laws and graph extension; no internal AC |
| 7.30 | Sikorski extension to the entire Boolean algebra. | Checked in `BooleanSikorski.lean`: bounded partial-extension poset, actual chain unions, Zorn maximality and full-domain extension under explicit AC; visible statement and folded solution |
| 7.31 | A regular subalgebra inclusion extends uniquely to a complete embedding of completions. | Checked in `RegularBooleanEmbeddings.lean` and `BooleanCompletionExtensions.lean`: partition preservation gives preservation of every existing bound, Sikorski constructs the internal extension between arbitrary supplied completions, density proves injectivity, and the old-lower-family formula proves graph-level uniqueness; explicit AC |
| 7.32 | An infinite complete Boolean algebra has cardinality unchanged by countable exponentiation. | Checked in `BooleanPartitionProducts.lean`, `RelativeBooleanAtoms.lean`, `CardinalityStableBooleanParts.lean`, `BooleanAtomicDecomposition.lean` and `BooleanCountablePowers.lean`: actual partition-coordinate bijections, least-cardinality stable parts, homogeneous countable products, atomic/atomless decomposition with every finite-factor case, an actual sequence-space bijection and the exact cardinal exponent equation; explicit AC |
| 7.33 | Kappa-completeness together with kappa-saturation implies completeness. | Checked in `BooleanSmallAntichains.lean` using the antichain chain condition and explicit AC for cardinal comparison and the actual relatively maximal antichain; the countably complete c.c.c. instance is included |

## Source qualifications to preserve

- Exercise 7.9 is stated for nonprincipal ultrafilters in the formalization.
  The source defines Ramsey ultrafilters to be nonprincipal, but a point
  ultrafilter also satisfies the function condition on its singleton.
  Exact one-point transversals are obtained by completing the partial
  transversal with canonical least natural points.

- The union of an empty chain of filters is not a filter. Lemma 7.2(ii)
  is stated for nonempty chains, as needed by the proved Zorn interface.
- The construction in Theorem 7.8 is decreasing only modulo finite sets
  at limit stages. A filter defined by ordinary containment of a stage
  needs additional justification. The checked implementation uses almost
  containment, proves the resulting family is a proper cofinite-containing
  filter, and takes an ultrafilter extension. Every function requirement is
  retained in the extension, proving the exact Ramsey property.
- Rudin–Keisler reduction is a preorder on actual ultrafilters; the
  partial order is on equivalence classes under permutation equivalence.
- An order isomorphism of Boolean algebras is bijective. An injective
  order-reflecting map alone need not preserve Boolean operations or the
  distinguished endpoints. The source wording must be read with the
  missing surjectivity/operation hypotheses made explicit.
- Printed pp.78–83 and p.88 have been visually checked during the
  Boolean implementation. The quotient operations are constructed
  without a simultaneous representative choice. The arbitrary small
  class-family completeness theorem states its AC use explicitly;
  the representative-family sum and product formulas do not use it.
- Visual review of printed p.88 / PDF p.93 confirms that the upper
  bound in the hint to Exercise 7.29 is printed with a summation glyph.
  The extension requires the infimum of all h(b) with u below b:
  the chosen image of u must lie below every such h(b). The checked
  statement uses that infimum and explicitly records the correction.
- In the regular-cut construction on printed p.83, every quantified
  p and q lies in the positive carrier. The assertion that every cut
  contains a principal positive cut requires the cut to be nonempty;
  the empty cut is still retained as the completion's zero element.
- Printed p.84 defines saturation using the absence of a partition of
  exactly the given cardinality. `BooleanPartitions.lean` proves its
  equivalence with the antichain chain condition for complete algebras,
  by an actual cardinality-preserving replacement of one antichain
  member. For arbitrary incomplete algebras the two predicates remain
  distinct; Exercise 7.33 uses the antichain condition so that the
  completeness being proved is not assumed by the definition. Ideal
  saturation in `SetIdealSaturation.lean` uses positive subsets with
  pairwise intersections in the ideal, and its quotient equivalences
  state the AC needed to select representatives. Theorem 7.15 now has
  a checked regularity proof and an actual countable-antichain proof
  of uncountability. Its Case II selects parents at successor positions
  in the increasing enumeration of the actual relative-cardinal value
  set; distinctness is automatic and the preceding values are cofinal.
  This realizes the source's distinct-parent requirement without
  claiming to reproduce its separate avoidance recursion literally.
- Nontriviality, positive elements of cuts and antichains, empty-family
  suprema/infima, and set-sized predecessor or indexing families are
  explicit; none may be supplied by an additional axiom.

- The p.79 Lindenbaum example uses an explicit pure classical first-order Hilbert calculus for arbitrary internal symbol/arity graphs. The actual sentence codes and finite proof trees are bounded internal sets, propositional schemes have a proved finite truth-table test, and nontriviality follows from an actual singleton set model. No completeness theorem for first-order logic is claimed or used.
- The historical references to the relative strength of the Prime Ideal Theorem, non-provability of p-point existence in ZFC, and the Comfort–Hager sigma-complete strengthening are retained as source attributions. They are not extra internal axioms or newly formalized metatheoretic theorems.
- The two cautions about inclusions are formal existence claims, not merely
  expository caveats. Their checked shared example uses explicit AC to obtain
  a nonprincipal ultrafilter; no free ultrafilter is introduced as an axiom.
