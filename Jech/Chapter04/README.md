# Chapter 4 — Real Numbers

## Source, boundaries, and verification

The supplied edition contains this chapter on printed **pp. 37–45**,
one-based PDF **pp. 45–53**. The PDF omits the blank printed page 36:
the preceding PDF page is printed page 35, and the next chapter begins
on printed page 47 / PDF page 54. All nine Chapter 4 pages were rendered
and visually inspected, in addition to extracting their text. Negation
strokes, strict/non-strict inclusion, restrictions of sequences, the
Cantor-set series, and the product in equation (4.10) were checked against
the page images.

The chapter contains numbered items **4.1–4.12** (six theorems, one lemma,
one corollary, and four definitions), equations **(4.1)–(4.10)**,
**20 exercises**, and substantial
unnumbered mathematical content. More precisely, the result items are
Theorems 4.1, 4.3–4.6, 4.8, Lemma 4.11, and Corollary 4.7; the definitions
are 4.2, 4.9, 4.10, and 4.12. Pending means an obligation, not an assumed
axiom or a checked theorem.

The Lean files remain the primary textbook source. Visible narrative and
exercise statements must make sense with metadata and formal proofs
closed. Natural-language proofs and solutions are separately folded.

## Completed mathematical scope

All numbered definitions and results **4.1–4.12**, equations **(4.1)–(4.10)**,
and Exercises **4.1–4.20** are checked, including every subpart. The actual
arithmetic carriers, complete ordered-field uniqueness, topology, category,
continuum arithmetic, perfect sets, condensation, trees, and countable order
types are included. The genuine continued-fraction construction gives both
unit-interval and whole-irrational-line homeomorphisms. All six listed Polish
examples and the Hilbert-cube G_delta embedding, including empty spaces,
are proved with actual internal maps and complete compatible metrics.

**Chapter 4 is complete within the stated semantic and axiom boundary.**
Under explicit CountableChoice, the actual Caratheodory construction gives
complete countably additive Lebesgue measure, Borel inclusion, and exact
bounded-interval lengths. The fair binary outer measure gives an actual
complete Cantor probability, with all Borel sets and exact cylinder weights.
The unary decoder gives an actual complete Baire probability extending its
Borel restriction. Equation (4.10) is proved using an internal finite factor
graph, including the empty cylinder of mass one. The natural-number
geometric distribution is also an actual measure on the whole power set.
No minimal-completion equality or uniqueness assertion is claimed.
The exact ledger is `book/progress.json`.

## Source hierarchy

| Heading | Printed pages | PDF pages |
| --- | --- | --- |
| Opening characterization of the reals; Cantor's theorem | 37 | 45 |
| The Cardinality of the Continuum | 37–38 | 45–46 |
| The Ordering of R | 38–39 | 46–47 |
| Suslin's Problem | 39 | 47 |
| The Topology of the Real Line | 40–41 | 48–49 |
| Borel Sets | 41–42 | 49–50 |
| Lebesgue Measure | 42 | 50 |
| The Baire Space | 42–44 | 50–52 |
| Polish Spaces | 44 | 52 |
| Exercises | 44–45 | 52–53 |
| Historical Notes | 45 | 53 |

## Numbered definitions and results

| Item | Page / PDF | Exact obligation and important hypotheses | Status |
| --- | --- | --- | --- |
| Theorem 4.1, Cantor | 37 / 45 | The internal real carrier is uncountable. Preserve the source's nested-interval/least-enumeration-index construction, or explicitly document a different proved dependency. A presumed enumeration of all reals must yield a real outside its range. | Checked in `Continuum.lean`: `real_diagonal`, `real_uncountable`; documented factoring of the nested-interval proof through the independently proved Baire construction |
| Definition 4.2 | 38 / 46 | A strict linear order is dense if every ordered pair of distinct points has a point strictly between them. A subset D is order-dense in the carrier if every such interval contains a point of D. Include the carrier-inclusion premise. | Checked in `DenseOrders.lean`: dense order, dense subset, endpoints, and completeness predicates |
| Theorem 4.3(i), Cantor | 38 / 46 | Any two countable, dense, endpoint-free strict linear orders are isomorphic. Use a set-coded back-and-forth map built from finite partial order isomorphisms and least available enumeration indices. | Checked in `BackAndForth.lean`: finite interpolation, least-index extensions, actual omega recursion and union, `countable_dense_orders_isomorphic` |
| Theorem 4.3(ii), Cantor | 38 / 46 | The real order is uniquely characterized among complete, endpoint-free linear orders with a countable dense subset order-isomorphic to Q. More generally extend an isomorphism between dense subsets of two complete dense endpoint-free orders uniquely to their completions. The endpoint-free requirement is used in the printed proof but omitted in the abbreviated printed statement; see corrections below. | Checked in `DedekindCompletion.lean`: `dense_isomorphism_extension_unique`, exact `completionExtension_supremum_formula`, `real_order_characterization_over_rationals` |
| Theorem 4.4 | 39 / 47 | Every nonempty dense endpoint-free linear order has a complete endpoint-free dense extension. Construct actual Dedekind cuts (A,B), order them by lower-set inclusion, prove suprema, and prove the principal-cut embedding is an order isomorphism onto a dense subset. For literal P⊆C, additionally transport the cut carrier to an extension containing the original points; an embedding alone must be labelled as that version. | Checked in `DedekindCompletion.lean`: lower-cut and source-pair constructions, `dedekind_completion_embedding`, and separate literal-extension `dedekind_completion` |
| Theorem 4.5 | 40 / 48 | Every nonempty perfect subset of R has cardinality continuum. Build a binary tree of nested disjoint closed intervals meeting the perfect set, with diameters tending to zero, and map an infinite binary sequence to its unique intersection point. Prove injectivity and the reverse cardinal bound. | Checked in `PerfectMetricCantor.lean` and `RealPerfectCardinals.lean`: actual coded binary tree, unique branch limits, local injection, exact real closed-ball/interval bridge, and continuum comparison |
| Theorem 4.6, Cantor–Bendixson | 40–41 / 48–49 | Every uncountable closed F⊆R is the union of a nonempty perfect P and an at most countable S. Carry out the transfinite derived-set sequence, prove stabilization, and assign distinct rational-interval indices to removed isolated points. P may be empty in the strengthened arbitrary-closed-set version, but not under the stated uncountability premise. | Checked in `DescendingSets.lean`, `CantorBendixson.lean`, and `RealPerfectSets.lean`: full derivative iteration, least stabilization rank, uniform removed-point injection, canonical nonempty real perfect kernel |
| Corollary 4.7 | 40 / 48 | Every closed subset of R is either at most countable or equinumerous with the continuum. Derive from 4.5–4.6 and the ambient real upper bound. | Checked in `RealPerfectCardinals.lean`: `real_closed_countable_or_continuum`, using the canonical perfect kernel and Theorem 4.5 |
| Theorem 4.8, Baire Category | 41 / 49 | The intersection of an internal omega-indexed sequence of dense open subsets of R is dense. For an arbitrary nonempty open interval, recursively choose the least rational closed subinterval contained in the preceding interval and the next dense open set; prove its limit point belongs to every required set. | Checked in `ClosedIntervals.lean` and `BaireCategory.lean`: least rational-interval selections, actual omega recursion, nested point, `real_baire_category` |
| Definition 4.9 and equation (4.2) | 41 / 49 | An algebra of subsets of a fixed carrier S contains S and is closed under binary union and relative complement. A sigma-algebra is additionally closed under unions of internal omega-indexed sequences of its members. Prove the stated intersection closure consequences. | Checked in `Borel.lean`: `IsSetAlgebra`, `IsSigmaAlgebra`, finite/omega/at-most-countable closure laws |
| Definition 4.10 | 41 / 49 | The Borel sets form the least sigma-algebra of subsets of R containing all open sets. Construct it as a bounded intersection of all such sigma-algebras and prove its universal property. | Checked in `Borel.lean` and `RealBorel.lean`: generated internal sigma-algebra, Borel universal property, concrete real instance |
| Lemma 4.11 | 43 / 51 | For closed F in Baire space, F is nonempty perfect exactly when its associated tree T_F is a nonempty perfect tree. Perfectness of a tree means every node has two incomparable extending nodes in the tree. | Checked in `SequentialTrees.lean`: `perfect_closedTree_iff` and perfect-tree fixed-point equivalence |
| Definition 4.12 | 44 / 52 | A Polish space is a topological space homeomorphic to a separable complete metric space. Distinguish the topological property from a particular chosen complete metric, and represent all carriers, topologies, functions, and metrics internally. | Checked in `MetricSpaces.lean`; all six examples in `PolishExamples.lean`, with separate actual metric and closed-subspace constructions |

## Numbered equations

| Equation | Page / PDF | Required content | Status |
| --- | --- | --- | --- |
| (4.1) | 37 / 45 | The real carrier is equinumerous with P(omega), equivalently the binary function space on omega. Prove both injections: rational lower cuts give the upper bound; ternary Cantor coding gives the lower bound. Apply Cantor–Bernstein. | Checked in `TernaryCoding.lean` and `Continuum.lean`: actual outer-third recursion, union-of-left-cuts real, binary injection, lower-cut upper bound, and `real_equinumerous_power_omega` |
| (4.2)(i)–(iii) | 41 / 49 | Exact algebra-of-sets laws: whole carrier, binary unions, and complements relative to that carrier. | Checked in `Borel.lean`: exact carrier, binary-union, relative-complement laws and generated-family construction |
| (4.3) | 42 / 50 | For a finite natural sequence s, O(s) is the set of infinite natural sequences extending its graph. Prove the equivalent coordinate-agreement description and the clopen basis laws. | Checked in `BaireSpace.lean`: exact cylinder membership, coordinate agreement, countable clopen basis |
| (4.4) | 43 / 51 | A sequential tree is an internal subset of finite natural sequences closed under finite initial restrictions. A restriction beyond a node's length is the node itself; bounded-length and arbitrary-natural formulations must agree. | Checked in `SequentialTrees.lean`: exact sequential-tree predicate and equivalence with arbitrary-natural restrictions |
| (4.5) | 43 / 51 | [T] is the set of all infinite natural sequences whose every finite restriction belongs to T. Prove it is a closed Baire-space subset. | Checked in `SequentialTrees.lean`: internal path carrier and closedness |
| (4.6) | 43 / 51 | T_F is the set of finite natural sequences extending to a member of F. Prove it is a tree and, for closed F, [T_F]=F. | Checked in `SequentialTrees.lean`: closed-tree construction, tree laws, and inverse path identity |
| (4.7) | 43 / 51 | T' consists of nodes with two incomparable extensions in T. Prove it is a subtree and T is perfect iff it is nonempty and T=T'. Prove [T]∖[T'] is at most countable using the least failed initial segment. | Checked in `SequentialTrees.lean`: splitting derivative, fixed-tree perfectness, and least-exit-node injection of removed paths |
| (4.8) | 43 / 51 | Define the tree derivative iteration by T_0=T, T_(alpha+1)=T_alpha', and nonzero-limit intersections. Prove decreasingness and stabilization at a countable ordinal. | Checked in `TreeDerivatives.lean`: exact successor/limit recurrence, decreasing stages, countable stabilization, and least splitting rank |
| (4.9) | 44 / 52 | At a stabilizing theta, [T]∖[T_theta] is the union over alpha<theta of [T_alpha]∖[T_alpha']. Prove path sets commute with nonempty relevant intersections and prove the removed set at most countable with uniform witnesses. | Checked in `TreeDerivatives.lean`: path intersections, exact removed-path union, and one uniform least-node injection for all discarded paths |
| (4.10) | 44 / 52 | The Baire-space product probability measure assigns a basic cylinder of positive finite length n the value product_(k<n) 2^(-(s(k)+1)). Preserve both the finite product and the +1 inside each exponent. The empty cylinder has mass one in the natural extension. | Checked in `BaireProductFormula.lean`: actual complete Baire probability, internal finite factor graph, exact +1 exponent, and empty cylinder of mass one |

## Unnumbered mathematical obligations

### Arithmetic carriers and the real construction

The chapter assumes integers and rationals as familiar objects, and explicitly
constructs the real order by Dedekind completion of the rationals. The project
requires actual carriers in V and proved representation bridges, not a new
primitive real universe.

| Obligation | Source location | Status / dependency |
| --- | --- | --- |
| Construct the internal integer carrier from signed natural numerals; prove exact coding, decoding, and injection laws. | Prerequisite for Q and integer polynomials; pp. 37–38, 44 | Checked in `Integers.lean`: `integerSet`, `integerCode`, `mem_integerSet`, and both code/value identities |
| Define internal integer arithmetic/order graphs and prove their correspondence to the bundled core Int operations; establish required ring/order laws and countability. | Same prerequisite | Checked in `Integers.lean`: unary/binary graph bridges, ring identities, `integer_linearOrder`, ordered arithmetic, `integer_countable` |
| Construct the rational carrier as reduced integer-numerator/positive-natural-denominator pairs; prove exact coding and decoding with core Rat. | Q in pp. 37–39 | Checked in `Rationals.lean`: bounded `rationalSet`, `rationalCode`, `mem_rationalSet`, and both code/value identities |
| Supply rational zero, one, addition, multiplication, negation, inverse, and order with closure and graph witnesses; prove the ordered-field laws needed later. | Opening ordered-field characterization, pp. 37–38 | Checked: `rational_orderedField`, unary/binary graph bridges, derived subtraction/division laws |
| Prove Q countable, densely linearly ordered, and without endpoints; establish its natural/integer embeddings and Archimedean bounds required for real analysis. | pp. 37–39 | Checked: `rational_countable`, `rational_linearOrder`, `rational_between`, `rational_below`, `rational_above`, both injection graphs and order/arithmetic bridges, `rational_archimedean`, `rational_small_reciprocal` |
| Define R by actual rational Dedekind cuts; prove that its order is complete, dense, endpoint-free, and contains a dense copy of Q. | pp. 38–39 | Checked in `DedekindCompletion.lean`: `realSet`, `RealLT`, completeness/density/endpoints and rational image |
| Define and verify the real ordered-field operations, including well-defined cut arithmetic and rational-operation preservation. | Opening p. 37, characterization p. 38 | Checked in `Reals.lean` and `RealMultiplication.lean`: exact cut operations, internal graphs, `real_orderedField`, `real_completeOrderedField`, rational preservation, and Archimedean bounds |
| Prove uniqueness of the complete ordered field up to ordered-field isomorphism. | Opening p. 37 | Checked in `OrderedFieldUniqueness.lean`: canonical rational embedding, Archimedean/density consequences, and `complete_orderedField_unique` |
| Every real is the supremum of its strict rational lower cut. | p. 37 | Checked in `DenseOrders.lean` and `DedekindCompletion.lean`: dense-lower-section supremum and rational-cut correspondence |
| Define the actual Cantor set by ternary digits 0 or 2, prove uniqueness of the digit sequence in this restricted coding, and connect the series to the middle-thirds construction. | p. 37 | Checked in `TernaryCoding.lean`, `TernaryGeometry.lean`, and `TernaryTopology.lean`: exact intervals/partial sums, convergence, unique intersection, and homeomorphism |
| Cantor set is equinumerous with the binary sequence space and has continuum cardinality. | p. 37 | Checked: `ternaryCantorSet_equinumerous_reals`, with separate verified compactness, closedness, and perfectness |
| The continuum is strictly larger than omega. | p. 37 | Checked in `Continuum.lean`: `omega_cardinalLT_reals` |
| State CH as continuum equinumerous with the first uncountable cardinal; connect the source's subset-size formulation under the needed well-orderability/Choice premise. | p. 37 | Checked in `ContinuumHypothesis.lean`; converse subset formulation has explicit real well-orderability premise; no CH truth claim |
| Natural sequence space, real sequence space, and complex numbers all have continuum cardinality; realize complex numbers as an actual real-pair carrier with the stated size. | p. 38 | Checked in `Continuum.lean` and `ContinuumCardinals.lean`, including actual `complexSet` real-pair carrier |
| The transcendental reals have continuum cardinality. | p. 38; Exercise 4.5 | Checked in `AlgebraicReals.lean`: actual algebraic carrier/countability and Exercise 4.5(ii) |

### Dense orders, completions, and the countable chain condition

| Obligation | Source location | Status / dependency |
| --- | --- | --- |
| Define upper bounds, least upper bounds, and completeness for an internal strict linear order; bounded means bounded above for the supremum property. | p. 38 | Checked in `DenseOrders.lean` using the Chapter 2 bounded-order predicates |
| Define endpoint-free orders and the relation between “no endpoints” and existence of points above/below each point. | p. 38 | Checked in `DenseOrders.lean`: `HasNoEndpoints`, `noEndpoints_iff` |
| Dense-suborder isomorphisms extend uniquely between complete dense endpoint-free orders by the displayed supremum formula. | proof of 4.3(ii), p. 38 | Checked in `DedekindCompletion.lean`: unique internal extension and exact source supremum formula |
| A source cut is a pair of disjoint nonempty subsets whose union is P, whose lower members precede all upper members, and whose lower part has no greatest member. | proof of 4.4, p. 39 | Checked in `DedekindCompletion.lean`: exact source-pair equivalence and internal pair carrier |
| Cuts form an internal bounded set; lower-set inclusion linearly orders them; unions of lower parts and intersections of upper parts produce bounded nonempty suprema. | proof of 4.4, p. 39 | Checked in `DedekindCompletion.lean`: Separation carrier, explicit union supremum, upper-part intersection formula |
| Principal cuts use A_p={x:x<p} and B_p={x:p≤x}; prove the dense internal order embedding and, separately, the literal-extension transport if that formulation is exported. | proof of 4.4, p. 39 | Checked in `DedekindCompletion.lean`: internal embedding, dense image, and Russell-tag literal-extension transport |
| Every pairwise disjoint family of nonempty open real intervals is at most countable, by least rational indices. Generalize to any order with a countable dense subset. | p. 39 | Checked in `OrderTopology.lean`: `disjoint_family_meeting_countable`, `orderDense_countableChainCondition`, `real_countableChainCondition` |
| Define the countable chain condition for dense orders using pairwise disjoint nonempty intervals. | p. 39 | Checked in `OrderTopology.lean`: internal interval-family formulation |
| State Suslin's problem precisely; preserve the source's independence discussion as context, not a theorem derived from the ambient universe tower. | p. 39 | Checked formulation and source-based expository boundary in `OrderTopology.lean`; no independence theorem claimed |

### Real topology and category

| Obligation | Source location | Status / dependency |
| --- | --- | --- |
| Define the real metric d(a,b)=abs(a−b), prove metric laws, and prove its topology equals the order topology. | p. 40 | Checked in `RealMetric.lean`: absolute difference, metric laws, ball/interval equality, and `realMetric_topology` |
| Define metric separability, Cauchy sequences, and completeness; prove the real metric is separable and complete. | p. 40 | Checked in `MetricSpaces.lean` and `RealMetric.lean`: internal definitions, eventual-lower-bound Cauchy limit, completeness, and separability |
| Every open real set is a union of open intervals, and of rational-endpoint intervals; the rational intervals form a countable basis. | p. 40 | Checked in `OrderTopology.lean`: actual interval topology, rational-endpoint basis, exact basis generation, `real_secondCountable` |
| The families of open and closed real sets both have continuum cardinality. | p. 40; Exercise 4.6 | Checked in `TopologicalCardinals.lean`: countable-basis coding, singleton-complement lower bound, and complementation bijection |
| Every nonempty open interval and every nonempty open subset of R has continuum cardinality. | p. 40 | Checked in `RealPerfectCardinals.lean`: `real_open_equinumerous` and `real_interval_equinumerous` |
| Define limit points, isolated points, closure, interior, and nonempty perfect sets. Prove the derived set is closed and is contained in a closed original set. | pp. 40–41 | Checked in `Topology.lean` and `CantorBendixson.lean`: actual derived sets, T1 closedness, monotonicity, and exact nonempty perfectness |
| The transfinite derivative of a closed set is decreasing, is closed at every stage, stabilizes, and has countable stabilization rank in this second-countable setting. | pp. 40–41 | Checked in `CantorBendixson.lean`: zero/successor/limit stages, antitonicity, closedness, fixed tails, and least countable index |
| Assign isolated points removed at any stage distinct least rational-basis indices; derive countability without a generic countable union of unchosen enumerations. | p. 41 | Checked: `cantorBendixsonIsolationCode_isInjection`, global removed-set countability, and actual real specialization |
| Define nowhere dense and first category; deduce that R is not a countable union of nowhere dense sets from 4.8. | p. 41 | Checked in `BaireCategory.lean`: exact internal sequence witnesses, dense open complements of closures, and `real_not_firstCategory` |
| Extend the binary-tree proof to a closed Cantor copy in a perfect separable complete metric space. | p. 40; Exercise 4.19 | Checked in `PerfectMetricCantor.lean`: local closed Cantor copy, actual homeomorphism, and full Polish transport |

### Borel sets and measure

| Obligation | Source location | Status / dependency |
| --- | --- | --- |
| An algebra is closed under finite intersections and contains empty; a sigma-algebra is closed under countable intersections. | p. 41 | Checked in `Borel.lean`: empty, finite-intersection, countable-intersection, and at-most-countable family laws |
| Any family of subsets has a least generated algebra and a least generated sigma-algebra; construct both as bounded intersections and prove minimality. | p. 41 | Checked in `Borel.lean`: bounded intersections and both universal properties |
| Define G_delta sets as countable intersections of open sets and F_sigma sets as countable unions of closed sets; prove they are Borel and establish complement duality. | p. 42 | Checked in `Borel.lean`: internal omega-graph witnesses, Borelness and full complement duality |
| Record the source's explicit deferral of the omega-one Borel hierarchy to Chapter 11 and its weak-Choice warning. | p. 42 | Included in `Borel.lean` and `RealBorel.lean` as a forward dependency, without counting a hierarchy theorem |
| Lebesgue measurable sets form a sigma-algebra containing open intervals; interval measure is its length; conclude Borel sets are measurable. | p. 42 | Checked in `Caratheodory.lean`, `LebesgueIntervals.lean`, and `LebesgueMeasure.lean`: actual complete measure graph, Borel inclusion, and every bounded-interval endpoint convention under explicit CountableChoice |
| Distinguish countable-Choice dependencies of measure results from least-index constructions that avoid them. | p. 42 | Checked: near-optimal-cover selection consumes `CountableChoice` explicitly; finite-cover calibration, compact-prefix reduction, and unary coding need no such premise |

### Baire space, trees, and Polish spaces

| Obligation | Source location | Status / dependency |
| --- | --- | --- |
| Baire space is the internal function set from omega to omega, and Seq is the existing internal finite-sequence carrier. | pp. 42–43 | Checked in `BaireSpace.lean`: actual carrier, finite restrictions, and cylinder topology |
| Basic cylinders form a countable clopen basis. | p. 42, (4.3) | Checked in `BaireSpace.lean`: cylinder intersection/refinement, clopen basis, and second countability |
| The least-difference formula d(f,g)=2^(-(n+1)) for distinct sequences, and d(f,f)=0, defines a complete compatible metric. | p. 42 | Checked in `BaireMetric.lean`: explicit diagonal, ultrametric, exact cylinder balls, compatible topology, and canonical Cauchy limit |
| Eventually constant sequences form a countable dense subset; an explicit eventually-zero subfamily may first provide separability, followed by the stated full-family countability. | p. 42 | Checked in `BaireSpace.lean`: exact eventually-zero and eventually-constant families, both countably infinite and dense |
| Infinite sequences of positive integers correspond by continued fractions to irrationals in (0,1), with inverse and continuity in both directions. Transfer to all irrationals to prove their homeomorphism with Baire space. | p. 42 | Checked in six continued-fraction/head-tail modules, ending with `continuedFraction_homeomorphism` and `irrationalLine_homeomorphism`; actual convergent graphs, inverse digits, uniqueness, and both continuity directions |
| Baire space satisfies the Baire Category theorem. | p. 42 | Checked in `BaireSpaceCategory.lean`: `baire_space_category` and `baire_not_firstCategory`, using least finite-prefix codes |
| Closed sets correspond to pruned sequential trees (no maximal nodes), including the empty closed set/empty tree. Construct branches by least available natural successors. | pp. 43, 45; Exercise 4.18 | Checked in `SequentialTrees.lean`: explicit least-successor branches, both inverse identities, and `closedTree_bijection` |
| Sequential-tree derivative, perfect trees, countability of removed paths, countable stabilization, and the resulting Cantor–Bendixson decomposition in Baire space. | pp. 43–44 | Checked in `SequentialTrees.lean` and `TreeDerivatives.lean`, including least countable splitting rank and `baire_cantor_bendixson` |
| Construct the specified Baire-space product probability measure and prove its cylinder formula; distinguish its completion/extension from an undefined appeal to “Lebesgue measure on N”. | p. 44 | Checked in `CantorProbability.lean`, `BaireProbability.lean`, `BaireProductFormula.lean`, and `NaturalProbability.lean`: actual complete measures, Borel inclusion, exact cylinder formula, and geometric distribution; explicit CountableChoice |
| Verify the listed Polish examples: real line, Baire space, Cantor space, unit interval, unit circle, and Hilbert cube. | p. 44 | Checked in `PolishExamples.lean`: all six actual carriers; Hilbert cube in `HilbertCube.lean`, literal unit circle with complete compatible metric in `PolishExamples.lean` |
| Every nonempty Polish space is a continuous image of Baire space. The empty-space boundary must be explicit if empty spaces are admitted as Polish. | p. 44 | Checked in `PolishBaireImage.lean`: canonical countable cover/branch/preimage constructions, `polish_baire_image`, and exact nonempty boundary |

## Complete exercise register

| Exercise | Page / PDF | Full task and necessary boundary conditions | Status |
| --- | --- | --- | --- |
| 4.1 | 44 / 52 | The set of continuous functions R→R has cardinality continuum, whereas the set of all functions R→R has cardinality 2^continuum. Prove that a continuous function is determined by its rational values and provide the constant-function lower bound. | Checked in `ContinuousCardinals.lean`: dense rational restriction, constants, and `exercise_4_1` |
| 4.2 | 44 / 52 | There are at least continuum many distinct isomorphism types of countable linear orders. Use the source finite-block sums a_0+Z+a_1+Z+…; the one/two-point subfamily already suffices for the continuum lower bound. Prove its input recovery under isomorphism and realize the type comparison by a bounded internal quotient. | Checked in `CountableOrderCodes.lean` and `CountableOrderTypes.lean`: one/two-point subfamily of the source sums, order-invariant markers and digits, bounded equivalence-class quotient, and `exercise_4_2` |
| 4.3 | 44 / 52 | The algebraic reals are countable. Define algebraic using a nonzero integer polynomial, prove the relevant polynomial family countable and each polynomial's root set finite, and obtain an explicit uniform enumeration or another justified union argument. Zero polynomial must be excluded. | Checked in `AlgebraicReals.lean`: nonzero polynomial graphs, synthetic division, finite roots with canonical ranks, and `exercise_4_3` |
| 4.4 | 44 / 52 | If S is a countable real subset, then R∖S has continuum cardinality. Preserve the source's real-square argument or give a proved equivalent injection construction. | Checked in `ContinuumCardinals.lean`: real-square argument and `exercise_4_4` |
| 4.5(i) | 45 / 53 | The irrational reals have continuum cardinality. | Checked in `ContinuumCardinals.lean` and `AlgebraicReals.lean`: `irrational_equinumerous_reals` and full exercise statement/solution |
| 4.5(ii) | 45 / 53 | The transcendental reals have continuum cardinality. | Checked in `AlgebraicReals.lean`: algebraic countability, countable deletion, and `exercise_4_5` |
| 4.6 | 45 / 53 | The set of all open real subsets has continuum cardinality; include the closed-set counterpart asserted on p. 40. | Checked in `TopologicalCardinals.lean`: `exercise_4_6` and closed-family counterpart |
| 4.7 | 45 / 53 | The middle-thirds Cantor set is nonempty, closed, and has no isolated points. | Checked in `TernaryTopology.lean`: compact closed image, Cantor homeomorphism, no isolated points, and `exercise_4_7` |
| 4.8 | 45 / 53 | If P is perfect and the open interval (a,b) meets P, then P∩(a,b) has continuum cardinality. The intersection need not itself be closed; construct a suitable perfect subset or use the branching argument locally. | Checked in `RealPerfectCardinals.lean`: local Cantor construction and `exercise_4_8`, with no closedness assumption on the intersection |
| 4.9 | 45 / 53 | If P_1 and P_2 are perfect and P_2 is not a subset of P_1, then P_2∖P_1 has continuum cardinality. Use closedness of P_1 and 4.8. | Checked in `RealPerfectCardinals.lean`: open-complement argument and `exercise_4_9` |
| 4.10 | 45 / 53 | If P is perfect, its condensation-point set P* equals P. Define a condensation point by uncountably many points in every neighborhood, and use 4.8. | Checked in `Condensation.lean` and `RealCondensation.lean`: exact bounded condensation set and `exercise_4_10` |
| 4.11 | 45 / 53 | If F is closed and P⊆F is perfect, then P⊆F*. Prove monotonicity of the condensation operation and use P*=P. | Checked in `RealCondensation.lean`: monotonicity, fixed perfect sets, and `exercise_4_11` |
| 4.12 | 45 / 53 | For an uncountable closed F and the perfect kernel P constructed in 4.6, prove F*⊆P and hence F*=P. Every condensation point is a limit point of P because the complement F∖P is at most countable. | Checked in `RealCondensation.lean`: countable discarded part, actual canonical-kernel identity, and `exercise_4_12` |
| 4.13 | 45 / 53 | The decomposition F=F*∪(F∖F*) is the unique partition of an uncountable closed F into a perfect set and an at most countable set. Preserve disjointness in the uniqueness claim. | Checked in `RealCondensation.lean`: `exercise_4_13` with existence, disjointness, and uniqueness of both pieces |
| 4.14 | 45 / 53 | Q, viewed inside R, is not a countable intersection of open real sets. Use Baire category and the countability/density of Q. | Checked in `BaireCategory.lean`: `exercise_4_14`, with visible statement and folded solution; rational F_sigma/Borelness also proved |
| 4.15 | 45 / 53 | The inverse image of a Borel set under a continuous function is Borel. State compatible source/target spaces explicitly; the real-to-real instance is required. | Checked in `Borel.lean`: `exercise_4_15`; concrete real instance in `RealBorel.lean`: `real_continuous_borel_preimage` |
| 4.16 | 45 / 53 | For an arbitrary function f:R→R, its set of continuity points is a G_delta subset of R. No continuity of f is assumed. | Checked in `ContinuityPoints.lean`: small-oscillation open sets, exact intersection identity, and `exercise_4_16` |
| 4.17(i) | 45 / 53 | Baire space squared is homeomorphic to Baire space, with explicit coordinate interleaving and inverse. | Checked in `BaireProducts.lean`: explicit parity interleaving and `baireInterleaveMap_homeomorphism` |
| 4.17(ii) | 45 / 53 | The countable power of Baire space is homeomorphic to Baire space; use an explicit bijection omega×omega→omega and prove continuity of both induced coordinate maps. | Checked in `BaireProducts.lean`: actual coordinate flattening, product topology, and `baireCountablePowerMap_homeomorphism` |
| 4.18 | 45 / 53 | T_F has no maximal node. The assignment F↦T_F bijects the closed Baire subsets with sequential trees without maximal nodes. Include empty objects and prove both inverse identities. | Checked in `SequentialTrees.lean`: no maximal nodes, `closed_sets_pruned_trees`, exact `closedTree_bijection`, and folded solution including the empty case |
| 4.19 | 45 / 53 | Every nonempty perfect Polish space contains a closed subspace homeomorphic to Cantor space. Build the closed binary branching construction in a compatible complete metric. | Checked in `PerfectMetricCantor.lean`: `exercise_4_19` for the full topological Polish definition, with an actual closed subset/homeomorphism |
| 4.20 | 45 / 53 | Every Polish space is homeomorphic to a G_delta subspace of the Hilbert cube. Bound the compatible metric before using the source's distance-coordinate embedding, prove it is a topological embedding, and prove its image G_delta from completeness. Treat the empty case explicitly if admitted. | Checked in `PolishEmbedding.lean`: `exercise_4_20`, actual bounded distance-profile map, both continuity directions, G_delta image, and empty case |

## Corrections, conventions, and foundational boundaries

1. **Theorem 4.3(ii) requires no endpoints.** The printed proof assumes
   complete dense unbounded orders. The abbreviated printed statement only
   mentions completeness and a dense suborder isomorphic to Q; that alone
   also admits the extended real order with one or both infinite endpoints.
   Export the correct endpoint-free theorem and explain the source omission
   in the visible reader. “Unique” always means unique up to the relevant
   internal isomorphism, not literal equality of carriers.
2. **Theorem 4.4's proof first gives an embedding.** The actual set of cuts
   contains a copy of P, rather than literally containing arbitrary original
   elements of P. A proved relabelling/extension transport is needed for
   the displayed literal P⊆C conclusion. Use a nonempty source order, or
   state any empty-order convention separately.
3. **Perfect means nonempty here.** Preserve the source convention in
   Theorems 4.5–4.6, Lemma 4.11, and Exercise 4.19. The zero-stage diameter
   bound `1/n` in the proof of 4.5 should be replaced by an everywhere-defined
   decreasing bound such as `2^(-n)` or restricted to positive n. This is a
   proof normalization, not a change in the theorem.
4. **The Baire metric needs its diagonal case.** Set d(f,f)=0; the least
   differing index exists only for f≠g. The printed exponent is n+1.
5. **Algebraic numbers require a nonzero polynomial.** The zero polynomial
   vanishes at every real number; omitting this standard convention would
   make Exercise 4.3 false.
6. **Countability follows Chapter 3.** Countable means equinumerous with
   omega; at most countable includes finite sets. For standard metric
   separability, use an at most countable dense subset or an enumeration
   with repetitions, so finite and empty spaces are treated correctly.
   Whenever the source says every Polish space is an image of the nonempty
   Baire space, add nonemptiness or explicitly exclude empty spaces from
   that statement.
7. **Do not introduce hidden countable Choice.** Finite partial maps,
   rational interval selections, branch choices in countable trees, and
   removal-stage coding can use least natural or ordinal witnesses. A
   generic countable union of countable sets cannot be invoked without a
   proved uniform enumeration or an explicitly justified Choice premise.
   In particular, implement the countability conclusion in (4.9) using
   its uniform `(removal stage, least failed prefix)` coding.
8. **The Hilbert-cube hint needs a bounded metric.** Raw distances to a
   dense sequence need not lie in [0,1]. First prove that a bounded
   compatible complete metric can be used; then verify the image is
   G_delta, rather than stopping after the embedding.
9. **CH, Suslin independence, and historical attributions are context.**
   Definitions and equivalent formulations can be formalized. No local
   proof of independence, CH, or an inaccessible is inferred from the
   stronger ambient SetTheory interface.
10. **The source explicitly assumes basic measure theory.** The p. 42
    remarks do not supply a construction of Lebesgue measure. A checked
    abstract sigma-algebra implication must be distinguished from an actual
    constructed measure, and equation (4.10) must not be marked done merely
    because its right-hand side has been defined.
11. **One canonical universe.** Integer, rational, real, topology, metric,
    sequence, tree, and function carriers remain internal V sets. Core
    Lean Int/Rat are auxiliary representations connected by proved exact
    code/decode laws. No external type replaces a primitive set universe,
    and no new use of the universe tower is permitted.

## Dependency-ordered implementation plan

1. **`Integers.lean` and `Rationals.lean`** — signed natural codes and
   reduced-fraction codes as bounded internal sets; faithful core Int/Rat
   bridges; internal operation graphs; countability; rational linearity,
   density, no endpoints, and the arithmetic facts needed by completion.
   Owned initially by the Chapter 4 inventory/construction agent.
2. **`DenseOrders.lean`** — strict-order boundedness/completeness,
   Definition 4.2, endpoint conventions, finite partial isomorphisms, and
   Cantor's back-and-forth theorem 4.3(i). This can begin generically while
   the rational carrier is being built.
3. **`DedekindCompletion.lean` and `Reals.lean`** — cut carrier, source
   pair/lower-set correspondence, completeness, principal-cut embedding,
   literal-extension transport, uniqueness 4.3(ii), and the rational
   specialization of 4.4. Real arithmetic is a distinct proved layer.
4. **`Topology.lean` and `MetricSpaces.lean`** — internal topology and
   basis definitions, continuity, closed/derived sets, metrics,
   completeness, separability, and transport. Generic infrastructure can
   proceed independently of concrete real arithmetic.
5. **`Continuum.lean` and `CantorSpace.lean`** — source ternary coding,
   Cantor set, equation (4.1), uncountability, continuum-size consequences,
   and Exercises 4.1–4.9 as prerequisites become available.
6. **`PerfectSets.lean` and `Category.lean`** — Theorems 4.5–4.8,
   Cantor–Bendixson rank and kernel, condensation exercises 4.10–4.14,
   and general perfect-metric-space branching.
7. **`Borel.lean`** — algebra and sigma-algebra constructions,
   Definitions 4.9–4.10, G_delta/F_sigma, inverse-image closure and
   continuity-point Exercise 4.16. Abstract algebra-of-sets construction
   is independent of concrete reals and can be parallelized.
8. **`BaireSpace.lean` and `Trees.lean`** — the existing internal sequence
   carriers, clopen cylinders, equations (4.3)–(4.9), Lemma 4.11,
   Exercises 4.17–4.18, and explicit no-Choice countability witnesses.
9. **`PolishSpaces.lean`, `ContinuedFractions.lean`, and `Measure.lean`**
   — Definition 4.12, listed examples, Baire-space images, Exercises
   4.19–4.20, the irrational/Baire homeomorphism, and verified measure
   constructions/bridges including (4.10). These are substantial
   prerequisites, not assumed interface fields.
10. **Introduction, historical notes, umbrella, manifest, and audits** —
    integrate only checked results, preserve source order in the generated
    reader, and retain precise pending entries until full statements and
    construction obligations have been proved.

## Constructed algebra and measure foundations

The pinned Lean distribution already supplies `Init.Data.Int` and
`Init.Data.Rat.Lemmas`. The latter defines normalized rational numbers
with integer numerator, nonzero natural denominator, and coprimality, and
proves addition, multiplication, inverse, distributivity, ordered arithmetic,
and normalization laws. These are available without Mathlib. The initial
`Integers.lean` and `Rationals.lean` modules now provide checked internal
carrier, arithmetic, and order bridges to those core implementations.

The first construction modules establish bounded internal integer/rational
carriers and exact bridges, then transport the checked core arithmetic
rather than redevelop integer gcd normalization. Rational density,
unboundedness, and the required basic Archimedean estimates are proved
explicitly and transported internally. Real cut arithmetic, complete ordered-field uniqueness, real/Baire/Cantor
metric completeness, ternary series, and polynomial root countability are
now checked. Perfect-set cardinality, condensation, and continuous Baire representations
are also now checked. Continued fractions, all Polish examples, and the
Hilbert-cube G_delta embedding are complete too. Actual Lebesgue, Cantor,
Baire, and natural-number measure graphs and sigma-algebras discharge the
measure-existence obligations. Extended nonnegative values, internal series,
cover estimates, and explicit CountableChoice supply their checked foundations.

## Historical-note scope

The source attributes Theorems 4.1, 4.3, and 4.5 and Exercise 4.5 to
Cantor; rational completion to Dedekind (1872); Suslin's problem to
Suslin (1920); Theorem 4.6 to Cantor and Bendixson (1883); and Theorem
4.8 to Baire (1899). Preserve these as source-based historical context,
without adding unverified bibliographical claims. These notes and the
transition to Choice are included in `HistoricalNotes.lean`.
