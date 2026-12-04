# Chapter 9 source inventory and completion boundary

**Source:** the supplied Third Millennium Edition, printed pp.107–123.
All seventeen pages were visually inspected against the extraction. Their
actual one-based PDF numbers are **110–126**; the local inspection images
are `tmp/chapter09_inventory/page-110.png` through `page-126.png`.
The chapter contains **26 numbered results or definitions**, **14 numbered
equations**, and **13 exercises**. Numbered subparts are separate obligations.

**Current status: in progress.** The first frozen batch comprises
`FiniteSubsets.lean`, `PartitionRelations.lean`, `ColoringPartitions.lean`,
and `Ramsey.lean`. It proves Theorem 9.1 in both graph and partition-family
forms, equations (9.1), (9.3)–(9.6), and the definition (9.14), including the
finite increasing-enumeration bridge and the zero-arity boundary. It also
proves infinite pigeonhole, exact coloring/partition conversion, transport
under injections and bijections, and source/target/color monotonicity.
Arity monotonicity is completed in the eighteenth batch below. This batch passes warning-as-error
compilation, a scoped build, and the compiled dependency audit. Its strict
reader accounts for all **61 public declarations** and **109 mathematical
expressions**. The second frozen batch adds `BinaryColorings.lean`,
`FiniteArityColoring.lean`, and `PartitionCardinals.lean`: Lemma 9.3 with
its explicit no-homogeneous-triangle coloring, the actual binary
lexicographic linear order, Definition 9.8, the Ramsey-cardinal definition
and its implication to weak compactness, and Exercise 9.13. The combined
seven-module reader and dependency audit pass with **91 public declarations**,
**151 mathematical expressions**, and the exact visible/folded exercise
structure. A third frozen batch adds `BinaryLexBounds.lean` and
`SierpinskiPartition.lean`, proving Lemmas 9.5 and 9.4, including the stronger
regular-index eventual-constancy theorem, actual bit-complement graphs,
and canonical increasing cardinal-length embeddings into well-orders.
The combined nine-module strict reader and dependency audit pass with
**104 public declarations** and zero forbidden universe paths. A fourth
frozen batch adds `PairFibres.lean` and `WeakCompactInaccessible.lean`,
proving the exact same-fibre homogeneous-set dichotomy and Lemma 9.9.
The eleven-module reader accounts for **112 public declarations** and
**206 mathematical expressions**; its compiled audit again has zero
forbidden universe paths. A fifth frozen batch adds
`UltrafilterColorings.lean`, `RamseySparse.lean`, `RamseyDiagonal.lean`, and
`RamseyUltrafilters.lean`, completing both directions of Lemma 9.2 and
equation (9.2). The exact sequence result follows from a stronger pairwise
diagonal subset theorem valid without a decreasing-input assumption.
Its least-bound/interval-label construction is choice-free; the finite-arity
induction explicitly uses bounded AC to select homogeneous subsets.
The combined fifteen-module strict reader contains **126 public
declarations** and **300 mathematical expressions**, with all compiled
dependency and reader checks passing. A sixth frozen batch adds
`OrderRamsey.lean` and `Trees.lean`: both exact subparts of Exercise 9.1,
Definition 9.10, equation (9.8), actual set-relation encoding, predecessor
positions, level antichains, internal well-foundedness, the first-empty-level
theorem, and equality with Chapter 2's rank graph and relation height.
The seventeen-module reader passes with **163 public declarations** and
**332 mathematical expressions**. A seventh frozen batch adds
`TreeBranches.lean` and `TreeKonig.lean`: actual bounded-Zorn chain
extensions, predecessor closure of maximal branches, exact branch-level
positions, and the full König lemma of Exercise 9.5. The finite-cone
pruning is Choice-free; the infinite sequence and maximal extension use
the explicit AC-to-DC and Zorn theorems. Its nineteen-module strict reader
accounts for **185 public declarations** and **360 mathematical expressions**;
the compiled audit of 2519 loaded roots has zero forbidden universe paths.
An eighth frozen batch adds `SpecialTrees.lean` and
`NormalTreeBranches.lean`: the exact Suslin-line, Suslin-tree, normal-tree,
Aronszajn-tree, and Kurepa-tree predicates; the actual bounded family of
uncountable branches; exact branch-length/countability comparison; and
Exercise 9.7. Its stronger theorem gives an internal bijection from every
branch of a normal limit-height tree to an antichain, using one explicit
bounded AC selection. The twenty-one-module reader and audit pass with
**207 public declarations**, **400 mathematical expressions**, and zero
forbidden universe paths. The Chapter 4/Suslin-line normalization equivalence
is still pending; it is not identified with the definition itself.
A ninth frozen batch adds `TreeHistories.lean` and
`NormalTreeRepresentation.lean`, completing Exercise 9.6. Canonical
closed-history readings yield actual ordinal-domain graphs, an internal
coding isomorphism, exact level/domain equality, and closure under every
ordinal-domain subfunction. The shifted successor-node code uses no
additional Choice; zero-height and limit-history uniqueness are proved
at their exact boundaries. The twenty-three-module strict reader passes
with **237 public declarations** and **431 mathematical expressions**;
the compiled audit of 2571 loaded roots has zero forbidden universe paths.
A tenth frozen batch adds `AlmostDisjoint.lean` and
`BinaryPrefixFamilies.lean`: Definition 9.20, actual family transport under
injections, Lemma 9.21, and Exercise 9.11. The binary-prefix family is
constructed without Choice, with exact cardinalities and a proved
successor-ordinal bound on every intersection. Explicit AC is used for
canonical cardinal notation and the short-sequence union bound under
the bounded-power hypothesis. Regularity is not needed for this stronger
prefix construction. The twenty-five-module reader passes with
**262 public declarations** and **508 mathematical expressions**; its
compiled audit of 2735 loaded roots has zero forbidden universe paths.
An eleventh frozen batch adds `AlmostDisjointFunctions.lean` and
`DiagonalFamilies.lean`: Definition 9.22, its exact comparison with
Chapter 8's eventual disagreement, actual agreement/graph-intersection
bijections, Lemma 9.23, and the following successor-sized set-family
consequence. One bounded AC selection supplies all index injections;
actual ordinal recursion then uses only least omitted ordinal values.
The construction works for every infinite cardinal, with regularity
needed only for the converse comparison with arbitrary small agreement
sets. The twenty-seven-module strict reader passes with **289 public
declarations** and **568 mathematical expressions**; its compiled audit
of 2846 loaded roots has zero forbidden universe paths.
A twelfth frozen batch adds `StationaryAlmostDisjoint.lean`, completing
Exercise 9.12 with its necessary printed-word correction. It proves the
successor-sized pigeonhole bound, canonical stationary-fibre selection,
the full stationary-family construction and exact countable-intersection
conclusion on omega one. A separate Choice-free least-member graph proves
that the printed literal pairwise-disjoint conclusion is impossible.
The twenty-eight-module strict reader passes with **297 public declarations**
and **615 mathematical expressions**; the compiled audit of 2854 loaded
roots has zero forbidden universe paths.
A thirteenth frozen batch adds `KurepaFunctions.lean`: canonical branch
nodes from inverse order-type graphs, permanent separation of distinct
long branches, one bounded AC selection of countable-level injections,
and the exact aleph-two-sized almost disjoint function family implied
by a given Kurepa tree. Combining that family with Exercise 9.12 yields
the corresponding conditional stationary-set family. No Kurepa-tree
existence is asserted. The twenty-nine-module strict reader passes with
**309 public declarations** and **641 mathematical expressions**; the
compiled audit of 2866 loaded roots has zero forbidden universe paths.
A fourteenth frozen batch adds `OrdinalPrefixTrees.lean`,
`KurepaTraceTrees.lean`, and `KurepaTraceFamilies.lean`, completing both
directions of Lemma 9.25 and the exact trace-family condition (9.12).
The actual ordinal-prefix tree has proved predecessor isomorphisms,
node-height/domain equality, exact levels and height, and maximal
full-length branches. The forward direction uses an actual arbitrary
node injection into omega one plus a proved bound on the heights in
each initial code window; it does not assume an order-preserving
relabelling. The converse construction needs no additional Choice.
The thirty-two-module strict reader passes with **343 public declarations**
and **724 mathematical expressions**; the compiled audit of 2900 loaded
roots has zero forbidden universe paths.
A fifteenth frozen batch adds `DeltaSystems.lean`, `DeltaBounds.lean`,
`DeltaClosure.lean`, `DeltaStationary.lean`, `GeneralizedDeltaLemma.lean`,
and `FiniteDeltaLemma.lean`: Definition 9.17, Theorems 9.18 and 9.19, and
Exercise 9.10. The generalized proof derives regularity from the bounded
self-power hypothesis, uses a club of closure points before pressing down,
and thins actual initial-trace graphs to one small root. An internal
injection of the arbitrary union into the successor cardinal transfers the
construction to arbitrary sets and then back to a subfamily of the original
family. The finite theorem specializes this checked Fodor-based argument
at omega. The source's finite-size induction is fully explained in a folded
natural-language proof; it is not claimed as the Lean theorem's dependency
path. The thirty-eight-module strict reader passes with **367 public
declarations** and **847 mathematical expressions**; the compiled audit of
3083 loaded roots has zero forbidden universe paths.
A sixteenth frozen batch adds `SpecializingTrees.lean`, completing
Exercise 9.9 and the exact rational-specialization definition. The
stronger equivalence holds for every strict partial order: an actual
countable antichain cover gives an actual rational specialization, and
conversely. Least cover labels and finite dyadic sums give the forward
map without additional Choice; rational fibres give the reverse cover.
The thirty-nine-module strict reader passes with **380 public
declarations** and **864 mathematical expressions**; the compiled audit
of 3111 loaded roots has zero forbidden universe paths.
A seventeenth frozen batch adds `FiniteSequenceChanges.lean`,
`InfiniteConfigurations.lean`, and `InfiniteArityColoring.lean`, completing
Exercise 9.4 and the preceding infinite-arity definitions. The internal
finite-disagreement set has an exact finite-size bijection, and a proved
single-coordinate change increments that count by one. Explicit bounded
AC selects representatives of actual finite-change classes. Even-indexed
configurations leave gaps for a valid modification past the agreement
bound, giving the full binary-coloring obstruction on every proposed
omega-type subset. The forty-two-module strict reader passes with
**417 public declarations** and **909 mathematical expressions**; the
compiled audit of 3148 loaded roots has zero forbidden universe paths.
An eighteenth frozen batch adds `PairCliques.lean`,
`OrdinalPairTargets.lean`, `OmegaOnePairs.lean`, and
`ArityMonotonicity.lean`, completing Exercise 9.3 and the remaining
finite-arity monotonicity claim. Bounded Zorn and explicit bounded AC
supply actual maximal apex cliques; the infinite case constructs an
exact omega-plus-one order graph, while the finite case reuses the
checked Fodor trace thinning and maximality to obtain the full-sized
color-zero set. The arity reduction proves exact prefix size, retains
an equinumerous suborder with no maximum, and uses the frozen Chapter 8
finite-support extension theorem to preserve each original prefix.
It requires no additional Choice. The forty-six-module strict reader
passes with **434 public declarations** and **974 mathematical
expressions**; the compiled audit of 3175 loaded roots has zero forbidden
universe paths. The exercise leaf builds 212 jobs; the arity leaf builds
140 jobs.
A nineteenth frozen batch adds `LargeForwardNeighbours.lean` and
`RegularPairAvoidance.lean`. It proves the large-neighborhood case of
Dushnik--Miller without additional Choice, using actual nested reservoirs
and least ordinal points, and proves the full regular-cardinal case by
an actual transfinite avoidance graph. The exact small-neighborhood
alternative and equation (9.7) are included. The singular gluing argument
is still pending, so Theorem 9.7 is not marked complete. The forty-eight-
module strict reader passes with **454 public declarations** and
**999 mathematical expressions**; the compiled audit of 3195 loaded
roots has zero forbidden universe paths. The regular-case leaf builds
156 jobs.
A twentieth frozen batch adds `SingularRegularScales.lean` and
`PairColorTransport.lean`. The existing cofinal cardinal graph is
restricted to a cofinal tail and re-enumerated by its exact initial
ordinal, producing the source's increasing cofinal sequence of regular
successor cardinals above the cofinality. Internal configuration
pullbacks transfer the regular theorem to arbitrary carrier blocks;
a separate increasing-suborder construction rules out the countable
color-one alternative under the source's no-omega assumption. These
are prerequisites for singular gluing, which remains pending. The
fifty-module strict reader passes with **466 public declarations** and
**1032 mathematical expressions**; the compiled audit of 3207 loaded
roots has zero forbidden universe paths. Both new leaves build together
in 174 jobs, and the selected source checks have no duplicate public
names or documentation failures.
A twenty-first frozen batch adds `SmallSetRemoval.lean`,
`SingularPairBlocks.lean`, and `SeparatedCofinalIndices.lean`. It
proves that removing a smaller set preserves each uncountable block's
full size, constructs the actual uniformly bounded color-zero block
family with explicit bounded AC, and constructs the increasing cofinal
index graph that exceeds all earlier bound labels. The index recursion
works also at cofinality omega and introduces no additional Choice.
The fifty-three-module strict reader passes with **476 public
declarations** and **1085 mathematical expressions**; the compiled audit
of 3217 loaded roots has zero forbidden universe paths. The two new
leaf targets build in 188 jobs. The final singular gluing theorem is
not part of this frozen batch.
A twenty-second frozen batch adds `SingularPairGluing.lean` and
`DushnikMiller.lean`, completing **Theorem 9.7 for every infinite
cardinal**, including singular cardinals. Two explicit regular
small-union estimates bound the earlier forbidden points in each
current block. The retained pieces keep their exact sizes, all pairs
in their union have color zero, and cofinality of those sizes proves
the full singular cardinality. The final subset has a verified exact
order-isomorphism graph to the cardinal. The fifty-five-module strict
reader passes with **490 public declarations** and **1133 mathematical
expressions**; the compiled audit of 3231 loaded roots has zero
forbidden universe paths. The full Dushnik–Miller leaf builds in
192 jobs. The source and reader gates report no duplicate public
names, missing documentation, or unrendered mathematical expressions.
A twenty-third frozen batch adds `TreeProperty.lean`, with the exact
regular-uncountable tree-property definition and its carrier/branch
foundations. Actual level-family unions prove node-carrier cardinality,
including the converse that a full-sized small-level tree has the
required height. The node-height graph injects every chain into the
height; a cofinal chain extends to a full-sized maximal branch of the
exact cardinal length. These helpers are available for Lemma 9.26 and
the later measurable-cardinal argument; neither direction of Lemma
9.26 is yet claimed. The fifty-six-module strict reader passes with
**502 public declarations** and **1148 mathematical expressions**;
the compiled audit of 3243 loaded roots has zero forbidden universe
paths. The new leaf builds in 218 jobs.
A twenty-fourth frozen batch adds `OrdinalSequenceTrees.lean`,
`RegularTreeBounds.lean`, `ColoringTreeStep.lean`, `ColoringTrees.lean`,
`ColoringTreeBranches.lean`, and `TreePropertyPartition.lean`, completing
**Lemma 9.26(ii)** and the exact classes in **equation (9.13)**.
The source's two nested ordinal recursions are implemented: the inner
walk stops at the first unused prefix, while the outer recursion
constructs one distinct color-valued graph per ordinal label. Prefix
closure, the strict label comparison, and the exact next-value/pair-color
identity are all proved. Internal function-space bounds and regular
level unions establish the constructed tree's exact height. A full
branch's union graph canonically reads its next colors; its actual
fibres equal the two-condition source classes, one of which has full
cardinality and is monochromatic. The result permits any actual color
carrier of size below the inaccessible cardinal. The sixty-two-module
strict reader passes with **541 public declarations** and **1248
mathematical expressions**; the compiled audit of **3282** loaded roots
has zero forbidden universe paths. The new leaf builds in **260 jobs**,
and the scoped source audit has no duplicate qualified names or missing
metadata. Lemma 9.26(i) and the following higher-finite-arity consequence
remain pending.
A twenty-fifth frozen batch adds `OrdinalLexicographic.lean`,
`TreeLexicographic.lean`, `OrderAgreementColoring.lean`,
`LargeTreeCones.lean`, and `WeakCompactTrees.lean`, completing
**Lemma 9.26(i)** and the full weak-compactness/tree-property
characterization. Actual labeled closed-history graphs give a proved
linear order extending the tree and separating incomparable successor
cones. The actual order-agreement coloring yields a homogeneous set;
regular initial-level bounds and canonical ancestor fibres show that
its large-cone nodes meet every level. Three increasing labels from
two alleged incomparable large cones contradict homogeneity, giving
a cofinal chain and then a full-sized maximal branch. The original
carrier is retained with an internal ordinal-label bijection, rather
than identified literally with the cardinal. The sixty-seven-module
strict reader passes with **568 public declarations** and **1337
mathematical expressions**; the compiled audit of **3309** loaded roots
has zero forbidden universe paths. The leaf builds in **286 jobs**,
and the source/reader gates report no duplicate qualified names or
missing metadata. The later higher-finite-arity consequence remains
pending.
A twenty-sixth frozen batch adds `LocalTreeBounds.lean`,
`LocallyBoundedColorings.lean`, `ConfigurationProfiles.lean`,
`FiniteConfigurationEnds.lean`, `FiniteProfileReduction.lean`,
`FiniteArityWeakCompact.lean`, `PointColorings.lean`,
`PointPartitionBounds.lean`, `IncreasingSetClosure.lean`,
`ReflectionPatterns.lean`, `ReflectionClosure.lean`,
`ReflectedSequences.lean`, `ErdosRadoLifting.lean`, and `ErdosRado.lean`.
It completes the higher-finite-arity consequence of Lemma 9.26,
**Theorem 9.6**, **Exercise 9.2**, the exact arity-one cofinality
criterion, the positive-arity too-many-colors obstruction, and the
continuum threshold for an omega-one homogeneous pair set. Locally
small color sets give end-homogeneous carriers by the verified tree
construction; actual finite-configuration profiles then lower the arity.
For Erdős–Rado, the reflected-pattern carrier is built by an internal
successor-cardinal-length closure, with small supports absorbed at one
earlier stage. A second internal recursion chooses fresh realizers with
the prescribed profile, and the finite binary-power induction gives the
full source theorem. All simultaneous internal selections use explicit
AC. Fixed finite arities are kept separate from the stronger simultaneous
Ramsey-cardinal definition. The eighty-one-module strict reader passes
with **666 public declarations** and **1612 mathematical expressions**;
the compiled audit of **3407** loaded roots has zero forbidden universe
paths. Both final leaves build together in **322 jobs**. Source, reader,
exercise-statement, folded-proof, exact coverage, and qualified-name
uniqueness gates all pass. The remaining mathematical constructions are
Suslin normalization and the line/tree equivalence (9.13–9.14), and the
Aronszajn construction (9.16), its two extension equations, and Exercise
9.8.
A twenty-seventh frozen batch adds `RationalTreeSequences.lean`,
`RationalSequenceUnions.lean`, `RationalLimitBranches.lean`,
`RationalLevelSelections.lean`, `RationalLimitSelections.lean`,
`Aronszajn.lean`, and `AronszajnRealLabels.lean`, completing
**Theorem 9.16**, **equations (9.10)–(9.11)**, and **Exercise 9.8**.
Rational gap witnesses are proved equivalent to the exact strict real
supremum condition. The countable-limit construction uses an actual
bounded state graph and internal omega iteration, reaches every ordinal
in the target domain, and gives a verified maximal prefix branch of the
exact length. A fixed internal selector then chooses the countable limit
levels; actual ordinal recursion verifies all level invariants and forms
the final node carrier. The tree has exact height omega one, exact
selected levels, and only countable maximal branches. The explicit
supremum-label graph is strictly order preserving on that same tree,
including the empty-root case. The eighty-eight-module strict reader
passes with **751 public declarations** and **1681 mathematical
expressions**; the compiled audit of **3497** loaded roots has zero
forbidden universe paths. The final leaf builds in **260 jobs**. All
Chapter 9 exercise statements and numbered subparts now have their
verified solutions and exact visible/folded reader structure. Remaining
mathematical work is Suslin-tree normalization and the Suslin line/tree
equivalence (9.13–9.14), the Chapter 4 completion/endpoint convention
normalization, and the further unnumbered refinement constructing a
rational-valued special Aronszajn example.
A twenty-eighth frozen batch adds `CountableNodeRecursion.lean`,
`RationalSupremumLabels.lean`, `RationalSupremumBranches.lean`,
`RationalSupremumCandidates.lean`, and `SpecialAronszajn.lean`, completing
the **unnumbered special-Aronszajn construction after Theorem 9.16**.
The actual countable branch recursion schedules both all earlier ordinal
levels and all rational values below a prescribed rational. Its union
has that rational as its exact real supremum. Every original limit
candidate family therefore contains a rational-supremum node, and a
single bounded preferred selector reuses the already verified level
recursion. The resulting named tree has an actual strictly increasing
rational-valued graph, not only the real map of Exercise 9.8. The
ninety-three-module strict reader passes with **777 public declarations**
and **1713 mathematical expressions**; the compiled audit of **3523**
loaded roots has zero forbidden universe paths. The final leaf builds
in **272 jobs**. Exact source/compiled/reader coverage, exercise structure,
and qualified-name uniqueness all pass.

The Suslin batch adds endpoint removal and order completion in
`SuslinOrderCompletion.lean`, normal tree construction in
`SuslinNormalTree.lean`, the actual interval tree and lexicographic
branch order in `SuslinIntervalTree.lean` and `SuslinBranchLine.lean`,
and the line/tree and Chapter 4 hypothesis equivalences in
`SuslinEquivalence.lean`.

No existence of a weakly compact, Ramsey, Suslin, or Kurepa object is assumed
or inferred from ConLeche's foundational universe chain. All sets, colorings,
sequences, trees, branches, and recursively constructed families are actual
members of the stipulated universe. Choice is an explicit hypothesis wherever
simultaneous selection or arbitrary well-ordering is used.

## Source hierarchy

| Heading | Printed pages | One-based PDF pages |
| --- | --- | --- |
| Partition properties and Ramsey ultrafilters | 107–109 | 110–112 |
| Negative relations, Erdős–Rado, ordinal arrows, Dushnik–Miller | 110–113 | 113–116 |
| Weakly compact cardinals | 113 | 116 |
| Trees, Suslin lines and trees, Aronszajn's construction | 114–117 | 117–120 |
| Delta systems, almost disjoint families, Kurepa trees | 117–119 | 120–122 |
| Tree property and weak compactness | 120–121 | 123–124 |
| Ramsey cardinals | 121 | 124 |
| Exercises | 121–122 | 124–125 |
| Historical notes | 122–123 | 125–126 |

## Numbered results and definitions

| Item | Page | Exact obligation | Status |
| --- | --- | --- | --- |
| Theorem 9.1 | 107–108 | Every finite coloring of the n-element subsets of omega has an infinite homogeneous subset; include the zero-arity boundary and the internal graph formulation. | Checked in `Ramsey.lean`, with explicit bounded AC for reservoir selection |
| Lemma 9.2 | 108–109 | For a nonprincipal ultrafilter on omega, the Chapter 7 Ramsey-selector property is equivalent to homogeneous members for every finite arity and finite number of colors; prove the diagonal thinning property (9.2). | Checked in `UltrafilterColorings.lean`, `RamseySparse.lean`, `RamseyDiagonal.lean`, and `RamseyUltrafilters.lean`; explicit bounded AC for the forward arity induction |
| Lemma 9.3 | 110 | Color pairs of distinct binary kappa-sequences by their least differing coordinate; no three distinct sequences are homogeneous, hence there is no infinite homogeneous set. Transport to the cardinal representative. | Checked in `BinaryColorings.lean` |
| Lemma 9.4 | 110 | For infinite kappa, two colors on pairs of the cardinal 2^kappa can prevent a homogeneous set of cardinality kappa-successor. | Checked in `SierpinskiPartition.lean` |
| Lemma 9.5 | 110 | Lexicographic order on binary kappa-sequences has no increasing or decreasing kappa-successor sequence, for infinite kappa. | Checked in `BinaryLexBounds.lean`; stronger eventual constancy for a larger regular index cardinal |
| Theorem 9.6 | 111 | For every finite n, beth_n-successor arrows an omega_1-sized homogeneous set in arity n+1 with countably many colors; include the reflected-pattern closure construction and actual recursive selections. | Checked in `ReflectionPatterns.lean`, `ReflectionClosure.lean`, `ReflectedSequences.lean`, `ErdosRadoLifting.lean`, and `ErdosRado.lean`, using `IncreasingSetClosure.lean`; actual bounded closure, exact reflected profiles, fresh recursive sequence, and finite binary-power induction with explicit AC |
| Theorem 9.7 | 112–113 | Dushnik–Miller: every infinite cardinal kappa arrows (kappa,omega) in arity two, including the singular-cardinal case. | Checked in `DushnikMiller.lean`: large-neighborhood, regular-avoidance, and full singular-gluing cases; actual cofinal regular sequence, uniform blocks, separated indices, both small-union bounds, exact full size and ordinal target |
| Definition 9.8 | 113 | A weakly compact cardinal is uncountable and satisfies kappa arrows kappa in arity two with two colors. | Checked in `PartitionCardinals.lean` |
| Lemma 9.9 | 113 | Every weakly compact cardinal is regular and strong limit, hence inaccessible. | Checked in `WeakCompactInaccessible.lean`; regularity is choice-free, and the binary-power strong-limit conclusion has explicit AC |
| Definition 9.10 | 114 | A tree is an internal strict partial order whose predecessor set at each node is well-ordered; define levels, height, branches, and branch length. | Checked in `Trees.lean`, including the actual relation-code equivalence |
| Definition 9.11 | 114 | A Suslin line is a dense linear order satisfying the countable chain condition and having no countable dense subset; connect the Chapter 4 convention. | Checked in `SpecialTrees.lean` and `SuslinOrderCompletion.lean`, with both the dense and complete endpoint-free source formulations |
| Definition 9.12(i)–(iii) | 114 | A Suslin tree has height omega_1, only at-most-countable branches, and only at-most-countable antichains. | Checked in `SpecialTrees.lean` |
| Lemma 9.13 | 115 | Every Suslin tree yields a normal Suslin tree; check pruning, limit-node identification, splitting, and root selection. | Checked in `SuslinTreePruning.lean`, `SuslinSampleLevels.lean`, and `SuslinNormalTree.lean`, with the actual sampled history tree |
| Lemma 9.14 | 115–116 | A Suslin line exists if and only if a Suslin tree exists, with actual interval-tree and lexicographically ordered branch-carrier constructions. | Checked in `SuslinIntervalTree.lean`, `SuslinBranchLine.lean`, and `SuslinEquivalence.lean`, with actual interval and maximal-branch order graphs |
| Definition 9.15 | 116 | An Aronszajn tree has height omega_1, at-most-countable levels, and no uncountable branch. | Checked in `SpecialTrees.lean`, with the proved Suslin-to-Aronszajn implication |
| Theorem 9.16 | 116–117 | Construct an Aronszajn tree of bounded increasing rational sequences with countable levels and the extension invariant (9.10), including the limit-stage branch argument (9.11). | Checked in the seven-module rational-sequence construction ending in `Aronszajn.lean`: actual bounded selector, ordinal-recursive levels, exact node domains and tree levels, countability and nonempty levels, full-height carrier and countable maximal branches |
| Definition 9.17 | 117 | A delta system of finite sets has a common finite intersection root for every distinct pair. | Checked in `DeltaSystems.lean`, with actual image and pullback root laws |
| Theorem 9.18 | 118 | Every uncountable family of finite sets contains an uncountable delta system. | Checked in `FiniteDeltaLemma.lean` by the Fodor-based specialization of 9.19; the source finite-size induction is explained separately in a folded natural-language proof |
| Theorem 9.19 | 118 | If kappa^(<kappa)=kappa, every kappa-successor-sized family of sets of size below kappa has a kappa-successor-sized delta subfamily. | Checked in `DeltaBounds.lean`, `DeltaClosure.lean`, `DeltaStationary.lean`, and `GeneralizedDeltaLemma.lean`; actual ordinal normalization, Fodor thinning, exact cardinality and small root, and pullback are proved with explicit AC |
| Definition 9.20 | 118 | Almost disjoint infinite subsets of omega have finite intersection; for regular kappa, kappa-sized subsets are almost disjoint when intersections have size below kappa. | Checked in `AlmostDisjoint.lean`, including exact agreement of the two forms at omega and actual family transport |
| Lemma 9.21 | 118 | There is an almost disjoint family of continuum many infinite subsets of omega, via distinct binary branches and their finite initial segments. | Checked in `BinaryPrefixFamilies.lean`; the constructed family and the binary-function bijection need no Choice |
| Definition 9.22 | 118 | Functions on regular kappa are almost disjoint if their agreement set has cardinality below kappa. | Checked in `AlmostDisjointFunctions.lean`, with exact regular-cardinal equivalence to eventual disagreement and actual graph-intersection bijections |
| Lemma 9.23 | 119 | For every infinite regular cardinal kappa, construct kappa-successor many pairwise almost disjoint functions kappa to kappa by recursive diagonal avoidance. | Checked in `DiagonalFamilies.lean`; stronger eventual-disagreement construction works for every infinite cardinal, with one bounded explicit AC selection |
| Definition 9.24(i)–(iii) | 119 | A Kurepa tree has height omega_1, countable levels, and at least aleph_2 uncountable branches. | Checked in `SpecialTrees.lean`; the branch family is an actual separated subset of the carrier power set |
| Lemma 9.25 | 119 | Kurepa-tree existence is equivalent to the large family of subsets of omega_1 with only countably many initial traces at each ordinal, as in (9.12). | Checked in `OrdinalPrefixTrees.lean`, `KurepaTraceTrees.lean`, and `KurepaTraceFamilies.lean`; both actual constructions, exact levels/height/maximal branches, and internal cardinal witnesses are proved |
| Lemma 9.26(i) | 120 | Every weakly compact cardinal has the tree property. | Checked in `OrdinalLexicographic.lean`, `TreeLexicographic.lean`, `OrderAgreementColoring.lean`, `LargeTreeCones.lean`, and `WeakCompactTrees.lean`: actual ordinal-label histories, verified linear extension and separated cones, full-sized homogeneous carrier, every-level large-cone set, chain proof and full maximal branch; both directions give the exact characterization |
| Lemma 9.26(ii) | 120–121 | Every inaccessible cardinal with the tree property is weakly compact, and satisfies the pair relation for every number of colors below the cardinal; prove the recursively constructed partition tree and (9.13). | Checked in `ColoringTreeStep.lean`, `ColoringTrees.lean`, `ColoringTreeBranches.lean`, and `TreePropertyPartition.lean`, using `OrdinalSequenceTrees.lean` and `RegularTreeBounds.lean`; actual nested recursion, new-node stopping, prefix closure, exact height and small levels, and exact full-sized monochromatic branch-color classes |

## Numbered equations

| Equation | Page | Exact mathematical content | Status |
| --- | --- | --- | --- |
| (9.1) | 107 | The actual family of n-element subsets of A; bridge to finite increasing sequences when A consists of ordinals. | Checked in `FiniteSubsets.lean` |
| (9.2) | 108 | A descending sequence of members of a Ramsey ultrafilter has an increasing sequence whose range is in the ultrafilter, with a_0 in X_0 and a_(n+1) in X_(a_n). | Checked in `RamseyDiagonal.lean`; the proof establishes the stronger case of any sequence of filter members |
| (9.3) | 109 | Cardinal arrow relation: every internal coloring of n-subsets has a homogeneous subset of the prescribed cardinality. | Checked definition in `PartitionRelations.lean` |
| (9.4) | 109 | Ramsey's theorem expressed by the cardinal arrow notation. | Checked in `Ramsey.lean` |
| (9.5) | 112 | Ordinal-target arrow relation, requiring order type rather than merely cardinality. | Checked definition in `PartitionRelations.lean` |
| (9.6) | 112 | Asymmetric two-color arrow relation with specified order types in the two colors. | Checked definition in `PartitionRelations.lean` |
| (9.7) | 112 | In the second Dushnik–Miller case, every forward color-one neighborhood intersects the chosen large set in fewer than kappa points. | Checked in `LargeForwardNeighbours.lean` and `RegularPairAvoidance.lean`, including the actual neighborhood/intersection equality and the exact case dichotomy |
| (9.8) | 114 | Node height is predecessor order type; levels are exact fibers; tree height is the supremum of successor node heights and the first empty level. | Checked in `Trees.lean`, with exact rank-graph and relation-height correspondence |
| (9.9)(i)–(vi) | 114–115 | Normal-tree height, unique root, countable levels, infinitely many immediate successors when nonmaximal, extension to each higher level, and uniqueness at limit levels. | Checked in `SpecialTrees.lean`, with root uniqueness, nonzero height, and absence of maximal nodes at limit height proved |
| (9.10) | 116 | Every lower rational-sequence node extends to a chosen higher level below any rational bound strictly above its supremum. | Checked as `equation_9_10` in `Aronszajn.lean`, with the exact source supremum interpretation and the stronger gap-preserving recursive invariant |
| (9.11) | 117 | At a countable limit stage, a bounded cofinal chain of nodes gives a full-length branch below the desired rational bound. | Checked as `equation_9_11` in `RationalLimitBranches.lean`: actual bounded omega-state recursion, exact domain, old prefixes, non-strict source bound, maximal prefix-branch carrier, and exact ordinal branch length |
| (9.12)(i),(ii) | 119 | A family of at least aleph_2 subsets of omega_1 with countably many distinct initial traces at every countable ordinal. | Checked in `KurepaTraceTrees.lean` and `KurepaTraceFamilies.lean`, including both directions of 9.25 |
| (9.13) | 120 | Partition the long branch in the coloring tree according to the next color; the resulting sets H_i are homogeneous and some has size kappa. | Checked in `ColoringTreeBranches.lean`: exact source `coloringBranchClass`, canonical branch-union next-color graph, equality with its actual fibres, full-cardinality class, and monochromaticity |
| (9.14) | 121 | The simultaneous finite-arity arrow relation: one ordered subset is homogeneous separately in each finite arity, with the color allowed to depend on that arity. | Checked in `PartitionRelations.lean`; fixed-arity consequences and the Ramsey-to-weak-compact implication are checked in `PartitionCardinals.lean`, and failure at omega in `FiniteArityColoring.lean` |

## Surrounding mathematical claims

| Obligation | Status |
| --- | --- |
| Infinite pigeonhole principle for a finite partition, and exact conversion between a coloring and its nonempty fibers. | Checked in `PartitionRelations.lean` and `ColoringPartitions.lean` |
| Arrow monotonicity when increasing the source, decreasing the target size or number of colors, and decreasing finite arity. | Source, target, and color monotonicity are checked in `PartitionRelations.lean`; finite arity monotonicity for the source's infinite-cardinal target context is checked in `ArityMonotonicity.lean`, including zero arity and exact prefix preservation |
| Failure with at least as many colors as source points for positive arity and infinite target; the arity-one characterization in terms of cardinal comparison and cofinality. | Checked in `PointColorings.lean` and `PointPartitionBounds.lean`: exact singleton/fibre bridge, positive-arity injective-color obstruction, choice-free full-target cofinality criterion, and explicit-AC smaller-target case |
| The threshold kappa arrows omega_1 in pairs exactly above the continuum, combining 9.4 with 9.6. | Checked in `ErdosRado.lean`: `omegaOne_pair_partition_iff_above_continuum`, using the exact binary-color negative relation and the countable-color positive theorem |
| Tree predecessors form initial segments; levels are antichains; chains are well-ordered; maximal-chain branches and their lengths are actual bounded sets. | Checked in `Trees.lean`; maximal extension and further branch structure being developed separately |
| The general complete-line and dense-line formulations of Suslin's problem agree, preserving the corrected endpoint conventions from Chapter 4. | Checked in `SuslinOrderCompletion.lean` and `SuslinEquivalence.lean`, including the exact Chapter 4 hypothesis |
| The source Aronszajn tree admits a strictly increasing real-valued map, and special means such a map into the rationals. | The actual real-map graph and root value are checked in `AronszajnRealLabels.lean`; rational specialness and its countable-antichain-cover equivalence are checked in `SpecializingTrees.lean` |
| The further unnumbered refinement constructs a special Aronszajn tree with a strictly increasing rational-valued map. | Checked in `RationalSupremumBranches.lean`, `RationalSupremumCandidates.lean`, and `SpecialAronszajn.lean`: exact rational-supremum limit branches, one bounded preferred selector, the actual recursively constructed tree, and its strict rational-valued graph |
| Almost disjoint function graphs give an almost disjoint family of kappa-successor many kappa-sized subsets of kappa, using the proved infinite cardinal square bijection. | Checked in `AlmostDisjointFunctions.lean` and `DiagonalFamilies.lean`, with exact cardinality and actual transported families |
| Kurepa branches give aleph_2 almost disjoint functions from omega_1 into omega through chosen level enumerations. | Checked in `KurepaFunctions.lean`, with actual bounded level injections, canonical branch nodes, permanent separation, and exact cardinality |
| Tree property on regular uncountable cardinals; the stated finite-arity strengthening for inaccessible cardinals with the tree property. | Tree-property definition and full pair characterization are checked in `TreeProperty.lean`, `TreePropertyPartition.lean`, and `WeakCompactTrees.lean`; the higher-finite-arity strengthening is checked in `FiniteArityWeakCompact.lean`, with actual locally small coloring trees and finite-profile reduction for every fixed finite arity |
| Ramsey-cardinal definition, implication to weak compactness, and the failure of the simultaneous relation on omega. | Checked in `PartitionCardinals.lean` and `FiniteArityColoring.lean` |
| Baumgartner–Hajnal and the best-possible Erdős–Rado discussion; the consistency/independence/equiconsistency assertions about arrows, Suslin trees, special Aronszajn trees, and Kurepa trees. | Source context: no metatheoretic result will be claimed without a corresponding formal development |
| The later-chapter assertion that a weakly compact cardinal is its own indexed inaccessible cardinal. | Forward reference, to be discharged in its assigned later chapter |

## Exercises

Every exercise or numbered subpart has a visible `Statement.` and a folded
natural-language solution. A partial subpart does not complete its parent.

| Exercise | Exact obligation | Status |
| --- | --- | --- |
| 9.1(i) | Every infinite partial order has an infinite chain or an infinite antichain. | Checked in `OrderRamsey.lean`, by the actual three-color pair graph and a countable internal range |
| 9.1(ii) | Every infinite linear order has an infinite strictly increasing sequence or an infinite strictly decreasing sequence. | Checked in `OrderRamsey.lean`, with an actual injective omega-domain sequence |
| 9.2 | For infinite kappa, iterated binary exponentiation exp_n(kappa) has successor arrows kappa-successor in arity n+1 with kappa colors; include the n=1 specialization. | Checked in `ErdosRado.lean`: full general infinite-cardinal finite-tower theorem `exercise_9_2`, with its pair specialization `erdosRado_pairs` |
| 9.3 | omega_1 arrows (omega_1,omega+1) in arity two, including the Fodor argument for finite maximal color-one sets. | Checked in `PairCliques.lean`, `OrdinalPairTargets.lean`, and `OmegaOnePairs.lean`; actual maximal clique selection, exact successor-type extraction, checked Fodor thinning, and the common-clique maximality contradiction |
| 9.4 | Every infinite cardinal fails the two-color relation for infinite omega-sequences with an omega-sized homogeneous set; implement representatives modulo finite disagreement and parity. | Checked in `FiniteSequenceChanges.lean`, `InfiniteConfigurations.lean`, and `InfiniteArityColoring.lean`; actual classes, bounded AC representatives, exact finite counts, and the gap-preserving parity change are proved |
| 9.5 | König's lemma for an internal height-omega tree with finite levels: existence of an infinite branch. | Checked in `TreeKonig.lean`, with actual finite-cone pruning, explicit AC-to-DC, and a maximal branch of exact length omega |
| 9.6 | Every normal alpha-tree is isomorphic to a downward-closed tree of ordinal-length sequences, with level equal to domain length. | Checked in `TreeHistories.lean` and `NormalTreeRepresentation.lean`: actual code image/map, exact extension reflection, all ordinal-domain initial segments, and level/domain equality; no additional Choice |
| 9.7 | A normal omega_1-tree with an uncountable branch has an uncountable antichain, using a distinct off-branch successor at every branch level. | Checked in `NormalTreeBranches.lean`, including an actual equinumerous antichain for every branch of a normal limit-height tree |
| 9.8 | The actual tree constructed in 9.16 has a real-valued map strictly increasing along the tree relation. | Checked in `AronszajnRealLabels.lean`: actual supremum graph on the named constructed tree, real typing, strict graph-extension comparison and exact empty-root value |
| 9.9 | An Aronszajn tree is special exactly when it is a countable union of antichains. | Checked in `SpecializingTrees.lean`; stronger strict-partial-order equivalence, actual least-label dyadic graph and rational-fibre cover, with no additional Choice |
| 9.10 | A second proof of 9.18 using Fodor's theorem on finite initial traces and a recursive thinning. | Checked in `FiniteDeltaLemma.lean`; the formal proof prepares a closure club before pressing down and thins equal actual trace values, obtaining the exact requested delta subfamily without a separate recursive thinning |
| 9.11 | If 2^(<kappa)=kappa, there is an almost disjoint family of 2^kappa subsets of kappa, via binary initial segments. | Checked in `BinaryPrefixFamilies.lean` for every infinite cardinal under explicit AC; exact short-sequence carrier size and family size are proved, and regularity is unnecessary |
| 9.12 | Corrected: aleph_2 pairwise almost disjoint functions omega_1 to omega yield aleph_2 pairwise almost disjoint stationary subsets of omega_1; also prove why the printed literal disjointness is impossible. | Checked in `StationaryAlmostDisjoint.lean`: actual least stationary constants, a full-sized common-value fibre, actual stationary-set image bijection, countable intersections, and the Choice-free obstruction to literal disjointness |
| 9.13 | omega does not satisfy the simultaneous finite-arity Ramsey relation; the color records whether the finite set contains its own size. | Checked in `FiniteArityColoring.lean`, including the needed positive-arity choice |

## Source qualifications and corrections

1. **Exercise 9.12 has a genuine missing word.** The supplied printed page
   asks for aleph_2 pairwise *disjoint* stationary subsets of omega_1.
   Even nonempty pairwise disjoint subsets of omega_1 form a family of
   size at most aleph_1: take their unique least members. The hint proves
   pairwise *almost disjoint* stationary sets, since their intersections
   are contained in agreement sets of the original functions. We retain
   that intended conclusion and explicitly prove the obstruction to the
   literal wording.
2. **Infinite-cardinal context matters.** The earlier arrow discussion fixes
   infinite cardinals. Lemmas 9.4 and 9.5 and Exercise 9.2 are not correct
   as unrestricted assertions about finite cardinals. The formal statements
   keep infinitude explicit. All zero-arity and empty-color boundaries are
   handled separately instead of applying positive-arity arguments there.
3. **Negation glyphs must survive extraction.** Lemmas 9.3–9.4 and Exercises
   9.4 and 9.13 assert failure of arrow relations. Least-difference and
   diagonal constructions use unequal values, not equal ones. These signs
   were checked visually in the PDF.
4. **The proof of 9.2 needs a small completion.** A Ramsey selector initially
   meets each finite block in at most one point; it need not meet every
   block. One may fill missing blocks using their least points while
   preserving membership in the ultrafilter. The finite initial remainder
   and the first-term condition in (9.2) must also be handled explicitly.
5. **Internal parameters and explicit Choice.** Finite-sized subset families
   can use existing bijection witnesses without AC. Arbitrary well-orderings,
   fiberwise homogeneous selections, level enumerations, and transfinite
   simultaneous choices use the explicit Chapter 5 principle. Choosing a
   unique least ordinal or natural point is distinguished from such use.
6. **No large-cardinal existence claim.** The weakly compact and Ramsey
   notions are predicates and conditional implications. Suslin/Kurepa
   equivalences are equivalences of existence statements, not constructions
   of these objects in ZFC. The Aronszajn existence theorem is proved by its
   specified rational-sequence construction.
7. **Branches are maximal chains.** A cofinal chain or a path through a
   sequence tree is connected to this definition by a proved result; it
   is not silently substituted for it. Similarly the first-empty-level
   characterization of height is proved from the supremum formula.

8. **Rational bounds at limit stages are strict supremum bounds.** A
   pointwise strict rational bound can equal the supremum, so it cannot
   replace the hypothesis in (9.10). The construction retains an
   intermediate rational gap and proves its exact equivalence to the
   real-supremum comparison. Positive rational entries and zero included
   in the value family provide an explicit empty-root supremum. This
   witness refinement preserves the source existence statement and gives
   the real-valued map of Exercise 9.8 a defined root value. The stronger
   rational-valued special-tree refinement is tracked separately.

## Implementation sequence

1. Choice-free finite subset families, internal colorings, homogeneous sets,
   arrow relations, transport, and infinite pigeonhole; then Ramsey's proof.
2. Binary least-difference colorings and lexicographic order, negative
   arrows, Erdős–Rado reflection, and Dushnik–Miller; coordinate the Ramsey
   ultrafilter equivalence with the Chapter 7 definitions.
3. Actual trees and order-type levels; sequential representation and König;
   normal, Suslin, and Aronszajn constructions with Chapter 4 order APIs.
4. Delta systems and almost disjoint families; consume the frozen Chapter 8
   Fodor/stationarity API, then Kurepa trace equivalence.
5. Weak compactness, tree property, simultaneous finite-arity arrows, and
   the remaining exercises. Freeze only complete, compiled, audited batches.

## Historical notes

The reader will preserve the source's attributions: Ramsey [1929/30],
Booth [1970/71], Erdős–Rado [1956], Erdős–Hajnal–Rado [1965],
Erdős–Hajnal [1971], Sierpiński [1933], Dushnik–Miller [1941],
Erdős–Tarski [1961], Kurepa [1935], Shanin [1946], Erdős–Rado [1960],
Erdős–Hajnal [1962], Erdős–Rado [1952], D. König [1927], and Galvin.
These are source attributions, not independent priority investigations.
