# Chapter 8 — Stationary Sets

## Source and verification policy

**Status: all numbered definitions/results, numbered equations, registered
mathematical obligations, and all nineteen exercises are checked, with the
source boundary corrections below retained explicitly.** The final
Exercise 8.5 batch is frozen for the checkpoint following 020. Historical
attributions and the source's pointers to later consistency results are
included in the prose-only `HistoricalNotes.lean` reader module.

The supplied Springer PDF is the specification. This chapter occupies **printed
pages 91–105, one-based PDF pages 95–109**. All fifteen pages were rendered and
visually inspected, including every displayed formula and exercise. Chapter 9
starts at printed page 107 / PDF page 110; the intervening blank printed page
106 is absent from the supplied PDF. Page offsets must therefore not be
extrapolated from an earlier chapter.

The source register below distinguishes numbered definitions, numbered results,
numbered proof formulas, exercises, and unnumbered mathematical claims. All
items start **Pending**. An item is marked checked only after its actual Lean
statement and proof compile; a definition alone does not complete its later
properties. Local source files remain the main deliverable, with explanatory
prose, visible exercise statements, folded proofs, and declaration metadata.

The development uses the existing `V` with `[SetTheory V]`. There is no second
primitive universe, Mathlib dependency, new axiom, or admitted proof. Choice
needed to select set-indexed witnesses will be explicit through Chapter 5's
`AxiomOfChoice V`. Canonical least ordinal witnesses do not require a separate
set-theoretic Choice premise. Chapter 7 owns the general set-coded filter,
ideal, quotient, and Boolean algebra interfaces; this chapter will consume
them rather than duplicate them.

## Section map

| Source section | Printed pages | PDF pages | Main dependencies |
|---|---:|---:|---|
| Closed Unbounded Sets | 91–95 | 95–99 | Ordinals, cofinality, regularity, bounded recursion, ordinal least witnesses, explicit Choice for selected club families |
| Mahlo Cardinals | 95–96 | 99–100 | Strong limits and inaccessible cardinals, stationary sets, normal enumerations |
| Normal Filters | 96 | 100 | Chapter 7 filters/ideals and completeness; diagonal intersections |
| Silver's Theorem | 96–99 | 100–103 | Fodor, stationary cofinality classes, Chapter 5 cardinal arithmetic/SCH, ultrafilter extension, linear-order cardinal bounds |
| A Hierarchy of Stationary Sets | 99–100 | 103–104 | Clubs on ordinals of uncountable cofinality, trace, Chapter 6 well-founded rank, nonstationary quotient |
| The Closed Unbounded Filter on P_kappa(lambda) | 100–103 | 104–107 | Actual small-subset carriers, regular small-union closure, finite subsets, closure hulls, filter interfaces |
| Exercises | 103–104 | 107–108 | All preceding groups, with detailed dependencies below |
| Historical Notes | 105 | 109 | Expository attribution; later consistency results remain references, not established theorems |

## Scope and boundary decisions

1. **The principal ambient cardinal is regular and uncountable.** The initial
   club theorems use `IsRegularCardinal k` and `omega ∈ k`, not merely
   infinitude. Later generalization to an ordinal `a` uses a positive limit
   ordinal and `omega ∈ cofinality a`. Predicates will remain reusable on both
   kinds of ambient ordinal.
2. **Limit points are positive limits.** For a set of ordinals `X`, a limit
   point `a` is a nonzero limit ordinal with `sUnion (inter X a) = a`.
   The zero ordinal is not a limit point under the source definition.
3. **Unboundedness reuses Chapter 3.** `IsCofinalSubset C k` supplies both
   `C ⊆ k` and `sUnion C = k`. Its equivalent pointwise formulation gives
   members of `C` strictly above any prescribed ordinal below `k`.
4. **Nonempty sequence conventions are explicit.** The unnumbered sequence
   characterization of closedness on p.91 excludes length zero: otherwise
   every closed set would have to contain zero. At successor length the
   supremum is the last term; at positive limit length it is a limit point.
5. **Regressiveness ignores zero.** Definition 8.6 imposes `f(a) ∈ a` only
   for nonzero `a`. Fodor's proof must first remove the bounded zero case,
   rather than use the inequality there.
6. **Diagonal constructions are relative to the ambient carrier.** In
   particular, the empty initial intersection at diagonal index zero is the
   whole carrier. Ordinary empty-family intersections are likewise relative
   intersections, matching Chapter 7's `familyInter` convention.
7. **The trace comparison is restricted to stationary objects for
   well-foundedness.** Definition 8.18 explicitly requires stationary source
   and target. Lemma 8.19(i), written `A < Tr(A)`, therefore requires a
   stationary trace to be a statement within that domain; a trace can be
   empty (for example the countable-cofinality class). The unrestricted
   containment-mod-nonstationary relation can be defined as an auxiliary,
   but it is not well-founded on the empty class. The formal statement will
   preserve the stationary-domain qualification rather than assert an
   inconsistent extension.
8. **Exercise 8.5 uses closure below the supremum at limit length.** A bounded
   subset of omega one of nonzero limit order type cannot be closed in all
   of omega one while omitting its supremum. The source hint itself asks for
   a closed range of limit length whose supremum lies in `S`, before adjoining
   that endpoint at the next step. Thus the precise target is a continuous
   increasing enumeration of the requested length, with the range closed
   below its supremum; the endpoint extension is proved separately. This
   interpretation must be explained in the reader.
   The suggested union of blocks of lengths `alpha_n+1` need not itself
   have length `alpha`: for instance lengths `omega+n+1` tending to
   `omega*2` can sum to `omega^2`. The checked repair first constructs
   a closed set of sufficiently large order type, then takes its canonical
   initial segment of the requested length.
9. **Small-subset clubs use nonempty chains.** Definition 8.21's closure
   clause concerns nonempty increasing chains of length below `k`. Allowing
   an empty chain would force every club to contain the empty set and would
   contradict Exercise 8.15. Inclusion in these chains is non-strict.
   Directed families in Lemma 8.25 are also required to be nonempty; the
   empty family is otherwise a direct counterexample.
10. **Small-subset carriers are actual sets.** `P_k(A)` consists of subsets
    of `A` with cardinality less than `k`, reusing the established cardinal
    comparisons. The ambient assumptions are `k` regular uncountable and
    `|A| ≥ k`. The generalized constructions must carry the internal maps,
    family graphs, and closure hulls.
11. **Printed variable slips are corrected openly.** In Theorem 8.24 the
    ambient set is consistently `A` (the source alternates `lambda` and
    `A`), and the conclusion is `f(x)=a` for all `x ∈ T`, rather than the
    printed `for all a ∈ T`. On p.102 the projection applies to a family
    `X ⊆ P_k(B)`, not to one small subset `X ∈ P_k(B)`.
12. **Infinite-cardinal arithmetic context is retained.** The local GCH
    premise in Theorem 8.12 concerns infinite cardinals below the singular
    cardinal, as in Chapter 5; interpreting it for all finite cardinals would
    make the premise false. Lemma 8.14 must be proved in its general form,
    not counted complete from the omega-one example alone.
13. **Kueker's coding requires a usable pairing schedule.** The proof of
    8.28 uses lengths `n ≥ m` coding every pair `(k,m)` and reserves singleton
    input for the successor operation. These scheduling properties must be
    proved for the chosen internal coding; an arbitrary pairing bijection
    does not supply them automatically. The empty finite input is included.
14. The relative consistency remarks on pp.94, 103 and the later Part III
    reference are explanatory references to later work, not Chapter 8
    assertions to be claimed proved here.

15. **Lemma 8.11 zero boundary.** Every diagonal contains zero. The final
    containment in an arbitrary club therefore requires removing zero when
    that club omits it. The formal proof intersects the strict final segment
    above zero, which the theorem already assumes belongs to the filter.

16. **The first-inaccessible strong-limit example excludes omega.** The
    sentence on p.95 that all smaller strong limits are singular has a
    countable exception: omega is regular and strong limit. The pointwise
    statement concerns uncountable smaller strong limits, and the advertised
    singular-strong-limit club is obtained by intersecting the strong-limit
    club with the final segment above omega.

## Numbered definitions and results

| Item | Printed / PDF page | Exact mathematical obligation, paraphrased | Status |
|---|---|---|---|
| Definition 8.1 | 91 / 95 | For regular uncountable `k`, define closed unbounded subsets and stationary subsets meeting every club. | Checked: `ClosedUnbounded.lean` |
| Lemma 8.2 | 91 / 95 | The intersection of two clubs is club; construct an alternating increasing countable sequence for unboundedness. | Checked: `ClosedUnbounded.lean` |
| Theorem 8.3 | 92 / 96 | The intersection of fewer than `k` clubs is club, including the relative empty-family intersection. | Checked: `ClubIntersections.lean` |
| Lemma 8.4 | 92–93 / 96–97 | The diagonal intersection of a `k`-sequence of clubs is club. | Checked: `ClubIntersections.lean` |
| Corollary 8.5 | 93 / 97 | The club filter is closed under diagonal intersections of its members, with actual club witnesses selected. | Checked: `NormalFilters.lean` |
| Definition 8.6 | 93 / 97 | An ordinal-valued function on `S` is regressive when its value is below every nonzero argument. | Checked: `Stationary.lean` |
| Theorem 8.7 (Fodor) | 93 / 97 | Every regressive function on stationary `S ⊆ k` is constant with a value below `k` on some stationary `T ⊆ S`. | Checked: `Stationary.lean` |
| Lemma 8.8 | 94 / 98 | Every stationary subset of the cofinality-omega class splits into exactly `k` pairwise disjoint stationary sets whose union is the original set. | Checked: `StationaryPartitions.lean` |
| Lemma 8.9 | 94–95 / 98–99 | If stationary `S ⊆ k` consists of regular uncountable cardinals, the points `a ∈ S` at which `S ∩ a` is nonstationary in `a` form a stationary set. | Checked: `Nonreflection.lean` |
| Theorem 8.10 (Solovay) | 95 / 99 | Every stationary subset of regular uncountable `k` is the disjoint union of `k` stationary subsets. | Checked: `Solovay.lean` |
| Lemma 8.11 | 96 / 100 | Every normal proper filter on regular uncountable `k` containing all strict final segments contains every club. | Checked: `NormalFilters.lean` |
| Theorem 8.12 (Silver) | 96–97 / 100–101 | If singular `k` has uncountable cofinality and GCH holds below it, then its continuum is its cardinal successor. | Checked: `SilverTheorems.lean` |
| Theorem 8.13 (Silver) | 96–97 / 100–101 | SCH at all singular cardinals of cofinality omega implies SCH at all singular cardinals. | Checked: `SilverTheorems.lean` |
| Lemma 8.14 | 96–98 / 100–102 | For singular `k` of uncountable cofinality, assume every smaller cardinal's `cf(k)`-power is below `k`; a normal cofinal cardinal sequence with stationary many stages satisfying their local gimel-successor equality implies `k^(cf k)=k+`. | Checked: `SilverClosure.lean`, full general form |
| Lemma 8.15 | 97–99 / 101–103 | Under `aleph(a)^aleph(1) < aleph(omega1)` for each `a<omega1`, an eventually-disjoint family in the indicated product whose fibres have size at most `aleph(a+1)` stationarily often has size at most `aleph(omega1+1)`. Include the general-cofinality form needed by 8.14. | Checked: `SilverProducts.lean`, general and printed forms |
| Lemma 8.16 | 98 / 102 | With the same power hypothesis, if the product fibres have size at most `aleph(a)` stationarily often, the eventually-disjoint family has size at most `aleph(omega1)`. Include its general form. | Checked: `SilverFamilies.lean`, general and printed forms |
| Definition 8.17 | 99 / 103 | The trace of `S` consists of `a<k` of uncountable cofinality at which `S ∩ a` is stationary. | Checked: `Trace.lean` |
| Definition 8.18 | 99 / 103 | For stationary `S,T`, define `S<T` when almost every point of `T` belongs to the trace of `S`; almost every means modulo the nonstationary ideal. | Checked: `StationaryComparison.lean` |
| Lemma 8.19(i) | 99 / 103 | The trace lies above its source under the stated stationary-domain qualification. | Checked: `StationaryComparison.lean` |
| Lemma 8.19(ii) | 100 / 104 | The trace comparison is transitive. | Checked: `StationaryComparison.lean` |
| Lemma 8.19(iii) | 100 / 104 | Trace comparison is unchanged when either stationary argument is replaced modulo the nonstationary ideal. | Checked: `StationaryComparison.lean` |
| Theorem 8.20 (Jech) | 100 / 104 | The comparison of stationary classes is well-founded; the countable descending-chain contradiction must be connected to the actual well-founded relation. | Checked: `StationaryWellFounded.lean`, actual subset and quotient carriers |
| Definition 8.21 | 100 / 104 | Closed, unbounded, club, stationary, and club filter on the actual small-subset space `P_k(A)`, with nonempty chain closure. | Checked: `SmallSubsetClubs.lean`, reusing the exact Chapter 5 carrier |
| Theorem 8.22 (Jech) | 101 / 105 | The club filter on `P_k(A)` is `k`-complete; prove clubs' small intersection property first. | Checked: `SmallSubsetIntersections.lean`, actual interleaving-chain construction |
| Lemma 8.23 | 101 / 105 | The diagonal intersection, indexed by elements of `A`, of clubs on `P_k(A)` is club. | Checked: `SmallSubsetNormality.lean`, with exact eventual-chain closure and internal selection |
| Theorem 8.24 (Jech) | 101 / 105 | A choice-like function on stationary `S ⊆ P_k(A)`, taking values in each nonempty argument, is constant on a stationary subset. | Checked: `SmallSubsetNormality.lean`, with exact eventual-chain closure and internal selection |
| Lemma 8.25 | 101–102 / 105–106 | A closed set contains the union of each nonempty directed subfamily of size less than `k`. | Checked: `DirectedHulls.lean`, `DirectedChains.lean`, and `SmallSubsetDirectedUnions.lean` |
| Lemma 8.26 | 102 / 106 | Every club on `P_k(A)` contains the closure-point set of some actual map from finite subsets of `A` to `P_k(A)`. | Checked: `FiniteSubsetTools.lean`, `SmallSubsetClosure.lean`, and `SmallSubsetBasis.lean` |
| Theorem 8.27(i) (Menas) | 102 / 106 | For `A ⊆ B` of the stated sizes, projection of a stationary subset of `P_k(B)` to `A` is stationary. | Checked: `SmallSubsetProjections.lean`, including actual projection/lift carriers and the exact closure-point projection identity |
| Theorem 8.27(ii) (Menas) | 102 / 106 | Lifting a stationary subset of `P_k(A)` to `P_k(B)` preserves stationarity. | Checked: `SmallSubsetProjections.lean`, including actual projection/lift carriers and the exact closure-point projection identity |
| Theorem 8.28 (Kueker) | 102–103 / 106–107 | Every club of countably infinite subsets of `A` contains all countably infinite sets closed under one finite-arity operation `F:[A]^{<omega}→A`. | Checked: `KuekerBasis.lean`, including the countable ambient boundary; support, arity and operation graphs in `FiniteSupportExtensions.lean`, `KuekerArity.lean`, and `KuekerOperation.lean` |

## Numbered equations and proof constructions

| Number | Printed / PDF page | Construction or identity | Status |
|---|---|---|---|
| (8.1) | 91 / 95 | A strictly increasing omega-sequence alternating between two clubs above a prescribed point; its supremum lies in both. | Checked via the paired-step internal omega iteration in `IsClub.inter`; intermediate points are explicit. |
| (8.2) | 92 / 96 | A sequence through a decreasing club family, each value above the supremum of its predecessors, with bounded supremum. | Checked: `ClubThreads.lean` |
| (8.3) | 92 / 96 | Actual diagonal intersection `{x<k : for every a<x, x∈X_a}`. Prove the tail-trimming and ordinary-intersection identities stated immediately after it. | Checked: `ClubIntersections.lean` |
| (8.4) | 94 / 98 | Actual cofinality class `E^k_l = {a<k : cf(a)=l}`. | Checked: `Stationary.lean` |
| (8.5) | 94 / 98 | The stationary tails of a fixed coordinate in selected omega-cofinal sequences, used for splitting. | Checked: `StationaryPartitions.lean` |
| (8.6) | 95 / 99 | The corresponding stationary coordinate tails for selected continuous sequences at regular-cardinal stages. | Checked: `Solovay.lean` |
| (8.7) | 96 / 100 | Normality of a filter as closure under diagonal intersections of a `k`-indexed family of its members. | Checked: `NormalFilters.lean` |
| (8.8) | 97 / 101 | The stationary set of coordinates where the product fibre has cardinality at most the next aleph. | Checked: `SilverProducts.lean` |
| (8.9) | 98 / 102 | The stationary set where the fibre cardinality is at most the current aleph. | Checked: `SilverFamilies.lean` |
| (8.10) | 99 / 103 | The ultrafilter comparison of product functions by the set of coordinates on which one value is smaller. Prove the resulting linear ordering on the eventually-disjoint family. | Checked: `SilverProducts.lean` |

## Unnumbered mathematical obligations

| Printed / PDF page | Obligation | Status |
|---|---|---|
| 91 / 95 | Positive ordinal limit points and the equivalence between closedness and closure under suprema of nonempty short increasing sequences. | Checked: `ClosedUnbounded.lean` |
| 91 / 95 | Clubs have the finite-intersection property; the upward closure of clubs is an actual proper filter. | Checked: `NormalFilters.lean` |
| 92 / 96 | The limit ordinals below `k` form a club; limit points of every unbounded subset form a club. | Checked: `ClosedUnbounded.lean` |
| 92 / 96 | Bounded normal maps `k→k` have club ranges; every club has a unique increasing continuous enumeration with domain `k`. | Checked: `ClubEnumerations.lean` |
| 93 / 97 | The nonstationary sets form the dual ideal, `k`-complete and closed under actual diagonal unions. | Checked: `NormalFilters.lean` |
| 93 / 97 | The quotient `P(k)/INS` is a `k`-complete Boolean algebra and is in fact `k+`-complete. Diagonal intersection/union represent the bounds of `k`-sized families. Different enumerations of the same family give equivalent diagonals. | Checked: `StationaryQuotient.lean` |
| 94 / 98 | Every `E^k_l` for infinite regular `l<k` is stationary. | Checked: `Stationary.lean` |
| 94 / 98 | The club filter is not an ultrafilter under AC; stationary sets with stationary complements exist, with the distinction between `k=omega1` and `k>omega1` explained. | Checked: `StationaryExamples.lean` |
| 94 / 98 | Generalize 8.8 to regular `l<k`; then split stationary subsets of singular ordinals by pressing down the cofinality. | Checked: `StationaryPartitions.lean` |
| 95–96 / 99–100 | Cardinal, limit-cardinal, and strong-limit-cardinal classes below an inaccessible cardinal are club. Analyze the least and early-indexed inaccessible cases. | Checked: `CardinalClubs.lean`, `Mahlo.lean`, `MahloIndices.lean` |
| 95–96 / 99–100 | Define Mahlo and weakly Mahlo cardinals; derive stationarily many (weakly) inaccessibles and the corresponding enumeration consequences. | Checked: `Mahlo.lean`, `MahloIndices.lean` |
| 96 / 100 | Normal ideals are dual to normal filters; club filters contain complements of bounded sets and are the least normal filters containing final segments. | Checked: `NormalFilters.lean` |
| 97 / 101 | Eventually-disjoint functions and families are defined using one tail of the actual ordinal domain for each pair. | Checked: `SilverFamilies.lean` |
| 97–98 / 101–102 | The truncation map from `k^(cf k)` into an eventually-disjoint product family is an actual injection; verify the stationary coordinate estimates needed by 8.14. | Checked: `SilverProfiles.lean`, `SilverClosure.lean` |
| 98 / 102 | Fodor gives bounded restrictions on stationary sets; count the possible pairs of stationary domain and bounded restriction in 8.16. | Checked: `SilverFamilies.lean` |
| 99 / 103 | Extend clubs, stationarity, and filter completeness to arbitrary ordinals of uncountable cofinality. Stationarity corresponds under every continuous increasing cofinal map from the cofinality. | Checked: `NormalCofinalSequences.lean`, `GeneralOrdinalClubs.lean` |
| 99 / 103 | The trace operation and comparison descend modulo the nonstationary ideal; `E^k_l < E^k_m` for regular `l<m<k`. | Checked: `TraceQuotient.lean` and `TraceCofinality.lean` |
| 100 / 104 | Construct stationary-set order/rank and cardinal order/height from the proved well-founded relation, with the displayed rank recursion equations. Define the omega and general limit-ordinal conventions. | Checked: `StationaryRanks.lean`, including independent quotient ranks and equal quotient height |
| 100 / 104 | Verify rank examples `o(E^k_omega)=0`, `o(E^k_omega1)=1`, `o(aleph1)=1`, and `o(aleph2)=2` where their ambient hypotheses hold. | Checked: `StationaryRanks.lean` and `StationaryRankCardinals.lean` |
| 101 / 105 | Bijections of ambient sets transport small-subset spaces, clubs, and stationary sets. | Checked: `SmallSubsetTransport.lean`, including actual point-space bijections, two-way club/stationary equivalences, and finite-operation conjugation |
| 101 / 105 | `k ⊆ P_k(k)` is club, and restricting the generalized club filter to it gives the ordinary club filter. | Checked: `SmallSubsetOrdinalClubs.lean`, including equivalence of the club notions on ordinal points and the exact filter trace |
| 101 / 105 | Actual generalized diagonal intersection `{x∈P_k(A) : for every a∈x, x∈X_a}`. | Checked: `SmallSubsetNormality.lean` |
| 102 / 106 | Finite-subset closure-point sets are club; construct least closure hulls and show these sets form a basis for the club filter. | Checked: `SmallSubsetClosure.lean` and `SmallSubsetBasis.lean`, including leastness and the finite-support decomposition |
| 102 / 106 | Define projection/lifting on actual families; lift clubs to clubs and show projections of clubs contain clubs. Verify the closure-point projection identity used in 8.27. | Checked: `SmallSubsetProjections.lean` |
| 102–103 / 106–107 | Exact-countable small-subset club convention, operation closure, and the internally coded schedule used in 8.28. | Checked: `CountableSubsetClubs.lean`, `KuekerArity.lean`, `KuekerOperation.lean`, `KuekerBasis.lean`; exact ambient renaming in `SmallSubsetTransport.lean` |
| 104 / 108 | Define normality of a filter on `P_k(A)` including fineness (all membership cones belong to the filter), and define positivity by the complement. | Checked: `SmallSubsetFilters.lean`, including equivalence with positive pressing down and exact club-filter positivity |
| 104 / 108 | Every operation on finite subsets has a countable closed set, explaining why the one-operation basis does not extend verbatim above omega one. | Checked: `SmallSubsetSizeExamples.lean` under the standing large-ambient-set hypothesis |

## Exercise register

| Exercise | Printed / PDF page | Full obligation, paraphrased | Status |
|---|---|---|---|
| 8.1 | 103 / 107 | Fixed points of a normal self-map of the ambient regular uncountable cardinal form a club. | Checked: `ClubEnumerations.lean` |
| 8.2 | 103 / 107 | Closure points `{a<k : f``a ⊆ a}` of every actual function `f:k→k` form a club. | Checked: `ClosurePoints.lean` |
| 8.3 | 103 / 107 | Intersecting a stationary set with a club preserves stationarity. | Checked: `Stationary.lean` |
| 8.4 | 103 / 107 | For nonstationary `X`, construct an ordinal-valued regressive function on `X` whose every bounded-value inverse image is bounded. Use the supremum of the avoiding club below each argument and treat zero explicitly. | Checked: `ClosurePoints.lean` |
| 8.5 | 103 / 107 | Every stationary subset of omega one contains continuous increasing ranges of every countable ordinal length, with the closure/endpoint convention stated above; prove the stronger arbitrarily-high placement used in the hint. | Checked: `ClosedRangeTools.lean` and `StationaryCountableRanges.lean`; exact continuous ranges, globally closed successor lengths, limit supremum in S, and arbitrary starting bound |
| 8.6 | 103 / 107 | The least inaccessible cardinal which is its own inaccessible index is not Mahlo. Construct the regressive index assignment. | Checked: `MahloIndices.lean` |
| 8.7 | 104 / 108 | An unbounded class of smaller strong limits upgrades a limit cardinal to strong limit, weakly inaccessible to inaccessible, and weakly Mahlo to Mahlo. All three implications. | Checked: `Mahlo.lean` |
| 8.8 | 104 / 108 | A `k`-complete ideal on `k` is normal iff every regressive function on a positive set is constant on a positive subset. Both directions and actual witnessing functions. | Checked: `NormalFilterExercises.lean` |
| 8.9 | 104 / 108 | No normal nonprincipal filter exists on omega, using the predecessor regressive function. | Checked: `NormalFilterExercises.lean` |
| 8.10 | 104 / 108 | A singular cardinal carries no proper normal ideal containing all its bounded subsets. | Checked: `NormalFilterExercises.lean` |
| 8.11(i–iv) | 104 / 108 | Trace is monotone, preserves binary union, satisfies `Tr(Tr S)⊆Tr S`, and preserves equivalence modulo nonstationarity. | Checked: `Trace.lean` |
| 8.12 | 104 / 108 | Compute `Tr(E^k_l) = {a<k : cf a ≥ l+}` for infinite regular `l<k`. | Checked: `TraceCofinality.lean`, with exact local general-ordinal criterion |
| 8.13 | 104 / 108 | If regular `l<k` is the `a`-th infinite regular cardinal, the stationary order of `E^k_l` is `a`. Make the enumeration convention explicit. | Checked: `StationaryRankCofinality.lean`, including every stationary subset of the fixed-cofinality class |
| 8.14 | 104 / 108 | `o(k)≥k` iff `k` is weakly inaccessible; `o(k)≥k+1` iff `k` is weakly Mahlo. The second successor is ordinal addition by one. | Checked: `StationaryRankCardinals.lean` |
| 8.15 | 104 / 108 | Every upper cone above a fixed member of `P_k(A)` is club. | Checked: `SmallSubsetClubs.lean` |
| 8.16 | 104 / 108 | A finite-subset-valued choice map on a positive set for a normal `k`-complete fine filter is constant on a positive subset. | Checked: `SmallSubsetFilterExercises.lean`, with actual finite-value selectors, positive size fibres, and the proved closure basis |
| 8.17 | 104 / 108 | Every normal `k`-complete fine filter on `P_k(A)` contains every club; use the closure basis and finite-subset pressing down. | Checked: `SmallSubsetFilterExercises.lean`, with actual finite-value selectors, positive size fibres, and the proved closure basis |
| 8.18 | 104 / 108 | For `k>omega1`, the members of `P_k(A)` of cardinality at least aleph one form a club; contrast with countable closure hulls of one operation. | Checked: `SmallSubsetSizeExamples.lean`, including a countably infinite closed hull and the no-single-operation-basis obstruction |
| 8.19 | 104 / 108 | `{x∈P_k(lambda) : x∩k ∈ k}` is club. The intersection must be an ordinal, not just a small subset of `k`. | Checked: `SmallSubsetOrdinalClubs.lean`, for every ambient set containing k |

## Dependency-ordered implementation plan

The completed cumulative reader is recorded by the local
`chapter08-complete-manifest.json` and `chapter08-complete-render-report.json`
in `tmp/chapter08_inventory`. Its 54 modules contain 631 public declarations;
strict rendering verifies exact source-byte coverage, all nineteen visible
exercise statements, folded solutions, declaration metadata, and protected
mathematical notation. The historical module covers every attribution on
printed p.105, as well as the earlier explanatory consistency pointers.
Those pointers remain attributed source context, rather than additional
formal consistency theorems.

1. **`ClosedUnbounded.lean`**: actual limit-point, closedness, club and
   stationary predicates; basic ordinal and supremum characterizations;
   tails; club intersection and limit-point constructions. Reuse
   `IsCofinalSubset`, `ordinalLeast`, and canonical omega iteration.
2. **`ClubIntersections.lean`**: small indexed intersections, exact relative
   family intersections, diagonal intersection/union, equations (8.1)–(8.3).
   Canonical least ordinal choices keep the club construction independent of
   arbitrary set Choice where possible.
3. **`Stationary.lean`**: stationary intersection/tail facts, regressive
   graphs, Fodor, cofinality classes, Exercises 8.2–8.4. Actual selected club
   families use the explicit Chapter 5 choice API.
4. **`ClubEnumerations.lean`**: normal maps on an ordinal domain, club ranges,
   unique normal enumeration, fixed-point clubs, extension to arbitrary
   uncountable cofinality, and Exercise 8.1.
5. **`NormalFilters.lean`**: Chapter 7 filter/ideal bridge, club filter and
   nonstationary ideal, normality/completeness, quotient diagonal bounds,
   Lemma 8.11 and Exercises 8.8–8.10.
6. **Stationary splitting and Mahlo modules**: Lemmas 8.8–8.9, Solovay,
   inaccessible club classes, Mahlo definitions and Exercises 8.6–8.7;
   countable closed ranges for Exercise 8.5.
7. **Silver modules**: bounded stationary restrictions, eventual-disjoint
   families, ultrafilter comparison, full generalized 8.14–8.16, then
   Theorems 8.12–8.13. These depend on Chapter 7 ultrafilter extension.
8. **Trace and rank modules**: 8.17–8.20 and Exercises 8.11–8.14, with actual
   well-founded rank supplied by Chapter 6 and the stationary-domain boundary
   stated explicitly.
9. **Small-subset club modules**: 8.21–8.28 and Exercises 8.15–8.19, with
   cardinality-preserving transports, closure hulls, directed unions,
   projection/lifting, and the explicit Kueker schedule.

No later group is counted complete from the successful compilation of an
earlier definition or a special-case theorem. This inventory is local to
Chapter 8; root owns central chapter manifests, progress tracking, and release
integration.
