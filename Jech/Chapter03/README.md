# Chapter 3 — Cardinal Numbers

## Source and verification convention

The supplied edition contains this chapter on printed **pp. 27–35**,
one-based PDF **pp. 36–44**. All nine pages have been rendered and visually
inspected; the inventory below was checked against those images as well as
the extracted text. Negation strokes, exponent towers, subscripts, and the
orientation of function spaces are particularly easy to lose in extraction.

There are eleven numbered theorems/lemmas, equations (3.1)–(3.14), sixteen
exercises (several with numbered subparts), and unnumbered definitions and
observations. Every mathematical inventory entry below has a checked proof;
independence and historical remarks are explicitly identified exposition.
The Lean files remain the canonical textbook source; visible statements,
folded proofs/solutions, and independently expandable formal material follow
the approved Chapter 1 convention.

Every carrier, ordinal, cardinal witness, relation graph, function, and
indexed family is an element of the same ConLeche universe `V`. Cardinal
comparison for arbitrary sets is first expressed by internal injections and
bijections. A cardinal representative is introduced for a set with a proved
well-orderability witness. The stronger ambient interface does not justify
silently treating every displayed power set as well-orderable in arguments
whose point is to avoid Choice.

## Source hierarchy

| Heading | Printed pages | PDF pages |
| --- | --- | --- |
| Cardinality | 27–29 | 36–38 |
| Alephs | 29–30 | 38–39 |
| The Canonical Well-Ordering of α × α | 30–31 | 39–40 |
| Cofinality | 31–33 | 40–42 |
| Exercises | 34–35 | 43–44 |
| Historical Notes | 35 | 44 |

## Numbered results

| Item | Page / PDF | Exact mathematical obligation | Status |
| --- | --- | --- | --- |
| Theorem 3.1, Cantor | 27–28 / 36–37 | For every set X, an injection X→P(X) exists and no bijection X→P(X) exists. Prove the stronger diagonal failure of every proposed surjection. | Checked in `CardinalRelations.lean`: `cantor_diagonal`, `singleton_isInjection`, `cantor` |
| Theorem 3.2, Cantor–Bernstein | 28 / 37 | Two internal injections A→B and B→A yield an internal bijection A→B, without a mathematical Choice assumption. Include the source's nested-set construction or a proved correspondence to it. | Checked in `CardinalRelations.lean`: `bernstein_sandwich`, `iteration_difference`, `cantor_bernstein` |
| Lemma 3.3 | 28 / 37 | P(A) is bijective with the internal function set from A into 2, by characteristic functions. Prove the two directions and inverse correspondence. | Checked in `CardinalOperations.lean`: `powerSet_equinumerous_binaryFunctions` with both inverse identities |
| Lemma 3.4(i) | 29–30 / 38–39 | Above each ordinal is a cardinal. Construct the Hartogs ordinal h(X) by bounding all well-orderings of subsets of X, prove minimal non-embeddability and cardinalhood, then specialize to ordinals. | Checked in `Hartogs.lean`: bounded carrier/relation codes, exact `mem_hartogs_iff`, non-embeddability, leastness, cardinalhood, and cardinal-above theorem |
| Lemma 3.4(ii) | 30 / 39 | The supremum of any set of cardinals is a cardinal, including the empty-set convention. | Checked in `Hartogs.lean`: `cardinal_sup`, including the empty case |
| Theorem 3.5 | 30–31 / 39–40 | Every infinite well-orderable cardinal κ satisfies κ·κ=κ. Construct the canonical pairing bijection and prove its restriction has range exactly κ. | Checked in `CanonicalPairing.lean`: `canonicalSquareType_infinite_cardinal`, `infinite_cardinal_square` |
| Lemma 3.6 | 31 / 40 | For each nonzero limit ordinal α, cf(cf α)=cf α; composition of internal cofinal sequences supplies the key inequality. | Checked in `Cofinality.lean`: `cofinality_idempotent` |
| Lemma 3.7(i) | 31–32 / 40–41 | A cofinal subset of a nonzero limit α has order type at least cf α. | Checked in `Cofinality.lean`: `cofinality_le_orderType` |
| Lemma 3.7(ii) | 32 / 41 | A nondecreasing sequence of ordinals strictly below α, indexed by a nonzero limit γ and with supremum α, satisfies cf γ=cf α. Construct the increasing subsequences needed in both directions. | Checked in `Cofinality.lean`: `cofinalMap_increasing_refinement`, `cofinality_eq_of_nondecreasing` |
| Lemma 3.8 | 32 / 41 | The cofinality of a nonzero limit ordinal is an infinite regular cardinal. Give the argument converting a non-cardinal domain to a shorter cofinal sequence. | Checked in `Cofinality.lean`: `cofinality_isCardinal`, `cofinality_regular` |
| Lemma 3.9(i) | 32 / 41 | For an infinite cardinal κ, any X⊆κ with cardinality below cf κ is bounded in κ. | Checked in `Cofinality.lean`: `small_subset_bounded` |
| Lemma 3.9(ii) | 32 / 41 | If λ<cf κ and f:λ→κ, its range is bounded. Consequently each unbounded subset of a regular κ has cardinality κ. | Checked in `Cofinality.lean`: `small_domain_bounded`, `regular_unbounded_equinumerous` |
| Lemma 3.10 | 32–33 / 41–42 | An infinite cardinal κ is singular iff it is the union of a family of λ<κ subsets, each of size below κ, for some cardinal λ. The least such cardinal λ equals cf κ. Include the explicit injection into λ×β in the reverse proof. | Checked in `Cofinality.lean`: `ordinal_cover_injection`, `singular_iff_small_cover`, `cofinality_least_small_cover` |
| Theorem 3.11 | 33 / 42 | For every infinite cardinal κ, κ<κ^(cf κ). The diagonal argument must use a set-coded cofinal sequence and choose the least omitted ordinal at each coordinate. | Checked in `Cofinality.lean`: `cofinal_diagonal`, `cardinal_lt_power_cofinality` |

## Equations and unnumbered obligations

| Locator | Required content | Status |
| --- | --- | --- |
| (3.1) | Equinumerosity is existence of an internal bijection; prove reflexivity, symmetry, and transitivity. | Checked in `CardinalRelations.lean`: `EquinumerousSets` and its equivalence laws |
| Finite-cardinal agreement | Two natural ordinals are equinumerous iff equal; recover the Chapter 1 finite-set definition and finite cardinal representatives. | Checked in `FiniteCardinals.lean`: `naturals_equinumerous_iff_eq`, `cardinalOf_eq_finite_size`, `finiteSet_iff_cardinalOf_mem_omega` |
| (3.2) | Cardinal comparison is existence of an injection; strict comparison is injection plus failure of equinumerosity. Prove transitivity, representative independence, and the partial-order consequences of Cantor–Bernstein. | Checked in `CardinalRelations.lean`: comparison transport, Cantor–Bernstein, and strict transitivity |
| (3.3) | Cardinal sum by a disjoint union, product by ordered pairs, and exponentiation by the internal function set. Prove invariance under all choices of representatives. | Checked in `CardinalOperations.lean`: all three representative-independent carriers and disjoint-union correspondence |
| (3.4) | Addition and multiplication are associative and commutative; multiplication distributes over addition. Witness the identities by set-coded bijections. | Checked in `CardinalOperations.lean`: sum/product commutativity, associativity, and both distributive bijections |
| (3.5) | (κ·λ)^μ=κ^μ·λ^μ, via coordinate functions. | Checked: `cardinalPower_product` |
| (3.6) | κ^(λ+μ)=κ^λ·κ^μ, via restrictions to disjoint summands. | Checked: `cardinalPower_sum` |
| (3.7) | (κ^λ)^μ=κ^(λ·μ), via currying/uncurrying. | Checked: `cardinalPower_power` |
| (3.8) | κ≤λ implies κ^μ≤λ^μ by postcomposing with an injection. | Checked: `cardinalPower_mono_base` |
| (3.9) | 0<λ≤μ implies κ^λ≤κ^μ. Handle empty bases and use an explicit extension mechanism; the positive domain hypothesis matters. | Checked: `cardinalPower_mono_exponent`, with an explicit default taken from the original function |
| (3.10) | κ^0=1, 1^κ=1, and 0^κ=0 for κ>0. | Checked: `cardinalPower_zero`, `cardinalPower_one_base`, `cardinalPower_zero_base` |
| Initial ordinals | Define cardinal ordinals as ordinals not equinumerous with a smaller ordinal. A well-orderable set has a unique least equinumerous ordinal. Prove it is a cardinal. | Checked in `InitialOrdinals.lean`: `IsCardinal`, `least_ordinal_cardinality`, `cardinal_exists_unique`, `cardinalOf_eq_iff` |
| First infinite cardinal | ω is a cardinal, is the least infinite cardinal, and every infinite cardinal is a limit ordinal. | Checked in `FiniteCardinals.lean`: `omega_isCardinal`, `omega_subset_infinite_cardinal`, `infinite_cardinal_isLimit` |
| (3.11), Hartogs | h(X) is the least ordinal that cannot inject into X; the set of relevant order types is obtained by Replacement over a bounded set of relations on subsets of X. | Checked in `Hartogs.lean`: internal bounded code set, exact order-type image, and minimal non-embeddability |
| Cardinal successor | Define and prove existence/minimality of the least cardinal strictly above a given ordinal. Distinguish it from ordinal successor. | Checked in `Hartogs.lean`: `cardinalSuccessor`, cardinalhood, strict increase, minimality, uniqueness, and monotonicity |
| Aleph enumeration | Define aleph(0)=ω, aleph(α+1)=the cardinal successor of aleph(α), and nonzero-limit suprema. Prove normality, cardinal-valuedness, and coverage of all infinite cardinals. | Checked in `Alephs.lean`: recursion equations, `aleph_unique`, `aleph_normal`, `aleph_range_iff` |
| Countability terminology | Countable means equinumerous with ω; at most countable means finite or countable; uncountable means infinite and not countable. Connect these to injections into ω. | Checked in `Countability.lean`: `CountableSet`, `AtMostCountable`, `UncountableSet`, `atMostCountable_iff_cardinalLE_omega` |
| Successor/limit cardinals | Introduce the index-based distinction for alephs, including the separate first infinite cardinal convention. | Checked in `Alephs.lean`: `IsSuccessorCardinal`, `IsLimitCardinal`, `infinite_cardinal_successor_or_limit`, `omega_isLimitCardinal` |
| (3.12), canonical pair order | Compare ordinal pairs first by the maximum coordinate, then by first coordinate, then second. Prove class linearity, least elements of nonempty subsets/classes under a set bound, and that all predecessor classes are sets. | Checked in `CanonicalPairing.lean`: `CanonicalPairOrder`, `canonicalPairOrder_square`, `canonicalPairOrder_class_least`, `canonicalPredecessors` |
| Canonical square segments | α×α is exactly the segment cut at (0,α). | Checked in `CanonicalPairing.lean`: `canonicalPredecessors_zero_pair`, `canonicalSquareType_eq_gamma_cut` |
| (3.13), Γ | The order type of a pair's predecessor set gives a class order isomorphism from ordinal pairs onto ordinals. Prove surjectivity, injectivity, order equivalence, and bounded internal graph restrictions. | Checked in `CanonicalPairing.lean`: `canonicalGamma_order_iff`, `canonicalGamma_injective`, `canonicalGamma_surjective`, `canonicalGammaMap_isomorphism` |
| γ(α)=Γ(α×α) | Its value is an ordinal; γ is normal and γ(α)≥α. Prove γ(ω)=ω and arbitrarily large fixed points. | Checked in `CanonicalPairing.lean`: `canonicalSquareType_normal`, `canonicalSquareType_extensive`, `canonicalSquareType_omega`, `canonicalSquareType_arbitrarily_large_fixed` |
| (3.14) | For infinite cardinals κ,λ, their sum and product equal max(κ,λ). | Checked in `CanonicalPairing.lean`: `infinite_cardinal_sum_product` |
| Cofinality definitions | Internal increasing cofinal sequences, cofinal subsets, least cofinal length, cf α≤α, and nonzero-limit domain hypotheses. | Checked in `Cofinality.lean`: cofinal predicates, `cofinality_spec`, `cofinality_isLimit`, `cofinality_le` |
| Cofinality examples | cf(ω+ω)=ω and cf(aleph(ω))=ω. | Checked in `CofinalityExamples.lean`: `cofinality_omega_add_omega`, `cofinality_aleph_omega` |
| Regular/singular | Define the two cases for infinite cardinals and prove their exhaustiveness. | Checked in `Cofinality.lean`: `IsRegularCardinal`, `IsSingularCardinal`, `infinite_cardinal_regular_or_singular` |
| Arbitrarily large singulars | aleph(α+ω) is singular and has cofinality ω. | Checked in `CofinalityExamples.lean`: `aleph_add_omega_singular`, `arbitrarily_large_singular_cardinals` |
| Exponent corollaries | κ<λ^κ for λ>1 (with the appropriate nontrivial κ boundary); κ^λ>κ for λ≥cf κ when κ is infinite. | Checked in `CardinalOperations.lean`: `cardinal_lt_binary_power`, `cardinal_lt_power_of_ordinal_base`, `cardinal_lt_self_power`; `Cofinality.lean`: `cardinal_lt_power_of_cofinality_le` |
| Weak inaccessibility | Define uncountable regular limit cardinals; prove such a cardinal is a fixed point of the aleph enumeration. No large-cardinal existence is inferred from the ambient universe tower. | Checked in `CofinalityExamples.lean`: `IsWeaklyInaccessible`, `weaklyInaccessible_aleph_fixed`; existence/independence remarks remain exposition |
| Least aleph fixed point | Construct the least fixed point by ω iteration from ω and prove cofinality ω. | Checked in `CofinalityExamples.lean`: `leastAlephFixed_iteration`, `leastAlephFixed_spec`, `cofinality_leastAlephFixed`, `leastAlephFixed_singular` |
| Projection terminology | B is a projection of A iff there is a surjection A→B; equivalence with a partition of A equinumerous with B. An injection of a nonempty B into A gives a surjection back. Clearly distinguish the converse's Choice requirement. | Checked in `Projections.lean`: `ProjectsOnto`, `projectsOnto_iff_partition`, `projectsOnto_of_cardinalLE`, `cardinalLE_of_projectsOnto_with_choice` |
| Dedekind finiteness | Define absence of a bijection to a proper subset; finite implies Dedekind finite; ω is Dedekind infinite; any set containing a countable subset is Dedekind infinite. | Checked in `Dedekind.lean`: finiteness predicates, `finiteSet_dedekindFinite`, `omega_dedekindInfinite`, `dedekindInfinite_iff_countable_subset` |
| Historical notes | Source-based context for Cantor, Bernstein, Dedekind, Hessenberg, and Hausdorff, without inventing bibliographical claims beyond the supplied text. | Checked in `HistoricalNotes.lean`: source-based narrative with explicit metamathematical boundaries |

## Complete exercise register

| Exercise | Full task | Status |
| --- | --- | --- |
| 3.1(i) | A subset of a finite set is finite. | Checked in `FiniteCardinals.lean`: `finiteSet_subset` |
| 3.1(ii) | A union of a finite set of finite sets is finite. | Checked in `FiniteCardinals.lean`: `finiteSet_sUnion` |
| 3.1(iii) | The power set of a finite set is finite. | Checked in `FiniteCardinals.lean`: `finiteSet_power` |
| 3.1(iv) | A function's image of a finite set is finite. | Checked in `FiniteCardinals.lean`: `finiteSet_image`, `finiteSet_directImage` |
| 3.2(i) | A subset of a countable set is at most countable. | Checked in `Countability.lean`: `countable_subset_atMostCountable` |
| 3.2(ii) | The union of a nonempty finite family of countable sets is countable. Include the empty-family boundary explicitly. | Checked in `Countability.lean`: `atMostCountable_finite_sUnion`, `countable_nonempty_finite_sUnion`, `empty_union_countability` |
| 3.2(iii) | An image of a countable set is at most countable. | Checked in `Countability.lean`: `countable_directImage_atMostCountable` |
| 3.3 | The internal Cartesian product ω×ω is countable. The source suggests the finite-arithmetic pairing map 2^m(2n+1)−1. | Checked in `Countability.lean`: `omega_square_countable`, using the already proved canonical pairing instead of the suggested arithmetic formula |
| 3.4(i) | The set of all finite sequences of natural numbers is countable. | Checked in `Countability.lean`: `finiteSequences_omega_countable` |
| 3.4(ii) | The set of all finite subsets of a countable set is countable. | Checked in `Countability.lean`: `finiteSubsets_countable` |
| 3.5 | The canonical order type Γ(α×α) is at most the ordinal power ω^α. | Checked in `CanonicalPairing.lean`: `canonicalSquareType_le_omegaPower` |
| 3.6 | Well-order the class of all finite ordinal sequences so that sequences in every infinite initial ordinal form an initial segment of that same order type. The global class and its bounded set restrictions must be distinguished. | Checked in `FiniteSequenceOrders.lean`: `finiteOrdinalSequenceOrder_class_least`, `mem_finiteSequencePredecessors`, `aleph_finiteSequences_initialSegment` |
| 3.7 | A projection of aleph(α) has cardinality at most aleph(α), without using a selector on arbitrary fibres: choose least ordinal preimages. | Checked in `OrdinalSelections.lean`: `ordinalSection_isInjectionFrom`; `Projections.lean`: `ProjectsOnto.cardinalLE_of_ordinal` |
| 3.8 | The finite subsets of aleph(α) have cardinality aleph(α). Use the finite-sequence projection and an injection back. | Checked in `FiniteSequenceOrders.lean`: `aleph_finiteSubsets` |
| 3.9 | A surjection A→B induces an injection P(B)→P(A) by inverse image. | Checked in `Projections.lean`: `inverseImage_power_injection`, `ProjectsOnto.power_cardinalLE` |
| 3.10 | The next initial ordinal is a projection of the power set of the preceding initial ordinal. Code well-orders, take their order types, and use the infinite-square bijection. | Checked in `Projections.lean`: reflexive well-order coding, `power_square_projectsOnto_hartogs`, `power_projectsOnto_cardinalSuccessor` |
| 3.11 | aleph(α+1)<2^(2^aleph(α)); preserve both levels of cardinal exponentiation. | Checked in `Projections.lean`: `cardinalSuccessor_lt_double_power`, `cardinalSuccessor_lt_double_exponent` |
| 3.12 | For an uncountable limit cardinal aleph(α), cf(aleph(α))=cf α; exhibit a cofinal sequence of smaller cardinals of length cf α. | Checked in `CofinalityExamples.lean`: `exercise_3_12`, including its internal cardinal-valued cofinal sequence |
| 3.13 (ZF) | The initial ordinal ω₂ is not a countable union of countable sets. Preserve the intended absence of a Choice argument; use order types and a surjection from ω×α as in the source. | Checked in `CofinalityExamples.lean`: `exercise_3_13`, allowing even finite or empty covering sets |
| 3.14 | A set is Dedekind infinite iff it contains a countable subset. Build the distinct orbit of a point missing from an injective endomorphism's range. | Checked in `Dedekind.lean`: `dedekindInfinite_iff_countable_subset` |
| 3.15(i) | Unions and products of two Dedekind finite sets are Dedekind finite. | Checked in `Dedekind.lean`: `DedekindFinite.binUnion`, `DedekindFinite.prod` |
| 3.15(ii) | The set of finite injective sequences in a Dedekind finite set is Dedekind finite. | Checked in `Dedekind.lean`: `DedekindFinite.finiteInjectiveSequences` |
| 3.15(iii) | The union of a disjoint Dedekind finite family of Dedekind finite sets is Dedekind finite. Disjointness is essential to the source statement. | Checked in `Dedekind.lean`: `DedekindFinite.disjoint_sUnion` |
| 3.16 | If A is infinite, P(P(A)) is Dedekind infinite. Use the distinct families of subsets of each finite cardinality. | Checked in `Dedekind.lean`: `subsetsOfSize_isInjection`, `InfiniteSet.double_power_dedekindInfinite` |

## Corrections and foundational boundaries

1. **Exercise 3.2(ii) needs a nonempty family for “countable”.** The book
   defines countable as cardinality exactly aleph zero. The empty union is
   empty, hence only at most countable. Prove the general at-most-countable
   version and the countable version with a nonempty family.
2. **Cofinality here concerns nonzero limit ordinals.** The chapter's nearby
   statements sometimes abbreviate this to “limit ordinal”. Zero must not be
   silently admitted to conclusions calling the cofinality an infinite regular
   cardinal. An optional totalized cofinality definition must not obscure the
   actual hypotheses of these statements.
3. **The aleph limit clause is for nonzero limits.** Zero has its own value ω.
4. **Two kinds of multiplication and exponentiation occur.** Equation (3.3)
   defines cardinal operations; Exercise 3.5 uses ordinal exponentiation.
   Lean names and prose must preserve that distinction.
5. **A cardinal representative is initially restricted to well-orderable
   sets.** General comparisons and function-space bijections can be proved
   without selecting initial-ordinal representatives for arbitrary sets.
   The future Choice theorem supplies the general extension.
6. **ZF-sensitive assertions require dependency evidence.** The ambient
   semantic Replacement/Choice strength does not erase the source's distinctions
   concerning arbitrary projections, successor regularity, and Dedekind finite
   sets. A proof using explicit least ordinal choices is different from choosing
   arbitrary members of a family. Report the actual mathematical selection
   principles, beyond Lean's kernel `Classical.choice` marker.
7. **Metamathematical independence remarks are expository boundaries.** The
   chapter's comments about what cannot be proved in ZF or ZFC are not new local
   independence theorems. Do not assert inaccessible existence from the universe
   chain or pretend that a model/independence argument has been formalized.

## Checked modules and proof correspondence

The reader manifest orders sixteen source modules from basic comparisons to
Dedekind finiteness. `Introduction.lean` and `HistoricalNotes.lean` provide
continuous context. The mathematical modules are:

- `CardinalRelations.lean` and `CardinalOperations.lean`: comparisons,
  Cantor–Bernstein, characteristic functions, and arithmetic bijections.
- `InitialOrdinals.lean`, `FiniteCardinals.lean`, and `Hartogs.lean`: least
  representatives, finite cardinal agreement, Hartogs, and successors.
- `Alephs.lean` and `CanonicalPairing.lean`: the normal aleph enumeration,
  canonical pair order, and infinite cardinal arithmetic.
- `Countability.lean` and `FiniteSequenceOrders.lean`: exact countability
  conventions, finite descriptions, and their global ordinal ordering.
- `OrdinalSelections.lean`, `Cofinality.lean`, and `CofinalityExamples.lean`:
  least preimages, cofinal maps, regularity, small covers, and fixed points.
- `Projections.lean` and `Dedekind.lean`: surjections, partitions, power-set
  comparisons, and the remaining exercise families.

For Lemma 3.10, the checked proof uses Lemma 3.9 to bound the inherited
ordinal order types of all covering sets by one ordinal below the covered
cardinal. Least membership indices and canonical order positions then give
an injection into a small ordinal product. This is an explicitly documented
alternative to the source's prefix-minimality argument. Exercise 3.13 uses
the same canonical order-position method. Exercise 3.3 uses the chapter's
proved canonical pairing in place of the suggested elementary formula.

All formal carriers and function witnesses remain internal. The cumulative
checkpoint audit checks the imported development, and the renderer checks
exact agreement between its declaration inventory and that compiled audit.
Chapter 1's source and reader are checked separately for byte preservation.
