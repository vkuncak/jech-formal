# Chapter 1 — Axioms of Set Theory

## Scope, source, and reading convention

The specification is the attached Thomas Jech, *Set Theory: The Third Millennium Edition, revised and expanded*, Chapter 1, printed **pp. 3–15**, which are **one-based PDF pages 13–25**. Chapter 2 starts on PDF page 26, printed p.17. In this document, page references are printed pages. The inventory was checked against the whole chapter, with rendered-page checks for symbols that text extraction loses.

All textbook sets inhabit the exact upstream `ConLeche.SetTheory V` universe. The development covers the chapter's mathematical definitions and assertions and **all 15 exercises**. It distinguishes the checked semantic adaptation from a proof in an independently axiomatized first-order ZFC calculus. Its two substantive adaptation boundaries are the upstream empty-set/Infinity bootstrap from the universe chain, and the use of arbitrary Lean predicates/functions in the ambient interface. These boundaries are explicit; they are not erased by wrapping a theorem.

Local names in the tables are in `Jech.Chapter01` unless otherwise indicated. `F.` abbreviates `Jech.Foundations`; `C.` abbreviates `ConLeche.SetTheory`. A table entry may list the definition and its principal laws together; smaller supporting lemmas are documented in the same source file.

Design classifications follow the project plan: `direct`, `bridge`, `representation`, and `expository`. No substantial theorem requires a mathlib transport in this chapter. Status `done` means checked in the stated ConLeche setting; `done_with_bridge` marks an explicit representation/foundational adaptation. Neither status asserts a first-order conservativity or independence theorem. `expository_only` identifies prose, conventions, historical discussion, and references to later development, rather than unproved Lean declarations.

## The readable edition

`book/chapter01.json` orders these same Lean files for continuous reading.
The generated `book/Chapter01.html` keeps the mathematical narrative and
complete exercise statements visible. English proofs and exercise solutions
are closed by default, with formal code and reference notes in separate
expandable panels. The introduction, explanations, examples, statements,
proofs, and historical context all live in the Lean `/-! ... -/` comments.
This inventory remains the detailed correspondence with the printed book;
the HTML is generated from the source, not from the inventory.

## Exact source hierarchy

There are no numbered subsections in this chapter. The semantic file layout preserves the actual heading groups without inventing a numbered hierarchy.

| Source heading, in order | Printed pages | PDF pages | Main implementation |
|---|---:|---:|---|
| Axioms of Zermelo-Fraenkel | 3 | 13 | `Foundations/*Bridge.lean`, `Axioms.lean` |
| Why Axiomatic Set Theory? | 3–4 | 13–14 | `Classes.lean` |
| Language of Set Theory, Formulas | 4–5 | 14–15 | `Language.lean` |
| Classes | 5–6 | 15–16 | `Classes.lean`, `Language.lean` |
| Extensionality | 6 | 16 | `Elementary.lean` |
| Pairing | 6–7 | 16–17 | `Elementary.lean`, `Tuples.lean` |
| Separation Schema | 7–8 | 17–18 | `ReplacementBridge.lean`, `Language.lean`, `Classes.lean` |
| Union | 9 | 19 | `Elementary.lean`, `Language.lean` |
| Power Set | 9–12 | 19–22 | `Elementary.lean`, `Relations.lean`, `Functions.lean`, `Tuples.lean`, `ClassRelations.lean`, `Partitions.lean` |
| Infinity | 12–13 | 22–23 | `InfinityBridge.lean`, `Naturals.lean`, `Axioms.lean` |
| Replacement Schema | 13 | 23 | `ReplacementBridge.lean`, `Language.lean`, `Axioms.lean` |
| Exercises | 13–14 | 23–24 | `Elementary.lean`, `Classes.lean`, `Naturals.lean`, `Finiteness.lean`, `Exercises.lean` |
| Historical Notes | 15 | 25 | Visible narrative in `Axioms.lean`; source register below |

Products, relations, functions, equivalence relations, and partitions all occur under the printed heading **Power Set**. Their separate Lean modules are organizational divisions, not extra source subsections. The chapter has **no numbered lemma, proposition, theorem, or corollary**. In particular, ordered-pair injectivity is **equation (1.1)** and **Exercise 1.1**, not “Lemma 1.1.” Numbered introductory items 1.1–1.9 are the axioms; 1.10 is the rejected comprehension schema and 1.11 is Russell's paradox.

## Foundational mapping

| Jech item | Native foundation / adaptation | Chapter-facing declaration | Status and strength accounting |
|---|---|---|---|
| 1.1 Extensionality | `SetTheory.ext` | `F.extensionality`, `set_ext_iff` | `done`; direct field |
| 1.2 Pairing | `SetTheory.upair`, `mem_upair` | `F.pairing`, `pairing_unique` | `done`; direct field and uniqueness |
| 1.3 Separation | Native `sep`, `mem_sep`; derived from total-function image | `F.separation`, `formula_separation` | `done_with_bridge`; arbitrary predicates in semantic bridge, actual finite formula instances separately |
| 1.4 Union | `SetTheory.sUnion`, `mem_sUnion` | `F.union_axiom`, `union_unique` | `done`; direct field and uniqueness |
| 1.5 Power Set | `SetTheory.power`, `mem_power` | `F.power_set_axiom`, `power_unique` | `done`; direct field and uniqueness |
| 1.6 Infinity | Native `Inductive`, `omega`, `omega_inductive` | `F.infinity_jech_from_universe_chain`, `infinite_set_exists` | `done_with_bridge`; upstream construction uses the universe chain, and this dependency remains in proof terms |
| 1.7 Replacement | Total Lean-function `image` adapted to partial single-valued relations | `F.replacement_for_functional_relation`, `formula_replacement` | `done_with_bridge`; no totality premise added; singleton-or-empty image and union avoid a circular Separation appeal |
| 1.8 Regularity | `SetTheory.regularity` | `F.regularity_jech` | `done`; only the Chapter 1 axiom formulation, not Chapter 6's induction/rank development |
| 1.9 Choice | Classical metalevel selection followed by an internal graph construction | `F.choice_function_graph_exists`, `choice_function_exists` | `done_with_bridge`; not a primitive field; significant selection is isolated in `ChoiceBridge.lean` |
| Existence of a set, equation (1.4) | Native empty set; its source construction uses Regularity and the universe chain | `F.set_exists`, `F.empty_exists_from_universe_chain` | `done_with_bridge`; no assumption that an arbitrary Lean type is inhabited |

The distinction between **ZF** (items 1.1–1.8) and **ZFC** (adding 1.9) is source terminology, not an identification of the stronger ConLeche interface with either first-order theory. The axiom and dependency report tracks both Lean kernel axioms and relevant fields hidden inside the single `SetTheory` parameter. Chapter code never uses the universe tower as a shortcut for a product, quotient, finite-set proof, or class image. Inherited bootstrap dependence is explicitly retained in the audit.

## Main-body coverage

### Axiom overview, motivation, and language

| PDF locator | Definition or assertion | Design | Declaration / file | Status | Notes |
|---|---|---|---|---|---|
| p.3, 1.1–1.9 | The nine axiom formulations | direct / bridge | Foundational mapping above; `Axioms.lean` | `done_with_bridge` | Choice has an internal function witness; Infinity has both inductive-set and bijection-finiteness consequences |
| p.3 after 1.9 | Names ZF and ZFC | expository | Foundational mapping above | `expository_only` | Theory naming; no equivalence to the ambient type class is claimed |
| p.4, 1.10 | Rejection of unrestricted comprehension | direct | `unrestricted_comprehension_false` | `done` | Refutes the proposed principle instead of declaring it as an axiom |
| p.4, 1.11 | Russell's class is not a set | direct | `russell_no_set`, `russellClass_proper` | `done` | Diagonal proof; no Regularity or Separation required |
| pp.4,8 | There is no set of all sets | direct | `no_universal_set`, `universalClass_proper` | `done_with_bridge` | Follows Russell plus bounded Separation as in the text |
| pp.3–4 | Why restricted set-construction principles replace unrestricted comprehension; insufficiency discussion | expository | This inventory and module descriptions | `expository_only` | No unproved model-theoretic independence assertion is introduced |
| pp.4–5 | Atomic equality/membership, connectives, quantifiers, finite formulas | representation | `Formula`, `Formula.Realize`, `extendEnv` in `Language.lean` | `done` | Actual finite syntax with de Bruijn binding over the same `V` |
| p.5 | Available free-variable convention; sentences | representation | `Formula n`, `realize_congr`, `Sentence`, `SentenceHolds` | `done` | `n` counts available slots; not every slot must occur |
| p.5 | Defined notation is understood through membership/equality formulas | expository / bridge | `Language.lean`; formula-based schema instances | `done_with_bridge` | Atomic language is explicit; no generic definitional-elimination or first-order proof calculus is claimed |
| pp.5–6 | Classes given by formulas and finitely many parameters | representation | `formulaClass`, `DefinableClass`, `formulaClass_definable` | `done_with_bridge` | Arbitrary external predicates are kept distinct from first-order definability |
| pp.5–6 | Parameter-free definable examples | direct | `universalClass_definable`, `russellClass_definable` | `done` | Witnessed by formulas with zero parameters |

### Classes, Extensionality, and Pairing

| PDF locator | Definition or assertion | Design | Declaration / file | Status | Notes |
|---|---|---|---|---|---|
| p.5 | Informal class carrier and extensional equality | representation | `Class`, `class_ext_iff` | `done_with_bridge` | `V → Prop` is a broader external carrier; `DefinableClass` records the book's narrower case |
| p.6 | Universal class and class inclusion | representation | `universalClass`, `ClassSubset` | `done` | Predicates do not automatically become elements of `V` |
| p.6 | Class intersection, union, difference, union of members | representation | `classInter`, `classUnion`, `classDiff`, `classBigUnion` | `done` | The four displayed class operations |
| p.6 | Sets as classes, uniqueness of their set representatives | direct | `classOf`, `classOf_isSet`, `classOf_injective`, `classOf_definable` | `done` | Membership-class embedding is injective |
| p.6 | Proper class | representation | `IsSetClass`, `ProperClass` | `done` | Set-sizedness requires an explicit representative |
| p.6, Extensionality | Set equality iff equal membership predicates | direct | `set_ext_iff`; `extensionalitySentence_holds` | `done` | Also checked as an actual closed first-order sentence |
| pp.6–7 | Unique unordered pair; singleton; pair symmetry | direct | `pairing_unique`, `C.upair`, `C.sing`, `C.mem_upair`, `C.mem_sing`, `upair_comm` | `done` | Reuses upstream objects instead of redefining them |
| p.7, (1.1) | Kuratowski ordered pair and coordinate injectivity | direct | `C.kpair`, `ordered_pair_eq_iff` | `done` | This also solves Exercise 1.1 |
| p.7 | Left-associated finite tuples, including triples and quadruples | representation | `tuple` | `done` | Positive arity only; parameter `n` means `n+1` coordinates |
| p.7 | Equality of fixed-length tuples iff coordinatewise equality | direct | `tuple_eq_iff` | `done` | No assertion that different lengths have distinct encodings |

### Separation, Union, and Power Set

| PDF locator | Definition or assertion | Design | Declaration / file | Status | Notes |
|---|---|---|---|---|---|
| p.7, (1.2) | One-parameter Separation and uniqueness | bridge | `F.separation`, `formula_separation` | `done_with_bridge` | `n=1` gives the displayed one-parameter instance |
| pp.7–8, (1.3) | Several-parameter Separation and tuple packing | bridge | `formula_separation`, `packed_parameters_iff` | `done_with_bridge` | Semantic parameter-packing equivalence is proved; no general syntactic substitution translation is claimed |
| p.8 | Intersection of a class with a set; a subclass of a set is set-sized | bridge | `class_inter_set_isSet`, `subclass_isSet` | `done_with_bridge` | Bounded Separation; no unrestricted comprehension |
| p.8 | Binary intersection and difference | representation | `inter`, `diff`, `mem_inter`, `mem_diff` | `done` | Characteristic membership laws |
| p.8, (1.4) | Empty set and existence of at least one set | bridge | `C.empty`, `C.not_mem_empty`, `eq_empty_iff`, `F.set_exists` | `done_with_bridge` | Empty-set bootstrap is documented |
| p.8 | Disjoint sets | representation | `DisjointSets`, `disjoint_iff_inter_empty` | `done` | Predicate form is proved equivalent to the book's empty-intersection condition |
| p.8 | Intersection of a nonempty class is set-sized | bridge | `classBigInter`, `nonempty_class_intersection_isSet` | `done_with_bridge` | Nonemptiness is essential; no set-valued universal empty intersection is asserted |
| p.8 | Binary intersection is intersection of an unordered pair | direct | `pair_class_intersection` | `done` | Class intersection is represented by the internal binary intersection |
| p.9, (1.5) | Unique union and its membership law | direct | `union_unique`, `C.sUnion`, `C.mem_sUnion` | `done` | Primitive Union, extensional uniqueness |
| p.9 | Bounded quantifier abbreviations | representation | `Formula.boundedForall`, `Formula.boundedExists`, `realize_boundedForall`, `realize_boundedExists` | `done` | The actual syntactic abbreviations and semantic laws are checked |
| p.9 | Binary and iterated unions | representation | `C.binUnion`, `C.mem_binUnion`; nested binary applications | `done` | Binary union is the union of an unordered pair; repeated use gives left-associated finite unions |
| p.9 | Unordered triple and general finite enumerations | representation | `enumSet`, `mem_enumSet` | `done` | Finite lists encode all displayed enumerations; order and repetition do not affect membership |
| p.9 | Symmetric difference | representation | `symmDiff`, `mem_symmDiff` | `done` | Union of the two relative differences |
| p.9 | Subset, proper subset, unique power set | direct | `C.Subset`, `ProperSubset`, `power_unique`, `C.mem_power_iff_subset` | `done` | Jech's symbol `⊂` is non-strict; properness separately requires inequality |

### Products and relations

| PDF locator | Definition or assertion | Design | Declaration / file | Status | Notes |
|---|---|---|---|---|---|
| p.10, (1.6) | Cartesian product and pair-membership description | representation | `prod`, `mem_prod`, `kpair_mem_prod` | `done` | Actual sets of Kuratowski pairs |
| p.10 | Product bounded by the double power set of the factors' union | direct | `pair_mem_doublePower`, `prod_subset_doublePower` | `done` | Product is constructed by Separation from this precise bound |
| p.10 | Left-associated finite products and coordinate membership | representation | `nfoldProd`, `mem_nfoldProd`, `tuple_mem_nfoldProd` | `done` | Includes existence of a tuple representation for every product member |
| p.10 | Cartesian powers | representation | `cartesianPower`, `tuple_mem_cartesianPower` | `done` | Positive exponent `n+1` in the API; no empty-product convention is added to the book |
| p.10 | Binary and n-ary relations; relation on a carrier | representation | `IsRelation`, `IsRelationOn`, `IsNaryRelation`, `IsNaryRelationOn`, `naryRelationOn_isNaryRelation` | `done` | Relation application is pair/tuple membership |
| p.10 | Domain, range, field | representation | `dom`, `ran`, `field`, `mem_dom`, `mem_ran` | `done` | Domain and range are built by Separation, without coordinate selectors |
| p.10 | Domain and range bounded by double union | direct | `first_mem_doubleUnion`, `second_mem_doubleUnion`, `dom_subset_doubleUnion`, `ran_subset_doubleUnion` | `done` | Both displayed bounds are proved |
| p.11 | Class products, powers, and n-ary relations | representation | `classProduct`, `classPower`, `IsClassNaryRelation`, `IsClassNaryRelationOn` | `done` | `tuple_mem_classProduct`, `classProduct_classOf`, and `classPower_classOf` relate the class and set representations |

### Functions and their class counterparts

| PDF locator | Definition or assertion | Design | Declaration / file | Status | Notes |
|---|---|---|---|---|---|
| p.11 | Function as single-valued binary graph | representation | `IsFunction` | `done` | Graph is an element of `V` and contains only pairs |
| p.11 | Function value and uniqueness on the domain | representation | `value`, `value_eq_of_pair`, `pair_value_mem`, `value_mem_ran` | `done` | Evaluation uses union of its singleton fibre; all meaningful laws carry domain hypotheses |
| p.11 | Function on a set, from one set to another, onto a set, one-to-one | representation | `IsFunctionOn`, `IsFunctionFrom`, `IsFunctionOnto`, `IsInjective` | `done` | Distinguishes exact domain, range bound, and exact range |
| p.11 | n-ary functions and operations | representation | `IsNaryFunctionFrom`, `IsNaryOperation`, `naryValue`, `naryValue_mem` | `done` | Tuple inputs and internal graph outputs |
| p.11 | Function space and its power-product bound | representation | `functionSet`, `mem_functionSet`, `function_subset_prod`, `functionSet_subset_power` | `done` | Function spaces are actual internal sets |
| p.11 | Restriction, functionality, retained domain and values | representation | `restrict`, `kpair_mem_restrict`, `restrict_isFunction`, `dom_restrict`, `value_restrict` | `done` | Arbitrary restricting sets are allowed; domain becomes the intersection |
| p.11 | Extension iff domain inclusion and agreement | direct | `function_subset_iff`, `function_ext` | `done` | Full stated extension equivalence, not just a definition |
| p.11 | Composition, its exact domain under compatibility, and evaluation law | representation | `compose`, `kpair_mem_compose`, `compose_isFunction`, `dom_compose`, `value_compose`, `compose_isFunctionFrom` | `done` | The inner range must lie in the outer domain for the full domain equality |
| p.11 | Direct and inverse image | representation | `directImage`, `inverseImage`, `mem_directImage`, `mem_inverseImage`, both `*_iff_value` laws | `done` | Domains are explicit when translating to value notation |
| p.11 | Inverse of a one-to-one function | representation | `inverse`, `kpair_mem_inverse`, `inverse_isFunction`, `dom_inverse`, `ran_inverse`, `value_inverse_of_pair` | `done` | Includes `inverse_isBijectionFrom` as supporting infrastructure |
| pp.11–12 | Class functions and class image | representation / bridge | `ClassRelation`, `classRelationGraph`, `IsClassFunction`, `classImage`, `class_function_value_unique` | `done_with_bridge` | Arbitrary predicate semantics is distinguished from `formulaRelation` |
| pp.11–12 | The preceding domain/range/field and function notions for classes | representation | `classDomain`, `classRange`, `classField`, `IsClassFunctionOn`, `IsClassFunctionFrom`, `IsClassFunctionOnto`, `IsClassInjective` | `done` | No set of all proper-class functions is asserted |
| pp.11–12 | Class restriction, composition, image/preimage, inverse, extension | representation | `classRestriction`, `classComposition`, `classPreimage`, `classInverse`, `classFunction_extension_iff` and operation laws | `done` | `ClassRelations.lean` proves compatibility with internal graph operations through `setRelation` |
| pp.11–12 | Class n-ary functions and operations | representation | `IsClassNaryFunctionFrom`, `IsClassNaryOperation` | `done` | Same positive-arity convention as finite products |
| p.12 | Mapping/correspondence and family/collection terminology | expository | Vocabulary in comments | `expository_only` | Synonyms do not require duplicate declarations |

### Equivalence relations and partitions

| PDF locator | Definition or assertion | Design | Declaration / file | Status | Notes |
|---|---|---|---|---|---|
| p.12 | Equivalence relation on a set | representation | `IsEquivalenceOn` | `done` | Set-coded carrier-sensitive reflexivity, symmetry, transitivity |
| p.12 | Pairwise disjoint family; partition | representation | `PairwiseDisjoint`, `IsPartition` | `done` | Disjointness is between distinct parts; each part is nonempty |
| p.12 | Equivalence classes and quotient | representation | `equivClass`, `mem_equivClass`, `quotient`, `mem_quotient` | `done` | The quotient is separated from the carrier's power set |
| p.12 | The quotient partitions the carrier | direct | `quotient_isPartition` | `done` | Classes sharing a member are equal; reflexivity gives coverage and nonempty parts |
| p.12 | Every partition determines an equivalence relation | direct | `partitionRelation`, `kpair_mem_partitionRelation`, `partitionRelation_isEquivalence` | `done` | Common-part membership; disjointness supplies transitivity |
| p.12, converse construction | Both constructions recover their inputs | direct | `quotient_partitionRelation`, `partitionRelation_quotient` | `done` | Additional coherence laws strengthening the chapter's two assertions |
| p.12 | Class equivalence classes may be proper | representation / direct | `IsClassEquivalenceOn`, `classEquivalenceClass`, `proper_class_equivalence_example` | `done` | Universal equivalence has the universal proper class as an equivalence class |
| p.12, final paragraph | A Chapter 6 device handles class equivalence classes | expository | Later-chapter reference | `expository_only` | Scott's trick is not developed prematurely |

### Infinity and Replacement

| PDF locator | Definition or assertion | Design | Declaration / file | Status | Notes |
|---|---|---|---|---|---|
| pp.12–13 | Successor and inductive set | representation | `C.vsucc`, `C.mem_vsucc`, `C.Inductive` | `done` | Contains the empty set and closes under adjoining itself |
| pp.12–13 | Existence of an inductive set | bridge | `F.infinity_jech_from_universe_chain` | `done_with_bridge` | Explicit inherited stronger bootstrap |
| p.13 | Infinity really provides an infinite set | bridge | `omega_infiniteSet`, `infinite_set_exists` | `done_with_bridge` | The exercise development supplies internal finite-cardinality definitions |
| pp.12–13 | Ordinal construction and detailed equivalence of infinitude/inductivity to be treated in Chapter 2 | expository | Later-chapter reference | `expository_only` | No separate first-order derivability claim from Infinity-free axioms is asserted |
| p.13, (1.7) | Exact image of a partial functional class relation | bridge | `F.SingleValued`, `F.relationalImage`, `F.mem_relationalImage`, `F.replacement_for_functional_relation` | `done_with_bridge` | Antecedent is uniqueness only, exactly as printed |
| p.13 | Several-parameter Replacement | bridge | `formulaRelation`, `formula_replacement`, `packed_parameters_iff` | `done_with_bridge` | Actual finite formula instances; semantic parameter packing is separate from a general syntax translator |
| p.13 | Set domain of a class function implies set range | bridge | `F.set_range_of_set_domain` | `done_with_bridge` | Applies Replacement to the represented domain |
| p.13 | Restriction of a class function to a set is a set function | bridge | `F.class_function_restriction_exists`, `class_function_restriction_isFunction` | `done_with_bridge` | Proves graph membership, functionality, and the precise possibly partial domain |
| p.13 | Choice and Regularity development reserved for Chapters 5–6 | expository | Axiom mapping and `Axioms.lean` | `expository_only` | Chapter 1 records the axioms without importing later rank or well-order theory |

## Exercise definitions and complete exercise register

The exercise preamble on p.13 defines the natural-number set as the intersection of all inductive sets. The reused upstream `omega` has precisely this membership criterion (`C.mem_omega`), is inductive (`C.omega_inductive`), and is included in every inductive set (`C.omega_subset_inductive`). Thus its construction and characteristic leastness property are retained. `vnat_zero`, `vnat_one`, `vnat_two`, and `vnat_three` check the displayed initial numerals. `naturalLt` is membership on naturals, and `TransitiveSet` is the preamble's transitivity predicate.

The second preamble, on p.14 after Exercise 1.9, is represented by `HasSize` (an internal bijection graph), `FiniteSet`, `InfiniteSet`, and `TFinite`. Tarski infinitude is the negation `¬ TFinite`; no second finiteness concept is substituted for the book's definitions. `hasSize_iff_equinumerous` is an explicit bridge to an external restricted bijection, used only after the internal representation is in place.

| Exercise | Printed page | Mathematical scope | Declarations | Exercise status | Axiom/proof notes |
|---|---:|---|---|---|---|
| 1.1 | 13, referring to (1.1) p.7 | Coordinate injectivity of Kuratowski pairs | `ordered_pair_eq_iff` | `solved` | Reuses the proved upstream pair theorem; no Regularity |
| 1.2 | 13 | No set includes its power set | `power_not_subset` | `solved` | Russell diagonal subset, Power Set, Separation |
| 1.3 | 14 | The specified subset of an inductive set is inductive; natural-number set is transitive; each natural is its set of natural predecessors | `subset_members_inductive`, `omega_transitive`, `natural_eq_predecessors` | `solved` | All auxiliary and concluding statements are included |
| 1.4 | 14 | Transitive members of an inductive set form an inductive set; each natural is transitive | `transitive_members_inductive`, `natural_transitive` | `solved` | Explicit successor-preserves-transitivity argument |
| 1.5 | 14 | Transitive non-self-members form an inductive set; naturals are not self-members and differ from successors | `transitive_nonself_members_inductive`, `natural_not_mem_self`, `natural_ne_vsucc` | `solved` | No global `not_mem_self` shortcut after bootstrap |
| 1.6 | 14 | Transitive members with the subset-minimum property form an inductive set | `MembershipMinimal`, `SubsetMinima`, `minima_members_inductive`, `natural_subsetMinima` | `solved` | Intersection with the predecessor gives the successor step; no direct Regularity use |
| 1.7 | 14 | Every nonempty subset of the naturals has a membership-minimal member | `omega_subset_has_minimal` | `solved` | Follows the printed hint by looking below a selected member |
| 1.8 | 14 | Zero-or-successor members of an inductive set form an inductive set; nonzero naturals have natural predecessors | `zero_or_successor_members_inductive`, `natural_is_successor` | `solved` | The final predecessor is proved to belong to `omega` |
| 1.9 (Induction) | 14 | An inductive subset of the naturals equals all naturals | `inductive_subset_omega_eq`, `natural_induction` | `solved` | Leastness; predicate induction additionally derived by Separation |
| 1.10 | 14 | Each natural is Tarski finite | `tFinite_of_mem_omega` | `solved` | Induction with `tFinite_empty` and `tFinite_adjoin` |
| 1.11 | 14 | The naturals form a family of subsets of themselves without a maximal member; hence are Tarski infinite | `omega_subset_power_omega`, `omega_has_no_subset_maximum`, `omega_not_tFinite` | `solved` | Each successor strictly enlarges its predecessor |
| 1.12 | 14 | Every finite set is Tarski finite | `finiteSet_tFinite` | `solved` | Transport across the actual internal bijection witness, via the named bridge |
| 1.13 | 14 | Every infinite set is Tarski infinite | `finiteSubsets`, `finiteSubsets_has_larger`, `infiniteSet_not_tFinite` | `solved` | Uses the printed finite-subsets hint and an explicit finite-adjoin graph construction |
| 1.14 | 14 | Partial Replacement implies Separation | `F.separation_of_partial_replacement`, `separation_from_replacement` | `solved` | Genuine implication from an explicit hypothesis; its proof does not use pre-existing Separation |
| 1.15 | 14 | Separation strengthens each of the weak Union, Power, Replacement bounds to the exact axiom | `union_of_weak_union`, `power_of_weak_power`, `replacement_of_weak_replacement` | `solved` | All three parts; uses explicit weaker hypotheses instead of calling the ambient stronger field |

**Unsolved or deferred exercises: none.** The additional theorem `finiteSet_iff_tFinite` combines Exercises 1.12 and 1.13. The natural-number set's infinitude is then an immediate consequence, not an extra finiteness axiom.

## Equation register

| Equation | Printed page | Correspondence |
|---|---:|---|
| (1.1) | 7 | `ordered_pair_eq_iff` |
| (1.2) | 7 | `formula_separation` with one parameter; `F.separation` |
| (1.3) | 7 | `formula_separation` with arbitrary finite parameters; `packed_parameters_iff` |
| (1.4) | 8 | `F.set_exists` |
| (1.5) | 9 | `F.union_axiom`, `union_unique` |
| (1.6) | 10 | `prod`, `mem_prod`, `kpair_mem_prod` |
| (1.7) | 13 | `F.replacement_for_functional_relation`, `formula_replacement` |
| (1.8) | 14 | `WeakUnionPrinciple`, `union_of_weak_union` |
| (1.9) | 14 | `WeakPowerPrinciple`, `power_of_weak_power` |
| (1.10) | 14 | `WeakReplacementPrinciple`, `replacement_of_weak_replacement` |

## Notation and representation decisions

| Book notation or concept | Lean representation |
|---|---|
| Membership; non-strict inclusion | `∈ˢ`, `⊆ˢ` from ConLeche |
| Proper subset | `ProperSubset A B` includes both subset and inequality |
| Empty set; singleton; unordered pair | `empty`, `sing a`, `upair a b` |
| Ordered pair | `kpair a b` |
| Finite tuples | `tuple n a`, with exactly `n+1` coordinates |
| Binary intersection, difference, symmetric difference | `inter`, `diff`, `symmDiff` |
| Union of members; binary union; finite enumeration | `sUnion`, `binUnion`, `enumSet` |
| Power set; Cartesian product and powers | `power`, `prod`, `cartesianPower n A` for exponent `n+1` |
| Relation application | Membership of `kpair` or `tuple` in the relation set |
| Domain; range; field | `dom`, `ran`, `field` |
| Function from `A` to `B`; onto `B` | `IsFunctionFrom f A B`, `IsFunctionOnto f A B` |
| Function value | `value f x`, used with `x∈dom f` |
| Set `B^A` of functions | `functionSet A B` |
| Restriction; composition | `restrict f A`, `compose f g` (apply `g` first) |
| Direct image; inverse image; inverse function | `directImage`, `inverseImage`, `inverse` |
| Equivalence class; quotient | `equivClass R A x`, `quotient R A` |
| Informal class; definability | `Class V`, `DefinableClass`; distinct notions |
| Successor; natural-number set; numeral | `vsucc`, `omega`, `vnat` |
| Natural less-than | `naturalLt`, equal to membership and used on `omega` |
| Size, finite/infinite, Tarski finite/infinite | `HasSize`, `FiniteSet`, `InfiniteSet`, `TFinite`, `¬ TFinite` |

No new decorative notation competes with mathlib's typed sets or function arrows. In particular, textbook `A → B` is represented by the predicate on an internal graph, not by the Lean type `A → B`.

## Source-order and dependency notes

The PDF presents an overview of all axioms before defining functions or finiteness. Its internal Choice statement and the precise “infinite set” formulation therefore appear in `Axioms.lean` after their graph and finiteness dependencies have compiled. This is a topological implementation order, not a change to the source correspondence.

There is no dependency on an earlier textbook chapter. The only later-chapter references in the source are the ordinal presentation and deeper Infinity discussion in Chapter 2, the full Choice treatment in Chapter 5, and Regularity and the device for handling proper equivalence classes in Chapter 6. Those references are recorded above and are not treated as missing Chapter 1 exercises.

The original plan's suggestion that Chapter 1 should establish general set induction is broader than the actual chapter. This development does not claim that as Chapter 1 coverage. It proves the natural-number induction requested in Exercise 1.9 and leaves general set induction in the later Regularity development.

## Historical and metatheoretical prose

The historical notes on p.15 describe Cantor's development of cardinality and ordinal/cardinal theory, the early context around Bolzano, Zermelo's axioms, the Replacement contributions of Fraenkel and Skolem, and Tarski's connection to Exercises 1.12–1.13. These are recorded as historical exposition, with attribution retained and no long source passages copied.

The motivation for axiomatization, the acceptance of ZFC as a mathematical foundation, and the discussion of formula-writing conventions are not kernel theorems about mathematical history or a formal proof calculus. The development does provide actual formula syntax, interpretation, definability witnesses, and Separation/Replacement instances. It does **not** claim a completeness theorem, consistency proof, automatic translator for all defined notation, or conservativity of arbitrary-predicate ConLeche reasoning over first-order ZFC.

## Verification contract

The chapter umbrella and audit module are the reproducible entry points. Completion requires the project `lake build`, the placeholder/new-axiom check, the documentation check, and the declaration dependency audit to succeed for the final source tree. The project-level audit report records the exact run and dependency results; this inventory records mathematical scope, not a substitute for those machine checks.

All public local definitions and results have source locators, natural-language statements or definitions, proof ideas or rationales, and representation notes. The source files contain no claimed solution implemented by an extra axiom, by assuming its conclusion, or by weakening the exercise. The only deliberately unformalized items are the explicitly identified expository conventions and later-chapter references above.
