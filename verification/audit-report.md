# Chapter 1 verification report

Overall status: **PASSED**.

## Compiled mathematical declarations

The Lean audit checked 304 public mathematical definitions and theorems.
Its kernel axiom union is `propext`, `Classical.choice`, `Quot.sound`.
No project axiom, placeholder axiom, unsafe dependency, or partial mathematical declaration is permitted.

## Universe and Regularity dependencies

178 declarations have raw body paths to the universe chain.
These inherited dependencies are retained in the JSON report; they have not been eliminated.
0 such paths survive the explicitly permitted bootstrap boundaries:

- `ConLeche.SetTheory.empty_exists`
- `ConLeche.SetTheory.omega`
- `ConLeche.SetTheory.mem_omega`
- `ConLeche.SetTheory.univChain_one_inductive`

These boundaries provide the upstream empty set and Infinity. A wrapper name does not establish conservativity.
The body graph resolves actual structure projections; it does not treat every field of the SetTheory class as used.

Declarations with Regularity paths outside the bootstrap boundary:

- `Jech.Foundations.regularity_jech`

## Source and coverage checks

Source audit: **PASSED**.
Checked 21 mathematical/audit-entry source files and 304 public source declarations.
Checks cover documentation structure, prohibited code constructs, direct chapter use of the universe chain, acyclic local imports, and inclusion in the compiled audit.

## Limits of the evidence

- Not a first-order proof-calculus or conservativity theorem.
- Body graph omits declaration signatures and lambda/let type annotations; explicit body motives are retained.
- Raw inherited universe strength is retained in the report; the firewall permits named empty/Infinity bootstraps.
- Classical.choice and Classical.choose paths are syntactic evidence, not an automatic classification of set-level choice.

## Declaration coverage

| Declaration | Kind | Kernel axioms | Raw universe dependency |
|---|---|---|---|
| `Jech.Chapter01.Class` | definition |  | None in body graph |
| `Jech.Chapter01.ClassRelation` | definition |  | None in body graph |
| `Jech.Chapter01.ClassSubset` | definition |  | None in body graph |
| `Jech.Chapter01.DefinableClass` | definition | propext | None in body graph |
| `Jech.Chapter01.DisjointSets` | definition |  | None in body graph |
| `Jech.Chapter01.FiniteSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.Formula` | inductive |  | None in body graph |
| `Jech.Chapter01.HasSize` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.InfiniteSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.IsBijectionFrom` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.IsClassEquivalenceOn` | definition |  | None in body graph |
| `Jech.Chapter01.IsClassFunction` | definition |  | None in body graph |
| `Jech.Chapter01.IsClassFunctionFrom` | definition |  | None in body graph |
| `Jech.Chapter01.IsClassFunctionOn` | definition |  | None in body graph |
| `Jech.Chapter01.IsClassFunctionOnto` | definition |  | None in body graph |
| `Jech.Chapter01.IsClassInjective` | definition |  | None in body graph |
| `Jech.Chapter01.IsClassNaryFunctionFrom` | definition | propext | None in body graph |
| `Jech.Chapter01.IsClassNaryOperation` | definition | propext | None in body graph |
| `Jech.Chapter01.IsClassNaryRelation` | definition | propext | None in body graph |
| `Jech.Chapter01.IsClassNaryRelationOn` | definition | propext | None in body graph |
| `Jech.Chapter01.IsEquivalenceOn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.IsFunction` | definition |  | None in body graph |
| `Jech.Chapter01.IsFunctionFrom` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.IsFunctionOn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.IsFunctionOnto` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.IsInjective` | definition |  | None in body graph |
| `Jech.Chapter01.IsNaryFunctionFrom` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.IsNaryOperation` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.IsNaryRelation` | definition | propext | None in body graph |
| `Jech.Chapter01.IsNaryRelationOn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.IsPartition` | definition |  | None in body graph |
| `Jech.Chapter01.IsRelation` | definition |  | None in body graph |
| `Jech.Chapter01.IsRelationOn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.IsSetClass` | definition |  | None in body graph |
| `Jech.Chapter01.MembershipMinimal` | definition |  | None in body graph |
| `Jech.Chapter01.PairwiseDisjoint` | definition |  | None in body graph |
| `Jech.Chapter01.ProperClass` | definition |  | None in body graph |
| `Jech.Chapter01.ProperSubset` | definition |  | None in body graph |
| `Jech.Chapter01.Sentence` | definition |  | None in body graph |
| `Jech.Chapter01.SentenceHolds` | definition | propext | None in body graph |
| `Jech.Chapter01.SeparationPrinciple` | definition |  | None in body graph |
| `Jech.Chapter01.SubsetMinima` | definition |  | None in body graph |
| `Jech.Chapter01.TFinite` | definition |  | None in body graph |
| `Jech.Chapter01.TransitiveSet` | definition |  | None in body graph |
| `Jech.Chapter01.WeakPowerPrinciple` | definition |  | None in body graph |
| `Jech.Chapter01.WeakReplacementPrinciple` | definition |  | None in body graph |
| `Jech.Chapter01.WeakUnionPrinciple` | definition |  | None in body graph |
| `Jech.Chapter01.cartesianPower` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.choice_function_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.classBigInter` | definition |  | None in body graph |
| `Jech.Chapter01.classBigUnion` | definition |  | None in body graph |
| `Jech.Chapter01.classComposition` | definition |  | None in body graph |
| `Jech.Chapter01.classComposition_isFunction` | theorem |  | None in body graph |
| `Jech.Chapter01.classComposition_setRelation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.classDiff` | definition |  | None in body graph |
| `Jech.Chapter01.classDomain` | definition |  | None in body graph |
| `Jech.Chapter01.classDomain_composition` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter01.classDomain_inverse` | theorem |  | None in body graph |
| `Jech.Chapter01.classDomain_restriction` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter01.classDomain_setRelation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.classEquivalenceClass` | definition |  | None in body graph |
| `Jech.Chapter01.classField` | definition |  | None in body graph |
| `Jech.Chapter01.classFunction_extension_iff` | theorem |  | None in body graph |
| `Jech.Chapter01.classGraph_setRelation` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter01.classImage` | definition |  | None in body graph |
| `Jech.Chapter01.classImage_setRelation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.classInter` | definition |  | None in body graph |
| `Jech.Chapter01.classInverse` | definition |  | None in body graph |
| `Jech.Chapter01.classInverse_isFunction` | theorem |  | None in body graph |
| `Jech.Chapter01.classInverse_setRelation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.classNaryRelationOn_isClassNaryRelation` | theorem | propext | None in body graph |
| `Jech.Chapter01.classOf` | definition |  | None in body graph |
| `Jech.Chapter01.classOf_definable` | theorem | propext | None in body graph |
| `Jech.Chapter01.classOf_injective` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter01.classOf_isSet` | theorem |  | None in body graph |
| `Jech.Chapter01.classPower` | definition | propext | None in body graph |
| `Jech.Chapter01.classPower_classOf` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.classPreimage` | definition |  | None in body graph |
| `Jech.Chapter01.classPreimage_setRelation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.classProduct` | definition | propext | None in body graph |
| `Jech.Chapter01.classProduct_classOf` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.classRange` | definition |  | None in body graph |
| `Jech.Chapter01.classRange_inverse` | theorem |  | None in body graph |
| `Jech.Chapter01.classRange_setRelation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.classRelationGraph` | definition |  | None in body graph |
| `Jech.Chapter01.classRestriction` | definition |  | None in body graph |
| `Jech.Chapter01.classRestriction_isFunction` | theorem |  | None in body graph |
| `Jech.Chapter01.classRestriction_setRelation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.classUnion` | definition |  | None in body graph |
| `Jech.Chapter01.class_ext_iff` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter01.class_function_image_isSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.class_function_restriction_isFunction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.class_function_value_unique` | theorem |  | None in body graph |
| `Jech.Chapter01.class_inter_set_isSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.compose` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.compose_isFunction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.compose_isFunctionFrom` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.diff` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.directImage` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.disjoint_iff_inter_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.dom` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.dom_compose` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.dom_graph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.dom_inverse` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.dom_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.dom_restrict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.dom_subset_doubleUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.empty_finiteSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.empty_hasSize_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.empty_transitive` | theorem | Classical.choice | Documented bootstrap |
| `Jech.Chapter01.enumSet` | definition | Classical.choice | Documented bootstrap |
| `Jech.Chapter01.eq_empty_iff` | theorem | Classical.choice | Documented bootstrap |
| `Jech.Chapter01.equivClass` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.equivClass_eq_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.equivClass_eq_of_common_member` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.equivClass_eq_of_related` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.equivClass_partitionRelation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.equivClass_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.extendEnv` | definition | propext | None in body graph |
| `Jech.Chapter01.extensionalitySentence` | definition | propext | None in body graph |
| `Jech.Chapter01.extensionalitySentence_holds` | theorem | propext | None in body graph |
| `Jech.Chapter01.field` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.finiteSet_adjoin` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.finiteSet_iff_tFinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.finiteSet_tFinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.finiteSubsets` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.finiteSubsets_has_larger` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.first_mem_doubleUnion` | theorem | propext | None in body graph |
| `Jech.Chapter01.formulaClass` | definition | propext | None in body graph |
| `Jech.Chapter01.formulaClass_definable` | theorem | propext | None in body graph |
| `Jech.Chapter01.formulaRelation` | definition | propext | None in body graph |
| `Jech.Chapter01.formula_replacement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.formula_separation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.functionSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.functionSet_subset_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.function_ext` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.function_subset_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.function_subset_prod` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.graph` | definition |  | None in body graph |
| `Jech.Chapter01.graph_isBijectionFrom` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.graph_isFunction` | theorem | propext | None in body graph |
| `Jech.Chapter01.graph_isFunctionFrom` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.graph_isInjective` | theorem | propext | None in body graph |
| `Jech.Chapter01.hasSize_adjoin` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.hasSize_iff_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.inductive_subset_omega_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.infiniteSet_not_tFinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.infinite_set_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.inter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.inter_comm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.inter_subset_left` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.inter_subset_right` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.inverse` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.inverseImage` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.inverse_isBijectionFrom` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.inverse_isFunction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.inverse_isInjective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.inverse_isRelation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.kpair_mem_compose` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.kpair_mem_graph` | theorem | propext | None in body graph |
| `Jech.Chapter01.kpair_mem_inverse` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.kpair_mem_partitionRelation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.kpair_mem_prod` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.kpair_mem_restrict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.mem_diff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.mem_directImage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.mem_directImage_iff_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.mem_dom` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.mem_dom_restrict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.mem_enumSet` | theorem | propext, Classical.choice | Documented bootstrap |
| `Jech.Chapter01.mem_equivClass` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.mem_finiteSubsets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.mem_functionSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.mem_graph` | theorem |  | None in body graph |
| `Jech.Chapter01.mem_inter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.mem_inverseImage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.mem_inverseImage_iff_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.mem_nfoldProd` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.mem_own_equivClass` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.mem_prod` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.mem_quotient` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.mem_ran` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.mem_symmDiff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.minima_members_inductive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.naryRelationOn_isNaryRelation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.naryValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.naryValue_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.naturalLt` | definition |  | None in body graph |
| `Jech.Chapter01.natural_eq_predecessors` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.natural_induction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.natural_is_successor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.natural_ne_vsucc` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.natural_not_mem_self` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.natural_subsetMinima` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.natural_transitive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.nfoldProd` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.no_universal_set` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.nonempty_class_intersection_isSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.nonempty_iff_ne_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.omega_has_no_subset_maximum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.omega_infiniteSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.omega_not_tFinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.omega_subset_has_minimal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.omega_subset_power_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.omega_transitive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.ordered_pair_eq_iff` | theorem | propext | None in body graph |
| `Jech.Chapter01.packed_parameters_iff` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter01.pair_class_intersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.pair_mem_doublePower` | theorem | propext | None in body graph |
| `Jech.Chapter01.pair_value_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.pairing_unique` | theorem |  | None in body graph |
| `Jech.Chapter01.partitionRelation` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.partitionRelation_isEquivalence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.partitionRelation_quotient` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.partition_part_subset` | theorem |  | None in body graph |
| `Jech.Chapter01.partition_parts_eq_of_common_member` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter01.power_not_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.power_of_weak_power` | theorem |  | None in body graph |
| `Jech.Chapter01.power_unique` | theorem |  | None in body graph |
| `Jech.Chapter01.prod` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.prod_isRelation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.prod_subset_doublePower` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.proper_class_equivalence_example` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.quotient` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.quotient_isPartition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.quotient_partitionRelation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.ran` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.ran_inverse` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.ran_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.ran_subset_doubleUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.realize_boundedExists` | theorem | propext | None in body graph |
| `Jech.Chapter01.realize_boundedForall` | theorem | propext | None in body graph |
| `Jech.Chapter01.realize_congr` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter01.relation_subset_dom_prod_ran` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.replacement_of_weak_replacement` | theorem | propext | None in body graph |
| `Jech.Chapter01.restrict` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.restrict_isFunction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.restrict_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.russellClass_definable` | theorem | propext | None in body graph |
| `Jech.Chapter01.russellClass_proper` | theorem |  | None in body graph |
| `Jech.Chapter01.russell_no_set` | theorem |  | None in body graph |
| `Jech.Chapter01.second_mem_doubleUnion` | theorem |  | None in body graph |
| `Jech.Chapter01.separationPrinciple` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.separation_from_replacement` | theorem | propext | None in body graph |
| `Jech.Chapter01.setRelation` | definition |  | None in body graph |
| `Jech.Chapter01.setRelation_isClassFunction` | theorem |  | None in body graph |
| `Jech.Chapter01.set_ext_iff` | theorem |  | None in body graph |
| `Jech.Chapter01.subclass_isSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.subset_binUnion_left` | theorem | propext | None in body graph |
| `Jech.Chapter01.subset_binUnion_right` | theorem | propext | None in body graph |
| `Jech.Chapter01.subset_members_inductive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.symmDiff` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.tFinite_adjoin` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.tFinite_empty` | theorem | Classical.choice | Documented bootstrap |
| `Jech.Chapter01.tFinite_of_cover` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.tFinite_of_mem_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.transitive_members_inductive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.transitive_nonself_members_inductive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.transitive_vsucc` | theorem | propext | None in body graph |
| `Jech.Chapter01.tuple` | definition | propext | None in body graph |
| `Jech.Chapter01.tuple_eq_iff` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter01.tuple_mem_cartesianPower` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.tuple_mem_classProduct` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter01.tuple_mem_nfoldProd` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.union_of_weak_union` | theorem | propext | None in body graph |
| `Jech.Chapter01.union_unique` | theorem |  | None in body graph |
| `Jech.Chapter01.universalClass` | definition |  | None in body graph |
| `Jech.Chapter01.universalClass_definable` | theorem | propext | None in body graph |
| `Jech.Chapter01.universalClass_proper` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.unrestricted_comprehension_false` | theorem |  | None in body graph |
| `Jech.Chapter01.upair_comm` | theorem | propext | None in body graph |
| `Jech.Chapter01.value` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.value_compose` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.value_eq_of_pair` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.value_inverse_of_pair` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.value_mem_ran` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.value_restrict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter01.vnat_one` | theorem | propext, Classical.choice | Documented bootstrap |
| `Jech.Chapter01.vnat_three` | theorem | propext, Classical.choice | Documented bootstrap |
| `Jech.Chapter01.vnat_two` | theorem | propext, Classical.choice | Documented bootstrap |
| `Jech.Chapter01.vnat_zero` | theorem | Classical.choice | Documented bootstrap |
| `Jech.Chapter01.zero_or_successor_members_inductive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Foundations.PartialReplacement` | definition |  | None in body graph |
| `Jech.Foundations.SingleValued` | definition |  | None in body graph |
| `Jech.Foundations.choice_function_graph_exists` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.class_function_restriction_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Foundations.empty_exists_from_universe_chain` | theorem |  | Documented bootstrap |
| `Jech.Foundations.extensionality` | theorem |  | None in body graph |
| `Jech.Foundations.infinity_jech_from_universe_chain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Foundations.mem_relationalImage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Foundations.pairing` | theorem |  | None in body graph |
| `Jech.Foundations.power_set_axiom` | theorem |  | None in body graph |
| `Jech.Foundations.regularity_jech` | theorem |  | None in body graph |
| `Jech.Foundations.relationalImage` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Foundations.replacement_for_functional_relation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Foundations.separation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Foundations.separation_of_partial_replacement` | theorem | propext | None in body graph |
| `Jech.Foundations.set_exists` | theorem | Classical.choice | Documented bootstrap |
| `Jech.Foundations.set_range_of_set_domain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Foundations.union_axiom` | theorem |  | None in body graph |
| `Jech.Chapter01.Formula.Realize` | definition | propext | None in body graph |
| `Jech.Chapter01.Formula.boundedExists` | definition | propext | None in body graph |
| `Jech.Chapter01.Formula.boundedForall` | definition | propext | None in body graph |
| `Jech.Chapter01.IsRelation.mono` | theorem |  | None in body graph |
