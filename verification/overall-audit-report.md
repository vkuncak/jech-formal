# Overall development verification report

Overall status: **PASSED**.

## Compiled mathematical declarations

The Lean audit checked 8102 public mathematical definitions and theorems.
Its kernel axiom union is `propext`, `Classical.choice`, `Quot.sound`.
No project axiom, placeholder axiom, unsafe dependency, or partial mathematical declaration is permitted.

## Universe and Regularity dependencies

7166 declarations have raw body paths to the universe chain.
These inherited dependencies are retained in the JSON report; they have not been eliminated.
0 such paths survive the explicitly permitted bootstrap boundaries:

- `ConLeche.SetTheory.empty_exists`
- `ConLeche.SetTheory.omega`
- `ConLeche.SetTheory.mem_omega`
- `ConLeche.SetTheory.univChain_one_inductive`

These boundaries provide the upstream empty set and Infinity. A wrapper name does not establish conservativity.
The body graph resolves actual structure projections; it does not treat every field of the SetTheory class as used.

Declarations with Regularity paths outside the bootstrap boundary:

- `Jech.Chapter05.exists_algebraicPointInjection`
- `Jech.Chapter05.exists_internalAlgebraicClosure`
- `Jech.Chapter05.polynomialGraph_ext`
- `Jech.Chapter06.HereditarilyIn`
- `Jech.Chapter06.classCollapse_injective`
- `Jech.Chapter06.classCollapse_isomorphism`
- `Jech.Chapter06.classCollapse_relation_iff`
- `Jech.Chapter06.collectionSet_collects`
- `Jech.Chapter06.collection_principle`
- `Jech.Chapter06.cumulativeHierarchy_exhausts`
- `Jech.Chapter06.cumulativeHierarchy_omega_kpair_closed`
- `Jech.Chapter06.cumulativeHierarchy_subset_iff`
- `Jech.Chapter06.extensionalClass_iff_membership`
- `Jech.Chapter06.hereditarilyIn_empty_iff`
- `Jech.Chapter06.hereditarilyIn_iff`
- `Jech.Chapter06.hereditarilyIn_iff_singletonClosure`
- `Jech.Chapter06.hereditarilyIn_iff_transitiveClosure`
- `Jech.Chapter06.hereditaryClass_largest`
- `Jech.Chapter06.hereditaryClass_transitive`
- `Jech.Chapter06.hereditaryClass_unique`
- `Jech.Chapter06.hereditaryIndicator`
- `Jech.Chapter06.hereditary_class_exists_unique`
- `Jech.Chapter06.hereditary_printed_criterion_counterexample`
- `Jech.Chapter06.integerSet_subset_cumulativeHierarchy_omega`
- `Jech.Chapter06.mem_collectionSet`
- `Jech.Chapter06.mem_cumulativeHierarchy_iff_rank`
- `Jech.Chapter06.mem_cumulativeHierarchy_succ_rank`
- `Jech.Chapter06.mem_scottRepresentative`
- `Jech.Chapter06.mem_scottRepresentative_iff_rank`
- `Jech.Chapter06.membershipCollapse`
- `Jech.Chapter06.membershipCollapse_equation`
- `Jech.Chapter06.membershipCollapse_fixes_transitive`
- `Jech.Chapter06.membershipRecursion`
- `Jech.Chapter06.membershipRecursion_equation`
- `Jech.Chapter06.membershipRecursion_local_characterization`
- `Jech.Chapter06.membershipRecursion_local_solution`
- `Jech.Chapter06.membershipRecursion_on_transitive_set`
- `Jech.Chapter06.membership_classPredecessors`
- `Jech.Chapter06.membership_class_induction`
- `Jech.Chapter06.membership_class_minimal`
- `Jech.Chapter06.membership_induction`
- `Jech.Chapter06.membership_induction_on_transitive_class`
- `Jech.Chapter06.membership_irrefl`
- `Jech.Chapter06.membership_isWellFoundedClass`
- `Jech.Chapter06.membership_isomorphism_rigidity`
- `Jech.Chapter06.membership_local_solution_eq`
- `Jech.Chapter06.membership_predecessors_eq`
- `Jech.Chapter06.membership_recursion_exists_unique`
- `Jech.Chapter06.membership_recursion_unique`
- `Jech.Chapter06.membership_wellFounded`
- `Jech.Chapter06.membership_wellFoundedOn`
- `Jech.Chapter06.minimumClassRank_spec`
- `Jech.Chapter06.mostowski_collapse`
- `Jech.Chapter06.mostowski_membership_collapse`
- `Jech.Chapter06.no_finite_membership_cycle`
- `Jech.Chapter06.no_infinite_membership_descent`
- `Jech.Chapter06.rank_basic_operations_lt_add_omega`
- `Jech.Chapter06.rationalSet_subset_cumulativeHierarchy_omega`
- `Jech.Chapter06.regularity_minimal`
- `Jech.Chapter06.scottCardinal_eq_iff`
- `Jech.Chapter06.scottClass_eq_iff`
- `Jech.Chapter06.scottRepresentative_nonempty_iff`
- `Jech.Chapter06.setRank_binUnion_le`
- `Jech.Chapter06.setRank_cumulativeHierarchy`
- `Jech.Chapter06.setRank_empty`
- `Jech.Chapter06.setRank_eq_membershipClassRank`
- `Jech.Chapter06.setRank_equation`
- `Jech.Chapter06.setRank_functionSet_le`
- `Jech.Chapter06.setRank_integerSet_le_omega`
- `Jech.Chapter06.setRank_isLeast`
- `Jech.Chapter06.setRank_kpair_le`
- `Jech.Chapter06.setRank_le_iff`
- `Jech.Chapter06.setRank_lt_add_omega_of_le_finite`
- `Jech.Chapter06.setRank_mem_of_mem`
- `Jech.Chapter06.setRank_mono`
- `Jech.Chapter06.setRank_ordinal`
- `Jech.Chapter06.setRank_ordinal_eq`
- `Jech.Chapter06.setRank_power`
- `Jech.Chapter06.setRank_power_le`
- `Jech.Chapter06.setRank_prod_le`
- `Jech.Chapter06.setRank_rationalSet_le_omega`
- `Jech.Chapter06.setRank_realSet_le_succ_omega`
- `Jech.Chapter06.setRank_sUnion_le`
- `Jech.Chapter06.setRank_singleton`
- `Jech.Chapter06.setRank_subset_iff`
- `Jech.Chapter06.setRank_upair_le`
- `Jech.Chapter06.standard_number_sets_in_hierarchy`
- `Jech.Chapter06.subset_cumulativeHierarchy_rank`
- `Jech.Chapter06.transitive_class_isomorphism_classes_eq`
- `Jech.Chapter06.transitive_class_isomorphism_identity`
- `Jech.Foundations.regularity_jech`
- `Jech.Chapter05.PolynomialGraph.ofFieldPolynomial`
- `Jech.Chapter05.PolynomialGraph.ofFieldPolynomial_toFieldPolynomial`
- `Jech.Chapter05.PolynomialGraph.toFieldPolynomial_bijective`
- `Jech.Chapter05.PolynomialGraph.toFieldPolynomial_ofFieldPolynomial`
- `Jech.Chapter06.HereditarilyIn.mem`

## Source and coverage checks

Source audit: **PASSED**.
Checked 651 mathematical/audit-entry source files and 8102 public source declarations.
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
| `Jech.Chapter02.CopyOrder` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.DisjointSumOrder` | definition |  | None in body graph |
| `Jech.Chapter02.HasOrdinalType` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.InitialSegmentIsomorphic` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsCantorNormalForm` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsCantorTerms` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsDownwardClosed` | definition |  | None in body graph |
| `Jech.Chapter02.IsFiniteCantorSum` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsFiniteOrdinal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsFiniteSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsGreatestIn` | definition |  | None in body graph |
| `Jech.Chapter02.IsIndecomposableOrdinal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsInfimumOf` | definition |  | None in body graph |
| `Jech.Chapter02.IsInfiniteSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsLeastIn` | definition |  | None in body graph |
| `Jech.Chapter02.IsLimitOrdinal` | definition |  | None in body graph |
| `Jech.Chapter02.IsLinearOrderOn` | inductive |  | None in body graph |
| `Jech.Chapter02.IsLowerBoundOf` | definition |  | None in body graph |
| `Jech.Chapter02.IsMaximalIn` | definition |  | None in body graph |
| `Jech.Chapter02.IsMinimalIn` | definition |  | None in body graph |
| `Jech.Chapter02.IsNondecreasingOrdinalSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsNormalOrdinalFunction` | inductive | Classical.choice | None in body graph |
| `Jech.Chapter02.IsOrderIsomorphism` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsOrdinal` | definition |  | None in body graph |
| `Jech.Chapter02.IsOrdinalSequenceLimit` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsRankFunction` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsRankStageFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsRecursionSolution` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsSequenceIn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsSetCantorNormalForm` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter02.IsSetWellOrderOn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsStrictOrderOn` | inductive |  | None in body graph |
| `Jech.Chapter02.IsSupremumOf` | definition |  | None in body graph |
| `Jech.Chapter02.IsTransfiniteSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsUpperBoundOf` | definition |  | None in body graph |
| `Jech.Chapter02.IsWellFoundedOn` | definition |  | None in body graph |
| `Jech.Chapter02.IsWellFoundedRecursionSolution` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsWellOrderOn` | inductive |  | None in body graph |
| `Jech.Chapter02.OrderIsomorphic` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.OrderLE` | definition |  | None in body graph |
| `Jech.Chapter02.OrderPreserving` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.RelationHolds` | definition |  | None in body graph |
| `Jech.Chapter02.ReverseLexOrder` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.SegmentMatch` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.TaggedSumOrder` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.absorbs_iff_omegaPower` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.arbitrarily_large_limit_ordinals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.bijection_inverse_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.bijection_value_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.bijection_value_inverse` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.bounded_recursion_exists_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.canonicalSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.canonicalSequence_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.canonicalSequence_eq_graph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.canonicalSequence_restrict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.canonicalSequence_solution` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorCoefficientSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorCoefficientSequence_sequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorCoefficientSequence_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorExponentSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorExponentSequence_sequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorExponentSequence_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorPartialSums` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorPartialSums_sequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorPartialSums_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorSequence_normalForm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorSequence_sum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorTerms_exponent_below` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorTerms_member` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorTerms_of_members_pairwise` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorTerms_pairwise` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorTerms_take` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorValue_append` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorValue_cons_ne_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorValue_eq_zero_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorValue_leading_interval` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorValue_leading_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorValue_lt_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorValue_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorValue_take_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantorValue_term_power_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantor_expansion_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantor_expansion_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantor_leading_exponent` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantor_leading_exponent_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantor_leading_term` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantor_normal_form` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantor_normal_form_set` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.cantor_term_remainder_lt` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.codeFiniteFunction` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.codeFiniteFunction_recover` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.codeFiniteFunction_sequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.codeFiniteFunction_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.compose_isBijectionFrom` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.decodeCantorTerms` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.decodeCantorTerms_coefficients` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.decodeCantorTerms_encode` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.decodeCantorTerms_exponents` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.decodeCantorTerms_get` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.decodeCantorTerms_length` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.disjointSum_initialSegment_left` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.disjointSum_initialSegment_right` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.disjointSum_linearOrder` | theorem | propext | None in body graph |
| `Jech.Chapter02.disjointSum_wellOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.dom_recursionSequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.dom_restrict_eq_of_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.downwardClosed_eq_or_initialSegment` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.empty_isWellOrder` | theorem | Classical.choice | Documented bootstrap |
| `Jech.Chapter02.epsilonSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.epsilonSequence_sequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.epsilonSequence_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.epsilonSequence_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.epsilonZero` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.epsilonZero_fixed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.epsilonZero_least` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.epsilonZero_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.exercise_2_10` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.exercise_2_11` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.exercise_2_9_i` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.exercise_2_9_ii` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.finiteCantorSum_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.finiteOrdinal_eq_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.finiteOrdinal_mem_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.finiteSequence_ext` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.finiteSet_iff_bijection_to_natural` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.function_value_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.graph_congr_on` | theorem | propext | None in body graph |
| `Jech.Chapter02.graph_isomorphism_of_increasing_surjective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.hasOrdinalType_of_initialSegments` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.identityOrderMap` | definition |  | None in body graph |
| `Jech.Chapter02.identityOrderMap_bijective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.identityOrderMap_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.image_range_restriction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.increasing_ge_self` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.increasing_not_lt_self` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.indecomposable_iff_absorbs` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.indecomposable_iff_omegaPower` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.indecomposable_of_absorbs` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.infinity_equivalences` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.initialSegment` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.initialSegmentTypes` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.initialSegmentTypes_isOrdinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.initialSegment_hasOrdinalType` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.initialSegment_nested` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.initialSegment_orderType_eq_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.initialSegment_orderType_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.initialSegment_orderType_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.initialSegment_orderType_mem_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.initialSegment_orderType_mem_iff_of_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.initialSegment_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.initialSegments_isomorphic_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.isOrderIsomorphism_iff_preserves_both` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.isSetWellOrder_graph_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.kpair_mem_orderMatchGraph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.kpair_mem_sequenceAppend` | theorem | propext | None in body graph |
| `Jech.Chapter02.limit_empty` | theorem | propext, Classical.choice | Documented bootstrap |
| `Jech.Chapter02.limit_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.mem_finiteOrdinal_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.mem_initialSegment` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.mem_initialSegmentTypes` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.mem_ordinalAdd_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.mem_ordinalMul_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.mem_rankStage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.mem_rankStage_succ_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.mem_sequenceSpace` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.mem_sequenceSup` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.mem_taggedCopy` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.not_initialSegmentIsomorphic_self` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.not_initialSegment_both` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.not_isomorphic_and_initialSegment` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.not_isomorphic_and_reverse_initialSegment` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.not_isomorphic_initialSegment` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.omegaIteration` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.omegaIteration_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.omegaIteration_sequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.omegaIteration_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.omegaIteration_sup_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.omegaIteration_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.omegaPower_absorbs_below` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.omegaPower_add_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.omegaPower_extensive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.omegaPower_mul_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.omegaPower_normal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.omega_mul_two_square` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.omega_ne_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.omega_subset_nonzero_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.omega_subset_omegaPower_fixed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.omega_succ_mul_two` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.one_add_omega_lt_omega_add_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.orderLE_refl` | theorem |  | None in body graph |
| `Jech.Chapter02.orderMatchGraph` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.orderMatchGraph_dom_downward` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.orderMatchGraph_dom_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.orderMatchGraph_isFunction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.orderMatchGraph_isInjective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.orderMatchGraph_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.orderMatchGraph_ran_downward` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.orderMatchGraph_ran_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.orderType` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.orderTypeMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.orderTypeMap_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.orderTypeMap_isomorphism_of_initialSegments` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.orderTypeMap_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.orderType_eq_iff_isomorphic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.orderType_eq_initialSegmentTypes` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.orderType_eq_of_isomorphic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.orderType_initialSegment_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.orderType_isOrdinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.orderType_isomorphic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.orderType_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.orderType_reverseLex_ordinals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.orderType_spec_of_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.orderType_taggedSum_ordinals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.order_automorphism_eq_identity` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.order_automorphism_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.order_isomorphism_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalAdd` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalAdd_assoc` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalAdd_isomorphic_sum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalAdd_left_cancel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalAdd_left_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalAdd_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalAdd_lt_of_ne_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalAdd_mem_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalAdd_mono_left` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalAdd_mono_right` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalAdd_nat_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalAdd_normal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalAdd_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalAdd_remainder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalAdd_right_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalAdd_strictMono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalAdd_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalAdd_succ_left_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalAdd_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalAdd_vnat` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalAdd_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalAdd_zero_left` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalMul` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalMul_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalMul_assoc` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalMul_blocks_ordered` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalMul_isomorphic_product` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalMul_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalMul_mem_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalMul_mono_left` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalMul_mono_right` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalMul_nat_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalMul_ne_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalMul_normal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalMul_omega_add_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalMul_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalMul_one_left` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalMul_right_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalMul_strictMono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalMul_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalMul_two` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalMul_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalMul_vnat` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalMul_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalMul_zero_left` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalPower` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalPower_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalPower_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalPower_mem_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalPower_mono_base` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalPower_nat_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalPower_ne_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalPower_normal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalPower_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalPower_one_left` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalPower_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalPower_strictMono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalPower_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalPower_two` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalPower_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalPower_vnat` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalPower_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalPower_zero_base` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalProductMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalProductMap_initialSegment` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalProductMap_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalProductValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalProductValue_kpair` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalRecursion` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalRecursion_eq_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalRecursion_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalSumMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalSumMap_initialSegment` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalSumMap_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalSumValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalSumValue_left` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinalSumValue_right` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinal_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinal_arithmetic_geometric` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinal_class_intersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinal_class_least` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinal_division` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinal_division_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinal_empty` | theorem | Classical.choice | Documented bootstrap |
| `Jech.Chapter02.ordinal_eq_of_isomorphic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinal_induction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinal_members_inductive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinal_mul` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinal_natural` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinal_of_transitive_of_members` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinal_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinal_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinal_recursion_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinal_representative_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinal_sequenceSup` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinal_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ordinals_properClass` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.pairCoordinates` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.pairCoordinates_kpair` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.pairFirst` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.pairFirst_kpair` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.pairSecond` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.pairSecond_kpair` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.ran_graph_eq_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.rankStage` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.rankStageFamily_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.rankStage_eq_carrier_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.rankStage_first_entry` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.rankStage_height` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.rankStage_height_stable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.rankStage_isStageFamily` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.rankStage_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.rankStage_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.rankStage_no_earlier_entry` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.rankStage_not_stable_before_height` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.rankStage_rank_eq_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.rankStage_rank_isLeast` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.rankStage_stable_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.rankStage_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.rankStage_subset_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.rankStage_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.rankStage_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.rank_function_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.recursionSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.recursionSequence_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.recursionSequence_isFunction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.recursionSequence_restrict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.recursionSequence_solution` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.recursion_solution_range` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.recursion_solution_restrict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.recursion_solution_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.relationGraph` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.relationGraph_isRelationOn` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.relationHolds_graph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.restrict_graph_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.restrict_restrict_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.reverseLex_initialSegment` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.reverseLex_kpair` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.reverseLex_linearOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.reverseLex_wellOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.sequenceAppend` | definition |  | None in body graph |
| `Jech.Chapter02.sequenceSpace` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.sequenceSup` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.sequenceSup_graph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.sequenceSup_limit_of_terms_below` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.sequenceSup_subset_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.sequence_enumerates_range` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.setCantorNormalForm_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.setWellOrder_comparison` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.setWellOrder_orderTypeMap` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.setWellOrder_unique_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.set_recursion_exists_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.subset_union_of_mem` | theorem |  | None in body graph |
| `Jech.Chapter02.taggedCopy` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.taggedCopy_disjoint` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.taggedCopy_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.taggedCopy_second_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.taggedSumCarrier` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.taggedSum_disjoint` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.taggedSum_forget_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.taggedSum_linearOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.taggedSum_wellOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.transfiniteSequence_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.transfinite_induction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.transfinite_induction_class` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.transfinite_recursion_exists_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.transitive_iff_subset_power` | theorem |  | None in body graph |
| `Jech.Chapter02.transitive_iff_union_subset` | theorem |  | None in body graph |
| `Jech.Chapter02.two_mul_omega_lt_omega_mul_two` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.union_subset_iff` | theorem |  | None in body graph |
| `Jech.Chapter02.value_compose_from` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.value_graph_on` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.value_identityOrderMap` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.value_orderTypeMap` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.value_sequenceAppend_last` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.value_sequenceAppend_of_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.value_subset_sequenceSup` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.wellFoundedHeight` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.wellFoundedHeight_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.wellFoundedRank` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.wellFoundedRank_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.wellFoundedRank_isFunctionOn` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.wellFoundedRank_isRankFunction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.wellFoundedRank_lt` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.wellFoundedRank_mem_height` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.wellFoundedRank_member_in_range` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.wellFoundedRank_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.wellFoundedRank_range_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.wellFoundedRank_range_transitive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.wellFoundedRank_subset_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.wellFoundedRecursion` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.wellFoundedRecursion_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.wellFoundedRecursion_isFunctionOn` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.wellFoundedRecursion_solution` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.wellFounded_rank_exists_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.wellFounded_recursion_exists_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.wellFounded_recursion_solution_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.wellOrder_comparable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.wellOrder_comparison` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.wellOrder_hasOrdinalType` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.wellOrder_unique_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.AtMostCountable` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.CanonicalPairOrder` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.CardinalLE` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.CardinalLT` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.CountableSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.DedekindFinite` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.DedekindInfinite` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.EquinumerousSets` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.FiniteOrdinalSequenceOrder` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.HasOrdinalCardinality` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.IsBoundedSubset` | definition |  | None in body graph |
| `Jech.Chapter03.IsCardinal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.IsCofinalMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.IsCofinalSubset` | definition |  | None in body graph |
| `Jech.Chapter03.IsFiniteOrdinalSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.IsIncreasingCofinalSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.IsInjectionFrom` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.IsLimitCardinal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.IsOrdinalPair` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.IsRegularCardinal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.IsSingularCardinal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.IsSmallCover` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.IsSuccessorCardinal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.IsWeaklyInaccessible` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.IsWellOrderable` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ProjectsOnto` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.UncountableSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.aleph` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.aleph_add_omega_singular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.aleph_cardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.aleph_extensive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.aleph_finiteSequences_initialSegment` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.aleph_finiteSubsets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.aleph_infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.aleph_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.aleph_isLimit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.aleph_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.aleph_limit_cofinal_cardinals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.aleph_mem_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.aleph_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.aleph_ne_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.aleph_normal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.aleph_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.aleph_range_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.aleph_square` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.aleph_strict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.aleph_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.aleph_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.aleph_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.arbitrarily_large_aleph_fixed_points` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.arbitrarily_large_singular_cardinals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.atMostCountable_binUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.atMostCountable_directImage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.atMostCountable_finite_sUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.atMostCountable_iff_cardinalLE_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.atMostCountable_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.atMostCountable_of_cover` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.atMostCountable_prod` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.atMostCountable_sequenceValues` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.atMostCountable_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.bernsteinSandwichMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.bernstein_sandwich` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.binarySupport` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.binarySupport_characteristic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.bounded_of_not_cofinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalExponentialCode` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalExponentialMap_orderPreserving` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalGamma` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalGammaMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalGammaMap_eq_orderTypeMap` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalGammaMap_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalGamma_eq_orderTypeMap` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalGamma_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalGamma_mem_squareType` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalGamma_order_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalGamma_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalGamma_surjective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalGamma_surjective_on_square` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalPairBound` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalPairOrder_class_least` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalPairOrder_downward_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalPairOrder_kpair` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalPairOrder_square` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalPairOrder_trichotomy` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalPredecessors` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalPredecessors_eq_initialSegment` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalPredecessors_wellOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalPredecessors_zero_pair` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalSquareType` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalSquareType_arbitrarily_large_fixed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalSquareType_eq_gamma_cut` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalSquareType_extensive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalSquareType_infinite_cardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalSquareType_le_omegaPower` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalSquareType_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalSquareType_normal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalSquareType_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalSquareType_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.canonicalSquareType_strict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cantor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cantor_bernstein` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cantor_diagonal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalLE_congr` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalLE_finiteSequences` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalLE_finiteSubsets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalLE_iff_subset_of_cardinals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalLE_of_ordinal_surjection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalLE_of_projectsOnto_with_choice` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalLE_of_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalLT_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalLT_iff_mem_of_cardinals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalOf` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalOf_cardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalOf_eq_finite_size` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalOf_eq_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalOf_eq_of_cardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalOf_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalOf_minimal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalOf_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalOf_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalPowerCarrier` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalPower_congr` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalPower_mono_base` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalPower_mono_exponent` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalPower_one_base` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalPower_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalPower_product` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalPower_sum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalPower_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalPower_zero_base` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalProductCarrier` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalProduct_assoc` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalProduct_comm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalProduct_congr` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalProduct_le_infinite_cardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalProduct_sum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalSuccessor` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalSuccessor_cardinalLT` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalSuccessor_gt` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalSuccessor_isCardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalSuccessor_le_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalSuccessor_lt_double_exponent` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalSuccessor_lt_double_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalSuccessor_minimal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalSuccessor_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalSuccessor_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalSuccessor_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalSumCarrier` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalSum_assoc` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalSum_comm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalSum_congr` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalSum_disjoint_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalSum_le_infinite_cardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinalSum_product` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinal_above` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinal_exists_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinal_lt_binary_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinal_lt_power_cofinality` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinal_lt_power_of_cofinality_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinal_lt_power_of_ordinal_base` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinal_lt_power_of_two_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinal_lt_self_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinal_sup` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cardinal_sup_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.characteristicFunction` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.characteristicFunction_typed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.characteristicValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.characteristic_binarySupport` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinalMap_comp_nondecreasing` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinalMap_iff_above` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinalMap_increasing_refinement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinalSubset_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinalSubset_increasing_enumeration` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinal_diagonal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinality` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinality_add_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinality_aleph_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinality_aleph_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinality_eq_of_nondecreasing` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinality_idempotent` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinality_isCardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinality_isLimit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinality_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinality_le_of_cofinalMap` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinality_le_orderType` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinality_le_small_cover` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinality_leastAlephFixed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinality_least_small_cover` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinality_minimal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinality_normal_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinality_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinality_omega_add_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinality_regular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinality_small_cover` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.cofinality_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.compose_isFunctionOnto` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.containingPart` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.containingPart_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.countable_directImage_atMostCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.countable_iff_atMostCountable_and_infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.countable_nonempty_finite_sUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.countable_subset_atMostCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.countable_union_ordinal_cardinal_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.dedekindFinite_finite_sUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.dedekindFinite_iff_no_omega_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.dedekindInfinite_iff_countable_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.dedekindInfinite_iff_omega_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.dedekindInfinite_iff_self_injection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.dedekindInfinite_of_omega_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.double_power_equinumerous_binary` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.empty_mem_hartogs` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.empty_union_countability` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.equinumerousSets_iff_assignment` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.equinumerousSets_iff_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.equinumerous_of_inverse` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.exercise_3_12` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.exercise_3_13` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteInjectiveSequences` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteInjectiveSequences_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteOrdinalSequenceCode` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteOrdinalSequenceCode_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteOrdinalSequenceCode_mem_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteOrdinalSequenceCode_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteOrdinalSequenceOrder_class_least` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteOrdinalSequenceOrder_wellOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteOrdinalSequence_of_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSequenceList` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSequenceList_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSequenceList_length` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSequenceList_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSequenceList_of_domain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSequencePredecessors` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSequence_mem_iff_list` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSequence_range_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSequence_range_surjective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSequences` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSequences_congr` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSequences_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSequences_downward_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSequences_infinite_cardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSequences_initialSegment` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSequences_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSequences_omega_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSequences_orderType` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSequences_projectsOnto_finiteSubsets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSequences_wellOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSet_binUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSet_dedekindFinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSet_directImage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSet_hasOrdinalCardinality` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSet_iff_cardinalOf_mem_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSet_iff_finite_list` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSet_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSet_induction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSet_of_cover` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSet_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSet_prod` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSet_sUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSet_singleton` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSet_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSubsets_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSubsets_equinumerous_of_sequences` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finiteSubsets_infinite_cardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.finite_ordinal_iff_mem_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.firstPreimage` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.firstPreimage_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.functionSet_empty_codomain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.functionSet_empty_domain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.functionSet_singleton` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.graph_isFunctionOnto` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.graph_isInjectionFrom` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.hartogs` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.hartogs_cardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.hartogs_congr` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.hartogs_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.hartogs_eq_of_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.hartogs_injection_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.hartogs_member_properties` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.hartogs_minimal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.hartogs_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.hartogs_ne_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.hartogs_not_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.hartogs_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.hartogs_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.hartogs_transitive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.identity_increasing_cofinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.image_diff_of_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.increasing_cofinal_comp` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.infiniteSuccessorMapValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.infiniteSuccessorMapValue_zero_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.infinite_cardinal_aleph_index_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.infinite_cardinal_isLimit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.infinite_cardinal_is_aleph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.infinite_cardinal_regular_or_singular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.infinite_cardinal_square` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.infinite_cardinal_successor_or_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.infinite_cardinal_sum_product` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.injection_enumeration_length_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.inverseImage_power_injection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.isOrdinalPair_kpair` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.iteration_difference` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.leastAlephFixed` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.leastAlephFixed_iteration` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.leastAlephFixed_singular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.leastAlephFixed_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.least_ordinal_cardinality` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.mem_aleph_limit_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.mem_canonicalPredecessors` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.mem_cardinalSumCarrier` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.mem_finiteSequenceList_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.mem_finiteSequencePredecessors` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.mem_finiteSequences` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.mem_hartogs_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.mem_hartogs_iff_orderType` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.mem_orbitClosure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.mem_sequenceValues` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.mem_two_iff` | theorem | propext, Classical.choice | Documented bootstrap |
| `Jech.Chapter03.mem_wellOrderCodes` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.minimal_cofinalMap_increasing` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.naturalListCode` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.naturalListCode_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.naturalListCode_mem_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.natural_finiteSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.natural_isCardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.naturals_equinumerous_iff_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.no_injection_into_small_ordinal_product` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.normal_increasing_cofinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.normal_iteration_cofinality_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.normal_iteration_terms_below` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.omegaIteration_image_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.omegaIteration_mem_carrier` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.omega_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.omega_dedekindInfinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.omega_isCardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.omega_isLimitCardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.omega_square_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.omega_square_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.omega_subset_aleph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.omega_subset_infinite_cardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.omitted_orbit_vnat_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.orbitClosure` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.orbitClosure_step` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.orbitClosure_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.orbitClosure_unfold` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.orderType_le_of_increasing_assignment` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.orderType_subset_ordinal_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ordinalLeast` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ordinalLeast_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ordinalLeast_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ordinalMax` | definition |  | None in body graph |
| `Jech.Chapter03.ordinalMax_eq_either` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ordinalMax_eq_left` | theorem | propext | None in body graph |
| `Jech.Chapter03.ordinalMax_eq_right` | theorem | propext | None in body graph |
| `Jech.Chapter03.ordinalMax_mem_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ordinalPair_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ordinalPair_of_mem_square` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ordinalSection` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ordinalSection_isInjectionFrom` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ordinalSection_rightInverse` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ordinalSquare_equinumerous_type` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ordinal_cardinalLT_hartogs` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ordinal_cover_injection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ordinal_infinite_iff_omega_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ordinal_injection_orderType` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ordinal_max` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ordinal_mem_hartogs` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ordinal_orderPreserving_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ordinal_orderPreserving_extensive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ordinal_sup_of_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.partition_projectsOnto` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.powerSet_equinumerous_binaryFunctions` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.power_adjoin_eq_union_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.power_projectsOnto_cardinalSuccessor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.power_square_projectsOnto_hartogs` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.projectionFiber` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.projectionPartition` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.projectionPartition_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.projectionPartition_isPartition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.projectsOnto_iff_partition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.projectsOnto_of_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.reflexiveWellOrderCode` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.reflexiveWellOrderCode_diagonal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.reflexiveWellOrderCode_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.regular_limit_aleph_eq_index` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.regular_unbounded_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.relationOn_subset_square` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.sequenceValues` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.singleton_isInjection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.singletons_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.singular_iff_small_cover` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.small_domain_bounded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.small_ordinal_image_omits` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.small_subset_bounded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.small_subset_orderType_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.strict_cofinalMap_domain_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.subset_orbitClosure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.subsetsOfSize` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.subsetsOfSize_isInjection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.successorCardinal_not_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.successor_cardinalLE_of_omega_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.sumCase` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.sumCase_left` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.sumCase_right` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.sumLeft` | definition | Classical.choice | Documented bootstrap |
| `Jech.Chapter03.sumLeft_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.sumRight` | definition | Classical.choice | Documented bootstrap |
| `Jech.Chapter03.sumRight_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.surjection_value_surjective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.uncountable_iff_not_atMostCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.uncountable_limit_aleph_index` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.vnat_cardinalLE_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.vnat_enumeration` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.vnat_equinumerous_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.vnat_isCardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.weaklyInaccessible_aleph_fixed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.wellOrderCodeType` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.wellOrderCodeType_pair` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.wellOrderCodes` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.wellOrderCodes_cardinalLE_power_square` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.wellOrder_pullback` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.wellOrderable_iff_hasOrdinalCardinality` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ContinuedFractionMatrix` | inductive |  | None in body graph |
| `Jech.Chapter04.ContinuumHypothesis` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ContinuumSubsetDichotomy` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.CountableChoice` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.CountableOrderCodeIsomorphic` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.CountableOrderLT` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.CountableOrderValid` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.CutLT` | definition |  | None in body graph |
| `Jech.Chapter04.CutPairLT` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.HasCountableChainCondition` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.HasNoEndpoints` | inductive |  | None in body graph |
| `Jech.Chapter04.HasNoMaximalNodes` | definition |  | None in body graph |
| `Jech.Chapter04.HasSmallOscillation` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.HasTopologicalCountableChainCondition` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.Homeomorphic` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IntegerLT` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsBaireRefinement` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsBasisFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsBasisOn` | definition |  | None in body graph |
| `Jech.Chapter04.IsBorel` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsCaratheodoryMeasurable` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsCauchySequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsClosed` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsCompactSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsCompleteMeasureOn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsCompleteMetric` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsCompleteOrderOn` | inductive |  | None in body graph |
| `Jech.Chapter04.IsCondensationPoint` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsContinuousAt` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsContinuousFrom` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsContractingOn` | definition |  | None in body graph |
| `Jech.Chapter04.IsCylinderRefinement` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsDedekindCut` | inductive |  | None in body graph |
| `Jech.Chapter04.IsDedekindCutPair` | definition |  | None in body graph |
| `Jech.Chapter04.IsDenseOrderOn` | inductive |  | None in body graph |
| `Jech.Chapter04.IsDenseSubset` | definition |  | None in body graph |
| `Jech.Chapter04.IsDisjointSetSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsFSigma` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsFinitePartialOrderIso` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.IsFirstCategory` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsGDelta` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsHausdorffSpace` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsHomeomorphismFrom` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsImmediateSuccessor` | definition |  | None in body graph |
| `Jech.Chapter04.IsIntervalCode` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsIsolatedPoint` | definition |  | None in body graph |
| `Jech.Chapter04.IsLebesgueMeasurable` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsLimitPoint` | definition |  | None in body graph |
| `Jech.Chapter04.IsMeasureOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.IsMetricBallRefinement` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.IsMetricOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.IsMetrizable` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsNeighborhood` | definition |  | None in body graph |
| `Jech.Chapter04.IsNowhereDense` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsOpen` | definition |  | None in body graph |
| `Jech.Chapter04.IsOrderEmbeddingFrom` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsOrderInsertion` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsOrderedFieldIsomorphism` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.IsOrderedFieldOn` | inductive |  | None in body graph |
| `Jech.Chapter04.IsOuterMeasure` | inductive |  | None in body graph |
| `Jech.Chapter04.IsPerfectBallRoot` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.IsPerfectBallSplit` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.IsPerfectSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsPerfectTree` | definition | Classical.choice | Documented bootstrap |
| `Jech.Chapter04.IsPolishSpace` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsProbabilityMeasureOn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsSecondCountable` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsSeparable` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsSeparableMetric` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsSequentialTree` | inductive |  | None in body graph |
| `Jech.Chapter04.IsSetAlgebra` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.IsSigmaAlgebra` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.IsT1Space` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsTopologicallyDense` | definition | Classical.choice | Documented bootstrap |
| `Jech.Chapter04.IsTopologyOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.MetricConverges` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.NoImmediatePredecessor` | definition |  | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint` | inductive |  | None in body graph |
| `Jech.Chapter04.RationalLT` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.RealFieldPoint` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.RealLT` | definition |  | None in body graph |
| `Jech.Chapter04.SplitsIn` | definition |  | None in body graph |
| `Jech.Chapter04.SuslinHypothesis` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.UnaryPosition` | definition |  | None in body graph |
| `Jech.Chapter04.algebraicSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.algebraicSet_subset_realSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.algebraic_atMostCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.algebraic_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.backAndForthMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.backAndForthMap_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.backAndForthRound` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.backAndForthRound_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.backAndForthStage` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.backAndForthStage_directed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.backAndForthStage_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.backAndForthStage_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.backAndForthStage_subset_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.backAndForthStage_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.backAndForthStage_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.backAndForthStates` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.backAndForthStates_counter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.backAndForthStep` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireBasis` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireBasis_atMostCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireBasis_family` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCategoryPoint` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCategoryPoint_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCategoryPoint_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCauchyCutoff` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCauchyCutoff_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCauchyCutoff_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCauchyLimit` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCauchyLimit_agrees` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCauchyLimit_converges` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCauchyLimit_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCauchyLimit_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCons` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCons_head_tail` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCons_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCons_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCons_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCountablePowerMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCountablePowerMap_homeomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCylinder` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCylinderAt` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCylinderAt_domain_long` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCylinderAt_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCylinderAt_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCylinderAt_refines` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCylinderAt_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCylinderAt_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCylinderChoice` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCylinderChoice_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCylinderStates` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCylinderStates_counter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCylinderStep` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCylinder_antitone` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCylinder_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCylinder_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCylinder_iff_unaryDigits` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCylinder_inhabited` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCylinder_open` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCylinder_preimage_measurable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireCylinder_preimage_outer_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireDeinterleave` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireDistance` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireDistance_lt_radius_agree` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireDistance_lt_radius_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireDistance_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireDistance_nonnegative` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireDistance_of_ne` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireDistance_self` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireDistance_symm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireDistance_ultrametric` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireDistance_zero_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireExtend` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireExtend_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireExtend_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireFirstDifference` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireFirstDifference_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireFirstDifference_symm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireFlatten` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireFlatten_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireFlatten_reshape` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireFlatten_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireHeadTail_prefix` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImageCenterSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImageMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImageMap_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImageMap_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImageMap_onto` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImageParameter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImageParameter_nested` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImageParameter_prefix` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImageParameter_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImageParameter_small` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImageParameter_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImageParameter_step` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImageParameter_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImageParameter_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImagePoint` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImagePoint_prefix_close` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImagePoint_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImagePoint_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImagePoint_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImageRoot` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImageRoot_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImageState` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImageStateStep` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImageState_index` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImageState_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireImageState_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireInterleave` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireInterleaveMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireInterleaveMap_homeomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireInterleave_coordinate` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireIntervalAt` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireIntervalAt_refines` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireIntervalAt_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireIntervalAt_valid` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireIntervalAt_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireIntervalChoice` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireIntervalChoice_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireIntervalStates` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireIntervalStates_counter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireIntervalStep` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireMeasurableSets` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireMeasure` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireMetric` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireMetric_ball_dyadic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireMetric_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireMetric_separable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireMetric_topology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePerfectKernel` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePerfectKernel_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePower` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePowerObservation` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePowerObservation_rows` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePowerProjection` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePowerProjection_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePowerTopology` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePower_homeomorphisms` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePower_isTopology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePrefix` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePrefixCylinder_succ_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePrefix_eq_of_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePrefix_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePrefix_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePrefix_self_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePrefix_subset_iff_firstDifference` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePrefix_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePreimageCode` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePreimageCode_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePreimageParameter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePreimageParameter_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePreimageParameter_step` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePreimageParameter_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePreimageParameter_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePreimageRoot` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePreimageRoot_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePreimageState` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePreimageStateStep` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePreimageState_index` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePreimageState_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bairePreimageState_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireProbabilityDecoder` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireProbabilityDecoder_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireProbabilityDecoder_onto` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireProbabilityDecoder_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireProbabilityFactors` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireProbabilityFactors_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireProbabilityFactors_product` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireProbabilityFactors_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireReshape` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireReshape_flatten` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireReshape_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireReshape_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireRowsSquare` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireRowsSquare_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireRowsSquare_rows` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireSpace` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireSquareFactor` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireSquareFactor_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireSquareFactor_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireSquareObservation` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireSquareObservation_square` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireSquareRows` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireSquareRows_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireSquareRows_square` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireSquareTopology` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireSquare_isTopology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireTail` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireTail_cons` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireTail_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireTail_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireTopology` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireTopology_eq_observation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireUnary` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireUnaryMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireUnaryMap_bijective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireUnaryMap_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireUnaryMap_inverse_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireUnaryMap_inverse_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireUnaryMap_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireUnary_decode` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireUnary_homeomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireUnary_image_cylinder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireUnary_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireUnary_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireUnary_mem_cantor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireUnary_one_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireUnary_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baireUnary_value_eq_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_borel_measurable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_cantor_bendixson` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_category_order` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_complete_measure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_countablePower_homeomorphic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_cylinder_measurable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_cylinder_measure_unary` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_homeomorphic_irrationalUnitInterval` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_homeomorphic_irrationals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_isBasis` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_isMetric` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_isTopology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_measurable_sigmaAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_nested_point` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_not_firstCategory` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_open_measurable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_open_prefix` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_points_differ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_polish` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_probability_measure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_refinement_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_secondCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_separable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_space_category` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_square_homeomorphic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_t1` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.baire_uncountable_kernel_perfect` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.basisOpenCode` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.basisOpenCode_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.basisOpenCode_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.basis_topologyFromBasis` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.bijection_image_eq_inverse_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.binaryMarks` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.binaryMarks_unbounded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.binarySequence_append` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.binarySequence_append_ne` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.binarySequence_of_subgraph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.binarySequences_atMostCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.binarySequences_subset_natural` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.binary_path_mem_cantor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.borelSets` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.borel_countable_inter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.borel_countable_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.borel_isSigmaAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.borel_lebesgue_measurable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.borel_minimal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.borel_subset_caratheodory` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.boundedMetric` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.boundedMetric_ball` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.boundedMetric_bounds` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.boundedMetric_cauchy_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.boundedMetric_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.boundedMetric_complete_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.boundedMetric_converges_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.boundedMetric_isMetric` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.boundedMetric_lt_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.boundedMetric_separable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.boundedMetric_topology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.canonicalFieldRational` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.canonicalFieldRationalImage` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.canonicalFieldRationalImage_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.canonicalFieldRationalImage_dense` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.canonicalFieldRationalImage_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.canonicalFieldRationalMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.canonicalFieldRationalMap_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.canonicalFieldRationalMap_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.canonicalFieldRational_code` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.canonicalFieldRational_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBasis` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBasis_family` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBendixsonIndex` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBendixsonIndex_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBendixsonIndex_least` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBendixsonIndex_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBendixsonIsolationCode` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBendixsonIsolationCode_isInjection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBendixsonKernel` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBendixsonKernel_perfect` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBendixsonKernel_removed_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBendixsonKernel_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBendixsonStage` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBendixsonStage_antitone` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBendixsonStage_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBendixsonStage_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBendixsonStage_stabilizes` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBendixsonStage_stable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBendixsonStage_strict_before_index` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBendixsonStage_subset_initial` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBendixsonStage_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBendixsonStage_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBendixson_decomposition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBendixson_removed_at_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBendixson_removed_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorBendixson_uncountable_decomposition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCoverCodes` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCoverCost` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCoverCosts` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCoverCosts_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCoverSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCoverSets` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCoverSets_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCover_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCover_open` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCover_tag` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCover_typed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCylinder` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCylinderWeight` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCylinderWeight_children` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCylinderWeight_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCylinderWeight_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCylinderWeight_pos` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCylinder_antitone` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCylinder_children` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCylinder_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCylinder_compact` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCylinder_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCylinder_eq_inter_baire` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCylinder_inhabited` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCylinder_open` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorCylinder_two_points` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorEventuallyZero` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorEventuallyZero_atMostCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorEventuallyZero_dense` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorInfinitelyManyOnes` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorInfinitelyManyOnesTopology` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorInfinitelyManyOnes_complement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorInfinitelyManyOnes_complement_atMostCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorInfinitelyManyOnes_iff_marks` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorInfinitelyManyOnes_isTopology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorMeasurableSets` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorMeasure` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorMetric` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorMetric_ball_dyadic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorMetric_compact` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorMetric_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorMetric_separable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorMetric_topology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorOuterMeasure` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorOuter_cylinder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorOuter_isOuterMeasure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorPrefix_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorPrefix_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorPrefix_self_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorSpace` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorTopology` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorTopology_eq_subspace` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorUnaryDecode` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorUnaryDecode_cylinder_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorUnaryDecode_encode` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorUnaryDecode_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorUnaryDecode_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorUnaryException_null` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorZeroExtend_in_cylinder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantorZeroExtend_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_borel_measurable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_closed_in_baire` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_compact` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_complete_measure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_countable_cover_weight` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_countable_outer_null` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_cylinder_measurable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_cylinder_measure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_every_point_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_finite_cover_weight` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_inhabited` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_inter_open` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_isBasis` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_isMetric` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_isTopology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_measurable_sigmaAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_open_iff_ambient` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_open_measurable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_open_prefix` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_perfect` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_polish` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_probability_measure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_secondCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_separable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_singleton_outer_null` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cantor_subset_baire` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.caratheodoryMeasure` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.caratheodoryMeasure_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.caratheodoryMeasure_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.caratheodoryMeasure_isMeasure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.caratheodoryMeasure_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.caratheodorySequence_subsets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.caratheodorySets` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.caratheodory_algebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.caratheodory_countable_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.caratheodory_disjoint_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.caratheodory_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.caratheodory_inter_prefix_sum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.caratheodory_prefix_sum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.caratheodory_sigmaAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedBaireDense` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedBaireDense_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedBaireDense_dense` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedBaireDense_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedBaireSets` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedBaire_separable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedMetricBall` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedMetricBall_center` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedMetricBall_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedMetricBall_inside_ball` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedMetricBall_pair_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedMetricBall_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedMetricBalls_disjoint` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedOrderInterval` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedOrderInterval_compact` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedOrderInterval_left` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedOrderInterval_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedOrderInterval_right` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedRealInterval_distance_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedSets` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedTree` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedTree_bijection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedTree_isTree` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedTree_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedTree_noMaximal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closedTree_treePaths` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closed_descending_stabilizes` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closed_iff_closure_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closed_inter_subspace` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closed_isBorel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closed_isFSigma` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closed_sets_pruned_trees` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closed_subspace_polish` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closed_subspace_separable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closure_eq_of_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.closure_iff_basis_meets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.codedClosedInterval` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.codedEnumerationValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.codedEnumerationValue_recovers` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.codedEnumerationValue_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.codedOpenInterval` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.compact_continuous_bijection_homeomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.compact_continuous_injection_embedding` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.compact_continuous_injection_metric` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.compact_countable_cover_prefix` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.complement_dense_of_interior_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.completeFieldOrderMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.completeFieldOrderMap_fieldIsomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.completeFieldOrderMap_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.completeFieldOrderMap_rational` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.completeFieldPointMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.completeFieldPointMap_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.completeFieldPointMap_inv` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.completeFieldPointMap_lt_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.completeFieldPointMap_mul` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.completeFieldPointMap_neg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.completeFieldPointMap_rational` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.completeFieldPointMap_surjective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.completeFieldPointMap_zero_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.completeField_order_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.complete_countable_dense_order_isomorphic_reals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.complete_orderedField_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.complete_separable_metric_baire_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.complete_separable_metric_isPolish` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.completionExtension` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.completionExtension_agrees` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.completionExtension_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.completionExtension_supremum_formula` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.complexSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.complex_equinumerous_reals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.condensationSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.condensationSet_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.condensationSet_diff_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.condensationSet_eq_empty_of_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.condensationSet_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.condensationSet_subset_closed_remainder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.condensationSet_subset_closure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.condensationSet_subset_of_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.constant_omega_range` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionAction` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.continuedFractionAction_decreasing` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.continuedFractionAction_den_pos` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.continuedFractionAction_endpoints` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.continuedFractionAction_increasing` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.continuedFractionAction_step` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.continuedFractionConvergent` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionConvergent_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionConvergents` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionConvergents_converges` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionDigit` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionDigit_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionDigits` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionEndpoints` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionEndpoints_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionEndpoints_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionExpansion` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionExpansion_left_inverse` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionExpansion_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionExpansion_reconstruct` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionExpansion_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionFieldAction` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionFieldAction_between` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionFieldAction_rational` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionFieldAction_step` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionInterval` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionInterval_distance_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionInterval_nested` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionLeft` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.continuedFractionMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionMap_bijective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionMap_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionMap_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionMap_inverse_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionMap_inverse_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionMap_onto` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionMatrix` | definition |  | None in body graph |
| `Jech.Chapter04.continuedFractionMatrix_congr` | theorem |  | None in body graph |
| `Jech.Chapter04.continuedFractionMatrix_den_growth` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter04.continuedFractionMatrix_den_pos` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter04.continuedFractionMatrix_determinant` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.continuedFractionMatrix_endpoints_lt` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.continuedFractionMatrix_interval_mono` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.continuedFractionMatrix_nested` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.continuedFractionMatrix_rational_denominator` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.continuedFractionMatrix_strict_nested` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.continuedFractionMatrix_width` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.continuedFractionMatrix_width_bound` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.continuedFractionMatrix_width_small` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.continuedFractionReal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionReal_between_zero_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionReal_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionReal_interior` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionReal_irrational` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionReal_mem_unit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionReal_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionReal_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionRemainder` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionRemainder_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionRemainder_reconstruct` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionRemainders` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionRemainders_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFractionRight` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.continuedFractionStep` | definition |  | None in body graph |
| `Jech.Chapter04.continuedFractionStep_separated` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.continuedFraction_cylinder_iff_interval` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFraction_digit_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFraction_homeomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFraction_interval_agreement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFraction_prefix_iff_digits` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuedFraction_surjective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuityPoints` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuityPoints_gDelta_of_radii` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuityPoints_metric_gDelta` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuousAt_of_smallOscillation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuousAt_smallOscillation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuousRealFunctions` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuousRealFunctions_equinumerous_reals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuous_from_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuous_iff_at` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuous_real_ext_on_dense` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuous_to_bairePower_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuous_to_baireSquare_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuous_to_hilbert_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuous_to_observation_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuumHypothesis_iff_aleph_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuumHypothesis_iff_subsetDichotomy` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.continuumHypothesis_of_subsetDichotomy` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableLinearOrderCodes` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableLinearOrderTypes` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrderAmbient` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrderCarrier` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrderIsoRelation` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrderIsoRelation_equivalence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrderMarkerIndex` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrderPoint` | definition | Classical.choice | Documented bootstrap |
| `Jech.Chapter04.countableOrderPoint_eq_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrderPoint_lt_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrderPoint_mem_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrderStructure` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrderStructure_isomorphic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrderStructure_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrderType` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrderType_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrderType_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrder_adjacent` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrder_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrder_integer_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrder_isomorphic_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrder_isomorphism_fixes_markers` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrder_isomorphism_marker_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrder_isomorphism_nonzero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrder_linearOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrder_markerIndex_increasing` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrder_markerIndex_surjective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrder_marker_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrder_marker_noPredecessor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrder_marker_successor_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countableOrder_noPredecessor_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countable_dense_orders_isomorphic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countable_endpoint_enumeration` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countable_labels_stabilize` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.countable_real_set_fSigma` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.coverCost` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.coverCost_flatten` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.coverCost_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.coverCosts_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.coverOuterMeasure` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.coverOuterMeasure_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.coverOuterMeasure_isOuterMeasure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.coverOuterValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.coverOuterValue_approx` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.coverOuterValue_countable_subadd` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.coverOuterValue_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.coverOuterValue_le_cover` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.coverOuterValue_le_generator` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.coverOuterValue_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.coverOuterValue_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.coverUnion` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.coverUnion_flatten` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.coverUnion_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cover_measurable_of_generator_split` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cutTransportMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cutTransportMap_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cut_le_iff` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.cut_upper_union_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.cylinder_refinement_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dedekindCutPairMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dedekindCutPairMap_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dedekindCutPair_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dedekindCutPair_iff_source` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.dedekindCutPairs` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dedekindCutPairs_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dedekindCut_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dedekindCuts` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dedekindCuts_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dedekindCuts_dense` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dedekindCuts_linearOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dedekindCuts_noEndpoints` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dedekindCuts_union_supremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dedekind_completion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dedekind_completion_embedding` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.denseClosedLowerSection` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.denseClosedLowerSection_supremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.denseCutMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.denseCutMap_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.denseLowerSection` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.denseLowerSection_isCut` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.denseLowerSection_supremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.denseLowerSection_surjective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dense_center_in_ball` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dense_extension_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dense_iff_basis_meets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dense_iff_closure_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dense_intersection_open` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dense_intervals_basis` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dense_isomorphism_extension_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dense_sequence_near` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.derivativePruning` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.derivativePruning_contracting` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.derivativePruning_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.derivedSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.derivedSet_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.derivedSet_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.derivedSet_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.derivedSet_subset_closure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.derivedSet_subset_of_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.descendingIterate` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.descendingIterate_antitone` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.descendingIterate_countable_stabilizes` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.descendingIterate_countable_stable_tail` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.descendingIterate_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.descendingIterate_limit_sequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.descendingIterate_mem_antitone` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.descendingIterate_removal_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.descendingIterate_removed_at` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.descendingIterate_stable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.descendingIterate_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.descendingIterate_subset_initial` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.descendingIterate_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.descendingIterate_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.descendingIterate_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.descendingSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.descendingSequence_isFunctionFrom` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.descendingSequence_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.disjoint_family_meeting_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.disjointify` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.disjointify_disjoint` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.disjointify_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.disjointify_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.distanceProfile` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.distanceProfileMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.distanceProfileMap_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.distanceProfileMap_homeomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.distanceProfileMap_isFunction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.distanceProfileMap_isInjection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.distanceProfile_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.distanceProfile_inverse_modulus` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.distanceProfile_lipschitz` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.distanceProfile_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.distanceProfile_mem_smallNeighborhood` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.distanceProfile_near_closure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.distanceProfile_range_isGDelta` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.distinct_paths_split` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dyadicRadius` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dyadicRadius_antitone` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dyadicRadius_double` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dyadicRadius_lt_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dyadicRadius_lt_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dyadicRadius_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dyadicRadius_pos` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dyadicRadius_small` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dyadicRadius_small_tail` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dyadicRadius_strict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dyadicRadius_vnat` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.dyadicRational` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.dyadicRational_double` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.dyadicRational_pos` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.dyadicRational_small` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.dyadicRational_strict` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.emptySpace_separable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.empty_mem_finiteSequences_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.empty_mem_finiteSequences_two` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennAdd` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennAdd_assoc` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennAdd_comm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennAdd_eq_zero_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennAdd_interchange` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennAdd_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennAdd_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennAdd_sum_subset_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennAdd_sup` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennAdd_sup_directed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennAdd_top` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennAdd_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennErase` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennErase_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennErrorSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennErrorSequence_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennErrorSequence_partial` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennErrorSequence_sum_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennErrorSequence_term` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennFlatten` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennFlatten_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennInf` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennInf_antitone` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennInf_approx` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennInf_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennInf_lt_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennInf_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennInf_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennMask` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennMask_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennPartialSum` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennPartialSum_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennPartialSum_eq_of_zero_tail` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennPartialSum_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennPartialSum_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennPartialSum_mono_values` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennPartialSum_spike` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennPartialSum_step` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennPartialSum_subset_sum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennPartialSum_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennPartialSum_supSequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennPartialSum_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennPartialSums_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennRow` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennRow_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSequenceAdd` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSequenceAdd_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSpike` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSpike_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSum` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSum_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSum_congr` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSum_double` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSum_eq_partial_of_zero_tail` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSum_eq_zero_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSum_erase` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSum_injection_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSum_le_of_injection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSum_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSum_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSum_partition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSum_reindex_bijection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSum_row_eq_mask` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSum_spike` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSum_subset_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSum_supSequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSum_term_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSup` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSupSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSupSequence_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSup_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSup_eq_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSup_image_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSup_image_subset_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSup_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSup_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSup_singleton` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennSup_subset_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennTop` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennTop_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennTop_mem_ennrealSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennZero_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.enn_downward` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.enn_finite_of_ne_top` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.enn_finite_of_subset_real` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.enn_nonnegative` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.enn_rounded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.enn_subset_of_forall_pos_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.enn_subset_top` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.enn_subset_total` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ennrealSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.equation_4_10` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.equinumerous_reals_uncountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.eventuallyConstantSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.eventuallyConstant_atMostCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.eventuallyConstant_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.eventuallyConstant_dense` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.eventuallyZeroSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.eventuallyZero_atMostCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.eventuallyZero_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.eventuallyZero_dense` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.eventuallyZero_subset_constant` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.exercise_4_1` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.exercise_4_10` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.exercise_4_11` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.exercise_4_12` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.exercise_4_13` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.exercise_4_14` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.exercise_4_15` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.exercise_4_16` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.exercise_4_19` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.exercise_4_2` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.exercise_4_20` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.exercise_4_3` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.exercise_4_4` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.exercise_4_5` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.exercise_4_6` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.exercise_4_7` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.exercise_4_8` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.exercise_4_9` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.extendPartialOrderIso` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.extendPartialOrderIso_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.extensionCarrier` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.extensionFreshTag` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.extensionRelabelMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.extensionRelabelMap_bijective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.extensionRelabelMap_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.extensionRelabelMap_on_source` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.extensionRelabelOrder` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.extensionRelabelValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.fSigma_iff_complement_gDelta` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.familyInter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.familyInter_adjoin` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.familyInter_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.familyInter_singleton` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.familyInter_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.familyUnion_adjoin` | theorem | propext | None in body graph |
| `Jech.Chapter04.finiteSequenceList_ofList` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.finiteSequenceOfList` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.finiteSequenceOfList_isSequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.finiteSequenceOfList_list` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.finiteSequenceOfList_mem_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.finiteSequence_eq_restrict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.finiteSequence_restrict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.finiteSequences_comparable_in_extension` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.finite_naturals_bounded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.finite_open_interval_cover_length` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.finite_order_interpolation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.finite_subset_greatest` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.finite_subset_least` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.first_uncountable_cardinalLE_reals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.flattenCovers` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.flattenCovers_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.gDelta_iff_complement_fSigma` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.generatedAlgebra` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.generatedAlgebra_isAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.generatedAlgebra_minimal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.generatedSigmaAlgebra` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.generatedSigmaAlgebra_isSigmaAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.generatedSigmaAlgebra_minimal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.halfOpenRealInterval` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.halfOpenRealInterval_self` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.halfOpenRealInterval_split` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertCoordinateDistance` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertCoordinateDistance_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertCoordinateDistance_le_coordinate` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertCoordinateDistance_le_weight` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertCoordinateDistance_nonnegative` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertCoordinateLimit` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertCoordinateLimit_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertCoordinateSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertCoordinateSequence_cauchy` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertCoordinateSequence_isFunction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertCube` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertCube_coordinate` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertDistance` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertDistance_controls_coordinate` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertDistance_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertDistance_le_of_prefix` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertDistance_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertDistance_nonnegative` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertDistance_symmetry` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertDistance_triangle` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertDistance_zero_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertLimit` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertLimit_converges` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertLimit_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertMetric` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertMetric_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertMetric_separable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertPad` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertPad_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertProjection` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertProjection_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertProjection_isFunction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertRationalDense` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertRationalDense_approximation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertRationalDense_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertRationalDense_dense` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbertTopology` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbert_isTopology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbert_metric` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.hilbert_polish` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.image_values_eq_range` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.insertOrderPair` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.insertOrderPair_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerAdd` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerAdd_code` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerCode` | definition | Classical.choice | Documented bootstrap |
| `Jech.Chapter04.integerCode_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerCode_lt_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerCode_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerCode_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerMul` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerMul_code` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerNeg` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerNeg_code` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerOne` | definition | Classical.choice | Documented bootstrap |
| `Jech.Chapter04.integerPolynomialCode` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerPolynomialCode_mem_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerPolynomialEval` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerPolynomialEval_cons` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerPolynomialEval_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerPolynomialEval_nil` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerPolynomialEvaluation` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerPolynomialEvaluation_isFunction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerPolynomialRootPairs` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerPolynomialRootPairs_atMostCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerPolynomialRootRank` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerPolynomialRootRank_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerPolynomialRootRank_mem_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerPolynomialRoots` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerPolynomialRoots_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerPolynomialRoots_wellOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerPolynomialSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerPolynomial_distinctRoots_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerPolynomials_atMostCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerValue_code` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerValue_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integerZero` | definition | Classical.choice | Documented bootstrap |
| `Jech.Chapter04.integer_add_identity_inverse` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integer_add_laws` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integer_arithmetic_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integer_binary_graph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integer_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integer_interval_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integer_linearOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integer_mul_identity_nontrivial` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integer_mul_laws` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integer_order_arithmetic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.integer_unary_graph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.interior_eq_of_open` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.interior_iff_neighborhood` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.intersection_isSetAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.intersection_isSigmaAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.intervalBasis` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.intervalBasis_atMostCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.intervalBasis_intersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.intervalBasis_isBasisFamily` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.intervalCode_open_nonempty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.intervalLengthGraph` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.intervalLengthGraph_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.intervalLengthGraph_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.interval_pair_coordinates` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.intervals_basis_orderTopology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.inverse_compose_graphs` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.inverse_inverse_relation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrationalLineInteger` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrationalLineMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrationalLineMap_bijective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrationalLineMap_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrationalLineMap_inverse_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrationalLineMap_inverse_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrationalLineReal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrationalLineReal_bracket` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrationalLineReal_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrationalLineReal_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrationalLineReal_surjective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrationalLine_homeomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrationalSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrationalTopology` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrationalUnitInterval` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrationalUnitInterval_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrationalUnitTopology` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrationalUnit_topology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrational_add_rat` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrational_equinumerous_reals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrational_fractional_part` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrational_integer_bracket` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrational_inverse` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrational_sub_rat` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.irrational_topology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.isCondensationPoint_iff_basis` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.isolated_iff_not_limitPoint` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.kpair_mem_dedekindCutPairs` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.kpair_mem_integerPolynomialRootPairs` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.leastCodedMember` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.leastCodedMember_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgueCoverCosts` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgueCoverCosts_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgueCoverCosts_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgueCoverSets` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgueCoverSets_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgueCoverSets_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgueIntervalCode_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgueIntervalCode_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgueIntervalCodes` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgueMeasurableSets` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgueMeasure` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgueMeasure_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgueOuterMeasure` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgueOuter_closedInterval` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgueOuter_closedInterval_ge` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgueOuter_endpoints` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgueOuter_halfOpen` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgueOuter_interval_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgueOuter_isOuterMeasure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgueOuter_openInterval` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgueOuter_singleton` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgue_borel_inclusion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgue_closedInterval_le_cover` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgue_closedInterval_measure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgue_complete_measure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgue_halfOpen_measurable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgue_halfOpen_measure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgue_interval_measure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgue_lowerRay_measurable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgue_openInterval_measurable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgue_openInterval_measure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgue_open_measurable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgue_sigmaAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgue_upperRay_measurable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.lebesgue_zero_code` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mapFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mapFamily_isFunctionFrom` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mapFamily_range` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_algebraicSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_backAndForthMap` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_baireCylinder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_baireCylinder_iff_values` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_baireSpace` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_cantorCoverCodes` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_cantorCylinder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_cantorEventuallyZero_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_cantorInfinitelyManyOnes` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_cantorSpace` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_caratheodorySets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_closedBaireSets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_closedMetricBall` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_closedOrderInterval` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_closedSets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_closedTree` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_condensationSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_continuousRealFunctions` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_countableOrderCarrier` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_coverUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_dedekindCuts` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_denseLowerSection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_derivedSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_diff_derivedSet_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_distanceProfile_range_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_ennrealSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_eventuallyConstantSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_familyInter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_familyInter_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_generatedAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_generatedSigmaAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_halfOpenRealInterval` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_hilbertCube` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_integerPolynomialRoots` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_integerPolynomialSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_integerSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_intervalBasis` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_irrationalSet_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_irrationalUnitInterval_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_metricBall` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_metricBallBasis` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_metricNeighborhood` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_metricTopology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_observationCell` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_observationCylinder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_orderInterval` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_outerCovers` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_preimageFamily` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_principalCut` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_productMetricTopology_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_profileSmallNeighborhood` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_prunedSequentialTrees` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_pushforwardMeasurableSets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_rationalReal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_rationalSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_realAdd` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_realEventualLowerBounds` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_realNeg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_realOfRat` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_realPlaneTopology_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_realPosInv` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_realPosMul` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_realPosMul_of_pos` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_realSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_setPrefixUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_smallOscillationPoints` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_subspaceTopology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_topologicalClosure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_topologicalInterior` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_topologyFromBasis` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_transcendentalSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_treeBranch` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_treeDerivative` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_treePaths` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_unitCircle` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.mem_unitInterval` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricBall` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricBallBasis` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricBallBasis_isBasis` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricBallCover` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricBallCoverValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricBallCoverValue_recovers` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricBallCoverValue_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricBallCover_covers` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricBallCover_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricBallCover_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricBallParameters` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricBallParameters_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricBallParameters_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricBallRefinement_at` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricBall_center` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricBall_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricBall_open` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricBall_parameter_refinement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricBall_restricted` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricBall_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricBall_subset_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricDistance` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricDistance_baire` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricDistance_bounded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricDistance_cantor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricDistance_hilbertMetric` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricDistance_product` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricDistance_realMetric` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricDistance_restricted` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricDistance_unitInterval` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricLimit` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricLimit_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricLimit_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricNeighborhood` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricNeighborhood_open` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricTopology` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricTopology_hausdorff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricTopology_isTopology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metricTopology_t1` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metric_closed_isGDelta` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metric_closure_isGDelta` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metric_constant_converges` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metric_continuous_of_modulus` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.metric_reverse_triangle` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.naturalProbabilityMeasure` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.naturalProbabilityProjection` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.naturalProbabilityProjection_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.naturalProbability_measurableSets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.naturalValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.naturalValue_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.naturalValue_vnat` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.natural_probability_measure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.natural_sequences_equinumerous_reals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.natural_singleton_probability` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.nested_closedMetricBalls_cauchy` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.nested_closedMetricBalls_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.nested_closedMetricBalls_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.nested_closed_intervals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.noEndpoints_iff` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.not_limitPoint_iff` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.observationBasis` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.observationBasis_family` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.observationCell` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.observationCell_open` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.observationCylinder` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.observationTopology` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.observationTopology_minimal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.observation_graph_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.observation_isBasis` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.observation_isTopology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.omegaPair_coordinates` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.omega_cardinalLT_reals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.omega_real_product_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.omega_sum_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.open_contains_closed_dense_interval` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.open_equinumerous_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.open_isBorel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.open_isGDelta` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.open_subset_interior` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.orderDense_countableChainCondition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.orderDense_topologicallyDense` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.orderInsertionValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.orderInsertionValue_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.orderInterval` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.orderInterval_subset_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.orderIsomorphism_complete_target` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.orderIsomorphism_denseSubset_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.orderIsomorphism_eq_or_lt_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.orderIsomorphism_image_cut` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.orderIsomorphism_image_principalCut` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.orderIsomorphism_noEndpoints_target` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.orderIsomorphism_supremum_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.orderIsomorphism_upperBound_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.orderTopology` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.orderTopology_eq_dense_basis` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.orderTopology_isTopology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.orderTopology_secondCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.orderTopology_separable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.orderTopology_singleton_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.order_insertion_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.order_singleton_complement_dense` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.orderedField_noEndpoints` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.outerCovers` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.parameterBall` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.parameterClosedBall` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.parityDecode` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.parityDecode_index` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.parityDecode_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.parityIndex` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.parityIndexMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.parityIndexMap_bijection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.parityIndex_decode` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBallChild` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBallChild_nonzero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBallChild_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBallRoot_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBallSplit_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBallState` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBallStateStep` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBallState_index` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBallState_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBallState_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBallTree` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBallTree_append` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBallTree_children` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBallTree_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBallTree_prefix` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBranchParameter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBranchParameter_nested` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBranchParameter_prefix` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBranchParameter_small` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBranchParameter_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBranchParameter_step_inside` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBranchParameter_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBranchParameter_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBranchPoint` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBranchPoint_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBranchPoint_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBranchPoint_prefix_close` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBranchPoint_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectBranchPoint_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectCantorMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectCantorMap_closed_copy` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectCantorMap_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectCantorMap_injection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectCenterSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectRootParameter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectRootParameter_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectSet_closedTree` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectSplitParameters` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectSplitParameters_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectTree_iff_fixed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfectTree_noMaximal` | theorem | Classical.choice | Documented bootstrap |
| `Jech.Chapter04.perfectTree_paths` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfect_closedTree_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfect_iff_derivedSet_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfect_metric_local_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfect_metric_local_closed_cantor_copy` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfect_real_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfect_real_local_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfect_subset_cantorBendixsonKernel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfect_subset_cantorBendixsonStage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.perfect_subset_real_condensation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.planeSquaredNorm` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.planeSquaredNormMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.planeSquaredNormMap_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.planeSquaredNormMap_isFunction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.planeSquaredNorm_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.pointedBallRefinement` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.pointedBallRefinement_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.polish_baire_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.polish_baire_image_iff_nonempty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.polish_examples` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.positiveRationalReals` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.positiveRationalReals_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.positiveRationalReals_small_double` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.positiveRationalReals_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.power_isSetAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.power_isSigmaAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.power_omega_cardinalLE_reals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.preimageFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.preimageFamily_isSigmaAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.preimageRestrictionMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.preimageRestrictionMap_isFunction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.preimageRestrictionMap_onto` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.preimage_binUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.preimage_compose` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.preimage_familyInter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.preimage_inter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.preimage_mem_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.preimage_relativeComplement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.preimage_sUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.preimage_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.preimage_whole` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.principalCut` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.principalCutImage` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.principalCutImage_dense` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.principalCutMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.principalCutMap_embedding` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.principalCutMap_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.principalCut_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.principalCut_isCut` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.principalCut_order_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.prod_coordinates` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.productDistance` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.productDistance_coordinate_bounds` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.productFirstSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.productFirstSequence_cauchy` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.productMetric` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.productMetric_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.productMetric_converges` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.productMetric_dense` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.productMetric_isMetric` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.productMetric_local_rectangle` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.productMetric_rectangle_open` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.productMetric_separable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.productSecondSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.productSecondSequence_cauchy` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.profileApproxIndex` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.profileApproxIndex_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.profileApproxSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.profileApproxSequence_cauchy` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.profileApproxSequence_isFunction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.profileApproxSequence_profiles_converge` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.profileSmallNeighborhood` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.profileSmallNeighborhood_open` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.prunedSequentialTrees` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.pushforwardMeasurableSets` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.pushforwardMeasure` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.pushforwardMeasure_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.pushforwardMeasure_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.pushforward_borel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.pushforward_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.pushforward_isMeasure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.pushforward_probability` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.pushforward_sigmaAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalAdd` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalAdd_code` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalCode` | definition | Classical.choice | Documented bootstrap |
| `Jech.Chapter04.rationalCode_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalCode_lt_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalCode_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalCode_mem_cutSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalCode_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalCutSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalCutSet_ext` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalCutSet_mem_realSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalDiv` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalDiv_code` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalInt` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalInt_arithmetic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalInt_code` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalInt_isInjectionFrom` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalInt_order_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalInt_zero_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalIntervalCode` | definition | Classical.choice | Documented bootstrap |
| `Jech.Chapter04.rationalIntervalCode_representation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalIntervalCode_valid` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalIntervalPoints` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalInv` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalInv_code` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalMul` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalMul_code` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalNat` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalNat_isInjectionFrom` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalNat_order_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalNat_vnat` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalNeg` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalNeg_code` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalOne` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalReal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalRealImage` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalRealImage_borel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalRealImage_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalRealImage_dense` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalRealImage_fSigma` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalRealImage_subset_algebraicSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalRealMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalRealMap_embedding` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalRealMap_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalReal_add_neg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalReal_lt_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalReal_lt_real_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalReal_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalReal_mul_inv` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalSub` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalSub_code` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalValue_code` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalValue_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rationalZero` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rational_above` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rational_archimedean` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rational_below` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rational_between` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rational_between_farey_denominator` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.rational_binary_graph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rational_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rational_denseOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rational_intervals_basis` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rational_linearOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rational_noEndpoints` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rational_orderedField` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rational_small_reciprocal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rational_sub_div_def` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.rational_unary_graph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAbs` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAbs_eq_zero_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAbs_le_add_distance` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAbs_le_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAbs_lt_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAbs_mem_realSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAbs_mul` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAbs_neg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAbs_nonnegative` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAbs_of_nonneg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAbs_of_nonpos` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAbs_triangle` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAbs_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAdd` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAdd_add_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAdd_assoc` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAdd_comm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAdd_graph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAdd_lt_add_left` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAdd_lt_add_right` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAdd_lt_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAdd_mem_realSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAdd_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAdd_mono_right` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAdd_neg_cancel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAdd_nonneg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAdd_pos_of_pos_nonneg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAdd_realOfRat` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAdd_right_cancel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAdd_subset_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAdd_union_family` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realAdd_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realDistance` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realDistance_add_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realDistance_lt_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realDistance_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realDistance_of_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realDistance_squares` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realDistance_subset_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realDistance_symmetry` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realDistance_triangle` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realDiv` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realDiv_mem_realSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realDiv_mul_cancel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realEventualLowerBounds` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realFieldPoint_int` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realFieldPoint_nat` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realFieldPoint_rational` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realInv` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realInv_graph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realInv_mem_realSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realInv_of_neg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realInv_of_pos` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realInv_pos` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realInv_realOfRat` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realInv_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realLowerRay` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMetric` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMetric_ball_eq_interval` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMetric_closedBall_eq_interval` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMetric_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMetric_separable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMetric_topology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMin` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMin_eq_left` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMin_eq_right` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMin_le_left` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMin_le_right` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMin_lower_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMin_lt_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMin_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMin_pos` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMul` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMul_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMul_add_left` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMul_assoc` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMul_comm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMul_graph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMul_inv_cancel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMul_lt_mul_left` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMul_lt_mul_left_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMul_lt_mul_right` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMul_mem_realSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMul_mono_left_of_nonneg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMul_neg_left` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMul_neg_of_nonneg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMul_neg_right` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMul_nonnegative` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMul_of_nonneg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMul_of_nonneg_right` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMul_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMul_pos` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMul_realOfRat` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realMul_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realNat` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realNat_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realNat_vnat` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realNeg` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realNeg_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realNeg_add_cancel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realNeg_graph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realNeg_lt` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realNeg_mem_realSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realNeg_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realNeg_neg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realNeg_nonneg_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realNeg_pos_of_neg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realNeg_realOfRat` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realNeg_sub` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realNeg_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realOfRat` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realOfRat_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realOfRat_lt_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realOfRat_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realOfRat_mem_algebraicSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realOfRat_nonneg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realOfRat_subset_of_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realOne` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realOne_mem_ennrealSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPartialProduct` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPartialProduct_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPartialProduct_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPartialProduct_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPartialProducts_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPlane` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPlaneMetric` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPlaneMetric_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPlaneTopology` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPlane_coordinate_bounds` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPlane_isTopology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPlane_metric` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPlane_separable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPosInv` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPosInv_mem_realSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPosInv_pos` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPosMul` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPosMul_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPosMul_add_left` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPosMul_add_of_pos` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPosMul_assoc` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPosMul_assoc_of_pos` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPosMul_comm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPosMul_inv_cancel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPosMul_mem_realSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPosMul_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPosMul_nonneg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPosMul_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPosMul_pos` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPosMul_realOfRat` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realPosMul_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realScale` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realScale_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realScale_mem_realSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realScale_neg_of_nonneg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realScale_of_nonneg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realScale_sub` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realScale_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realSub` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realSub_add_cancel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realSub_chain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realSub_eq_zero_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realSub_lt_iff_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realSub_mem_realSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realSub_nonneg_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realSub_pos_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realSub_sub_cancel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realSub_subset_iff_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realTopology` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realUpperRay` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realZero` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realZero_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realZero_lt_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realZero_mem_ennrealSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realZero_mul` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.realZero_posMul` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_archimedean` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_archimedean_multiples` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_baire_category` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_borel_sigma` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_cantorBendixsonKernel_perfect` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_cantorBendixsonKernel_removed_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_cantor_bendixson` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_cardinalLE_power_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_cauchy_eventual_bounds` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_cauchy_has_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_cauchy_tail_bounds` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_closedInterval_compact` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_closed_countable_or_continuum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_closed_isBorel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_closed_sets_equinumerous_reals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_completeOrderedField` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_constant_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_continuityPoints_borel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_continuous_borel_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_countableChainCondition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_cut_step` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_dense` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_diagonal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_disjoint_neighborhoods_of_lt` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_equinumerous_binary_sequences` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_equinumerous_power_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_every_point_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_ext` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_ext_rat` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_functions_equinumerous_power_reals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_inhabited` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_interval_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_inverse_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_le_abs` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_metric` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_ne_ennTop` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_neg_le_abs` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_nested_interval_supremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_noEndpoints` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_not_firstCategory` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_not_lt_iff_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_open_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_open_isBorel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_orderLE_subset` | theorem |  | None in body graph |
| `Jech.Chapter04.real_order_characterization_over_rationals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_orderedField` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_perfect` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_perfect_countable_partition_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_polish` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_pos_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_positive_excluded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_positive_member` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_positive_small_sum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_rat_common_upper` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_rat_downward` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_rat_excluded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_rat_inhabited` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_rat_lt_excluded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_rat_rounded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_sUnion_le` | theorem |  | None in body graph |
| `Jech.Chapter04.real_sUnion_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_sUnion_upper` | theorem |  | None in body graph |
| `Jech.Chapter04.real_secondCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_separable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_sequences_equinumerous_reals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_signed_nonnegative` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_singleton_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_small_reciprocal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_square_difference` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_square_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_square_modulus` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_subset_orderLE` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.real_subset_total` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_t1` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_topology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_uncountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.real_zero_one_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.relativeComplement_binUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.relativeComplement_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.relativeComplement_familyInter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.relativeComplement_inter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.relativeComplement_involution` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.relativeComplement_sUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.relativeComplement_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.relativeComplement_whole` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.restrictedMetric` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.restrictedMetric_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.restrictedMetric_isMetric` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.restrictedMetric_topology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.secondCountable_topologyFromBasis` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.secondCountable_topology_cardinalLE_power_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.separable_countableChainCondition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.separable_metric_dense_sequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.sequentialTree_iff_restrictions` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.setPrefixUnion` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.setPrefixUnion_disjointify` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.setPrefixUnion_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.setPrefixUnion_subset_full` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.setPrefixUnion_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.setPrefixUnion_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.setSequenceUnion_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.signedNatural` | definition |  | None in body graph |
| `Jech.Chapter04.signedNaturalIndex` | definition |  | None in body graph |
| `Jech.Chapter04.signedNaturalIndex_decode` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter04.signedNatural_index` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter04.signedNatural_injective` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter04.smallOscillationNeighborhoods` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.smallOscillationPoints` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.smallOscillationPoints_open` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.subset_baireExtend` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.subset_ennAdd_left` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.subset_ennAdd_right` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.subset_ennInf` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.subset_ennSup` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.subset_ennSup_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.subset_generatedAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.subset_generatedSigmaAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.subset_paths_closedTree` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.subset_topologicalClosure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.subspaceTopology` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.subspaceTopology_isTopology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.subspace_hausdorff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.subspace_open_iff_local` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryCantorSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryCantorSet_bijection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryCantorSet_closed_homeomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryCantorSet_equinumerous_power_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryCantorSet_equinumerous_reals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryCantorSet_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryClosedInterval` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryClosedInterval_code` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryEndpoints` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryEndpoints_typed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryIntervalAt` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryIntervalAt_distance_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryIntervalAt_eq_of_prefix` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryIntervalAt_nested` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryIntervalAt_prefix_code` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryIntervalAt_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryIntervalAt_valid` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryIntervalAt_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryLeft` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryLeft_code` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryMap_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryMap_continuous_metric` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryMap_injection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryMap_range` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryNext` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryPartialSums` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryPartialSums_converges` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryPrefixValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryPrefixValue_eq_of_agree` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryPrefixValue_in_interval` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryReal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryReal_graph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryReal_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryReal_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryRight` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryRight_code` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryScale` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.ternaryScale_antitone` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.ternaryScale_lt_dyadic` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.ternaryScale_pos` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.ternaryScale_succ` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.ternaryStates` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryStates_counter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternaryStep` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternary_equal_next` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternary_intersection_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternary_prefix_distance` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternary_successors_nested` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternary_successors_separated` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternary_successors_valid` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ternary_third_inequalities` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.topologicalClosure` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.topologicalClosure_idempotent` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.topologicalClosure_minimal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.topologicalClosure_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.topologicalClosure_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.topologicalInterior` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.topologicalInterior_idempotent` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.topologicalInterior_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.topologicalInterior_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.topologicallyDense_mono` | theorem | Classical.choice | Documented bootstrap |
| `Jech.Chapter04.topologyFromBasis` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.topologyFromBasis_isTopology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.topology_eq_from_basis` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.transcendentalSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.transcendental_equinumerous_reals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeBranch` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeBranch_mem_baire` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeBranch_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeDerivative` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeDerivativeStage` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeDerivativeStage_antitone` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeDerivativeStage_isTree` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeDerivativeStage_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeDerivativeStage_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeDerivativeStage_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeDerivativeStage_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeDerivative_contracting` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeDerivative_isTree` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeDerivative_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeDerivative_removed_atMostCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeDerivative_stabilizes` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeDerivative_stable_tail` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeDerivative_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeExitNode` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeExitNode_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeExitNode_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeKernel` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeKernel_empty_or_perfect` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeKernel_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeNext` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeNext_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treePathRemovalStage` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treePathRemovalStage_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treePaths` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treePaths_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treePaths_closedTree` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treePaths_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treePaths_intersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treePaths_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treePaths_removed_at` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treePaths_removed_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treePaths_stage_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeRemovalLabel` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeRemovalLabel_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeRemovalLabel_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeSplittingRank` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeSplittingRank_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeSplittingRank_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeStage` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeStage_domain_long` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeStage_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeStage_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeStage_subset_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeStage_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.treeStage_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.tree_immediate_extension` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.tree_removed_atMostCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.two_subset_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unaryDecodeStart` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.unaryDecodeStart_step` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.unaryDigits` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unaryDigits_decode` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unaryDigits_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unaryFinite` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unaryFinite_cylinder_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unaryFinite_domain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unaryFinite_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unaryFinite_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unaryFinite_length_sum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unaryFinite_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unaryFinite_prefix` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unaryFinite_subset_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unaryFinite_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unaryLength` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unaryLength_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unaryLength_prefix` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unaryNextPosition` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.unaryNextPosition_congr` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.unaryNextPosition_encoded` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.unaryNextPosition_ge` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.unaryNextPosition_spec` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.unaryOffset` | definition |  | None in body graph |
| `Jech.Chapter04.unaryOffset_congr` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter04.unaryOffset_decode` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.unaryOffset_equations` | theorem |  | None in body graph |
| `Jech.Chapter04.unaryOffset_finiteSum` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter04.unaryOffset_interval` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter04.unaryOffset_lower` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter04.unaryOffset_mono` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter04.unaryOffset_step` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter04.unaryPosition_decode` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.unaryPosition_in_block` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter04.unaryPosition_unbounded` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter04.unaryPrefix_iff` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.unaryRun` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.unaryRun_encode` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.uncountable_diff_of_atMostCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.uncountable_of_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitCircle` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitCircleMetric` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitCircleMetric_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitCircleMetric_topology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitCircleTopology` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitCircle_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitCircle_point` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitCircle_polish` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitCircle_separable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitCircle_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitInterval` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitIntervalMetric` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitIntervalMetric_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitIntervalMetric_separable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitIntervalMetric_topology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitIntervalTopology` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitInterval_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitInterval_distance_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitInterval_eq_closedOrderInterval` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitInterval_isTopology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitInterval_metric` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitInterval_polish` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitInterval_rational_approximation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitInterval_rationals_dense` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitInterval_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.unitInterval_zero_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.value_distanceProfile` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.value_distanceProfileMap` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.value_hilbertPad_off` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.value_hilbertPad_on` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.value_hilbertProjection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.vnat_naturalValue` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.AxiomOfChoice` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.DependentChoice` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.FieldEmbedding` | inductive |  | None in body graph |
| `Jech.Chapter05.FieldInclusion` | definition |  | None in body graph |
| `Jech.Chapter05.FieldLaws` | inductive |  | None in body graph |
| `Jech.Chapter05.FieldMap` | inductive |  | None in body graph |
| `Jech.Chapter05.FieldPolynomial` | inductive |  | None in body graph |
| `Jech.Chapter05.FunctionalDominatedOn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.FunctionalNormBound` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.GeneralizedContinuumHypothesis` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.HasChainUpperBounds` | definition |  | None in body graph |
| `Jech.Chapter05.HasFiniteCharacter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField` | inductive |  | None in body graph |
| `Jech.Chapter05.IsAlgebraic` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.IsAlgebraicClosure` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.IsAlgebraicElement` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.IsAlgebraicallyClosed` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.IsChoiceFunction` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsEventuallyConstantContinuum` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsFieldOn` | inductive |  | None in body graph |
| `Jech.Chapter05.IsFieldPartialEmbedding` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.IsFunctionalNorm` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsHamelBasis` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsInaccessibleCardinal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsLinearlyIndependent` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsMilnerRadoCover` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsNonemptyChain` | definition |  | None in body graph |
| `Jech.Chapter05.IsPolynomialCode` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsRealLinearFunctional` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.IsRealNormOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.IsRealSeminormOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.IsRealVectorSpaceOn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsStrongLimitCardinal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsSublinearOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.IsTopologicalFamily` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.IsVectorSpaceOn` | inductive |  | None in body graph |
| `Jech.Chapter05.IsVectorSubspace` | inductive |  | None in body graph |
| `Jech.Chapter05.PolynomialGraph` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.PowerSetLexLT` | definition |  | None in body graph |
| `Jech.Chapter05.PrincipalQuotient` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.RealVectorPoint` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.SingularCardinalHypothesis` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.ZornPrinciple` | definition |  | None in body graph |
| `Jech.Chapter05.adjoin_cardinalLE_of_lt` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.aleph_one_cardinalLE_reals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.aleph_power_successor_exponent` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.aleph_subset_beth` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.aleph_succ_regular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.algebraicClosure_isomorphic_over` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.algebraicClosure_isomorphism_graph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.algebraicEmbedding_into_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.algebraicEmbedding_surjective` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.arbitrarily_large_strongLimits` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.axiomOfChoice_from_foundation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.axiomOfChoice_iff_well_ordering` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.axiomOfChoice_iff_zorn` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.axiomOfChoice_of_well_ordering` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.axiomOfChoice_of_zorn` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.base_cardinalLE_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.bernstein_real_set_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.beth` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.beth_cardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.beth_eq_aleph_of_gch` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.beth_extensive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.beth_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.beth_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.beth_normal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.beth_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.beth_strict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.beth_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.beth_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.beth_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.bounded_functionSet_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.bounded_power_eq_self` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.bounded_power_indexed_sum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.bounded_power_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalAdd` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalArithmetic_isCardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalLE_adjoin_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalLE_of_lt_successor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalLE_of_pointInjection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalLE_of_projectsOnto` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalLE_total` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalLT_two_images_adjoin` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalMul` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPartitionColumn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPartitionColumn_cover` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPartitionColumn_disjoint` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPartitionColumn_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPartitionColumn_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPowBelow` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPowBelow_isCardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPowBelow_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPowBelow_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPowBelow_successor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_bounds` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_cardinality_base` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_cardinality_exponent` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_congr` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_eq_binary` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_eq_binary_of_bounds` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_eq_continuum_of_base_le_continuum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_eq_gimel_of_closed_bases` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_eq_of_reached_base` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_eq_self_of_closed_bases` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_finite_exponent_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_gt_of_cofinality_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_indexedProduct` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_indexedSum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_le_below` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_le_smallerBaseSup` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_mono_base` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_mono_exponent` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_mono_exponent_nonempty_base` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_repeat_exponent` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_smallerBaseSup` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_three_values` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPow_three_values_bounded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalPower_mono_exponent_nonempty_base` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalSubsets` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalSubsets_equinumerous_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalSubsets_le_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalSubsets_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalSuccessor_le_continuum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalSuccessor_le_gimel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalSuccessor_natural` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinalSuccessor_regular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinal_base_le_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinal_class_least` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinal_eq_cofinality_indexedSum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinal_exponentiation_cases` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinal_lt_binary_cardinalPow` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinal_lt_continuum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinal_lt_gimel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinal_lt_powerTowerLimit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinal_size_subset_unbounded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinality` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinality_cardinalSubsets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinality_choice_independent` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinality_congr` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinality_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinality_eq_empty_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinality_eq_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinality_eq_of_cardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinality_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinality_image_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinality_isCardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinality_le_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinality_lt_continuum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinality_lt_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinality_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinality_of_cardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinality_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinality_ordinal_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinality_ordinal_lt` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cardinality_smallCardinalSubsets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.chainChoiceSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.choiceEnumeration` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.choiceEnumeration_distinct` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.choiceEnumeration_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.choiceEnumeration_fresh` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.choiceEnumeration_isFunction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.choiceEnumeration_stops` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.choice_function_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.choice_function_finite_ordered_members` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.choice_function_finite_real_members` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.choice_function_of_least` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.choice_function_of_wellOrdered_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.choice_function_singletons` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.choose_fibre_bijections` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.choose_fibre_injections` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cofinalMap_cardinalLE_product` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cofinalMap_indexedSum_cardinality` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cofinality_aleph_omegaOne` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cofinality_aleph_power_gt` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cofinality_binary_aleph_gt` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.cofinality_cardinalPow_gt` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.compact_iff_ultrafilter_convergence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.compact_of_ultrafilter_convergence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.compact_ultrafilter_convergence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuum` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuumApproximants` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuumApproximants_cofinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuumApproximants_nondecreasing` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuumApproximants_sup` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuumBelow` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuumBelow_cofinality_of_not_eventual` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuumBelow_eq_of_eventual` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuumBelow_isCardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuumBelow_le_continuum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuumBelow_le_selfPowerBelow` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuumBelow_limit_of_not_eventual` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuum_cofinality_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuum_cofinality_gt` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuum_eq_below_of_singular_eventual` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuum_eq_cardinality_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuum_eq_gimel_below_of_not_eventual` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuum_eq_gimel_of_regular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuum_eq_gimel_of_successor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuum_eventually_constant_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuum_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuum_isCardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuum_is_aleph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuum_le_below` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuum_limit_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuum_limit_eventual_formula` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuum_limit_nonconstant_formula` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuum_lt_below_of_not_eventual` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuum_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.continuum_power_absorb` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.countableChoice_aleph_one_regular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.countableChoice_countable_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.countableChoice_countable_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.countableChoice_dedekindInfinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.countableChoice_fSigma_family_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.countableChoice_fSigma_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.countableChoice_finite_iff_dedekindFinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.countableChoice_iff_family_choice` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.countableChoice_omega_one_regular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.countableChoice_reals_not_countable_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.countableChoice_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.countableChoice_union_sequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.disjoint_indexedUnions_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.dom_choiceEnumeration` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.dominatedFunctional_chain_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.dominated_onePoint_extension` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.empty_hamelBasis_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.empty_not_mem_iff_members_nonempty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exercise_5_1` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exercise_5_11` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exercise_5_12` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exercise_5_13` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exercise_5_15` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exercise_5_16` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exercise_5_17` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exercise_5_18` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exercise_5_19` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exercise_5_2` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exercise_5_20` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exercise_5_21_regular_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exercise_5_21_regular_strongLimit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exercise_5_22` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exercise_5_23` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exercise_5_24` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exercise_5_25` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exercise_5_26` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exercise_5_27` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exercise_5_28` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exercise_5_29` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exercise_5_3` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exercise_5_4` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exercise_5_8` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exists_algebraicPointInjection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exists_extensionLabeling` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exists_internalAlgebraicClosure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exists_maximalField_with_property` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.exists_unused_field_tag` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.extensionReservoir` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.fieldSum` | definition |  | None in body graph |
| `Jech.Chapter05.finiteFieldSpan_dependence` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.finiteIntersectionBasis` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.finiteIntersectionBasis_family` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.finiteSet_iff_cardinality_mem_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.finite_linearOrder_wellOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.finite_subset_has_least` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.finite_subset_of_chain_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.functionGraph_equinumerous_domain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.functionSet_mono_codomain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.functionalNormRatios` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.functionalNormRatios_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.functionalNormRatios_upper_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.functionalNorm_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.gch_cardinal_exponentiation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.gch_continuumBelow` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.gch_iff_aleph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.gch_iff_beth_eq_aleph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.gch_implies_sch` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.gch_limitCardinal_strongLimit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.gch_power_of_base_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.gch_power_of_cofinality_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.gch_power_of_lt_cofinality` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.gch_regular_selfPowerBelow` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.gch_weaklyInaccessible_inaccessible` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.gimel` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.gimel_eq_cofinality_continuum_of_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.gimel_eq_of_least_reaching_base` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.gimel_isCardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.gimel_le_continuum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.graph_mem_indexedProduct` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.hahnBanach_admissible_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.hahnBanach_formula_dominated` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.hahnBanach_lower_le_upper` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.hahnBanach_norm_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.hahnBanach_norm_preserving` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.hahnBanach_real` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.hahnBanach_seminorm_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.hausdorff_alephPower` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.hausdorff_cardinalPower` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.image_equinumerous_of_injection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.image_injective_on_subsets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.inFieldSpan` | definition |  | None in body graph |
| `Jech.Chapter05.inaccessible_small_operations` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.independentVectorSets` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.independentVectorSets_finiteCharacter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedCardinalProduct` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedCardinalProduct_aleph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedCardinalProduct_aleph_add_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedCardinalProduct_constant` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedCardinalProduct_nondecreasing` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedCardinalProduct_regroup` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedCardinalSum` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedCardinalSum_constant` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedCardinalSum_eq_product_sup` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedCardinalSum_eq_sup` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedCardinalSum_le_product` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedCoordinateOpen` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedCoordinateOpen_eq_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedCoordinateOpen_open` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProduct` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProductProjection` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProductProjection_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProductProjection_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProductProjection_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProductSubbasis` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProductSubbasis_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProductTopology` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProductTopology_isTopology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProductTopology_minimal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProduct_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProduct_compact_of_empty_factor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProduct_congr` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProduct_congr_of_bijections` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProduct_constant` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProduct_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProduct_empty_index_compact` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProduct_empty_of_empty_fibre` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProduct_eq_of_values` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProduct_factor_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProduct_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProduct_le_power_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProduct_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProduct_nondecreasing_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProduct_nonempty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProduct_pullback_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProduct_regroup` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProduct_reindex` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedProduct_ultrafilter_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedSum` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedSum_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedSum_congr` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedSum_congr_of_bijections` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedSum_constant` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedSum_disjoint_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedSum_factor_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedSum_le_product` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedSum_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedSum_singletons` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedUnion` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedUnion_cardinalLE_sum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedUnion_graph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedUnion_isCardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.indexedUnion_of_cofinalMap` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.infiniteCardinal_cofinality_data` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.infinite_cardinalAdd_cardinalMul` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.konig` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.konig_binary_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.konig_cardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.konig_cardinalPow_cofinality_gt` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.konig_diagonal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.kpair_mem_indexedSum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.large_set_diff_nonempty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.leastMemberValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.leastMemberValue_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.limitCardinal_cofinal_cardinals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.limitCardinal_successor_below` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.limit_cardinalPow_smallerBaseSup` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.linearFunctional_chain_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.linearOnePointGraph` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.linearOnePointGraph_extends` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.linearOnePointGraph_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.linearOnePointGraph_linear` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.linearOnePointGraph_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.linearSpan` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.linearSpan_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.linearSpan_isSubspace` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.linearSpan_minimal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.linearSpan_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.linearlyIndependent_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.linearlyIndependent_iff_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.maximal_linearlyIndependent_spans` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.mem_cardinalSubsets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.mem_finiteIntersectionBasis` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.mem_independentVectorSets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.mem_indexedCoordinateOpen` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.mem_indexedProduct` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.mem_indexedProductSubbasis` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.mem_indexedSum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.mem_indexedUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.mem_linearOnePointGraph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.mem_linearSpan` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.mem_linearSpan_adjoin` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.mem_linearSpan_iff_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.mem_nonemptySubsets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.mem_onePointVectorSpan` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.mem_perfectRealSets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.mem_polynomialGraphSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.mem_smallCardinalSubsets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.mem_strictUpperChoices` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.memberCardinalSup` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.memberCardinalSup_isCardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.member_cardinalLE_sup` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.milnerRado` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.milnerRado_cover_below_base` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.milnerRado_cover_cofinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.milnerRado_cover_successor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.milnerRado_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.milnerRado_infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.nonemptySubsets` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.omega_small_operations` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.omega_strongLimit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.omega_subset_beth` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.omega_subset_cardinality` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.omega_subset_continuum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.onePointVectorSpan` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.onePointVectorSpan_isSubspace` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.orderType_le_ordered_blocks` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.ordinal_enumeration_of_choice` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.ordinal_subset_continuumBelow` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.partialChoiceFunctions` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.perfectRealSets` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.perfectRealSets_size` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.polynomialGraphCoefficient` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.polynomialGraphCoefficient_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.polynomialGraphMulVariable` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.polynomialGraphMulVariable_coefficient_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.polynomialGraphMulVariable_coefficient_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.polynomialGraphMulVariable_isPolynomialCode` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.polynomialGraphSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.polynomialGraph_ext` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.powerSetLexLT_linear` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.powerTower` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.powerTowerLimit` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.powerTowerLimit_cofinality` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.powerTowerLimit_isCardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.powerTowerLimit_isLimit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.powerTowerLimit_strongLimit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.powerTower_sequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.powerTower_strict_step` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.powerTower_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.powerTower_value_cardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.powerTower_value_lt_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.powerTower_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.power_equinumerous_binary_of_bounds` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.power_indexedProduct_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.power_indexedSum_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.power_le_cardinalSubsets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.product_small_nonempty_left_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.realFieldPoint_le_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.real_isField` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.real_onePoint_coordinates_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.reals_wellOrderable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.regular_indexedSum_small` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.regular_selfPowerBelow` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.regular_smallUnion_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.scalarActionGraph` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.scalarBoundGraph` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.scalarBoundGraph_sublinear` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.scalarBoundGraph_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.sch_cardinal_exponentiation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.sch_continuum_cases` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.sch_continuum_nonconstant` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.sch_gimel_witness` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.sch_power_above_continuum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.singular_iff_short_cardinal_sum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.smallCardinalSubsets` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.smallCardinalSubsets_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.smallerBasePowerSup` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.smallerBasePowerSup_eq_self` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.smallerBasePowerSup_isCardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.smallerBasePowerSup_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.smallerBasePowerSup_le_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.strictUpperChoices` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.strongLimit_continuum_eq_gimel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.strongLimits_properClass` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.subbasis_member_open` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.subbasis_open_neighborhood` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.subset_linearSpan` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.subset_onePointVectorSpan` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.topologyFromSubbasis` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.topologyFromSubbasis_isTopology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.topologyFromSubbasis_minimal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.two_disjoint_transversals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.tychonoff_compact_product` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.union_cardinalLE_infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.union_cardinalLE_product` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.union_cardinality_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.union_equinumerous_infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.value_continuumApproximants` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.vectorSpace_basis` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.vectorSpace_whole_subspace` | theorem |  | None in body graph |
| `Jech.Chapter05.vectorSpace_zero_subspace` | theorem | propext | None in body graph |
| `Jech.Chapter05.vector_mem_onePointVectorSpan` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.wellFounded_iff_no_descending` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.wellFounded_of_no_descending` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.wellOrder_iff_no_descending` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.well_ordering_principle` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.zorn` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.zorn_internal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.ClassImage` | definition |  | None in body graph |
| `Jech.Chapter06.CollectionPrinciple` | definition |  | None in body graph |
| `Jech.Chapter06.HereditarilyIn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.IsClassEquivalence` | inductive |  | None in body graph |
| `Jech.Chapter06.IsClassIsomorphism` | inductive |  | None in body graph |
| `Jech.Chapter06.IsClassRecursionSolution` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.IsExtensionalClass` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.IsExtensionalClassRelation` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.IsLeastOrdinalWith` | definition |  | None in body graph |
| `Jech.Chapter06.IsMembershipRecursionSolution` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.IsPredecessorClosed` | definition |  | None in body graph |
| `Jech.Chapter06.IsSetLikeOn` | definition |  | None in body graph |
| `Jech.Chapter06.IsTransitiveClass` | definition |  | None in body graph |
| `Jech.Chapter06.IsWellFoundedClassOn` | inductive |  | None in body graph |
| `Jech.Chapter06.ScottQuotient` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.bounded_solution_eq_class_graph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.cardinality_cumulativeHierarchy_inaccessible` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.cardinality_cumulativeHierarchy_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.cardinality_cumulativeHierarchy_omega_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classCollapse` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classCollapse_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classCollapse_image_transitive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classCollapse_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classCollapse_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classCollapse_preserves` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classCollapse_relation_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classCollapse_target_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classCollapse_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classPredecessors` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classPredecessors_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classPredecessors_eq_initialSegment` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classPredecessors_subset_closure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classRank` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classRank_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classRank_image_transitive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classRank_member_attained` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classRank_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classRank_range_ordinal_or_all` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classRank_strict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classRank_subset_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classRecursion` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classRecursion_eq_of_predecessors_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classRecursion_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classRecursion_history_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classRecursion_local_solution` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classRecursion_on_closed_set` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.classRecursion_solution` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.class_recursion_exists_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.class_recursion_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.collectionSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.collectionSet_collects` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.collection_principle` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.cumulativeHierarchy` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.cumulativeHierarchy_add_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.cumulativeHierarchy_cardinality_below_inaccessible` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.cumulativeHierarchy_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.cumulativeHierarchy_exhausts` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.cumulativeHierarchy_finite_natural` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.cumulativeHierarchy_inaccessible_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.cumulativeHierarchy_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.cumulativeHierarchy_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.cumulativeHierarchy_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.cumulativeHierarchy_omega_add_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.cumulativeHierarchy_omega_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.cumulativeHierarchy_omega_kpair_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.cumulativeHierarchy_subset_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.cumulativeHierarchy_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.cumulativeHierarchy_transitive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.cumulativeHierarchy_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.cumulativeHierarchy_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.extensionalClassRelation_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.extensionalClass_iff_membership` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.graph_from_collection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.hereditarilyIn_empty_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.hereditarilyIn_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.hereditarilyIn_iff_singletonClosure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.hereditarilyIn_iff_transitiveClosure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.hereditaryClass_largest` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.hereditaryClass_transitive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.hereditaryClass_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.hereditaryIndicator` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.hereditary_class_exists_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.hereditary_printed_criterion_counterexample` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.integerSet_subset_cumulativeHierarchy_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.isWellFoundedClassOn_set_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.leastOrdinalWith` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.leastOrdinalWith_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.leastOrdinalWith_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.leastOrdinalWith_minimal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.leastOrdinalWith_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.leastOrdinalWith_property` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.leastOrdinalWith_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.local_recursion_compatible` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.mem_classCollapse` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.mem_classPredecessors` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.mem_collectionSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.mem_cumulativeHierarchy` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.mem_cumulativeHierarchy_iff_rank` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.mem_cumulativeHierarchy_succ_rank` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.mem_predecessorClosure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.mem_scottRepresentative` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.mem_scottRepresentative_iff_rank` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.mem_transitiveClosure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.mem_transitiveClosure_iff_all` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.membershipCollapse` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.membershipCollapse_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.membershipCollapse_fixes_transitive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.membershipRecursion` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.membershipRecursion_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.membershipRecursion_local_characterization` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.membershipRecursion_local_solution` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.membershipRecursion_on_transitive_set` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.membership_classPredecessors` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.membership_class_induction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.membership_class_minimal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.membership_induction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.membership_induction_on_transitive_class` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.membership_irrefl` | theorem |  | None in body graph |
| `Jech.Chapter06.membership_isWellFoundedClass` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.membership_isomorphism_rigidity` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.membership_local_solution_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.membership_predecessors_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.membership_recursion_exists_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.membership_recursion_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.membership_wellFounded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.membership_wellFoundedOn` | theorem |  | None in body graph |
| `Jech.Chapter06.minimumClassRank` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.minimumClassRank_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.mostowski_collapse` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.mostowski_membership_collapse` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.no_finite_membership_cycle` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.no_infinite_membership_descent` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.ordinal_subset_cumulativeHierarchy` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.predecessorClosure` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.predecessorClosure_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.predecessorClosure_subset_class` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.predecessor_closed_set_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.rank_basic_operations_lt_add_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.rationalSet_subset_cumulativeHierarchy_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.regularity_minimal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.replacement_from_collection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.restrict_eq_graph_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.scottCardinal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.scottCardinal_eq_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.scottClass` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.scottClass_eq_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.scottRepresentative` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.scottRepresentative_congr` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.scottRepresentative_nonempty_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank_binUnion_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank_cumulativeHierarchy` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank_eq_membershipClassRank` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank_functionSet_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank_integerSet_le_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank_isLeast` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank_kpair_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank_le_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank_lt_add_omega_of_le_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank_mem_of_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank_ordinal_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank_power_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank_prod_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank_rationalSet_le_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank_realSet_le_succ_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank_sUnion_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank_singleton` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank_subset_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.setRank_upair_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.standard_number_sets_in_hierarchy` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.subset_cumulativeHierarchy_rank` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.subset_transitiveClosure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.transitiveClosure` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.transitiveClosure_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.transitiveClosure_eq_of_transitive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.transitiveClosure_idempotent` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.transitiveClosure_minimal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.transitiveClosure_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.transitiveClosure_singleton` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.transitiveClosure_subset_class` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.transitive_class_isomorphism_classes_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.transitive_class_isomorphism_identity` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.transitive_superset_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.transitive_transitiveClosure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.AlmostSubset` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.BooleanLE` | definition |  | None in body graph |
| `Jech.Chapter07.BooleanLT` | definition |  | None in body graph |
| `Jech.Chapter07.BooleanRefines` | definition |  | None in body graph |
| `Jech.Chapter07.ConstantOrInjectiveOn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderLanguage` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.FirstOrderLogicalAxiom` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.FirstOrderProof` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.FirstOrderProvable` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderSetStructure` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.FirstOrderSyntax` | inductive |  | None in body graph |
| `Jech.Chapter07.HasBooleanCommonRefinements` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.HasBooleanDenseIntersections` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.HasBooleanFiniteIntersectionProperty` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.HasCountableBooleanChainCondition` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.HasCountableIdealChainCondition` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.HasCountableIntersectionClosure` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.HasCountableUnionClosure` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.HasDecreasingPseudointersections` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.HasDensityZero` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.HasFiniteIntersectionProperty` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.HasIncreasingOrbit` | definition |  | None in body graph |
| `Jech.Chapter07.HasNoBooleanPartitionOfSize` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.HasOrdinalIntersectionClosure` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.HasOrdinalUnionClosure` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.HasSelectiveFunctions` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.HasStrongFiniteIntersectionProperty` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsAdmissibleBooleanImage` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsAlmostDecreasingSequence` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsArrayDistributiveBooleanAlgebra` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsAtomicBooleanAlgebra` | definition |  | None in body graph |
| `Jech.Chapter07.IsAtomlessBooleanAlgebra` | definition |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn` | inductive |  | None in body graph |
| `Jech.Chapter07.IsBooleanAntichain` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanArray` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanAtom` | definition |  | None in body graph |
| `Jech.Chapter07.IsBooleanCompletion` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsBooleanCongruence` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsBooleanCornerEmbedding` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsBooleanCut` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanEmbedding` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsBooleanFilter` | inductive |  | None in body graph |
| `Jech.Chapter07.IsBooleanHomomorphism` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsBooleanIdeal` | inductive |  | None in body graph |
| `Jech.Chapter07.IsBooleanInfimum` | definition |  | None in body graph |
| `Jech.Chapter07.IsBooleanIsomorphism` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanNormalFormCode` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanPartition` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanPrimeIdeal` | inductive |  | None in body graph |
| `Jech.Chapter07.IsBooleanSubalgebra` | inductive |  | None in body graph |
| `Jech.Chapter07.IsBooleanSupremum` | definition |  | None in body graph |
| `Jech.Chapter07.IsBooleanUltrafilter` | inductive |  | None in body graph |
| `Jech.Chapter07.IsCardinalityStableBooleanElement` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsCommutativeRingOn` | inductive |  | None in body graph |
| `Jech.Chapter07.IsCompleteBooleanAlgebra` | definition |  | None in body graph |
| `Jech.Chapter07.IsCompleteBooleanEmbedding` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsCompleteBooleanHomomorphism` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsCompleteBooleanSubalgebra` | inductive |  | None in body graph |
| `Jech.Chapter07.IsCompleteSetAlgebra` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsCountablyCompleteBooleanAlgebra` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsCountablyCompleteBooleanFilter` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsCountablyCompleteBooleanIdeal` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsCountablyCompleteFilterOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsCountablyCompleteIdealOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsDenseBooleanSubalgebra` | definition |  | None in body graph |
| `Jech.Chapter07.IsDenseBooleanSubset` | definition |  | None in body graph |
| `Jech.Chapter07.IsFilterOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsFinitePartialBooleanIso` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsIdealAntichain` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsIdealOn` | inductive | Classical.choice | None in body graph |
| `Jech.Chapter07.IsIndependentFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaChainCondition` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaCompleteBooleanAlgebra` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaCompleteBooleanFilter` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsKappaCompleteBooleanIdeal` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsKappaCompleteFilterOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsKappaCompleteIdealOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsKappaDistributiveBooleanAlgebra` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaSaturatedBooleanAlgebra` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaSaturatedIdealOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsMaximalBooleanAntichain` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsMaximalBooleanFilter` | definition |  | None in body graph |
| `Jech.Chapter07.IsMaximalBooleanIdeal` | definition |  | None in body graph |
| `Jech.Chapter07.IsMaximalFilterOn` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsOpenDenseBooleanSubset` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsPPointOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsPartialBooleanHomomorphism` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsPrimeIdealOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsPrincipalFilterOn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsPrincipalIdealOn` | definition |  | None in body graph |
| `Jech.Chapter07.IsRamseyUltrafilterOn` | inductive |  | None in body graph |
| `Jech.Chapter07.IsRealUltrafilterLimit` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsRegularBooleanCut` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsRegularBooleanSubalgebra` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsRudinKeislerMinimal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsStableBooleanElement` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsStrictlyDescendingBooleanSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsTopologicalUltrafilterLimit` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsUltrafilterOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsUniformUltrafilterOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.NaturalOrbitsMeet` | definition |  | None in body graph |
| `Jech.Chapter07.RudinKeislerLE` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.RudinKeislerTypeLE` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.UltrafilterPermutationEquivalent` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.almostSubset_of_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.almostTowerFilter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.atomicCompleteBooleanAlgebra_countable_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.atomic_complete_representation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.atomlessBooleanAlgebra_iff_splits` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.atomlessBooleanAlgebra_infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.atomlessCompleteBooleanAlgebra_countable_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.badCofiniteBlocks` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.binary_zero_fibre` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAdjoin` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAdjoinValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAdjoinValue_blend` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAdjoin_isSubalgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAntichainTrace` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAntichainTrace_cover` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAntichainTrace_relative` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAntichain_chain_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAntichain_descending_sequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAntichain_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAntichain_ideal_representatives` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAntichain_maximal_extension` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAntichain_refinement_sum_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAntichain_union_refinements` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanArrayBranchProducts` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanArrayBranchProducts_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanArrayRows` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanArrayRows_secondProjection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanArrayRows_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanArrayValueGraph` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanArrayValueGraph_choice` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanArrayValueGraph_lift` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAtomMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAtomMap_bijective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAtomMap_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAtomSplitValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAtomSplitValue_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAtomicPart` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAtomicPart_complement_atomless` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAtomicPart_isAtomic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAtomicPart_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAtoms` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAtomsBelow` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAtomsBelow_supremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanAtoms_antichain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanBackAndForthMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanBackAndForthMap_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanBackAndForthRound` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanBackAndForthRound_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanBackAndForthStage` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanBackAndForthStage_directed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanBackAndForthStage_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanBackAndForthStage_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanBackAndForthStage_subset_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanBackAndForthStage_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanBackAndForthStage_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanBackAndForthStates` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanBackAndForthStates_counter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanBackAndForthStates_sequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanBackAndForthStep` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanBelowDomain` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanBinaryGraph` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanBinaryGraph_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanBinaryGraph_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanBlend` | definition |  | None in body graph |
| `Jech.Chapter07.booleanBranchProducts` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanBranchProducts_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCantorBernsteinMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCantorBernsteinMap_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCantorBernsteinPivot` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCantorBernsteinPivot_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCardinalityStableElements` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCardinalityStableElements_dense` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCardinalityStableElements_partition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanClassImage` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanClassImage_class` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanComplement_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanComplement_image_involution` | theorem |  | None in body graph |
| `Jech.Chapter07.booleanComplementaryParts_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCompletionIsomorphism` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCompletionIsomorphism_bijective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCompletionIsomorphism_extends` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCompletionIsomorphism_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCompletionIsomorphism_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCompletionMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCompletionMap_dense` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCompletionMap_embedding` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCompletionMap_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCornerEmbedding_of_relative_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCornerIterate` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCornerIterate_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCornerOrbit` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCornerOrbit_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCornerOrbit_shift` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCornerPaste` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCornerPaste_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCornerSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCornerSequence_equations` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCornerSequence_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCornerSequence_range` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCornerSequence_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCornerSeries` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCornerSeries_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCornerSeries_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCut_familyInter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCut_inter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanCut_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanDifference` | definition |  | None in body graph |
| `Jech.Chapter07.booleanDifference_set` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanDual` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanDual_involution` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanDual_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanExtensionBounds` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanExtensionLower` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanExtensionUpper` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanFamilyDownward` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanFamilyDownward_isCut` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanFilterLift` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanFilterLift_isFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanFilter_chain_union` | theorem |  | None in body graph |
| `Jech.Chapter07.booleanFilter_intersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanGeneratorPattern` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanGeneratorPattern_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanIdealClass` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanIdealClass_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanIdealJoin` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanIdealMeet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanIdealNeg` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanIdealProjection` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanIdealProjection_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanIdealQuotient` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanIdealRelation` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanIdealRelation_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanInclusion_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanInitialMap` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.booleanInitialMap_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanKernel` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanKernelClass_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanLE_set_iff_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanLiterals` | definition |  | None in body graph |
| `Jech.Chapter07.booleanLiterals_neg_closed` | theorem | propext | None in body graph |
| `Jech.Chapter07.booleanLiterals_subset` | theorem | propext | None in body graph |
| `Jech.Chapter07.booleanLiterals_subset_monomials` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanLowerBounds` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanMonomials` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanMonomials_meet_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanMonomials_neg_normalForm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanMonomials_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanMonomials_subset_normalForms` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanNormalFormCode_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanNormalFormValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanNormalForm_code_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanNormalForms` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanNormalForms_finite_product` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanNormalForms_isSubalgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanNormalForms_join_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanNormalForms_meet_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanNormalForms_neg_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanNormalForms_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanOneGeneratorExtension` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanOneGeneratorExtension_extends` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanOneGeneratorExtension_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanOneGeneratorExtension_homomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanOneGeneratorExtension_new` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanOneGeneratorExtension_old` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanOneGeneratorExtension_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanOrthogonal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanOrthogonal_antitone` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanOrthogonal_endpoints` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanOrthogonal_iff_principal_disjoint` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanOrthogonal_intersection_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanOrthogonal_isCut` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanOrthogonal_isRegular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanOrthogonal_principal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanOrthogonal_triple` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanOrthogonal_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanPairwiseMeets` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanPartitionCoordinates` | definition |  | None in body graph |
| `Jech.Chapter07.booleanPartitionCoordinates_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanPartitionCoordinates_sum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanPartitionMap` | definition |  | None in body graph |
| `Jech.Chapter07.booleanPartitionMap_bijective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanPartitionSaturationSup` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanPartitionSaturationSup_cardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanPartitionSaturationSup_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanPartition_product_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanPositive` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanPrimeIdeal_iff_maximal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanPrimeIdeal_iff_twoElementQuotient` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanPrincipalCut` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanPrincipalCut_endpoints` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanPrincipalCut_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanPrincipalCut_isCut` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanPrincipalCut_isRegular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanPrincipalCut_join` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanPrincipalCut_meet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanPrincipalCut_subset_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanPrincipalFilter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanPrincipalFilter_isFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanPrincipalIdeal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanPrincipalIdeal_isIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanProduct` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.booleanProductOfSums` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanProductOfSums_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanProduct_spec` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.booleanQuotientBinary` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanQuotientBinary_class` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanQuotientFactor` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanQuotientFactor_bijective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanQuotientFactor_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanQuotientMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanQuotientMap_onto` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanQuotientMap_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanQuotientUnary` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanQuotientUnary_class` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanRefines_iff_subset_downward` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanRegularization` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanRegularization_density` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanRegularization_endpoints` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanRegularization_idempotent` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanRegularization_inter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanRegularization_isRegular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanRegularization_least` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanRegularization_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanRelativeFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanRelativeSaturation` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanRelativeSaturation_below_antichain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanRelativeSaturation_below_antichain_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanRelativeSaturation_cardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanRelativeSaturation_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanRelativeSaturation_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanRelativeSaturation_le_partitionSup` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanRelativeSaturation_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanRing_operationGraphs` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanRowDecisionFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanRowDecisionFamily_openDense` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanRowSums` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanRowSums_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanRow_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanSaturationCardinal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanSaturationCardinal_below_antichain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanSaturationCardinal_le_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanSaturationCardinal_regular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanSaturationCardinal_relative_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanSaturationCardinal_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanSaturationCardinal_subalgebra_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanSaturationCardinal_uncountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanSaturationCardinal_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanSaturation_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanSaturation_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanSaturation_iff_no_descending` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanSelection_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanSequenceTail` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanSplitIdeal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanSplitIdeal_isIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanStableElements` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanStableElements_openDense` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanSubalgebra_eq_of_separates_ultrafilters` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanSubalgebra_intersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanSum` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.booleanSumOfProducts` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanSumOfProducts_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanSum_meet_booleanSum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanSum_spec` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.booleanSupremum_iff_order` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.booleanSymmetricDifference` | definition |  | None in body graph |
| `Jech.Chapter07.booleanTrivialSubalgebra` | theorem |  | None in body graph |
| `Jech.Chapter07.booleanUltrafilterSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanUltrafilterSet_infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanUltrafilterSet_ne_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanUltrafilter_iff_maximal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanUltrafilter_restriction_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.booleanUltrafilter_separating_family` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.boolean_complete_of_antichain_suprema` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.boolean_completion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.boolean_distributivity_array_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.boolean_distributivity_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.boolean_distributivity_empty_row` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.boolean_distributivity_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.boolean_empty_values` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.boolean_first_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.boolean_identity_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.boolean_indexed_intersection_isCut` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.boolean_isomorphism_of_orderIsomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.boolean_order_bijection_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.boolean_principal_trivial` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.boolean_row_partition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.boolean_ultrafilter_contains` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.boolean_ultrafilter_extend_compatible` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.boolean_ultrafilter_extension` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.boolean_ultrafilter_separates_order` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.borelLebesgueNullIdeal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.borelMeagerIdeal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.cardinalLE_binUnion_infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.cardinalLT_binUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.cardinalityStableBooleanElement_below` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.ch_pPoint_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.ch_ramsey_ultrafilter_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.chain_union_isFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.coSmallFilter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.coSmallFilter_isFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.cofinal_relativeSaturation_antichain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.compact_ultrafilter_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.compact_ultrafilter_map_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.complement_antitone` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.complement_family_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.completeBooleanAlgebra_countable_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.completeBooleanSubalgebra_intersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.completeBooleanSubalgebra_self` | theorem |  | None in body graph |
| `Jech.Chapter07.complete_boolean_embedding_extension` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.complete_partial_transversal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.complete_subalgebra_and_maximal_antichain_counterexample` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.completionTransfer` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.completionTransfer_le_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.completionTransfer_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.completionTransfer_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.completionTransfer_old` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.completionTransfer_old_le_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.completionTransfer_reverse` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.completionTransfer_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.constant_large_set_of_principal_pushforward` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.countableBooleanChainCondition_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.countableBooleanChainCondition_iff_aleph_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.countablePower_fixed_of_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.countableSubsetIdeal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.countableSubsetIdeal_countablyComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.countableSubsetIdeal_least` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.countable_infinite_pseudointersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.countable_infinite_split` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.countablyCompleteBooleanAlgebra_iff_alephOne` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.countablyCompleteBooleanFilter_iff_alephOne` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.countablyCompleteBooleanIdeal_iff_alephOne` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.countablyCompleteFilter_iff_alephOne` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.countablyCompleteFilter_iff_indexed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.countablyCompleteIdeal_iff_alephOne` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.countablyCompleteIdeal_iff_indexed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.countably_infinite_partition_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.decreasingBooleanSequence_countable_antichain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.denseBooleanSubset_contains_partition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.densityRatio` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.densityRatio_nonneg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.densitySequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.densitySequence_distance_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.densitySequence_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.densitySequence_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.densityZeroIdeal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.densityZeroIdeal_isIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.dualFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.dualFamily_eq_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.dualFamily_involutive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.dualFamily_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.empty_hasDensityZero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.eventualCofiniteFilter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.eventualCofiniteFilter_complement_part` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.eventualCofiniteFilter_isFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.eventualCofinite_extension_not_pPoint` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_1` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_10` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_11` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_12` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_13` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_14` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_15` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_16` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_17` | theorem |  | None in body graph |
| `Jech.Chapter07.exercise_7_18` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_18_sequences` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_19` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_2` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_20` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_21` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_21_cardinality` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_22` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_23` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_24` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_25` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_26` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_27` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.exercise_7_28` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_29` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_3` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_30` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_31` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_32` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_33` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_4` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_5` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_6` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_7` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_8` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.exercise_7_9` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.extend_injection_to_natural_permutation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.finiteBooleanAlgebra_atomic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.finiteBooleanAlgebra_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.finiteBooleanAlgebra_power_of_two` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.finiteBooleanAtom_zero_test` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.finiteBooleanEmbedding_extend` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.finiteBooleanMatchingElement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.finiteBooleanRound_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.finitePartialBooleanIso_of_embedding` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.finiteSequences_cardinalLE_infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.finiteSubalgebra_atomsBelow_supremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.finiteSubalgebra_atoms_supremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.finiteSubsets_cardinalLE_infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.finiteSubsets_isIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.finiteSubsets_tailFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.finiteSubsets_tailFilter_nonprincipal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.finite_boolean_bounds` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.finite_boolean_family_minimal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.finite_boolean_values` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.finite_trace_separator` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstCategory_countable_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstCategory_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstCategory_sequence_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstCategory_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstCategory_subset_carrier` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstFailureLayer` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstOrbitExit` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.firstOrbitExit_step` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.firstOrderBinary` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstOrderDecode` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstOrderDecode_code` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstOrderEquivalence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstOrderEquivalence_codes` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstOrderEquivalence_equivalence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstOrderNegation` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstOrderProofs` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstOrderProvable_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstOrderSentences` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstOrderSingletonModel` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstOrderSingletonModel_application` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstOrderSingletonModel_relation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstOrder_iff_refl` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstOrder_operations_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstOrder_operations_codes` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstOrder_operations_congr` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstOrder_propositional` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.firstOrder_truth_and_not_falsity` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.frechetFilter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.frechetFilter_delete_point` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.frechetFilter_isFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.frechetFilter_not_principal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.frechet_subset_eventualCofiniteFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.fubiniFilter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.fubiniFilter_isFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.fubiniFilter_isUltrafilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.functionFibres` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.functionFibres_atMostCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.functionFibres_isPartition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedAtoms_cardinalLE_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedBooleanFilter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedBooleanFilter_contains` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedBooleanFilter_eq_intersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedBooleanFilter_isFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedBooleanFilter_least` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedBooleanSubalgebra` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedBooleanSubalgebra_adjoin` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedBooleanSubalgebra_atMostCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedBooleanSubalgebra_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedBooleanSubalgebra_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedBooleanSubalgebra_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedBooleanSubalgebra_iff_code` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedBooleanSubalgebra_isSubalgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedBooleanSubalgebra_minimal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedBooleanSubalgebra_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedBooleanSubalgebra_normalForms` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedBooleanSubalgebra_subset_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedCompleteBooleanSubalgebra` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedCompleteBooleanSubalgebra_isComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedCompleteBooleanSubalgebra_minimal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedFilter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedFilter_contains` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedFilter_eq_intersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedFilter_isFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.generatedFilter_least` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.hasDensityZero_iff_metricConverges` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.homogeneousCompleteBooleanAlgebra_countable_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.ideal_countableChainCondition_iff_quotient` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.ideal_saturated_iff_no_quotient_partition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.ideal_saturated_iff_quotient_chainCondition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.image_cardinalLT_of_ordinal_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.increasingOrbitParity` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.increasingOrbitParity_step` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.independentCell` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.independentCodeCarrier` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.independentCodeCarrier_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.independentCodeCell` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.independentCodeCell_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.independentCodeTest` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.independentCodeTest_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.independent_code_family` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.independent_code_family_size` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.independent_family_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.independent_prescriptions_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.indexedFamilyInter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.indexedFamilyInter_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.infiniteCompleteBooleanAlgebra_countable_antichain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.infinite_constant_or_injective_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.initialCount` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.initialCount_binUnion_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.initialCount_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.initialCount_hasSize` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.initialCount_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.initialCount_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.initialCount_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.initialCount_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.injective_large_set_of_inverse_pushforward` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.intersection_isFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.invariant_independent_not_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.invariant_natural_coloring_not_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.invariant_two_color_not_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.kappaChainCondition_iff_no_descending` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.kappaChainCondition_iff_no_exact_antichain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.kappaChainCondition_iff_no_partition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.kappaChainCondition_iff_small_antichains` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.kappaCompleteBooleanAlgebra_of_suprema` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.kappaCompleteFilter_iff_indexed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.kappaCompleteIdeal_iff_indexed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.largeSections` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.lebesgueNullIdeal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.lemma_7_16` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.lemma_7_16_array` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.lindenbaumAlgebra` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.lindenbaumClass` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.lindenbaumClass_eq_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.lindenbaumClass_eq_of_propositional` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.lindenbaumJoin` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.lindenbaumJoin_class` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.lindenbaumMeet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.lindenbaumMeet_class` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.lindenbaumNegation` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.lindenbaumNegation_class` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.lindenbaumOne` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.lindenbaumZero` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.lindenbaum_isBoolean` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.lindenbaum_operation_graphs` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.lindenbaum_zero_one_classes` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.maximalBooleanAntichain_iff_meets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.maximalBooleanAntichain_iff_partition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.maximal_refinement_supremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.meagerFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.meagerFamily_countablyComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_almostTowerFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_booleanAdjoin` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_booleanAdjoin_self` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_booleanAtoms` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_booleanBackAndForthMap` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_booleanCardinalityStableElements` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_booleanDual` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_booleanMonomials` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_booleanNormalForms` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_booleanOrthogonal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_booleanPairwiseMeets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_booleanPositive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_booleanPrincipalCut` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_booleanSplitIdeal_left` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_booleanSplitIdeal_right` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_booleanStableElements` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_booleanUltrafilterSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_borelLebesgueNullIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_borelMeagerIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_coSmallFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_countableSubsetIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_densityZeroIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_densityZeroIdeal_iff_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_dualFamily` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_eventualCofiniteFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_eventualCofiniteFilter_indexed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_firstFailureLayer` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_firstOrderSentences` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_frechetFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_functionFibres` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_generatedBooleanFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_generatedBooleanSubalgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_generatedCompleteBooleanSubalgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_generatedFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_lebesgueNullIdeal_iff_measure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_lindenbaumAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_meagerFamily` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_outerNullFamily` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_own_booleanPrincipalCut` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_principalFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_pushforwardFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_regularCutAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_relativeBooleanAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_setIdealQuotient` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_smallSetIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_stoneAtomFamily_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_stoneSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_syntaxPairClosure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_tailFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_ultrafilterFamily` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_ultrafilterPermutationClass` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_uniformGenerators` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_uniformUltrafilterFamily` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.mem_upperCone` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.naturalIterate` | definition |  | None in body graph |
| `Jech.Chapter07.naturalIterate_add` | theorem |  | None in body graph |
| `Jech.Chapter07.naturalIterate_step` | theorem |  | None in body graph |
| `Jech.Chapter07.naturalMapValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.naturalMapValue_code` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.naturalSubsetOf` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.naturalUltrafilterPermutationRelation` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.naturalUltrafilterPermutationRelation_isEquivalence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.natural_decreasing_run_stops` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.nonAtomicBooleanAlgebra_countable_antichain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.non_pPoint_extension_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.non_pPoint_ultrafilter_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.nonprincipal_ultrafilter_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.nowhereDense_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.nowhereDense_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.omega_not_hasDensityZero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.omega_type_of_finite_predecessors` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.one_mem_booleanMonomials` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.one_mem_booleanNormalForms` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.orbitLeastNatural` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.orbitLeastNatural_spec` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.orbitMeeting` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.orbitMeeting_spec` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.orbitRepresentative` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.orbitRepresentative_spec` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.orbitRepresentative_step` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.orbit_meeting_parity` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter07.ordinal_function_range_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.outerMeasure_countable_union_null` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.outerNullFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.outerNullFamily_countablyComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.pPoint_of_decreasing_pseudointersections` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.partialBooleanHomomorphism_chain_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.partitionLabelMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.partitionLabelMap_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.partitionLabelMap_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.permutationEquivalent_iff_mutual_reductions` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.pointFilter_isUltrafilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.pospisil_uniform_ultrafilter_count` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.powerBooleanAtom_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.powerSet_countable_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.power_booleanInfimum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.power_booleanSupremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.power_completeBooleanAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.power_isAtomicBooleanAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.power_isCompleteSetAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.power_isIdeal` | theorem | propext, Classical.choice | Documented bootstrap |
| `Jech.Chapter07.preimage_family_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.prime_ideal_theorem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.principalFilter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.principalFilter_countablyComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.principalFilter_familyInter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.principalFilter_isFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.principalFilter_kappaComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.principalFilter_whole` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.principal_pushforward_of_constant_large_set` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.pushforwardFilter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.pushforwardFilter_compose` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.pushforwardFilter_eq_of_agree` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.pushforwardFilter_identity` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.pushforwardFilter_inverse` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.ramsey_of_selective_functions` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.real_borel_booleanAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.real_borel_boolean_countablyComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.real_borel_sigmaIdeals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.real_ultrafilter_ball_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.real_ultrafilter_limit_iff_topological` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.regularBooleanCut_familyInter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.regularBooleanCut_iff_source` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.regularCutAlgebra` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.regularCutAlgebra_endpoints` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.regularCutAlgebra_inter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.regularCutAlgebra_join` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.regularCutAlgebra_neg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.regularCutJoin` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.regularCutJoin_assoc` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.regularCutJoin_comm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.regularCutJoin_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.regularCut_absorption` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.regularCut_complement_laws` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.regularCut_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.regularCut_infimum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.regularCut_isBooleanAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.regularCut_join_meet_distrib` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.regularCut_le_iff_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.regularCut_meet_join_distrib` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.regularCut_supremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.regular_partition_chainCondition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.relativeBooleanAlgebra` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.relativeBooleanAlgebra_atom_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.relativeBooleanAlgebra_atomless` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.relativeBooleanAlgebra_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.relativeBooleanAlgebra_countablyComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.relativeBooleanAlgebra_infimum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.relativeBooleanAlgebra_isBoolean` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.relativeBooleanAlgebra_kappaComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.relativeBooleanAlgebra_le_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.relativeBooleanAlgebra_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.relativeBooleanAlgebra_nested` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.relativeBooleanAlgebra_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.relativeBooleanAlgebra_supremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.relativeBooleanAlgebra_supremum_ambient` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.relativeBooleanAlgebra_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.relativeBooleanAntichain_ambient` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.relativeBooleanProjection` | definition |  | None in body graph |
| `Jech.Chapter07.relativeBooleanProjection_homomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.relativeBooleanProjection_kernel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.relativeBooleanProjection_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.relativeBoolean_kernelIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.relativeBoolean_quotient_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.rudinKeislerTypeLE_classes` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.rudinKeislerTypeOrder` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.rudinKeislerTypeOrder_partialOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.rudinKeislerTypes` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.selective_functions_of_listed_tower` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.selective_stage_refinement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.selective_tower_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.setAlgebra_infimum_intersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.setAlgebra_isBoolean` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.setAlgebra_kappaComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.setAlgebra_supremum_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.setIdealClass` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.setIdealClass_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.setIdealJoin` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.setIdealMeet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.setIdealNeg` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.setIdealProjection` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.setIdealProjection_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.setIdealQuotient` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.sigmaAlgebra_countablyComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.sikorski_extension` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.singleton_mem_smallCardinalSubsets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.singularCardinal_omega_lt` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.singularCardinal_successor_lt` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.singular_partition_saturation_sup` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.smallCardinalSubsets_kappaComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.smallCardinalSubsets_least` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.smallSetIdeal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.smallSetIdeal_eq_smallCardinalSubsets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.smallSetIdeal_isIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.small_family_ordinal_enumeration` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.small_omegaSuccessor_iff_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.stableBooleanElement_below` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.stableBooleanElements_partition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.stoneAlgebra` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.stoneAlgebra_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.stoneAlgebra_isSetAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.stoneAlgebra_subalgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.stoneAtomFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.stoneAtomFamily_maximal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.stoneAtomFamily_power_not_ambient_maximal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.stoneAtomFamily_power_union_missing` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.stoneMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.stoneMap_bijective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.stonePowerAlgebra_not_completeSubalgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.stoneSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.stoneSet_constants` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.stoneSet_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.stoneSet_join` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.stoneSet_meet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.stoneSet_neg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.stoneSet_subset_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.stone_representation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.strictlyDescendingBooleanSequence_antichain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.subset_booleanAdjoin` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.subset_booleanRegularization` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.subset_generatedBooleanSubalgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.subset_generatedCompleteBooleanSubalgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.subset_regularCutJoin` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.supremum_lowerBounds_isInfimum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.syntaxPairClosure` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.syntaxPairClosure_base` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.syntaxPairClosure_pair` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.syntaxPairStage` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.syntaxPairStages` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.tailFilter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.tailFilter_isFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.theorem_7_15` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.ultrafilterFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.ultrafilterPermutationClass` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.ultrafilterPermutationClass_eq_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.ultrafilter_count` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.ultrafilter_extension` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.ultrafilter_iff_maximal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.ultrafilter_of_finiteIntersectionProperty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.uniformGenerators` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.uniformGenerators_binary` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.uniformGenerators_finiteIntersectionProperty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.uniformGenerators_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.uniformUltrafilterFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.uniform_extension_prescribing` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.uniform_prescription_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.upperCone` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.upperCone_mem_tailFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.verticalSection` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.vnat_mem_naturalSubsetOf` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.wellOrder_of_finite_predecessors` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.zero_mem_booleanNormalForms` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.HasPositivePressingDown` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.HasSmallSubsetPressingDown` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsBinaryUpperSelector` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter08.IsClosedIn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter08.IsClosedOnSmallSubsets` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter08.IsClosedOrdinalBlock` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter08.IsClub` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter08.IsClubOnSmallSubsets` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter08.IsCountableSubsetClub` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter08.IsDirectedByInclusion` | definition |  | None in body graph |
| `Jech.Chapter08.IsEventuallyDifferentFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsEventuallyDifferentOn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsFineSmallSubsetFilter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsIdealPositive` | definition |  | None in body graph |
| `Jech.Chapter08.IsInclusionIncreasing` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsLimitPoint` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsMahloCardinal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalCardinalSequence` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter08.IsNormalCofinalSequence` | inductive |  | None in body graph |
| `Jech.Chapter08.IsNormalFilterOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter08.IsNormalIdealOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter08.IsNormalOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter08.IsNormalSmallSubsetFilterOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter08.IsRegressiveOn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsSmallSubsetFilterPositive` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsStationary` | inductive |  | None in body graph |
| `Jech.Chapter08.IsStationaryOnSmallSubsets` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter08.IsStationaryPartition` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter08.IsStationaryRestrictionCode` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsUnboundedOnSmallSubsets` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsWeaklyMahlo` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.StationaryBelow` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.StationaryClassBelow` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.UltrafilterFunctionLT` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.binaryUpperSelector_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.boundedFunctionFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.boundedFunctionFamily_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.bounded_complement_mem_clubFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.bounded_mem_nonstationaryIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.canonicalGamma_ge_second` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.cardinalsBelow` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.cardinalsBelow_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.cardinalsBelow_isClub` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.closedRange_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.closedRange_exact_endpoint` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.closedRange_finite_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.closedRange_initial_length` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.closedRange_omega_blocks` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.closedRange_singleton` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.closurePoints` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.closurePoints_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.closurePoints_isClub` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.clubEnumeration` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.clubEnumeration_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.clubEnumeration_normal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.clubEnumeration_range` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.clubFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.clubFamily_finiteIntersectionProperty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.clubFilter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.clubFilter_cofinalityComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.clubFilter_eq_generatedFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.clubFilter_isFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.clubFilter_isFilter_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.clubFilter_kappaComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.clubFilter_least_normal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.clubFilter_normal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.clubFilter_not_ultrafilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.clubPredecessor` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.clubPredecessor_ordinal_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.clubThread` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.clubThread_decreasing_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.clubThread_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.clubThread_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.clubThread_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.clubThread_strict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.club_normal_enumeration_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.club_of_smaller_cofinalities` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.club_orderType` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.cofinalCoordinate` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.cofinalSubset_iff_above` | theorem |  | None in body graph |
| `Jech.Chapter08.cofinal_stationary_fibres_of_highValues` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.cofinalityClass` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.cofinalityClass_below_regulars` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.cofinalityClass_disjoint` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.cofinalityClass_nonstationary_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.cofinalityClass_restrict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.cofinalityClass_stationaryBelow` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.cofinalityClass_stationary_complement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.cofinalityClass_stationary_iff_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.cofinalityClass_stationary_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.cofinality_nonzero_has_sequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.complement_diagonalInter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.continuousCofinalSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.continuousCofinalSequence_cardinals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.continuousCofinalSequence_normal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.continuousCofinalSequence_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.continuousCofinalValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.continuousCofinalValue_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.continuousCofinalValue_strict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.continuousCofinalValue_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.coordinateBoundSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.coordinateDomain` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.countableLimit_cofinal_sequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.countableLimit_cofinality_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.countableOperationClosurePoints` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.countableOperationClosurePoints_isClub` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.countableSubsetClub_iff_omegaChain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.countableSubset_club_refinement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.countableSubset_mem_small` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.countableSubsets` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.countableSubsets_eq_cardinalSubsets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.countableSubsets_isClub` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.countableValue_enumerations` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.diagonalInter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.diagonalInter_eq_indexedInter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.diagonalInter_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.diagonalInter_prefix` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.diagonalInter_trim` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.diagonalUnion` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.diagonalUnion_congr` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.diagonal_successorTails_eq_limitOrdinals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.directedHull` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.directedHullStep` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.directedHullStep_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.directedHullStep_extensive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.directedHullStep_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.directedHullStep_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.directedHull_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.directedHull_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.directedHull_directed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.directedHull_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.directedHull_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.directed_countable_cofinal_chain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.early_inaccessible_regulars_nonstationary` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.exercise_8_10` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.exercise_8_11` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.exercise_8_12` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.exercise_8_13` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.exercise_8_14` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.exercise_8_15` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.exercise_8_16` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.exercise_8_17` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.exercise_8_18` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.exercise_8_19` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.exercise_8_4` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.exercise_8_5` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.exercise_8_5_endpoint` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.exercise_8_5_successor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.exercise_8_6` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.exercise_8_7` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.exercise_8_8` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.exercise_8_9` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.fibrePartition` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.filter_member_stationary` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finalSegment` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finalSegment_eq_complement_successor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finiteClosureHull` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finiteClosureHull_eq_of_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finiteClosureHull_finite_supports` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finiteClosureHull_least` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finiteClosureHull_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finiteClosureHull_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finiteClosureStep` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finiteClosureStep_extensive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finiteClosureStep_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finiteClosureStep_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finiteSubset_image_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finiteSubset_mem_smallSubsets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finiteSubset_monotone_club_refinement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finiteSubsets_properSubset_wellFounded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finiteSupportPrefix` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finiteSupportPrefix_eq_of_initial` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finiteSupportPrefix_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finiteSupport_enumeration_restrict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finiteSupport_extend_above` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finiteSupport_extension_prefix` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finiteSupport_orderLabels_agree` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finiteSupport_orderType_eq_size` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finiteSupport_strict_upper` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finite_properSubset_cardinality_lt` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.finite_subset_inclusionChain_stage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.fodor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.fodor_fibre` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.highValues` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.inaccessibleIndex` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.inaccessibleIndexMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.inaccessibleIndexMap_eq_orderTypeMap` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.inaccessibleIndexMap_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.inaccessibleIndexMap_regressive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.inaccessibleIndexMap_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.inaccessibleIndex_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.inaccessibleIndex_lt_of_inaccessible` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.inaccessibleIndex_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.inaccessible_cardinal_clubs` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.inaccessible_of_cofinal_strongLimits` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.inaccessiblesBelow` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.inaccessiblesBelow_initialSegment` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.inclusionIteration_increasing` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.inclusionIteration_isFunction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.increasing_self_extensive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.indexedInter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.isClosedIn_diagonalInter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.isClosedIn_familyInter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.isClosedIn_iff_short_increasing_sup` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.isClub_diagonalInter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.isClub_familyInter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.isClub_finalSegment` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.isClub_indexedInter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.isClub_limitOrdinals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.isClub_limitPoints` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.isClub_whole` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.isLimitPoint_iff_above` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.isLimitPoint_inter_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.isStationary_cofinalityClass` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.isStationary_whole` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.kuekerArity` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.kuekerArityMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.kuekerArityMap_isInjection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.kuekerArity_decode` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.kuekerArity_ge_support` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.kuekerArity_mem_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.kuekerArity_mem_range` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.kuekerArity_ne_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.kuekerOperation` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.kuekerOperationValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.kuekerOperationValue_assigned` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.kuekerOperationValue_singleton` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.kuekerOperation_closed_implies` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.kuekerOperation_isFunctionFrom` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.kueker_basis_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.kueker_basis_large` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.largeSmallSubsets` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.largeSmallSubsets_isClub` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.least_inaccessible_not_mahlo` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.least_inaccessible_singularStrongLimits_club` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.lemma_8_14` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.lemma_8_15` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.lemma_8_15_general` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.lemma_8_16` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.lemma_8_16_general` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.lemma_8_23` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.lemma_8_25` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.lemma_8_26` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.limitCardinal_cardinal_infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.limitCardinalsBelow` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.limitCardinalsBelow_isClub` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.limitOrdinals` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.limitPoints` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.limitPoints_cardinalsBelow` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.limitPoints_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.limitPoints_club_below` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.limitPoints_isClub_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.limitPoints_restrict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mahlo_iff_stationary_inaccessibles` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mahlo_of_cofinal_strongLimits` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_boundedFunctionFamily` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_cardinalsBelow` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_closurePoints` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_clubFamily` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_clubFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_cofinalityClass` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_coordinateBoundSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_coordinateDomain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_countableOperationClosurePoints` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_countableSubsets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_diagonalInter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_diagonalUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_finalSegment` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_finiteSupportPrefix` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_highValues` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_inaccessiblesBelow` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_indexedInter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_largeSmallSubsets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_limitCardinalsBelow` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_limitPoints` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_nonreflectionPoints` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_nonstationaryIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_normalFixedPoints` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_operationClosurePoints` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_regularCardinalIndex` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_regularCardinalsBelow` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_smallSubsetClosurePoints` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_smallSubsetClubFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_smallSubsetCone` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_smallSubsetDiagonal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_smallSubsetFamilyImage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_smallSubsetLift` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_smallSubsetProjection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_stationaryFiber` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_stationaryPredecessors` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_stationaryQuotient` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_stationarySubsets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_stationaryTrace` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_strongLimitsBelow` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_successorCoordinateBoundSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_trace_cofinalityClass_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.mem_weaklyInaccessiblesBelow` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.nextIn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.nextIn_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.no_mahlo_without_smaller_index_fixed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.no_normal_finalSegment_filter_on_singular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.no_single_operation_basis_above_omegaOne` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.nonreflectionPoints` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.nonstationaryIdeal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.nonstationaryIdeal_cofinalityComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.nonstationaryIdeal_diagonal_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.nonstationaryIdeal_eq_dual` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.nonstationaryIdeal_isIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.nonstationaryIdeal_kappaComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.nonstationaryIdeal_normal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.nonstationaryQuotient_diagonal_bounds` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.nonstationaryQuotient_kappaComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.nonstationaryQuotient_successorComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.nonstationary_iff_avoidingClub` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter08.normalCardinalSequence_of_normalFunction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.normalFixedPoints` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.normalFixedPoints_isClub` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.normalIdeal_of_pressingDown` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.normalOn_of_normalClass` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.normal_cardinals_countable_cofinality_stationary` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.normal_cofinal_sequence_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.normal_filter_omega_principal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.omegaIteration_bounded_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.omegaIteration_bounded_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.omegaIteration_limitPoint_of_between` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.omegaIteration_ordinal_limitPoint_of_between` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.operationClosurePoints` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.operation_countable_closed_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.orderIsomorphism_continuous_of_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.orderIsomorphism_normal_of_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.orderType_adjoin_endpoint` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.ordinalClubFilter_mem_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.ordinalClub_iff_smallSubsetClub` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.ordinalComparisonSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.ordinalPoints_isClub` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.ordinalSubset_orderType_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.ordinal_mem_smallSubsets_self` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.positive_limit_of_cofinality_ne_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.projectedClosureOperation` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.projectedClosureOperation_isFunctionFrom` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.quotientSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.reflectionClubRefinement` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.reflectionClubRefinement_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.regularCardinalIndex` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.regularCardinalIndex_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.regularCardinalIndex_le_stationaryOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.regularCardinalIndex_lt` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.regularCardinalIndex_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.regularCardinalIndex_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.regularCardinalIndex_successor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.regularCardinalIndex_successor_lt` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.regularCardinalIndex_weaklyInaccessible` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.regularCardinalsBelow` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.regularCardinalsBelow_cofinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.regularCardinalsBelow_initialSegment` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.regularCardinalsBelow_successor_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.regularCardinalsBelow_successor_nonstationary` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.silverPowerClosureIndices` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.silverPowerClosureIndices_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.silverPowerClosureIndices_isClub` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.silverPowerCoordinates` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.silverProfile` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.silverProfileFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.silverProfileFamily_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.silverProfileFamily_eventuallyDifferent` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.silverProfileFamily_subset_product` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.silverProfileFibres` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.silverProfile_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.silverProfile_mem_product` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.silverProfile_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.silverProfiles_eventuallyDifferent` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.silverTruncation` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.silverTruncation_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.silverTruncation_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.silver_family_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.silver_local_gimel_of_countable_sch` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.silver_power_le_successor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.silver_smaller_powers_of_smaller_sch` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.silver_stationary_partial_family_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.silver_successor_family_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.singularStrongLimitsBelow` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.singularStrongLimitsBelow_eq_tail` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.singular_normal_cardinal_sequence_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.singular_strongLimit_of_localGCH` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsetClosurePoints` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsetClosurePoints_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsetClosurePoints_isClub` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsetClosurePoints_projection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsetClubFilter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsetClubFilter_isFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsetClubFilter_le_normal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsetClubFilter_normal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsetClubFilter_positive_iff_stationary` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsetClubFilter_trace_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsetClub_transport_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsetCone` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsetDiagonal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsetDiagonal_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsetFamilyImage` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsetFamilyImage_inverse` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsetLift` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsetLift_isClub` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsetMap_isBijection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsetProjection` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsetProjection_containsClub` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsetStationary_transport_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubset_atMostCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubset_familyInter_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubset_familyInter_isClub` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubset_fodor_fibre` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubset_image_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubset_inter_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubset_mem_larger` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubset_normal_iff_pressingDown` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubset_singletonCone_isClub` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsets_chain_range_small` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsets_finiteSubsets_small` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsets_finite_family_small` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsets_image_small` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsets_nonstationary_iff_avoidingClub` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter08.smallSubsets_sequenceUnion_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsets_smallUnion_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.smallSubsets_whole_isClub` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.solovay_stationary_partition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryBelow_congr_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryBelow_iff_club` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryBelow_lower_cofinality_piece` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryBelow_no_descending` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryBelow_strictOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryBelow_trace` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryCardinalOrder` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryCardinalOrder_aleph_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryCardinalOrder_aleph_two` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryCardinalOrder_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryCardinalOrder_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryCardinalOrder_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryCardinalOrder_regular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryClassBelow_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryClassBelow_strictOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryClassBelow_wellFounded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryClassHeight_eq_cardinalOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryClassRankMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryFiber` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryOrder_cardinalSuccessor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryOrder_eq_regularIndex_of_nonstationary_regulars` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryOrder_ge_self_iff_weaklyInaccessible` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryOrder_ge_successor_iff_weaklyMahlo` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryOrdinalOrder` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryOrdinalOrder_cofinality` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryOrdinalOrder_eq_zero_of_countable_cofinality` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryOrdinalOrder_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryOrdinalOrder_regular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryPartition_of_cofinal_fibres` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryPartition_of_highValues` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryPartition_of_label` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryPredecessors` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryQuotient` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryQuotientOrder` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryQuotientOrder_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryQuotientOrder_strictOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryQuotientOrder_wellFounded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryRank` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryRankMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryRankMap_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryRank_antitone` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryRank_cofinality` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryRank_cofinality_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryRank_cofinality_omegaOne` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryRank_cofinality_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryRank_congr_mod_nonstationary` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryRank_eq_classRank` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryRank_eq_zero_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryRank_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryRank_lt_cardinalOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryRank_lt_regularIndex_of_nonstationary_regulars` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryRank_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryRank_strict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryRestrictionCodes` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryRestrictionCodes_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationarySubsets` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryTrace` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryTrace_agree_on_limitPoints` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryTrace_almost_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryTrace_binUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryTrace_cofinalityClass` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryTrace_congr_mod_nonstationary` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryTrace_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryTrace_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationaryTrace_trace_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationary_binUnion_iff_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationary_bounded_on_normal_cardinals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationary_bounded_restrictions_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationary_closedBlock_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationary_closedBlocks` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationary_complement_of_disjoint` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationary_constant_cofinality_of_regulars_nonstationary` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationary_costationary_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationary_iff_every_normal_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationary_iff_of_agree_on_club` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationary_iff_of_equivalent_mod_nonstationary` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationary_iff_some_normal_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationary_nonreflection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationary_omega_partition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationary_partition_of_cofinalityClass` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationary_partition_of_nonreflecting_regular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.stationary_partition_of_regressive_cofinality` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.strongLimit_of_cofinal_strongLimits` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.strongLimitsBelow` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.strongLimitsBelow_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.strongLimitsBelow_isClub` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.subsetImage_image_inverse` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.subsetImage_inverse_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.subset_directedHull` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.subset_finiteClosureHull` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.successorCoordinateBoundSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.theorem_8_12` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.theorem_8_13` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.theorem_8_20` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.theorem_8_22` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.theorem_8_24` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.theorem_8_27_i` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.theorem_8_27_ii` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.theorem_8_28` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.traceQuotientMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.traceQuotientMap_isFunction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.traceQuotientMap_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.traceQuotientValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.traceQuotientValue_class` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.transportFiniteOperation` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.transportFiniteOperation_closed_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.transportFiniteOperation_isFunctionFrom` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.ultrafilterFunctionLT_linear` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.ultrafilter_extending_clubs_and_stationary` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.uniform_cofinal_high_coordinate` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.value_projectedClosureOperation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.variable_normal_high_coordinate` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.weaklyInaccessiblesBelow` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.weaklyMahlo_iff_stationary_inaccessibles` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.AreAlmostDisjointFunctionsOn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.AsymmetricPartitionRelation` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.BinaryLexLT` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.EventuallyEqualOmega` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.HasCountableAntichainCover` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.HasDeltaRoot` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.HasLargeForwardPoint` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.HasRationalSequenceGap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.HasRationalSpecialization` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.HasRationalSupremum` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.HasTreeProperty` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter09.HasUltrafilterPartitionProperty` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsAlmostDisjointFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsAlmostDisjointFamilyOn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsAlmostDisjointFunctionFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsAntichainOn` | definition |  | None in body graph |
| `Jech.Chapter09.IsApexClique` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsAronszajnTreeOn` | inductive |  | None in body graph |
| `Jech.Chapter09.IsBranchOfLength` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsBranchOn` | definition |  | None in body graph |
| `Jech.Chapter09.IsChainOn` | definition |  | None in body graph |
| `Jech.Chapter09.IsColoring` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsCountableAntichainCover` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsDeltaSystem` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsDownwardClosedOn` | definition |  | None in body graph |
| `Jech.Chapter09.IsEndHomogeneousPairOn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsHomogeneousOn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsKurepaTraceFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsKurepaTreeOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter09.IsMonochromaticOn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsNormalTreeOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter09.IsOmegaChangeRepresentative` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsOrderSeparableOn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsOrdinalSequenceTree` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter09.IsRamseyCardinal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsRationalExtensionTree` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter09.IsRationalLevelAt` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter09.IsRationalSequenceUpper` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsRationalSupremumChoice` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsRationalTreeSequence` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter09.IsReflectionSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsSequenceHomogeneousOn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsSetTreeOn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsSpecialAronszajnTreeOn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsSuccessorCardinalScale` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter09.IsSuslinLineOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter09.IsSuslinTreeOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter09.IsTreeOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter09.IsUniformPairBlockFamily` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter09.IsWeaklyCompactCardinal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.OrdinalLexLT` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.OrdinalPartitionRelation` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.PartitionRelation` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.SequencePartitionRelation` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.SimultaneousPartitionRelation` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.TreeLexLT` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.TreeSequenceLT` | definition |  | None in body graph |
| `Jech.Chapter09.almostDisjointFamily_iff_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.almostDisjointFamily_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.almostDisjointFunctionFamily_graphs` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.almostDisjoint_binary_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.almostDisjoint_from_short_sequences` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.almostDisjoint_successor_set_family` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.antichainCoverLabel` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.antichainCoverLabel_ne_of_lt` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.antichainCoverLabel_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.antichainCover_of_rationalSpecialization` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.append_hasRationalSupremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.aronszajnChoice` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.aronszajnChoice_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.aronszajnLevel` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.aronszajnLevelRule` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.aronszajnLevel_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.aronszajnLevel_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.aronszajnLevel_rationalSupremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.aronszajnLevel_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.aronszajnLevel_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.aronszajnLevel_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.aronszajnRealMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.aronszajnRealMap_orderPreserving` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.aronszajnRealMap_root` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.aronszajnTree` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.aronszajnTreeFromChoice` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.aronszajnTreeFromChoice_extensionTree` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.aronszajnTreeFromChoice_height` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.aronszajnTreeFromChoice_isAronszajn` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.aronszajnTreeFromChoice_level` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.aronszajnTree_isAronszajn` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.aronszajnTree_node` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.binaryComplement` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.binaryComplement_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.binaryComplement_reverses` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.binaryLex_eventually_constant` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.binaryLex_linearOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.binaryLex_no_decreasing_regular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.binaryLex_no_increasing_regular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.binaryLex_no_successor_sequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.binaryPowerTower` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.binaryPowerTower_contains_base` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.binaryPowerTower_isCardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.binaryPowerTower_omega_beth` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.binaryPowerTower_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.binaryPowerTower_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.binaryPrefixFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.binaryPrefixFamily_almostDisjoint` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.binaryPrefixFamily_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.binaryShortSequences` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.binaryShortSequences_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.binaryShortSequences_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.branchFunction` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.branchFunction_eventuallyDifferent` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.branchFunction_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.branchFunction_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.branchLength` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.branchLength_eq_nodeHeights` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.branchLength_eq_of_full_size` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.branchLength_le_treeHeight` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.branchLength_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.branchNextColor` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.branchNode` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.branchNode_after` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.branchNode_height` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.branchNode_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.branch_at_height` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.branch_image_initial_trace` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.branch_orderTypeMap_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.branch_uncountable_iff_length_omegaOne` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.cardinalLE_binUnion_infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.cardinalLE_binaryShortSequences` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.cardinalLT_of_ordinal_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.cardinalLT_omega_iff_finiteSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.chainFunctionUnion_isFunction` | theorem |  | None in body graph |
| `Jech.Chapter09.chainFunctionUnion_restrict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.chain_cardinalLE_treeHeight` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.chain_extension` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.chain_inter_level_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.chain_nodeHeight_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.chain_same_height_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.chain_union` | theorem |  | None in body graph |
| `Jech.Chapter09.cofinal_chain_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.cofinal_chain_extends_full_branch` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringBranchClass` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringBranchClass_full` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringBranchClass_monochromatic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringBranchLabels` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringBranchLabels_endHomogeneous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringBranchLabels_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringBranchLabels_prefix` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringFibres` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringFibres_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringFibres_isPartition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringTreeCarrier` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringTreeCarrier_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringTreeCarrier_height` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringTreeCarrier_local_height` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringTreeCarrier_sequenceTree` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringTreeStep` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringTreeStep_color` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringTreeStep_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringTreeStop` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringTreeValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringTreeValue_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringTreeValue_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringTreeValue_prefix_color` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringTreeValue_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringTreeWalk` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringTreeWalk_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.coloringTreeWalk_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.configurationProfile` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.configurationProfileCarrier` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.configurationProfileRealizer` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.configurationProfileRealizer_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.configurationProfile_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.configurationProfile_function_fresh` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.configurationProfile_mem_carrier` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.configurationProfile_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.constant_maximal_apex_cliques_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.countable_levels_cardinalLE_omegaOne` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.countable_node_recursion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.countable_tree_level_injections` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.deltaRoot_empty_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.deltaRoot_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.deltaRoot_of_equal_initial_traces` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.deltaRoot_of_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.delta_family_of_small_ordinal_subsets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.diagonalExcluded` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.diagonalFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.diagonalFamilyValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.diagonalFamilyValue_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.diagonalFamilyValue_eventuallyDifferent` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.diagonalFamilyValue_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.diagonalFamilyValue_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.diagonalFamily_almostDisjoint` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.diagonalFamily_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.diagonalFamily_eventuallyDifferent` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.diagonalFamily_subset_functionSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.diagonalFunction` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.diagonalFunction_avoids` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.diagonalFunction_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.disjoint_nonempty_family_cardinalLE_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.downwardClosed_initialSegment` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.downwardClosed_nodeHeight` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.dushnik_miller_regular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.dushnik_miller_singular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.earlierAronszajnTree_append` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.earlierRationalTree` | definition |  | None in body graph |
| `Jech.Chapter09.earlierRationalTree_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.earlierRationalTree_extensionTree` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.earlierRationalTree_node` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.empty_hasRationalSupremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.empty_rationalSequenceGap_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.empty_rationalTreeSequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.equation_9_10` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.equation_9_11` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.erdosRado_iterated` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.erdosRado_lifting` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.erdosRado_pairs` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.eventuallyDifferent_small_agreement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.eventuallyDifferent_successor_family` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.eventuallyEqualOmega_iff_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.exercise_9_10` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.exercise_9_11` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.exercise_9_12` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.exercise_9_1_i` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.exercise_9_1_ii` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.exercise_9_2` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.exercise_9_3` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.exercise_9_4` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.exercise_9_5` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.exercise_9_6` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.exercise_9_7` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.exercise_9_8` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.exercise_9_9` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.finiteConfiguration_remove_adjoin` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.finiteProfileEndpoint` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.finiteProfileEndpoint_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.finiteSubsetSize` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.finiteSubsetSize_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.finiteSubsetSize_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.finiteSubsets_eq_union_subsetsOfSize` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.finiteSupportPrefix_hasSize` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.finiteSupportPrefix_mem_subsetsOfSize` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.finite_configuration_maximum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.finite_configuration_union_maximum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.finite_delta_subfamily` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.finite_orderType_eq_size` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.finite_predecessor_family_constant` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.firstDifference` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.firstDifferenceColoring` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.firstDifferenceColoring_isColoring` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.firstDifferenceColoring_no_infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.firstDifferenceColoring_no_triangle` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.firstDifference_agreement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.firstDifference_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.firstDifference_symm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.forwardOneNeighbours` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.forwardOneNeighbours_restrict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.forwardReservoirs` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.forwardReservoirs_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.forward_neighbourhood_dichotomy` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.full_cardinal_size_diff_small` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.full_cardinal_subset_above_label` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.full_size_escapes_small` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.functionAgreement` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.functionAgreement_comm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.functionAgreement_equinumerous_inter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.function_eq_restrict_of_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.generalized_delta_family` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.gluedPairBlocks` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.gluedPairBlocks_size` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.gluedPairBlocks_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.gluedPairBlocks_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.hasSize_diff_singleton` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.hasSize_image_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.hasSize_one_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.hasSize_singleton` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.hasSize_two_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.hasSize_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.hasSize_upair` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.hasSize_zero_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.homogeneous_congr_values` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.homogeneous_iff_monochromatic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.homogeneous_successor_of_loweredProfile` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.homogeneous_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.image_inter_of_injection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.increasingEnumeration` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.increasingEnumeration_infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.increasingEnumeration_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.increasingEnumeration_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.increasingSequences` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.increasingSequences_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.increasingSetStage` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.increasingSetStage_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.increasingSetStage_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.increasingSetStage_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.increasingSetStage_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.increasingSetStage_rule_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.increasingSetStage_seed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.increasingSetStage_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.increasingSetStage_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.increasingSetStage_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.increasing_sequence_chain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.infinite_apex_clique_omega_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.infinite_arity_coloring` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.infinite_cardinal_suborder_noMaximum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.infinite_diff_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.infinite_pigeonhole` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.initialSmallSubsets_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.injective_subfamily_pullback` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.isSetTree_graph_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.kurepaTree_of_traceFamily` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.kurepa_almostDisjoint_function_family` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.kurepa_stationary_almostDisjoint_family` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.kurepa_trace_family` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.largeForwardPoint` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.largeForwardPoint_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.largeTreeCones` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.largeTreeCones_chain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.largeTreeCones_height_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.largeTreeCones_meets_level` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.large_forward_point_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.lemma_9_21` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.lemma_9_23` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.lemma_9_25` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.lemma_9_26_i` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.lemma_9_26_ii` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.levelNodeTrace` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.lexOrientationColoring` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.lexOrientationColoring_isColoring` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.lexOrientationColoring_no_regular_homogeneous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.lexOrientationColoring_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.long_branches_eventually_separate` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.loweredProfileColoring` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.loweredProfileColoring_extension` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.loweredProfileColoring_isColoring` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.maximal_apex_clique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.maximal_monochromatic_pairs` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.mem_binaryShortSequences` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.mem_forwardOneNeighbours` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.mem_functionAgreement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.mem_gluedPairBlocks` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.mem_increasingSequences` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.mem_ordinalPrefixTree` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.mem_pairBlockEarlierUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.mem_pairLaterColors` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.mem_rationalLimitLevel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.mem_rationalSuccessorLevel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.mem_rationalTreeSequences` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.mem_realizedConfigurationProfiles` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.mem_reflectionSupports` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.mem_subsetsOfSize` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.mem_subsetsOfSize_two` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.mem_treeCone` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.mem_treeHeight_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.mem_treeLevel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.mem_uncountableTreeBranches` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.monochromatic_cardinal_suborder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.monochromatic_image_pullback` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.monochromatic_pairs_adjoin` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.monochromatic_pairs_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.monochromatic_pairs_singleton` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.monochromatic_pairs_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.naturalGapSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.naturalGapSequence_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.naturalGapSequence_step` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.negative_binary_partition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.negative_binary_successor_partition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.no_partition_of_source_injects_colors` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.no_simultaneous_ramsey_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.no_successor_disjoint_stationary_family` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.nodeHeight` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.nodeHeight_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.nodeHeight_lt` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.nodeHeight_mem_treeHeight` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.nodeHeight_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.nodeHeight_predecessor_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.normalTreeImage` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.normalTreeImage_height` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.normalTreeImage_isTree` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.normalTreeImage_level` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.normalTreeImage_nodeHeight` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.normalTreeImage_restrict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.normalTreeImage_sequences` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.normalTreeImage_subfunction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.normalTreeMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.normalTreeMap_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.normal_branch_antichain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.normal_suslin_of_antichains` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.not_partitionRelation_binary_functions` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.omegaAgreementBound` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.omegaAgreementBound_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.omegaChangeClass` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.omegaChangeClass_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.omegaChange_representatives` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.omegaDifferenceCount` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.omegaDifferenceCount_single_change` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.omegaDifferenceCount_size` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.omegaDisagreement` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.omegaNodeSequence_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.omegaNodeSequence_range_chain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.omegaOne_pair_partition_iff_above_continuum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.omegaParityColor` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.omegaParityColor_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.omegaParityColoring` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.omegaParityColoring_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.omegaParityColoring_two_colors` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.omega_not_ramseyCardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.omega_selfPowerBelow` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.orderAgreementColoring` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.orderAgreementColoring_isColoring` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.orderAgreementColoring_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.orderPreserving_append_top` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ordinalLex_linearOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ordinalPrefixTree` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ordinalPrefixTree_branch` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ordinalPrefixTree_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ordinalPrefixTree_height` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ordinalPrefixTree_isTree` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ordinalPrefixTree_level` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ordinalPrefixTree_nodeHeight` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ordinalPrefixTree_predecessor_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ordinalPrefixTree_restrict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ordinalSubset_orderIsomorphic_cardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ordinal_function_proper_subset_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.pairAvoidanceBlock` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.pairAvoidanceBlock_color_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.pairAvoidanceBlock_small` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.pairAvoidanceValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.pairAvoidanceValue_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.pairAvoidanceValue_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.pairBlockEarlierUnion` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.pairBlockEarlierUnion_small` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.pairBlockedHistory` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.pairDifference` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.pairDifference_upair` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.pairLaterColors` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.pairProfileColoring` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.pairProfileColoring_isColoring` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.pairProfileColoring_later_small` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.pairProfileColoring_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.pairProfile_agreement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.pair_partition_excludes_small_cover` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.partitionBlock` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.partitionBlock_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.partitionColoring` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.partitionColoring_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.partitionColoring_value_eq_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.partitionRelation_congr_source` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.partitionRelation_one_colors_lt_cofinality` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.partitionRelation_one_iff_cardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.partitionRelation_one_iff_fibre` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.partitionRelation_one_self_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.partitionRelation_target_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.partitionRelation_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.point_function_fibre_of_larger_source` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.point_function_full_fibre_of_lt_cofinality` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.prefixBranchFamily_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.prefixSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.prefixSet_branchLength` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.prefixSet_common_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.prefixSet_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.prefixSet_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.prefixSet_orderIsomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.prefixSet_subset_binaryShortSequences` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.pullbackConfigurationColoring` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.pullbackConfigurationColoring_isColoring` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ramsey` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ramsey_diagonal_sequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ramsey_diagonal_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ramsey_finite_colors` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ramsey_of_homogeneous_pairs` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ramsey_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ramsey_one_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ramsey_partition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ramsey_sparse_set` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ramsey_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ramsey_ultrafilter_iff_homogeneous_pairs` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ramsey_ultrafilter_iff_partition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ramsey_ultrafilter_partition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalLevel_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalLimitCandidates` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalLimitCandidates_hasRationalSupremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalLimitCandidates_nonempty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalLimitChoice_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalLimitLevel` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalLimitLevel_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalLimitRequests` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSequenceChoiceFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSequenceChoice_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSequenceChoice_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSequenceGap_iff_sup_lt` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSequenceGraphBound` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSequenceSup` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSequenceSup_append` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSequenceSup_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSequenceSup_isSupremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSequenceSup_le_upper` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSequenceSup_lt_of_gap` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSequenceSup_strict_extension` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSequenceSup_value_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSequenceSup_zero_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSequenceTree_branches_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSequenceUpper_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSpecialization_iff_antichainCover` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSpecialization_of_antichainCover` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSpecializingValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSpecializingValue_orderPreserving` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSuccessorLevel` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSuccessorLevel_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSupremumChoice_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSupremumValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalSupremumValue_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalTreeSequence_append_below` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalTreeSequence_append_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalTreeSequence_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalTreeSequences` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalTreeSequences_prefix` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rationalTreeSequences_subset_graphBound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rational_append_above_below` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rational_limit_exact_supremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rational_limit_extension` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.rational_limit_rational_supremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.realizedConfigurationProfiles` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.realizedConfigurationProfiles_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.reflectedEndpointSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.reflectedEndpointSequence_isInjection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.reflectedEndpointValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.reflectedEndpointValue_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.reflectedEndpointValue_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.reflectedEndpointValue_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.reflectedEndpoint_extension` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.reflectedLowerColoring` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.reflectedLowerColoring_isColoring` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.reflected_configuration_reduction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.reflectionStep` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.reflectionStep_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.reflectionStep_inflationary` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.reflectionStep_reflects` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.reflectionStep_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.reflectionSupports` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.reflectionSupports_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.reflectionWitnesses` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.reflectionWitnesses_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.reflection_partition_lift` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.reflection_set_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.regular_block_zero_of_no_omega` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.regular_function_full_fibre` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.regular_imageUnion_small` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.regular_pair_coloring_dichotomy` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.regular_partition_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.regular_small_agreement_iff_eventuallyDifferent` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.regular_small_forward_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.regular_small_image_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.restrict_treeSequenceLT_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.retainedPairBlock` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.retainedPairBlock_size` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.sameFibreColoring` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.sameFibreColoring_homogeneous_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.sameFibreColoring_isColoring` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.sameFibreColoring_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.selfPowerBelow_eq_implies_regular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.separatedCofinalIndices` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.separatedCofinalIndices_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.separatedCofinalIndices_values` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.sequenceAppend_restrict_domain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.sequencePartitionRelation_omega_false` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.sequenceUnion_domain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.sequence_extension_eq_append` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.setInitialTraces` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.singletonColoring` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.singletonColoring_isColoring` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.singletonColoring_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.singular_pairAvoidanceBlock_small` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.singular_pair_gluing` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.singular_successor_cardinal_scale` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.singular_uniform_pair_blocks` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.sizeMembershipColoring` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.sizeMembershipColoring_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.sizeMembershipColoring_no_simultaneous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.sizeMembershipColoring_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.sizeMembershipColoring_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.smallSetClosureClub` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.smallSetClosureClub_earlier` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.smallSetClosureClub_isClub` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.smallSubsets_cardinalLE_of_selfPowerBelow` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.small_height_small_levels_small` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.small_levels_tree_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.small_subset_increasing_union_stage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.spacedSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.spacedSequenceChange` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.spacedSequenceChange_eventuallyEqual` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.spacedSequenceChange_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.spacedSequenceChange_ne` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.spacedSequenceChange_other` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.spacedSequenceChange_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.spacedSequence_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.spacedSequence_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.specialAronszajnChoice` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.specialAronszajnChoice_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.specialAronszajnMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.specialAronszajnMap_orderPreserving` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.specialAronszajnTree` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.specialAronszajnTree_isSpecial` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.specialAronszajnTree_rationalSupremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.special_aronszajn_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.stationaryConstantValue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.stationaryConstantValue_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.stationary_almostDisjoint_of_function_family` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.stationary_delta_thinning` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.stationary_fiber_small_range` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.strongLimit_functionSet_small` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.subsetFamily_image_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.subsetTraceFunction` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.subsetTraceFunction_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.subsetTraceFunction_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.subsetTraceFunction_restrict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.subsetTraceFunctions` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.subsetTraceFunctions_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.subsetTraceFunctions_restrictions` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.subsetTraceFunctions_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.subset_equinumerous_of_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.subsetsOfSize` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.subsetsOfSize_cardinalLE_infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.subsetsOfSize_eq_cardinalSubsets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.subsetsOfSize_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.subsetsOfSize_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.subsetsOfSize_nonempty_of_infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.subsetsOfSize_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.subsetsOfSize_small_below_strongLimit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.subsetsOfSize_subset_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.subsetsOfSize_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.successorCardinalSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.successorCardinalSequence_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.successor_function_large_fiber` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.successor_injection_family` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.successor_subset_maximum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.successor_subset_minimum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.theorem_9_16` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.theorem_9_18` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.theorem_9_19` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.theorem_9_6` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.theorem_9_7` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeAncestor` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeAncestor_below` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeAncestor_coherence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeAncestor_self` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeAncestor_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeAncestor_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeCone` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeCone_decomposition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeHeight` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeHeight_eq_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeHeight_eq_wellFoundedHeight` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeHeight_first_empty_level` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeHeight_le_of_empty_level` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeHeight_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeImmediateSuccessor_greatest_predecessor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeImmediateSuccessors` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeInitialLevels` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeInitialLevels_small` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeLevel` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeLevel_antichain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeLevel_nonempty_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeLexCode` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeLexCode_coherent` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeLexCode_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeLexCode_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeLexCode_nonzero_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeLexCode_self` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeLexCode_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeLex_extends` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeLex_incomparable_cones` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeLex_linearOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treePredecessor_initialSegment` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeProperty_finite_partition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeProperty_locally_small_pair_coloring` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeProperty_pair_partition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeProperty_partition_successor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeRank_eq_wellFoundedRank` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeSequenceCode` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeSequenceCode_dom` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeSequenceCode_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeSequenceCode_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeSequenceCode_order_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeSequenceCode_restrict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeSequenceCode_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.treeSequence_strictOrder` | theorem |  | None in body graph |
| `Jech.Chapter09.treeSuccessorsIn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.tree_cardinalLE_of_levels` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.tree_cardinality_eq_height` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.tree_code_bounded_heights` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.tree_eq_root_cones` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.tree_eq_union_levels` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.tree_height_eq_of_size_and_small_levels` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.tree_height_omega_infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.tree_history_height_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.tree_history_height_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.tree_immediate_successor_outside_chain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.tree_infinite_root_cone` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.tree_infinite_successor_cone` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.tree_isomorphism_height` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.tree_isomorphism_nodeHeight` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.tree_isomorphism_target` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.tree_predecessor_at_height` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.tree_predecessor_comparison` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ultrafilter_finite_fibre` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.ultrafilter_partition_implies_ramsey` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.uncountableTreeBranches` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.uncountable_cardinal_small_binUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.uncountable_has_omegaOne_subfamily` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.uniform_small_set_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.value_firstDifferenceColoring` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.weaklyCompact_iff_inaccessible_treeProperty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.wellOrder_cardinal_embedding` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.HasFineMeasurePressingDown` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.HasNonprincipalCountablyCompleteUltrafilter` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsAtomlessMeasure` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter10.IsCardinalMeasure` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter10.IsDisjointSetFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsFineMeasure` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter10.IsKappaAdditiveMeasure` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter10.IsLeastCountablyCompleteUltrafilterCardinal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsLeastNontrivialMeasureCardinal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsLeastSigmaSaturatedIdealCardinal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsMeasurableCardinal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsMeasureAtom` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsNontrivialMeasure` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter10.IsNormalFineMeasure` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter10.IsNormalMeasure` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter10.IsRationallySeparated` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsRealValuedMeasurableCardinal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsRegressiveColoring` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsSigmaSaturatedSetIdealOn` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter10.IsTranslationInvariantOnUnit` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsTwoValuedMeasure` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter10.IsUlamMatrix` | inductive | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter10.IsVitaliRepresentative` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.MeasureClassLT` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.MeasureDominatesConstants` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.MeasureFunctionEq` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.MeasureFunctionLT` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.atomFullMeasureFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.atomFullMeasureFamily_countablyComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.atomFullMeasureFamily_eq_pushforward` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.atomFullMeasureFamily_nonprincipal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.atomFullMeasureFamily_ultrafilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.atomlessMeasure_iff_positive_splits` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.cardinalMeasure_constant_or_unbounded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.cardinalSmall_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.clippedVitaliFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.clippedVitaliFamily_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.clippedVitaliFamily_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.cofinalSequenceColumn` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.cofinalSequenceColumn_regressive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.completeUltrafilter_small_fibre` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.completeUltrafilter_small_union_member` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.corollary_10_15` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.corollary_10_7` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.countableSetFamilySequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.countableSetFamilySequence_disjoint` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.countableSetFamilySequence_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.countableSetFamilySequence_measurable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.countableSetFamilySequence_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.countablyCompleteFilter_pushforward` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.countablyCompleteUltrafilter_union_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.deleted_point_adjoin_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.diagonal_dominates_constants` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.dominating_pushforward_cardinalMeasure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.dyadicRadius_mem_shiftParameters` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.dyadicShift_injection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.dyadicTranslateFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.dyadicTranslateFamily_bounded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.dyadicTranslateFamily_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.dyadicTranslateFamily_disjoint` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.dyadicTranslateFamily_infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.dyadicTranslate_injection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennCountableSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennCountableSequence_at_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennCountableSequence_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennCountableSequence_off_range` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennFiniteSum` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennFiniteSum_adjoin` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennFiniteSum_congr` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennFiniteSum_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennFiniteSum_eq_list` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennFiniteSum_injective_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennFiniteSum_inter_of_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennFiniteSum_lower_constant` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennFiniteSum_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennFiniteSum_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennFiniteSum_natural` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennFiniteSum_pointwise_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennFiniteSum_singleton` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennFiniteSum_subset_indexedSum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennFiniteSum_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennIndexedSum` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennIndexedSum_bijection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennIndexedSum_congr` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennIndexedSum_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennIndexedSum_eq_countableSequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennIndexedSum_eq_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennIndexedSum_eq_series` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennIndexedSum_eq_zero_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennIndexedSum_injection_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennIndexedSum_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennIndexedSum_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennIndexedSum_pointwise_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennIndexedSum_restrict_of_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennIndexedSum_subset_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennIndexedSum_support` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennIndexedSum_support_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennIndexedSum_support_countable_of_ne_top` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennIndexedSum_term_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennIndexedSum_threshold_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ennIndexedSum_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.exercise_10_1` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.exercise_10_4` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.exercise_10_5` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.exercise_10_6` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.exercise_10_7` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.exists_least_unbounded_measure_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.exists_nonmeasurable_unit_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.exists_ulamMatrix` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.exists_vitaliRepresentative` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.fineMeasure_normal_iff_pressingDown` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.finite_ennSum_partial_real` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.finite_ennSum_term_real` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.finite_enumeration_length_of_size` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.finite_totalMeasure_value_real` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.firstDyadic_double` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.fullMeasureFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.fullMeasureFamily_eq_dual` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.fullMeasureFamily_ultrafilterMeasure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.halfUnitInterval` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.halfUnit_translate_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.idealPositive_dual_iff_large` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.idealRestriction` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.idealRestriction_countablyComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.idealRestriction_isIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.idealRestriction_kappaComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.idealRestriction_sigmaSaturated` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.injection_preimage_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.injective_pushforward_nonprincipal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.invariant_half_separated_null` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.invariant_separated_null` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.kappaAdditive_iff_nullIdeal_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.kappaCompleteFilter_pushforward` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.kappaCompleteNullIdeal_family_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.large_constant_fibre_not_dominating` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.large_fibre_of_regressive_pullback` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.lebesgueMeasure_translate` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.lebesgueOuter_translate` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.lemma_10_12` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.lemma_10_13` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.lemma_10_13_ideal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.lemma_10_14` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.lemma_10_18` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.lemma_10_19` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.lemma_10_2` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.lemma_10_21` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.lemma_10_4` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.lemma_10_5_i` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.lemma_10_5_ii` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.lemma_10_6` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measurable_disjoint_threshold_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measurable_ramsey` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measurable_stationary_inaccessibles` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureAboveSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureAtom_nullIdeal_countablyComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureAtom_nullIdeal_prime` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureAtom_nullUltrafilter_nonprincipal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureClassLT_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureClassLT_linear` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureClassLT_wellFounded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureEqSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureFamilyValues` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureFamilyValues_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureFamilyValues_sum_range` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureFamilyValues_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureFunctionClass` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureFunctionClass_eq_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureFunctionEq_refl` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureFunctionEq_symm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureFunctionEq_trans` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureFunctionEquivalence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureFunctionEquivalence_isEquivalence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureFunctionLT_congr` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureFunctionLT_irrefl` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureFunctionLT_no_descending` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureFunctionLT_trans` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureFunctionLT_wellFounded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureFunctionQuotient` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureFunctionQuotient_setWellOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureFunctionQuotient_wellOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureFunction_trichotomy` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureLTSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureNormalization` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureNormalization_null_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureNormalization_probability` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureNullIdeal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measurePairSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measurePairSequence_disjoint` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measurePairSequence_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measurePairSequence_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measurePairSequence_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measurePushforward` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measurePushforward_eq_pushforwardMeasure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measurePushforward_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measurePushforward_isMeasure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measurePushforward_nontrivial_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measurePushforward_probability` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measurePushforward_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measurePushforward_whole` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureRestriction` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureRestriction_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureRestriction_isMeasure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureRestriction_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureRestriction_whole` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureScale` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureScale_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureScale_isMeasure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureScale_null_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measureScale_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measure_binary_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measure_countable_family_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measure_countable_measurable_family_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measure_finite_family_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measure_monotone` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measure_nonatom_positive_split` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measuredTreeCones` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measuredTreeCones_chain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measuredTreeCones_full_branch` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measuredTreeCones_height_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.measuredTreeCones_meets_level` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.mem_atomFullMeasureFamily` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.mem_fullMeasureFamily` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.mem_idealRestriction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.mem_measureFunctionQuotient` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.mem_measureNullIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.mem_nonzeroIndices` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.mem_pushforwardIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.mem_rationalShiftParameters` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.mem_realTranslate` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.mem_ulamEntry` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.mem_ulamPositiveRows` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.no_nontrivial_measure_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.no_translationInvariant_unit_measure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.no_translationInvariant_unit_probability` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.nontrivialMeasure_iff_source_axioms` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.nonzeroIndices` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.normalMeasure_arity_successor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.normalMeasure_diagonal_homogeneous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.normalMeasure_fixedCofinality_null` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.normalMeasure_fixed_arity` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.normalMeasure_iff_diagonal_least` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.normalMeasure_iff_regressive_fibres` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.normalMeasure_inaccessibles_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.normalMeasure_of_minimal_dominating` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.normalMeasure_of_regressive_fibres` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.normalMeasure_pushforward_fine` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.normalMeasure_regressive_arity` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.normalMeasure_regressive_successor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.normalMeasure_regulars_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.normalMeasure_singulars_null` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.normalizedMeasurePushforward` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.normalizedMeasurePushforward_nontrivial_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.normalizedMeasurePushforward_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.normalizedRestriction` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.normalizedRestriction_nontrivial` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.normalizedRestriction_null_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.normalizedRestriction_probability` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.normalizedRestriction_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.not_kappaCompleteIdeal_small_map` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.not_kappaCompleteIdeal_small_partition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.not_kappaComplete_smaller_sigmaSaturatedIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.not_kappaComplete_smaller_ultrafilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.not_kappaComplete_ultrafilter_small_map` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.not_kappaComplete_ultrafilter_small_partition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.nullIdeal_complete_family_add_of_countable_support` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ordinalSmallSubsetMap` | definition |  | None in body graph |
| `Jech.Chapter10.ordinalSmallSubsetMap_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ordinal_successor_subset_minimum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.preimage_familyInter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.preimage_sequenceUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.probability_disjoint_positive_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.probability_disjoint_threshold_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.probability_finite_family_sum_le_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.probability_full_iff_complement_null` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.probability_function_real` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.probability_same_mass_iff_null_remainder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.probability_value_bounds` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.probability_value_real` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.pushforwardIdeal` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.pushforwardIdeal_countablyComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.pushforwardIdeal_isIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.pushforwardIdeal_kappaComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.pushforwardIdeal_sigmaSaturated` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.pushforwardMeasurableSets_power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.pushforward_identity_filter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.rationalRealImage_neg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.rationalRealImage_sub` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.rationalShiftParameters` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.rationalShiftParameters_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.rational_difference_symm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.rational_translates_disjoint` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.realScaledSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.realScaledSequence_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.realScaledSequence_partial` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.realScaledSequence_sum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.realScaledSequence_sum_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.realScaledSequence_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.realSub_add_both` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.realSub_add_right_cancel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.realTranslate` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.realTranslate_diff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.realTranslate_halfOpen` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.realTranslate_inter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.realTranslate_inverse` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.realTranslate_inverse_reverse` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.realTranslate_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.regressiveMeasurePullback` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.regressiveMeasurePullback_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.regressiveMeasurePullback_lt` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.regressive_configuration_iff_minimum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.singularCardinalsBelow` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.smallSubsetPositive_iff_large` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.small_family_cardinal_enumeration` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.small_family_disjointifying_map` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.theorem_10_20` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.theorem_10_20_pushforward` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.theorem_10_22` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.total_measure_isOuterMeasure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.translatedIntervalCode` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.translatedIntervalCode_cost` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.translatedIntervalCode_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.translatedIntervalCode_set` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.translatedLebesgueCover` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.translatedLebesgueCover_cost` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.translatedLebesgueCover_covers` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.translatedLebesgueCover_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.twoValuedMeasure_exists_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.twoValuedMeasure_of_atom` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ulamEntry` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ulamMatrix` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ulamMatrix_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ulamMatrix_isUlamMatrix` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ulamMatrix_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ulamPositiveRows` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ulam_covering_functions` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ultrafilterMeasure` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ultrafilterMeasure_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ultrafilterMeasure_probability` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ultrafilterMeasure_twoValued` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.ultrafilterMeasure_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.unboundedMeasureClasses` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.unboundedMeasureFunctions` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.unitInterval_lebesgue_measure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.unit_difference_bounds` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.upperHalf_translate_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.vitaliBoundingInterval` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.vitaliBoundingInterval_measure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.vitaliShift_injection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.vitaliTranslateFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.vitaliTranslateFamily_bounded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.vitaliTranslateFamily_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.vitaliTranslateFamily_covers` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.vitaliTranslateFamily_disjoint` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.vitaliTranslateFamily_infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.vitali_no_invariant_probability` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.HasDisjointSuslinSiblings` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.IsAnalytic` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.IsBorelImage` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.IsBorelProjection` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.IsBorelRankSchedule` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.IsBorelSeparated` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.IsClosedProjection` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.IsNormalizedSuslinScheme` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.IsProjective` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.IsUniversalBorelSigma` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.IsUniversalProjectiveSigma` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.analyticSets` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.analytic_borelImage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.analytic_borelProjection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.analytic_continuous_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.analytic_continuous_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.analytic_continuous_subspace_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.analytic_countable_image_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.analytic_countable_intersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.analytic_countable_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.analytic_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.analytic_iff_closedProjection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.analytic_iff_normalized_closed_scheme` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.analytic_intersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.analytic_nonempty_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.analytic_normalized_closed_scheme` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.analytic_of_baire_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.analytic_product` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.analytic_projection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.analytic_sequence_term_separator` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.analytic_subset_projectiveSigma` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.analytic_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireClosureScheme` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireClosureScheme_branch_singleton` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireClosureScheme_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireClosureScheme_normalized` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireClosureScheme_suslin_range` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireCodeRows` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireCodeRows_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireCylinder_children_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireCylinder_image_children_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireImageScheme` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireImageScheme_branch_singleton` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireImageScheme_children` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireImageScheme_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireImageScheme_normalized` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireImageScheme_suslin_range` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireInterleave_product_homeomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.bairePairRowMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.bairePairRowMap_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.bairePairRowMap_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.bairePrefix_length_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireRow` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireRowMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireRowMap_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireRow_code` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireRow_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireRows` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireRows_code` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireRows_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireRows_surjective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireSquareTopology_eq_productTopology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireUnionCode` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireUnionCode_firstRow` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireUnionCode_index` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireUnionCode_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireUnionIndex` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireUnionIndexCell` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireUnionIndexCell_open` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireUnionIndex_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireUnionRows` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baireUnionRows_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baire_coordinate_open` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baire_function_range_nonempty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.baire_open_basis_sequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelFinitePart` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelFinitePart_mem_pi` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelFiniteParts` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelFiniteParts_cover` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelFiniteParts_rank` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelImage_analytic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelPi` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelPiUnion` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelPiUnion_eq_borel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelPi_borel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelPi_complement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelPi_countable_intersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelPi_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelPi_finite_intersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelPi_finite_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelPi_homeomorphism_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelPi_intersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelPi_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelPi_not_sigma` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelPi_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelPi_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelPi_subset_sigma` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelPi_subspace_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelPi_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelProjection_analytic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSeparated_countable_unions` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSeparatorRow` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSeparatorRow_borel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSigma` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSigmaUnion` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSigmaUnion_complement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSigmaUnion_countable_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSigmaUnion_eq_borel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSigmaUnion_eq_piUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSigmaUnion_isSigmaAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSigmaUnion_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSigma_borel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSigma_countable_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSigma_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSigma_finite_intersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSigma_finite_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSigma_homeomorphism_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSigma_intersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSigma_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSigma_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSigma_strict_successor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSigma_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSigma_subset_pi` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSigma_subspace_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSigma_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borelSigma_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borel_analytic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borel_closedProjection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borel_iff_analytic_complement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borel_iff_countable_sigma_rank` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borel_levels_analytic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borel_strict_homeomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borel_strict_of_subspace` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borel_strict_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.borel_subset_projectiveDelta_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.cantor_borel_strict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.closedProjectionIntersection` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.closedProjectionIntersection_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.closedProjectionIntersection_projection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.closedProjectionUnion` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.closedProjectionUnion_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.closedProjectionUnion_projection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.closedProjection_analytic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.closedProjection_continuous_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.closedProjection_countable_intersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.closedProjection_countable_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.closed_analytic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.closed_mem_borelPi` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.complementFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.complementFamily_involutive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.complementFamily_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.complement_countableIntersections` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.complement_countableUnions` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.complement_lowerBorelPi` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.constantBorelRanks` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.constantBorelRanks_schedule` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.continuous_borelPi_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.continuous_borelSigma_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.continuous_disjoint_ranges_separated` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.continuous_fSigma_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.continuous_gDelta_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.continuous_graph_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.continuous_identityMap` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.continuous_inverseGraph_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.continuous_product_of_coordinates` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.continuous_projectiveDelta_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.continuous_projectivePi_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.continuous_projectiveSigma_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.continuous_restrict_domain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.coordinateProductMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.coordinateProductMap_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.coordinateProductMap_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.corollary_11_3` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.corollary_11_9` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.countableChoice_select_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.countableIntersection_complement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.countableIntersections` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.countableIntersections_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.countableLimit_borelRankSchedule` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.countableOrdinals_isLimit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.countableUnion_complement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.countableUnions` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.countableUnions_countable_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.countableUnions_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.countable_ordinal_sequence_bound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.countable_polish_subsets_borel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.countable_t1_isFSigma` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.cylinderImage_in_neighborhood` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.denseMetricBasis` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.denseMetricBasis_atMostCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.denseMetricBasis_isBasis` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.diagonalMap` | definition |  | None in body graph |
| `Jech.Chapter11.diagonalMap_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.diagonalMap_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.diagonalSection` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.diagonalSection_eq_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.disjointSuslin_level_formula` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.disjointSuslin_same_level` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.disjoint_open_borelSeparated` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.disjointifySequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.disjointifySequence_borel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.disjointifySequence_disjoint` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.empty_borelSeparated` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.exercise_11_1` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.exercise_11_2` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.exercise_11_3` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.exists_analytic_nonanalytic_complement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.finitePrefixLimit` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.finitePrefixLimit_baire` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.finitePrefixLimit_prefix` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.finiteSequencePrefixes` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.finiteSequencePrefixes_eq_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.finiteSequencePrefixes_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.finiteSequence_append_natural` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.finiteSequence_split_last` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.firstProjection` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.firstProjectionSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.firstProjectionSet_coordinatePreimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.firstProjectionSet_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.firstProjectionSet_eq_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.firstProjectionSet_inverseGraph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.firstProjectionSet_product` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.firstProjectionSet_sequenceUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.firstProjectionSet_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.firstProjection_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.firstProjection_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.firstProjection_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.horizontalSection` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.horizontalSection_borel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.horizontalSection_borelPi` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.horizontalSection_borelSigma` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.horizontalSection_eq_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.horizontalSection_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.increasingCofinal_borelRankSchedule` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.injection_preimage_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.inseparable_baire_branches` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.inseparable_child_pair` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.inverse_relation_eq_swap_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.kpair_mem_bairePairRow_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.kpair_mem_closedProjectionIntersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.kpair_mem_closedProjectionUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.kpair_mem_parameterRow_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.kpair_mem_suslinTestSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.kpair_mem_suslinWitnessRelation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.kpair_mem_universalOpenSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.kpair_mem_universalRowUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.kpair_mem_universalSuccessorSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.lemma_11_1` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.lemma_11_11` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.lemma_11_1_iff_nonempty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.lemma_11_2` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.lemma_11_6` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.lemma_11_7` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.lemma_11_8` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.lowerBorelPi` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.lowerBorelPi_intersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.lowerBorelPi_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.lowerBorelSigma` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_analyticSets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_baireUnionIndexCell` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_borelFinitePart` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_borelPiUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_borelSigmaUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_complementFamily` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_countableIntersections` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_countableIntersections_opens_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_countableUnions` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_countableUnions_closedSets_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_diagonalSection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_finitePrefixLimit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_finiteSequencePrefixes` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_firstProjectionSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_horizontalSection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_lowerBorelPi` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_lowerBorelSigma` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_otherSequenceTerms_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_positivePredecessors` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_productTopology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_projectionFamily` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_projectiveDelta` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_projectiveDelta_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_projectivePi` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_projectivePi_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_projectiveSets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_projectiveUniversalStep` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_suslinBranchIntersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_suslinLevelUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_suslinNormalize_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.mem_suslinOperation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.metricDistance_pullback` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.metric_open_isFSigma` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.naturalPrefixStage_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.one_mem_countableOrdinals` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.openSetCode` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.openSetCode_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.openSetCode_section` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.open_analytic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.open_mem_borelSigma` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.otherSequenceTerms` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.otherSequenceTerms_analytic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.parameterRowMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.parameterRowMap_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.parameterRowMap_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.polish_borelSigma_strict_successor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.polish_borel_strict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.polish_closed_isGDelta` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.polish_closed_subspace` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.polish_complete_metric` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.polish_hausdorff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.polish_open_isFSigma` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.polish_product` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.polish_secondCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.polish_separable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.polish_t1` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.polish_uncountable_cantor_copy` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.positiveCofinalRanks` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.positiveCofinalRanks_increasing` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.positiveCofinalRanks_nonzero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.positivePredecessors` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.productMetric_topology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.productSwapMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.productSwapMap_bijective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.productSwapMap_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.productSwapMap_homeomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.productSwapMap_inverse` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.productTopology` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.productTopology_isTopology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.product_rectangle_open` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.product_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectionFamily` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectionFamily_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveDelta` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveDelta_one_eq_borel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveDelta_one_iff_borel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveDelta_one_isSigmaAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveDelta_subsets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectivePi` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectivePi_complement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectivePi_countable_intersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectivePi_countable_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectivePi_finite_operations` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectivePi_homeomorphism_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectivePi_horizontalSection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectivePi_intersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectivePi_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectivePi_subset_nextDelta` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectivePi_subset_nextPi` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectivePi_subset_nextSigma` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectivePi_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveSets` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveSets_eq_sigmaUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveSigma` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveSigma_complement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveSigma_countable_intersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveSigma_countable_operations` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveSigma_countable_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveSigma_finite_operations` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveSigma_homeomorphism_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveSigma_horizontalSection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveSigma_intersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveSigma_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveSigma_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveSigma_subset_nextDelta` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveSigma_subset_nextPi` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveSigma_subset_nextSigma` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveSigma_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveSigma_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveSigma_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveUniversalStep` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveUniversalStep_analytic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveUniversalStep_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveUniversalStep_section` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveUniversalStep_sigma` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveUniversalStep_successor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveWitnessMap` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveWitnessMap_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projectiveWitnessMap_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.projective_strict_chains_baire` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.pullbackMetric` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.pullbackMetric_ball` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.pullbackMetric_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.pullbackMetric_isMetric` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.pullbackMetric_topology` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.ran_compose_eq_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.ran_restrict_eq_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.restrict_functionFrom` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.secondProjection` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.secondProjection_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.secondProjection_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.secondProjection_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.sectionEmbedding` | definition |  | None in body graph |
| `Jech.Chapter11.sectionEmbedding_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.sectionEmbedding_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.separable_metric_secondCountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.separationNextLeft` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.separationNextPair` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.separationNextPair_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.separationNextRight` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.separationStage` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.separationStage_extends` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.separationStage_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.separationStage_succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.separationStage_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.subset_countableIntersections` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.subset_countableUnions` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.subspaceInclusionMap` | definition |  | None in body graph |
| `Jech.Chapter11.subspaceInclusionMap_continuous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.subspaceInclusionMap_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.subspaceInclusionMap_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.subspace_complement_trace` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinBranchIntersection` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinBranchIntersection_normalize` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinIntersectionScheme` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinIntersectionScheme_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinIntersectionScheme_operation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinIntersectionScheme_prefix` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinLevelRectangle` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinLevelUnion` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinLevelUnion_borel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinNormalize` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinNormalize_borel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinNormalize_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinNormalize_isNormalized` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinOperation` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinOperation_empty_scheme` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinOperation_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinOperation_normalize` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinOperation_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinTestSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinTestSet_analytic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinTestSet_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinTestSet_eq_level_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinUnionScheme` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinUnionScheme_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinUnionScheme_operation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinWitnessRelation` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinWitnessRelation_analytic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinWitnessRelation_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslinWitnessRelation_projection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslin_analytic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslin_borel_analytic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.suslin_closed_analytic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.theorem_11_10` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.twoSetSequence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.twoSetSequence_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.twoSetSequence_range` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.twoSetSequence_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.universalBorelSigma_diagonal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.universalBorelSigma_limit_construction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.universalBorelSigma_one` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.universalBorelSigma_successor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.universalOpenSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.universalOpenSet_open` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.universalProjectiveSigma_diagonal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.universalRowUnion` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.universalRowUnion_isUniversal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.universalRowUnion_sigma` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.universalSuccessorSet` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.value_baireClosureScheme` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.value_baireImageScheme` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.value_bairePairRowMap` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.value_baireRowMap` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.value_borelFiniteParts` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.value_coordinateProductMap` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.value_disjointifySequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.value_parameterRowMap` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.value_productSwapMap` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.value_projectiveWitnessMap` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.value_suslinNormalize` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.value_suslinUnionScheme` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Foundations.FiniteFragment` | inductive |  | None in body graph |
| `Jech.Foundations.PartialReplacement` | definition |  | None in body graph |
| `Jech.Foundations.SingleValued` | definition |  | None in body graph |
| `Jech.Foundations.choice_function_graph_exists` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.class_function_restriction_exists` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Foundations.conLecheFiniteFragment` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Foundations.conLecheFragment_finiteSet_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Foundations.conLecheFragment_hasBijection_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Foundations.conLecheFragment_inductive_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Foundations.conLecheFragment_infiniteSet_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Foundations.conLecheFragment_limit_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Foundations.conLecheFragment_numeral` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Foundations.conLecheFragment_omegaClass_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Foundations.conLecheFragment_ordinal_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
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
| `Jech.Chapter02.InitialSegmentIsomorphic.trans` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsFiniteOrdinal.ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsIndecomposableOrdinal.omegaPower` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsIndecomposableOrdinal.positive_omegaPower` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsLimitOrdinal.succ_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsLinearOrderOn.maximal_iff_greatest` | theorem |  | None in body graph |
| `Jech.Chapter02.IsLinearOrderOn.minimal_iff_least` | theorem |  | None in body graph |
| `Jech.Chapter02.IsLinearOrderOn.mono` | theorem |  | None in body graph |
| `Jech.Chapter02.IsNondecreasingOrdinalSequence.ordinal_sup` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsNormalOrdinalFunction.arbitrarily_large_fixed_points` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsNormalOrdinalFunction.comp` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsNormalOrdinalFunction.extensive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsNormalOrdinalFunction.iteration_sup_fixed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsNormalOrdinalFunction.iteration_sup_le_fixed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsNormalOrdinalFunction.map_limit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsNormalOrdinalFunction.map_ne_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsNormalOrdinalFunction.monotone` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsOrderIsomorphism.compose` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsOrderIsomorphism.inverse` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsOrderIsomorphism.linearOrder_target` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsOrderIsomorphism.orderPreserving` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsOrderIsomorphism.restrict_initialSegment` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsOrderIsomorphism.wellOrder_target` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsOrdinal.eq_union_or_succ_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsOrdinal.finiteSet_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsOrdinal.initialSegment_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsOrdinal.inter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsOrdinal.limit_iff_succ_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsOrdinal.limit_iff_union_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsOrdinal.mem` | theorem |  | None in body graph |
| `Jech.Chapter02.IsOrdinal.mem_asymm` | theorem |  | None in body graph |
| `Jech.Chapter02.IsOrdinal.mem_iff_predecessor` | theorem |  | None in body graph |
| `Jech.Chapter02.IsOrdinal.mem_of_subset_of_ne` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsOrdinal.not_mem_self` | theorem |  | None in body graph |
| `Jech.Chapter02.IsOrdinal.subset_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsOrdinal.subset_of_mem` | theorem |  | None in body graph |
| `Jech.Chapter02.IsOrdinal.subset_total` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsOrdinal.succ` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsOrdinal.succ_subset_iff` | theorem | propext | None in body graph |
| `Jech.Chapter02.IsOrdinal.transitive` | theorem |  | None in body graph |
| `Jech.Chapter02.IsOrdinal.trichotomy` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsOrdinal.union_subset` | theorem |  | None in body graph |
| `Jech.Chapter02.IsOrdinal.union_succ` | theorem | propext | None in body graph |
| `Jech.Chapter02.IsOrdinal.wellOrder` | theorem |  | None in body graph |
| `Jech.Chapter02.IsOrdinal.zero_mem_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsRankStageFamily.at_height` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsRankStageFamily.eq_carrier_of_stable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsRankStageFamily.eq_rankStage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsRankStageFamily.height_isLeastStable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsRankStageFamily.least_stable_eq_height` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsRankStageFamily.rank_eq_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsRankStageFamily.rank_eq_of_least_entry` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsRankStageFamily.rank_isLeast` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsRankStageFamily.stable_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsSequence.append` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsSequence.restrict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsSetCantorNormalForm.decode_terms` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsSetCantorNormalForm.decode_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsSetCantorNormalForm.leading_exponent_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsSetCantorNormalForm.unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsStrictOrderOn.asymm` | theorem |  | None in body graph |
| `Jech.Chapter02.IsStrictOrderOn.greatest_unique` | theorem |  | None in body graph |
| `Jech.Chapter02.IsStrictOrderOn.infimum_unique` | theorem |  | None in body graph |
| `Jech.Chapter02.IsStrictOrderOn.initialSegment_mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsStrictOrderOn.le_antisymm` | theorem |  | None in body graph |
| `Jech.Chapter02.IsStrictOrderOn.le_trans` | theorem |  | None in body graph |
| `Jech.Chapter02.IsStrictOrderOn.least_unique` | theorem |  | None in body graph |
| `Jech.Chapter02.IsStrictOrderOn.mono` | theorem |  | None in body graph |
| `Jech.Chapter02.IsStrictOrderOn.ne_of_lt` | theorem |  | None in body graph |
| `Jech.Chapter02.IsStrictOrderOn.not_mem_initialSegment` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsStrictOrderOn.supremum_unique` | theorem |  | None in body graph |
| `Jech.Chapter02.IsWellFoundedOn.induction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsWellFoundedOn.minimal_of_predicate` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsWellFoundedOn.mono` | theorem |  | None in body graph |
| `Jech.Chapter02.IsWellFoundedOn.no_descending_sequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsWellFoundedOn.wellFounded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsWellOrderOn.induction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsWellOrderOn.initialSegment` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsWellOrderOn.isWellFoundedOn` | theorem |  | None in body graph |
| `Jech.Chapter02.IsWellOrderOn.least_of_predicate` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsWellOrderOn.mono` | theorem |  | None in body graph |
| `Jech.Chapter02.IsWellOrderOn.no_descending_sequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsWellOrderOn.relationGraph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.IsWellOrderOn.wellFounded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.OrderIsomorphic.refl` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.OrderIsomorphic.symm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.OrderIsomorphic.trans` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.SegmentMatch.predecessor` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.SegmentMatch.preserves` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.SegmentMatch.symm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.SegmentMatch.unique_left` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter02.SegmentMatch.unique_right` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.AtMostCountable.cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.CardinalLE.refl` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.CardinalLE.trans` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.CardinalLT.irrefl` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.CardinalLT.trans` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.CountableSet.infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.DedekindFinite.binUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.DedekindFinite.disjoint_sUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.DedekindFinite.finiteInjectiveSequences` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.DedekindFinite.finite_countable_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.DedekindFinite.prod` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.DedekindFinite.subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.DedekindInfinite.infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.DedekindInfinite.omega_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.EquinumerousSets.cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.EquinumerousSets.power` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.EquinumerousSets.projectsOnto` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.EquinumerousSets.refl` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.EquinumerousSets.symm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.EquinumerousSets.trans` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.HasOrdinalCardinality.of_injection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.HasOrdinalCardinality.of_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.HasOrdinalCardinality.wellOrderable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.InfiniteSet.double_power_dedekindInfinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.InfiniteSet.subset_of_size` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.IsCardinal.eq_of_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.IsCardinal.not_cardinalLE_smaller` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.IsCardinal.ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.IsInjectionFrom.comp` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.IsInjectionFrom.toRange` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.IsInjectionFrom.value_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.IsWellOrderable.hasOrdinalCardinality` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.IsWellOrderable.of_injection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ProjectsOnto.cardinalLE_of_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ProjectsOnto.hasOrdinalCardinality` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ProjectsOnto.power_cardinalLE` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter03.ProjectsOnto.trans` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ContinuumHypothesis.subsetDichotomy` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.ContinuumHypothesis.wellOrderable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.CountableChoice.select` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.CountableChoice.select_members` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsBorel.complement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsBorel.subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsCaratheodoryMeasurable.complement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsCaratheodoryMeasurable.disjoint_test_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsCaratheodoryMeasurable.of_agree_off_null` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsCaratheodoryMeasurable.union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsCompactSet.closed_of_hausdorff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsCompactSet.closed_of_metric` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsCompactSet.closed_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsCompactSet.continuous_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsContinuousFrom.closed_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsContinuousFrom.comp` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsContinuousFrom.preimageRestriction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsContinuousFrom.toAmbient` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsContinuousFrom.toRange` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsDedekindCut.lt_excluded` | theorem |  | None in body graph |
| `Jech.Chapter04.IsDedekindCut.subset_total` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.IsDedekindCut.toPair` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsDenseSubset.above` | theorem |  | None in body graph |
| `Jech.Chapter04.IsDenseSubset.below` | theorem |  | None in body graph |
| `Jech.Chapter04.IsDenseSubset.denseOrder` | theorem |  | None in body graph |
| `Jech.Chapter04.IsDenseSubset.trans` | theorem |  | None in body graph |
| `Jech.Chapter04.IsDisjointSetSequence.prefix_disjoint` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsFSigma.borel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsFSigma.complement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsFSigma.subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsFinitePartialOrderIso.finite_range` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsFinitePartialOrderIso.inverse` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsGDelta.borel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsGDelta.complement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsGDelta.inter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsGDelta.subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsHomeomorphismFrom.closed_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsHomeomorphismFrom.comp` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsHomeomorphismFrom.hausdorff_target` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsHomeomorphismFrom.open_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsHomeomorphismFrom.perfect_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsHomeomorphismFrom.perfect_target` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsHomeomorphismFrom.symm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsLinearOrderOn.relationGraph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsMetricOn.distance_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsMetricOn.distance_pos` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsMetricOn.self_distance` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsNowhereDense.open_dense_complement_closure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsOrderEmbeddingFrom.toRange` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsOrderIsomorphism.immediateSuccessor_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsOrderIsomorphism.noImmediatePredecessor_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsOrderedFieldIsomorphism.rational_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsOuterMeasure.binary_subadd` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsOuterMeasure.countable_null` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsOuterMeasure.eq_of_agree_off_null` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsOuterMeasure.measurable_of_split_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsOuterMeasure.null_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsOuterMeasure.sequence_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsOuterMeasure.split_subadd` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsOuterMeasure.union_null` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsOuterMeasure.value_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsSeparable.continuous_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsSetAlgebra.diff_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsSetAlgebra.disjointify_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsSetAlgebra.empty_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsSetAlgebra.finite_inter_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsSetAlgebra.finite_union_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsSetAlgebra.inter_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsSetAlgebra.member_subset` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.IsSetAlgebra.prefix_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsSigmaAlgebra.atMostCountable_inter_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsSigmaAlgebra.atMostCountable_union_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsSigmaAlgebra.contains_opens_of_countable_basis` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsSigmaAlgebra.countable_inter_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsTopologyOn.binUnion_mem` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.IsTopologyOn.closed_binUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsTopologyOn.closed_complement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsTopologyOn.closed_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsTopologyOn.closed_familyInter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsTopologyOn.closed_inter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsTopologyOn.closed_whole` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsTopologyOn.closure_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsTopologyOn.empty_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsTopologyOn.finite_familyInter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsTopologyOn.interior_open` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsTopologyOn.open_of_local` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.IsTopologyOn.open_subset` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.MetricConverges.cauchy` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.MetricConverges.distanceProfiles` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.MetricConverges.eventually_mem_open` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.MetricConverges.mem_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.MetricConverges.mem_closed_eventually` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.MetricConverges.unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.OrderedFieldPoint.archimedean` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.OrderedFieldPoint.ext` | theorem |  | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint.instAddCommGroup` | definition |  | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint.instCommRing` | definition | propext | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint.instField` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint.instInv` | definition |  | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint.instIsLinearOrder` | theorem |  | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint.instLE` | definition |  | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint.instLT` | definition |  | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint.instLawfulOrderLT` | theorem |  | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint.instMul` | definition |  | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint.instOrderedAdd` | theorem | propext | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint.instOrderedRing` | theorem | propext | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint.integer_bracket` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.OrderedFieldPoint.le_iff_val` | theorem |  | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint.rational` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint.rational_arithmetic` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint.rational_between` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter04.OrderedFieldPoint.rational_injective` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint.rational_int` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint.rational_lt_iff` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint.rational_nat` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint.rational_pos_iff` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint.rational_zero_one` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint.unit` | definition |  | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint.val_one` | theorem | propext | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint.val_zero` | theorem | propext | None in body graph |
| `Jech.Chapter04.OrderedFieldPoint.value_surjective` | theorem |  | None in body graph |
| `Jech.Chapter04.RealLT.of_lt_of_subset` | theorem |  | None in body graph |
| `Jech.Chapter04.RealLT.of_subset_of_lt` | theorem |  | None in body graph |
| `Jech.Chapter04.RealLT.trans` | theorem |  | None in body graph |
| `Jech.Chapter05.AxiomOfChoice.countableChoice` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.AxiomOfChoice.dependentChoice` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.AxiomOfChoice.select` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.CountableChoice.choice_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.DependentChoice.countableChoice` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.DependentChoice.for_relation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.FieldEmbedding.apply_inverse` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldEmbedding.comp` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldEmbedding.comp_apply` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldEmbedding.ext` | theorem | Quot.sound | None in body graph |
| `Jech.Chapter05.FieldEmbedding.id` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldEmbedding.internalGraph` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldEmbedding.internalGraph_isBijectionFrom` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.FieldEmbedding.internalGraph_isInjectionFrom` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.FieldEmbedding.inverse` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldEmbedding.inverse_apply` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldEmbedding.map_inv` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldEmbedding.map_ne_zero` | theorem |  | None in body graph |
| `Jech.Chapter05.FieldEmbedding.ofFieldMap` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldEmbedding.toFieldMap` | theorem |  | None in body graph |
| `Jech.Chapter05.FieldEmbedding.value_internalGraph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.FieldInclusion.embedding` | definition | Classical.choice | None in body graph |
| `Jech.Chapter05.FieldInclusion.embedding_val` | theorem | Classical.choice | None in body graph |
| `Jech.Chapter05.FieldInclusion.refl` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldInclusion.subset` | theorem | Classical.choice | None in body graph |
| `Jech.Chapter05.FieldInclusion.trans` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldLaws.toField` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldLaws.toField_one` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldMap.comp` | theorem | propext | None in body graph |
| `Jech.Chapter05.FieldMap.id` | theorem |  | None in body graph |
| `Jech.Chapter05.FieldMap.injective` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldMap.map_inv` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldMap.map_sub` | theorem | propext | None in body graph |
| `Jech.Chapter05.FieldPolynomial.AdjoinRoot` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.C` | definition |  | None in body graph |
| `Jech.Chapter05.FieldPolynomial.C_add` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.C_isFieldMap` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.C_mul` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.C_neg` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.C_one` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.C_zero` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.Irreducible` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.X` | definition |  | None in body graph |
| `Jech.Chapter05.FieldPolynomial.bezout_of_irreducible` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.coeff_C_mul` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.coeff_C_succ` | theorem |  | None in body graph |
| `Jech.Chapter05.FieldPolynomial.coeff_C_zero` | theorem |  | None in body graph |
| `Jech.Chapter05.FieldPolynomial.coeff_X` | theorem | propext | None in body graph |
| `Jech.Chapter05.FieldPolynomial.coeff_X_mul_succ` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.coeff_X_mul_zero` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.coeff_X_one` | theorem |  | None in body graph |
| `Jech.Chapter05.FieldPolynomial.coeff_X_two_add` | theorem |  | None in body graph |
| `Jech.Chapter05.FieldPolynomial.coeff_X_zero` | theorem |  | None in body graph |
| `Jech.Chapter05.FieldPolynomial.coeff_add` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.coeff_eq_zero_of_size_le` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.coeff_map` | theorem |  | None in body graph |
| `Jech.Chapter05.FieldPolynomial.coeff_neg` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.coeff_zero` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.divRem` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.eq_C_of_size_le_one` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.evalMap` | definition | Classical.choice | None in body graph |
| `Jech.Chapter05.FieldPolynomial.evalMap_C` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.evalMap_X` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.evalMap_eq_fieldSum_of_size_le` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.evalMap_inFieldSpan` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.evalMap_inFieldSpan_of_root` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.evalMap_isFieldMap` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.evalMap_map` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.evalMap_mapCoeffs` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.evalMap_monomial` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.evalMap_ofList` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.exists_irreducible_factor` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.exists_leastNat` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.ext` | theorem | Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.irreducible_not_dvd_one` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.linear_factor_of_root` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.listEvalMap` | definition |  | None in body graph |
| `Jech.Chapter05.FieldPolynomial.map` | definition |  | None in body graph |
| `Jech.Chapter05.FieldPolynomial.mapCoeffs` | definition |  | None in body graph |
| `Jech.Chapter05.FieldPolynomial.mapCoeffs_ne_zero` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.map_eq_zero_iff` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.map_evalMap` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.minimal_annihilator` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.monomial` | definition | propext, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.ofList` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.ofList_cons` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.ofList_nil` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.ofList_surjective` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.powers_inFieldSpan` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.roots_length_lt_size` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.size` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.size_C_le_one` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.size_X` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.size_X_sub_C` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.size_eq_zero_iff` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.size_le_iff` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.size_mapCoeffs` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.size_mul` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.size_one` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.top_ne_zero` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.GeneralizedContinuumHypothesis.gimel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.HasFiniteCharacter.chain_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.HasFiniteCharacter.downwards` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.HasFiniteCharacter.maximal_extension` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.FieldSubset` | inductive |  | None in body graph |
| `Jech.Chapter05.InternalField.Point` | definition |  | None in body graph |
| `Jech.Chapter05.InternalField.add` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.InternalField.adjoinRoot` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.adjoinRootClass` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.adjoinRootClass_surjective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.adjoinRootEmbedding` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.adjoinRootLift` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.adjoinRootLift_base` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.adjoinRootLift_root` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.adjoinRootLift_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.adjoinRootResidue` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.adjoinRoot_isAlgebraic` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.adjoinedRoot` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.adjoinedRoot_equation` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.adjoinedRoot_ne_base` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.eval_adjoinedRoot` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.internalize` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.internalizeEmbedding` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.internalizeEmbedding_surjective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.internalizeEmbedding_val` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.internalizeQuotient` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.internalizeQuotientEmbedding` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.internalizeQuotientEmbedding_surjective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.internalize_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.inv` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.InternalField.isFieldOn` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.InternalField.mem_adjoinRootClass` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.mem_internalizeQuotientEmbedding` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.InternalField.mul` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.InternalField.neg` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.InternalField.ofIsFieldOn` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.InternalField.point` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.InternalField.point_of_mem` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.InternalField.point_val` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.InternalField.subfield` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.InternalField.subfieldEmbedding` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.InternalField.subfieldEmbedding_val` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.IsAlgebraic.comp` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.IsAlgebraicElement.congr_base` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.IsAlgebraicElement.enlarge_base` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.IsAlgebraicElement.of_powers_inFieldSpan` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.IsChoiceFunction.restrict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsFieldOn.inv_mul_cancel` | theorem |  | None in body graph |
| `Jech.Chapter05.IsFieldOn.operationGraphs` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsFieldPartialEmbedding.chain_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsFieldPartialEmbedding.domain_field` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsFieldPartialEmbedding.domain_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsFieldPartialEmbedding.exists_total_of_extend` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsFieldPartialEmbedding.fromEmbeddings` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsFieldPartialEmbedding.fromEmbeddings_isPartial` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsFieldPartialEmbedding.mem_fromEmbeddings` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsFieldPartialEmbedding.toEmbedding` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsFieldPartialEmbedding.toEmbedding_val` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsFieldPartialEmbedding.totalEmbedding` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsFieldPartialEmbedding.totalEmbedding_val` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsFunctionalNorm.unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsHamelBasis.eq_empty_of_zeroSpace` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsHamelBasis.maximal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsInaccessibleCardinal.weaklyInaccessible` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsLinearlyIndependent.adjoin_of_not_mem_span` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsLinearlyIndependent.extends_basis` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsLinearlyIndependent.mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsLinearlyIndependent.zero_not_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsPolynomialCode.domain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsRealLinearFunctional.point` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsRealLinearFunctional.point_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsRealLinearFunctional.point_neg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsRealLinearFunctional.point_scale` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsRealLinearFunctional.point_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsRealLinearFunctional.value_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsRealSeminormOn.sublinear` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsRealSeminormOn.value_neg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsStrongLimitCardinal.continuumBelow` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsStrongLimitCardinal.isLimitCardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsStrongLimitCardinal.powerSet_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsStrongLimitCardinal.power_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsSublinearOn.point` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsSublinearOn.point_scale` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsSublinearOn.point_subadd` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsSublinearOn.point_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsSublinearOn.value_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsVectorSpaceOn.add_interchange` | theorem |  | None in body graph |
| `Jech.Chapter05.IsVectorSpaceOn.add_left_cancel` | theorem |  | None in body graph |
| `Jech.Chapter05.IsVectorSpaceOn.inv_smul_smul` | theorem |  | None in body graph |
| `Jech.Chapter05.IsVectorSpaceOn.neg_add` | theorem |  | None in body graph |
| `Jech.Chapter05.IsVectorSpaceOn.neg_smul` | theorem |  | None in body graph |
| `Jech.Chapter05.IsVectorSpaceOn.operationGraphs` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.IsVectorSpaceOn.smul_zero` | theorem |  | None in body graph |
| `Jech.Chapter05.IsVectorSpaceOn.zero_add` | theorem |  | None in body graph |
| `Jech.Chapter05.IsVectorSpaceOn.zero_smul` | theorem |  | None in body graph |
| `Jech.Chapter05.IsVectorSubspace.neg_mem` | theorem |  | None in body graph |
| `Jech.Chapter05.IsVectorSubspace.span_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.PolynomialGraph.mulVariable` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.PolynomialGraph.ofFieldPolynomial` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.PolynomialGraph.ofFieldPolynomial_toFieldPolynomial` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.PolynomialGraph.toFieldPolynomial` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.PolynomialGraph.toFieldPolynomial_bijective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.PolynomialGraph.toFieldPolynomial_mulVariable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.PolynomialGraph.toFieldPolynomial_ofFieldPolynomial` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.PrincipalQuotient.add` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.PrincipalQuotient.exists_inverse` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.PrincipalQuotient.fieldLaws` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.PrincipalQuotient.lift` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.PrincipalQuotient.lift_mk` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.PrincipalQuotient.mk` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.PrincipalQuotient.mk_eq_mk_iff` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.PrincipalQuotient.mk_eq_mk_zero_iff` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.PrincipalQuotient.mk_surjective` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.PrincipalQuotient.mul` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.PrincipalQuotient.neg` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.RealVectorPoint.add_scale` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.RealVectorPoint.ext` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.RealVectorPoint.instAddCommGroup` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.RealVectorPoint.instIntModule` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.RealVectorPoint.inv_scale_scale` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.RealVectorPoint.mul_scale` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.RealVectorPoint.neg_scale` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.RealVectorPoint.one_scale` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.RealVectorPoint.scale` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.RealVectorPoint.scale_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.RealVectorPoint.scale_neg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.RealVectorPoint.scale_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.RealVectorPoint.sub_scale` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.RealVectorPoint.value_surjective` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.RealVectorPoint.zero_scale` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter05.inFieldSpan.absorb` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.inFieldSpan.add` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.inFieldSpan.mul` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.inFieldSpan.mul_left` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.inFieldSpan.of_mem` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.inFieldSpan.scale` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.inFieldSpan.zero` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter06.HereditarilyIn.mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.IsClassIsomorphism.target_eq_image` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter06.IsLeastOrdinalWith.unique` | theorem |  | None in body graph |
| `Jech.Chapter06.IsWellFoundedClassOn.class_minimal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.IsWellFoundedClassOn.induction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.IsWellFoundedClassOn.induction_with_minimal_base` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.IsWellFoundedClassOn.mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.IsWellFoundedClassOn.wellFounded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.IsWellFoundedOn.toClass` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter06.TransitiveSet.isTransitiveClass` | theorem |  | None in body graph |
| `Jech.Chapter07.AlmostSubset.finite_familyInter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.AlmostSubset.infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.AlmostSubset.inter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.AlmostSubset.trans` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderLogicalAxiom.formula` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderLogicalAxiom.provable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderLogicalAxiom.singleton_sound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderProof.code_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderProof.formula` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderProof.singleton_sound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderProvable.consequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderProvable.consequence_two` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderProvable.formula` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderProvable.generalize` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderProvable.iff_binary` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderProvable.iff_neg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderProvable.iff_symm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderProvable.iff_trans` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderProvable.mp` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderProvable.singleton_model_sound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderProvable.singleton_sound` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderSyntax.Free` | definition |  | None in body graph |
| `Jech.Chapter07.FirstOrderSyntax.FreeFor` | definition |  | None in body graph |
| `Jech.Chapter07.FirstOrderSyntax.IsFormula` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderSyntax.IsSentence` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderSyntax.IsTerm` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderSyntax.WellFormed` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderSyntax.argumentLength` | definition | propext | None in body graph |
| `Jech.Chapter07.FirstOrderSyntax.code` | definition | Classical.choice | Documented bootstrap |
| `Jech.Chapter07.FirstOrderSyntax.code_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderSyntax.code_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderSyntax.falsity` | definition |  | None in body graph |
| `Jech.Chapter07.FirstOrderSyntax.propositionalAtoms` | definition | propext | None in body graph |
| `Jech.Chapter07.FirstOrderSyntax.propositionalTable` | definition | propext | None in body graph |
| `Jech.Chapter07.FirstOrderSyntax.propositionalValue` | definition | propext | None in body graph |
| `Jech.Chapter07.FirstOrderSyntax.propositionalValue_congr` | theorem | propext | None in body graph |
| `Jech.Chapter07.FirstOrderSyntax.propositionalValue_singleton` | theorem | propext | None in body graph |
| `Jech.Chapter07.FirstOrderSyntax.propositional_finite_test` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.FirstOrderSyntax.singletonRealize` | definition | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderSyntax.singletonRealize_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderSyntax.singletonTruth` | definition | propext | None in body graph |
| `Jech.Chapter07.FirstOrderSyntax.singletonTruth_substitute` | theorem | propext | None in body graph |
| `Jech.Chapter07.FirstOrderSyntax.singletonTuple` | definition | propext, Classical.choice | Documented bootstrap |
| `Jech.Chapter07.FirstOrderSyntax.singletonTuple_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderSyntax.sort` | definition | propext | None in body graph |
| `Jech.Chapter07.FirstOrderSyntax.substitute` | definition |  | None in body graph |
| `Jech.Chapter07.FirstOrderSyntax.substitute_shape` | theorem | propext | None in body graph |
| `Jech.Chapter07.FirstOrderSyntax.substitute_wellFormed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderSyntax.truth` | definition |  | None in body graph |
| `Jech.Chapter07.FirstOrderSyntax.truth_falsity_sentences` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.HasBooleanCommonRefinements.distributive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.HasBooleanDenseIntersections.commonRefinements` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.HasCountableBooleanChainCondition.chainCondition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.HasCountableIdealChainCondition.quotient` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.HasDensityZero.binUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.HasDensityZero.subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.HasIncreasingOrbit.index_injective` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter07.HasIncreasingOrbit.step` | theorem |  | None in body graph |
| `Jech.Chapter07.HasIncreasingOrbit.strict` | theorem | propext, Quot.sound | None in body graph |
| `Jech.Chapter07.InfiniteSet.diff_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsAdmissibleBooleanImage.blend_wellDefined` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsAdmissibleBooleanImage.complement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsAdmissibleBooleanImage.restriction_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsAlmostDecreasingSequence.frechet_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsAlmostDecreasingSequence.isFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsAlmostDecreasingSequence.pseudointersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsAlmostDecreasingSequence.stage_mem_filter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsAlmostDecreasingSequence.strong_finiteIntersectionProperty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsAtomicBooleanAlgebra.atomsBelow_subset_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsAtomicBooleanAlgebra.atoms_dense` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsAtomicBooleanAlgebra.atoms_ne_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanAlgebraOn.blend_closed` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.blend_eq_iff` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.blend_join` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.blend_left` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.blend_meet` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.blend_neg` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.blend_right` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.blend_self` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.blend_symmetricDifference` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.blend_zero_right` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.complement_unique` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.complementary_join_parts` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.difference_antitone_right` | theorem | propext | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.difference_closed` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.difference_join_bound` | theorem | propext | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.difference_join_left` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.difference_le` | theorem | propext | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.difference_meet_bound` | theorem | propext | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.difference_meet_right` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.difference_mono_left` | theorem | propext | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.difference_neg_neg` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.difference_self` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.difference_triangle` | theorem | propext | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.difference_zero` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.disjoint_iff_le_neg` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.dual` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.empty_infimum` | theorem | Classical.choice | Documented bootstrap |
| `Jech.Chapter07.IsBooleanAlgebraOn.empty_supremum` | theorem | Classical.choice | Documented bootstrap |
| `Jech.Chapter07.IsBooleanAlgebraOn.eq_of_complementary_parts` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.join_isSupremum` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.join_le` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.join_mono` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.join_one` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.join_self` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.join_zero` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.le_antisymm` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.le_iff_eq_or_lt` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.le_iff_join_eq` | theorem | propext | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.le_iff_meet_eq` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.le_join_left` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.le_join_right` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.le_meet` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.le_one` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.le_refl` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.le_trans` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.le_zero_iff` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.meet_isInfimum` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.meet_le_iff_le_neg_join` | theorem | propext | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.meet_le_left` | theorem | propext | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.meet_le_right` | theorem | propext | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.meet_mono` | theorem | propext | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.meet_neg_congr` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.meet_neg_meet` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.meet_one` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.meet_projection` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.meet_self` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.meet_symmetricDifference` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.meet_zero` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.meet_zero_of_le_disjoint` | theorem | propext | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.neg_antitone` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.neg_injective` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.neg_join` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.neg_meet` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.neg_neg` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.neg_one` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.neg_zero` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.one_join` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.one_le_iff` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.one_meet` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.one_positive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanAlgebraOn.operationGraphs` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanAlgebraOn.singleton_infimum` | theorem | propext | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.singleton_supremum` | theorem | propext | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.split_by` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.split_left` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.strictOrder` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.subalgebra_self` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.symmetricDifference_as_blend` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.symmetricDifference_assoc` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.symmetricDifference_blend_left` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.symmetricDifference_closed` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.symmetricDifference_comm` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.symmetricDifference_neg_left` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.symmetricDifference_self` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.symmetricDifference_zero` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.zero_difference` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.zero_join` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.zero_le` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAlgebraOn.zero_meet` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanAntichain.adjoin` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanAntichain.common_refinement_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanAntichain.mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanAntichain.ne_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanAntichain.partition_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanAntichain.partition_equinumerous_of_supremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanAntichain.subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanAntichain.to_relative` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanArray.rows_typed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanAtom.below_eq_zero_or_eq` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsBooleanAtom.disjoint` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsBooleanAtom.le_neg_iff` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsBooleanAtom.meet_eq_zero_or_eq` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsBooleanAtom.relative_carrier` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanAtom.relative_equinumerous_two` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCompletion.complete_homomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCompletion.extension_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCompletion.extension_injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCompletion.extension_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCompletion.extension_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCompletion.order_detect` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCompletion.range_subalgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCompletion.separate_difference` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCompletion.supremum_below` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCongruence.join_class` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCongruence.meet_class` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCongruence.neg_class` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCongruence.quotientAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCongruence.quotientMap_homomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCornerEmbedding.bijective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCornerEmbedding.compose` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCornerEmbedding.injective` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCornerEmbedding.inverse_below` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCornerEmbedding.map_join` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCornerEmbedding.map_meet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCornerEmbedding.map_neg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCornerEmbedding.map_supremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCornerEmbedding.map_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCornerEmbedding.relative_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCornerEmbedding.top_ne_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanCornerEmbedding.value_mem_relative` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanEmbedding.image_antichain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanEmbedding.map_finite_supremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanEmbedding.order_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanEmbedding.toRange` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanEmbedding.value_ne_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanFilter.adjoin_finiteIntersectionProperty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanFilter.dual_ideal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanFilter.finiteIntersectionProperty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanFilter.finite_inf_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanFilter.meet_mem_iff` | theorem | propext | None in body graph |
| `Jech.Chapter07.IsBooleanFilter.neg_not_mem` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanHomomorphism.complete_of_partitions` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanHomomorphism.complete_of_suprema` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanHomomorphism.complete_of_unit_suprema` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanHomomorphism.compose` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanHomomorphism.difference_mem_kernel_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanHomomorphism.injective_of_zero_reflecting` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanHomomorphism.kernel_ideal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanHomomorphism.map_difference` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanHomomorphism.monotone` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanHomomorphism.range_subalgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanIdeal.class_eq_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanIdeal.class_eq_iff_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanIdeal.class_one_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanIdeal.class_zero_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanIdeal.congruence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanIdeal.dual_filter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanIdeal.finite_sup_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanIdeal.join_mem_iff` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanIdeal.neg_not_mem` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanIdeal.projection_homomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanIdeal.projection_kernel` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanIdeal.quotientAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanIdeal.quotient_le_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanIdeal.quotient_order_value_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanIdeal.related_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanIdeal.representative_family` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanInfimum.complement_supremum` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanInfimum.join_left` | theorem | propext | None in body graph |
| `Jech.Chapter07.IsBooleanInfimum.product_eq` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsBooleanInfimum.union` | theorem | propext | None in body graph |
| `Jech.Chapter07.IsBooleanInfimum.unique` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanIsomorphism.complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanIsomorphism.compose` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanIsomorphism.inverse` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanIsomorphism.map_infimum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanIsomorphism.map_supremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanIsomorphism.orderIsomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanIsomorphism.target_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanPartition.downward_openDense` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanPrimeIdeal.dual` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanSubalgebra.antichain_ambient` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanSubalgebra.antichain_restrict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanSubalgebra.booleanAlgebra` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanSubalgebra.finite_bounds` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanSubalgebra.finite_product_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanSubalgebra.finite_sum_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanSubalgebra.finite_supremum_ambient` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanSubalgebra.generated_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanSubalgebra.inclusion_embedding` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanSubalgebra.restrict_infimum` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanSubalgebra.restrict_supremum` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanSubalgebra.trans` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanSupremum.complement_image_infimum` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanSupremum.complement_infimum` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanSupremum.difference_right` | theorem | propext | None in body graph |
| `Jech.Chapter07.IsBooleanSupremum.downward_dense` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanSupremum.exists_ne_zero` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsBooleanSupremum.meet_eq_zero_iff` | theorem | propext | None in body graph |
| `Jech.Chapter07.IsBooleanSupremum.meet_left` | theorem | propext | None in body graph |
| `Jech.Chapter07.IsBooleanSupremum.meet_supremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanSupremum.sum_eq` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsBooleanSupremum.union` | theorem | propext | None in body graph |
| `Jech.Chapter07.IsBooleanSupremum.unique` | theorem |  | None in body graph |
| `Jech.Chapter07.IsBooleanUltrafilter.dual` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanUltrafilter.exists_mem_not_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsBooleanUltrafilter.join_mem_iff` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsBooleanUltrafilter.not_mem_iff_neg` | theorem |  | None in body graph |
| `Jech.Chapter07.IsCardinalityStableBooleanElement.atom_of_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsCardinalityStableBooleanElement.below` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsCardinalityStableBooleanElement.countable_power_or_two` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsCompleteBooleanEmbedding.compose` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsCompleteBooleanHomomorphism.compose` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsCompleteBooleanHomomorphism.value_equations` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsCompleteBooleanSubalgebra.complete` | theorem |  | None in body graph |
| `Jech.Chapter07.IsCompleteBooleanSubalgebra.generated_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsCompleteBooleanSubalgebra.inclusion_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsCompleteBooleanSubalgebra.infimum_iff` | theorem |  | None in body graph |
| `Jech.Chapter07.IsCompleteBooleanSubalgebra.regular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsCompleteBooleanSubalgebra.supremum_iff` | theorem |  | None in body graph |
| `Jech.Chapter07.IsCompleteSetAlgebra.array_distributive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsCompleteSetAlgebra.boolean_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsCompleteSetAlgebra.distributive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsCompleteSetAlgebra.intersection_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsCountablyCompleteBooleanAlgebra.complete_of_ccc` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsCountablyCompleteBooleanFilter.dual_ideal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsCountablyCompleteBooleanIdeal.dual_filter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsCountablyCompleteFilterOn.dual` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsCountablyCompleteFilterOn.principal_of_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsCountablyCompleteIdealOn.dual` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsCountablyCompleteIdealOn.restrict_boolean` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsDenseBooleanSubalgebra.regular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsDenseBooleanSubset.eq_of_same_below` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsDenseBooleanSubset.meet_supremum` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsDenseBooleanSubset.order_detect` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsDenseBooleanSubset.supremum_below` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsDenseBooleanSubset.supremum_one` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsFilterOn.adjoin_finiteIntersectionProperty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsFilterOn.booleanFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsFilterOn.carrier_ne_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsFilterOn.complement_not_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsFilterOn.dual` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsFilterOn.finiteIntersectionProperty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsFilterOn.finite_familyInter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsFilterOn.mem_subset` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.IsFilterOn.member_ne_empty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsFilterOn.principal_of_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsFilterOn.principal_of_intersection_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsFilterOn.pushforward` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsFilterOn.topological_limit_unique` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsFinitePartialBooleanIso.extend` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsFinitePartialBooleanIso.finite_graph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsFinitePartialBooleanIso.finite_range` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsFinitePartialBooleanIso.inverse` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsIdealAntichain.mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsIdealAntichain.quotient` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsIdealOn.booleanIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsIdealOn.carrier_ne_empty` | theorem | Classical.choice | Documented bootstrap |
| `Jech.Chapter07.IsIdealOn.class_eq_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsIdealOn.class_zero_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsIdealOn.countableChainCondition_of_quotient` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsIdealOn.dual` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsIdealOn.mem_subset` | theorem | Classical.choice | None in body graph |
| `Jech.Chapter07.IsIdealOn.principal_iff_union_mem` | theorem | Classical.choice | None in body graph |
| `Jech.Chapter07.IsIdealOn.projection_homomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsIdealOn.quotientAlgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsIdealOn.quotient_le_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsIdealOn.quotient_operations` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsIdealOn.restrict_boolean` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsIdealOn.saturated_of_quotient` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsIdealOn.tailFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsIndependentFamily.preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaChainCondition.mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaChainCondition.no_partition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaChainCondition.relative` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaChainCondition.subalgebra` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaCompleteBooleanFilter.dual_ideal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaCompleteBooleanIdeal.dual_filter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaCompleteBooleanIdeal.quotient_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaCompleteBooleanIdeal.quotient_infimum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaCompleteBooleanIdeal.quotient_supremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaCompleteFilterOn.dual` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaCompleteIdealOn.booleanKappaIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaCompleteIdealOn.dual` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaCompleteIdealOn.quotient_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaCompleteIdealOn.quotient_infimum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaCompleteIdealOn.quotient_supremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaCompleteIdealOn.saturated_quotient_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaCompleteIdealOn.small_subset_union_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaCompleteIdealOn.tailFilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaDistributiveBooleanAlgebra.array_distributive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaDistributiveBooleanAlgebra.denseIntersections` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsKappaSaturatedIdealOn.quotient` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsPPointOn.order_finite_side` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsPPointOn.sequence_pseudointersection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsPartialBooleanHomomorphism.of_homomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsPartialBooleanHomomorphism.subset_product` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsPrimeIdealOn.dual` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsRamseyUltrafilterOn.rudinKeislerMinimal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsRamseyUltrafilterOn.selective_functions` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsRamseyUltrafilterOn.toIsPPointOn` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsRegularBooleanSubalgebra.inclusion_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsRegularBooleanSubalgebra.partition_preserving` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsRudinKeislerMinimal.selective_functions` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsStableBooleanElement.below` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsStableBooleanElement.saturation_not_singular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsStableBooleanElement.saturation_regular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsUltrafilterOn.booleanUltrafilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsUltrafilterOn.countable_member` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsUltrafilterOn.dual` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsUltrafilterOn.dual_eq_difference` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsUltrafilterOn.eq_pointFilter_of_singleton` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsUltrafilterOn.finite_removal_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsUltrafilterOn.finite_union_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsUltrafilterOn.large_injection_with_infinite_complements` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsUltrafilterOn.mem_of_almostSubset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsUltrafilterOn.nonprincipal_iff_frechet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsUltrafilterOn.nonprincipal_iff_infinite_members` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsUltrafilterOn.nonprincipal_of_frechet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsUltrafilterOn.not_mem_iff_complement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsUltrafilterOn.permutation_of_injective_large_set` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsUltrafilterOn.point_of_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsUltrafilterOn.principal_iff_point` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsUltrafilterOn.singleton_of_finite_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsUltrafilterOn.small_partition_infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsUltrafilterOn.split_countable_member` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsUltrafilterOn.uniform_of_coSmall` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.IsUniformUltrafilterOn.contains_coSmall` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.NaturalOrbitsMeet.next` | theorem |  | None in body graph |
| `Jech.Chapter07.NaturalOrbitsMeet.refl` | theorem |  | None in body graph |
| `Jech.Chapter07.NaturalOrbitsMeet.symm` | theorem |  | None in body graph |
| `Jech.Chapter07.NaturalOrbitsMeet.trans` | theorem |  | None in body graph |
| `Jech.Chapter07.RudinKeislerLE.refl` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.RudinKeislerLE.trans` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.RudinKeislerTypeLE.antisymm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.RudinKeislerTypeLE.refl` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.RudinKeislerTypeLE.trans` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.UltrafilterPermutationEquivalent.mutual_reductions` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.UltrafilterPermutationEquivalent.refl` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.UltrafilterPermutationEquivalent.symm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.UltrafilterPermutationEquivalent.trans` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.HasPositivePressingDown.positive_fibre` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.HasSmallSubsetPressingDown.normal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.HasSmallSubsetPressingDown.positive_fibre` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsClosedIn.binUnion` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsClosedIn.clubPredecessor_lt` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsClosedIn.club_below_limitPoint` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsClosedIn.inter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsClosedIn.restrict_below` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsClosedIn.sequenceSup_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsClosedIn.short_sequenceSup_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsClosedOnSmallSubsets.countable_directed_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsClosedOnSmallSubsets.directed_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsClosedOnSmallSubsets.eventual_chain_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsClosedOnSmallSubsets.inter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsClub.inter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsClub.inter_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsClub.stationary` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsClub.toSmallSubsetClub` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsClubOnSmallSubsets.inhabited` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsClubOnSmallSubsets.inter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsClubOnSmallSubsets.toOrdinalClub` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsClubOnSmallSubsets.toUnbounded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsClubOnSmallSubsets.transport` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsCountableSubsetClub.ambient_infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsCountableSubsetClub.transport` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsEventuallyDifferentFamily.eq_of_cofinal_agreement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsEventuallyDifferentFamily.eq_of_stationary_agreement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsIdealPositive.mono` | theorem | Classical.choice | None in body graph |
| `Jech.Chapter08.IsInclusionIncreasing.mono_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsLimitPoint.mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsMahloCardinal.inaccessibleIndex_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsMahloCardinal.smaller_index_fixed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsMahloCardinal.stationary_inaccessibles` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsMahloCardinal.weaklyMahlo` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalCardinalSequence.above_two` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalCardinalSequence.binary_power_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalCardinalSequence.index_le` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalCardinalSequence.index_le_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalCardinalSequence.limit_cofinality` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalCardinalSequence.limit_prefix` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalCardinalSequence.mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalCofinalSequence.closed_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalCofinalSequence.closed_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalCofinalSequence.clubFilter_preimage_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalCofinalSequence.club_image` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalCofinalSequence.club_preimage` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalCofinalSequence.limit_value_cofinality` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalCofinalSequence.lt_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalCofinalSequence.stationary_preimage_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalFilterOn.contains_club` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalFilterOn.dual` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalFilterOn.limitOrdinals_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalIdealOn.diagonal_union_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalIdealOn.positive_fibre` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalIdealOn.pressingDown` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalIdealOn.quotient_diagonal_infimum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalIdealOn.quotient_diagonal_supremum` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalIdealOn.quotient_diagonals_independent` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalIdealOn.quotient_successor_complete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalOn.extensive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalOn.fixedPoints_closed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalOn.fixed_of_limit_closure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalOn.isomorphism_range` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalOn.lt_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalOn.range_isClub` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalSmallSubsetFilterOn.closurePoints_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalSmallSubsetFilterOn.cone_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalSmallSubsetFilterOn.positive_fibre` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsNormalSmallSubsetFilterOn.pressingDown` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsRegressiveOn.restrict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsSingularCardinal.isLimitCardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsSmallSubsetFilterPositive.inhabited` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsSmallSubsetFilterPositive.inter_member` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsSmallSubsetFilterPositive.meets` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsSmallSubsetFilterPositive.mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsSmallSubsetFilterPositive.small_range_fibre` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsStationary.either_part` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsStationary.equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsStationary.inhabited` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsStationary.inter_club` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsStationary.inter_club_ordinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsStationary.mono` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter08.IsStationary.orderType` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsStationary.unbounded` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsStationaryOnSmallSubsets.inhabited` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsStationaryOnSmallSubsets.inter_club` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsStationaryOnSmallSubsets.mono` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter08.IsStationaryOnSmallSubsets.transport` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsWeaklyMahlo.stationary_inaccessibles` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.IsWeaklyMahlo.weaklyInaccessible_orderType` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.StationaryBelow.congr` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.StationaryBelow.restrict_target` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter08.StationaryBelow.trans` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.EventuallyEqualOmega.refl` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.EventuallyEqualOmega.symm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.EventuallyEqualOmega.trans` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.HasDeltaRoot.finite_of_pair` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.HasDeltaRoot.mono` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter09.HasRationalSequenceGap.of_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.HasRationalSequenceGap.upper` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsBranchOn.downwardClosed` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsChainOn.adjoin` | theorem | propext | None in body graph |
| `Jech.Chapter09.IsHomogeneousOn.mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsMonochromaticOn.homogeneous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsMonochromaticOn.mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsNormalTreeOn.height_ne_zero` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsNormalTreeOn.not_maximal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsNormalTreeOn.root_unique` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter09.IsNormalTreeOn.successors_infinite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsOrdinalSequenceTree.branchNextColor_eq` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsOrdinalSequenceTree.branchNextColor_spec` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsOrdinalSequenceTree.branch_next` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsOrdinalSequenceTree.branch_next_value` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsOrdinalSequenceTree.branch_prefix` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsOrdinalSequenceTree.branch_union_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsOrdinalSequenceTree.inaccessible_levels_small` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsOrdinalSequenceTree.isTree` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsOrdinalSequenceTree.level_subset_functionSet` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsOrdinalSequenceTree.nodeHeight` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsOrdinalSequenceTree.predecessor_isomorphism` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsOrdinalSequenceTree.prefixes_branch` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsOrdinalSequenceTree.small_levels_of_local_values` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsRamseyCardinal.uncountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsRamseyCardinal.weaklyCompact` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsRationalExtensionTree.sequenceTree` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsRationalSequenceUpper.of_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsRationalTreeSequence.append` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsRationalTreeSequence.countable_domain` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsRationalTreeSequence.injection` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsRationalTreeSequence.length_mem_omegaOne` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsRationalTreeSequence.positive` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsRationalTreeSequence.prefix` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsRationalTreeSequence.sequence` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsRationalTreeSequence.strict` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsSuccessorCardinalScale.successor_cofinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsSuccessorCardinalScale.successor_regular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsSuslinLineOn.uncountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsSuslinTreeOn.aronszajn` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsTreeOn.chain_wellOrder` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsTreeOn.congr` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsTreeOn.isWellFoundedOn` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsTreeOn.mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsTreeOn.rankFunction` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsTreeOn.relationGraph` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsWeaklyCompactCardinal.finite_partition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsWeaklyCompactCardinal.inaccessible` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsWeaklyCompactCardinal.pair_partition` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsWeaklyCompactCardinal.regular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.IsWeaklyCompactCardinal.strongLimit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.OrdinalPartitionRelation.cardinal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.PartitionRelation.mono_arity` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.PartitionRelation.mono_colors` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.PartitionRelation.mono_source` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.PartitionRelation.mono_source_subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.PartitionRelation.mono_target` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter09.SimultaneousPartitionRelation.fixed_arity` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsCardinalMeasure.contains_coSmall` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsCardinalMeasure.countablyComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsCardinalMeasure.dual_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsCardinalMeasure.finalSegment_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsCardinalMeasure.not_injects_power_smaller` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsCardinalMeasure.power_smaller` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsCardinalMeasure.pushforward_small_not_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsCardinalMeasure.regular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsCardinalMeasure.singleton_mem_dual` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsCardinalMeasure.small_mem_dual` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsCardinalMeasure.small_not_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsCardinalMeasure.toIsKappaCompleteFilterOn` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter10.IsCardinalMeasure.uniform` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsDisjointSetFamily.range_pairwise` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsFineMeasure.cone_mem` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsFineMeasure.nonprincipal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsFineMeasure.normal_of_pressingDown` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsFineMeasure.toIsKappaCompleteFilterOn` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsKappaAdditiveMeasure.family_add` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsKappaAdditiveMeasure.nullIdeal_kappaComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsKappaAdditiveMeasure.positive_equinumerous` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsKappaAdditiveMeasure.small_null` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsLeastCountablyCompleteUltrafilterCardinal.measurable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsLeastNontrivialMeasureCardinal.realValued_measurable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsLeastNontrivialMeasureCardinal.uncountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsLeastSigmaSaturatedIdealCardinal.uncountable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsLebesgueMeasurable.translate` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsMeasurableCardinal.realValued_measurable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsMeasurableCardinal.regular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsMeasurableCardinal.strongLimit` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsMeasurableCardinal.treeProperty` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsNontrivialMeasure.countable_null` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsNontrivialMeasure.fullMeasure_countablyComplete` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsNontrivialMeasure.fullMeasure_kappaComplete_iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsNontrivialMeasure.nullIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsNontrivialMeasure.nullIdeal_nonprincipal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsNontrivialMeasure.nullIdeal_union` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsNontrivialMeasure.positive_of_not_null` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsNontrivialMeasure.probability` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsNontrivialMeasure.real_function` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsNontrivialMeasure.sigmaSaturatedNullIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsNontrivialMeasure.singleton_mem_nullIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsNormalFineMeasure.pressingDown` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsNormalMeasure.contains_club` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsNormalMeasure.predecessor_diagonal_constant` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsNormalMeasure.regressive_fibre` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsRationallySeparated.subset` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter10.IsRationallySeparated.translate` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsRealValuedMeasurableCardinal.regular` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsSigmaSaturatedSetIdealOn.nonprincipal` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter10.IsSigmaSaturatedSetIdealOn.not_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsSigmaSaturatedSetIdealOn.union_eq` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter10.IsTwoValuedMeasure.disjoint_positive_finite` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsTwoValuedMeasure.eq_ultrafilterMeasure` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsTwoValuedMeasure.fullMeasure_nonprincipal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsTwoValuedMeasure.fullMeasure_ultrafilter` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsTwoValuedMeasure.kappaAdditive_of_nullIdeal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsUlamMatrix.no_complete_saturated_ideal` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsUlamMatrix.positiveRows_countable` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter10.IsVitaliRepresentative.rational_cover` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.IsBorelSeparated.mono` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.IsBorelSeparated.symm` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.IsProjective.complement` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.IsProjective.exists_sigma` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter11.IsProjective.subset` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Foundations.FiniteFragment.AssignmentBijection` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.Enumerates` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.FiniteSet` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.HasBijection` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.InfiniteSet` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.IsBijectionGraph` | inductive |  | None in body graph |
| `Jech.Foundations.FiniteFragment.IsInductive` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.IsLeastNonzeroLimit` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.IsLimitOrdinal` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.IsNonzeroLimit` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.IsOrdinal` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.IsSetClass` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.ListFinite` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.MembershipWellOrder` | inductive |  | None in body graph |
| `Jech.Foundations.FiniteFragment.NumeralClass` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.NumeralFinite` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.OmegaClass` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.Represents` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.Subset` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.Transitive` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.assignment_of_bijectionGraph` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.bijectionGraph_pair_typed` | theorem | propext | None in body graph |
| `Jech.Foundations.FiniteFragment.binaryUnion` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.enumeration_length_unique` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.exists_least_nat` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.finiteSet_iff_listFinite` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.finiteSet_iff_numeralFinite` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.finiteSubsetSizes` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.finiteSubsetSizes_represents` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.finiteSubsets` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.graph` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.graph_bijection` | theorem | propext | None in body graph |
| `Jech.Foundations.FiniteFragment.hasBijection_iff_assignment` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.inductive_infinite` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.infinite_has_finite_lists` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.infinity_equivalences_without_infinity` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.leastLimit_represents_numerals` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.length_numeralList` | theorem |  | None in body graph |
| `Jech.Foundations.FiniteFragment.listCardinality` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.listCardinality_eq` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.listFinite_of_numeralFinite` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.listSet` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.listValue` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.listValue_numeral` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.mem_binaryUnion` | theorem | propext | None in body graph |
| `Jech.Foundations.FiniteFragment.mem_listSet` | theorem | propext | None in body graph |
| `Jech.Foundations.FiniteFragment.mem_numeral` | theorem | propext | None in body graph |
| `Jech.Foundations.FiniteFragment.mem_numeralList` | theorem | propext | None in body graph |
| `Jech.Foundations.FiniteFragment.mem_singleton` | theorem | propext | None in body graph |
| `Jech.Foundations.FiniteFragment.mem_successor` | theorem | propext | None in body graph |
| `Jech.Foundations.FiniteFragment.nonzeroLimit_contains_numerals` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.numeral` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.numeralClass_set_of_bound` | theorem |  | None in body graph |
| `Jech.Foundations.FiniteFragment.numeralClass_set_of_nonzeroLimit` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.numeralFinite_iff_listFinite` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.numeralFinite_of_listFinite` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.numeralList` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.numeralList_nodup` | theorem | propext | None in body graph |
| `Jech.Foundations.FiniteFragment.numeral_injective` | theorem | propext | None in body graph |
| `Jech.Foundations.FiniteFragment.numeral_mem_iff` | theorem | propext | None in body graph |
| `Jech.Foundations.FiniteFragment.numeral_mem_inductive` | theorem |  | None in body graph |
| `Jech.Foundations.FiniteFragment.numeral_mem_of_lt` | theorem | propext | None in body graph |
| `Jech.Foundations.FiniteFragment.numeral_not_mem_self` | theorem | propext | None in body graph |
| `Jech.Foundations.FiniteFragment.numeral_ordinal` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.numeral_transitive` | theorem | propext | None in body graph |
| `Jech.Foundations.FiniteFragment.omegaClass_iff_numeral` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.orderedPair` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.orderedPair_first_injective` | theorem | propext | None in body graph |
| `Jech.Foundations.FiniteFragment.orderedPair_injective` | theorem | propext | None in body graph |
| `Jech.Foundations.FiniteFragment.ordinal_contains_all_numerals` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.ordinal_mem_of_subset_of_ne` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.ordinal_not_mem_self` | theorem |  | None in body graph |
| `Jech.Foundations.FiniteFragment.ordinal_numeral_of_no_nonzeroLimit` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.pair_eq_singleton` | theorem | propext | None in body graph |
| `Jech.Foundations.FiniteFragment.pair_mem_graph` | theorem | propext | None in body graph |
| `Jech.Foundations.FiniteFragment.represents_numerals_inductive` | theorem |  | None in body graph |
| `Jech.Foundations.FiniteFragment.represents_numerals_leastLimit` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.represents_numerals_nonzeroLimit` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.represents_numerals_ordinal` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.self_mem_successor` | theorem | propext | None in body graph |
| `Jech.Foundations.FiniteFragment.singleton` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.singleton_injective` | theorem | propext | None in body graph |
| `Jech.Foundations.FiniteFragment.subset_antisymm` | theorem |  | None in body graph |
| `Jech.Foundations.FiniteFragment.successor` | definition |  | None in body graph |
| `Jech.Foundations.FiniteFragment.successor_not_mem_self` | theorem | propext | None in body graph |
| `Jech.Foundations.FiniteFragment.successor_transitive` | theorem | propext | None in body graph |
| `Jech.Foundations.FiniteFragment.zero_mem_ordinal` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Foundations.FiniteFragment.zero_transitive` | theorem |  | None in body graph |
| `Jech.Chapter05.FieldPolynomial.AdjoinRoot.evalMap_of_root` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.AdjoinRoot.in_power_span` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.AdjoinRoot.instField` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.AdjoinRoot.isAlgebraic` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.AdjoinRoot.lift` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.AdjoinRoot.lift_injective` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.AdjoinRoot.lift_isFieldMap` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.AdjoinRoot.lift_mk` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.AdjoinRoot.lift_of` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.AdjoinRoot.lift_root` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.AdjoinRoot.lift_unique` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.AdjoinRoot.mk` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.AdjoinRoot.mk_isFieldMap` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.AdjoinRoot.mk_surjective` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.AdjoinRoot.of` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.AdjoinRoot.ofEmbedding` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.AdjoinRoot.ofList` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.AdjoinRoot.ofList_surjective` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.AdjoinRoot.of_injective` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.AdjoinRoot.of_isFieldMap` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.AdjoinRoot.root` | definition | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.AdjoinRoot.root_equation` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter05.FieldPolynomial.AdjoinRoot.root_ne_of_of_no_root` | theorem | propext, Classical.choice, Quot.sound | None in body graph |
| `Jech.Chapter07.FirstOrderSyntax.IsFormula.conj` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderSyntax.IsFormula.disj` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderSyntax.IsFormula.iff` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderSyntax.IsFormula.imp` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderSyntax.IsFormula.neg` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderSyntax.IsFormula.quantifiers` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderSyntax.IsFormula.substitute` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
| `Jech.Chapter07.FirstOrderSyntax.IsSentence.connectives` | theorem | propext, Classical.choice, Quot.sound | Documented bootstrap |
