import Jech
import Jech.Foundations.UniverseFirewall
import Jech.Foundations.AxiomAudit

/-!
# Overall development acceptance audit

The root mathematical umbrella imports every implemented chapter. This audit
therefore checks the complete compiled development while the independent
Chapter 1 audit preserves that chapter's original declaration inventory.

A passed audit certifies the implemented mathematical declarations only.
The chapter progress ledger separately records material not yet formalized.
-/

#audit_jech "verification/overall-audit-report.json"

#audit_finite_fragment [
  Jech.Foundations.FiniteFragment.numeralFinite_iff_listFinite,
  Jech.Foundations.FiniteFragment.omegaClass_iff_numeral,
  Jech.Foundations.FiniteFragment.finiteSubsetSizes_represents,
  Jech.Foundations.FiniteFragment.infinity_equivalences_without_infinity
] "verification/finite-fragment-audit.json"

#audit_set_representations [
  Jech.Chapter05.FieldGraph.exists_polynomialDivision,
  Jech.Chapter05.FieldGraph.PolynomialAdjoinData.of_irreducible,
  Jech.Chapter05.FieldGraph.adjoinRoot_isAlgebraic,
  Jech.Chapter05.exists_algebraicFieldGraph_extension_with_root,
  Jech.Chapter05.fieldGraphAlgebraic_cardinalLE_finiteSequences,
  Jech.Chapter05.IsFieldGraphAlgebraic.comp,
  Jech.Chapter05.exists_fieldGraphAlgebraicClosure,
  Jech.Chapter05.fieldGraphAlgebraicClosure_isomorphic_over
] excluding [
  Jech.Chapter05.InternalField,
  Jech.Chapter05.FieldEmbedding,
  Jech.Chapter05.FieldPolynomial,
  Jech.Chapter05.FieldLaws,
  Lean.Grind.Field,
  Jech.Chapter03.finiteSequenceList,
  Jech.Chapter04.naturalValue,
  ConLeche.SetTheory.vnat,
  Nat, Int, List, Fin, Quotient
]

#audit_set_representations [
  Jech.Chapter02.pairCoordinates,
  Jech.Chapter02.exercise_2_9_ii,
  Jech.Chapter02.exercise_2_11,
  Jech.Chapter02.tupleGraph_eq_iff_sequence,
  Jech.Chapter02.mem_nfoldProdGraph,
  Jech.Chapter02.cantor_normal_form_set,
  Jech.Chapter03.finiteOrdinalSequenceCode_injective,
  Jech.Chapter03.cofinality_spec,
  Jech.Chapter04.rationalOrdinalNativeOrderedFieldGraph_valid,
  Jech.Chapter04.realOrdinalOrderedFieldGraph_valid,
  Jech.Chapter04.realOrdinalOrderedFieldGraph_operations,
  Jech.Chapter04.realOrdinalOrderedFieldGraph_complete,
  Jech.Chapter04.exercise_4_3,
  Jech.Chapter04.ennOrdinalAdd_sup,
  Jech.Chapter04.ennOrdinalSum_add,
  Jech.Chapter04.realOrdinalMetric_complete,
  Jech.Chapter04.realOrdinal_polish,
  Jech.Chapter04.ordinalLebesgueOuterValue_closedInterval,
  Jech.Chapter04.ternaryMap_continuous_ordinal,
  Jech.Chapter04.parityIndexMap_bijection,
  Jech.Chapter04.complete_orderedFieldGraph_unique_native,
  Jech.Chapter05.VectorSpaceGraph.hahnBanach_realOrdinal,
  Jech.Chapter06.rank_basic_operations_lt_add_omega,
  Jech.Chapter07.BooleanGraph.stoneRepresentation_isomorphism,
  Jech.Chapter07.BooleanGraph.completion_isCompletion,
  Jech.Chapter07.BooleanGraph.isBooleanGraph_idealQuotient,
  Jech.Chapter07.ordinalDensityZeroIdeal_isIdeal,
  Jech.Chapter07.ordinalDensitySequence_function,
  Jech.Chapter07.hasOrdinalDensityZero_iff_metricConverges,
  Jech.Chapter07.exercise_7_10,
  Jech.Chapter07.booleanCornerSequence_equations,
  Jech.Chapter08.stationaryTrace_binUnion,
  Jech.Chapter08.stationary_partition_of_cofinalityClass,
  Jech.Chapter09.ramsey_finite_colors,
  Jech.Chapter09.countable_node_recursion,
  Jech.Chapter09.theorem_9_16,
  Jech.Chapter09.exercise_9_8,
  Jech.Chapter09.exercise_9_9,
  Jech.Chapter10.ennFiniteSum_injective_directImage,
  Jech.Chapter10.ennIndexedSum_eq_ordinalSeries,
  Jech.Chapter10.ennIndexedSum_ordinal_bijection,
  Jech.Chapter10.ennFiniteSum_lower_ordinal_mul_constant,
  Jech.Chapter10.ordinalVitaliTranslateFamily_covers,
  Jech.Chapter10.ordinalDyadicTranslateFamily_infinite,
  Jech.Chapter11.ordinalPolish_complete_metric,
  Jech.Chapter11.projectiveSigma_subset,
  Jech.Chapter11.inseparable_baire_branches
] excluding [Nat, Int, Rat, List, Fin, Quotient, ConLeche.SetTheory.vnat]

#audit_set_representations [
  Jech.Chapter09.suslin_line_complete_noEndpoints,
  Jech.Chapter09.suslin_tree_normalization,
  Jech.Chapter09.suslin_tree_of_line,
  Jech.Chapter09.normal_suslin_branch_line_graph,
  Jech.Chapter09.suslin_order_graph_iff_suslin_tree_graph,
  Jech.Chapter10.sigmaSaturatedSetIdealOn_iff_quotient_ccc,
  Jech.Chapter10.nullBranchPartition,
  Jech.Chapter10.positiveSplitLevel_countable,
  Jech.Chapter10.positiveSplitLevel_child_iff,
  Jech.Chapter10.positiveSplitTree_no_uncountable_branch,
  Jech.Chapter10.positiveSplitLevel_splits_positive,
  Jech.Chapter10.countable_sequences_have_eventual_upper,
  Jech.Chapter10.continuumScale_of_listing,
  Jech.Chapter10.IsStronglyCompactCardinal.measurable,
  Jech.Chapter10.fineConeFilter_eq_generatedFilter,
  Jech.Chapter10.IsStronglyCompactCardinal.exists_fineMeasure,
  Jech.Chapter10.IsSupercompactCardinal.measurable,
  Jech.Chapter10.stronglyCompact_of_fineMeasures,
  Jech.Chapter10.IsSupercompactCardinal.stronglyCompact,
  Jech.Chapter10.countableTotalMeasureSum,
  Jech.Chapter10.rationalUnitIntervalCover,
  Jech.Chapter10.translatedUnitPieceMeasure,
  Jech.Chapter10.binaryExpansionValue_bounds,
  Jech.Chapter10.binaryExpansionPrefixes_separated,
  Jech.Chapter11.lemma_11_15,
  Jech.Chapter11.kuratowskiUlam,
  Jech.Chapter11.lemma_11_17,
  Jech.Chapter11.categoryQuotients_isomorphic
] excluding [Nat, Int, Rat, List, Fin, Quotient, ConLeche.SetTheory.vnat]

#audit_set_representations [
  Jech.Foundations.FiniteFragment.omegaClass_induction,
  Jech.Foundations.FiniteFragment.omegaClass_size_unique,
  Jech.Foundations.FiniteFragment.infinite_has_counted_subset,
  Jech.Foundations.FiniteFragment.finiteSubsetSizes_represents_omegaClass,
  Jech.Foundations.FiniteFragment.infinity_equivalences_without_infinity
] excluding [Nat, Int, Rat, List, Fin, Quotient, ConLeche]
