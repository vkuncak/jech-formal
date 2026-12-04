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
