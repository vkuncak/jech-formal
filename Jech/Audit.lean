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
