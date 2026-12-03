import Jech.Chapter01.Chapter01
import Jech.Foundations.UniverseFirewall
import Jech.Foundations.AxiomAudit

/-!
# Chapter 1 acceptance audit

Build this independently with `lake build Jech.Chapter01.Audit`.
The project default also builds it. No mathematical module imports it.
The exhaustive report is supplemented by readable checks of representative
results and all logical implications in the final two exercises.
-/

#check Jech.Chapter01.ordered_pair_eq_iff
#check Jech.Chapter01.Formula
#check Jech.Foundations.replacement_for_functional_relation
#check Jech.Chapter01.choice_function_exists
#check Jech.Chapter01.quotient_isPartition
#check Jech.Chapter01.finiteSet_iff_tFinite

#print axioms Jech.Chapter01.russell_no_set
#print axioms Jech.Chapter01.ordered_pair_eq_iff
#print axioms Jech.Foundations.replacement_for_functional_relation
#print axioms Jech.Chapter01.choice_function_exists
#print axioms Jech.Chapter01.quotient_isPartition
#print axioms Jech.Chapter01.omega_subset_has_minimal
#print axioms Jech.Chapter01.finiteSet_tFinite
#print axioms Jech.Chapter01.infiniteSet_not_tFinite
#print axioms Jech.Chapter01.separation_from_replacement
#print axioms Jech.Chapter01.union_of_weak_union
#print axioms Jech.Chapter01.power_of_weak_power
#print axioms Jech.Chapter01.replacement_of_weak_replacement

#audit_jech "verification/audit-report.json"
