import Jech.Chapter04.RealOrdinalMetricBridge
import Jech.Chapter04.RealOrdinalPolish

/-!
# Comparison of the Polish-space presentations

For a fixed distance graph, the native ordinal real balls and the
earlier real metric balls have the same points. Their topology,
complete metric, and Polish space presentations therefore agree.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, metric balls, pp. 40–44.
**Statement:** The native ordinal real ball and the earlier metric ball coincide for any given distance graph.
**Proof:** Graph evaluation is the same and both strict comparisons are proper inclusion of cuts.
**Formalization:** Both balls are subsets of the same input carrier. -/
theorem ordinalMetricBall_eq_metricBall (d X x e : V) :
    ordinalMetricBall d X x e = metricBall d X x e := rfl

/-- **Source:** Jech, Chapter 4, metric topologies, pp. 40–44.
**Statement:** The native and earlier metric topologies coincide for a given carrier and distance graph.
**Proof:** Their positive radius conditions and ball membership formulas agree.
**Formalization:** The comparison is equality of internal families of subsets. -/
theorem ordinalMetricTopology_eq_metricTopology (d X : V) :
    ordinalMetricTopology d X = metricTopology d X := by
  apply ext
  intro U
  rw [mem_ordinalMetricTopology, mem_metricTopology]
  simp only [realOrdinalSet_eq_realSet, realOrdinalZero_eq, ordinalMetricBall_eq_metricBall, RealLT]

/-- **Source:** Jech, Chapter 4, Definition 4.12 of Polish space, p. 44.
**Statement:** The native and earlier Polish predicates are equivalent on each topology and carrier.
**Proof:** For the same metric graph, completeness and the induced topology agree.
**Formalization:** The witness carriers and homeomorphism graphs are preserved by the comparison. -/
theorem isRealOrdinalPolishSpace_iff {T X : V} : IsRealOrdinalPolishSpace T X ↔ IsPolishSpace T X := by
  simp only [IsRealOrdinalPolishSpace, IsPolishSpace, isCompleteRealOrdinalMetric_iff,
    ordinalMetricTopology_eq_metricTopology]

/-- **Source:** Jech, Chapter 4, the real line as a Polish space, p. 44.
**Statement:** The constructed ordinal real line satisfies the existing Polish-space predicate.
**Proof:** Apply the exact comparison to its native Polish proof.
**Formalization:** The metric, topology and carrier come from the ordinal real line. -/
theorem realOrdinal_isPolishSpace : IsPolishSpace (realOrdinalMetricTopology : V) realOrdinalSet :=
  isRealOrdinalPolishSpace_iff.mp realOrdinal_polish

end Jech.Chapter04
