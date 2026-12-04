import Jech.Chapter04.RealOrdinalMetricCompleteness
import Jech.Chapter04.RealOrdinalCutsBridge
import Jech.Chapter04.RealMetric

/-!
# Comparing the two real metric presentations

The two real carriers, zeros and cut arithmetic agree. Their cut
magnitudes and distances therefore agree pointwise. The bounded
distance graph is exactly the earlier Replacement graph. This
identifies balls, open families, Cauchy sequences, and convergence
in the two presentations.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, real metric displacements, p. 40.
**Statement:** Ordinal rational displacement equals the earlier difference cut.
**Proof:** Compare addition and negation on the same internal cut.
**Formalization:** The two subtraction constructors give the same lower set. -/
theorem realOrdinalSub_eq (x y : V) : realOrdinalSub x y = realSub x y := by
  rw [realOrdinalSub, realSub, realOrdinalAdd_eq, realOrdinalNeg_eq]

/-- **Source:** Jech, Chapter 4, real absolute value, p. 40.
**Statement:** The two magnitude constructions give the same cut.
**Proof:** The zero cuts agree for the sign test and the opposite cuts agree for the negative branch.
**Formalization:** The comparison is independent of the input's carrier membership. -/
theorem realOrdinalAbs_eq (x : V) : realOrdinalAbs x = realAbs x := by
  classical
  simp only [realOrdinalAbs, realAbs, realOrdinalZero_eq, realOrdinalNeg_eq]

/-- **Source:** Jech, Chapter 4, usual real distance, p. 40.
**Statement:** The ordinal rational and earlier real distances agree.
**Proof:** The corresponding displacements and magnitudes are equal.
**Formalization:** Both output distance values are actual cuts. -/
theorem realOrdinalDistance_eq (x y : V) : realOrdinalDistance x y = realDistance x y := by
  rw [realOrdinalDistance, realDistance, realOrdinalAbs_eq, realOrdinalSub_eq]

/-- **Source:** Jech, Chapter 4, usual real metric, p. 40.
**Statement:** The bounded ordinal rational metric graph equals the earlier real metric graph.
**Proof:** The distance remains in its codomain, so bounded Separation gives the
same graph as Replacement. The two assignments agree pointwise.
**Formalization:** The result is equality of the internal function graphs. -/
theorem realOrdinalMetric_eq : (realOrdinalMetric : V) = realMetric := by
  have hbound (p : V) (hp : p ∈ˢ prod (realOrdinalSet : V) realOrdinalSet) :
      realOrdinalDistance (pairFirst p) (pairSecond p) ∈ˢ (realOrdinalSet : V) := by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    rw [pairFirst_kpair, pairSecond_kpair]
    exact realOrdinalDistance_mem hx hy
  rw [realOrdinalMetric, boundedGraph_eq_graph hbound, realMetric]
  simp only [realOrdinalSet_eq_realSet, realOrdinalDistance_eq]

/-- **Source:** Jech, Chapter 4, metric balls, pp. 40–44.
**Statement:** The two real metric ball constructions give the same subsets.
**Proof:** The real carriers and distance graphs agree and both compare distance
to the radius by proper inclusion.
**Formalization:** The inputs can be arbitrary sets. -/
theorem realOrdinalMetricBall_eq (x e : V) : realOrdinalMetricBall x e = metricBall realMetric realSet x e := by
  rw [realOrdinalMetricBall, metricBall, realOrdinalSet_eq_realSet, realOrdinalMetric_eq] <;> rfl

/-- **Source:** Jech, Chapter 4, the topology of the real line, p. 40.
**Statement:** The ordinal rational metric induces the same topology as the earlier metric.
**Proof:** Its carrier, positive radii and balls agree with their earlier counterparts.
**Formalization:** The result is equality of internal open-set families. -/
theorem realOrdinalMetricTopology_eq_metricTopology :
    (realOrdinalMetricTopology : V) = metricTopology realMetric realSet := by
  apply ext
  intro U
  rw [mem_realOrdinalMetricTopology, mem_metricTopology]
  simp only [realOrdinalSet_eq_realSet, realOrdinalZero_eq, realOrdinalMetricBall_eq, RealLT]

/-- **Source:** Jech, Chapter 4, the usual real topology, p. 40.
**Statement:** The ordinal rational metric topology is the existing real topology.
**Proof:** The native metric topology equals the cut order topology, which uses
the same strict relation and carrier as the existing topology.
**Formalization:** No choice of a homeomorphism is needed for the equality of these sets. -/
theorem realOrdinalMetricTopology_eq : (realOrdinalMetricTopology : V) = realTopology := by
  rw [realOrdinalMetricTopology_eq_orderTopology, realTopology, realOrdinalSet_eq_realSet] <;> rfl

/-- **Source:** Jech, Chapter 4, internal metric axioms, pp. 40–44.
**Statement:** For any distance graph, the two real-valued metric predicates agree.
**Proof:** The value, carrier, zero and triangle-bound addition agree in each field.
**Formalization:** Both predicates concern the same graph and point carrier. -/
theorem isRealOrdinalMetricOn_iff {d X : V} : IsRealOrdinalMetricOn d X ↔ IsMetricOn d X := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, h.symmetry, ?_⟩
    · simpa only [realOrdinalSet_eq_realSet] using h.function
    · simpa only [realOrdinalZero_eq, ordinalMetricDistance, metricDistance] using h.nonnegative
    · simpa only [realOrdinalZero_eq, ordinalMetricDistance, metricDistance] using h.zero_iff
    · simpa only [realOrdinalAdd_eq, ordinalMetricDistance, metricDistance] using h.triangle
  · intro h
    refine ⟨?_, ?_, ?_, h.symmetry, ?_⟩
    · simpa only [realOrdinalSet_eq_realSet] using h.function
    · simpa only [realOrdinalZero_eq, ordinalMetricDistance, metricDistance] using h.nonnegative
    · simpa only [realOrdinalZero_eq, ordinalMetricDistance, metricDistance] using h.zero_iff
    · simpa only [realOrdinalAdd_eq, ordinalMetricDistance, metricDistance] using h.triangle

/-- **Source:** Jech, Chapter 4, metric convergence, pp. 40–44.
**Statement:** The ordinal rational convergence predicate agrees with the earlier metric convergence predicate.
**Proof:** The positive radii and distance bounds refer to the same cuts in each formula.
**Formalization:** The sequence and its proposed limit remain the same internal sets. -/
theorem realOrdinalMetricConverges_iff {d X f x : V} :
    RealOrdinalMetricConverges d X f x ↔ MetricConverges d X f x := by
  simp only [RealOrdinalMetricConverges, MetricConverges, realOrdinalSet_eq_realSet, realOrdinalZero_eq,
    ordinalMetricDistance, metricDistance, RealLT]

/-- **Source:** Jech, Chapter 4, internal Cauchy sequences, pp. 40–44.
**Statement:** The ordinal rational Cauchy predicate agrees with the earlier metric Cauchy predicate.
**Proof:** The two formulas have the same radii and evaluate the same graph at each pair of tail terms.
**Formalization:** Both formulas quantify over internal ordinal thresholds. -/
theorem isRealOrdinalCauchySequence_iff {d X f : V} :
    IsRealOrdinalCauchySequence d X f ↔ IsCauchySequence d X f := by
  simp only [IsRealOrdinalCauchySequence, IsCauchySequence, realOrdinalSet_eq_realSet, realOrdinalZero_eq,
    ordinalMetricDistance, metricDistance, RealLT]

/-- **Source:** Jech, Chapter 4, metric completeness, pp. 40–44.
**Statement:** Metric completeness agrees for the two real-carrier presentations.
**Proof:** The metric laws, Cauchy condition and convergence condition agree.
**Formalization:** The distance graph and all sequence inputs are kept fixed. -/
theorem isCompleteRealOrdinalMetric_iff {d X : V} : IsCompleteRealOrdinalMetric d X ↔ IsCompleteMetric d X := by
  simp only [IsCompleteRealOrdinalMetric, IsCompleteMetric, isRealOrdinalMetricOn_iff,
    isRealOrdinalCauchySequence_iff, realOrdinalMetricConverges_iff]

/-- **Source:** Jech, Chapter 4, the metric limit construction on the real line, p. 40.
**Statement:** The ordinal rational eventual-lower-bound set agrees with the earlier sequence bound set.
**Proof:** Both separate the real cuts satisfying the same strict tail condition.
**Formalization:** The bounded set and its subsequent supremum are the same internal objects. -/
theorem realOrdinalEventualLowerBounds_eq (f : V) : realOrdinalEventualLowerBounds f = realEventualLowerBounds f := by
  rw [realOrdinalEventualLowerBounds, realEventualLowerBounds, realOrdinalSet_eq_realSet] <;> rfl

end Jech.Chapter04
