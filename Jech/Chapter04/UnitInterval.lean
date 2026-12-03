import Jech.Chapter04.BoundedMetrics
import Jech.Chapter04.ClosedIntervals

/-!
# The unit interval as a Polish space

## Keeping the endpoints

The unit interval $[0,1]$ is the set of real cuts between zero and
one, including both endpoints. Its topology is the subspace topology
in the real line, and its metric is the restriction of the usual
absolute-difference metric. In particular, a neighborhood of zero in
this space may be one-sided. It is the trace of an ordinary open real
neighborhood, rather than an open interval with both endpoints inside
the unit interval.

The interval is closed in the real line. A point below zero has an
open neighborhood lying below zero, and a point above one has an
open neighborhood lying above one. Completeness therefore passes
from the real metric to the restricted metric. Rational points of
the interval form a countable dense subset, so this gives one of
the concrete Polish spaces listed after Definition 4.12.

<details class="proof" markdown="1">
<summary>Proof of completeness and separability</summary>

A Cauchy sequence in the interval has a real limit by completeness of
the real line. Closedness keeps this limit between zero and one, and
the restricted distances are the same distances, so the sequence also
converges in the interval metric.

For density, let $x\in[0,1]$ and let $\varepsilon>0$. If $x=1$,
the rational point one itself lies in the requested ball. Otherwise
choose a rational strictly between $x$ and
$\min\{1,x+\varepsilon\}$. It remains in the interval and is less
than $\varepsilon$ away from $x$. The countability bound is inherited
from the canonical rational image. This argument supplies local
witnesses and does not choose an enumeration for an arbitrary family.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, Polish-space examples after Definition 4.12, p.44.
**Definition:** The unit interval consists of the real cuts between zero and one.
**Rationale:** Both endpoints are included.
**Formalization:** Separation forms an actual subset of the constructed real carrier. -/
noncomputable def unitInterval : V :=
  sep realSet (fun x => realZero ⊆ˢ x ∧ x ⊆ˢ realOne)

/-- **Source:** Jech, Chapter 4, unit-interval carrier, p.44.
**Statement:** Unit-interval membership is real membership with the two non-strict bounds.
**Proof:** Unfold Separation.
**Formalization:** Real comparison is the established inclusion order on cuts. -/
theorem mem_unitInterval {x : V} :
    x ∈ˢ unitInterval ↔ x ∈ˢ realSet ∧ realZero ⊆ˢ x ∧ x ⊆ˢ realOne := mem_sep

/-- **Source:** Jech, Chapter 4, unit-interval carrier, p.44.
**Statement:** The unit interval is a subset of the real carrier.
**Proof:** Use the carrier clause in membership.
**Formalization:** Supplies the exact subset used when restricting the metric and topology. -/
theorem unitInterval_subset : (unitInterval : V) ⊆ˢ realSet :=
  fun _ hx => (mem_unitInterval.mp hx).1

/-- **Source:** Jech, Chapter 4, the endpoints of the unit interval, p.44.
**Statement:** Zero and one belong to the unit interval.
**Proof:** Use reflexivity and the proved inequality zero less than one.
**Formalization:** The endpoints are the actual principal real cuts. -/
theorem unitInterval_zero_one :
    (realZero : V) ∈ˢ unitInterval ∧ (realOne : V) ∈ˢ unitInterval :=
  ⟨mem_unitInterval.mpr ⟨real_zero_one_mem.1, Subset.refl _, realZero_lt_one.1⟩,
    mem_unitInterval.mpr ⟨real_zero_one_mem.2, realZero_lt_one.1, Subset.refl _⟩⟩

/-- **Source:** Jech, Chapter 4, closed-interval notation in the Polish examples, p.44.
**Statement:** The unit carrier is exactly the earlier closed order interval from zero to one.
**Proof:** In the real order, non-strict comparison is precisely cut inclusion.
**Formalization:** Connects the explicit carrier to the existing interval convention. -/
theorem unitInterval_eq_closedOrderInterval :
    (unitInterval : V) = closedOrderInterval RealLT realSet realZero realOne := by
  apply ext
  intro x
  rw [mem_unitInterval, mem_closedOrderInterval]
  constructor
  · rintro ⟨hx, h0x, hx1⟩
    have hl := cut_le_iff.mpr h0x
    have hr := cut_le_iff.mpr hx1
    exact ⟨hx, hl.elim Or.inr Or.inl, hr.elim Or.inr Or.inl⟩
  · rintro ⟨hx, hl, hr⟩
    refine ⟨hx, ?_, ?_⟩
    · exact hl.elim (fun h => h.1) (fun h => h ▸ Subset.refl _)
    · exact hr.elim (fun h => h.1) (fun h => h ▸ Subset.refl _)

/-- **Source:** Jech, Chapter 4, the unit interval as a closed real subspace, p.44.
**Statement:** The unit interval is closed in the real topology.
**Proof:** Each point outside it has an interval neighborhood wholly below zero or above one.
**Formalization:** This proves closedness of the exact internal interval carrier. -/
theorem unitInterval_closed : IsClosed (realTopology : V) realSet unitInterval := by
  classical
  refine ⟨unitInterval_subset, ?_⟩
  apply real_topology.open_of_local
  intro x hx
  obtain ⟨hxR, hxout⟩ := mem_diff.mp hx
  have hout : RealLT x realZero ∨ RealLT realOne x := by
    by_cases h0x : (realZero : V) ⊆ˢ x
    · have hn : ¬ x ⊆ˢ (realOne : V) :=
        fun hx1 => hxout (mem_unitInterval.mpr ⟨hxR, h0x, hx1⟩)
      rcases real_subset_total hxR real_zero_one_mem.2 with hx1 | h1x
      · exact False.elim (hn hx1)
      · exact Or.inr ⟨h1x, fun he => hn (he ▸ Subset.refl _)⟩
    · rcases real_subset_total hxR real_zero_one_mem.1 with hx0 | h0x'
      · exact Or.inl ⟨hx0, fun he => h0x (he ▸ Subset.refl _)⟩
      · exact False.elim (h0x h0x')
  rcases hout with hx0 | h1x
  · obtain ⟨a, ha, hax⟩ := real_noEndpoints.below x hxR
    refine ⟨orderInterval RealLT realSet a realZero,
      (intervals_basis_orderTopology real_dense real_noEndpoints).1 _
        (mem_intervalBasis.mpr ⟨a, ha, realZero, real_zero_one_mem.1, rfl⟩),
      mem_orderInterval.mpr ⟨hxR, hax, hx0⟩, ?_⟩
    intro y hy
    obtain ⟨hyR, _, hy0⟩ := mem_orderInterval.mp hy
    refine mem_diff.mpr ⟨hyR, ?_⟩
    intro hyI
    exact hy0.2 (Subset.antisymm hy0.1 (mem_unitInterval.mp hyI).2.1)
  · obtain ⟨b, hb, hxb⟩ := real_noEndpoints.above x hxR
    refine ⟨orderInterval RealLT realSet realOne b,
      (intervals_basis_orderTopology real_dense real_noEndpoints).1 _
        (mem_intervalBasis.mpr ⟨realOne, real_zero_one_mem.2, b, hb, rfl⟩),
      mem_orderInterval.mpr ⟨hxR, h1x, hxb⟩, ?_⟩
    intro y hy
    obtain ⟨hyR, h1y, _⟩ := mem_orderInterval.mp hy
    refine mem_diff.mpr ⟨hyR, ?_⟩
    intro hyI
    exact h1y.2 (Subset.antisymm h1y.1 (mem_unitInterval.mp hyI).2.2)

/-- **Source:** Jech, Chapter 4, the usual unit-interval topology, p.44.
**Definition:** Give the unit interval the subspace topology inherited from the real line.
**Rationale:** Endpoint neighborhoods are traces of open real neighborhoods.
**Formalization:** This is an actual internal family of subsets of the interval. -/
noncomputable def unitIntervalTopology : V := subspaceTopology realTopology unitInterval

/-- **Source:** Jech, Chapter 4, the usual unit-interval metric, p.44.
**Definition:** Restrict the absolute-difference real metric to the unit interval.
**Rationale:** Distances between retained points stay unchanged.
**Formalization:** The existing distance graph is restricted to the interval square. -/
noncomputable def unitIntervalMetric : V := restrictedMetric realMetric unitInterval

/-- **Source:** Jech, Chapter 4, unit-interval metric laws, p.44.
**Statement:** The restricted distance graph is a metric on the unit interval.
**Proof:** Restrict the proved real metric to its actual subset.
**Formalization:** Includes exact graph domain and real-valuedness. -/
theorem unitInterval_metric : IsMetricOn (unitIntervalMetric : V) unitInterval :=
  restrictedMetric_isMetric real_metric unitInterval_subset

/-- **Source:** Jech, Chapter 4, metric compatibility on the unit interval, p.44.
**Statement:** The interval metric induces exactly its stated subspace topology.
**Proof:** Restricted metrics induce subspace topologies, and the real metric induces the real topology.
**Formalization:** Establishes equality of the two internal open-set families. -/
theorem unitIntervalMetric_topology :
    metricTopology (unitIntervalMetric : V) unitInterval = unitIntervalTopology := by
  rw [unitIntervalMetric, restrictedMetric_topology real_metric unitInterval_subset,
    realMetric_topology]
  rfl

/-- **Source:** Jech, Chapter 4, unit-interval topology, p.44.
**Statement:** The stated unit-interval open-set family is a topology.
**Proof:** It is the subspace topology of the real topology.
**Formalization:** Retains both endpoints as ordinary carrier points. -/
theorem unitInterval_isTopology : IsTopologyOn (unitIntervalTopology : V) unitInterval :=
  subspaceTopology_isTopology real_topology unitInterval_subset

/-- **Source:** Jech, Chapter 4, unit-interval completeness, p.44.
**Statement:** The usual interval metric is complete.
**Proof:** The interval is a closed subset of the complete real metric space.
**Formalization:** Completeness quantifies over internal interval-valued sequence graphs. -/
theorem unitIntervalMetric_complete : IsCompleteMetric (unitIntervalMetric : V) unitInterval := by
  apply restrictedMetric_complete realMetric_complete
  rw [realMetric_topology]
  exact unitInterval_closed

/-- **Source:** Jech, Chapter 4, absolute differences in interval estimates, p.44.
**Statement:** When x is at most y, their distance is y minus x.
**Proof:** Reverse the distance and use nonnegativity of the difference.
**Formalization:** This is an identity of the already constructed real operations. -/
theorem realDistance_of_subset {x y : V} (hx : x ∈ˢ realSet) (hy : y ∈ˢ realSet)
    (hxy : x ⊆ˢ y) : realDistance x y = realSub y x := by
  rw [realDistance_symmetry hx hy, realDistance,
    realAbs_of_nonneg ((realSub_nonneg_iff hy hx).mpr hxy)]

/-- **Source:** Jech, Chapter 4, unit-interval diameter bound, pp.44–45.
**Statement:** Any two points of the unit interval are at distance at most one.
**Proof:** Each signed difference is at most one because the minuend is at most one
and the subtrahend is nonnegative; absolute value is bounded by the same number.
**Formalization:** This supplies the coordinate bound for the later Hilbert-cube metric. -/
theorem unitInterval_distance_bound {x y : V} (hx : x ∈ˢ unitInterval)
    (hy : y ∈ˢ unitInterval) : realDistance x y ⊆ˢ realOne := by
  obtain ⟨hxR, hx0, hx1⟩ := mem_unitInterval.mp hx
  obtain ⟨hyR, hy0, hy1⟩ := mem_unitInterval.mp hy
  have hnegx := realNeg_mono hx0
  have hnegy := realNeg_mono hy0
  rw [realNeg_zero] at hnegx hnegy
  have hxy := realAdd_mono hx1 hnegy
  have hyx := realAdd_mono hy1 hnegx
  rw [realAdd_zero real_zero_one_mem.2] at hxy hyx
  apply (realAbs_le_iff (realSub_mem_realSet hxR hyR)).mpr
  refine ⟨hxy, ?_⟩
  rw [realNeg_sub hxR hyR]
  exact hyx

/-- **Source:** Jech, Chapter 4, rational approximations in the unit interval, p.44.
**Statement:** Every positive-radius ball about an interval point contains a rational interval point.
**Proof:** At one use the endpoint itself; elsewhere use rational density between
the point and the smaller of one and the point plus the radius.
**Formalization:** The approximation is a member of the exact rational image in the real carrier. -/
theorem unitInterval_rational_approximation {x e : V} (hx : x ∈ˢ unitInterval)
    (he : e ∈ˢ realSet) (hep : RealLT realZero e) :
    ∃ q, q ∈ˢ inter unitInterval rationalRealImage ∧ RealLT (realDistance x q) e := by
  classical
  obtain ⟨hxR, hx0, hx1⟩ := mem_unitInterval.mp hx
  by_cases hxone : x = (realOne : V)
  · subst x
    refine ⟨realOne, mem_inter.mpr ⟨unitInterval_zero_one.2, ?_⟩, ?_⟩
    · exact mem_image.mpr ⟨rationalCode 1, rationalCode_mem 1, rfl⟩
    · have hself := (real_metric (V := V)).self_distance real_zero_one_mem.2
      rw [metricDistance_realMetric real_zero_one_mem.2 real_zero_one_mem.2] at hself
      rw [hself]
      exact hep
  · have hxlt : RealLT x realOne := ⟨hx1, hxone⟩
    have hplus := realAdd_lt_add_left real_zero_one_mem.1 he hxR hep
    rw [realAdd_zero hxR] at hplus
    have hupper : RealLT x (realMin realOne (realAdd x e)) := by
      rcases real_subset_total real_zero_one_mem.2 (realAdd_mem_realSet hxR he) with h | h
      · rw [realMin_eq_left h]
        exact hxlt
      · rw [realMin_eq_right h]
        exact hplus
    obtain ⟨q, hq, hxq, hqu⟩ := rationalRealImage_dense.2 x hxR _
      (realMin_mem real_zero_one_mem.2 (realAdd_mem_realSet hxR he)) hupper
    have hqR := rationalRealImage_dense.1 q hq
    refine ⟨q, mem_inter.mpr ⟨mem_unitInterval.mpr
      ⟨hqR, Subset.trans hx0 hxq.1, Subset.trans hqu.1 (realMin_le_left _ _)⟩, hq⟩, ?_⟩
    rw [realDistance_of_subset hxR hqR hxq.1]
    apply (realSub_lt_iff_add hqR hxR he).mpr
    rw [realAdd_comm e x]
    exact hqu.of_lt_of_subset (realMin_le_right _ _)

/-- **Source:** Jech, Chapter 4, separability of the unit interval, p.44.
**Statement:** The rational interval points are dense in the interval metric topology.
**Proof:** Refine a nonempty open set to a ball at one of its points and use the rational approximation.
**Formalization:** Density uses an actual internal intersection carrier. -/
theorem unitInterval_rationals_dense :
    IsTopologicallyDense (metricTopology (unitIntervalMetric : V) unitInterval)
      unitInterval (inter unitInterval rationalRealImage) := by
  refine ⟨inter_subset_left _ _, ?_⟩
  intro U hU hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨hUI, hlocal⟩ := mem_metricTopology.mp hU
  obtain ⟨e, he, hep, hball⟩ := hlocal x hx
  obtain ⟨q, hq, hdist⟩ := unitInterval_rational_approximation (hUI x hx) he hep
  refine ⟨q, hball q (mem_metricBall.mpr ⟨(mem_inter.mp hq).1, ?_⟩), hq⟩
  rw [unitIntervalMetric, metricDistance_restricted real_metric unitInterval_subset
    (hUI x hx) (mem_inter.mp hq).1,
    metricDistance_realMetric (unitInterval_subset x (hUI x hx))
      (unitInterval_subset q (mem_inter.mp hq).1)]
  exact hdist

/-- **Source:** Jech, Chapter 4, separable unit-interval metric, p.44.
**Statement:** The usual metric on the unit interval is separable.
**Proof:** Its dense rational points are a subset of the countable rational image.
**Formalization:** No arbitrary subspace-separability assertion is used. -/
theorem unitIntervalMetric_separable : IsSeparableMetric (unitIntervalMetric : V) unitInterval :=
  ⟨unitInterval_metric, inter unitInterval rationalRealImage, unitInterval_rationals_dense,
    atMostCountable_subset (Or.inr rationalRealImage_countable) (inter_subset_right _ _)⟩

/-- **Source:** Jech, Chapter 4, Polish examples after Definition 4.12, p.44.
**Statement:** The closed unit interval with its usual subspace topology is Polish.
**Proof:** Its explicitly given compatible metric is complete and separable.
**Formalization:** Gives a Polish presentation on the same internal interval carrier. -/
theorem unitInterval_polish : IsPolishSpace (unitIntervalTopology : V) unitInterval := by
  rw [← unitIntervalMetric_topology]
  exact complete_separable_metric_isPolish unitIntervalMetric_complete unitIntervalMetric_separable.2

end Jech.Chapter04
