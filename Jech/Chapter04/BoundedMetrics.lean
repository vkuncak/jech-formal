import Jech.Chapter04.MetricConstructions
import Jech.Chapter04.DyadicRadii

/-!
# Bounding a metric without changing the space

## Distances for coordinates in the unit interval

The hint to Exercise 4.20 sends a point to its distances from a
countable dense sequence. Those coordinates must belong to $[0,1]$
if their target is the Hilbert cube. An arbitrary compatible complete
metric need not have this bound, so we first replace it by
$$d_b(x,y)=\min\{d(x,y),1\}.$$

This changes only distances of size greater than one. Balls with
radius at most one remain exactly the same. The topology, convergent
sequences, and Cauchy sequences therefore remain unchanged, as does
completeness. The construction works on the same carrier and its
distance function is again an actual internal graph.

For the real-cut representation, taking the minimum of two reals is
simply intersecting their lower cuts. Inclusion comparison tells us
which cut is smaller, and also proves that the intersection is itself
a real cut.

<details class="proof" markdown="1">
<summary>Proof of the metric and completeness claims</summary>

Nonnegativity, symmetry, and separation follow from the corresponding
properties of the original metric and from $1>0$. For the triangle
inequality, if both distances on the proposed detour are at most one,
use the original triangle inequality. If either distance is at least
one, the truncated detour has length at least one, which already
bounds every truncated direct distance.

For a radius $0<\varepsilon\le1$, truncating a distance below one
does not change whether it is strictly below $\varepsilon$. Every
positive radius can be replaced by its minimum with one. The local
definitions of openness, convergence, and the Cauchy condition thus
give equivalences in both directions. Their equivalence transfers
completeness without selecting any new limits.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, bounded-metric normalization for Exercise 4.20, p.45.
**Definition:** The minimum of two real cuts is their intersection.
**Rationale:** Real order is inclusion of lower cuts.
**Formalization:** The operation is an existing internal set construction. -/
noncomputable def realMin (x y : V) : V := inter x y

/-- **Source:** Jech, Chapter 4, bounded-metric prerequisite, p.45.
**Statement:** If the first real cut is below the second, their minimum is the first.
**Proof:** Intersecting a subset with its superset does not change it.
**Formalization:** This set identity needs only inclusion. -/
theorem realMin_eq_left {x y : V} (hxy : x ⊆ˢ y) : realMin x y = x := by
  apply ext
  intro z
  exact ⟨fun hz => (mem_inter.mp hz).1, fun hz => mem_inter.mpr ⟨hz, hxy z hz⟩⟩

/-- **Source:** Jech, Chapter 4, bounded-metric prerequisite, p.45.
**Statement:** If the second real cut is below the first, their minimum is the second.
**Proof:** Use the two intersection membership conditions.
**Formalization:** Retains the exact cut rather than an order-equivalent representative. -/
theorem realMin_eq_right {x y : V} (hyx : y ⊆ˢ x) : realMin x y = y := by
  apply ext
  intro z
  exact ⟨fun hz => (mem_inter.mp hz).2, fun hz => mem_inter.mpr ⟨hyx z hz, hz⟩⟩

/-- **Source:** Jech, Chapter 4, real minimum used for metric truncation, p.45.
**Statement:** The minimum of two reals is a real.
**Proof:** Real cuts are comparable, and the intersection is the smaller cut.
**Formalization:** Establishes closure of the explicit internal operation. -/
theorem realMin_mem {x y : V} (hx : x ∈ˢ realSet) (hy : y ∈ˢ realSet) :
    realMin x y ∈ˢ realSet := by
  rcases real_subset_total hx hy with hxy | hyx
  · rw [realMin_eq_left hxy]
    exact hx
  · rw [realMin_eq_right hyx]
    exact hy

/-- **Source:** Jech, Chapter 4, minimum estimates for bounded metrics, p.45.
**Statement:** The minimum is below its first argument.
**Proof:** Use the first intersection membership condition.
**Formalization:** Inequality is internal cut inclusion. -/
theorem realMin_le_left (x y : V) : realMin x y ⊆ˢ x := inter_subset_left x y

/-- **Source:** Jech, Chapter 4, minimum estimates for bounded metrics, p.45.
**Statement:** The minimum is below its second argument.
**Proof:** Use the second intersection membership condition.
**Formalization:** Inequality is internal cut inclusion. -/
theorem realMin_le_right (x y : V) : realMin x y ⊆ˢ y := inter_subset_right x y

/-- **Source:** Jech, Chapter 4, minimum estimates for bounded metrics, p.45.
**Statement:** A common lower bound of two reals is below their minimum.
**Proof:** Its members belong to both cuts.
**Formalization:** The statement is also valid for arbitrary internal sets. -/
theorem realMin_lower_bound {x y z : V} (hzx : z ⊆ˢ x) (hzy : z ⊆ˢ y) :
    z ⊆ˢ realMin x y := fun a ha => mem_inter.mpr ⟨hzx a ha, hzy a ha⟩

/-- **Source:** Jech, Chapter 4, positive radii under metric truncation, p.45.
**Statement:** The minimum of two positive reals is positive.
**Proof:** It equals one of the two positive reals.
**Formalization:** The hypotheses include real-carrier membership. -/
theorem realMin_pos {x y : V} (hx : x ∈ˢ realSet) (hy : y ∈ˢ realSet)
    (hxp : RealLT realZero x) (hyp : RealLT realZero y) :
    RealLT realZero (realMin x y) := by
  rcases real_subset_total hx hy with hxy | hyx
  · rw [realMin_eq_left hxy]
    exact hxp
  · rw [realMin_eq_right hyx]
    exact hyp

/-- **Source:** Jech, Chapter 4, unchanged small-radius comparisons, p.45.
**Statement:** Below a threshold no larger than the cap, truncation preserves strict comparison.
**Proof:** Compare the two cuts; if the cap is the minimum, a strict comparison
past the cap is impossible under the threshold hypothesis.
**Formalization:** This is the exact estimate later used for balls and Cauchy tails. -/
theorem realMin_lt_iff {x cap e : V} (hx : x ∈ˢ realSet) (hc : cap ∈ˢ realSet)
    (hec : e ⊆ˢ cap) : RealLT (realMin x cap) e ↔ RealLT x e := by
  rcases real_subset_total hx hc with hxc | hcx
  · rw [realMin_eq_left hxc]
  · rw [realMin_eq_right hcx]
    constructor
    · intro h
      exact False.elim (h.2 (Subset.antisymm h.1 hec))
    · intro h
      exact RealLT.of_subset_of_lt hcx h

private theorem real_le_add_nonneg_right {a b : V} (ha : a ∈ˢ realSet)
    (hb : realZero ⊆ˢ b) : a ⊆ˢ realAdd a b := by
  have h := realAdd_mono (Subset.refl a) hb
  rw [realAdd_zero ha] at h
  exact h

private theorem real_le_add_nonneg_left {a b : V} (hb : b ∈ˢ realSet)
    (ha : realZero ⊆ˢ a) : b ⊆ˢ realAdd a b := by
  rw [realAdd_comm]
  exact real_le_add_nonneg_right hb ha

/-- **Source:** Jech, Chapter 4, bounded metric required by Exercise 4.20, p.45.
**Definition:** Cap the original distance at one on the same carrier square.
**Rationale:** Distance-coordinate maps will then take values in the unit interval.
**Formalization:** Replacement forms an actual real-valued internal distance graph. -/
noncomputable def boundedMetric (d X : V) : V :=
  graph (prod X X) (fun p => realMin (metricDistance d (pairFirst p) (pairSecond p)) realOne)

/-- **Source:** Jech, Chapter 4, exact bounded-distance formula, p.45.
**Statement:** The bounded metric evaluates to the minimum of the original distance and one.
**Proof:** Evaluate its graph at a carrier pair.
**Formalization:** The domain hypotheses keep totalized off-carrier values irrelevant. -/
theorem metricDistance_bounded {d X x y : V} (hx : x ∈ˢ X) (hy : y ∈ˢ X) :
    metricDistance (boundedMetric d X) x y = realMin (metricDistance d x y) realOne := by
  rw [metricDistance, boundedMetric, value_graph_on _ _ (kpair_mem_prod.mpr ⟨hx, hy⟩),
    pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, bounded-distance estimates, p.45.
**Statement:** The new distance is at most the original distance and at most one.
**Proof:** The minimum is below each of its arguments.
**Formalization:** Both estimates concern the values of the internal metric graphs. -/
theorem boundedMetric_bounds {d X x y : V} (hx : x ∈ˢ X) (hy : y ∈ˢ X) :
    metricDistance (boundedMetric d X) x y ⊆ˢ metricDistance d x y ∧
      metricDistance (boundedMetric d X) x y ⊆ˢ realOne := by
  rw [metricDistance_bounded hx hy]
  exact ⟨realMin_le_left _ _, realMin_le_right _ _⟩

/-- **Source:** Jech, Chapter 4, bounded-metric normalization, p.45.
**Statement:** Capping a metric at one produces a metric on the same carrier.
**Proof:** The small-detour case uses the original triangle inequality;
if either detour distance is capped, the detour already bounds every new distance.
**Formalization:** Proves all metric laws for the new internal graph. -/
theorem boundedMetric_isMetric {d X : V} (hd : IsMetricOn d X) :
    IsMetricOn (boundedMetric d X) X := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply graph_isFunctionFrom
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    simp only [pairFirst_kpair, pairSecond_kpair]
    exact realMin_mem (hd.distance_mem hx hy) real_zero_one_mem.2
  · intro x hx y hy
    rw [metricDistance_bounded hx hy]
    exact realMin_lower_bound (hd.nonnegative x hx y hy) realZero_lt_one.1
  · intro x hx y hy
    rw [metricDistance_bounded hx hy]
    constructor
    · intro he
      rcases real_subset_total (hd.distance_mem hx hy) real_zero_one_mem.2 with h | h
      · rw [realMin_eq_left h] at he
        exact (hd.zero_iff x hx y hy).mp he
      · rw [realMin_eq_right h] at he
        exact False.elim (realZero_lt_one.2 he.symm)
    · intro he
      rw [(hd.zero_iff x hx y hy).mpr he, realMin_eq_left realZero_lt_one.1]
  · intro x hx y hy
    rw [metricDistance_bounded hx hy, metricDistance_bounded hy hx, hd.symmetry x hx y hy]
  · intro x hx y hy z hz
    rw [metricDistance_bounded hx hz, metricDistance_bounded hx hy,
      metricDistance_bounded hy hz]
    rcases real_subset_total (hd.distance_mem hx hy) real_zero_one_mem.2 with hxy | hxy
    · rw [realMin_eq_left hxy]
      rcases real_subset_total (hd.distance_mem hy hz) real_zero_one_mem.2 with hyz | hyz
      · rw [realMin_eq_left hyz]
        exact Subset.trans (realMin_le_left _ _) (hd.triangle x hx y hy z hz)
      · rw [realMin_eq_right hyz]
        exact Subset.trans (realMin_le_right _ _)
          (real_le_add_nonneg_left real_zero_one_mem.2 (hd.nonnegative x hx y hy))
    · rw [realMin_eq_right hxy]
      exact Subset.trans (realMin_le_right _ _)
        (real_le_add_nonneg_right real_zero_one_mem.2
          (realMin_lower_bound (hd.nonnegative y hy z hz) realZero_lt_one.1))

/-- **Source:** Jech, Chapter 4, equivalence of bounded and original metrics, p.45.
**Statement:** A radius at most one gives exactly the same strict distance comparison in both metrics.
**Proof:** Evaluate the new distance and apply the minimum comparison law.
**Formalization:** States both directions, including the radius-one boundary. -/
theorem boundedMetric_lt_iff {d X x y e : V} (hd : IsMetricOn d X)
    (hx : x ∈ˢ X) (hy : y ∈ˢ X) (he : e ⊆ˢ realOne) :
    RealLT (metricDistance (boundedMetric d X) x y) e ↔
      RealLT (metricDistance d x y) e := by
  rw [metricDistance_bounded hx hy]
  exact realMin_lt_iff (hd.distance_mem hx hy) real_zero_one_mem.2 he

/-- **Source:** Jech, Chapter 4, unchanged small balls under truncation, p.45.
**Statement:** Balls of radius at most one are identical in the two metrics.
**Proof:** Apply the exact strict-distance equivalence to each carrier point.
**Formalization:** This is equality of actual internal ball sets. -/
theorem boundedMetric_ball {d X x e : V} (hd : IsMetricOn d X)
    (hx : x ∈ˢ X) (he : e ⊆ˢ realOne) :
    metricBall (boundedMetric d X) X x e = metricBall d X x e := by
  apply ext
  intro y
  rw [mem_metricBall, mem_metricBall]
  exact ⟨fun h => ⟨h.1, (boundedMetric_lt_iff hd hx h.1 he).mp h.2⟩,
    fun h => ⟨h.1, (boundedMetric_lt_iff hd hx h.1 he).mpr h.2⟩⟩

/-- **Source:** Jech, Chapter 4, compatible bounded metric in Exercise 4.20, p.45.
**Statement:** The bounded metric induces exactly the original topology.
**Proof:** Original balls lie in bounded-metric balls of the same radius;
in the other direction first reduce the radius to its minimum with one.
**Formalization:** Equality of open-set families verifies compatibility on the unchanged carrier. -/
theorem boundedMetric_topology {d X : V} (hd : IsMetricOn d X) :
    metricTopology (boundedMetric d X) X = metricTopology d X := by
  apply ext
  intro U
  rw [mem_metricTopology, mem_metricTopology]
  constructor
  · rintro ⟨hUX, hU⟩
    refine ⟨hUX, ?_⟩
    intro x hx
    obtain ⟨e, he, hep, hball⟩ := hU x hx
    refine ⟨e, he, hep, ?_⟩
    intro y hy
    obtain ⟨hyX, hdist⟩ := mem_metricBall.mp hy
    apply hball y
    exact mem_metricBall.mpr ⟨hyX,
      RealLT.of_subset_of_lt (boundedMetric_bounds (hUX x hx) hyX).1 hdist⟩
  · rintro ⟨hUX, hU⟩
    refine ⟨hUX, ?_⟩
    intro x hx
    obtain ⟨e, he, hep, hball⟩ := hU x hx
    refine ⟨realMin e realOne, realMin_mem he real_zero_one_mem.2,
      realMin_pos he real_zero_one_mem.2 hep realZero_lt_one, ?_⟩
    rw [boundedMetric_ball hd (hUX x hx) (realMin_le_right _ _)]
    exact Subset.trans (metricBall_mono (realMin_le_left _ _)) hball

/-- **Source:** Jech, Chapter 4, complete bounded metric for Exercise 4.20, p.45.
**Statement:** A sequence converges to a point in the bounded metric exactly
when it converges to that same point in the original metric.
**Proof:** Reduce radii to at most one in one direction and use that capping
only decreases distance in the other.
**Formalization:** The sequence graph, limit point, and internal natural tail indices are unchanged. -/
theorem boundedMetric_converges_iff {d X f x : V} (hd : IsMetricOn d X) :
    MetricConverges (boundedMetric d X) X f x ↔ MetricConverges d X f x := by
  constructor
  · rintro ⟨hf, hx, hlim⟩
    refine ⟨hf, hx, ?_⟩
    intro e he hep
    have hmin := realMin_pos he real_zero_one_mem.2 hep realZero_lt_one
    obtain ⟨N, hN, htail⟩ := hlim (realMin e realOne)
      (realMin_mem he real_zero_one_mem.2) hmin
    refine ⟨N, hN, ?_⟩
    intro n hn hNn
    have h := (boundedMetric_lt_iff hd (function_value_mem hf hn) hx
      (realMin_le_right _ _)).mp (htail n hn hNn)
    exact h.of_lt_of_subset (realMin_le_left _ _)
  · rintro ⟨hf, hx, hlim⟩
    refine ⟨hf, hx, ?_⟩
    intro e he hep
    obtain ⟨N, hN, htail⟩ := hlim e he hep
    refine ⟨N, hN, ?_⟩
    intro n hn hNn
    exact RealLT.of_subset_of_lt (boundedMetric_bounds (function_value_mem hf hn) hx).1
      (htail n hn hNn)

/-- **Source:** Jech, Chapter 4, complete bounded metric for Exercise 4.20, p.45.
**Statement:** The two metrics have exactly the same internal Cauchy sequences.
**Proof:** Use the unchanged comparisons below radius one and shrink any larger radius.
**Formalization:** Neither direction chooses a sequence or a limit; it transforms tail witnesses. -/
theorem boundedMetric_cauchy_iff {d X f : V} (hd : IsMetricOn d X) :
    IsCauchySequence (boundedMetric d X) X f ↔ IsCauchySequence d X f := by
  constructor
  · rintro ⟨hf, hc⟩
    refine ⟨hf, ?_⟩
    intro e he hep
    obtain ⟨N, hN, htail⟩ := hc (realMin e realOne)
      (realMin_mem he real_zero_one_mem.2)
      (realMin_pos he real_zero_one_mem.2 hep realZero_lt_one)
    refine ⟨N, hN, ?_⟩
    intro m hm hNm n hn hNn
    have h := (boundedMetric_lt_iff hd (function_value_mem hf hm)
      (function_value_mem hf hn) (realMin_le_right _ _)).mp (htail m hm hNm n hn hNn)
    exact h.of_lt_of_subset (realMin_le_left _ _)
  · rintro ⟨hf, hc⟩
    refine ⟨hf, ?_⟩
    intro e he hep
    obtain ⟨N, hN, htail⟩ := hc e he hep
    refine ⟨N, hN, ?_⟩
    intro m hm hNm n hn hNn
    exact RealLT.of_subset_of_lt
      (boundedMetric_bounds (function_value_mem hf hm) (function_value_mem hf hn)).1
      (htail m hm hNm n hn hNn)

/-- **Source:** Jech, Chapter 4, complete bounded metric for Exercise 4.20, p.45.
**Statement:** The bounded replacement of a complete metric is complete.
**Proof:** A bounded-metric Cauchy sequence is an original-metric Cauchy
sequence; its original limit is also its bounded-metric limit.
**Formalization:** Supplies the complete metric needed by the source's distance-coordinate construction. -/
theorem boundedMetric_complete {d X : V} (hc : IsCompleteMetric d X) :
    IsCompleteMetric (boundedMetric d X) X := by
  refine ⟨boundedMetric_isMetric hc.1, ?_⟩
  intro f hf
  obtain ⟨x, hx⟩ := hc.2 f ((boundedMetric_cauchy_iff hc.1).mp hf)
  exact ⟨x, (boundedMetric_converges_iff hc.1).mpr hx⟩

/-- **Source:** Jech, Chapter 4, bounded-metric invariance of completeness, p.45.
**Statement:** A metric is complete exactly when its bounded replacement is complete.
**Proof:** Transfer both Cauchy sequences and their limits in either direction.
**Formalization:** The equivalence confirms that truncation has not introduced any missing limits. -/
theorem boundedMetric_complete_iff {d X : V} (hd : IsMetricOn d X) :
    IsCompleteMetric (boundedMetric d X) X ↔ IsCompleteMetric d X := by
  constructor
  · intro hc
    refine ⟨hd, ?_⟩
    intro f hf
    obtain ⟨x, hx⟩ := hc.2 f ((boundedMetric_cauchy_iff hd).mpr hf)
    exact ⟨x, (boundedMetric_converges_iff hd).mp hx⟩
  · exact boundedMetric_complete

/-- **Source:** Jech, Chapter 4, separable bounded metric for Exercise 4.20, p.45.
**Statement:** A separable metric remains separable after truncation.
**Proof:** The original at most countable dense subset is dense in the equal topology.
**Formalization:** The same dense carrier and counting witness are retained. -/
theorem boundedMetric_separable {d X : V} (hs : IsSeparableMetric d X) :
    IsSeparableMetric (boundedMetric d X) X := by
  refine ⟨boundedMetric_isMetric hs.1, ?_⟩
  rw [boundedMetric_topology hs.1]
  exact hs.2

end Jech.Chapter04
