import Jech.Chapter04.TernaryGeometry
import Jech.Chapter04.CantorPerfect
import Jech.Chapter04.CompactHomeomorphisms

/-!
# The middle-thirds Cantor set as a topological space

## Nearby digit sequences give nearby real points

Agreement on the first $n$ binary instructions puts two coded reals
in the same ternary interval, whose length is $3^{-n}$. A sufficiently
long common prefix therefore makes their distance as small as desired.
This proves that ternary coding is continuous from Cantor space to
the real line.

The map is already known to be injective. Cantor space is compact,
and the real metric space is Hausdorff. The compact embedding theorem
therefore makes the coding a homeomorphism onto its image and makes
that image closed in the real line. This image is exactly the ternary
Cantor carrier defined earlier by the infinite zero-or-two digit codes.

<details class="proof" markdown="1">
<summary>Proof of continuity and closedness</summary>

Given an open neighborhood of the coded real, choose a positive
metric ball inside it. Choose a dyadic radius below that ball's
radius, and then one more ternary prefix length. All sequences in
the corresponding prefix cylinder have coded points within the
smaller ternary interval length, hence inside the given ball.
This is the neighborhood definition of continuity.

The range is the continuous image of compact Cantor space, so it is
compact and therefore closed in the real metric topology. The same
compactness argument proves inverse continuity onto the range.
The verified equality of the metric and order topologies gives the
stated conclusions for the real line throughout this chapter.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, common prefixes in ternary coding,
pp.37,45. **Statement:** Binary sequences with a common length-n prefix reach
the same nth ternary interval.
**Proof:** Prefix graph inclusion gives equality of each retained digit. Internal natural induction
applies the same successor step to the same previous interval.
**Formalization:** The prefix and both infinite sequences are internal graphs. -/
theorem ternaryIntervalAt_eq_of_prefix {f g n : V}
    (hf : f ∈ˢ (cantorSpace : V)) (hg : g ∈ˢ (cantorSpace : V))
    (hn : n ∈ˢ (omega : V)) (hpre : bairePrefix f n ⊆ˢ g) :
    ternaryIntervalAt f n = ternaryIntervalAt g n := by
  have hp := cantorPrefix_function hf hn
  have hagree : ∀ i, i ∈ˢ n → value f i = value g i := by
    intro i hi
    have hv := ((function_subset_iff hp.1 (mem_cantorSpace.mp hg).1).mp hpre).2
      i (hp.2.1.symm ▸ hi)
    rw [bairePrefix_value (cantor_subset_baire f hf) hn hi] at hv
    exact hv
  apply natural_induction (fun n => (∀ i, i ∈ˢ n → value f i = value g i) →
    ternaryIntervalAt f n = ternaryIntervalAt g n) ?_ ?_ hn hagree
  · intro _
    rw [ternaryIntervalAt_zero_native, ternaryIntervalAt_zero_native]
  · intro k hk ih ha
    have hprevious := ih (fun i hi => ha i (mem_vsucc.mpr (Or.inl hi)))
    have hdigit := ha k (self_mem_vsucc k)
    rw [ternaryIntervalAt_succ f hk, ternaryIntervalAt_succ g hk, hprevious, ternaryNext, ternaryNext, hdigit]

/-- **Source:** Jech, Chapter 4, continuity estimate for ternary coding, pp. 37, 45.
**Statement:** A common length-n binary prefix bounds the ordinal real distance by the corresponding ternary scale.
**Proof:** The two points belong to the same stage interval.
**Formalization:** The prefix, its length, and the distance and bound are all internal data. -/
theorem ternary_prefix_ordinal_distance {f g n : V}
    (hf : f ∈ˢ (cantorSpace : V)) (hg : g ∈ˢ (cantorSpace : V))
    (hn : n ∈ˢ (omega : V)) (hpre : bairePrefix f n ⊆ˢ g) :
    realOrdinalDistance (ternaryReal f) (ternaryReal g) ⊆ˢ rationalOrdinalReal (ternaryOrdinalScale n) := by
  have he := ternaryIntervalAt_eq_of_prefix hf hg hn hpre
  have hgI := (ternaryReal_native_spec g).2 n hn
  rw [← he] at hgI
  exact ternaryIntervalAt_ordinal_distance_bound f hn ((ternaryReal_native_spec f).2 n hn) hgI

/-- **Source:** Jech, Chapter 4, continuity estimate for ternary coding, pp. 37, 45.
**Statement:** A common prefix bounds the earlier real distance by the corresponding rational width cut.
**Proof:** Compare the ordinal distance and width with the earlier metric and rational formula.
**Formalization:** The decoded natural length appears in the comparison statement. -/
theorem ternary_prefix_distance {f g n : V}
    (hf : f ∈ˢ (cantorSpace : V)) (hg : g ∈ˢ (cantorSpace : V))
    (hn : n ∈ˢ (omega : V)) (hpre : bairePrefix f n ⊆ˢ g) :
    realDistance (ternaryReal f) (ternaryReal g) ⊆ˢ realOfRat (ternaryScale (naturalValue n)) := by
  have h := ternary_prefix_ordinal_distance hf hg hn hpre
  obtain ⟨N, rfl⟩ := mem_omega_iff.mp hn
  rw [naturalValue_vnat]
  rwa [realOrdinalDistance_eq, ternaryOrdinalScale_code,
    rationalOrdinalReal_eq_rationalReal (rationalCode_mem _)] at h

/-- **Source:** Jech, Chapter 4, ternary Cantor parametrization, pp. 37, 45.
**Definition:** The ternary map is the graph of the coding on Cantor space.
**Rationale:** The same map serves the cardinal and topological arguments.
**Formalization:** The graph is bounded by Cantor space times the ordinal real carrier. -/
noncomputable def ternaryMap : V := boundedGraph cantorSpace realOrdinalSet ternaryReal

/-- **Source:** Jech, Chapter 4, ternary Cantor parametrization, pp. 37, 45.
**Statement:** The bounded graph equals the earlier coding graph on Cantor space.
**Proof:** Every coded point belongs to the bound, so the pairs in the graphs coincide.
**Formalization:** The comparison identifies the entire internal graphs. -/
theorem ternaryMap_eq : (ternaryMap : V) = graph cantorSpace ternaryReal :=
  boundedGraph_eq_graph (fun f _ => (ternaryReal_native_spec f).1)

private theorem ternaryMap_value {f : V} (hf : f ∈ˢ (cantorSpace : V)) : value ternaryMap f = ternaryReal f :=
  value_boundedGraph hf (ternaryReal_native_spec f).1

/-- **Source:** Jech, Chapter 4, injective Cantor parametrization, pp. 37, 45.
**Statement:** The ternary map is an injection from Cantor space into the real carrier.
**Proof:** Reuse the digit-recovery theorem for the same binary function carrier.
**Formalization:** The bounded graph equals the graph used for cardinal comparison. -/
theorem ternaryMap_injection : IsInjectionFrom (ternaryMap : V) cantorSpace realSet := by
  rw [ternaryMap_eq]
  exact ternaryReal_graph

/-- **Source:** Jech, Chapter 4, ternary Cantor image, pp. 37, 45.
**Statement:** The map's exact range is the earlier ternary Cantor carrier.
**Proof:** The range of the coding graph is the image of its assignment.
**Formalization:** The result identifies the topological range and the series-coding carrier. -/
theorem ternaryMap_range : ran (ternaryMap : V) = ternaryCantorSet := by
  rw [ternaryMap_eq, ran_graph_eq_image]
  rfl

/-- **Source:** Jech, Chapter 4, continuous ternary coding, pp. 37, 45.
**Statement:** The ternary map is continuous into the ordinal real metric topology.
**Proof:** For an open metric ball, choose a ternary diameter smaller than its radius and use that length's prefix cylinder.
**Formalization:** Prefix cylinders and metric balls are actual internal sets and the chosen length lies in omega. -/
theorem ternaryMap_continuous_ordinal :
    IsContinuousFrom (ternaryMap : V) cantorSpace cantorTopology realOrdinalSet realOrdinalMetricTopology := by
  have hF : IsFunctionFrom (ternaryMap : V) cantorSpace realOrdinalSet :=
    boundedGraph_isFunctionFrom (fun f _ => (ternaryReal_native_spec f).1)
  apply (continuous_iff_at cantor_isTopology).mpr
  refine ⟨hF, ?_⟩
  intro f hf
  refine ⟨hF, hf, ?_⟩
  intro U hU hfU
  rw [ternaryMap_value hf] at hfU
  obtain ⟨e, he, hep, hball⟩ := (mem_realOrdinalMetricTopology.mp hU).2 _ hfU
  obtain ⟨n, hn, hsmall⟩ := ternaryOrdinalScale_cut_small he hep
  refine ⟨cantorCylinder (bairePrefix f n), cantorCylinder_open (cantorPrefix_mem hf hn),
    cantorPrefix_self_mem hf, ?_⟩
  intro g hg
  obtain ⟨hgC, hpre⟩ := mem_cantorCylinder.mp hg
  have hbound := ternary_prefix_ordinal_distance hf hgC hn hpre
  apply (preimage_mem_iff hF).mpr
  refine ⟨hgC, ?_⟩
  rw [ternaryMap_value hgC]
  apply hball
  apply mem_sep.mpr
  refine ⟨(ternaryReal_native_spec g).1, ?_⟩
  rw [realOrdinalDistance_eval (ternaryReal_native_spec f).1 (ternaryReal_native_spec g).1]
  exact CutLT.of_subset_of_lt hbound hsmall

/-- **Source:** Jech, Chapter 4, continuous ternary coding, pp. 37, 45.
**Statement:** The ternary map is continuous into the established real metric topology.
**Proof:** Transfer ordinal metric continuity using equality of the real carriers and topologies.
**Formalization:** The map and graph are identical in both presentations. -/
theorem ternaryMap_continuous_metric :
    IsContinuousFrom (ternaryMap : V) cantorSpace cantorTopology realSet (metricTopology realMetric realSet) := by
  simpa only [realOrdinalSet_eq_realSet, realOrdinalMetricTopology_eq_metricTopology] using
    (ternaryMap_continuous_ordinal (V := V))

/-- **Source:** Jech, Chapter 4, continuous Cantor map into the real line,
pp.37,45. **Statement:** Ternary coding is continuous for the real interval topology.
**Proof:** Replace the verified real metric topology by the equal interval topology.
**Formalization:** Connects the quantitative proof with the chapter's canonical real topology. -/
theorem ternaryMap_continuous :
    IsContinuousFrom (ternaryMap : V) cantorSpace cantorTopology realSet realTopology := by
  have h := ternaryMap_continuous_metric (V := V)
  rw [realMetric_topology] at h
  exact h

/-- **Source:** Jech, Chapter 4, Cantor set as a closed Cantor-space copy,
pp.37,44–45. **Statement:** The ternary Cantor carrier is closed in the real line,
and the coding graph is a homeomorphism onto it.
**Proof:** Apply the compact continuous injection theorem, then identify the
exact range and the real topology.
**Formalization:** The target has the actual inherited subspace topology. -/
theorem ternaryCantorSet_closed_homeomorphism :
    IsClosed (realTopology : V) realSet ternaryCantorSet ∧
      IsHomeomorphismFrom (ternaryMap : V) cantorSpace cantorTopology
        ternaryCantorSet (subspaceTopology realTopology ternaryCantorSet) := by
  have h := compact_continuous_injection_metric cantor_isTopology cantor_compact real_metric
    (ternaryMap_injection (V := V)) ternaryMap_continuous_metric
  rw [realMetric_topology, ternaryMap_range] at h
  exact h

/-!
## Exercise 4.7 — the Cantor set is perfect

**Statement.** Prove that the middle-thirds Cantor set is nonempty,
closed, and has no isolated points.

<details class="proof" markdown="1">
<summary>Solution</summary>

Nonemptiness follows by coding the all-zero binary sequence. Closedness
was just proved from compactness and continuity of the coding map.
For the absence of isolated points, take a coded point and any open
real neighborhood of it. Its preimage under the continuous coding map
is an open Cantor-space neighborhood of the input sequence. Such a
neighborhood contains another binary sequence, since a finite prefix
always leaves a further binary choice. Injectivity makes the other
sequence's coded real different from the original point, while
continuity puts it in the prescribed real neighborhood. Every Cantor
point is therefore a limit point of the Cantor set.

This also identifies the familiar middle-thirds subset of the line
with the abstract binary sequence space as a topological space. The
finite-prefix and convergence results above ensure that its points
are precisely those given by the zero-or-two ternary series used
in the chapter.

</details>
-/

/-- **Source:** Jech, Chapter 4, Exercise 4.7, p.45.
**Statement:** The ternary Cantor carrier is a nonempty perfect real subset.
**Proof:** It is the closed continuous injective image of compact Cantor space;
pulling back a neighborhood produces a second input point and hence a distinct image point.
**Formalization:** Proves the exact nonempty, closed, and all-points-limit conditions. -/
theorem exercise_4_7 : IsPerfectSet (realTopology : V) realSet ternaryCantorSet := by
  obtain ⟨f₀, hf₀⟩ := cantor_inhabited (V := V)
  have hne : ternaryCantorSet (V := V) ≠ empty :=
    ne_empty_of_mem (mem_image.mpr ⟨f₀, hf₀, rfl⟩)
  refine ⟨hne, ternaryCantorSet_closed_homeomorphism.1, ?_⟩
  intro x hx
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hx
  refine ⟨(ternaryReal_spec f).1, ?_⟩
  intro U hU hxU
  have hF := (ternaryMap_injection (V := V)).1
  have hfpre : f ∈ˢ inverseImage ternaryMap U := by
    apply (preimage_mem_iff hF).mpr
    exact ⟨hf, (ternaryMap_value hf).symm ▸ hxU⟩
  obtain ⟨g, hgpre, hg, hgf⟩ := (cantor_every_point_limit hf).2 _
    (ternaryMap_continuous.2 U hU) hfpre
  have hgU := ((preimage_mem_iff hF).mp hgpre).2
  rw [ternaryMap_value hg] at hgU
  refine ⟨ternaryReal g, hgU, mem_image.mpr ⟨g, hg, rfl⟩, ?_⟩
  intro he
  exact hgf (ternaryReal_injective (mem_cantorSpace.mp hg) (mem_cantorSpace.mp hf) he)

end Jech.Chapter04
