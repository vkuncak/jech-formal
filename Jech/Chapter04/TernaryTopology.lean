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
**Proof:** Prefix graph inclusion gives equality of every retained value;
the finite-prefix formula then identifies the endpoint codes.
**Formalization:** The prefix and both infinite sequences are internal graphs. -/
theorem ternaryIntervalAt_eq_of_prefix {f g n : V}
    (hf : f ∈ˢ (cantorSpace : V)) (hg : g ∈ˢ (cantorSpace : V))
    (hn : n ∈ˢ (omega : V)) (hpre : bairePrefix f n ⊆ˢ g) :
    ternaryIntervalAt f n = ternaryIntervalAt g n := by
  obtain ⟨N, rfl⟩ := mem_omega_iff.mp hn
  have hp := cantorPrefix_function hf (vnat_mem_omega N)
  have hagree : ∀ k, k < N → value f (vnat k) = value g (vnat k) := by
    intro k hk
    have hkN : (vnat k : V) ∈ˢ vnat N := finiteOrdinal_mem_iff.mpr hk
    have hv := ((function_subset_iff hp.1 (mem_cantorSpace.mp hg).1).mp hpre).2
      (vnat k) (hp.2.1.symm ▸ hkN)
    rw [bairePrefix_value (cantor_subset_baire f hf) (vnat_mem_omega N) hkN] at hv
    exact hv
  rw [ternaryIntervalAt_prefix_code, ternaryIntervalAt_prefix_code,
    ternaryPrefixValue_eq_of_agree N hagree]

/-- **Source:** Jech, Chapter 4, continuity estimate for ternary coding,
pp.37,45. **Statement:** A common length-n binary prefix bounds the distance
of the coded reals by the nth ternary scale.
**Proof:** Both points lie in the same stage interval, whose exact diameter bound is known.
**Formalization:** The bound uses the decoded internal natural length. -/
theorem ternary_prefix_distance {f g n : V}
    (hf : f ∈ˢ (cantorSpace : V)) (hg : g ∈ˢ (cantorSpace : V))
    (hn : n ∈ˢ (omega : V)) (hpre : bairePrefix f n ⊆ˢ g) :
    realDistance (ternaryReal f) (ternaryReal g) ⊆ˢ realOfRat (ternaryScale (naturalValue n)) := by
  have he := ternaryIntervalAt_eq_of_prefix hf hg hn hpre
  have hgI := (ternaryReal_spec g).2 n hn
  rw [← he] at hgI
  obtain ⟨N, rfl⟩ := mem_omega_iff.mp hn
  rw [naturalValue_vnat]
  exact ternaryIntervalAt_distance_bound f N ((ternaryReal_spec f).2 _ (vnat_mem_omega N)) hgI

/-- **Source:** Jech, Chapter 4, ternary Cantor parametrization, pp.37,45.
**Definition:** The ternary map is the coding graph on the actual Cantor-space carrier.
**Rationale:** The same map now receives a topological, as well as cardinal, interpretation.
**Formalization:** Its graph agrees definitionally with the binary injection constructed earlier. -/
noncomputable def ternaryMap : V := graph cantorSpace ternaryReal

/-- **Source:** Jech, Chapter 4, injective Cantor parametrization, pp.37,45.
**Statement:** The ternary map is an injection from Cantor space into the real carrier.
**Proof:** Reuse the digit-recovery theorem for the same binary function carrier.
**Formalization:** The graph and its domain are unchanged by the topological presentation. -/
theorem ternaryMap_injection : IsInjectionFrom (ternaryMap : V) cantorSpace realSet :=
  ternaryReal_graph

/-- **Source:** Jech, Chapter 4, ternary Cantor image, pp.37,45.
**Statement:** The map's exact range is the earlier ternary Cantor carrier.
**Proof:** The range of a graph is its defining Replacement image.
**Formalization:** Identifies the topological range with the series-coding carrier. -/
theorem ternaryMap_range : ran (ternaryMap : V) = ternaryCantorSet := by
  rw [ternaryMap, ran_graph_eq_image]
  rfl

/-- **Source:** Jech, Chapter 4, continuous ternary coding, pp.37,45.
**Statement:** The ternary map is continuous from Cantor space to the real metric space.
**Proof:** A sufficiently long prefix bounds all image distances by an interval
length smaller than any prescribed target ball radius.
**Formalization:** Supplies actual prefix cylinders as source neighborhoods. -/
theorem ternaryMap_continuous_metric :
    IsContinuousFrom (ternaryMap : V) cantorSpace cantorTopology realSet (metricTopology realMetric realSet) := by
  have hF := (ternaryMap_injection (V := V)).1
  have hv : ∀ f, f ∈ˢ (cantorSpace : V) → value ternaryMap f = ternaryReal f :=
    fun _ hf => value_graph_on cantorSpace ternaryReal hf
  apply (continuous_iff_at cantor_isTopology).mpr
  refine ⟨hF, ?_⟩
  intro f hf
  refine ⟨hF, hf, ?_⟩
  intro U hU hfU
  rw [hv f hf] at hfU
  obtain ⟨e, he, hep, hball⟩ := (mem_metricTopology.mp hU).2 _ hfU
  obtain ⟨N, hN, hsmall⟩ := dyadicRadius_small he hep
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hN
  let n : V := vnat (k+1)
  have hn : n ∈ˢ (omega : V) := vnat_mem_omega _
  refine ⟨cantorCylinder (bairePrefix f n), cantorCylinder_open (cantorPrefix_mem hf hn),
    cantorPrefix_self_mem hf, ?_⟩
  intro g hg
  obtain ⟨hgC, hpre⟩ := mem_cantorCylinder.mp hg
  have hbound := ternary_prefix_distance hf hgC hn hpre
  have hthird : RealLT (realOfRat (ternaryScale (naturalValue n)) : V) (dyadicRadius (vnat k)) := by
    rw [show naturalValue n = k+1 from naturalValue_vnat _, dyadicRadius_vnat]
    exact (realOfRat_lt_iff _ _).mpr (ternaryScale_lt_dyadic k)
  apply (preimage_mem_iff hF).mpr
  refine ⟨hgC, ?_⟩
  rw [hv g hgC]
  apply hball
  apply mem_metricBall.mpr
  refine ⟨(ternaryReal_spec g).1, ?_⟩
  rw [metricDistance_realMetric (ternaryReal_spec f).1 (ternaryReal_spec g).1]
  exact RealLT.of_subset_of_lt hbound (hthird.trans hsmall)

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
    exact ⟨hf, (value_graph_on cantorSpace ternaryReal hf).symm ▸ hxU⟩
  obtain ⟨g, hgpre, hg, hgf⟩ := (cantor_every_point_limit hf).2 _
    (ternaryMap_continuous.2 U hU) hfpre
  have hgU := ((preimage_mem_iff hF).mp hgpre).2
  rw [show value ternaryMap g = ternaryReal g from value_graph_on cantorSpace ternaryReal hg] at hgU
  refine ⟨ternaryReal g, hgU, mem_image.mpr ⟨g, hg, rfl⟩, ?_⟩
  intro he
  exact hgf (ternaryReal_injective (mem_cantorSpace.mp hg) (mem_cantorSpace.mp hf) he)

end Jech.Chapter04
