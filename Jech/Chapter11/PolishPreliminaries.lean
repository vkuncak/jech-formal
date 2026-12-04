import Jech.Chapter04.ClosedPolishSubspaces
import Jech.Chapter04.RealOrdinalPolishBridge
import Jech.Chapter11.OrdinalPolishPreliminaries
import Jech.Chapter04.PolishEmbedding

/-!
# Borel and analytic sets: the ambient spaces

## Why begin with Polish spaces?

A topology tells us which observations can be made locally: an open
neighborhood records information that remains true under a sufficiently
small change of point. Descriptive set theory asks how complicated a set
can become when we repeatedly apply a few explicit operations to these
open sets. Countable union and complement produce Borel sets. Allowing
continuous images and projections leads to analytic sets and then to the
projective hierarchy.

The setting is a **Polish space**, meaning a space homeomorphic to a
complete separable metric space. Separability supplies a countable list
of neighborhoods with which to describe points and sets. Completeness
turns suitably coherent finite approximations into actual points. Both
features matter: the countable descriptions would be insufficient if
their limits could fall outside the space.

This chapter follows the source's standing assumption of ZF with
**Countable Choice**. Each theorem that selects countably many witnesses
will state that hypothesis explicitly. The preliminary constructions here
need no such selection: a given homeomorphism transports distances, and
a given countable dense set supplies the countable neighborhood family.
Every carrier, topology, metric, and function graph is an actual set in
the same universe used throughout the preceding chapters.

## A complete metric on the original carrier

The definition of Polish space permits its complete metric to live on a
homeomorphic carrier. It is often more convenient to put that metric on
the points we are already discussing. If $f:X\to Y$ is a bijection and
$d$ is a metric on $Y$, define

$$d_f(x,x')=d(f(x),f(x')).$$

The zero-distance condition uses injectivity. All other metric inequalities
are inherited directly. If $f$ is a homeomorphism, the resulting metric
has exactly the original topology on $X$. A Cauchy sequence in $X$ maps
to a Cauchy sequence in $Y$; its limit has one inverse image under $f$,
which gives the required limit in $X$.

<details class="proof" markdown="1">
<summary>Proof of the transported metric facts</summary>

Separate the graph of the displayed assignment from the product of
$X\times X$ with the ordinal real carrier. Evaluation of that graph
gives the distance equation exactly. Its ball
around $x$ is the inverse image of the corresponding ball around $f(x)$.
This proves one implication of the topology comparison by continuity.
For the other implication, map an open neighborhood forward through the
homeomorphism, choose a metric ball inside it, and pull that ball back.
Injectivity ensures that its inverse image is contained in the original
neighborhood.

For completeness, compose a Cauchy sequence with $f$. The distance equation
preserves every tail estimate. Completeness on $Y$ supplies a limit $y$,
and surjectivity supplies $x$ with $f(x)=y$. The same equation translates
convergence back to $x$. This chooses one witness in one proof; it does
not choose a family of witnesses and does not use set-theoretic Choice.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 11, Polish preliminaries, p.139.
**Definition:** Pull a metric assignment back along an actual function graph.
**Rationale:** Keeps distances on the original carrier rather than silently
replacing its points. **Formalization:** A graph on the exact internal square. -/
noncomputable def pullbackMetric (d f X : V) : V :=
  graph (prod X X) (fun p => metricDistance d (value f (pairFirst p))
    (value f (pairSecond p)))

/-- **Source:** Jech, Chapter 11, compatible metric transport, p.139.
**Statement:** Pullback distance is the original distance between images.
**Proof:** Evaluate its defining graph and the two pair coordinates.
**Formalization:** Endpoint membership supplies the graph-domain condition. -/
theorem metricDistance_pullback {d f X x y : V} (hx : x ∈ˢ X) (hy : y ∈ˢ X) :
    metricDistance (pullbackMetric d f X) x y =
      metricDistance d (value f x) (value f y) := by
  rw [metricDistance, pullbackMetric,
    value_graph_on _ _ (kpair_mem_prod.mpr ⟨hx, hy⟩), pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 11, metric presentations of Polish spaces, p.139.
**Statement:** A metric pulled back along a bijection is a metric.
**Proof:** Transfer all metric laws by the distance equation; injectivity
is used for zero-distance separation.
**Formalization:** Both the original and transported metrics are internal graphs. -/
theorem pullbackMetric_isMetric {d f X Y : V} (hd : IsMetricOn d Y)
    (hf : IsBijectionFrom f X Y) : IsMetricOn (pullbackMetric d f X) X := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply graph_isFunctionFrom
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    rw [pairFirst_kpair, pairSecond_kpair]
    exact hd.distance_mem (function_value_mem hf.1 hx) (function_value_mem hf.1 hy)
  · intro x hx y hy
    rw [metricDistance_pullback hx hy]
    exact hd.nonnegative _ (function_value_mem hf.1 hx) _ (function_value_mem hf.1 hy)
  · intro x hx y hy
    rw [metricDistance_pullback hx hy,
      hd.zero_iff _ (function_value_mem hf.1 hx) _ (function_value_mem hf.1 hy)]
    exact ⟨bijection_value_injective hf hx hy, fun he => congrArg (value f) he⟩
  · intro x hx y hy
    rw [metricDistance_pullback hx hy, metricDistance_pullback hy hx]
    exact hd.symmetry _ (function_value_mem hf.1 hx) _ (function_value_mem hf.1 hy)
  · intro x hx y hy z hz
    rw [metricDistance_pullback hx hz, metricDistance_pullback hx hy,
      metricDistance_pullback hy hz]
    exact hd.triangle _ (function_value_mem hf.1 hx) _ (function_value_mem hf.1 hy)
      _ (function_value_mem hf.1 hz)

/-- **Source:** Jech, Chapter 11, topology of a transported metric, p.139.
**Statement:** A pullback ball is the inverse image of the image-centered ball.
**Proof:** Translate the distance inequality through graph evaluation.
**Formalization:** The radius is unrestricted; the equality also covers empty balls. -/
theorem pullbackMetric_ball {d f X Y x r : V} (hf : IsFunctionFrom f X Y)
    (hx : x ∈ˢ X) :
    metricBall (pullbackMetric d f X) X x r =
      inverseImage f (metricBall d Y (value f x) r) := by
  apply ext
  intro y
  constructor
  · intro hy
    obtain ⟨hyX, hlt⟩ := mem_metricBall.mp hy
    rw [metricDistance_pullback hx hyX] at hlt
    exact (preimage_mem_iff hf).mpr ⟨hyX,
      mem_metricBall.mpr ⟨function_value_mem hf hyX, hlt⟩⟩
  · intro hy
    obtain ⟨hyX, hlt⟩ := (preimage_mem_iff hf).mp hy
    apply mem_metricBall.mpr
    refine ⟨hyX, ?_⟩
    rw [metricDistance_pullback hx hyX]
    exact (mem_metricBall.mp hlt).2

/-- **Source:** Jech, Chapter 11, compatible Polish metrics, p.139.
**Statement:** Transport through a homeomorphism gives exactly the source topology.
**Proof:** Pull back target balls in one direction and use openness of forward
images in the other. **Formalization:** Equality of actual topology families. -/
theorem pullbackMetric_topology {d f X T Y : V} (hT : IsTopologyOn T X)
    (hd : IsMetricOn d Y) (hf : IsHomeomorphismFrom f X T Y (metricTopology d Y)) :
    metricTopology (pullbackMetric d f X) X = T := by
  apply ext
  intro U
  constructor
  · intro hU
    obtain ⟨hUX, hloc⟩ := mem_metricTopology.mp hU
    apply hT.open_of_local
    intro x hx
    obtain ⟨r, hr, hrp, hball⟩ := hloc x hx
    refine ⟨metricBall (pullbackMetric d f X) X x r, ?_, ?_, hball⟩
    · rw [pullbackMetric_ball hf.1.1 (hUX x hx)]
      exact hf.2.1.2 _ (metricBall_open hd (function_value_mem hf.1.1 (hUX x hx)) hr)
    · exact metricBall_center (pullbackMetric_isMetric hd hf.1) (hUX x hx) hrp
  · intro hU
    have hUX := hT.open_subset hU
    have himage := hf.open_image hT hU
    refine mem_metricTopology.mpr ⟨hUX, ?_⟩
    intro x hx
    obtain ⟨r, hr, hrp, hball⟩ := (mem_metricTopology.mp himage).2 (value f x)
      (mem_image.mpr ⟨x, hx, rfl⟩)
    refine ⟨r, hr, hrp, ?_⟩
    intro z hz
    rw [pullbackMetric_ball hf.1.1 (hUX x hx)] at hz
    obtain ⟨hzX, hzB⟩ := (preimage_mem_iff hf.1.1).mp hz
    obtain ⟨w, hw, he⟩ := mem_image.mp (hball _ hzB)
    exact (bijection_value_injective hf.1 hzX (hUX w hw) he) ▸ hw

/-- **Source:** Jech, Chapter 11, completeness of compatible metrics, p.139.
**Statement:** A complete metric remains complete when pulled back by a bijection.
**Proof:** Map a Cauchy sequence to the complete target and lift its limit.
**Formalization:** Sequences, their composite, and the inverse witness are internal.
**Axiom note:** No simultaneous selection or Choice premise is used. -/
theorem pullbackMetric_complete {d f X Y : V} (hd : IsCompleteMetric d Y)
    (hf : IsBijectionFrom f X Y) : IsCompleteMetric (pullbackMetric d f X) X := by
  refine ⟨pullbackMetric_isMetric hd.1 hf, ?_⟩
  intro s hs
  have hc : IsCauchySequence d Y (compose f s) := by
    refine ⟨compose_isFunctionFrom hf.1 hs.1, ?_⟩
    intro e he hep
    obtain ⟨N, hN, htail⟩ := hs.2 e he hep
    refine ⟨N, hN, ?_⟩
    intro m hm hNm n hn hNn
    rw [value_compose_from hf.1 hs.1 hm, value_compose_from hf.1 hs.1 hn]
    have ht := htail m hm hNm n hn hNn
    rw [metricDistance_pullback (function_value_mem hs.1 hm) (function_value_mem hs.1 hn)] at ht
    exact ht
  obtain ⟨y, hy⟩ := hd.2 _ hc
  obtain ⟨x, hx, hxy⟩ := surjection_value_surjective ⟨hf.1, hf.2.2⟩ hy.2.1
  refine ⟨x, hs.1, hx, ?_⟩
  intro e he hep
  obtain ⟨N, hN, htail⟩ := hy.2.2 e he hep
  refine ⟨N, hN, ?_⟩
  intro n hn hNn
  rw [metricDistance_pullback (function_value_mem hs.1 hn) hx, hxy]
  have ht := htail n hn hNn
  rw [value_compose_from hf.1 hs.1 hn] at ht
  exact ht

/-!
## One countable neighborhood family

Let $D$ be a countable dense subset of a metric space. Balls whose centers
belong to $D$ and whose radii are positive rationals form a basis. To see
why, begin with a point $x$ in an open set. First leave enough room inside
the open set; then choose a sufficiently small rational radius and a
dense center close to $x$. The triangle inequality keeps the resulting
ball inside the original neighborhood.

The family of all such balls is the image of a subset of a countable
product, so it is at most countable. This constructs the whole basis at
once. There is no need to choose a preferred ball separately for every
point of every open set.
-/

/-- **Source:** Jech, Chapter 11, countable bases of Polish spaces, p.139.
**Definition:** The rational-radius balls with centers in a specified dense set.
**Rationale:** Gives one countable family of local observations.
**Formalization:** Replacement over the actual parameter carrier. -/
noncomputable def denseMetricBasis (d X D : V) : V :=
  image (fun p => metricBall d X (pairFirst p) (pairSecond p)) (metricBallParameters D)

/-- **Source:** Jech, Chapter 11, countable metric bases, p.139.
**Statement:** Dense-center rational balls form a basis.
**Proof:** Use the previously proved controlled ball refinement at each open point.
**Formalization:** Supplies openness, carrier inclusion, and the exact refinement law. -/
theorem denseMetricBasis_isBasis {d X D : V} (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D) :
    IsBasisOn (denseMetricBasis d X D) (metricTopology d X) X := by
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hU
    have h := metricBallParameters_spec hp
    exact metricBall_open hd (hD.1 _ h.1) h.2.1
  · intro U hU
    obtain ⟨p, _, rfl⟩ := mem_image.mp hU
    exact mem_power.mpr (metricBall_subset _ _ _ _)
  · intro U hU x hx
    obtain ⟨p, hp, hxp, hpc, _⟩ := metricBall_parameter_refinement hd hD hU hx
      real_zero_one_mem.2 realZero_lt_one
    exact ⟨_, mem_image.mpr ⟨p, hp, rfl⟩, hxp,
      Subset.trans (metricBall_subset_closed _ _ _ _) hpc⟩

/-- **Source:** Jech, Chapter 11, countability of metric bases, p.139.
**Statement:** A countable dense set produces an at most countable ball basis.
**Proof:** A product of countable parameter sets and its image are at most countable.
**Formalization:** Uses internal injections from Chapter 3. -/
theorem denseMetricBasis_atMostCountable {d X D : V} (hD : AtMostCountable D) :
    AtMostCountable (denseMetricBasis d X D) :=
  atMostCountable_image (metricBallParameters_countable hD) _

/-- **Source:** Jech, Chapter 11, the countable-basis assertion, p.139.
**Statement:** Every separable metric space is second countable.
**Proof:** Use its dense-center rational ball basis.
**Formalization:** Allows finite and empty carriers without changing the notion. -/
theorem separable_metric_secondCountable {d X : V} (hd : IsMetricOn d X)
    (hs : IsSeparable (metricTopology d X) X) :
    IsSecondCountable (metricTopology d X) X := by
  obtain ⟨D, hD, hDc⟩ := hs
  exact ⟨denseMetricBasis d X D, denseMetricBasis_isBasis hd hD,
    denseMetricBasis_atMostCountable hDc⟩

/-- **Source:** Jech, Chapter 11, compatible complete Polish metric, p.139.
**Statement:** A Polish space has a complete separable metric on its own carrier.
**Proof:** Pull back the complete metric of its homeomorphic presentation and
transport its countable dense set with the inverse map.
**Formalization:** Equality of topology families retains the original points. -/
theorem polish_complete_metric {T X : V} (hP : IsPolishSpace T X) :
    ∃ d, IsCompleteMetric d X ∧ IsSeparable (metricTopology d X) X ∧
      metricTopology d X = T := by
  obtain ⟨d, hd, hs, ht⟩ := ordinalPolish_complete_metric (isRealOrdinalPolishSpace_iff.mpr hP)
  refine ⟨d, isCompleteRealOrdinalMetric_iff.mp hd, ?_, ?_⟩
  · rw [← ordinalMetricTopology_eq_metricTopology]
    exact hs
  · rw [← ordinalMetricTopology_eq_metricTopology]
    exact ht

/-- **Source:** Jech, Chapter 11, Polish countable bases, p.139.
**Statement:** Every Polish space has a countable basis.
**Proof:** Use its compatible complete separable metric and the explicit ball basis.
**Formalization:** No additional basis or enumeration premise is assumed. -/
theorem polish_secondCountable {T X : V} (hP : IsPolishSpace T X) :
    IsSecondCountable T X := by
  exact ordinalPolish_secondCountable (isRealOrdinalPolishSpace_iff.mpr hP)

/-- **Source:** Jech, Chapter 11, separation properties of Polish spaces, p.139.
**Statement:** Singletons in a Polish space are closed.
**Proof:** Use the compatible metric's T1 property.
**Formalization:** The conclusion refers to the original topology and carrier. -/
theorem polish_t1 {T X : V} (hP : IsPolishSpace T X) : IsT1Space T X := by
  exact ordinalPolish_t1 (isRealOrdinalPolishSpace_iff.mpr hP)

/-- **Source:** Jech, Chapter 11, Hausdorff Polish spaces, p.139.
**Statement:** A Polish space is Hausdorff.
**Proof:** Transfer the separation by disjoint metric balls along topology equality.
**Formalization:** Supplies the hypothesis needed for closed graphs and compact images. -/
theorem polish_hausdorff {T X : V} (hP : IsPolishSpace T X) : IsHausdorffSpace T X := by
  exact ordinalPolish_hausdorff (isRealOrdinalPolishSpace_iff.mpr hP)

/-!
## Closed subspaces remain Polish

A sequence in a closed subspace cannot converge to a missing boundary
point. Restricting a complete metric therefore preserves completeness.
The separability proof from Chapter 4 is also available here: a closed
set pulls back to a closed subset of Baire space, where least-successor
branches provide a specified countable dense family. Thus this assertion
does not hide a countable selection of arbitrary points from neighborhoods.

The empty closed subspace is included. It will matter when an analytic
representation has no witnesses, and it must remain available even though
there is no function from the nonempty Baire space onto the empty set.
-/

/-- **Source:** Jech, Chapter 11, closed Polish subspaces, p.139.
**Statement:** Every closed subspace of a Polish space is Polish.
**Proof:** Put a compatible complete metric on the actual carrier and apply
the checked closed-subspace metric construction.
**Formalization:** The conclusion uses the actual relative topology on the subset. -/
theorem polish_closed_subspace {T X C : V} (hP : IsPolishSpace T X)
    (hC : IsClosed T X C) : IsPolishSpace (subspaceTopology T C) C := by
  obtain ⟨d, hd, hs, ht⟩ := polish_complete_metric hP
  rw [← ht] at hC ⊢
  exact closed_subspace_polish hd hs hC

/-- **Source:** Jech, Chapter 11, Polish separability, p.139.
**Statement:** Every Polish space is separable in its given topology.
**Proof:** Use the compatible complete separable metric already constructed.
**Formalization:** The dense witness is an actual at most countable subset. -/
theorem polish_separable {T X : V} (hP : IsPolishSpace T X) : IsSeparable T X := by
  obtain ⟨d, _, hs, ht⟩ := polish_complete_metric hP
  exact ht ▸ hs

/-!
## Lemma 11.1: points described by Baire sequences

**Every nonempty Polish space is a continuous image of Baire space.**
An infinite natural sequence can be read as a sequence of instructions:
choose one of countably many small regions, then choose a still smaller
region, and continue. Completeness turns these instructions into a unique
point. A long initial segment confines that point to a small neighborhood,
which is the reason the resulting map is continuous. Conversely, a point
of the target can guide the successive instructions, giving surjectivity.

The actual construction was proved in Chapter 4. It uses countably coded
metric balls and a deterministic enumeration of successful refinements,
then forms the graph of their unique limits. Its proof includes both
continuity and a specified code for each target point; no surjection or
covering scheme is assumed as input. The statement below applies that
construction to the full topological definition of a Polish space.

The word **nonempty** is necessary. Baire space contains the constant-zero
sequence, so evaluating any map from it gives a target point. We retain
the empty Polish space in the general theory and state this boundary
as an exact equivalence.

<details class="proof" markdown="1">
<summary>Proof of Lemma 11.1 and the empty-space boundary</summary>

Take the complete separable metric presentation of the Polish space.
The constructed Baire map onto that metric space is continuous and onto.
Compose it with the inverse presentation homeomorphism to obtain the map
onto the original carrier. For the converse boundary statement, evaluate
any proposed map at the constant-zero Baire point; the resulting target
member contradicts an empty target.

</details>
-/

/-- **Source:** Jech, Lemma 11.1, p.139, with the nonempty boundary explicit.
**Statement:** Every nonempty Polish space is a continuous surjective Baire image.
**Proof:** Apply the previously constructed internal Baire parametrization.
**Formalization:** Both exact range equality and continuity of the same graph are proved.
**Axiom note:** This construction needs no CountableChoice or full Choice premise. -/
theorem lemma_11_1 {T X : V} (hP : IsPolishSpace T X) (hne : X ≠ empty) :
    ∃ f, IsFunctionOnto f baireSpace X ∧ IsContinuousFrom f baireSpace baireTopology X T :=
  polish_baire_image hP hne

/-- **Source:** Jech, Lemma 11.1, p.139, endpoint clarification.
**Statement:** A Polish carrier is a continuous surjective Baire image exactly
when it is nonempty. **Proof:** Use Lemma 11.1 and evaluate the constant-zero
Baire sequence for the converse. **Formalization:** No empty-space case is suppressed. -/
theorem lemma_11_1_iff_nonempty {T X : V} (hP : IsPolishSpace T X) :
    (∃ f, IsFunctionOnto f baireSpace X ∧ IsContinuousFrom f baireSpace baireTopology X T) ↔
      X ≠ empty := polish_baire_image_iff_nonempty hP

end Jech.Chapter11
