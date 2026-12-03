import Jech.Chapter04.HilbertCube
import Jech.Chapter04.HomeomorphismTransport
import Jech.Chapter04.RealPerfectCardinals

/-!
# Polish spaces inside the Hilbert cube

## Exercise 4.20 — an embedding with a G delta image

**Statement.** Prove that every Polish space is homeomorphic to a
$G_\delta$ subspace of the Hilbert cube $[0,1]^\omega$.

The hint in the book uses distances from a countable dense sequence:
$$F(x)=\langle d(x,a_n):n\in\omega\rangle.$$
We first use the proved bounded replacement $\min\{1,d\}$ of a
compatible complete metric. Its topology and completeness are unchanged,
and the displayed coordinates then really do belong to the unit interval.

Distance profiles distinguish points because the centers $a_n$ are
dense. They vary continuously, since changing the point changes any
distance coordinate by at most the distance moved. Density also makes
the inverse map on the image continuous. The remaining assertion is
stronger than the existence of an embedding: its image must be shown
to be a countable intersection of open cube sets.

The empty space is allowed by the definition of Polish space used here.
It will be represented by the empty open, hence $G_\delta$, subspace of
the cube. A dense sequence is only needed in the nonempty case.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, metric continuity in Exercise 4.20, p.45.
**Statement:** A pointwise positive-radius modulus implies continuity of an internal map between metric spaces.
**Proof:** Pull back a target-open neighborhood, then use its local target ball and the supplied modulus.
**Formalization:** The map's exact function-from condition is explicit; no uniform modulus is assumed. -/
theorem metric_continuous_of_modulus {f X d Y e : V}
    (hf : IsFunctionFrom f X Y)
    (hmod : ∀ x, x ∈ˢ X → ∀ r, r ∈ˢ realSet → RealLT realZero r →
      ∃ s, s ∈ˢ realSet ∧ RealLT realZero s ∧
        ∀ y, y ∈ˢ X → RealLT (metricDistance d x y) s →
          RealLT (metricDistance e (value f x) (value f y)) r) :
    IsContinuousFrom f X (metricTopology d X) Y (metricTopology e Y) := by
  refine ⟨hf, ?_⟩
  intro U hU
  apply mem_metricTopology.mpr
  refine ⟨preimage_subset hf U, ?_⟩
  intro x hx
  obtain ⟨hxX, hfxU⟩ := (preimage_mem_iff hf).mp hx
  obtain ⟨r, hr, hrp, hball⟩ := (mem_metricTopology.mp hU).2 _ hfxU
  obtain ⟨s, hs, hsp, hcontrol⟩ := hmod x hxX r hr hrp
  refine ⟨s, hs, hsp, ?_⟩
  intro y hy
  obtain ⟨hyX, hxy⟩ := mem_metricBall.mp hy
  exact (preimage_mem_iff hf).mpr ⟨hyX,
    hball _ (mem_metricBall.mpr ⟨function_value_mem hf hyX, hcontrol y hyX hxy⟩)⟩

/-- **Source:** Jech, Chapter 4, distance-coordinate estimate in Exercise 4.20, p.45.
**Statement:** The difference between the distances of two points from one fixed center
is bounded in absolute value by the distance between the points.
**Proof:** Apply the triangle inequality in both directions and subtract the common distance.
**Formalization:** Absolute difference uses the proved internal real metric. -/
theorem metric_reverse_triangle {d X x y a : V} (hd : IsMetricOn d X)
    (hx : x ∈ˢ X) (hy : y ∈ˢ X) (ha : a ∈ˢ X) :
    realDistance (metricDistance d x a) (metricDistance d y a) ⊆ˢ metricDistance d x y := by
  have hxa := hd.distance_mem hx ha
  have hya := hd.distance_mem hy ha
  have hxy := hd.distance_mem hx hy
  apply (realAbs_le_iff (realSub_mem_realSet hxa hya)).mpr
  constructor
  · exact (realSub_subset_iff_add hxa hya hxy).mpr (hd.triangle x hx y hy a ha)
  · rw [realNeg_sub hxa hya]
    apply (realSub_subset_iff_add hya hxa hxy).mpr
    have h := hd.triangle y hy x hx a ha
    rw [hd.symmetry y hy x hx] at h
    exact h

/-- **Source:** Jech, Chapter 4, dense sequence in the hint to Exercise 4.20, p.45.
**Statement:** A nonempty separable metric space has an internal omega-sequence with dense range.
**Proof:** Its at most countable dense set is nonempty; turn its injection into omega
into a surjection from omega using one fixed fallback point.
**Formalization:** This is one enumeration witness, not a simultaneous choice of enumerations for a family. -/
theorem separable_metric_dense_sequence {d X : V} (hd : IsMetricOn d X)
    (hs : IsSeparable (metricTopology d X) X) (hne : ∃ x, x ∈ˢ X) :
    ∃ a, IsFunctionFrom a omega X ∧ IsTopologicallyDense (metricTopology d X) X (ran a) := by
  obtain ⟨D, hD, hcount⟩ := hs
  have hDne : ∃ x, x ∈ˢ D := by
    have hXne := nonempty_iff_ne_empty.mp hne
    obtain ⟨x, _, hxD⟩ := hD.2 X (metricTopology_isTopology hd).whole_mem hXne
    exact ⟨x, hxD⟩
  obtain ⟨a, ha⟩ := projectsOnto_of_cardinalLE hcount.cardinalLE hDne
  refine ⟨a, ⟨ha.1.1, ha.1.2.1, Subset.trans ha.1.2.2 hD.1⟩, ?_⟩
  rw [ha.2]
  exact hD

/-- **Source:** Jech, Chapter 4, least-index approximation in Exercise 4.20, p.45.
**Statement:** A sequence with dense range has an index whose value is within any
positive radius of a given carrier point.
**Proof:** Meet the open ball with the dense range and read one domain preimage.
**Formalization:** Later constructions take the least such natural index. -/
theorem dense_sequence_near {d X a x r : V} (hd : IsMetricOn d X)
    (ha : IsFunctionFrom a omega X) (hD : IsTopologicallyDense (metricTopology d X) X (ran a))
    (hx : x ∈ˢ X) (hr : r ∈ˢ realSet) (hrp : RealLT realZero r) :
    ∃ n, n ∈ˢ omega ∧ RealLT (metricDistance d x (value a n)) r := by
  obtain ⟨c, hc, hxc⟩ := dense_center_in_ball hd hD hx hr hrp
  obtain ⟨n, hn⟩ := mem_ran.mp hc
  have hnω : n ∈ˢ omega := ha.2.1 ▸ mem_dom.mpr ⟨c, hn⟩
  exact ⟨n, hnω, (value_eq_of_pair ha.1 hn).symm ▸ hxc⟩

/-!
## Closed metric sets are G delta sets

For a subset $A$ of a metric space and a positive radius $r$, take
the union of the radius-$r$ balls centered at points of $A$. These
are open neighborhoods of $A$. Intersecting them over the fixed
dyadic sequence of radii gives exactly the closure of $A$.
Consequently every closed metric subset is a $G_\delta$ set.

<details class="proof" markdown="1">
<summary>Proof of the neighborhood-intersection formula</summary>

A closure point is within every positive radius of some point of
$A$, since its corresponding ball meets $A$. Conversely, if a point
belongs to all the dyadic neighborhoods, every open neighborhood of
it contains a small ball and then contains a point of $A$ supplied
by a still smaller dyadic neighborhood. This is precisely the closure
criterion. No sequence of the approximating points is selected.

</details>
-/

/-- **Source:** Jech, Chapter 4, indexed intersections for G delta sets, pp.42,45.
**Statement:** Membership in the intersection of a function's range is membership
in the ambient carrier and in every value at a domain position.
**Proof:** Values belong to the range, and every range member has a domain preimage.
**Formalization:** Converts actual set-family intersections to their exact index form. -/
theorem mem_familyInter_function {f I C X x : V} (hf : IsFunctionFrom f I C) :
    x ∈ˢ familyInter X (ran f) ↔ x ∈ˢ X ∧ ∀ n, n ∈ˢ I → x ∈ˢ value f n := by
  constructor
  · intro hx
    obtain ⟨hxX, hall⟩ := mem_familyInter.mp hx
    exact ⟨hxX, fun n hn => hall _ (value_mem_ran hf.1 (hf.2.1.symm ▸ hn))⟩
  · rintro ⟨hxX, hall⟩
    apply mem_familyInter.mpr
    refine ⟨hxX, ?_⟩
    intro U hU
    obtain ⟨n, hn⟩ := mem_ran.mp hU
    have hnI : n ∈ˢ I := hf.2.1 ▸ mem_dom.mpr ⟨U, hn⟩
    exact value_eq_of_pair hf.1 hn ▸ hall n hnI

/-- **Source:** Jech, Chapter 4, finite intersections of G delta sets, pp.42,45.
**Statement:** The intersection of two G delta subsets is G delta.
**Proof:** At each natural index intersect the two open sets supplied by the two sequences.
**Formalization:** Constructs a single internal omega-sequence of open intersections. -/
theorem IsGDelta.inter {T X A B : V} (hT : IsTopologyOn T X)
    (hA : IsGDelta T X A) (hB : IsGDelta T X B) : IsGDelta T X (inter A B) := by
  obtain ⟨F, hF, rfl⟩ := hA
  obtain ⟨G, hG, rfl⟩ := hB
  have hH : IsFunctionFrom (graph omega (fun n => Jech.Chapter01.inter (value F n) (value G n))) omega T :=
    graph_isFunctionFrom (fun _ hn => hT.inter_mem (function_value_mem hF hn) (function_value_mem hG hn))
  refine ⟨graph omega (fun n => Jech.Chapter01.inter (value F n) (value G n)), hH, ?_⟩
  apply ext
  intro x
  rw [mem_inter, mem_familyInter_function hF, mem_familyInter_function hG, mem_familyInter_function hH]
  constructor
  · rintro ⟨⟨hxX, hxF⟩, ⟨_, hxG⟩⟩
    refine ⟨hxX, ?_⟩
    intro n hn
    rw [value_graph_on _ _ hn]
    exact mem_inter.mpr ⟨hxF n hn, hxG n hn⟩
  · rintro ⟨hxX, hxH⟩
    have hall : ∀ n, n ∈ˢ omega → x ∈ˢ value F n ∧ x ∈ˢ value G n := by
      intro n hn
      have h := hxH n hn
      rw [value_graph_on _ _ hn] at h
      exact mem_inter.mp h
    exact ⟨⟨hxX, fun n hn => (hall n hn).1⟩, ⟨hxX, fun n hn => (hall n hn).2⟩⟩

/-- **Source:** Jech, Chapter 4, open neighborhoods of a metric subset, pp.42,45.
**Definition:** The radius-r neighborhood is the union of all radius-r balls centered in the subset.
**Rationale:** It records proximity to the subset without requiring a nearest point.
**Formalization:** Replacement and Union form an actual internal open-family union. -/
noncomputable def metricNeighborhood (d X A r : V) : V :=
  sUnion (image (fun a => metricBall d X a r) A)

/-- **Source:** Jech, Chapter 4, metric neighborhood membership, pp.42,45.
**Statement:** A neighborhood member lies in the carrier and is within the radius of some subset point.
**Proof:** Unpack the union, its image family, and ball membership.
**Formalization:** The witnessing subset point remains an explicit internal element. -/
theorem mem_metricNeighborhood {d X A r x : V} :
    x ∈ˢ metricNeighborhood d X A r ↔
      x ∈ˢ X ∧ ∃ a, a ∈ˢ A ∧ RealLT (metricDistance d a x) r := by
  constructor
  · intro hx
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hU
    exact ⟨(mem_metricBall.mp hxU).1, a, ha, (mem_metricBall.mp hxU).2⟩
  · rintro ⟨hxX, a, ha, hax⟩
    exact mem_sUnion.mpr ⟨metricBall d X a r, mem_image.mpr ⟨a, ha, rfl⟩,
      mem_metricBall.mpr ⟨hxX, hax⟩⟩

/-- **Source:** Jech, Chapter 4, open metric neighborhoods, pp.42,45.
**Statement:** Every real-radius neighborhood of a carrier subset is open.
**Proof:** It is a union of open metric balls with carrier centers.
**Formalization:** The union is over an actual internal image family. -/
theorem metricNeighborhood_open {d X A r : V} (hd : IsMetricOn d X)
    (hA : A ⊆ˢ X) (hr : r ∈ˢ realSet) : metricNeighborhood d X A r ∈ˢ metricTopology d X := by
  apply (metricTopology_isTopology hd).union_mem
  intro U hU
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hU
  exact metricBall_open hd (hA a ha) hr

/-- **Source:** Jech, Chapter 4, closed metric sets as G delta sets, pp.42,45.
**Statement:** The closure of every metric carrier subset is a G delta set.
**Proof:** Its closure is the intersection of the open neighborhoods at all dyadic radii.
**Formalization:** Supplies the exact internal omega-sequence and proves equality with the closure carrier. -/
theorem metric_closure_isGDelta {d X A : V} (hd : IsMetricOn d X) (hA : A ⊆ˢ X) :
    IsGDelta (metricTopology d X) X (topologicalClosure (metricTopology d X) X A) := by
  let F := graph omega (fun n => metricNeighborhood d X A (dyadicRadius n))
  have hF : IsFunctionFrom F omega (metricTopology d X) :=
    graph_isFunctionFrom (fun _ _ => metricNeighborhood_open hd hA (dyadicRadius_mem _))
  refine ⟨F, hF, ?_⟩
  apply ext
  intro x
  rw [mem_topologicalClosure (metricTopology_isTopology hd), mem_familyInter_function hF]
  constructor
  · rintro ⟨hxX, hclosure⟩
    refine ⟨hxX, ?_⟩
    intro n hn
    rw [show value F n = metricNeighborhood d X A (dyadicRadius n) from value_graph_on _ _ hn]
    obtain ⟨a, haB, haA⟩ := hclosure (metricBall d X x (dyadicRadius n))
      (metricBall_open hd hxX (dyadicRadius_mem n))
      (metricBall_center hd hxX (dyadicRadius_pos n))
    have hxa := (mem_metricBall.mp haB).2
    rw [hd.symmetry x hxX a (hA a haA)] at hxa
    exact mem_metricNeighborhood.mpr ⟨hxX, a, haA, hxa⟩
  · rintro ⟨hxX, hnear⟩
    refine ⟨hxX, ?_⟩
    intro U hU hxU
    obtain ⟨e, he, hep, hball⟩ := (mem_metricTopology.mp hU).2 x hxU
    obtain ⟨n, hn, hsmall⟩ := dyadicRadius_small he hep
    have h := hnear n hn
    rw [show value F n = metricNeighborhood d X A (dyadicRadius n) from value_graph_on _ _ hn] at h
    obtain ⟨_, a, ha, hax⟩ := mem_metricNeighborhood.mp h
    rw [hd.symmetry a (hA a ha) x hxX] at hax
    exact ⟨a, hball a (mem_metricBall.mpr ⟨hA a ha, hax.trans hsmall⟩), ha⟩

/-- **Source:** Jech, Chapter 4, closed metric sets as G delta sets, pp.42,45.
**Statement:** Every closed subset of a metric space is G delta.
**Proof:** A closed subset equals its closure, whose dyadic neighborhood representation is explicit.
**Formalization:** Includes the empty closed subset without a separate nonempty premise. -/
theorem metric_closed_isGDelta {d X A : V} (hd : IsMetricOn d X)
    (hA : IsClosed (metricTopology d X) X A) : IsGDelta (metricTopology d X) X A := by
  have h := metric_closure_isGDelta hd hA.1
  rw [closure_eq_of_closed (metricTopology_isTopology hd) hA] at h
  exact h

/-!
## Distances from a dense sequence

Fix a metric bounded by one and a sequence whose range is dense. The
profile of a point is its sequence of distances from these centers.
Each coordinate lies in $[0,1]$, so the profile is an actual point of
the Hilbert cube constructed in the preceding module.

<details class="proof" markdown="1">
<summary>Why the profile is a topological embedding</summary>

The reverse triangle inequality gives
$|d(x,a_n)-d(y,a_n)|\leq d(x,y)$ in every coordinate. Since the cube
weights are at most one, its supremum metric satisfies
$D(F(x),F(y))\leq d(x,y)$, proving continuity.

If two profiles agree, choose a center close to one of the points.
It is equally close to the other; the triangle inequality then forces
the two points to agree. For inverse continuity near $F(x)$, choose a
center $a_n$ close to $x$. Control of this one distance coordinate
forces $y$ close to the same center, and hence close to $x$. The
coordinate weight changes the required cube radius but does not
affect the argument.

</details>
-/

/-- **Source:** Jech, Chapter 4, hint to Exercise 4.20, p.45.
**Definition:** The distance profile at x lists its distances from the sequence's centers.
**Rationale:** A dense sequence provides countably many coordinates that distinguish points.
**Formalization:** This is an internal function graph with domain omega. -/
noncomputable def distanceProfile (d a x : V) : V :=
  graph omega (fun n => metricDistance d x (value a n))

/-- **Source:** Jech, Chapter 4, hint to Exercise 4.20, p.45.
**Statement:** Every natural coordinate of a distance profile is the stated distance.
**Proof:** Evaluate the graph on its domain.
**Formalization:** No off-domain evaluation is asserted. -/
theorem value_distanceProfile {d a x n : V} (hn : n ∈ˢ omega) :
    value (distanceProfile d a x) n = metricDistance d x (value a n) :=
  value_graph_on _ _ hn

/-- **Source:** Jech, Chapter 4, bounded metric correction to Exercise 4.20, p.45.
**Statement:** A bounded metric's distance profile belongs to the Hilbert cube.
**Proof:** Each coordinate is a nonnegative real bounded by one.
**Formalization:** Explicitly supplies the metric bound that the source hint needs. -/
theorem distanceProfile_mem {d X a x : V} (hd : IsMetricOn d X)
    (hb : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → metricDistance d x y ⊆ˢ realOne)
    (ha : IsFunctionFrom a omega X) (hx : x ∈ˢ X) :
    distanceProfile d a x ∈ˢ hilbertCube := by
  apply mem_hilbertCube.mpr
  apply graph_isFunctionFrom
  intro n hn
  have hnX := function_value_mem ha hn
  exact mem_unitInterval.mpr ⟨hd.distance_mem hx hnX,
    hd.nonnegative x hx _ hnX, hb x hx _ hnX⟩

/-- **Source:** Jech, Chapter 4, internal embedding in Exercise 4.20, p.45.
**Definition:** The profile map assigns to every carrier point its distance sequence.
**Rationale:** Its range will be the required subspace of the cube.
**Formalization:** Replacement gives an actual graph on the original carrier. -/
noncomputable def distanceProfileMap (d X a : V) : V := graph X (distanceProfile d a)

/-- **Source:** Jech, Chapter 4, profile map evaluation, p.45.
**Statement:** Evaluating the profile map at a carrier point gives its profile.
**Proof:** Graph evaluation on the declared domain.
**Formalization:** Keeps the two levels of function graphs connected. -/
theorem value_distanceProfileMap {d X a x : V} (hx : x ∈ˢ X) :
    value (distanceProfileMap d X a) x = distanceProfile d a x := value_graph_on _ _ hx

/-- **Source:** Jech, Chapter 4, profile map codomain, p.45.
**Statement:** The profile map is an internal function from the metric carrier into the cube.
**Proof:** Every profile has unit-interval coordinates.
**Formalization:** The exact domain and range bound are proved. -/
theorem distanceProfileMap_isFunction {d X a : V} (hd : IsMetricOn d X)
    (hb : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → metricDistance d x y ⊆ˢ realOne)
    (ha : IsFunctionFrom a omega X) : IsFunctionFrom (distanceProfileMap d X a) X hilbertCube :=
  graph_isFunctionFrom (fun _ hx => distanceProfile_mem hd hb ha hx)

/-- **Source:** Jech, Chapter 4, continuity estimate for Exercise 4.20, p.45.
**Statement:** The cube distance between two profiles is at most their original distance.
**Proof:** Bound every weighted coordinate by the reverse triangle inequality.
**Formalization:** The supremum bound is for the previously constructed cube metric. -/
theorem distanceProfile_lipschitz {d X a x y : V} (hd : IsMetricOn d X)
    (hb : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → metricDistance d x y ⊆ˢ realOne)
    (ha : IsFunctionFrom a omega X) (hx : x ∈ˢ X) (hy : y ∈ˢ X) :
    hilbertDistance (distanceProfile d a x) (distanceProfile d a y) ⊆ˢ metricDistance d x y := by
  apply hilbertDistance_le
  intro n hn
  apply Subset.trans (hilbertCoordinateDistance_le_coordinate
    (distanceProfile_mem hd hb ha hx) (distanceProfile_mem hd hb ha hy) hn)
  rw [value_distanceProfile hn, value_distanceProfile hn]
  exact metric_reverse_triangle hd hx hy (function_value_mem ha hn)

/-- **Source:** Jech, Chapter 4, continuity of the embedding, Exercise 4.20, p.45.
**Statement:** The distance-profile map is continuous into the Hilbert cube.
**Proof:** Its Lipschitz estimate permits the same input and output radius.
**Formalization:** Continuity uses the actual metric topologies and graph. -/
theorem distanceProfileMap_continuous {d X a : V} (hd : IsMetricOn d X)
    (hb : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → metricDistance d x y ⊆ˢ realOne)
    (ha : IsFunctionFrom a omega X) :
    IsContinuousFrom (distanceProfileMap d X a) X (metricTopology d X) hilbertCube hilbertTopology := by
  apply metric_continuous_of_modulus (distanceProfileMap_isFunction hd hb ha)
  intro x hx e he hep
  refine ⟨e, he, hep, ?_⟩
  intro y hy hxy
  rw [value_distanceProfileMap hx, value_distanceProfileMap hy,
    metricDistance_hilbertMetric (distanceProfile_mem hd hb ha hx) (distanceProfile_mem hd hb ha hy)]
  exact RealLT.of_subset_of_lt (distanceProfile_lipschitz hd hb ha hx hy) hxy

private theorem profile_sum_lt {x y r : V} (hx : x ∈ˢ realSet) (hy : y ∈ˢ realSet)
    (hr : r ∈ˢ realSet) (hxr : RealLT x r) (hyr : RealLT y r) :
    RealLT (realAdd x y) (realAdd r r) :=
  (realAdd_lt_add_right hx hr hy hxr).trans (realAdd_lt_add_left hy hr hr hyr)

/-- **Source:** Jech, Chapter 4, injectivity in Exercise 4.20, p.45.
**Statement:** Profiles with respect to a dense sequence distinguish all carrier points.
**Proof:** An arbitrarily close center has equal distance from both points; the triangle inequality
would otherwise contradict their positive separation.
**Formalization:** The proof uses only one center for one proposed pair of distinct points. -/
theorem distanceProfile_injective {d X a x y : V} (hd : IsMetricOn d X)
    (ha : IsFunctionFrom a omega X) (hD : IsTopologicallyDense (metricTopology d X) X (ran a))
    (hx : x ∈ˢ X) (hy : y ∈ˢ X) (heq : distanceProfile d a x = distanceProfile d a y) : x = y := by
  classical
  apply Classical.byContradiction
  intro hne
  obtain ⟨r, hr, hrp, hrr⟩ := real_positive_small_sum (hd.distance_mem hx hy) (hd.distance_pos hx hy hne)
  obtain ⟨n, hn, hxn⟩ := dense_sequence_near hd ha hD hx hr hrp
  have hnX := function_value_mem ha hn
  have he := congrArg (fun f => value f n) heq
  rw [value_distanceProfile hn, value_distanceProfile hn] at he
  have hny : RealLT (metricDistance d (value a n) y) r := by
    rw [hd.symmetry _ hnX y hy, ← he]
    exact hxn
  have h := RealLT.of_subset_of_lt (hd.triangle x hx _ hnX y hy)
    ((profile_sum_lt (hd.distance_mem hx hnX) (hd.distance_mem hnX hy) hr hxn hny).trans hrr)
  exact h.2 rfl

/-- **Source:** Jech, Chapter 4, internal embedding in Exercise 4.20, p.45.
**Statement:** The profile map is an injection into the cube when the centers are dense.
**Proof:** Combine profile membership with separation of points.
**Formalization:** This is the full set-coded injection, not only an external assignment. -/
theorem distanceProfileMap_isInjection {d X a : V} (hd : IsMetricOn d X)
    (hb : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → metricDistance d x y ⊆ˢ realOne)
    (ha : IsFunctionFrom a omega X) (hD : IsTopologicallyDense (metricTopology d X) X (ran a)) :
    IsInjectionFrom (distanceProfileMap d X a) X hilbertCube :=
  graph_isInjectionFrom (fun _ hx => distanceProfile_mem hd hb ha hx)
    (fun _ _ hx hy he => distanceProfile_injective hd ha hD hx hy he)

/-- **Source:** Jech, Chapter 4, inverse continuity in Exercise 4.20, p.45.
**Statement:** At each profile, sufficiently small cube distance forces any other source point
to be within a prescribed positive original-metric radius.
**Proof:** Use one nearby dense center and control its coordinate by its positive cube weight.
**Formalization:** Gives a precise local modulus for the inverse on the actual image. -/
theorem distanceProfile_inverse_modulus {d X a x e : V} (hd : IsMetricOn d X)
    (hb : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → metricDistance d x y ⊆ˢ realOne)
    (ha : IsFunctionFrom a omega X) (hD : IsTopologicallyDense (metricTopology d X) X (ran a))
    (hx : x ∈ˢ X) (he : e ∈ˢ realSet) (hep : RealLT realZero e) :
    ∃ s, s ∈ˢ realSet ∧ RealLT realZero s ∧ ∀ y, y ∈ˢ X →
      RealLT (hilbertDistance (distanceProfile d a x) (distanceProfile d a y)) s →
        RealLT (metricDistance d x y) e := by
  obtain ⟨r, hr, hrp, hrr⟩ := real_positive_small_sum he hep
  obtain ⟨n, hn, hxn⟩ := dense_sequence_near hd ha hD hx hr hrp
  have hnX := function_value_mem ha hn
  have hxnR := hd.distance_mem hx hnX
  have hgapR := realSub_mem_realSet hr hxnR
  have hgapp := (realSub_pos_iff hr hxnR).mpr hxn
  refine ⟨realMul (dyadicRadius n) (realSub r (metricDistance d x (value a n))),
    realMul_mem_realSet (dyadicRadius_mem n) hgapR,
    realMul_pos (dyadicRadius_mem n) hgapR (dyadicRadius_pos n) hgapp, ?_⟩
  intro y hy hclose
  have hynR := hd.distance_mem hy hnX
  have hcoord := hilbertDistance_controls_coordinate (distanceProfile_mem hd hb ha hx)
    (distanceProfile_mem hd hb ha hy) hn hgapR hclose
  rw [value_distanceProfile hn, value_distanceProfile hn] at hcoord
  have hyn := ((realDistance_lt_iff hxnR hynR hgapR).mp hcoord).2
  rw [realAdd_comm _ (realSub _ _), realSub_add_cancel hr hxnR] at hyn
  have hny : RealLT (metricDistance d (value a n) y) r := by
    rw [hd.symmetry _ hnX y hy]
    exact hyn
  exact RealLT.of_subset_of_lt (hd.triangle x hx _ hnX y hy)
    ((profile_sum_lt hxnR (hd.distance_mem hnX hy) hr hxn hny).trans hrr)

/-- **Source:** Jech, Chapter 4, embedding part of Exercise 4.20, p.45.
**Statement:** The distance-profile map is a homeomorphism onto its range with the cube subspace topology.
**Proof:** Its injection gives the inverse graph; the forward Lipschitz estimate and inverse local
modulus give continuity in both directions.
**Formalization:** The image is the exact internal range of the graph. -/
theorem distanceProfileMap_homeomorphism {d X a : V} (hd : IsMetricOn d X)
    (hb : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → metricDistance d x y ⊆ˢ realOne)
    (ha : IsFunctionFrom a omega X) (hD : IsTopologicallyDense (metricTopology d X) X (ran a)) :
    IsHomeomorphismFrom (distanceProfileMap d X a) X (metricTopology d X)
      (ran (distanceProfileMap d X a)) (subspaceTopology hilbertTopology (ran (distanceProfileMap d X a))) := by
  have hi := distanceProfileMap_isInjection hd hb ha hD
  have hbij := hi.toRange
  have hinv := inverse_isBijectionFrom hbij
  refine ⟨hbij, (distanceProfileMap_continuous hd hb ha).toRange, ?_⟩
  unfold hilbertTopology
  rw [← restrictedMetric_topology hilbert_metric hi.1.2.2]
  apply metric_continuous_of_modulus hinv.1
  intro z hz e he hep
  have hx := function_value_mem hinv.1 hz
  obtain ⟨s, hs, hsp, hmod⟩ := distanceProfile_inverse_modulus hd hb ha hD hx he hep
  refine ⟨s, hs, hsp, ?_⟩
  intro w hw hzw
  apply hmod _ (function_value_mem hinv.1 hw)
  rw [metricDistance_restricted hilbert_metric hi.1.2.2 hz hw,
    metricDistance_hilbertMetric (hi.1.2.2 z hz) (hi.1.2.2 w hw)] at hzw
  rw [← value_distanceProfileMap hx, bijection_value_inverse hbij hz,
    ← value_distanceProfileMap (function_value_mem hinv.1 hw), bijection_value_inverse hbij hw]
  exact hzw

/-!
## Recognizing the image as a G delta set

For a positive real $r$, consider all cube-open sets $U$ whose
preimages under the profile map have diameter less than $r$ in the
original metric. Let $G_r$ be their union. Inverse continuity shows
that every profile belongs to every $G_r$.

We claim that the image is exactly
$$\overline{F[X]}\cap\bigcap_{n\in\omega}G_{2^{-n-1}}.$$
This is a $G_\delta$ set because the closure is closed in a metric
space and each $G_r$ is open. The nontrivial inclusion uses
completeness of the original metric, rather than completeness of
the metric induced on the image by the cube.

<details class="proof" markdown="1">
<summary>Solution of the image-identification step</summary>

Let $z$ lie in the displayed intersection. The profiles of the dense
centers approach every point of the image closure. For each dyadic
scale, take the least natural index of a center whose profile is
within that scale of $z$. This specifies a sequence without making
an arbitrary choice at each stage.

The selected profiles converge to $z$. Given any positive original
metric error, choose a smaller dyadic scale and an open neighborhood
$U$ of $z$ whose profile preimage has diameter below that scale.
Eventually all selected profiles lie in $U$, so their original
centers are Cauchy. Completeness gives a limit $x$. The forward
Lipschitz estimate shows that their profiles converge to $F(x)$.
Uniqueness of limits in the cube gives $z=F(x)$, as required.

</details>
-/

/-- **Source:** Jech, Chapter 4, convergence used in Exercise 4.20, p.45.
**Statement:** A convergent metric sequence eventually belongs to every open neighborhood of its limit.
**Proof:** Use a positive ball inside that neighborhood and the convergence tail.
**Formalization:** The tail bound is an internal natural ordinal. -/
theorem MetricConverges.eventually_mem_open {d X f x U : V} (hd : IsMetricOn d X)
    (hf : MetricConverges d X f x) (hU : U ∈ˢ metricTopology d X) (hxU : x ∈ˢ U) :
    ∃ N, N ∈ˢ omega ∧ ∀ n, n ∈ˢ omega → N ⊆ˢ n → value f n ∈ˢ U := by
  obtain ⟨e, he, hep, hball⟩ := (mem_metricTopology.mp hU).2 x hxU
  obtain ⟨N, hN, htail⟩ := hf.2.2 e he hep
  refine ⟨N, hN, ?_⟩
  intro n hn hNn
  have hnX := function_value_mem hf.1 hn
  apply hball _ (mem_metricBall.mpr ⟨hnX, ?_⟩)
  rw [hd.symmetry x hf.2.1 _ hnX]
  exact htail n hn hNn

/-- **Source:** Jech, Chapter 4, continuous profile limits in Exercise 4.20, p.45.
**Statement:** Profiles of a convergent source sequence converge to the profile of its limit.
**Proof:** The profile distance is bounded by the original metric distance.
**Formalization:** Uses composition of the two internal function graphs. -/
theorem MetricConverges.distanceProfiles {d X a f x : V} (hd : IsMetricOn d X)
    (hb : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → metricDistance d x y ⊆ˢ realOne)
    (ha : IsFunctionFrom a omega X) (hf : MetricConverges d X f x) :
    MetricConverges hilbertMetric hilbertCube (compose (distanceProfileMap d X a) f) (distanceProfile d a x) := by
  have hmap := distanceProfileMap_isFunction hd hb ha
  refine ⟨compose_isFunctionFrom hmap hf.1, distanceProfile_mem hd hb ha hf.2.1, ?_⟩
  intro e he hep
  obtain ⟨N, hN, htail⟩ := hf.2.2 e he hep
  refine ⟨N, hN, ?_⟩
  intro n hn hNn
  have hnX := function_value_mem hf.1 hn
  rw [value_compose_from hmap hf.1 hn, value_distanceProfileMap hnX,
    metricDistance_hilbertMetric (distanceProfile_mem hd hb ha hnX) (distanceProfile_mem hd hb ha hf.2.1)]
  exact RealLT.of_subset_of_lt (distanceProfile_lipschitz hd hb ha hnX hf.2.1) (htail n hn hNn)

/-- **Source:** Jech, Chapter 4, G delta image construction in Exercise 4.20, p.45.
**Definition:** Union all cube-open sets whose profile preimages have original diameter less than r.
**Rationale:** Membership says that one ambient neighborhood controls the original metric.
**Formalization:** Separation of the internal topology followed by Union gives an actual open set. -/
noncomputable def profileSmallNeighborhood (d X a r : V) : V :=
  sUnion (sep hilbertTopology (fun U => ∀ x, x ∈ˢ X → distanceProfile d a x ∈ˢ U →
    ∀ y, y ∈ˢ X → distanceProfile d a y ∈ˢ U → RealLT (metricDistance d x y) r))

/-- **Source:** Jech, Chapter 4, small-preimage neighborhoods in Exercise 4.20, p.45.
**Statement:** Membership supplies a cube-open neighborhood and its precise diameter estimate.
**Proof:** Unpack Union and Separation.
**Formalization:** No numerical diameter supremum is required. -/
theorem mem_profileSmallNeighborhood {d X a r z : V} :
    z ∈ˢ profileSmallNeighborhood d X a r ↔
      ∃ U, U ∈ˢ hilbertTopology ∧ z ∈ˢ U ∧
        ∀ x, x ∈ˢ X → distanceProfile d a x ∈ˢ U →
          ∀ y, y ∈ˢ X → distanceProfile d a y ∈ˢ U → RealLT (metricDistance d x y) r := by
  constructor
  · intro hz
    obtain ⟨U, hU, hzU⟩ := mem_sUnion.mp hz
    exact ⟨U, (mem_sep.mp hU).1, hzU, (mem_sep.mp hU).2⟩
  · rintro ⟨U, hU, hzU, hdiam⟩
    exact mem_sUnion.mpr ⟨U, mem_sep.mpr ⟨hU, hdiam⟩, hzU⟩

/-- **Source:** Jech, Chapter 4, G delta image construction in Exercise 4.20, p.45.
**Statement:** Every small-preimage neighborhood union is cube-open.
**Proof:** Every member of its defining family is cube-open.
**Formalization:** Arbitrary union closure of the actual cube topology suffices. -/
theorem profileSmallNeighborhood_open (d X a r : V) :
    profileSmallNeighborhood d X a r ∈ˢ hilbertTopology :=
  hilbert_isTopology.union_mem _ (fun _ hU => (mem_sep.mp hU).1)

/-- **Source:** Jech, Chapter 4, image containment in the G delta construction, p.45.
**Statement:** Every profile belongs to the small-preimage neighborhood union for every positive radius.
**Proof:** Inverse continuity gives a neighborhood whose preimage lies in a small source ball;
the triangle inequality bounds its pairwise distances.
**Formalization:** Only one local radius and neighborhood are chosen for the stated point. -/
theorem distanceProfile_mem_smallNeighborhood {d X a x r : V} (hd : IsMetricOn d X)
    (hb : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → metricDistance d x y ⊆ˢ realOne)
    (ha : IsFunctionFrom a omega X) (hD : IsTopologicallyDense (metricTopology d X) X (ran a))
    (hx : x ∈ˢ X) (hr : r ∈ˢ realSet) (hrp : RealLT realZero r) :
    distanceProfile d a x ∈ˢ profileSmallNeighborhood d X a r := by
  obtain ⟨e, he, hep, hee⟩ := real_positive_small_sum hr hrp
  obtain ⟨s, hs, hsp, hmod⟩ := distanceProfile_inverse_modulus hd hb ha hD hx he hep
  have hxH := distanceProfile_mem hd hb ha hx
  apply mem_profileSmallNeighborhood.mpr
  refine ⟨metricBall hilbertMetric hilbertCube (distanceProfile d a x) s,
    metricBall_open hilbert_metric hxH hs, metricBall_center hilbert_metric hxH hsp, ?_⟩
  intro y hy hyU z hz hzU
  have hxy := (mem_metricBall.mp hyU).2
  have hxz := (mem_metricBall.mp hzU).2
  rw [metricDistance_hilbertMetric hxH (distanceProfile_mem hd hb ha hy)] at hxy
  rw [metricDistance_hilbertMetric hxH (distanceProfile_mem hd hb ha hz)] at hxz
  have hyx := hmod y hy hxy
  rw [hd.symmetry x hx y hy] at hyx
  exact RealLT.of_subset_of_lt (hd.triangle y hy x hx z hz)
    ((profile_sum_lt (hd.distance_mem hy hx) (hd.distance_mem hx hz) he hyx (hmod z hz hxz)).trans hee)

/-- **Source:** Jech, Chapter 4, closure approximation in Exercise 4.20, p.45.
**Statement:** Every point of the profile-image closure is arbitrarily close to a profile of a dense center.
**Proof:** First approach it by an image point, then approach that source point by one dense center;
use the profile Lipschitz bound and the cube triangle inequality.
**Formalization:** Returns a natural index, enabling a canonical least-index sequence. -/
theorem distanceProfile_near_closure {d X a z r : V} (hd : IsMetricOn d X)
    (hb : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → metricDistance d x y ⊆ˢ realOne)
    (ha : IsFunctionFrom a omega X) (hD : IsTopologicallyDense (metricTopology d X) X (ran a))
    (hz : z ∈ˢ topologicalClosure hilbertTopology hilbertCube (ran (distanceProfileMap d X a)))
    (hr : r ∈ˢ realSet) (hrp : RealLT realZero r) :
    ∃ n, n ∈ˢ omega ∧ RealLT (hilbertDistance (distanceProfile d a (value a n)) z) r := by
  obtain ⟨hzH, hclosure⟩ := (mem_topologicalClosure hilbert_isTopology).mp hz
  obtain ⟨e, he, hep, hee⟩ := real_positive_small_sum hr hrp
  obtain ⟨w, hwB, hw⟩ := hclosure (metricBall hilbertMetric hilbertCube z e)
    (metricBall_open hilbert_metric hzH he) (metricBall_center hilbert_metric hzH hep)
  obtain ⟨x, hxpair⟩ := mem_ran.mp hw
  have hmap := distanceProfileMap_isFunction hd hb ha
  have hx : x ∈ˢ X := hmap.2.1 ▸ mem_dom.mpr ⟨w, hxpair⟩
  have hwEq : w = distanceProfile d a x := (value_eq_of_pair hmap.1 hxpair).symm.trans (value_distanceProfileMap hx)
  obtain ⟨n, hn, hxn⟩ := dense_sequence_near hd ha hD hx he hep
  have hnX := function_value_mem ha hn
  have hxH := distanceProfile_mem hd hb ha hx
  have hnH := distanceProfile_mem hd hb ha hnX
  have hnx : RealLT (hilbertDistance (distanceProfile d a (value a n)) (distanceProfile d a x)) e := by
    have h := distanceProfile_lipschitz hd hb ha hnX hx
    rw [hd.symmetry _ hnX x hx] at h
    exact RealLT.of_subset_of_lt h hxn
  have hxz := (mem_metricBall.mp hwB).2
  rw [hwEq, metricDistance_hilbertMetric hzH hxH, hilbertDistance_symmetry hzH hxH] at hxz
  exact ⟨n, hn, RealLT.of_subset_of_lt (hilbertDistance_triangle hnH hxH hzH)
    ((profile_sum_lt (hilbertDistance_mem hnH hxH) (hilbertDistance_mem hxH hzH) he hnx hxz).trans hee)⟩

/-- **Source:** Jech, Chapter 4, canonical approximation in Exercise 4.20, p.45.
**Definition:** At each scale use the least dense-center index whose profile is close enough to z.
**Rationale:** Leastness determines the choice uniquely.
**Formalization:** The specification is asserted only for points of the image closure. -/
noncomputable def profileApproxIndex (d a z k : V) : V :=
  ordinalLeast omega (fun n => RealLT (hilbertDistance (distanceProfile d a (value a n)) z) (dyadicRadius k))

/-- **Source:** Jech, Chapter 4, canonical approximation in Exercise 4.20, p.45.
**Statement:** The selected approximation index is natural and achieves the required dyadic error.
**Proof:** Apply ordinal least-witness selection to the proved dense-center approximation.
**Formalization:** Its existence does not use a choice of one index for each stage. -/
theorem profileApproxIndex_spec {d X a z : V} (hd : IsMetricOn d X)
    (hb : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → metricDistance d x y ⊆ˢ realOne)
    (ha : IsFunctionFrom a omega X) (hD : IsTopologicallyDense (metricTopology d X) X (ran a))
    (hz : z ∈ˢ topologicalClosure hilbertTopology hilbertCube (ran (distanceProfileMap d X a))) (k : V) :
    profileApproxIndex d a z k ∈ˢ omega ∧
      RealLT (hilbertDistance (distanceProfile d a (value a (profileApproxIndex d a z k))) z) (dyadicRadius k) := by
  have h := ordinalLeast_spec ordinal_omega _
    (distanceProfile_near_closure hd hb ha hD hz (dyadicRadius_mem k) (dyadicRadius_pos k))
  exact ⟨h.1, h.2.1⟩

/-- **Source:** Jech, Chapter 4, approximation sequence in Exercise 4.20, p.45.
**Definition:** List the dense centers at the canonical approximation indices.
**Rationale:** This source sequence will be Cauchy when z belongs to all small-preimage unions.
**Formalization:** Replacement produces a single internal omega-sequence graph. -/
noncomputable def profileApproxSequence (d a z : V) : V :=
  graph omega (fun k => value a (profileApproxIndex d a z k))

/-- **Source:** Jech, Chapter 4, approximation sequence carrier, p.45.
**Statement:** The canonical approximating centers form a sequence in the original carrier.
**Proof:** Every selected index belongs to the dense sequence's domain.
**Formalization:** This supplies exact functionality for the completeness argument. -/
theorem profileApproxSequence_isFunction {d X a z : V} (hd : IsMetricOn d X)
    (hb : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → metricDistance d x y ⊆ˢ realOne)
    (ha : IsFunctionFrom a omega X) (hD : IsTopologicallyDense (metricTopology d X) X (ran a))
    (hz : z ∈ˢ topologicalClosure hilbertTopology hilbertCube (ran (distanceProfileMap d X a))) :
    IsFunctionFrom (profileApproxSequence d a z) omega X :=
  graph_isFunctionFrom (fun k _ => function_value_mem ha (profileApproxIndex_spec hd hb ha hD hz k).1)

/-- **Source:** Jech, Chapter 4, cube limit of approximations in Exercise 4.20, p.45.
**Statement:** The profiles of the canonical approximating sequence converge to the closure point z.
**Proof:** Their error is below the dyadic radius at their index, and these radii tend to zero.
**Formalization:** The sequence of profiles is graph composition, with all evaluations verified. -/
theorem profileApproxSequence_profiles_converge {d X a z : V} (hd : IsMetricOn d X)
    (hb : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → metricDistance d x y ⊆ˢ realOne)
    (ha : IsFunctionFrom a omega X) (hD : IsTopologicallyDense (metricTopology d X) X (ran a))
    (hz : z ∈ˢ topologicalClosure hilbertTopology hilbertCube (ran (distanceProfileMap d X a))) :
    MetricConverges hilbertMetric hilbertCube
      (compose (distanceProfileMap d X a) (profileApproxSequence d a z)) z := by
  have hseq := profileApproxSequence_isFunction hd hb ha hD hz
  have hmap := distanceProfileMap_isFunction hd hb ha
  have hzH := topologicalClosure_subset _ _ _ z hz
  refine ⟨compose_isFunctionFrom hmap hseq, hzH, ?_⟩
  intro e he hep
  obtain ⟨N, hN, htail⟩ := dyadicRadius_small_tail he hep
  refine ⟨N, hN, ?_⟩
  intro k hk hNk
  have hs := profileApproxIndex_spec hd hb ha hD hz k
  rw [value_compose_from hmap hseq hk, value_distanceProfileMap (function_value_mem hseq hk),
    show value (profileApproxSequence d a z) k = value a (profileApproxIndex d a z k) from value_graph_on _ _ hk,
    metricDistance_hilbertMetric (distanceProfile_mem hd hb ha (function_value_mem ha hs.1)) hzH]
  exact hs.2.trans (htail k hk hNk)

/-- **Source:** Jech, Chapter 4, completeness step in Exercise 4.20, p.45.
**Statement:** At a closure point belonging to every dyadic small-preimage neighborhood,
the canonical approximating source sequence is Cauchy.
**Proof:** Eventually its profiles belong to a neighborhood with arbitrarily small preimage diameter.
**Formalization:** One neighborhood is used for each requested error; no sequence of neighborhoods is chosen. -/
theorem profileApproxSequence_cauchy {d X a z : V} (hd : IsMetricOn d X)
    (hb : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → metricDistance d x y ⊆ˢ realOne)
    (ha : IsFunctionFrom a omega X) (hD : IsTopologicallyDense (metricTopology d X) X (ran a))
    (hz : z ∈ˢ topologicalClosure hilbertTopology hilbertCube (ran (distanceProfileMap d X a)))
    (hsmall : ∀ k, k ∈ˢ omega → z ∈ˢ profileSmallNeighborhood d X a (dyadicRadius k)) :
    IsCauchySequence d X (profileApproxSequence d a z) := by
  have hseq := profileApproxSequence_isFunction hd hb ha hD hz
  have hmap := distanceProfileMap_isFunction hd hb ha
  have hconv := profileApproxSequence_profiles_converge hd hb ha hD hz
  refine ⟨hseq, ?_⟩
  intro e he hep
  obtain ⟨k, hk, hke⟩ := dyadicRadius_small he hep
  obtain ⟨U, hU, hzU, hdiam⟩ := mem_profileSmallNeighborhood.mp (hsmall k hk)
  obtain ⟨N, hN, htail⟩ := hconv.eventually_mem_open hilbert_metric hU hzU
  have hprofile : ∀ n, n ∈ˢ omega → N ⊆ˢ n → distanceProfile d a (value (profileApproxSequence d a z) n) ∈ˢ U := by
    intro n hn hNn
    have h := htail n hn hNn
    rwa [value_compose_from hmap hseq hn, value_distanceProfileMap (function_value_mem hseq hn)] at h
  refine ⟨N, hN, ?_⟩
  intro m hm hNm n hn hNn
  exact (hdiam _ (function_value_mem hseq hm) (hprofile m hm hNm)
    _ (function_value_mem hseq hn) (hprofile n hn hNn)).trans hke

/-- **Source:** Jech, Chapter 4, image identification in Exercise 4.20, p.45.
**Statement:** For a complete bounded source metric, the image consists exactly of closure points
belonging to all the dyadic small-preimage neighborhood unions.
**Proof:** Image points satisfy inverse continuity. In the reverse direction, the canonical
source approximations are Cauchy; their limit's profile is z by uniqueness of cube limits.
**Formalization:** The equality is proved for the exact internal graph range. -/
theorem mem_distanceProfile_range_iff {d X a z : V} (hc : IsCompleteMetric d X)
    (hb : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → metricDistance d x y ⊆ˢ realOne)
    (ha : IsFunctionFrom a omega X) (hD : IsTopologicallyDense (metricTopology d X) X (ran a)) :
    z ∈ˢ ran (distanceProfileMap d X a) ↔
      z ∈ˢ topologicalClosure hilbertTopology hilbertCube (ran (distanceProfileMap d X a)) ∧
        ∀ k, k ∈ˢ omega → z ∈ˢ profileSmallNeighborhood d X a (dyadicRadius k) := by
  have hmap := distanceProfileMap_isFunction hc.1 hb ha
  constructor
  · intro hz
    refine ⟨subset_topologicalClosure hilbert_isTopology hmap.2.2 z hz, ?_⟩
    obtain ⟨x, hxpair⟩ := mem_ran.mp hz
    have hx : x ∈ˢ X := hmap.2.1 ▸ mem_dom.mpr ⟨z, hxpair⟩
    have hzEq := (value_eq_of_pair hmap.1 hxpair).symm.trans (value_distanceProfileMap hx)
    rw [hzEq]
    exact fun k _ => distanceProfile_mem_smallNeighborhood hc.1 hb ha hD hx (dyadicRadius_mem k) (dyadicRadius_pos k)
  · rintro ⟨hz, hsmall⟩
    obtain ⟨x, hxconv⟩ := hc.2 _ (profileApproxSequence_cauchy hc.1 hb ha hD hz hsmall)
    have hpx := hxconv.distanceProfiles hc.1 hb ha
    have hpz := profileApproxSequence_profiles_converge hc.1 hb ha hD hz
    have heq := hpx.unique hilbert_metric hpz
    rw [← heq, ← value_distanceProfileMap hxconv.2.1]
    exact value_mem_ran hmap.1 (hmap.2.1.symm ▸ hxconv.2.1)

/-- **Source:** Jech, Chapter 4, G delta conclusion of Exercise 4.20, p.45.
**Statement:** A complete bounded metric's dense-sequence profile image is a G delta subset of the cube.
**Proof:** Intersect the closed image closure with the countably many open small-preimage unions,
then use the exact image characterization.
**Formalization:** Exhibits an internal omega-sequence of open sets and a literal carrier equality. -/
theorem distanceProfile_range_isGDelta {d X a : V} (hc : IsCompleteMetric d X)
    (hb : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → metricDistance d x y ⊆ˢ realOne)
    (ha : IsFunctionFrom a omega X) (hD : IsTopologicallyDense (metricTopology d X) X (ran a)) :
    IsGDelta hilbertTopology hilbertCube (ran (distanceProfileMap d X a)) := by
  let F := graph omega (fun k => profileSmallNeighborhood d X a (dyadicRadius k))
  have hF : IsFunctionFrom F omega hilbertTopology :=
    graph_isFunctionFrom (fun _ _ => profileSmallNeighborhood_open _ _ _ _)
  have hG : IsGDelta hilbertTopology hilbertCube (familyInter hilbertCube (ran F)) := ⟨F, hF, rfl⟩
  have hC := metric_closure_isGDelta hilbert_metric (distanceProfileMap_isFunction hc.1 hb ha).2.2
  have hI := hC.inter hilbert_isTopology hG
  have heq : ran (distanceProfileMap d X a) =
      inter (topologicalClosure hilbertTopology hilbertCube (ran (distanceProfileMap d X a)))
        (familyInter hilbertCube (ran F)) := by
    apply ext
    intro z
    rw [mem_distanceProfile_range_iff hc hb ha hD, mem_inter, mem_familyInter_function hF]
    constructor
    · rintro ⟨hz, hsmall⟩
      refine ⟨hz, topologicalClosure_subset _ _ _ z hz, ?_⟩
      intro k hk
      rw [show value F k = profileSmallNeighborhood d X a (dyadicRadius k) from value_graph_on _ _ hk]
      exact hsmall k hk
    · rintro ⟨hz, _, hsmall⟩
      refine ⟨hz, ?_⟩
      intro k hk
      have h := hsmall k hk
      rwa [show value F k = profileSmallNeighborhood d X a (dyadicRadius k) from value_graph_on _ _ hk] at h
  exact heq.symm ▸ hI

/-!
## Returning to the topological definition of Polish space

A Polish space may initially be presented only by a homeomorphism
to a complete separable metric space. Normalize that metric, retain
one enumeration of a countable dense set, and apply the construction
above. Composing the two homeomorphisms gives the desired result for
the original topology.

The empty case needs no dense sequence: the empty graph identifies
it with the empty subspace of the cube, and that subspace is open.
This case also explains why nonemptiness was imposed only when
constructing a dense enumeration, not in the statement of the exercise.

<details class="proof" markdown="1">
<summary>Solution of Exercise 4.20</summary>

If the space is empty, use the empty cube subspace. Otherwise take
a complete separable metric presentation and replace its metric by
its minimum with one. This preserves the topology and completeness.
A nonempty at most countable dense set admits an omega-enumeration.
Its distance profiles yield a homeomorphism onto their image, and
the preceding intersection formula proves that the image is
$G_\delta$. Compose this homeomorphism with the original presentation.
All graph domains, subspace topologies, and image carriers agree
exactly in the formal statement below.

</details>
-/

/-- **Source:** Jech, Chapter 4, empty-space boundary in Exercise 4.20, p.45.
**Statement:** Every internal function with empty domain is continuous from a topology on the empty set.
**Proof:** Every open preimage is the empty set, which is open in the source topology.
**Formalization:** The target family need not have any extra property for this vacuous claim. -/
theorem continuous_from_empty {f T Y S : V} (hT : IsTopologyOn T empty)
    (hf : IsFunctionFrom f empty Y) : IsContinuousFrom f empty T Y S := by
  refine ⟨hf, ?_⟩
  intro U _
  have heq : inverseImage f U = empty := Subset.antisymm (preimage_subset hf U) (empty_subset _)
  rw [heq]
  exact hT.empty_mem

/-- **Source:** Jech, Chapter 4, Exercise 4.20, p.45.
**Statement:** Every Polish space is homeomorphic to a G delta subspace of the Hilbert cube.
**Proof:** Handle the empty space directly. For a nonempty complete metric presentation,
truncate its metric at one, enumerate one countable dense set, and use its distance-profile
homeomorphism and the proved G delta image characterization; compose with the presentation.
**Formalization:** The subspace, witnessing graph, complete metric, and dense sequence are actual
sets in the same canonical universe. Least-index approximation avoids countable set Choice. -/
theorem exercise_4_20 {T X : V} (hP : IsPolishSpace T X) :
    ∃ A, IsGDelta hilbertTopology hilbertCube A ∧
      Homeomorphic X T A (subspaceTopology hilbertTopology A) := by
  classical
  by_cases hX : X = empty
  · subst X
    have hE : IsTopologyOn (subspaceTopology (hilbertTopology : V) empty) empty :=
      subspaceTopology_isTopology hilbert_isTopology (empty_subset _)
    have hbij : IsBijectionFrom (graph (empty : V) (fun x => x)) empty empty :=
      graph_isBijectionFrom (fun _ hx => hx) (fun _ _ _ _ he => he)
        (fun y hy => ⟨y, hy, rfl⟩)
    refine ⟨empty, open_isGDelta hilbert_isTopology hilbert_isTopology.empty_mem,
      graph empty (fun x => x), hbij, continuous_from_empty hP.1 hbij.1,
      continuous_from_empty hE (inverse_isBijectionFrom hbij).1⟩
  · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hX
    obtain ⟨hT, Y, d, f, hc, hs, hf⟩ := hP
    have hY : ∃ y, y ∈ˢ Y := ⟨value f x, function_value_mem hf.1.1 hx⟩
    have hbc := boundedMetric_complete hc
    have hbs := (boundedMetric_separable ⟨hc.1, hs⟩).2
    have hbound : ∀ y, y ∈ˢ Y → ∀ z, z ∈ˢ Y →
        metricDistance (boundedMetric d Y) y z ⊆ˢ realOne :=
      fun _ hy _ hz => (boundedMetric_bounds hy hz).2
    obtain ⟨a, ha, hD⟩ := separable_metric_dense_sequence hbc.1 hbs hY
    have hG := distanceProfile_range_isGDelta hbc hbound ha hD
    have hH := distanceProfileMap_homeomorphism hbc.1 hbound ha hD
    have hf' : IsHomeomorphismFrom f X T Y (metricTopology (boundedMetric d Y) Y) := by
      rw [boundedMetric_topology hc.1]
      exact hf
    exact ⟨ran (distanceProfileMap (boundedMetric d Y) Y a), hG,
      compose (distanceProfileMap (boundedMetric d Y) Y a) f, hH.comp hf'⟩

end Jech.Chapter04
