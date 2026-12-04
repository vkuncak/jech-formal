import Jech.Chapter04.RealMetric
import Jech.Chapter04.CantorBendixson

/-!
# Subspaces, closed balls, and compactness

## Restricting a space preserves its actual points

If $A\subseteq X$, the **subspace topology** on $A$ consists of
the traces $A\cap U$ of open subsets $U$ of $X$. A metric on $X$
restricts by restricting its graph to $A\times A$. Distances between
retained points do not change, and a ball in the restricted metric is
the trace of its original ball. Consequently the restricted metric
induces exactly the subspace topology.

A closed subset of a complete metric space is complete: a Cauchy
sequence in the subset is Cauchy in the original space, its ambient
limit belongs to the closed subset, and the same distance estimates
give convergence for the restricted metric.

We do not infer that every subspace of a separable space is separable
without examining how its dense points are selected. The later perfect
set construction instead uses the already supplied dense points of the
ambient space and balls that meet the target. Its limit points enter
the target by closedness, avoiding an unchosen countable family of
target points.

<details class="proof" markdown="1">
<summary>Proof of the subspace and restriction laws</summary>

The traces of the whole space and of intersections give the whole
subspace and binary intersections. For a union of traces, take the
union of all ambient open sets whose traces occur in the given family;
this uses a bounded collection of open sets, not a selection of one
representative per trace.

Restriction preserves the distance graph's function law and values on
the smaller square, so every metric axiom transfers. Its balls are
intersections with the new carrier. The local-neighborhood description
of the subspace topology then identifies the two open-set families.
Finally, the already proved closed-limit theorem puts ambient limits
of subset sequences back in the subset.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, subspaces and Polish-space examples,
pp. 40–45. **Definition:** The subspace topology is the family of traces
of ambient open sets on the stated subset.
**Rationale:** Retains the actual subset as the new carrier.
**Formalization:** Replacement forms the internal family of intersections. -/
noncomputable def subspaceTopology (T A : V) : V := image (fun U => inter A U) T

/-- **Source:** Jech, Chapter 4, subspace-open sets, pp. 40–45.
**Statement:** A subspace-open set is exactly the intersection of its
carrier with some ambient open set.
**Proof:** Unfold replacement-image membership.
**Formalization:** States an existential witness without choosing all such witnesses. -/
theorem mem_subspaceTopology {T A C : V} : C ∈ˢ subspaceTopology T A ↔
    ∃ U, U ∈ˢ T ∧ C = inter A U := mem_image

/-- **Source:** Jech, Chapter 4, topology of a subspace, pp. 40–45.
**Statement:** The traces of a topology form a topology on every subset
of its carrier. **Proof:** Intersections commute with binary intersections;
for unions collect every ambient open representative of a family member.
**Formalization:** The union proof makes no simultaneous representative choice. -/
theorem subspaceTopology_isTopology {T X A : V} (hT : IsTopologyOn T X)
    (hA : A ⊆ˢ X) : IsTopologyOn (subspaceTopology T A) A := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨U, _, rfl⟩ := mem_subspaceTopology.mp hC
    exact mem_power.mpr (inter_subset_left A U)
  · apply mem_subspaceTopology.mpr
    refine ⟨X, hT.whole_mem, ?_⟩
    apply ext
    intro x
    exact ⟨fun hx => mem_inter.mpr ⟨hx, hA x hx⟩, fun hx => (mem_inter.mp hx).1⟩
  · intro C hC
    let D := sep T (fun U => inter A U ∈ˢ C)
    apply mem_subspaceTopology.mpr
    refine ⟨sUnion D, hT.union_mem D sep_subset, ?_⟩
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨W, hW, hxW⟩ := mem_sUnion.mp hx
      obtain ⟨U, hU, rfl⟩ := mem_subspaceTopology.mp (hC W hW)
      obtain ⟨hxA, hxU⟩ := mem_inter.mp hxW
      exact mem_inter.mpr ⟨hxA, mem_sUnion.mpr ⟨U, mem_sep.mpr ⟨hU, hW⟩, hxU⟩⟩
    · intro hx
      obtain ⟨hxA, hxD⟩ := mem_inter.mp hx
      obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hxD
      exact mem_sUnion.mpr ⟨inter A U, (mem_sep.mp hU).2, mem_inter.mpr ⟨hxA, hxU⟩⟩
  · intro C D hC hD
    obtain ⟨U, hU, rfl⟩ := mem_subspaceTopology.mp hC
    obtain ⟨W, hW, rfl⟩ := mem_subspaceTopology.mp hD
    apply mem_subspaceTopology.mpr
    refine ⟨inter U W, hT.inter_mem hU hW, ?_⟩
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨hxAU, hxAW⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨(mem_inter.mp hxAU).1,
        mem_inter.mpr ⟨(mem_inter.mp hxAU).2, (mem_inter.mp hxAW).2⟩⟩
    · intro hx
      obtain ⟨hxA, hxUW⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨hxA, (mem_inter.mp hxUW).1⟩,
        mem_inter.mpr ⟨hxA, (mem_inter.mp hxUW).2⟩⟩

/-- **Source:** Jech, Chapter 4, local characterization of subspace
openness, pp. 40–45. **Statement:** A carrier subset is subspace-open
exactly when each point has an ambient open neighborhood whose trace
lies inside it. **Proof:** Unite all ambient open sets with a suitable
trace. **Formalization:** This local-to-global step avoids a family of choices. -/
theorem subspace_open_iff_local {T X A C : V} (hT : IsTopologyOn T X) :
    C ∈ˢ subspaceTopology T A ↔ C ⊆ˢ A ∧
      ∀ x, x ∈ˢ C → ∃ U, U ∈ˢ T ∧ x ∈ˢ U ∧ inter A U ⊆ˢ C := by
  constructor
  · intro hC
    obtain ⟨U, hU, rfl⟩ := mem_subspaceTopology.mp hC
    exact ⟨inter_subset_left A U, fun _ hx =>
      ⟨U, hU, (mem_inter.mp hx).2, Subset.refl _⟩⟩
  · rintro ⟨hCA, hlocal⟩
    let D := sep T (fun U => inter A U ⊆ˢ C)
    apply mem_subspaceTopology.mpr
    refine ⟨sUnion D, hT.union_mem D sep_subset, ?_⟩
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨U, hU, hxU, hUC⟩ := hlocal x hx
      exact mem_inter.mpr ⟨hCA x hx,
        mem_sUnion.mpr ⟨U, mem_sep.mpr ⟨hU, hUC⟩, hxU⟩⟩
    · intro hx
      obtain ⟨hxA, hxD⟩ := mem_inter.mp hx
      obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hxD
      exact (mem_sep.mp hU).2 x (mem_inter.mpr ⟨hxA, hxU⟩)

/-- **Source:** Jech, Chapter 4, closed subsets in subspaces, pp. 40–45.
**Statement:** The trace of a closed ambient set is closed in the subspace.
**Proof:** Its relative complement is the trace of the ambient open complement.
**Formalization:** All complements use their explicit carriers. -/
theorem closed_inter_subspace {T X A C : V} (hA : A ⊆ˢ X)
    (hC : IsClosed T X C) : IsClosed (subspaceTopology T A) A (inter A C) := by
  refine ⟨inter_subset_left A C, mem_subspaceTopology.mpr ⟨diff X C, hC.2, ?_⟩⟩
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxA, hnx⟩ := mem_diff.mp hx
    exact mem_inter.mpr ⟨hxA, mem_diff.mpr
      ⟨hA x hxA, fun hxC => hnx (mem_inter.mpr ⟨hxA, hxC⟩)⟩⟩
  · intro hx
    obtain ⟨hxA, hxC⟩ := mem_inter.mp hx
    exact mem_diff.mpr ⟨hxA, fun h => (mem_diff.mp hxC).2 (mem_inter.mp h).2⟩

/-- **Source:** Jech, Chapter 4, restricting a metric to a subspace,
pp. 40–45. **Definition:** The restricted metric is the original graph
restricted to the smaller carrier square.
**Rationale:** Distances between retained points remain unchanged.
**Formalization:** This is the Chapter 1 set-coded restriction operation. -/
noncomputable def restrictedMetric (d A : V) : V := restrict d (prod A A)

/-- **Source:** Jech, Chapter 4, distances in subspaces, pp. 40–45.
**Statement:** Restriction does not change distances between subset points.
**Proof:** Both ordered-pair coordinates lie in the retained domain.
**Formalization:** The ambient carrier inclusion is explicit. -/
theorem metricDistance_restricted {d X A x y : V} (hd : IsMetricOn d X)
    (hA : A ⊆ˢ X) (hx : x ∈ˢ A) (hy : y ∈ˢ A) :
    metricDistance (restrictedMetric d A) x y = metricDistance d x y :=
  value_restrict hd.function.1
    (hd.function.2.1.symm ▸ kpair_mem_prod.mpr ⟨hA x hx, hA y hy⟩)
    (kpair_mem_prod.mpr ⟨hx, hy⟩)

/-- **Source:** Jech, Chapter 4, subspace metrics, pp. 40–45.
**Statement:** Restricting a metric to a carrier subset produces a metric.
**Proof:** Restrict the function graph and transfer its unchanged values
through each metric law. **Formalization:** Proves exact square-domain
functionality as well as the numerical inequalities. -/
theorem restrictedMetric_isMetric {d X A : V} (hd : IsMetricOn d X)
    (hA : A ⊆ˢ X) : IsMetricOn (restrictedMetric d A) A := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨restrict_isFunction hd.function.1 _, dom_restrict_eq_of_subset ?_, ?_⟩
    · intro p hp
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
      exact hd.function.2.1.symm ▸ kpair_mem_prod.mpr ⟨hA x hx, hA y hy⟩
    · intro y hy
      obtain ⟨p, hp⟩ := mem_ran.mp hy
      exact hd.function.2.2 y (mem_ran.mpr ⟨p, restrict_subset d (prod A A) _ hp⟩)
  · intro x hx y hy
    rw [metricDistance_restricted hd hA hx hy]
    exact hd.nonnegative x (hA x hx) y (hA y hy)
  · intro x hx y hy
    rw [metricDistance_restricted hd hA hx hy]
    exact hd.zero_iff x (hA x hx) y (hA y hy)
  · intro x hx y hy
    rw [metricDistance_restricted hd hA hx hy, metricDistance_restricted hd hA hy hx]
    exact hd.symmetry x (hA x hx) y (hA y hy)
  · intro x hx y hy z hz
    rw [metricDistance_restricted hd hA hx hz, metricDistance_restricted hd hA hx hy,
      metricDistance_restricted hd hA hy hz]
    exact hd.triangle x (hA x hx) y (hA y hy) z (hA z hz)

/-- **Source:** Jech, Chapter 4, metric balls in subspaces, pp. 40–45.
**Statement:** A restricted ball is the trace of the original ball.
**Proof:** Distances are unchanged and only carrier membership is restricted.
**Formalization:** Equality is between the actual internal subsets. -/
theorem metricBall_restricted {d X A x e : V} (hd : IsMetricOn d X)
    (hA : A ⊆ˢ X) (hx : x ∈ˢ A) :
    metricBall (restrictedMetric d A) A x e = inter A (metricBall d X x e) := by
  apply ext
  intro y
  constructor
  · intro hy
    obtain ⟨hyA, hdist⟩ := mem_metricBall.mp hy
    rw [metricDistance_restricted hd hA hx hyA] at hdist
    exact mem_inter.mpr ⟨hyA, mem_metricBall.mpr ⟨hA y hyA, hdist⟩⟩
  · intro hy
    obtain ⟨hyA, hyB⟩ := mem_inter.mp hy
    apply mem_metricBall.mpr
    refine ⟨hyA, ?_⟩
    rw [metricDistance_restricted hd hA hx hyA]
    exact (mem_metricBall.mp hyB).2

/-- **Source:** Jech, Chapter 4, compatibility of a restricted metric,
pp. 40–45. **Statement:** The topology of a restricted metric equals the
subspace topology of the original metric topology.
**Proof:** Use the local ambient-neighborhood criterion and the exact
ball-trace identity. **Formalization:** No dense-subset inheritance or
countable Choice statement is used. -/
theorem restrictedMetric_topology {d X A : V} (hd : IsMetricOn d X)
    (hA : A ⊆ˢ X) :
    metricTopology (restrictedMetric d A) A = subspaceTopology (metricTopology d X) A := by
  apply ext
  intro U
  rw [mem_metricTopology, subspace_open_iff_local (metricTopology_isTopology hd)]
  constructor
  · rintro ⟨hUA, hlocal⟩
    refine ⟨hUA, ?_⟩
    intro x hx
    obtain ⟨e, he, hp, hs⟩ := hlocal x hx
    refine ⟨metricBall d X x e, metricBall_open hd (hA x (hUA x hx)) he,
      metricBall_center hd (hA x (hUA x hx)) hp, ?_⟩
    rw [← metricBall_restricted hd hA (hUA x hx)]
    exact hs
  · rintro ⟨hUA, hlocal⟩
    refine ⟨hUA, ?_⟩
    intro x hx
    obtain ⟨W, hW, hxW, hWU⟩ := hlocal x hx
    obtain ⟨e, he, hp, hs⟩ := (mem_metricTopology.mp hW).2 x hxW
    refine ⟨e, he, hp, ?_⟩
    rw [metricBall_restricted hd hA (hUA x hx)]
    intro y hy
    exact hWU y (mem_inter.mpr ⟨(mem_inter.mp hy).1, hs y (mem_inter.mp hy).2⟩)

/-- **Source:** Jech, Chapter 4, completeness of closed metric subspaces,
pp. 40–45. **Statement:** A closed subset of a complete metric space is
complete under the restricted metric.
**Proof:** Take the ambient Cauchy limit, use closedness to retain it in
the subset, and transfer the unchanged distances back.
**Formalization:** Uses the same internal sequence graph throughout. -/
theorem restrictedMetric_complete {d X A : V} (hc : IsCompleteMetric d X)
    (hA : IsClosed (metricTopology d X) X A) :
    IsCompleteMetric (restrictedMetric d A) A := by
  refine ⟨restrictedMetric_isMetric hc.1 hA.1, ?_⟩
  intro f hf
  have hfun : IsFunctionFrom f omega X :=
    ⟨hf.1.1, hf.1.2.1, Subset.trans hf.1.2.2 hA.1⟩
  have hcf : IsCauchySequence d X f := by
    refine ⟨hfun, ?_⟩
    intro e he hp
    obtain ⟨N, hN, ht⟩ := hf.2 e he hp
    refine ⟨N, hN, ?_⟩
    intro m hm hNm n hn hNn
    have h := ht m hm hNm n hn hNn
    rw [metricDistance_restricted hc.1 hA.1
      (function_value_mem hf.1 hm) (function_value_mem hf.1 hn)] at h
    exact h
  obtain ⟨x, hx⟩ := hc.2 f hcf
  have hxA := hx.mem_closed hc.1 hA (fun _ hn => function_value_mem hf.1 hn)
  refine ⟨x, hf.1, hxA, ?_⟩
  intro e he hp
  obtain ⟨N, hN, ht⟩ := hx.2.2 e he hp
  refine ⟨N, hN, ?_⟩
  intro n hn hNn
  rw [metricDistance_restricted hc.1 hA.1 (function_value_mem hf.1 hn) hxA]
  exact ht n hn hNn

/-!
## The finite-subcover form of compactness

A subset is **compact** when every internal open cover has a finite
subcover. This definition is stated for a subset of an ambient carrier;
it will be applied to the binary sequence space and to its continuous
images. A **Hausdorff space** separates distinct points by disjoint
open neighborhoods. Metric spaces have this property, using sufficiently
small balls.

The later closed-copy proof uses the standard connection: a compact
subset of a Hausdorff space is closed. Keeping the open cover and its
finite subcover as actual sets makes the finiteness argument explicit.
-/

/-- **Source:** Jech, Chapter 4, closed Cantor copies and compact metric
examples, pp. 40, 44–45. **Definition:** A compact subset is a carrier
subset for which every internal open cover admits a finite subcover.
**Rationale:** This is the finite-subcover form used to prove closedness
of a Cantor copy. **Formalization:** Both the cover and chosen finite
subfamily are internal sets. -/
def IsCompactSet (T X K : V) : Prop :=
  K ⊆ˢ X ∧ ∀ C, C ⊆ˢ T → K ⊆ˢ sUnion C →
    ∃ D, FiniteSet D ∧ D ⊆ˢ C ∧ K ⊆ˢ sUnion D

/-- **Source:** Jech, Chapter 4, separation in metric spaces and closed
Cantor embeddings, pp. 40–45. **Definition:** Distinct carrier points
have disjoint open neighborhoods in a Hausdorff space.
**Rationale:** This separation property makes compact subsets closed.
**Formalization:** Neighborhoods and their empty intersection are internal sets. -/
def IsHausdorffSpace (T X : V) : Prop :=
  ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → x ≠ y →
    ∃ U W, U ∈ˢ T ∧ W ∈ˢ T ∧ x ∈ˢ U ∧ y ∈ˢ W ∧ inter U W = empty

/-!
## Closed balls and controlled neighborhoods

A **closed ball** uses the non-strict distance bound
$d(c,x)\leq r$. The triangle inequality shows that it is closed:
outside it, the positive gap $d(c,x)-r$ supplies an open neighborhood
still outside it. Two points in a closed ball of radius $r$ are at
distance at most $r+r$.

These estimates are the ingredients for a nested-ball construction.
If $d(x,c)+r<\varepsilon$, the closed ball centered at $c$ with
radius $r$ lies inside the open ball centered at $x$ with radius
$\varepsilon$. If two centers are farther apart than the sum of
two radii, their closed balls are disjoint. The latter also proves
that every metric topology is Hausdorff.

<details class="proof" markdown="1">
<summary>Proof of the ball estimates</summary>

All bounds follow by routing a distance through the relevant center.
For closedness, a point $z$ within the gap-radius ball around an
outside point $x$ cannot lie in the original closed ball: otherwise
the triangle inequality would give
$d(c,x)<r+(d(c,x)-r)=d(c,x)$. The same contradiction proves
disjointness when the sum of two radii is strictly below the
center-to-center distance.

</details>
-/

/-- **Source:** Jech, Chapter 4, nested metric neighborhoods in perfect-set
constructions, pp. 40, 45. **Definition:** A closed ball uses a non-strict
real distance bound within the carrier.
**Rationale:** Closed shrinking neighborhoods retain limits of their points.
**Formalization:** Separation constructs the actual internal subset. -/
noncomputable def closedMetricBall (d X c r : V) : V :=
  sep X (fun x => metricDistance d c x ⊆ˢ r)

/-- **Source:** Jech, Chapter 4, closed metric balls, pp. 40, 45.
**Statement:** Membership is carrier membership and the non-strict bound.
**Proof:** Apply Separation membership.
**Formalization:** The non-strict real bound is lower-cut inclusion. -/
theorem mem_closedMetricBall {d X c r x : V} :
    x ∈ˢ closedMetricBall d X c r ↔ x ∈ˢ X ∧ metricDistance d c x ⊆ˢ r := mem_sep

/-- **Source:** Jech, Chapter 4, carrier bounds for closed metric balls,
pp. 40, 45. **Statement:** A closed ball lies in its carrier.
**Proof:** Apply the Separation bound.
**Formalization:** No positivity assumption is needed for this inclusion. -/
theorem closedMetricBall_subset (d X c r : V) : closedMetricBall d X c r ⊆ˢ X := sep_subset

/-- **Source:** Jech, Chapter 4, nonempty closed metric neighborhoods,
pp. 40, 45. **Statement:** A nonnegative-radius closed ball contains its
carrier center. **Proof:** Self-distance is zero.
**Formalization:** Includes the zero-radius case. -/
theorem closedMetricBall_center {d X c r : V} (hd : IsMetricOn d X)
    (hc : c ∈ˢ X) (hr : (realZero : V) ⊆ˢ r) : c ∈ˢ closedMetricBall d X c r := by
  apply mem_closedMetricBall.mpr
  exact ⟨hc, (hd.self_distance hc).symm ▸ hr⟩

/-- **Source:** Jech, Chapter 4, open and closed balls, pp. 40, 45.
**Statement:** An open ball is contained in the corresponding closed ball.
**Proof:** Discard strictness from its distance bound.
**Formalization:** Holds for the same center and radius. -/
theorem metricBall_subset_closed (d X c r : V) :
    metricBall d X c r ⊆ˢ closedMetricBall d X c r :=
  fun _ hx => mem_closedMetricBall.mpr ⟨(mem_metricBall.mp hx).1, (mem_metricBall.mp hx).2.1⟩

/-- **Source:** Jech, Chapter 4, diameter bounds for nested metric balls,
pp. 40, 45. **Statement:** Two points in a radius-r closed ball are at
distance at most r plus r.
**Proof:** Route the distance through the center, use symmetry, and add
the two radius bounds. **Formalization:** Avoids introducing a supremum-based
diameter merely to state the pairwise estimate. -/
theorem closedMetricBall_pair_bound {d X c r x y : V} (hd : IsMetricOn d X)
    (hc : c ∈ˢ X) (hx : x ∈ˢ closedMetricBall d X c r)
    (hy : y ∈ˢ closedMetricBall d X c r) : metricDistance d x y ⊆ˢ realAdd r r := by
  obtain ⟨hxX, hxc⟩ := mem_closedMetricBall.mp hx
  obtain ⟨hyX, hyc⟩ := mem_closedMetricBall.mp hy
  rw [hd.symmetry c hc x hxX] at hxc
  exact Subset.trans (hd.triangle x hxX c hc y hyX) (realAdd_mono hxc hyc)

/-- **Source:** Jech, Chapter 4, closure control in shrinking neighborhoods,
pp. 40, 45. **Statement:** A center-distance plus radius strictly below
an outer radius places the closed inner ball inside the open outer ball.
**Proof:** Apply the triangle inequality and enlarge the final summand.
**Formalization:** This supplies the exact nesting invariant used by binary
closed-ball constructions. -/
theorem closedMetricBall_inside_ball {d X x c r e : V} (hd : IsMetricOn d X)
    (hx : x ∈ˢ X) (hc : c ∈ˢ X)
    (hmargin : RealLT (realAdd (metricDistance d x c) r) e) :
    closedMetricBall d X c r ⊆ˢ metricBall d X x e := by
  intro y hy
  obtain ⟨hyX, hcy⟩ := mem_closedMetricBall.mp hy
  exact mem_metricBall.mpr ⟨hyX, RealLT.of_subset_of_lt
    (Subset.trans (hd.triangle x hx c hc y hyX)
      (realAdd_mono (Subset.refl _) hcy)) hmargin⟩

/-- **Source:** Jech, Chapter 4, separation of sibling neighborhoods,
pp. 40, 45. **Statement:** Closed balls are disjoint if the distance
between their centers exceeds the sum of their radii.
**Proof:** A common point would bound the center distance by that sum.
**Formalization:** The conclusion is the actual empty-intersection equality. -/
theorem closedMetricBalls_disjoint {d X x y r s : V} (hd : IsMetricOn d X)
    (hx : x ∈ˢ X) (hy : y ∈ˢ X)
    (hsep : RealLT (realAdd r s) (metricDistance d x y)) :
    inter (closedMetricBall d X x r) (closedMetricBall d X y s) = empty := by
  apply eq_empty
  intro z hz
  obtain ⟨hzx, hzy⟩ := mem_inter.mp hz
  obtain ⟨hzX, hzx⟩ := mem_closedMetricBall.mp hzx
  have hzy := (mem_closedMetricBall.mp hzy).2
  rw [hd.symmetry y hy z hzX] at hzy
  have hbound := Subset.trans (hd.triangle x hx z hzX y hy) (realAdd_mono hzx hzy)
  exact hsep.2 (Subset.antisymm hsep.1 hbound)

/-- **Source:** Jech, Chapter 4, closedness of metric closed balls,
pp. 40, 45. **Statement:** A closed ball with real radius and carrier
center is a closed subset of the metric topology.
**Proof:** At an outside point use its positive distance gap as an avoiding
radius. **Formalization:** The triangle contradiction uses actual cut arithmetic. -/
theorem closedMetricBall_closed {d X c r : V} (hd : IsMetricOn d X)
    (hc : c ∈ˢ X) (hr : r ∈ˢ (realSet : V)) :
    IsClosed (metricTopology d X) X (closedMetricBall d X c r) := by
  classical
  refine ⟨closedMetricBall_subset d X c r, mem_metricTopology.mpr
    ⟨relativeComplement_subset X _, ?_⟩⟩
  intro x hx
  obtain ⟨hxX, hnx⟩ := mem_diff.mp hx
  have hnot : ¬ metricDistance d c x ⊆ˢ r :=
    fun h => hnx (mem_closedMetricBall.mpr ⟨hxX, h⟩)
  have hgap : RealLT r (metricDistance d c x) := by
    rcases real_subset_total hr (hd.distance_mem hc hxX) with h | h
    · exact ⟨h, fun he => hnot (he ▸ Subset.refl r)⟩
    · exact (hnot h).elim
  let e := realSub (metricDistance d c x) r
  have he : e ∈ˢ (realSet : V) := realSub_mem_realSet (hd.distance_mem hc hxX) hr
  have hep : RealLT realZero e := (realSub_pos_iff (hd.distance_mem hc hxX) hr).mpr hgap
  refine ⟨e, he, hep, ?_⟩
  intro y hy
  obtain ⟨hyX, hxy⟩ := mem_metricBall.mp hy
  refine mem_diff.mpr ⟨hyX, ?_⟩
  intro hyC
  have hcy := (mem_closedMetricBall.mp hyC).2
  have hyx : RealLT (metricDistance d y x) e := (hd.symmetry x hxX y hyX) ▸ hxy
  have hstrict := realAdd_lt_add_left (hd.distance_mem hyX hxX) he hr hyx
  have heq : realAdd r e = metricDistance d c x :=
    (realAdd_comm _ _).trans (realSub_add_cancel (hd.distance_mem hc hxX) hr)
  rw [heq] at hstrict
  have hbound := Subset.trans (hd.triangle c hc y hyX x hxX)
    (realAdd_mono hcy (Subset.refl _))
  exact (RealLT.of_subset_of_lt hbound hstrict).2 rfl

/-- **Source:** Jech, Chapter 4, separation of metric spaces,
pp. 40–45. **Statement:** Every metric topology is Hausdorff.
**Proof:** Choose a positive radius whose double is below the nonzero
distance between the two points; the corresponding balls are disjoint.
**Formalization:** The positive radius comes from the proved real small-scale lemma. -/
theorem metricTopology_hausdorff {d X : V} (hd : IsMetricOn d X) :
    IsHausdorffSpace (metricTopology d X) X := by
  intro x hx y hy hne
  obtain ⟨r, hr, hrp, hrr⟩ :=
    real_positive_small_sum (hd.distance_mem hx hy) (hd.distance_pos hx hy hne)
  refine ⟨metricBall d X x r, metricBall d X y r,
    metricBall_open hd hx hr, metricBall_open hd hy hr,
    metricBall_center hd hx hrp, metricBall_center hd hy hrp, ?_⟩
  apply eq_empty
  intro z hz
  have hclosed := mem_inter.mpr
    ⟨metricBall_subset_closed d X x r z (mem_inter.mp hz).1,
      metricBall_subset_closed d X y r z (mem_inter.mp hz).2⟩
  exact not_mem_empty z ((closedMetricBalls_disjoint hd hx hy hrr) ▸ hclosed)

/-!
## Compact images are closed in metric spaces

Continuous images of compact sets are compact: pull an open cover back
to the domain, extract a finite subcover there, and retain finitely
many original cover members. Selecting representatives from a finite
family is justified by finite-set induction, so this argument introduces
no countable Choice principle.

To see why a compact subset $K$ of a Hausdorff space is closed, fix
$x\notin K$. Each point of $K$ has an open neighborhood disjoint
from some open neighborhood of $x$. These neighborhoods of points of
$K$ form an open cover. A finite subcover leaves only finitely many
neighborhoods of $x$ to intersect. Their intersection is open, contains
$x$, and misses all of $K$.

<details class="proof" markdown="1">
<summary>Proof with internal covers and finite choices</summary>

For continuous images, the family of all inverse images of the given
cover is an internal family of source-open sets. After compactness gives
a finite subfamily, finite-set induction chooses an original cover
member for each of its members. The resulting finite original family
covers the image.

For closedness, collect all open sets that admit an open neighborhood
of $x$ disjoint from them. Hausdorff separation makes this a cover of
$K$. Apply compactness, then induct over the finite selected subfamily,
intersecting one additional neighborhood of $x$ at each step. The final
open neighborhood avoids the finite cover and therefore avoids $K$.

</details>
-/

/-- **Source:** Jech, Chapter 4, finite subcovers in Exercises 4.17–4.19, pp.44–45.
**Statement:** A finite subset of an image is covered by the image of a finite subfamily of the source.
**Proof:** Adjoin a single source witness for each additional member under finite-set induction.
**Formalization:** The source subfamily is an actual finite set. -/
theorem finite_subset_image_lift (G : V → V) {C D : V}
    (hfin : FiniteSet D) (hsub : D ⊆ˢ image G C) :
    ∃ E, FiniteSet E ∧ E ⊆ˢ C ∧ D ⊆ˢ image G E := by
  apply finiteSet_induction (fun D => D ⊆ˢ image G C →
    ∃ E, FiniteSet E ∧ E ⊆ˢ C ∧ D ⊆ˢ image G E) ?_ ?_ hfin hsub
  · intro _
    exact ⟨empty, empty_finiteSet, empty_subset C, empty_subset _⟩
  · intro D z _ ih hDC
    obtain ⟨E, hEfin, hEC, hDE⟩ := ih (fun t ht => hDC t (mem_binUnion.mpr (Or.inl ht)))
    obtain ⟨c, hc, hzc⟩ := mem_image.mp (hDC z (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))))
    refine ⟨binUnion E (sing c), finiteSet_adjoin hEfin c, ?_, ?_⟩
    · intro t ht
      rcases mem_binUnion.mp ht with ht | ht
      · exact hEC t ht
      · exact (mem_sing.mp ht).symm ▸ hc
    · intro t ht
      rcases mem_binUnion.mp ht with ht | ht
      · obtain ⟨u, hu, htu⟩ := mem_image.mp (hDE t ht)
        exact mem_image.mpr ⟨u, mem_binUnion.mpr (Or.inl hu), htu⟩
      · have he := mem_sing.mp ht
        subst t
        exact mem_image.mpr ⟨c, mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)), hzc⟩

/-- **Source:** Jech, Chapter 4, continuous Cantor images and closed-copy
constructions, pp. 40, 44–45. **Statement:** A continuous internal function
sends a compact subset to a compact image subset.
**Proof:** Pull back a cover, take a finite subcover, and lift its finitely
many members to original cover members by finite-set induction.
**Formalization:** The image and every cover family are internal sets;
no infinite selection principle is used. -/
theorem IsCompactSet.continuous_image {TX X TY Y K f : V}
    (hK : IsCompactSet TX X K) (hf : IsContinuousFrom f X TX Y TY) :
    IsCompactSet TY Y (image (value f) K) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact function_value_mem hf.1 (hK.1 x hx)
  · intro C hC hcover
    have hpre : image (inverseImage f) C ⊆ˢ TX := by
      intro W hW
      obtain ⟨U, hU, rfl⟩ := mem_image.mp hW
      exact hf.2 U (hC U hU)
    have hcoverpre : K ⊆ˢ sUnion (image (inverseImage f) C) := by
      intro x hx
      obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp
        (hcover (value f x) (mem_image.mpr ⟨x, hx, rfl⟩))
      exact mem_sUnion.mpr ⟨inverseImage f U, mem_image.mpr ⟨U, hU, rfl⟩,
        (preimage_mem_iff hf.1).mpr ⟨hK.1 x hx, hxU⟩⟩
    obtain ⟨D, hDfin, hDpre, hDcover⟩ := hK.2 _ hpre hcoverpre
    obtain ⟨E, hEfin, hEC, hDE⟩ := finite_subset_image_lift (inverseImage f) hDfin hDpre
    refine ⟨E, hEfin, hEC, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨W, hW, hxW⟩ := mem_sUnion.mp (hDcover x hx)
    obtain ⟨U, hU, rfl⟩ := mem_image.mp (hDE W hW)
    exact mem_sUnion.mpr ⟨U, hU, ((preimage_mem_iff hf.1).mp hxW).2⟩

/-- **Source:** Jech, Chapter 4, closed compact copies in Hausdorff spaces,
pp. 40, 44–45. **Statement:** Every compact subset of a Hausdorff
topological space is closed.
**Proof:** Cover the compact set by neighborhoods each disjoint from an
open neighborhood of an outside point, then intersect finitely many such
outside neighborhoods. **Formalization:** The finite neighborhood choices
are justified by finite-set induction. -/
theorem IsCompactSet.closed_of_hausdorff {T X K : V}
    (hK : IsCompactSet T X K) (hT : IsTopologyOn T X)
    (hH : IsHausdorffSpace T X) : IsClosed T X K := by
  refine ⟨hK.1, hT.open_of_local ?_⟩
  intro x hx
  obtain ⟨hxX, hxK⟩ := mem_diff.mp hx
  let C := sep T (fun U => ∃ W, W ∈ˢ T ∧ x ∈ˢ W ∧ inter W U = empty)
  have hcover : K ⊆ˢ sUnion C := by
    intro y hy
    have hne : x ≠ y := fun he => hxK (he.symm ▸ hy)
    obtain ⟨U, W, hU, hW, hxU, hyW, hdis⟩ := hH x hxX y (hK.1 y hy) hne
    exact mem_sUnion.mpr ⟨W, mem_sep.mpr ⟨hW, U, hU, hxU, hdis⟩, hyW⟩
  obtain ⟨D, hDfin, hDC, hDcover⟩ := hK.2 C sep_subset hcover
  have hfinite : ∃ W, W ∈ˢ T ∧ x ∈ˢ W ∧
      ∀ U, U ∈ˢ D → ∀ y, y ∈ˢ W → ¬ y ∈ˢ U := by
    apply finiteSet_induction (fun D => D ⊆ˢ C →
      ∃ W, W ∈ˢ T ∧ x ∈ˢ W ∧ ∀ U, U ∈ˢ D → ∀ y, y ∈ˢ W → ¬ y ∈ˢ U)
      ?_ ?_ hDfin hDC
    · intro _
      exact ⟨X, hT.whole_mem, hxX, fun U hU => (not_mem_empty U hU).elim⟩
    · intro E U _ ih hEC
      obtain ⟨W, hW, hxW, havoid⟩ :=
        ih (fun Z hZ => hEC Z (mem_binUnion.mpr (Or.inl hZ)))
      obtain ⟨Z, hZ, hxZ, hdis⟩ := (mem_sep.mp
        (hEC U (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))))).2
      refine ⟨inter W Z, hT.inter_mem hW hZ, mem_inter.mpr ⟨hxW, hxZ⟩, ?_⟩
      intro B hB y hy hyB
      rcases mem_binUnion.mp hB with hB | hB
      · exact havoid B hB y (mem_inter.mp hy).1 hyB
      · have he := mem_sing.mp hB
        subst B
        exact not_mem_empty y (hdis ▸ mem_inter.mpr ⟨(mem_inter.mp hy).2, hyB⟩)
  obtain ⟨W, hW, hxW, havoid⟩ := hfinite
  refine ⟨W, hW, hxW, ?_⟩
  intro y hy
  refine mem_diff.mpr ⟨hT.open_subset hW y hy, ?_⟩
  intro hyK
  obtain ⟨U, hU, hyU⟩ := mem_sUnion.mp (hDcover y hyK)
  exact havoid U hU y hy hyU

/-- **Source:** Jech, Chapter 4, closed compact metric images,
pp. 40, 44–45. **Statement:** A compact subset of a metric space is closed.
**Proof:** Metric topologies are Hausdorff, so apply compact closedness.
**Formalization:** Uses the common internal compactness and topology predicates. -/
theorem IsCompactSet.closed_of_metric {d X K : V}
    (hK : IsCompactSet (metricTopology d X) X K) (hd : IsMetricOn d X) :
    IsClosed (metricTopology d X) X K :=
  hK.closed_of_hausdorff (metricTopology_isTopology hd) (metricTopology_hausdorff hd)

/-!
## Countable ball parameters and canonical refinements

Fix an at most countable dense subset $D$ of a metric space. Pairs
consisting of a center in $D$ and a positive rational real form an
at most countable set of **ball parameters**. We use rational reals,
the actual real images of rational numbers, so every parameter already
has the correct metric-radius type.

Every point of every open set lies in one of these parameter balls
whose **closed** ball is still inside the open set. Moreover, its
doubled radius can be required to lie below any prescribed positive
real. To arrange this, first take a sufficiently small rational radius,
then use density to move the center by less than that radius. The
triangle inequality controls the resulting closed ball.

Once a single injection of the parameter set into $\omega$ is fixed,
any inhabited condition on parameters has a canonical witness: take
the least code satisfying the condition and apply the inverse coding
graph. Repeated use of this rule is genuine recursion with a specified
next value, not an invocation of a choice function on countably many
unrelated nonempty sets.

<details class="proof" markdown="1">
<summary>Proof of the refinement and least-code rules</summary>

Choose a positive real with doubled value below the desired bound, then
choose a positive rational real below it. Its double is still below
the bound. Inside an open neighborhood of $x$, use a radius whose
double is small enough both for the neighborhood and for the requested
size estimate. A dense center $c$ within that radius of $x$ yields a
ball containing $x$, while the associated closed ball stays inside the
original neighborhood.

For canonical selection, the set of natural codes of acceptable
parameters is inhabited. Its least member is the code of some actual
parameter. Injectivity makes its inverse value that parameter, and the
leastness statement supplies the expected comparison with every other
acceptable code.

</details>
-/

/-- **Source:** Jech, Chapter 4, rational radii in separable metric
constructions, pp. 40, 45. **Definition:** Positive rational reals are
the positive members of the existing rational image in the real line.
**Rationale:** These radii are countable and occur arbitrarily near zero.
**Formalization:** This is Separation within the actual rational-image set. -/
noncomputable def positiveRationalReals : V :=
  sep rationalRealImage (fun r => RealLT realZero r)

/-- **Source:** Jech, Chapter 4, rational metric radii, pp. 40, 45.
**Statement:** Positive-rational-radius membership gives real membership
and positivity. **Proof:** Use the rational-image carrier inclusion.
**Formalization:** Supplies the exact bounds needed by the metric interface. -/
theorem positiveRationalReals_spec {r : V} (hr : r ∈ˢ (positiveRationalReals : V)) :
    r ∈ˢ (realSet : V) ∧ RealLT realZero r :=
  ⟨rationalRealImage_dense.1 r (mem_sep.mp hr).1, (mem_sep.mp hr).2⟩

/-- **Source:** Jech, Chapter 4, countable metric-neighborhood parameters,
pp. 40, 45. **Statement:** The positive rational real radii are at most
countable. **Proof:** They form a subset of the countable rational image.
**Formalization:** Reuses the internal rational-image countability theorem. -/
theorem positiveRationalReals_countable : AtMostCountable (positiveRationalReals : V) :=
  atMostCountable_subset (Or.inr rationalRealImage_countable) sep_subset

/-- **Source:** Jech, Chapter 4, arbitrarily small rational-radius balls,
pp. 40, 45. **Statement:** Below any positive real bound there is a positive
rational radius whose double is still below that bound.
**Proof:** Refine a small positive real by rational order density.
**Formalization:** The radius belongs to the actual internal parameter set. -/
theorem positiveRationalReals_small_double {e : V} (he : e ∈ˢ (realSet : V))
    (hp : RealLT realZero e) :
    ∃ r, r ∈ˢ (positiveRationalReals : V) ∧ RealLT (realAdd r r) e := by
  obtain ⟨s, hs, hsp, hss⟩ := real_positive_small_sum he hp
  obtain ⟨r, hr, hrp, hrs⟩ :=
    rationalRealImage_dense.2 realZero real_zero_one_mem.1 s hs hsp
  exact ⟨r, mem_sep.mpr ⟨hr, hrp⟩,
    RealLT.of_subset_of_lt (realAdd_mono hrs.1 hrs.1) hss⟩

/-- **Source:** Jech, Chapter 4, countable metric ball codes,
pp. 40, 45. **Definition:** A ball parameter is an ordered pair of a dense
center and a positive rational real radius.
**Rationale:** Both coordinates come from specified countable sets.
**Formalization:** The parameter collection is an internal Cartesian product. -/
noncomputable def metricBallParameters (D : V) : V := prod D positiveRationalReals

/-- **Source:** Jech, Chapter 4, countability of rational dense-center ball
codes, pp. 40, 45. **Statement:** An at most countable center set gives
an at most countable ball-parameter set.
**Proof:** Apply countability of the product of two at most countable sets.
**Formalization:** The resulting injection into omega can be fixed once for
the entire later recursive construction. -/
theorem metricBallParameters_countable {D : V} (hD : AtMostCountable D) :
    AtMostCountable (metricBallParameters D) :=
  atMostCountable_prod hD positiveRationalReals_countable

/-- **Source:** Jech, Chapter 4, interpreting metric ball parameters,
pp. 40, 45. **Statement:** A parameter's first coordinate is a dense
center and its second is a positive internal real radius.
**Proof:** Decode the product pair and use the radius specification.
**Formalization:** Accessors apply to actual ordered-pair codes. -/
theorem metricBallParameters_spec {D p : V} (hp : p ∈ˢ metricBallParameters D) :
    pairFirst p ∈ˢ D ∧ pairSecond p ∈ˢ (realSet : V) ∧ RealLT realZero (pairSecond p) := by
  obtain ⟨c, hc, r, hr, rfl⟩ := mem_prod.mp hp
  rw [pairFirst_kpair, pairSecond_kpair]
  exact ⟨hc, positiveRationalReals_spec hr⟩

/-- **Source:** Jech, Chapter 4, dense-center metric neighborhoods,
pp. 40, 45. **Statement:** A positive ball centered in the carrier contains
a member of a topologically dense subset.
**Proof:** The ball is open and contains its center, so density applies.
**Formalization:** Produces one local witness, without a simultaneous
selection over all balls. -/
theorem dense_center_in_ball {d X D x r : V} (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D) (hx : x ∈ˢ X)
    (hr : r ∈ˢ (realSet : V)) (hp : RealLT realZero r) :
    ∃ c, c ∈ˢ D ∧ RealLT (metricDistance d x c) r := by
  have hne : metricBall d X x r ≠ empty :=
    fun he => not_mem_empty x (he ▸ metricBall_center hd hx hp)
  obtain ⟨c, hc, hcD⟩ := hD.2 _ (metricBall_open hd hx hr) hne
  exact ⟨c, hcD, (mem_metricBall.mp hc).2⟩

/-- **Source:** Jech, Chapter 4, controlled dense-center refinements in
perfect-set constructions, pp. 40, 45.
**Statement:** Each point of an open set lies in a coded ball whose closed
ball remains in that open set and whose doubled radius is below a specified
positive bound. **Proof:** Choose a sufficiently small rational radius
and then a dense center within that radius of the point.
**Formalization:** Provides exact internal parameter witnesses for later
least-code recursive selection. -/
theorem metricBall_parameter_refinement {d X D U x e : V} (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hU : U ∈ˢ metricTopology d X) (hx : x ∈ˢ U)
    (he : e ∈ˢ (realSet : V)) (hp : RealLT realZero e) :
    ∃ p, p ∈ˢ metricBallParameters D ∧
      x ∈ˢ metricBall d X (pairFirst p) (pairSecond p) ∧
      closedMetricBall d X (pairFirst p) (pairSecond p) ⊆ˢ U ∧
      RealLT (realAdd (pairSecond p) (pairSecond p)) e := by
  have hxX := (mem_metricTopology.mp hU).1 x hx
  obtain ⟨s, hs, hsp, hsU⟩ := (mem_metricTopology.mp hU).2 x hx
  have hsmall : ∃ r, r ∈ˢ (positiveRationalReals : V) ∧
      RealLT (realAdd r r) s ∧ RealLT (realAdd r r) e := by
    rcases real_subset_total hs he with hse | hes
    · obtain ⟨r, hr, hrr⟩ := positiveRationalReals_small_double hs hsp
      exact ⟨r, hr, hrr, hrr.of_lt_of_subset hse⟩
    · obtain ⟨r, hr, hrr⟩ := positiveRationalReals_small_double he hp
      exact ⟨r, hr, hrr.of_lt_of_subset hes, hrr⟩
  obtain ⟨r, hr, hrrs, hrre⟩ := hsmall
  have hrR := (positiveRationalReals_spec hr).1
  have hrp := (positiveRationalReals_spec hr).2
  obtain ⟨c, hcD, hxc⟩ := dense_center_in_ball hd hD hxX hrR hrp
  have hcX := hD.1 c hcD
  have hmargin : RealLT (realAdd (metricDistance d x c) r) s :=
    (realAdd_lt_add_right (hd.distance_mem hxX hcX) hrR hrR hxc).trans hrrs
  refine ⟨kpair c r, kpair_mem_prod.mpr ⟨hcD, hr⟩, ?_⟩
  rw [pairFirst_kpair, pairSecond_kpair]
  exact ⟨mem_metricBall.mpr ⟨hxX, (hd.symmetry x hxX c hcX) ▸ hxc⟩,
    Subset.trans (closedMetricBall_inside_ball hd hxX hcX hmargin) hsU, hrre⟩

/-- **Source:** Jech, Chapter 4, least coded selections in countable
metric constructions, pp. 40–45. **Definition:** Select the inverse image
of the least natural code of a parameter satisfying a predicate.
**Rationale:** Specifies a canonical recursive next value once one coding
injection is fixed. **Formalization:** The successful case is justified
below; the graph inverse is the actual internal inverse operation. -/
noncomputable def leastCodedMember (q C : V) (P : V → Prop) : V :=
  value (inverse q) (ordinalLeast omega (fun n => ∃ c, c ∈ˢ C ∧ P c ∧ value q c = n))

/-- **Source:** Jech, Chapter 4, correctness of least-code selections,
pp. 40–45. **Statement:** An inhabited predicate on an omega-coded set
has the selected member, which satisfies the predicate and has code at
most that of every other satisfying member.
**Proof:** Apply ordinal leastness to the code predicate and cancel the
coding graph with its inverse.
**Formalization:** No set-theoretic Choice axiom is used; all selections
are canonically determined by a fixed internal injection. -/
theorem leastCodedMember_spec {q C : V} (hq : IsInjectionFrom q C omega)
    (P : V → Prop) (hne : ∃ c, c ∈ˢ C ∧ P c) :
    leastCodedMember q C P ∈ˢ C ∧ P (leastCodedMember q C P) ∧
      ∀ c, c ∈ˢ C → P c → value q (leastCodedMember q C P) ⊆ˢ value q c := by
  obtain ⟨c, hc, hPc⟩ := hne
  let Q := fun n => ∃ b, b ∈ˢ C ∧ P b ∧ value q b = n
  have hs := ordinalLeast_spec ordinal_omega Q
    ⟨value q c, function_value_mem hq.1 hc, c, hc, hPc, rfl⟩
  obtain ⟨b, hb, hPb, hbe⟩ := hs.2.1
  have hinv := value_inverse_of_pair hq.2
    (pair_value_mem hq.1.1 (hq.1.2.1.symm ▸ hb))
  rw [hbe] at hinv
  have he : leastCodedMember q C P = b := hinv
  rw [he]
  refine ⟨hb, hPb, ?_⟩
  intro a ha hPa
  rw [hbe]
  exact ordinalLeast_subset ordinal_omega Q (function_value_mem hq.1 ha) ⟨a, ha, hPa, rfl⟩

/-!
## A shrinking chain has a unique limit point

Consider nested closed balls with centers $c_n$ and nonnegative
radii $r_n$, where the doubled radii become arbitrarily small.
Every later center lies in every earlier ball. Thus any two sufficiently
late centers are within $r_N+r_N$ of one another, making the actual
center sequence Cauchy.

In a complete metric space it has a limit. Each fixed ball contains
a tail of the center sequence and is closed, so it contains the limit.
Any two points belonging to all the balls would be at distance at most
$r_N+r_N$ for every $N$; arbitrarily small radii force their distance
to be zero. The common point is therefore unique.

This uniqueness makes taking the limit a specified operation on every
successfully constructed branch. The later Cantor map is the internal
graph of that unique-limit assignment.

<details class="proof" markdown="1">
<summary>Proof of the shrinking-ball limit theorem</summary>

For the Cauchy estimate, choose one ball whose doubled radius is below
the requested error. Nesting puts both tail centers in that ball,
and the pairwise diameter bound gives the estimate. Completeness gives
a limit of the center graph. The closed-limit argument only requires
eventual membership: choose an index beyond both the convergence
threshold and the membership threshold.

For uniqueness, apply the arbitrarily-small-radius condition to the
positive distance between two alleged distinct common points. Their
membership in the chosen ball contradicts the resulting strict bound.
The selected limit satisfies the same convergence predicate, and
metric-limit uniqueness identifies it with any other proposed limit.

</details>
-/

/-- **Source:** Jech, Chapter 4, limits of nested closed neighborhoods,
pp. 40, 45. **Statement:** A convergent sequence eventually contained
in a closed set has its limit in that set.
**Proof:** An open complementary ball and the eventual-membership tail
would contradict one another at a common natural index.
**Formalization:** Extends the all-terms closed-limit theorem without
constructing an independently shifted sequence. -/
theorem MetricConverges.mem_closed_eventually {d X f x C : V}
    (hd : IsMetricOn d X) (hf : MetricConverges d X f x)
    (hC : IsClosed (metricTopology d X) X C)
    (htail : ∃ N, N ∈ˢ (omega : V) ∧ ∀ n, n ∈ˢ (omega : V) → N ⊆ˢ n → value f n ∈ˢ C) :
    x ∈ˢ C := by
  classical
  apply Classical.byContradiction
  intro hnx
  obtain ⟨e, he, hp, hball⟩ := (mem_metricTopology.mp hC.2).2 x
    (mem_diff.mpr ⟨hf.2.1, hnx⟩)
  obtain ⟨M, hM, hclose⟩ := hf.2.2 e he hp
  obtain ⟨N, hN, hmem⟩ := htail
  have hcommon : ∃ n, n ∈ˢ (omega : V) ∧ M ⊆ˢ n ∧ N ⊆ˢ n := by
    rcases (ordinal_omega.mem hM).subset_total (ordinal_omega.mem hN) with hMN | hNM
    · exact ⟨N, hN, hMN, Subset.refl N⟩
    · exact ⟨M, hM, Subset.refl M, hNM⟩
  obtain ⟨n, hn, hMn, hNn⟩ := hcommon
  have hnX := function_value_mem hf.1 hn
  have hnball : value f n ∈ˢ metricBall d X x e :=
    mem_metricBall.mpr ⟨hnX, (hd.symmetry _ hnX x hf.2.1) ▸ hclose n hn hMn⟩
  exact (mem_diff.mp (hball _ hnball)).2 (hmem n hn hNn)

/-- **Source:** Jech, Chapter 4, uniquely determined branch limits,
pp. 40, 45. **Definition:** The selected metric limit is a point satisfying
the convergence predicate whenever such a point exists.
**Rationale:** Metric-limit uniqueness makes this a canonical assignment
on convergent sequences. **Formalization:** The value is totalized by the
empty set outside the successful cases; the specification is proved below. -/
noncomputable def metricLimit (d X f : V) : V := by
  classical
  exact if h : ∃ x, MetricConverges d X f x then Classical.choose h else empty

/-- **Source:** Jech, Chapter 4, canonical limits of Cauchy branches,
pp. 40, 45. **Statement:** The selected limit of a Cauchy sequence in a
complete metric space satisfies its convergence condition.
**Proof:** Completeness supplies a witness, so the successful definition
branch applies. **Formalization:** Uniqueness below explains why this does
not introduce a set-theoretic choice function. -/
theorem metricLimit_spec {d X f : V} (hc : IsCompleteMetric d X)
    (hf : IsCauchySequence d X f) : MetricConverges d X f (metricLimit d X f) := by
  classical
  have h := hc.2 f hf
  unfold metricLimit
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- **Source:** Jech, Chapter 4, uniqueness of branch-limit selection,
pp. 40, 45. **Statement:** Any metric limit agrees with the selected one.
**Proof:** The selected value satisfies convergence in the successful case,
and metric limits are unique.
**Formalization:** The proof needs only convergence, not a separate
completeness hypothesis. -/
theorem metricLimit_eq {d X f x : V} (hd : IsMetricOn d X)
    (hx : MetricConverges d X f x) : metricLimit d X f = x := by
  classical
  have h : ∃ y, MetricConverges d X f y := ⟨x, hx⟩
  unfold metricLimit
  rw [dite_eq_left h]
  exact (Classical.choose_spec h).unique hd hx

/-- **Source:** Jech, Chapter 4, shrinking-ball branch estimates,
pp. 40, 45. **Statement:** Centers of nested closed balls with arbitrarily
small doubled radii form an internal Cauchy sequence.
**Proof:** All late centers lie in one small earlier ball, whose pairwise
distance bound controls them.
**Formalization:** The sequence is the actual graph on internal omega. -/
theorem nested_closedMetricBalls_cauchy {d X : V} (hd : IsMetricOn d X)
    (c r : V → V)
    (hc : ∀ n, n ∈ˢ (omega : V) → c n ∈ˢ X)
    (hr : ∀ n, n ∈ˢ (omega : V) → (realZero : V) ⊆ˢ r n)
    (hnest : ∀ m, m ∈ˢ (omega : V) → ∀ n, n ∈ˢ (omega : V) → m ⊆ˢ n →
      closedMetricBall d X (c n) (r n) ⊆ˢ closedMetricBall d X (c m) (r m))
    (hsmall : ∀ e, e ∈ˢ (realSet : V) → RealLT realZero e →
      ∃ N, N ∈ˢ (omega : V) ∧ RealLT (realAdd (r N) (r N)) e) :
    IsCauchySequence d X (graph omega c) := by
  refine ⟨graph_isFunctionFrom hc, ?_⟩
  intro e he hp
  obtain ⟨N, hN, hNe⟩ := hsmall e he hp
  refine ⟨N, hN, ?_⟩
  intro m hm hNm n hn hNn
  rw [value_graph_on _ _ hm, value_graph_on _ _ hn]
  exact RealLT.of_subset_of_lt (closedMetricBall_pair_bound hd (hc N hN)
    (hnest N hN m hm hNm _ (closedMetricBall_center hd (hc m hm) (hr m hm)))
    (hnest N hN n hn hNn _ (closedMetricBall_center hd (hc n hn) (hr n hn)))) hNe

/-- **Source:** Jech, Chapter 4, the unique point of a shrinking closed-ball
branch, pp. 40, 45. **Statement:** In a complete metric space the selected
limit of the nested-ball center sequence belongs to every ball.
**Proof:** The centers are Cauchy, and every fixed closed ball contains a
tail of them. **Formalization:** Gives a specific limit assignment with
the full intersection property, without selecting points inside the balls. -/
theorem nested_closedMetricBalls_limit {d X : V} (hcomplete : IsCompleteMetric d X)
    (c r : V → V)
    (hc : ∀ n, n ∈ˢ (omega : V) → c n ∈ˢ X)
    (hrR : ∀ n, n ∈ˢ (omega : V) → r n ∈ˢ (realSet : V))
    (hr : ∀ n, n ∈ˢ (omega : V) → (realZero : V) ⊆ˢ r n)
    (hnest : ∀ m, m ∈ˢ (omega : V) → ∀ n, n ∈ˢ (omega : V) → m ⊆ˢ n →
      closedMetricBall d X (c n) (r n) ⊆ˢ closedMetricBall d X (c m) (r m))
    (hsmall : ∀ e, e ∈ˢ (realSet : V) → RealLT realZero e →
      ∃ N, N ∈ˢ (omega : V) ∧ RealLT (realAdd (r N) (r N)) e) :
    MetricConverges d X (graph omega c) (metricLimit d X (graph omega c)) ∧
      ∀ n, n ∈ˢ (omega : V) →
        metricLimit d X (graph omega c) ∈ˢ closedMetricBall d X (c n) (r n) := by
  have hconv := metricLimit_spec hcomplete
    (nested_closedMetricBalls_cauchy hcomplete.1 c r hc hr hnest hsmall)
  refine ⟨hconv, ?_⟩
  intro n hn
  apply hconv.mem_closed_eventually hcomplete.1
    (closedMetricBall_closed hcomplete.1 (hc n hn) (hrR n hn))
  refine ⟨n, hn, ?_⟩
  intro m hm hnm
  rw [value_graph_on _ _ hm]
  exact hnest n hn m hm hnm _ (closedMetricBall_center hcomplete.1 (hc m hm) (hr m hm))

/-- **Source:** Jech, Chapter 4, uniqueness of shrinking-ball intersections,
pp. 40, 45. **Statement:** Two carrier points in every ball of a family
with arbitrarily small doubled radii must agree.
**Proof:** Otherwise choose a ball whose diameter bound is below their
positive distance. **Formalization:** Only the pairwise distance estimate
is needed; no compactness of the individual balls is assumed. -/
theorem nested_closedMetricBalls_unique {d X x y : V} (hd : IsMetricOn d X)
    (c r : V → V) (hc : ∀ n, n ∈ˢ (omega : V) → c n ∈ˢ X)
    (hsmall : ∀ e, e ∈ˢ (realSet : V) → RealLT realZero e →
      ∃ N, N ∈ˢ (omega : V) ∧ RealLT (realAdd (r N) (r N)) e)
    (hx : x ∈ˢ X) (hy : y ∈ˢ X)
    (hxb : ∀ n, n ∈ˢ (omega : V) → x ∈ˢ closedMetricBall d X (c n) (r n))
    (hyb : ∀ n, n ∈ˢ (omega : V) → y ∈ˢ closedMetricBall d X (c n) (r n)) : x = y := by
  classical
  apply Classical.byContradiction
  intro hne
  obtain ⟨N, hN, hNe⟩ := hsmall _ (hd.distance_mem hx hy) (hd.distance_pos hx hy hne)
  exact (RealLT.of_subset_of_lt
    (closedMetricBall_pair_bound hd (hc N hN) (hxb N hN) (hyb N hN)) hNe).2 rfl

end Jech.Chapter04
