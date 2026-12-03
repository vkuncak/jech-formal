import Jech.Chapter04.RealMetric
import Jech.Chapter04.Borel
import Jech.Chapter04.DyadicRadii

/-!
# Where an arbitrary function is continuous

## Small oscillation is an open-neighborhood condition

A function need not be continuous everywhere for its continuity points
to have useful structure. Fix a positive real tolerance $\varepsilon$.
Call an open source set $U$ **small for this tolerance** when the
distance between any two values of the function on $U$ is smaller
than $\varepsilon$. Let $G_\varepsilon$ be the union of all such open
sets. It is open by construction, even when the function itself has
no regularity at all.

The relevant condition at a point $x$ is local: $x\in G_\varepsilon$
means there is some open neighborhood of $x$ on which the values have
small pairwise variation. The definition uses pairwise distances rather
than a supremum called an oscillation; this avoids needing that
supremum to be finite or attained.

Continuity at $x$ implies membership in every $G_\varepsilon$.
Conversely, if $x$ belongs to these open sets for tolerances tending
to zero, continuity follows. This is why the set of continuity points
is a countable intersection of open sets.

<details class="proof" markdown="1">
<summary>Proof of the local oscillation criterion</summary>

At a continuity point, choose a positive radius $r$ with
$r+r<\varepsilon$. Continuity supplies a source neighborhood whose
values lie in the radius-$r$ ball about $f(x)$. The triangle inequality
then bounds every pairwise distance on that neighborhood by
$r+r<\varepsilon$.

In the reverse direction, start with a target neighborhood of $f(x)$
and choose a positive ball contained in it. Take an available tolerance
smaller than that ball's radius. A neighborhood witnessing membership
in the corresponding $G_\varepsilon$ contains $x$ itself, so its
pairwise-distance condition in particular bounds the distance of every
value from $f(x)$. Its image therefore lies in the chosen target
neighborhood, exactly as continuity requires.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, Exercise 4.16, p.45.
**Definition:** A function has small oscillation on U when every pair of
its values there has distance below the specified tolerance.
**Rationale:** The local proof needs only this pairwise bound, not a supremum.
**Formalization:** The map and distance are internal graphs; typing is supplied by theorems. -/
def HasSmallOscillation (f U d e : V) : Prop :=
  ∀ a, a ∈ˢ U → ∀ b, b ∈ˢ U → RealLT (metricDistance d (value f a) (value f b)) e

/-- **Source:** Jech, Chapter 4, Exercise 4.16, p.45.
**Definition:** Collect all open sets on which the function has small oscillation.
**Rationale:** Taking all successful neighborhoods avoids choosing one at each point.
**Formalization:** This is Separation inside the internal source topology. -/
noncomputable def smallOscillationNeighborhoods (f T d e : V) : V :=
  sep T (fun U => HasSmallOscillation f U d e)

/-- **Source:** Jech, Chapter 4, Exercise 4.16, p.45.
**Definition:** The small-oscillation point set is the union of all successful open neighborhoods.
**Rationale:** It is automatically open, regardless of the function's continuity.
**Formalization:** An internal Union constructs the set. -/
noncomputable def smallOscillationPoints (f T d e : V) : V :=
  sUnion (smallOscillationNeighborhoods f T d e)

/-- **Source:** Jech, Chapter 4, Exercise 4.16, p.45.
**Statement:** Membership means existence of an open neighborhood with the pairwise bound.
**Proof:** Decode Union and Separation membership.
**Formalization:** The neighborhood is an actual member of the supplied topology. -/
theorem mem_smallOscillationPoints {f T d e x : V} :
    x ∈ˢ smallOscillationPoints f T d e ↔
      ∃ U, U ∈ˢ T ∧ x ∈ˢ U ∧ HasSmallOscillation f U d e := by
  constructor
  · intro hx
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
    exact ⟨U, (mem_sep.mp hU).1, hxU, (mem_sep.mp hU).2⟩
  · rintro ⟨U, hU, hxU, hsmall⟩
    exact mem_sUnion.mpr ⟨U, mem_sep.mpr ⟨hU, hsmall⟩, hxU⟩

/-- **Source:** Jech, Chapter 4, openness in Exercise 4.16, p.45.
**Statement:** The small-oscillation point set is open in the source topology.
**Proof:** Its defining family is a subfamily of that topology, so its union is open.
**Formalization:** No continuity premise is imposed on f. -/
theorem smallOscillationPoints_open {T X : V} (hT : IsTopologyOn T X) (f d e : V) :
    smallOscillationPoints f T d e ∈ˢ T := hT.union_mem _ sep_subset

/-- **Source:** Jech, Chapter 4, continuity points, Exercise 4.16, p.45.
**Definition:** The continuity-point carrier consists of source points where f is continuous.
**Rationale:** The question concerns this subset even for a discontinuous global map.
**Formalization:** The source and target topologies and carriers remain explicit. -/
noncomputable def continuityPoints (f X TX Y TY : V) : V :=
  sep X (fun x => IsContinuousAt f X TX Y TY x)

/-- **Source:** Jech, Chapter 4, local oscillation at continuity points,
Exercise 4.16, p.45. **Statement:** A continuity point belongs to every
positive-tolerance small-oscillation set for a metric target.
**Proof:** Pull back a sufficiently small ball and apply the triangle inequality.
**Formalization:** Works for any source topology and the actual real-valued target metric. -/
theorem continuousAt_smallOscillation {f T X d Y x e : V}
    (hT : IsTopologyOn T X) (hd : IsMetricOn d Y)
    (hx : IsContinuousAt f X T Y (metricTopology d Y) x)
    (he : e ∈ˢ (realSet : V)) (hep : RealLT realZero e) :
    x ∈ˢ smallOscillationPoints f T d e := by
  obtain ⟨r, hr, hrp, hrr⟩ := real_positive_small_sum he hep
  have hfx := function_value_mem hx.1 hx.2.1
  obtain ⟨U, hU, hxU, hUV⟩ := hx.2.2 (metricBall d Y (value f x) r)
    (metricBall_open hd hfx hr) (metricBall_center hd hfx hrp)
  apply mem_smallOscillationPoints.mpr
  refine ⟨U, hU, hxU, ?_⟩
  intro a ha b hb
  have hfa := function_value_mem hx.1 (hT.open_subset hU a ha)
  have hfb := function_value_mem hx.1 (hT.open_subset hU b hb)
  have hxa := (mem_metricBall.mp ((preimage_mem_iff hx.1).mp (hUV a ha)).2).2
  have hxb := (mem_metricBall.mp ((preimage_mem_iff hx.1).mp (hUV b hb)).2).2
  have hax : RealLT (metricDistance d (value f a) (value f x)) r :=
    (hd.symmetry _ hfx _ hfa) ▸ hxa
  have hsum1 := realAdd_lt_add_right (hd.distance_mem hfa hfx) hr
    (hd.distance_mem hfx hfb) hax
  have hsum2 := realAdd_lt_add_left (hd.distance_mem hfx hfb) hr hr hxb
  exact RealLT.of_subset_of_lt (hd.triangle _ hfa _ hfx _ hfb)
    ((hsum1.trans hsum2).trans hrr)

/-- **Source:** Jech, Chapter 4, converse oscillation criterion,
Exercise 4.16, p.45. **Statement:** Arbitrarily small local oscillation
implies continuity at the specified source point.
**Proof:** Refine an open target neighborhood to a ball, then use a smaller
available tolerance and the pairwise comparison with the point itself.
**Formalization:** The cofinal tolerance family is supplied explicitly. -/
theorem continuousAt_of_smallOscillation {f T X d Y x : V}
    (hT : IsTopologyOn T X) (_hd : IsMetricOn d Y)
    (hf : IsFunctionFrom f X Y) (hx : x ∈ˢ X)
    (eps : V → V)
    (hsmall : ∀ e, e ∈ˢ (realSet : V) → RealLT realZero e →
      ∃ n, n ∈ˢ (omega : V) ∧ RealLT (eps n) e)
    (hlocal : ∀ n, n ∈ˢ (omega : V) → x ∈ˢ smallOscillationPoints f T d (eps n)) :
    IsContinuousAt f X T Y (metricTopology d Y) x := by
  refine ⟨hf, hx, ?_⟩
  intro W hW hfxW
  obtain ⟨e, he, hep, hball⟩ := (mem_metricTopology.mp hW).2 _ hfxW
  obtain ⟨n, hn, hne⟩ := hsmall e he hep
  obtain ⟨U, hU, hxU, hosc⟩ := mem_smallOscillationPoints.mp (hlocal n hn)
  refine ⟨U, hU, hxU, ?_⟩
  intro z hz
  have hzX := hT.open_subset hU z hz
  exact (preimage_mem_iff hf).mpr ⟨hzX,
    hball _ (mem_metricBall.mpr ⟨function_value_mem hf hzX, (hosc x hxU z hz).trans hne⟩)⟩

/-!
## A countable intersection with an explicit sequence graph

Choose a positive tolerance at every natural index, with arbitrarily
small tolerances available. Form the internal graph assigning to each
index its open small-oscillation point set. The preceding equivalence
identifies the set of continuity points with the relative intersection
of this sequence's range. This supplies exactly the graph witness in
the definition of a $G_\delta$ set.

The construction places no continuity assumption on the original
function. Only its domain and codomain are fixed. It also makes no
selection of a neighborhood simultaneously for all points: each open
set in the sequence is a union of all qualifying neighborhoods.

<details class="proof" markdown="1">
<summary>Proof of the countable-intersection description</summary>

A continuity point satisfies the small-oscillation condition for each
positive tolerance, so it belongs to every member of the sequence.
Conversely, membership in that intersection gives the required local
condition for every available tolerance. Their smallness property and
the preceding converse criterion give continuity. Extensionality
identifies the two internal subsets of the source carrier.

</details>
-/

/-- **Source:** Jech, Chapter 4, Exercise 4.16, p.45.
**Statement:** For any supplied countable positive cofinal tolerance family,
the continuity-point set of a map into a metric space is G delta.
**Proof:** Use the actual omega graph of the open small-oscillation point sets
and identify its relative intersection pointwise.
**Formalization:** All countable-intersection data are internal; the original map is arbitrary. -/
theorem continuityPoints_gDelta_of_radii {f T X d Y : V}
    (hT : IsTopologyOn T X) (hd : IsMetricOn d Y) (hf : IsFunctionFrom f X Y)
    (eps : V → V) (heps : ∀ n, n ∈ˢ (omega : V) → eps n ∈ˢ (realSet : V))
    (hpos : ∀ n, n ∈ˢ (omega : V) → RealLT realZero (eps n))
    (hsmall : ∀ e, e ∈ˢ (realSet : V) → RealLT realZero e →
      ∃ n, n ∈ˢ (omega : V) ∧ RealLT (eps n) e) :
    IsGDelta T X (continuityPoints f X T Y (metricTopology d Y)) := by
  let G := graph omega (fun n => smallOscillationPoints f T d (eps n))
  refine ⟨G, graph_isFunctionFrom (fun n _ => smallOscillationPoints_open hT f d (eps n)), ?_⟩
  change continuityPoints f X T Y (metricTopology d Y) = familyInter X (ran (graph omega _))
  rw [ran_graph_eq_image]
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxX, hxcont⟩ := mem_sep.mp hx
    refine mem_familyInter.mpr ⟨hxX, ?_⟩
    intro U hU
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hU
    exact continuousAt_smallOscillation hT hd hxcont (heps n hn) (hpos n hn)
  · intro hx
    obtain ⟨hxX, hxall⟩ := mem_familyInter.mp hx
    apply mem_sep.mpr
    refine ⟨hxX, continuousAt_of_smallOscillation hT hd hf hxX eps hsmall ?_⟩
    intro n hn
    exact hxall _ (mem_image.mpr ⟨n, hn, rfl⟩)

/-!
## Exercise 4.16 — the continuity set is G delta

**Statement.** For an arbitrary function $f:\mathbb R\to\mathbb R$,
prove that the set of points at which $f$ is continuous is a
$G_\delta$ subset of the real line. No continuity assumption on $f$
is given.

<details class="proof" markdown="1">
<summary>Solution</summary>

At natural index $n$, take the positive tolerance
$\varepsilon_n=2^{-(n+1)}$ and let $G_n$ be the union of all open
sets on which every pair of function values is less than
$\varepsilon_n$ apart. Each $G_n$ is open, being a union of open
sets. A point where $f$ is continuous belongs to every $G_n$: first
make every value close to the value at the point and then apply the
triangle inequality to pairs of values.

Conversely, if $x$ lies in every $G_n$, take any positive target
radius. A dyadic tolerance is smaller than it. A neighborhood of
$x$ witnessing membership in that $G_n$ sends all its points within
the prescribed radius of $f(x)$, since $x$ itself belongs to the
neighborhood. This proves continuity at $x$. Thus the continuity
set equals $\bigcap_nG_n$. The internal omega graph of $n\mapsto G_n$
is the required witness to the $G_\delta$ definition. The usual real
metric has already been proved to induce exactly our real interval
topology, so the metric and topological continuity conditions coincide.

</details>
-/

/-- **Source:** Jech, Chapter 4, metric-target generalization of Exercise 4.16,
p.45. **Statement:** The continuity-point set of any map from a topological
space to a metric space is G delta in the source.
**Proof:** Instantiate the verified small-oscillation theorem with the actual
positive cofinal dyadic-radius sequence.
**Formalization:** The supplied distance takes values in the constructed real carrier. -/
theorem continuityPoints_metric_gDelta {f T X d Y : V}
    (hT : IsTopologyOn T X) (hd : IsMetricOn d Y) (hf : IsFunctionFrom f X Y) :
    IsGDelta T X (continuityPoints f X T Y (metricTopology d Y)) :=
  continuityPoints_gDelta_of_radii hT hd hf dyadicRadius
    (fun n _ => dyadicRadius_mem n) (fun n _ => dyadicRadius_pos n)
    (fun _ he hp => dyadicRadius_small he hp)

/-- **Source:** Jech, Chapter 4, Exercise 4.16, p.45.
**Statement:** An arbitrary real-to-real function has a G delta set of continuity points.
**Proof:** Apply the metric-target theorem and the proved equality of the
real metric topology with the real interval topology.
**Formalization:** The only hypothesis on the function is its exact graph domain and codomain. -/
theorem exercise_4_16 {f : V} (hf : IsFunctionFrom f realSet realSet) :
    IsGDelta realTopology realSet (continuityPoints f realSet realTopology realSet realTopology) := by
  have h := continuityPoints_metric_gDelta real_topology real_metric hf
  rw [realMetric_topology] at h
  exact h

/-- **Source:** Jech, Chapter 4, Borel consequence of Exercise 4.16, p.45.
**Statement:** The continuity points of an arbitrary real function form a Borel set.
**Proof:** Every G delta set is Borel in its topology.
**Formalization:** Uses the same continuity-point carrier as the exercise. -/
theorem real_continuityPoints_borel {f : V} (hf : IsFunctionFrom f realSet realSet) :
    IsBorel realTopology realSet (continuityPoints f realSet realTopology realSet realTopology) :=
  (exercise_4_16 hf).borel real_topology

end Jech.Chapter04
