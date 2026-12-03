import Jech.Chapter04.Topology
import Jech.Chapter04.RealMultiplication

/-!
# Metrics on internal carriers

## Distances take values in the constructed real line

A **metric** on a set $X$ assigns a nonnegative real distance
$d(x,y)$ to each pair of points. The distance is zero exactly when
the points agree, is symmetric, and satisfies the triangle inequality:

$$d(x,z)\leq d(x,y)+d(y,z).$$

Here $X$, the real carrier, and the distance graph are all actual
internal sets. In particular, the distance graph is a function from
$X\times X$ to the same Dedekind-cut real line used elsewhere in
this chapter. There is no separate type of real numbers attached to
the metric interface. Non-strict real comparison is inclusion of lower
cuts, while `RealLT` denotes strict comparison.

The **open ball** of radius $\varepsilon$ around $x$ is

$$B_d(x,\varepsilon)=\{y\in X:d(x,y)<\varepsilon\}.$$

Positive-radius balls generate the metric topology: a subset is open
when each of its points is the center of a positive ball contained in
that subset. We construct this family as a bounded subset of
$\mathcal P(X)$ and prove the topology and basis laws.

<details class="proof" markdown="1">
<summary>Why balls generate a topology and are open</summary>

Unions preserve the local ball condition by using the ball from the
member of the union containing the point. At an intersection, take
the smaller of two available positive radii.

For openness of a ball $B_d(c,\varepsilon)$, let $x$ belong to it
and take $r=\varepsilon-d(c,x)>0$. If $d(x,y)<r$, the triangle
inequality gives $d(c,y)<d(c,x)+r=\varepsilon$. Thus the ball
of radius $r$ centered at $x$ lies in the original ball. The exact
internal real addition and subtraction laws justify this estimate.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, real inequalities in metric estimates,
pp. 40–44. **Statement:** A strict real comparison followed by a
non-strict comparison remains strict.
**Proof:** Compose cut inclusions; equality would collapse the strict one.
**Formalization:** Works directly with the actual lower-cut comparison. -/
theorem RealLT.of_lt_of_subset {a b c : V} (hab : RealLT a b) (hbc : b ⊆ˢ c) :
    RealLT a c := by
  refine ⟨Subset.trans hab.1 hbc, ?_⟩
  intro he
  exact hab.2 (Subset.antisymm hab.1 (he.symm ▸ hbc))

/-- **Source:** Jech, Chapter 4, triangle-inequality estimates, pp. 40–44.
**Statement:** A non-strict real comparison followed by a strict one is
strict. **Proof:** Compose cut inclusions and rule out equality.
**Formalization:** Provides the non-strict/strict step used after a triangle bound. -/
theorem RealLT.of_subset_of_lt {a b c : V} (hab : a ⊆ˢ b) (hbc : RealLT b c) :
    RealLT a c := by
  refine ⟨Subset.trans hab hbc.1, ?_⟩
  intro he
  exact hbc.2 (Subset.antisymm hbc.1 (he ▸ hab))

/-- **Source:** Jech, Chapter 4, transitivity in metric estimates,
pp. 40–44. **Statement:** Strict real comparison is transitive.
**Proof:** Compose a strict comparison with the second comparison's inclusion.
**Formalization:** This convenient law uses no external real-order instance. -/
theorem RealLT.trans {a b c : V} (hab : RealLT a b) (hbc : RealLT b c) :
    RealLT a c := hab.of_lt_of_subset hbc.1

/-- **Source:** Jech, Chapter 4, comparison of metric radii, pp. 40–44.
**Statement:** Two real cuts are comparable by inclusion.
**Proof:** Apply comparison of Dedekind cuts in the rational linear order.
**Formalization:** Supplies a smaller radius without any choice principle. -/
theorem real_subset_total {a b : V} (ha : a ∈ˢ (realSet : V))
    (hb : b ∈ˢ (realSet : V)) : a ⊆ˢ b ∨ b ⊆ˢ a :=
  (mem_realSet.mp ha).subset_total rational_linearOrder (mem_realSet.mp hb)

/-- **Source:** Jech, Chapter 4, internal metrics, pp. 40 and 42–44.
**Definition:** The distance between two points is evaluation of the
distance graph at their ordered pair.
**Rationale:** Keeps the graph and its mathematical two-variable notation
connected. **Formalization:** Values outside the declared carrier are
totalized and are not used by the metric laws. -/
noncomputable def metricDistance (d x y : V) : V := value d (kpair x y)

/-- **Source:** Jech, Chapter 4, metric-space prerequisites, pp. 40–44.
**Definition:** An internal metric is a real-valued function on the carrier
square satisfying nonnegativity, separation, symmetry, and the triangle
inequality. **Rationale:** These are the ordinary metric laws.
**Formalization:** The distance function is an actual internal graph and
all operation values belong to the constructed real carrier. -/
structure IsMetricOn (d X : V) : Prop where
  /-- The distance graph has the exact square domain and real codomain. -/
  function : IsFunctionFrom d (prod X X) realSet
  /-- Distances are nonnegative real cuts. -/
  nonnegative : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → realZero ⊆ˢ metricDistance d x y
  /-- Zero distance separates points. -/
  zero_iff : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → (metricDistance d x y = realZero ↔ x = y)
  /-- Interchanging endpoints does not change distance. -/
  symmetry : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → metricDistance d x y = metricDistance d y x
  /-- A detour through a third point bounds direct distance. -/
  triangle : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → ∀ z, z ∈ˢ X →
    metricDistance d x z ⊆ˢ realAdd (metricDistance d x y) (metricDistance d y z)

/-- **Source:** Jech, Chapter 4, real-valued metric evaluation, pp. 40–44.
**Statement:** Distances between carrier points are actual reals.
**Proof:** Evaluate the metric function on its ordered-pair domain.
**Formalization:** Carries the graph's codomain proof into inequalities. -/
theorem IsMetricOn.distance_mem {d X x y : V} (hd : IsMetricOn d X)
    (hx : x ∈ˢ X) (hy : y ∈ˢ X) : metricDistance d x y ∈ˢ (realSet : V) :=
  function_value_mem hd.function (kpair_mem_prod.mpr ⟨hx, hy⟩)

/-- **Source:** Jech, Chapter 4, diagonal metric value, pp. 40–44.
**Statement:** The distance from a carrier point to itself is zero.
**Proof:** Use the reverse implication of zero-distance separation.
**Formalization:** Includes the diagonal clause needed in the Baire metric. -/
theorem IsMetricOn.self_distance {d X x : V} (hd : IsMetricOn d X)
    (hx : x ∈ˢ X) : metricDistance d x x = realZero :=
  (hd.zero_iff x hx x hx).mpr rfl

/-- **Source:** Jech, Chapter 4, positivity away from the diagonal,
pp. 40–44. **Statement:** Distinct carrier points have positive distance.
**Proof:** Combine nonnegativity with the zero-distance characterization.
**Formalization:** The strict inequality is a proper cut inclusion. -/
theorem IsMetricOn.distance_pos {d X x y : V} (hd : IsMetricOn d X)
    (hx : x ∈ˢ X) (hy : y ∈ˢ X) (hne : x ≠ y) :
    RealLT realZero (metricDistance d x y) :=
  ⟨hd.nonnegative x hx y hy, fun he => hne ((hd.zero_iff x hx y hy).mp he.symm)⟩

/-- **Source:** Jech, Chapter 4, open metric balls, pp. 40–44.
**Definition:** A ball consists of carrier points strictly closer than its
radius to the center. **Rationale:** Gives the local neighborhoods of a
metric space. **Formalization:** Separation produces the actual subset;
positive-radius hypotheses are supplied by its later uses. -/
noncomputable def metricBall (d X x e : V) : V :=
  sep X (fun y => RealLT (metricDistance d x y) e)

/-- **Source:** Jech, Chapter 4, metric-ball membership, pp. 40–44.
**Statement:** Ball membership is carrier membership and the strict distance
bound. **Proof:** Apply Separation membership.
**Formalization:** Keeps the carrier condition explicit. -/
theorem mem_metricBall {d X x e y : V} :
    y ∈ˢ metricBall d X x e ↔ y ∈ˢ X ∧ RealLT (metricDistance d x y) e := mem_sep

/-- **Source:** Jech, Chapter 4, metric-ball carrier bound, pp. 40–44.
**Statement:** Every metric ball is contained in its carrier.
**Proof:** Apply the Separation bound.
**Formalization:** Holds without a positivity or metric-law premise. -/
theorem metricBall_subset (d X x e : V) : metricBall d X x e ⊆ˢ X := sep_subset

/-- **Source:** Jech, Chapter 4, centered metric neighborhoods, pp. 40–44.
**Statement:** A positive-radius ball contains its center when the center
belongs to the carrier. **Proof:** The self-distance is zero.
**Formalization:** Supplies the neighborhood witness required in basis proofs. -/
theorem metricBall_center {d X x e : V} (hd : IsMetricOn d X)
    (hx : x ∈ˢ X) (he : RealLT realZero e) : x ∈ˢ metricBall d X x e := by
  apply mem_metricBall.mpr
  exact ⟨hx, (hd.self_distance hx).symm ▸ he⟩

/-- **Source:** Jech, Chapter 4, refinement of metric balls, pp. 40–44.
**Statement:** Increasing a radius enlarges its ball.
**Proof:** Compose the strict distance bound with the radius inclusion.
**Formalization:** Non-strict comparison is inclusion of the real cuts. -/
theorem metricBall_mono {d X x e r : V} (her : e ⊆ˢ r) :
    metricBall d X x e ⊆ˢ metricBall d X x r :=
  fun _ hy => mem_metricBall.mpr
    ⟨(mem_metricBall.mp hy).1, ((mem_metricBall.mp hy).2).of_lt_of_subset her⟩

/-- **Source:** Jech, Chapter 4, topology induced by a metric, pp. 40–44.
**Definition:** A subset is metric-open when each point has a positive
real-radius ball contained in it. **Rationale:** Gives the usual local
definition of openness. **Formalization:** The topology is an actual
bounded family inside the carrier's power set. -/
noncomputable def metricTopology (d X : V) : V :=
  sep (power X) (fun U => ∀ x, x ∈ˢ U →
    ∃ e, e ∈ˢ (realSet : V) ∧ RealLT realZero e ∧ metricBall d X x e ⊆ˢ U)

/-- **Source:** Jech, Chapter 4, metric-open subsets, pp. 40–44.
**Statement:** Metric openness is exactly carrier inclusion and the local
positive-ball property. **Proof:** Unfold Separation and power-set membership.
**Formalization:** All radii are members of the internal real carrier. -/
theorem mem_metricTopology {d X U : V} : U ∈ˢ metricTopology d X ↔
    U ⊆ˢ X ∧ ∀ x, x ∈ˢ U →
      ∃ e, e ∈ˢ (realSet : V) ∧ RealLT realZero e ∧ metricBall d X x e ⊆ˢ U := by
  rw [metricTopology, mem_sep, mem_power]
  rfl

/-- **Source:** Jech, Chapter 4, metric topology axioms, pp. 40–44.
**Statement:** The local-ball family is a topology on the metric carrier.
**Proof:** Whole-space balls, inherited union neighborhoods, and the smaller
of two intersection radii verify the axioms.
**Formalization:** Arbitrary unions are unions of internal families. -/
theorem metricTopology_isTopology {d X : V} (_hd : IsMetricOn d X) :
    IsTopologyOn (metricTopology d X) X := by
  refine ⟨sep_subset, ?_, ?_, ?_⟩
  · apply mem_metricTopology.mpr
    exact ⟨Subset.refl X, fun x _ => ⟨realOne, real_zero_one_mem.2,
      realZero_lt_one, metricBall_subset d X x realOne⟩⟩
  · intro C hC
    apply mem_metricTopology.mpr
    constructor
    · intro x hx
      obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
      exact (mem_metricTopology.mp (hC U hU)).1 x hxU
    · intro x hx
      obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
      obtain ⟨e, he, hp, hs⟩ := (mem_metricTopology.mp (hC U hU)).2 x hxU
      exact ⟨e, he, hp, fun y hy => mem_sUnion.mpr ⟨U, hU, hs y hy⟩⟩
  · intro U W hU hW
    obtain ⟨hUX, hUl⟩ := mem_metricTopology.mp hU
    obtain ⟨hWX, hWl⟩ := mem_metricTopology.mp hW
    apply mem_metricTopology.mpr
    refine ⟨Subset.trans (inter_subset_left U W) hUX, ?_⟩
    intro x hx
    obtain ⟨e, he, hep, heU⟩ := hUl x (mem_inter.mp hx).1
    obtain ⟨r, hr, hrp, hrW⟩ := hWl x (mem_inter.mp hx).2
    rcases real_subset_total he hr with her | hre
    · exact ⟨e, he, hep, fun y hy => mem_inter.mpr
        ⟨heU y hy, hrW y (metricBall_mono her y hy)⟩⟩
    · exact ⟨r, hr, hrp, fun y hy => mem_inter.mpr
        ⟨heU y (metricBall_mono hre y hy), hrW y hy⟩⟩

/-- **Source:** Jech, Chapter 4, openness of metric balls, pp. 40–44.
**Statement:** A positive real-radius ball about a carrier point is open
in the induced metric topology. **Proof:** Around an interior point use
the positive difference between the original radius and its center distance.
**Formalization:** The triangle estimate uses the constructed real arithmetic. -/
theorem metricBall_open {d X c e : V} (hd : IsMetricOn d X)
    (hc : c ∈ˢ X) (he : e ∈ˢ (realSet : V)) :
    metricBall d X c e ∈ˢ metricTopology d X := by
  apply mem_metricTopology.mpr
  refine ⟨metricBall_subset d X c e, ?_⟩
  intro x hx
  obtain ⟨hxX, hcx⟩ := mem_metricBall.mp hx
  have ha := hd.distance_mem hc hxX
  let r := realSub e (metricDistance d c x)
  have hr : r ∈ˢ (realSet : V) := realAdd_mem_realSet he (realNeg_mem_realSet ha)
  have hrp : RealLT realZero r := (realSub_pos_iff he ha).mpr hcx
  refine ⟨r, hr, hrp, ?_⟩
  intro y hy
  obtain ⟨hyX, hxy⟩ := mem_metricBall.mp hy
  have ht := realAdd_lt_add_left (hd.distance_mem hxX hyX) hr ha hxy
  have heq : realAdd (metricDistance d c x) r = e :=
    (realAdd_comm _ _).trans (realSub_add_cancel he ha)
  exact mem_metricBall.mpr ⟨hyX,
    RealLT.of_subset_of_lt (hd.triangle c hc x hxX y hyX) (heq ▸ ht)⟩

/-- **Source:** Jech, Chapter 4, internal family of metric balls,
pp. 40–44. **Definition:** The ball basis collects balls with carrier
centers and positive real radii. **Rationale:** These are the basic open
neighborhoods of the metric topology.
**Formalization:** It is a Replacement image of a bounded internal product. -/
noncomputable def metricBallBasis (d X : V) : V :=
  image (fun p => metricBall d X (pairFirst p) (pairSecond p))
    (prod X (sep (realSet : V) (fun e => RealLT realZero e)))

/-- **Source:** Jech, Chapter 4, metric-basis representation, pp. 40–44.
**Statement:** A basis member is a ball with a carrier center and a
positive internal real radius. **Proof:** Decode the indexing ordered pair.
**Formalization:** Gives exact witnesses for the bounded image definition. -/
theorem mem_metricBallBasis {d X U : V} : U ∈ˢ metricBallBasis d X ↔
    ∃ x, x ∈ˢ X ∧ ∃ e, e ∈ˢ (realSet : V) ∧ RealLT realZero e ∧ U = metricBall d X x e := by
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := mem_image.mp h
    obtain ⟨x, hx, e, heR, rfl⟩ := mem_prod.mp hp
    obtain ⟨heR, heP⟩ := mem_sep.mp heR
    exact ⟨x, hx, e, heR, heP, by simpa only [pairFirst_kpair, pairSecond_kpair] using he⟩
  · rintro ⟨x, hx, e, heR, heP, rfl⟩
    exact mem_image.mpr ⟨kpair x e, kpair_mem_prod.mpr ⟨hx, mem_sep.mpr ⟨heR, heP⟩⟩,
      by rw [pairFirst_kpair, pairSecond_kpair]⟩

/-- **Source:** Jech, Chapter 4, metric balls form a basis, pp. 40–44.
**Statement:** The actual ball family is a basis of the induced topology.
**Proof:** Balls are open and contained in the carrier; the local openness
definition provides a centered basic refinement at every point.
**Formalization:** Uses the common topology interface rather than a separate
metric-only notion of an open family. -/
theorem metricBallBasis_isBasis {d X : V} (hd : IsMetricOn d X) :
    IsBasisOn (metricBallBasis d X) (metricTopology d X) X := by
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨x, hx, e, he, _, rfl⟩ := mem_metricBallBasis.mp hU
    exact metricBall_open hd hx he
  · intro U hU
    obtain ⟨x, _, e, _, _, rfl⟩ := mem_metricBallBasis.mp hU
    exact mem_power.mpr (metricBall_subset d X x e)
  · intro U hU x hx
    obtain ⟨hUX, hlocal⟩ := mem_metricTopology.mp hU
    obtain ⟨e, he, hp, hs⟩ := hlocal x hx
    exact ⟨metricBall d X x e,
      mem_metricBallBasis.mpr ⟨x, hUX x hx, e, he, hp, rfl⟩,
      metricBall_center hd (hUX x hx) hp, hs⟩

/-- **Source:** Jech, Chapter 4, T1 property of metric spaces,
pp. 40–44. **Statement:** Every singleton in a metric space is closed.
**Proof:** Around a different point use a ball whose radius is its positive
distance from the excluded singleton.
**Formalization:** Connects metric spaces to the general derived-set theorems. -/
theorem metricTopology_t1 {d X : V} (hd : IsMetricOn d X) :
    IsT1Space (metricTopology d X) X := by
  intro x hx
  refine ⟨?_, mem_metricTopology.mpr ⟨relativeComplement_subset X (sing x), ?_⟩⟩
  · intro y hy
    exact (mem_sing.mp hy).symm ▸ hx
  · intro y hy
    obtain ⟨hyX, hyn⟩ := mem_diff.mp hy
    have hne : y ≠ x := fun he => hyn (mem_sing.mpr he)
    refine ⟨metricDistance d y x, hd.distance_mem hyX hx, hd.distance_pos hyX hx hne, ?_⟩
    intro z hz
    obtain ⟨hzX, hzy⟩ := mem_metricBall.mp hz
    refine mem_diff.mpr ⟨hzX, ?_⟩
    intro hzS
    have he := mem_sing.mp hzS
    subst z
    exact hzy.2 rfl

/-!
## Convergence and completeness concern internal sequences

A sequence in $X$ is an actual function with domain $\omega$ and
values in $X$. It **converges** to $x$ if every positive real
$\varepsilon$ eventually bounds its distance from $x$. It is
**Cauchy** if every positive $\varepsilon$ eventually bounds the
distance between any two of its terms. The two tail conditions differ:
convergence names a limit in the carrier, while the Cauchy condition
requires only that the terms approach one another.

A metric is **complete** when every internal Cauchy sequence has a
limit in its carrier. It is **separable** when its induced topology
has an at most countable dense subset. Using “at most countable” here
allows finite and empty metric spaces without changing the familiar
definition on infinite examples.

Convergent sequences are Cauchy, their limits are unique, and a limit
of a sequence contained in a closed set stays in that set. These basic
facts explain why closed subspaces of complete metric spaces inherit
completeness later.

<details class="proof" markdown="1">
<summary>Proof of the sequence laws</summary>

Given a positive error allowance $\varepsilon$, choose a positive
$r$ with $r+r<\varepsilon$. Two terms sufficiently close to the
limit are within $r+r$ of each other by the triangle inequality.
For uniqueness, suppose two distinct limits are separated by distance
$\varepsilon>0$. A sufficiently late common term lies within $r$
of each, contradicting the same triangle estimate.

For a closed set, a limit outside it has a positive ball contained in
its open complement. Eventually the sequence would lie in that ball,
contradicting the assumption that every term lies in the closed set.
All common tail indices are obtained by comparing two natural-number
ordinals, so no selection of infinitely many indices is involved.

</details>
-/

/-- **Source:** Jech, Chapter 4, convergence in metric spaces,
pp. 40 and 42–44. **Definition:** An internal omega-sequence converges to
a carrier point if every positive real radius eventually bounds the
distance from its terms to that point.
**Rationale:** Expresses the usual epsilon-and-tail condition.
**Formalization:** Functionality, carrier membership, real radii, and
internal natural indices are all explicit. -/
def MetricConverges (d X f x : V) : Prop :=
  IsFunctionFrom f omega X ∧ x ∈ˢ X ∧
    ∀ e, e ∈ˢ (realSet : V) → RealLT realZero e →
      ∃ N, N ∈ˢ (omega : V) ∧ ∀ n, n ∈ˢ (omega : V) → N ⊆ˢ n →
        RealLT (metricDistance d (value f n) x) e

/-- **Source:** Jech, Chapter 4, Cauchy sequences and metric completeness,
pp. 40 and 42–44. **Definition:** A sequence is Cauchy when every positive
real radius eventually bounds the distance between any two terms.
**Rationale:** This condition does not assume a limit exists.
**Formalization:** The sequence is an internal omega-domain function. -/
def IsCauchySequence (d X f : V) : Prop :=
  IsFunctionFrom f omega X ∧
    ∀ e, e ∈ˢ (realSet : V) → RealLT realZero e →
      ∃ N, N ∈ˢ (omega : V) ∧ ∀ m, m ∈ˢ (omega : V) → N ⊆ˢ m →
        ∀ n, n ∈ˢ (omega : V) → N ⊆ˢ n →
          RealLT (metricDistance d (value f m) (value f n)) e

/-- **Source:** Jech, Chapter 4, complete metric spaces, pp. 40 and 42–44.
**Definition:** A metric is complete when each internal Cauchy sequence
converges to a point of its carrier.
**Rationale:** Completeness is a property of the specified metric.
**Formalization:** Includes the metric laws and quantifies over actual
set-coded sequence graphs. -/
def IsCompleteMetric (d X : V) : Prop :=
  IsMetricOn d X ∧ ∀ f, IsCauchySequence d X f → ∃ x, MetricConverges d X f x

/-- **Source:** Jech, Chapter 4, separable metric spaces, pp. 40 and 42–44.
**Definition:** A metric is separable when its topology has an at most
countable dense subset. **Rationale:** Connects the metric and topological
definitions of separability. **Formalization:** Allows finite and empty
spaces and uses an internal density witness. -/
def IsSeparableMetric (d X : V) : Prop :=
  IsMetricOn d X ∧ IsSeparable (metricTopology d X) X

/-- **Source:** Jech, Chapter 4, compatible metrics, pp. 42–44.
**Definition:** A topology is metrizable when an internal metric on its
carrier induces exactly that topology.
**Rationale:** Distinguishes the open-set family from a choice of metric.
**Formalization:** Compatibility is equality of actual internal families. -/
def IsMetrizable (T X : V) : Prop := ∃ d, IsMetricOn d X ∧ metricTopology d X = T

/-- **Source:** Jech, Chapter 4, Definition 4.12, p. 44.
**Definition:** A Polish space is a topology homeomorphic to a separable
complete metric space. **Rationale:** Polishness is topological and does
not require every compatible metric to be complete.
**Formalization:** Both carriers, the complete metric, and the homeomorphism
are internal sets; empty spaces are permitted by this convention. -/
def IsPolishSpace (T X : V) : Prop :=
  IsTopologyOn T X ∧ ∃ Y d f, IsCompleteMetric d Y ∧
    IsSeparable (metricTopology d Y) Y ∧ IsHomeomorphismFrom f X T Y (metricTopology d Y)

private theorem natural_common_upper {m n : V} (hm : m ∈ˢ (omega : V))
    (hn : n ∈ˢ (omega : V)) : ∃ k, k ∈ˢ (omega : V) ∧ m ⊆ˢ k ∧ n ⊆ˢ k := by
  rcases (ordinal_omega.mem hm).subset_total (ordinal_omega.mem hn) with hmn | hnm
  · exact ⟨n, hn, hmn, Subset.refl n⟩
  · exact ⟨m, hm, Subset.refl m, hnm⟩

private theorem sum_lt_sum {a b r : V} (ha : a ∈ˢ (realSet : V))
    (hb : b ∈ˢ (realSet : V)) (hr : r ∈ˢ (realSet : V))
    (har : RealLT a r) (hbr : RealLT b r) :
    RealLT (realAdd a b) (realAdd r r) :=
  (realAdd_lt_add_right ha hr hb har).trans (realAdd_lt_add_left hb hr hr hbr)

/-- **Source:** Jech, Chapter 4, constant metric sequences, pp. 40–44.
**Statement:** The constant internal sequence at a carrier point converges
to that point. **Proof:** All its distances to the point are zero.
**Formalization:** Exhibits the sequence as the actual graph on omega. -/
theorem metric_constant_converges {d X x : V} (hd : IsMetricOn d X)
    (hx : x ∈ˢ X) : MetricConverges d X (graph omega (fun _ => x)) x := by
  refine ⟨graph_isFunctionFrom (fun _ _ => hx), hx, ?_⟩
  intro e _ hp
  refine ⟨empty, empty_mem_omega, ?_⟩
  intro n hn _
  rw [value_graph_on _ _ hn, hd.self_distance hx]
  exact hp

/-- **Source:** Jech, Chapter 4, convergence implies the Cauchy condition,
pp. 40–44. **Statement:** Every convergent internal sequence is Cauchy.
**Proof:** Choose a smaller radius whose double is below the prescribed
error, then compare two tail terms through the limit.
**Formalization:** Uses the actual real triangle inequality and one common
internal tail bound. -/
theorem MetricConverges.cauchy {d X f x : V} (hd : IsMetricOn d X)
    (hf : MetricConverges d X f x) : IsCauchySequence d X f := by
  refine ⟨hf.1, ?_⟩
  intro e he hp
  obtain ⟨r, hr, hrp, hrr⟩ := real_positive_small_sum he hp
  obtain ⟨N, hN, htail⟩ := hf.2.2 r hr hrp
  refine ⟨N, hN, ?_⟩
  intro m hm hNm n hn hNn
  have hmX := function_value_mem hf.1 hm
  have hnX := function_value_mem hf.1 hn
  have hnx := htail n hn hNn
  have hxn : RealLT (metricDistance d x (value f n)) r :=
    (hd.symmetry _ hnX x hf.2.1) ▸ hnx
  exact RealLT.of_subset_of_lt (hd.triangle _ hmX x hf.2.1 _ hnX)
    ((sum_lt_sum (hd.distance_mem hmX hf.2.1) (hd.distance_mem hf.2.1 hnX)
      hr (htail m hm hNm) hxn).trans hrr)

/-- **Source:** Jech, Chapter 4, uniqueness of metric limits, pp. 40–44.
**Statement:** An internal sequence cannot converge to two distinct points.
**Proof:** Two sufficiently small limit neighborhoods contradict the
positive distance between hypothetical distinct limits.
**Formalization:** Uses the same sequence graph and its explicit carrier bounds. -/
theorem MetricConverges.unique {d X f x y : V} (hd : IsMetricOn d X)
    (hx : MetricConverges d X f x) (hy : MetricConverges d X f y) : x = y := by
  classical
  apply Classical.byContradiction
  intro hne
  have hp := hd.distance_pos hx.2.1 hy.2.1 hne
  obtain ⟨r, hr, hrp, hrr⟩ := real_positive_small_sum (hd.distance_mem hx.2.1 hy.2.1) hp
  obtain ⟨N, hN, hxTail⟩ := hx.2.2 r hr hrp
  obtain ⟨M, hM, hyTail⟩ := hy.2.2 r hr hrp
  obtain ⟨n, hn, hNn, hMn⟩ := natural_common_upper hN hM
  have hnX := function_value_mem hx.1 hn
  have hxn : RealLT (metricDistance d x (value f n)) r :=
    (hd.symmetry _ hnX x hx.2.1) ▸ hxTail n hn hNn
  have ht := RealLT.of_subset_of_lt (hd.triangle x hx.2.1 _ hnX y hy.2.1)
    ((sum_lt_sum (hd.distance_mem hx.2.1 hnX) (hd.distance_mem hnX hy.2.1)
      hr hxn (hyTail n hn hMn)).trans hrr)
  exact ht.2 rfl

/-- **Source:** Jech, Chapter 4, limits and closed sets, pp. 40–44.
**Statement:** A limit of a sequence entirely contained in a closed subset
belongs to that subset. **Proof:** A complementary positive ball would
eventually contain a term that also belongs to the closed set.
**Formalization:** Closedness uses the common topology induced by the metric. -/
theorem MetricConverges.mem_closed {d X f x C : V} (hd : IsMetricOn d X)
    (hf : MetricConverges d X f x) (hC : IsClosed (metricTopology d X) X C)
    (hterms : ∀ n, n ∈ˢ (omega : V) → value f n ∈ˢ C) : x ∈ˢ C := by
  classical
  apply Classical.byContradiction
  intro hnx
  obtain ⟨e, he, hp, hs⟩ := (mem_metricTopology.mp hC.2).2 x
    (mem_diff.mpr ⟨hf.2.1, hnx⟩)
  obtain ⟨N, hN, ht⟩ := hf.2.2 e he hp
  have hNX := function_value_mem hf.1 hN
  have hball : value f N ∈ˢ metricBall d X x e :=
    mem_metricBall.mpr ⟨hNX, (hd.symmetry _ hNX x hf.2.1) ▸ ht N hN (Subset.refl N)⟩
  exact (mem_diff.mp (hs _ hball)).2 (hterms N hN)

end Jech.Chapter04
