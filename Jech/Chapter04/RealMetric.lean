import Jech.Chapter04.MetricSpaces
import Jech.Chapter04.OrderTopology

/-!
# The usual metric on the real line

## Absolute value measures displacement

The real metric is

$$d(x,y)=|x-y|.$$

For a nonnegative real $a$, its **absolute value** is $a$; for a
negative real it is $-a$. Equivalently, $|a|$ is the larger of $a$
and $-a$. This description makes the useful estimates transparent:
both $a$ and $-a$ are at most $|a|$, and a real bounds $|a|$ exactly
when it bounds both of them.

In particular,

$$|a+b|\leq |a|+|b|.$$

Indeed, both $a+b$ and its negative are bounded by the right side.
Applying this to $(x-y)+(y-z)=x-z$ gives the metric triangle
inequality. Symmetry follows from $|{-a}|=|a|$, and zero distance
identifies the endpoints by additive cancellation.

<details class="proof" markdown="1">
<summary>Proof of the absolute-value and metric laws</summary>

Comparison with zero divides the definition into its two branches.
Order reversal by negation shows that the selected value is
nonnegative and bounds both signs of the original real. Conversely,
any common upper bound of the two signs bounds the selected value.
The same argument works for strict bounds.

For the triangle estimate, add the two inequalities
$a\leq|a|$ and $b\leq|b|$, and do the same with their negatives.
The common-upper-bound characterization yields the result. The
remaining metric identities follow from double negation, subtraction
cancellation, and the equivalence $|a|=0\iff a=0$.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, absolute value in the usual real metric,
p. 40. **Definition:** Absolute value is the real itself if nonnegative
and its negative otherwise. **Rationale:** Gives the ordinary magnitude
on the constructed ordered field.
**Formalization:** The sign test compares actual lower cuts. -/
noncomputable def realAbs (x : V) : V := by
  classical
  exact if (realZero : V) ⊆ˢ x then x else realNeg x

/-- **Source:** Jech, Chapter 4, closure of absolute value, p. 40.
**Statement:** The absolute value of a real is a real.
**Proof:** Either branch is the original real or its real negative.
**Formalization:** The result remains in the same internal real carrier. -/
theorem realAbs_mem_realSet {x : V} (hx : x ∈ˢ (realSet : V)) :
    realAbs x ∈ˢ (realSet : V) := by
  classical
  unfold realAbs
  split
  · exact hx
  · exact realNeg_mem_realSet hx

/-- **Source:** Jech, Chapter 4, nonnegative absolute-value branch,
p. 40. **Statement:** A nonnegative real equals its absolute value.
**Proof:** Evaluate the successful sign branch.
**Formalization:** Nonnegativity is inclusion of the zero cut. -/
theorem realAbs_of_nonneg {x : V} (hx : (realZero : V) ⊆ˢ x) : realAbs x = x := by
  unfold realAbs
  rw [ite_eq_left hx]

/-- **Source:** Jech, Chapter 4, nonpositive absolute-value branch,
p. 40. **Statement:** The absolute value of a nonpositive real is its
negative. **Proof:** The negative branch is immediate; if both signs
are nonnegative the real is zero and negation fixes it.
**Formalization:** Handles the shared zero boundary explicitly. -/
theorem realAbs_of_nonpos {x : V} (_hx : x ∈ˢ (realSet : V))
    (hn : x ⊆ˢ realZero) : realAbs x = realNeg x := by
  classical
  by_cases hp : (realZero : V) ⊆ˢ x
  · have he : x = realZero := Subset.antisymm hn hp
    rw [realAbs_of_nonneg hp, he, realNeg_zero]
  · unfold realAbs
    rw [ite_eq_right hp]

/-- **Source:** Jech, Chapter 4, positivity of magnitude, p. 40.
**Statement:** Every real absolute value is nonnegative.
**Proof:** In the negative case, reverse the comparison with zero.
**Formalization:** Proves the nonnegativity clause of the real metric. -/
theorem realAbs_nonnegative {x : V} (hx : x ∈ˢ (realSet : V)) :
    (realZero : V) ⊆ˢ realAbs x := by
  classical
  rcases real_subset_total real_zero_one_mem.1 hx with hp | hn
  · rw [realAbs_of_nonneg hp]
    exact hp
  · rw [realAbs_of_nonpos hx hn]
    exact (realNeg_nonneg_iff hx).mpr hn

/-- **Source:** Jech, Chapter 4, absolute-value bound, p. 40.
**Statement:** A real is at most its absolute value.
**Proof:** The nonnegative case is equality; the other case lies below
zero, which lies below the chosen negative.
**Formalization:** Expresses the comparison by cut inclusion. -/
theorem real_le_abs {x : V} (hx : x ∈ˢ (realSet : V)) : x ⊆ˢ realAbs x := by
  rcases real_subset_total real_zero_one_mem.1 hx with hp | hn
  · rw [realAbs_of_nonneg hp]
    exact Subset.refl _
  · exact Subset.trans hn (realAbs_nonnegative hx)

/-- **Source:** Jech, Chapter 4, two-sided magnitude bound, p. 40.
**Statement:** The negative of a real is also at most its absolute value.
**Proof:** In the nonpositive case it is the selected value; otherwise
negation lies below zero and then below the original real.
**Formalization:** This supplies the second half of the maximum description. -/
theorem real_neg_le_abs {x : V} (hx : x ∈ˢ (realSet : V)) : realNeg x ⊆ˢ realAbs x := by
  rcases real_subset_total real_zero_one_mem.1 hx with hp | hn
  · rw [realAbs_of_nonneg hp]
    have h := realNeg_mono hp
    rw [realNeg_zero] at h
    exact Subset.trans h hp
  · rw [realAbs_of_nonpos hx hn]
    exact Subset.refl _

/-- **Source:** Jech, Chapter 4, the maximum description of absolute value,
p. 40. **Statement:** A bound on absolute value is equivalent to a bound
on each sign. **Proof:** Use the two sign bounds and the defining branch.
**Formalization:** The upper bound is an actual set; it need not be assigned
a separate order structure for this inclusion equivalence. -/
theorem realAbs_le_iff {x y : V} (hx : x ∈ˢ (realSet : V)) :
    realAbs x ⊆ˢ y ↔ x ⊆ˢ y ∧ realNeg x ⊆ˢ y := by
  classical
  constructor
  · intro h
    exact ⟨Subset.trans (real_le_abs hx) h, Subset.trans (real_neg_le_abs hx) h⟩
  · intro h
    unfold realAbs
    split
    · exact h.1
    · exact h.2

/-- **Source:** Jech, Chapter 4, strict magnitude bounds in open balls,
p. 40. **Statement:** A strict bound on absolute value is equivalent to
strict bounds on both signs.
**Proof:** Use the maximum description and evaluate the defining branch.
**Formalization:** Gives the exact open, rather than closed, ball criterion. -/
theorem realAbs_lt_iff {x y : V} (hx : x ∈ˢ (realSet : V)) :
    RealLT (realAbs x) y ↔ RealLT x y ∧ RealLT (realNeg x) y := by
  classical
  constructor
  · intro h
    exact ⟨RealLT.of_subset_of_lt (real_le_abs hx) h,
      RealLT.of_subset_of_lt (real_neg_le_abs hx) h⟩
  · intro h
    unfold realAbs
    split
    · exact h.1
    · exact h.2

/-- **Source:** Jech, Chapter 4, sign symmetry of magnitude, p. 40.
**Statement:** Negating a real does not change its absolute value.
**Proof:** Each absolute value bounds both signs of the other.
**Formalization:** Uses double negation on the constructed real carrier. -/
theorem realAbs_neg {x : V} (hx : x ∈ˢ (realSet : V)) :
    realAbs (realNeg x) = realAbs x := by
  apply Subset.antisymm
  · apply (realAbs_le_iff (realNeg_mem_realSet hx)).mpr
    exact ⟨real_neg_le_abs hx, (realNeg_neg hx).symm ▸ real_le_abs hx⟩
  · apply (realAbs_le_iff hx).mpr
    refine ⟨?_, real_le_abs (realNeg_mem_realSet hx)⟩
    have h := real_neg_le_abs (realNeg_mem_realSet hx)
    rw [realNeg_neg hx] at h
    exact h

/-- **Source:** Jech, Chapter 4, zero magnitude, p. 40.
**Statement:** The absolute value of zero is zero.
**Proof:** Zero is nonnegative.
**Formalization:** Supplies the diagonal boundary in the metric formula. -/
theorem realAbs_zero : realAbs (realZero : V) = realZero :=
  realAbs_of_nonneg (Subset.refl _)

/-- **Source:** Jech, Chapter 4, separation by magnitude, p. 40.
**Statement:** A real has zero absolute value exactly when it is zero.
**Proof:** Both signs then lie below zero, forcing equality by order reversal.
**Formalization:** Establishes separation for the real distance. -/
theorem realAbs_eq_zero_iff {x : V} (hx : x ∈ˢ (realSet : V)) :
    realAbs x = realZero ↔ x = realZero := by
  constructor
  · intro he
    have hl : x ⊆ˢ realZero := he ▸ real_le_abs hx
    have hn : realNeg x ⊆ˢ realZero := he ▸ real_neg_le_abs hx
    have hp := realNeg_mono hn
    rw [realNeg_zero, realNeg_neg hx] at hp
    exact Subset.antisymm hl hp
  · intro he
    rw [he, realAbs_zero]

/-- **Source:** Jech, Chapter 4, addition of metric bounds, p. 40.
**Statement:** Adding two non-strict real bounds preserves the comparison.
**Proof:** Enlarge one summand at a time, commuting for the second one.
**Formalization:** A cut-inclusion law for the actual addition operation. -/
theorem realAdd_mono {a b c d : V} (hab : a ⊆ˢ b) (hcd : c ⊆ˢ d) :
    realAdd a c ⊆ˢ realAdd b d := by
  apply Subset.trans (realAdd_mono_right (z := c) hab)
  rw [realAdd_comm b c, realAdd_comm b d]
  exact realAdd_mono_right hcd

/-- **Source:** Jech, Chapter 4, absolute-value triangle inequality,
p. 40. **Statement:** The magnitude of a sum is at most the sum of the
magnitudes. **Proof:** Both signs of the sum have the asserted upper bound.
**Formalization:** Derived from the actual real ordered-group laws. -/
theorem realAbs_triangle {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) :
    realAbs (realAdd x y) ⊆ˢ realAdd (realAbs x) (realAbs y) := by
  apply (realAbs_le_iff (realAdd_mem_realSet hx hy)).mpr
  refine ⟨realAdd_mono (real_le_abs hx) (real_le_abs hy), ?_⟩
  rw [realNeg_add hx hy]
  exact realAdd_mono (real_neg_le_abs hx) (real_neg_le_abs hy)

/-- **Source:** Jech, Chapter 4, closure of displacement, p. 40.
**Statement:** The difference of two reals is a real.
**Proof:** Add the real negative of the second input.
**Formalization:** A convenient typed form of the derived subtraction definition. -/
theorem realSub_mem_realSet {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) : realSub x y ∈ˢ (realSet : V) :=
  realAdd_mem_realSet hx (realNeg_mem_realSet hy)

/-- **Source:** Jech, Chapter 4, cancellation of zero displacement, p. 40.
**Statement:** A difference is zero exactly when its two real inputs agree.
**Proof:** Add back the subtracted input; the converse is inverse cancellation.
**Formalization:** No external subtraction or equality decision is used. -/
theorem realSub_eq_zero_iff {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) : realSub x y = realZero ↔ x = y := by
  constructor
  · intro he
    have h := realSub_add_cancel hx hy
    rw [he, realZero_add hy] at h
    exact h.symm
  · rintro rfl
    exact realAdd_neg_cancel hx

/-- **Source:** Jech, Chapter 4, telescoping displacements, p. 40.
**Statement:** The sum of successive differences is the direct difference.
**Proof:** Reassociate and cancel the intermediate point with its negative.
**Formalization:** An exact identity used to derive the metric triangle law. -/
theorem realSub_chain {x y z : V} (_hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hz : z ∈ˢ (realSet : V)) :
    realAdd (realSub x y) (realSub y z) = realSub x z := by
  unfold realSub
  rw [realAdd_assoc, ← realAdd_assoc (realNeg y) y (realNeg z),
    realNeg_add_cancel hy, realZero_add (realNeg_mem_realSet hz)]

/-- **Source:** Jech, Chapter 4, usual real distance, p. 40.
**Definition:** The distance between two reals is the absolute value of
their difference. **Rationale:** This is the source's specified metric.
**Formalization:** Uses the constructed real addition, negation, and absolute value. -/
noncomputable def realDistance (x y : V) : V := realAbs (realSub x y)

/-- **Source:** Jech, Chapter 4, real-valued distance, p. 40.
**Statement:** The distance between two reals is a real.
**Proof:** Combine subtraction and absolute-value closure.
**Formalization:** Supplies the codomain proof for the distance graph. -/
theorem realDistance_mem {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) : realDistance x y ∈ˢ (realSet : V) :=
  realAbs_mem_realSet (realSub_mem_realSet hx hy)

/-- **Source:** Jech, Chapter 4, symmetry of the real metric, p. 40.
**Statement:** Interchanging two real endpoints preserves their distance.
**Proof:** Reversed subtraction is the negative and absolute value ignores sign.
**Formalization:** The equality concerns the concrete distance values. -/
theorem realDistance_symmetry {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) : realDistance x y = realDistance y x := by
  unfold realDistance
  rw [← realNeg_sub hx hy, realAbs_neg (realSub_mem_realSet hx hy)]

/-- **Source:** Jech, Chapter 4, triangle inequality for real distance,
p. 40. **Statement:** Distance between two reals is bounded by the sum
of the distances through a third real.
**Proof:** Apply the absolute-value triangle inequality to telescoping differences.
**Formalization:** This is the actual metric triangle inequality. -/
theorem realDistance_triangle {x y z : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hz : z ∈ˢ (realSet : V)) :
    realDistance x z ⊆ˢ realAdd (realDistance x y) (realDistance y z) := by
  unfold realDistance
  rw [← realSub_chain hx hy hz]
  exact realAbs_triangle (realSub_mem_realSet hx hy) (realSub_mem_realSet hy hz)

/-- **Source:** Jech, Chapter 4, internal graph of the usual real metric,
p. 40. **Definition:** The real metric is the distance assignment's graph
on the actual real square. **Rationale:** Makes the metric a set-coded function.
**Formalization:** The ordered-pair coordinates are decoded only on that domain. -/
noncomputable def realMetric : V := graph (prod (realSet : V) realSet)
  (fun p => realDistance (pairFirst p) (pairSecond p))

/-- **Source:** Jech, Chapter 4, graph/value agreement for the real metric,
p. 40. **Statement:** Evaluating the internal metric gives absolute displacement.
**Proof:** Evaluate its graph and decode the ordered pair.
**Formalization:** Both endpoints must belong to the real carrier. -/
theorem metricDistance_realMetric {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) : metricDistance realMetric x y = realDistance x y := by
  unfold metricDistance realMetric
  rw [value_graph_on _ _ (kpair_mem_prod.mpr ⟨hx, hy⟩), pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, the real line as a metric space, p. 40.
**Statement:** The internal absolute-displacement graph is a metric on
the constructed real carrier.
**Proof:** Assemble closure, nonnegativity, separation, symmetry, and the
proved triangle inequality. **Formalization:** Verifies the common internal
metric interface for the specific source formula. -/
theorem real_metric : IsMetricOn (realMetric : V) realSet := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply graph_isFunctionFrom
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    rw [pairFirst_kpair, pairSecond_kpair]
    exact realDistance_mem hx hy
  · intro x hx y hy
    rw [metricDistance_realMetric hx hy]
    exact realAbs_nonnegative (realSub_mem_realSet hx hy)
  · intro x hx y hy
    rw [metricDistance_realMetric hx hy]
    exact (realAbs_eq_zero_iff (realSub_mem_realSet hx hy)).trans (realSub_eq_zero_iff hx hy)
  · intro x hx y hy
    rw [metricDistance_realMetric hx hy, metricDistance_realMetric hy hx]
    exact realDistance_symmetry hx hy
  · intro x hx y hy z hz
    rw [metricDistance_realMetric hx hz, metricDistance_realMetric hx hy,
      metricDistance_realMetric hy hz]
    exact realDistance_triangle hx hy hz

/-!
## Metric balls are ordinary open intervals

The absolute-value condition can be rewritten as

$$|x-y|<\varepsilon
\quad\Longleftrightarrow\quad
x-\varepsilon<y<x+\varepsilon.$$

Consequently a real metric ball is exactly the open interval centered
at its center with the stated radius. This proves one direction of
topological compatibility. For the other, if an interval $(a,b)$
contains $x$, both $x-a$ and $b-x$ are positive. The smaller of
these two gaps is a radius whose ball around $x$ lies in the interval.
The metric topology therefore equals the previously constructed real
order topology. In particular, the rational real image remains a dense
at most countable subset, so the metric is separable.

<details class="proof" markdown="1">
<summary>Proof of the exact interval identity and topology equality</summary>

The strict absolute-value criterion bounds both $x-y$ and $y-x$ by
$\varepsilon$. Translate these inequalities using the real additive
laws to obtain the two interval inequalities. Translating back proves
the converse. The graph/value theorem transfers the same calculation
to the actual metric graph.

Every metric-open set is order-open because its local balls are open
intervals. Conversely, refine an order-open neighborhood to an interval,
then choose the smaller endpoint gap described above. Radius
monotonicity places that ball inside both endpoint-gap balls, whose
interval descriptions give the desired left and right bounds.

</details>
-/

/-- **Source:** Jech, Chapter 4, translation of distance inequalities,
p. 40. **Statement:** Bounding a difference strictly is equivalent to
bounding its minuend by the translated upper bound.
**Proof:** Add back the subtrahend and use strict translation invariance.
**Formalization:** A typed law for the constructed real subtraction. -/
theorem realSub_lt_iff_add {x y z : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hz : z ∈ˢ (realSet : V)) :
    RealLT (realSub x y) z ↔ RealLT x (realAdd z y) := by
  have h := realAdd_lt_iff (realSub_mem_realSet hx hy) hz hy
  rw [realSub_add_cancel hx hy] at h
  exact h.symm

/-- **Source:** Jech, Chapter 4, endpoint-gap cancellation, p. 40.
**Statement:** Subtracting x minus y from x recovers y.
**Proof:** Reverse the inner difference under negation, commute, and cancel.
**Formalization:** Used to identify the endpoint of an endpoint-gap ball. -/
theorem realSub_sub_cancel {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) : realSub x (realSub x y) = y := by
  change realAdd x (realNeg (realSub x y)) = y
  rw [realNeg_sub hx hy, realAdd_comm, realSub_add_cancel hy hx]

/-- **Source:** Jech, Chapter 4, exact real metric interval bound,
p. 40. **Statement:** Distance from x to y is below e exactly when y
lies strictly between x minus e and x plus e.
**Proof:** Rewrite the two sign inequalities for absolute value and translate.
**Formalization:** The radius is an internal real; positivity is unnecessary
for this equivalence, which also handles empty reversed intervals. -/
theorem realDistance_lt_iff {x y e : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (he : e ∈ˢ (realSet : V)) :
    RealLT (realDistance x y) e ↔
      RealLT (realSub x e) y ∧ RealLT y (realAdd x e) := by
  unfold realDistance
  rw [realAbs_lt_iff (realSub_mem_realSet hx hy), realNeg_sub hx hy]
  constructor
  · rintro ⟨hxy, hyx⟩
    have hl := (realSub_lt_iff_add hx hy he).mp hxy
    rw [realAdd_comm e y] at hl
    have hr := (realSub_lt_iff_add hy hx he).mp hyx
    rw [realAdd_comm e x] at hr
    exact ⟨(realSub_lt_iff_add hx he hy).mpr hl, hr⟩
  · rintro ⟨hl, hr⟩
    have hxy := (realSub_lt_iff_add hx he hy).mp hl
    rw [realAdd_comm y e] at hxy
    rw [realAdd_comm x e] at hr
    exact ⟨(realSub_lt_iff_add hx hy he).mpr hxy,
      (realSub_lt_iff_add hy hx he).mpr hr⟩

/-- **Source:** Jech, Chapter 4, balls in the real line, p. 40.
**Statement:** The actual real metric ball equals the corresponding open
order interval. **Proof:** Use graph evaluation and the distance-bound
equivalence at each real member.
**Formalization:** This is equality of internal subsets, not only equivalence
of informal descriptions. -/
theorem realMetric_ball_eq_interval {x e : V} (hx : x ∈ˢ (realSet : V))
    (he : e ∈ˢ (realSet : V)) :
    metricBall realMetric realSet x e =
      orderInterval RealLT realSet (realSub x e) (realAdd x e) := by
  apply ext
  intro y
  constructor
  · intro hy
    obtain ⟨hyR, hdist⟩ := mem_metricBall.mp hy
    rw [metricDistance_realMetric hx hyR] at hdist
    exact mem_orderInterval.mpr ⟨hyR, (realDistance_lt_iff hx hyR he).mp hdist⟩
  · intro hy
    obtain ⟨hyR, hl, hr⟩ := mem_orderInterval.mp hy
    apply mem_metricBall.mpr
    refine ⟨hyR, ?_⟩
    rw [metricDistance_realMetric hx hyR]
    exact (realDistance_lt_iff hx hyR he).mpr ⟨hl, hr⟩

/-- **Source:** Jech, Chapter 4, usual topology and the usual metric,
p. 40. **Statement:** The real metric induces exactly the real order
topology already generated by intervals.
**Proof:** Balls are intervals, and every interval neighborhood contains
the ball with the smaller positive endpoint gap.
**Formalization:** Proves equality of the two actual internal topology families. -/
theorem realMetric_topology : metricTopology (realMetric : V) realSet = realTopology := by
  apply Subset.antisymm
  · intro U hU
    obtain ⟨hUR, hlocal⟩ := mem_metricTopology.mp hU
    apply real_topology.open_of_local
    intro x hx
    obtain ⟨e, he, hp, hs⟩ := hlocal x hx
    refine ⟨metricBall realMetric realSet x e, ?_, metricBall_center real_metric (hUR x hx) hp, hs⟩
    rw [realMetric_ball_eq_interval (hUR x hx) he]
    exact (intervals_basis_orderTopology real_dense real_noEndpoints).1 _
      (mem_intervalBasis.mpr ⟨realSub x e, realSub_mem_realSet (hUR x hx) he,
        realAdd x e, realAdd_mem_realSet (hUR x hx) he, rfl⟩)
  · intro U hU
    apply mem_metricTopology.mpr
    refine ⟨real_topology.open_subset hU, ?_⟩
    intro x hx
    have hxR := real_topology.open_subset hU x hx
    obtain ⟨W, hW, hxW, hWU⟩ :=
      (intervals_basis_orderTopology real_dense real_noEndpoints).2.2 U hU x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_intervalBasis.mp hW
    obtain ⟨_, hax, hxb⟩ := mem_orderInterval.mp hxW
    let l := realSub x a
    let r := realSub b x
    have hl : l ∈ˢ (realSet : V) := realSub_mem_realSet hxR ha
    have hr : r ∈ˢ (realSet : V) := realSub_mem_realSet hb hxR
    have hlp : RealLT realZero l := (realSub_pos_iff hxR ha).mpr hax
    have hrp : RealLT realZero r := (realSub_pos_iff hb hxR).mpr hxb
    have hinside : ∀ e, e ∈ˢ (realSet : V) → e ⊆ˢ l → e ⊆ˢ r →
        metricBall realMetric realSet x e ⊆ˢ U := by
      intro e _ hel her y hy
      have hyl := metricBall_mono hel y hy
      have hyr := metricBall_mono her y hy
      rw [realMetric_ball_eq_interval hxR hl] at hyl
      rw [realMetric_ball_eq_interval hxR hr] at hyr
      have hyR := (mem_orderInterval.mp hyl).1
      have hlay := (mem_orderInterval.mp hyl).2.1
      have hyrb := (mem_orderInterval.mp hyr).2.2
      change RealLT (realSub x (realSub x a)) y at hlay
      rw [realSub_sub_cancel hxR ha] at hlay
      change RealLT y (realAdd x (realSub b x)) at hyrb
      rw [realAdd_comm x (realSub b x), realSub_add_cancel hb hxR] at hyrb
      exact hWU y (mem_orderInterval.mpr ⟨hyR, hlay, hyrb⟩)
    rcases real_subset_total hl hr with hlr | hrl
    · exact ⟨l, hl, hlp, hinside l hl (Subset.refl l) hlr⟩
    · exact ⟨r, hr, hrp, hinside r hr hrl (Subset.refl r)⟩

/-- **Source:** Jech, Chapter 4, separability of the real metric space,
p. 40. **Statement:** The usual real metric is separable.
**Proof:** Its topology is the order topology, whose rational image is
already proved dense and at most countable.
**Formalization:** Reuses the same actual rational-image witness. -/
theorem realMetric_separable : IsSeparableMetric (realMetric : V) realSet := by
  refine ⟨real_metric, ?_⟩
  rw [realMetric_topology]
  exact real_separable

/-!
## Order completeness gives metric completeness

Let $(x_n)$ be a Cauchy sequence of reals. Consider the set $L$ of
its **eventual strict lower bounds**:

$$L=\{a\in\mathbb R:\exists N\in\omega\;
\forall n\geq N,\ a<x_n\}.$$

This is an actual internal subset of the real carrier. The Cauchy
condition with error $1$ supplies a tail center $x_N$ such that
$x_N-1$ belongs to $L$ and $x_N+1$ bounds $L$ from above.
Consequently order completeness gives $x=\sup L$.

For any positive $r$, a sufficiently late term $x_m$ has every
later term between $x_m-r$ and $x_m+r$. Hence $x_m-r\in L$,
and $x_m+r$ is an upper bound of $L$. The supremum therefore satisfies

$$x_m-r\leq x\leq x_m+r.$$

Given a prescribed positive $\varepsilon$, use a smaller positive
$r<\varepsilon$ to turn these non-strict bounds into
$x_m-\varepsilon<x<x_m+\varepsilon$. The interval criterion
for distance now proves $x_m\to x$.

<details class="proof" markdown="1">
<summary>Proof of existence and convergence of the supremum</summary>

The Cauchy condition gives one tail on which all pairwise distances
are less than $r$. For a fixed term on this tail, its lower endpoint
$x_m-r$ is below all terms of the same tail and therefore belongs to
$L$. To show that the upper endpoint bounds all of $L$, take any
eventual lower bound $a$ and choose one index lying beyond both its
tail threshold and the Cauchy threshold. At that index,
$a<x_n<x_m+r$.

Apply this argument first with $r=1$ to obtain a nonempty bounded
set and its supremum. Apply it again with an arbitrarily small positive
$r$ to obtain the displayed two-sided bound for each late term.
Translation and order reversal by negation give the strict
$\varepsilon$ bounds. No subsequence, family of chosen tail indices,
or countable Choice principle is required.

</details>
-/

/-- **Source:** Jech, Chapter 4, completeness of the real metric, p. 40.
**Definition:** The eventual lower bounds of an internal real sequence
are the reals lying strictly below every term of some tail.
**Rationale:** Their supremum will be the limit of a Cauchy sequence.
**Formalization:** Separation on the actual real carrier constructs this set. -/
noncomputable def realEventualLowerBounds (f : V) : V :=
  sep (realSet : V) (fun a => ∃ N, N ∈ˢ (omega : V) ∧
    ∀ n, n ∈ˢ (omega : V) → N ⊆ˢ n → RealLT a (value f n))

/-- **Source:** Jech, Chapter 4, real-sequence lower-bound construction,
p. 40. **Statement:** An eventual lower bound is a real with the specified
strict tail inequality. **Proof:** Apply Separation membership.
**Formalization:** Tail indices are internal natural-number ordinals. -/
theorem mem_realEventualLowerBounds {f a : V} : a ∈ˢ realEventualLowerBounds f ↔
    a ∈ˢ (realSet : V) ∧ ∃ N, N ∈ˢ (omega : V) ∧
      ∀ n, n ∈ˢ (omega : V) → N ⊆ˢ n → RealLT a (value f n) := mem_sep

private theorem real_common_tail_index {m n : V} (hm : m ∈ˢ (omega : V))
    (hn : n ∈ˢ (omega : V)) : ∃ k, k ∈ˢ (omega : V) ∧ m ⊆ˢ k ∧ n ⊆ˢ k := by
  rcases (ordinal_omega.mem hm).subset_total (ordinal_omega.mem hn) with hmn | hnm
  · exact ⟨n, hn, hmn, Subset.refl n⟩
  · exact ⟨m, hm, Subset.refl m, hnm⟩

/-- **Source:** Jech, Chapter 4, interval form of the real Cauchy condition,
p. 40. **Statement:** A real Cauchy sequence eventually has every pair of
terms within the prescribed two-sided interval bound.
**Proof:** Rewrite its metric distances by the exact interval criterion.
**Formalization:** Both indices remain in the same internal tail. -/
theorem real_cauchy_tail_bounds {f e : V}
    (hf : IsCauchySequence realMetric realSet f) (he : e ∈ˢ (realSet : V))
    (hp : RealLT realZero e) :
    ∃ N, N ∈ˢ (omega : V) ∧ ∀ m, m ∈ˢ (omega : V) → N ⊆ˢ m →
      ∀ n, n ∈ˢ (omega : V) → N ⊆ˢ n →
        RealLT (realSub (value f m) e) (value f n) ∧
        RealLT (value f n) (realAdd (value f m) e) := by
  obtain ⟨N, hN, ht⟩ := hf.2 e he hp
  refine ⟨N, hN, ?_⟩
  intro m hm hNm n hn hNn
  have h := ht m hm hNm n hn hNn
  rw [metricDistance_realMetric (function_value_mem hf.1 hm) (function_value_mem hf.1 hn)] at h
  exact (realDistance_lt_iff (function_value_mem hf.1 hm) (function_value_mem hf.1 hn) he).mp h

/-- **Source:** Jech, Chapter 4, bounding eventual lower bounds of a real
Cauchy sequence, p. 40. **Statement:** Every sufficiently late term minus
a prescribed positive radius belongs to the eventual-lower-bound set,
and the same term plus the radius bounds that set above.
**Proof:** Compare any eventual lower bound with one term past both
relevant thresholds. **Formalization:** A single common index suffices;
no countable choice of thresholds is made. -/
theorem real_cauchy_eventual_bounds {f e : V}
    (hf : IsCauchySequence realMetric realSet f) (he : e ∈ˢ (realSet : V))
    (hp : RealLT realZero e) :
    ∃ N, N ∈ˢ (omega : V) ∧ ∀ m, m ∈ˢ (omega : V) → N ⊆ˢ m →
      realSub (value f m) e ∈ˢ realEventualLowerBounds f ∧
      IsUpperBoundOf RealLT realSet (realEventualLowerBounds f) (realAdd (value f m) e) := by
  obtain ⟨N, hN, ht⟩ := real_cauchy_tail_bounds hf he hp
  refine ⟨N, hN, ?_⟩
  intro m hm hNm
  have hmR := function_value_mem hf.1 hm
  constructor
  · exact mem_realEventualLowerBounds.mpr ⟨realSub_mem_realSet hmR he,
      N, hN, fun n hn hNn => (ht m hm hNm n hn hNn).1⟩
  · refine ⟨realAdd_mem_realSet hmR he, ?_⟩
    intro a ha
    obtain ⟨_, M, hM, haTail⟩ := mem_realEventualLowerBounds.mp ha
    obtain ⟨n, hn, hNn, hMn⟩ := real_common_tail_index hN hM
    exact Or.inr ((haTail n hn hMn).trans (ht m hm hNm n hn hNn).2)

/-- **Source:** Jech, Chapter 4, real metric completeness, p. 40.
**Statement:** Every internal real Cauchy sequence has a real metric limit.
**Proof:** Take the supremum of its nonempty bounded set of eventual
strict lower bounds and use arbitrarily small Cauchy tail bounds.
**Formalization:** The limit lies in the constructed real carrier and
the quantified sequence is an actual omega-domain graph. -/
theorem real_cauchy_has_limit {f : V} (hf : IsCauchySequence realMetric realSet f) :
    ∃ x, MetricConverges realMetric realSet f x := by
  obtain ⟨N, hN, hbound⟩ := real_cauchy_eventual_bounds hf real_zero_one_mem.2 realZero_lt_one
  have hstart := hbound N hN (Subset.refl N)
  obtain ⟨x, hsup⟩ := real_complete.supremum (realEventualLowerBounds f)
    sep_subset ⟨realSub (value f N) realOne, hstart.1⟩
    ⟨realAdd (value f N) realOne, hstart.2⟩
  have hxR := hsup.1.1
  refine ⟨x, hf.1, hxR, ?_⟩
  intro e he hp
  obtain ⟨r, hr, hrp, hrr⟩ := real_positive_small_sum he hp
  have hsmall := realAdd_lt_add_left real_zero_one_mem.1 hr hr hrp
  rw [realAdd_zero hr] at hsmall
  have hre : RealLT r e := hsmall.trans hrr
  obtain ⟨M, hM, htail⟩ := real_cauchy_eventual_bounds hf hr hrp
  refine ⟨M, hM, ?_⟩
  intro n hn hMn
  have hnR := function_value_mem hf.1 hn
  have hlower : realSub (value f n) r ⊆ˢ x :=
    cut_le_iff.mp (hsup.1.2 _ (htail n hn hMn).1)
  have hupper : x ⊆ˢ realAdd (value f n) r :=
    cut_le_iff.mp (hsup.2 _ (htail n hn hMn).2)
  have hleft := realAdd_lt_add_left (realNeg_mem_realSet he) (realNeg_mem_realSet hr)
    hnR (realNeg_lt hr he hre)
  have hright := realAdd_lt_add_left hr he hnR hre
  rw [metricDistance_realMetric hnR hxR]
  exact (realDistance_lt_iff hnR hxR he).mpr
    ⟨hleft.of_lt_of_subset hlower, RealLT.of_subset_of_lt hupper hright⟩

/-- **Source:** Jech, Chapter 4, completeness of the usual real metric,
p. 40. **Statement:** The usual metric on the constructed real line is
complete. **Proof:** Combine its metric laws with the preceding Cauchy
limit construction. **Formalization:** This proves metric completeness
from the already established order completeness. -/
theorem realMetric_complete : IsCompleteMetric (realMetric : V) realSet :=
  ⟨real_metric, fun _ hf => real_cauchy_has_limit hf⟩

/-!
## The real line is a Polish space

The usual real metric is now proved both complete and separable, and
its topology is exactly the real topology used in the preceding
sections. The identity graph is therefore an internal homeomorphism
from the real topological space to a separable complete metric space.
This verifies the real-line example of Definition 4.12.

More generally, any separable complete internal metric space satisfies
that definition by its identity homeomorphism. The construction includes
the empty-space convention: the identity graph still exists, and there
are no omega-sequences with values in the empty carrier.
-/

private theorem identity_topological_homeomorphism {T X : V} (hT : IsTopologyOn T X) :
    IsHomeomorphismFrom (identityOrderMap X) X T X T := by
  have hid := identityOrderMap_bijective X
  have hcont : ∀ g, IsFunctionFrom g X X →
      (∀ x, x ∈ˢ X → value g x = x) → IsContinuousFrom g X T X T := by
    intro g hg hv
    refine ⟨hg, ?_⟩
    intro U hU
    have he : inverseImage g U = U := by
      apply ext
      intro x
      constructor
      · intro hx
        obtain ⟨hxX, hval⟩ := (preimage_mem_iff hg).mp hx
        rw [hv x hxX] at hval
        exact hval
      · intro hx
        have hxX := hT.open_subset hU x hx
        exact (preimage_mem_iff hg).mpr ⟨hxX, (hv x hxX).symm ▸ hx⟩
    exact he.symm ▸ hU
  refine ⟨hid, hcont _ hid.1 (fun _ hx => value_identityOrderMap hx), ?_⟩
  apply hcont _ (inverse_isBijectionFrom hid).1
  intro x hx
  have h := bijection_inverse_value hid hx
  rw [value_identityOrderMap hx] at h
  exact h

/-- **Source:** Jech, Chapter 4, Definition 4.12 and its metric examples,
p. 44. **Statement:** A separable complete internal metric space is
Polish with its induced topology.
**Proof:** Its identity graph is a homeomorphism to itself.
**Formalization:** Supplies the actual internal homeomorphism witness and
retains the empty-carrier convention. -/
theorem complete_separable_metric_isPolish {d X : V} (hc : IsCompleteMetric d X)
    (hs : IsSeparable (metricTopology d X) X) : IsPolishSpace (metricTopology d X) X :=
  ⟨metricTopology_isTopology hc.1, X, d, identityOrderMap X, hc, hs,
    identity_topological_homeomorphism (metricTopology_isTopology hc.1)⟩

/-- **Source:** Jech, Chapter 4, the real line as a Polish space,
p. 44. **Statement:** The constructed real line with its usual topology
is Polish. **Proof:** Its compatible usual metric is complete and separable.
**Formalization:** Reuses the actual real carrier, distance graph, and
the proved equality with the existing real topology. -/
theorem real_polish : IsPolishSpace (realTopology : V) realSet := by
  rw [← realMetric_topology]
  exact complete_separable_metric_isPolish realMetric_complete realMetric_separable.2

end Jech.Chapter04
