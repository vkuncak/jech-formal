import Jech.Chapter04.PerfectMetricCantor
import Jech.Chapter04.RealMetric
import Jech.Chapter04.Condensation
import Jech.Chapter04.TernaryGeometry

/-!
# Perfect real sets have continuum size

## Theorem 4.5: branching inside a perfect set

**Theorem.** Every nonempty perfect subset of the real line is
equinumerous with the real line.

The upper cardinal bound is immediate from inclusion in the real
line. The lower bound contains the mathematics: encode every infinite
binary sequence by a different point of the perfect set. At each
finite stage, split a neighborhood meeting the set into two smaller
neighborhoods with disjoint closed intervals. Perfectness supplies
the two distinct points needed for this split. Make the intervals
shrink with the stage. Completeness supplies the limit along each
branch, and closedness keeps that limit in the original set.

The preceding metric construction proves a slightly stronger, local
statement. Whenever an open set $U$ meets a perfect real set $P$,
there is a closed Cantor copy inside $P\cap U$. Thus
$$|P\cap U|=|\mathbb R|.$$
The intersection itself need not be closed. We use a closed copy
inside it, so no false claim about its perfectness is needed.

<details class="proof" markdown="1">
<summary>Proof of the local and global cardinal equalities</summary>

The absolute-distance real metric is complete and separable, and its
topology is exactly the interval topology. Apply the constructed local
binary branching map in that metric. Its domain is the actual binary
sequence carrier, already equinumerous with the real line. This gives
an injection from the reals into $P\cap U$. Inclusion gives an
injection in the other direction, and Cantor–Bernstein gives the
bijection. Taking $U$ to be the whole real line proves Theorem 4.5.

In the real metric, the closed balls used by the generic proof are
closed intervals. Least rational-radius and dense-center codes make
the recursive choices uniform. Shrinking dyadic diameter bounds avoid
the undefined zero-stage expression $1/0$ in a literal transcription
of the source's size estimate.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, real closed-interval bounds, p.40.
**Statement:** Cut inclusion gives a non-strict real-order comparison.
**Proof:** Split equality from strict inclusion.
**Formalization:** Connects the interval and metric order conventions. -/
theorem real_subset_orderLE {a b : V} (h : a ⊆ˢ b) : OrderLE RealLT a b := by
  classical
  by_cases he : a = b
  · exact Or.inr he
  · exact Or.inl ⟨h, he⟩

/-- **Source:** Jech, Chapter 4, closed real metric neighborhoods, p.40.
**Statement:** A non-strict difference bound is equivalent to its translated
upper bound. **Proof:** Add back the subtrahend and cancel.
**Formalization:** Uses proved monotonicity and cancellation for real cuts. -/
theorem realSub_subset_iff_add {x y z : V} (hx : x ∈ˢ realSet)
    (hy : y ∈ˢ realSet) (hz : z ∈ˢ realSet) :
    realSub x y ⊆ˢ z ↔ x ⊆ˢ realAdd z y := by
  have h := realAdd_subset_iff (realSub_mem_realSet hx hy) hz hy
  rw [realSub_add_cancel hx hy] at h
  exact h.symm

/-- **Source:** Jech, Chapter 4, real closed balls in Theorem 4.5, p.40.
**Statement:** Distance at most e is exactly membership between x-e and x+e.
**Proof:** Bound both signs of the displacement and translate the comparisons.
**Formalization:** Weak inequalities are actual inclusion of real cuts. -/
theorem realDistance_subset_iff {x y e : V} (hx : x ∈ˢ realSet)
    (hy : y ∈ˢ realSet) (he : e ∈ˢ realSet) :
    realDistance x y ⊆ˢ e ↔ realSub x e ⊆ˢ y ∧ y ⊆ˢ realAdd x e := by
  unfold realDistance
  rw [realAbs_le_iff (realSub_mem_realSet hx hy), realNeg_sub hx hy]
  constructor
  · rintro ⟨hxy, hyx⟩
    have hl := (realSub_subset_iff_add hx hy he).mp hxy
    rw [realAdd_comm e y] at hl
    have hr := (realSub_subset_iff_add hy hx he).mp hyx
    rw [realAdd_comm e x] at hr
    exact ⟨(realSub_subset_iff_add hx he hy).mpr hl, hr⟩
  · rintro ⟨hl, hr⟩
    have hxy := (realSub_subset_iff_add hx he hy).mp hl
    rw [realAdd_comm y e] at hxy
    rw [realAdd_comm x e] at hr
    exact ⟨(realSub_subset_iff_add hx hy he).mpr hxy,
      (realSub_subset_iff_add hy hx he).mpr hr⟩

/-- **Source:** Jech, Chapter 4, interval tree in Theorem 4.5, p.40.
**Statement:** A closed ball for the constructed real metric is exactly the
closed order interval with its center plus or minus its radius.
**Proof:** Rewrite distance evaluation and the two weak endpoint bounds.
**Formalization:** Identifies the generic branching sets with actual source intervals. -/
theorem realMetric_closedBall_eq_interval {x e : V}
    (hx : x ∈ˢ realSet) (he : e ∈ˢ realSet) :
    closedMetricBall realMetric realSet x e =
      closedOrderInterval RealLT realSet (realSub x e) (realAdd x e) := by
  apply ext
  intro y
  constructor
  · intro hy
    obtain ⟨hyR, hd⟩ := mem_closedMetricBall.mp hy
    rw [metricDistance_realMetric hx hyR] at hd
    have hb := (realDistance_subset_iff hx hyR he).mp hd
    exact mem_closedOrderInterval.mpr
      ⟨hyR, real_subset_orderLE hb.1, real_subset_orderLE hb.2⟩
  · intro hy
    obtain ⟨hyR, hl, hr⟩ := mem_closedOrderInterval.mp hy
    apply mem_closedMetricBall.mpr
    refine ⟨hyR, ?_⟩
    rw [metricDistance_realMetric hx hyR]
    exact (realDistance_subset_iff hx hyR he).mpr
      ⟨real_orderLE_subset hl, real_orderLE_subset hr⟩

/-- **Source:** Jech, Chapter 4, Theorem 4.5 and Exercise 4.8, pp.40,45.
**Statement:** Every nonempty open part of a perfect real set has continuum
cardinality. **Proof:** The complete separable real metric supplies a local
Cantor injection; combine its continuum domain with the ambient upper bound.
**Formalization:** The local intersection is not assumed closed. -/
theorem perfect_real_local_equinumerous {P U : V}
    (hP : IsPerfectSet realTopology realSet P) (hU : U ∈ˢ realTopology)
    (hmeet : ∃ x, x ∈ˢ P ∧ x ∈ˢ U) :
    EquinumerousSets (inter P U) realSet := by
  have hPm : IsPerfectSet (metricTopology realMetric realSet) realSet P := by
    rw [realMetric_topology]
    exact hP
  have hUm : U ∈ˢ metricTopology realMetric realSet := by
    rw [realMetric_topology]
    exact hU
  have hlower := perfect_metric_local_cardinalLE realMetric_complete
    realMetric_separable.2 hPm hUm hmeet
  apply cantor_bernstein
  · exact cardinalLE_of_subset (fun _ hx => hP.2.1.1 _ (mem_inter.mp hx).1)
  · exact (show EquinumerousSets (realSet : V) cantorSpace from
      real_equinumerous_binary_sequences).cardinalLE.trans hlower

/-- **Source:** Jech, Chapter 4, Theorem 4.5, p.40.
**Statement:** Every nonempty perfect real set has continuum cardinality.
**Proof:** Apply the local construction in the whole real line and use inclusion.
**Formalization:** Retains the source's nonempty perfect-set convention. -/
theorem perfect_real_equinumerous {P : V} (hP : IsPerfectSet realTopology realSet P) :
    EquinumerousSets P realSet := by
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hP.1
  have he := perfect_real_local_equinumerous hP real_topology.whole_mem
    ⟨x, hx, hP.2.1.1 x hx⟩
  have hi : inter P realSet = P := by
    apply ext
    intro y
    exact ⟨fun hy => (mem_inter.mp hy).1,
      fun hy => mem_inter.mpr ⟨hy, hP.2.1.1 y hy⟩⟩
  rw [hi] at he
  exact he

/-- **Source:** Jech, Chapter 4, uncountability consequences of Theorem 4.5,
p.40. **Statement:** A set of continuum size is uncountable.
**Proof:** An injection from the real line into omega would contradict its
proved uncountability. **Formalization:** No cardinal representative is assumed. -/
theorem equinumerous_reals_uncountable {A : V} (h : EquinumerousSets A realSet) :
    UncountableSet A := by
  apply uncountable_iff_not_atMostCountable.mpr
  intro hc
  exact (uncountable_iff_not_atMostCountable.mp real_uncountable)
    (atMostCountable_iff_cardinalLE_omega.mpr (h.symm.cardinalLE.trans hc.cardinalLE))

/-- **Source:** Jech, Chapter 4, the real line as a perfect set, p.40.
**Statement:** Every real point is a limit point of the whole real line.
**Proof:** A basis interval around it contains a strictly larger point.
**Formalization:** Uses order density and the actual interval basis. -/
theorem real_every_point_limit {x : V} (hx : x ∈ˢ realSet) :
    IsLimitPoint realTopology realSet realSet x := by
  refine ⟨hx, ?_⟩
  intro U hU hxU
  have hB := intervals_basis_orderTopology (V := V) real_dense real_noEndpoints
  obtain ⟨W, hW, hxW, hWU⟩ := hB.2.2 U hU x hxU
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_intervalBasis.mp hW
  obtain ⟨_, hax, hxb⟩ := mem_orderInterval.mp hxW
  obtain ⟨y, hy, hxy, hyb⟩ := real_dense.between hx hb hxb
  refine ⟨y, hWU y (mem_orderInterval.mpr ⟨hy,
    real_complete.trans ha hx hy hax hxy, hyb⟩), hy, ?_⟩
  intro he
  subst y
  exact real_complete.irrefl hx hxy

/-- **Source:** Jech, Chapter 4, topology of the real line, p.40.
**Statement:** The whole real line is a nonempty perfect set.
**Proof:** It is nonempty and closed in itself, and density prevents isolated points.
**Formalization:** Uses the same perfectness predicate as Theorem 4.5. -/
theorem real_perfect : IsPerfectSet (realTopology : V) realSet realSet :=
  ⟨ne_empty_of_mem real_zero_one_mem.1, real_topology.closed_whole,
    fun _ hx => real_every_point_limit hx⟩

/-- **Source:** Jech, Chapter 4, cardinality of nonempty open sets, p.40.
**Statement:** Every nonempty open subset of the real line has continuum size.
**Proof:** Apply the local perfect-set theorem to the whole real line.
**Formalization:** Includes unbounded and disconnected open sets. -/
theorem real_open_equinumerous {U : V} (hU : U ∈ˢ realTopology) (hne : U ≠ empty) :
    EquinumerousSets U realSet := by
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
  have he := perfect_real_local_equinumerous real_perfect hU
    ⟨x, real_topology.open_subset hU x hx, hx⟩
  have hi : inter realSet U = U := by
    apply ext
    intro y
    exact ⟨fun hy => (mem_inter.mp hy).2,
      fun hy => mem_inter.mpr ⟨real_topology.open_subset hU y hy, hy⟩⟩
  rw [hi] at he
  exact he

/-- **Source:** Jech, Chapter 4, cardinality of open intervals, p.40.
**Statement:** Every interval with real endpoints a<b has continuum size.
**Proof:** Density makes it nonempty, and it is a member of the interval basis.
**Formalization:** An actual open interval subset is counted. -/
theorem real_interval_equinumerous {a b : V}
    (ha : a ∈ˢ realSet) (hb : b ∈ˢ realSet) (hab : RealLT a b) :
    EquinumerousSets (orderInterval RealLT realSet a b) realSet := by
  have hB := intervals_basis_orderTopology (V := V) real_dense real_noEndpoints
  obtain ⟨x, hx, hax, hxb⟩ := real_dense.between ha hb hab
  exact real_open_equinumerous (hB.1 _ (mem_intervalBasis.mpr ⟨a, ha, b, hb, rfl⟩))
    (ne_empty_of_mem (mem_orderInterval.mpr ⟨hx, hax, hxb⟩))

/-!
## Corollary 4.7: the closed-set cardinality dichotomy

**Corollary.** A closed subset of the real line is either at most
countable or equinumerous with the real line.

This conclusion has no continuum-hypothesis assumption. It concerns
closed sets, whose topological structure supplies a perfect kernel
whenever they are uncountable. Arbitrary real subsets need not have
that structure.

<details class="proof" markdown="1">
<summary>Proof of the closed-set dichotomy</summary>

If the closed set is not at most countable, its Cantor–Bendixson
kernel is nonempty and perfect. Theorem 4.5 gives continuum many
points already in that kernel. Inclusion in the original closed set
gives the lower bound, and inclusion in the real line gives the upper
bound. Cantor–Bernstein completes the comparison.

</details>
-/

/-- **Source:** Jech, Chapter 4, Corollary 4.7, p.40.
**Statement:** Every closed real set is at most countable or has continuum size.
**Proof:** In the uncountable case its canonical perfect kernel has continuum
size and lies in the set; the ambient carrier supplies the upper bound.
**Formalization:** Proves the dichotomy independently of CH. -/
theorem real_closed_countable_or_continuum {F : V}
    (hF : IsClosed realTopology realSet F) :
    AtMostCountable F ∨ EquinumerousSets F realSet := by
  classical
  by_cases hc : AtMostCountable F
  · exact Or.inl hc
  · right
    have hp := real_cantorBendixsonKernel_perfect hF
      (uncountable_iff_not_atMostCountable.mpr hc)
    have hs := cantorBendixsonKernel_spec real_topology real_t1 real_secondCountable hF
    apply cantor_bernstein (cardinalLE_of_subset hF.1)
    exact (perfect_real_equinumerous hp).symm.cardinalLE.trans
      (cardinalLE_of_subset hs.2.1)

/-!
## Exercise 4.8 — every open part of a perfect set is large

**Statement.** If $P$ is perfect and an open interval $(a,b)$ meets
$P$, prove that $P\cap(a,b)$ has continuum cardinality.

<details class="proof" markdown="1">
<summary>Solution</summary>

Apply the local perfect-set construction with the prescribed interval
as its initial open neighborhood. The constructed closed Cantor copy
lies in the intersection. Its continuum cardinality gives the lower
bound, and containment in the real line gives the upper bound. This
argument also explains why one need not claim that the open
intersection is itself perfect.

</details>
-/

/-- **Source:** Jech, Chapter 4, Exercise 4.8, p.45.
**Statement:** A nonempty interval part of a perfect real set has continuum size.
**Proof:** Specialize the local theorem to the real open interval.
**Formalization:** Both endpoints are actual reals, and meeting is explicit. -/
theorem exercise_4_8 {P a b : V} (hP : IsPerfectSet realTopology realSet P)
    (ha : a ∈ˢ realSet) (hb : b ∈ˢ realSet)
    (hmeet : ∃ x, x ∈ˢ P ∧ x ∈ˢ orderInterval RealLT realSet a b) :
    EquinumerousSets (inter P (orderInterval RealLT realSet a b)) realSet := by
  have hB := intervals_basis_orderTopology (V := V) real_dense real_noEndpoints
  exact perfect_real_local_equinumerous hP
    (hB.1 _ (mem_intervalBasis.mpr ⟨a, ha, b, hb, rfl⟩)) hmeet

/-!
## Exercise 4.9 — the difference between perfect sets

**Statement.** Let $P_1$ and $P_2$ be perfect real sets, with
$P_2$ not contained in $P_1$. Prove that $P_2\setminus P_1$
has continuum cardinality.

<details class="proof" markdown="1">
<summary>Solution</summary>

The complement of the closed set $P_1$ is open. The assumed point of
$P_2$ outside $P_1$ shows that this open set meets $P_2$. The local
version of Exercise 4.8 therefore applies directly, and its
intersection is precisely the stated difference.

</details>
-/

/-- **Source:** Jech, Chapter 4, Exercise 4.9, p.45.
**Statement:** If one perfect real set is not contained in another, their
ordered difference has continuum size. **Proof:** Apply the local theorem
in the open complement of the second set.
**Formalization:** The noninclusion hypothesis supplies an actual meeting point. -/
theorem exercise_4_9 {P₁ P₂ : V}
    (h₁ : IsPerfectSet realTopology realSet P₁)
    (h₂ : IsPerfectSet realTopology realSet P₂) (hnot : ¬ P₂ ⊆ˢ P₁) :
    EquinumerousSets (diff P₂ P₁) realSet := by
  classical
  have hex : ∃ x, x ∈ˢ P₂ ∧ ¬ x ∈ˢ P₁ := by
    apply Classical.byContradiction
    intro hn
    exact hnot (fun x hx => Classical.byContradiction (fun hnx => hn ⟨x, hx, hnx⟩))
  obtain ⟨x, hx, hxn⟩ := hex
  have he := perfect_real_local_equinumerous h₂ h₁.2.1.2
    ⟨x, hx, mem_diff.mpr ⟨h₂.2.1.1 x hx, hxn⟩⟩
  have hi : inter P₂ (diff realSet P₁) = diff P₂ P₁ := by
    apply ext
    intro y
    constructor
    · intro hy
      exact mem_diff.mpr ⟨(mem_inter.mp hy).1, (mem_diff.mp (mem_inter.mp hy).2).2⟩
    · intro hy
      exact mem_inter.mpr ⟨(mem_diff.mp hy).1,
        mem_diff.mpr ⟨h₂.2.1.1 y (mem_diff.mp hy).1, (mem_diff.mp hy).2⟩⟩
  rw [hi] at he
  exact he

end Jech.Chapter04
