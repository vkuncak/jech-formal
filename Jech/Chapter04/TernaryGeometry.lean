import Jech.Chapter04.TernaryCoding
import Jech.Chapter04.RealMetric
import Jech.Chapter04.DyadicRadii
import Jech.Chapter04.RationalOrdinalReciprocalBridge
import Jech.Chapter04.RationalOrdinalPrincipalCuts
import Jech.Chapter04.RealOrdinalMetricBridge
import Jech.Chapter04.RealOrdinalMetricCompleteness

/-!
# The geometry and series of ternary coding

## Finite prefixes have an exact length

The coding construction can be described both by nested intervals
and by an infinite base-three sum. After $n$ choices, its interval
has length $3^{-n}$. Its left endpoint is the sum of the contributions
of the first $n$ digits: a zero choice contributes nothing and a one
choice contributes $2/3^{k+1}$ at position $k$.

We first prove that this finite-sum description agrees exactly with
the interval recursion. The partial sums here are auxiliary rational
computations with a proved bridge to the actual internal endpoint
codes. Thus the series notation will describe the already constructed
real point, rather than introduce a separate primitive notion of real
number or an unverified infinite sum.

<details class="proof" markdown="1">
<summary>Proof of the finite-prefix formula</summary>

At stage zero the partial sum is zero and the length is one. Suppose
the current interval is $[s,s+t]$. Its left third is
$[s,s+t/3]$; its right third is $[s+2t/3,s+t]$.
In both cases the new length is $t/3$. The left endpoint changes
by zero or by twice that new length, precisely the stated digit
contribution. Induction proves the endpoint formula at every natural
stage.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, ternary Cantor coding and Exercise 4.7,
pp.37,45. **Definition:** The rational length after n ternary choices is 1/3^n.
**Rationale:** Every step divides the parent length by three.
**Formalization:** This auxiliary value is connected to internal interval endpoints below. -/
def ternaryScale (n : Nat) : Rat := 1 / (3 ^ n)

/-- **Source:** Jech, Chapter 4, positive ternary interval lengths, pp.37,45.
**Statement:** Every ternary scale is positive.
**Proof:** Positive powers of three have positive reciprocals.
**Formalization:** Uses proved core rational arithmetic only through the established coding bridge. -/
theorem ternaryScale_pos (n : Nat) : 0 < ternaryScale n := by
  unfold ternaryScale
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))

/-- **Source:** Jech, Chapter 4, recursive ternary lengths, pp.37,45.
**Statement:** The next scale is one third of the current scale.
**Proof:** Expand the successor power and reciprocal of a product.
**Formalization:** This exact identity drives the endpoint induction. -/
theorem ternaryScale_succ (n : Nat) : ternaryScale (n+1) = ternaryScale n / 3 := by
  unfold ternaryScale
  rw [Rat.pow_succ]
  simp only [Rat.div_def, Rat.inv_mul_rev, Rat.one_mul]
  grind

/-- **Source:** Jech, Chapter 4, exact lengths of ternary prefixes, pp. 37, 45.
**Statement:** The ordinal width at a natural numeral is the code of the earlier reciprocal power of three.
**Proof:** Compare the initial values and the successive factors of one third.
**Formalization:** The typed power appears only in this comparison with the ordinal iteration. -/
theorem ternaryOrdinalScale_code (n : Nat) :
    ternaryOrdinalScale (vnat n : V) = rationalCode (ternaryScale n) := by
  induction n with
  | zero =>
    rw [show (vnat 0 : V) = empty from rfl, ternaryOrdinalScale_zero]
    change rationalCode (1 : Rat) = (rationalCode (ternaryScale 0) : V)
    rw [ternaryScale, Rat.pow_zero]
    congr 1
    grind
  | succ n ih =>
    have h3 : (ternaryOrdinalThree : V) = rationalCode 3 := rfl
    rw [show (vnat (n+1) : V) = vsucc (vnat n) from rfl, ternaryOrdinalScale_succ (vnat_mem_omega n),
      ih, h3, rationalOrdinalInv_code, rationalOrdinalMul_code, ternaryScale_succ, Rat.div_def, Rat.mul_comm]

/-- **Source:** Jech, Chapter 4, finite ternary sums, pp.37,45.
**Definition:** The nth prefix sum adds 2/3^(k+1) exactly at the nonzero input digits.
**Rationale:** Binary inputs choose the right third at precisely those positions.
**Formalization:** Natural indices are transported to internal numerals before evaluating f. -/
noncomputable def ternaryPrefixValue (f : V) : Nat → Rat
  | 0 => 0
  | n+1 => by
      classical
      exact ternaryPrefixValue f n + if value f (vnat n) = empty then 0 else 2 * ternaryScale (n+1)

/-- **Source:** Jech, Chapter 4, exact finite-sum interpretation of ternary coding,
pp.37,45. **Statement:** The stage-n interval has left endpoint the nth prefix sum
and right endpoint that sum plus 3^(-n).
**Proof:** Induct through the two explicit third-interval recurrences.
**Formalization:** Identifies the actual internal endpoint code with the auxiliary rational formula. -/
theorem ternaryIntervalAt_prefix_code (f : V) (n : Nat) :
    ternaryIntervalAt f (vnat n) =
      rationalIntervalCode (ternaryPrefixValue f n) (ternaryPrefixValue f n + ternaryScale n) := by
  classical
  induction n with
  | zero =>
    rw [show (vnat 0 : V) = empty from rfl, ternaryIntervalAt_zero]
    simp only [ternaryPrefixValue, ternaryScale, Rat.pow_zero, Rat.zero_add]
    have hone : (1 / 1 : Rat) = 1 := by grind
    rw [hone]
  | succ n ih =>
    change ternaryIntervalAt f (vsucc (vnat n)) = _
    rw [ternaryIntervalAt_succ f (vnat_mem_omega n), ih]
    have hscale := ternaryScale_succ n
    by_cases hz : value f (vnat n) = empty
    · rw [ternaryNext, ite_eq_left hz, ternaryLeft_code]
      simp only [ternaryPrefixValue, ite_eq_left hz, Rat.add_zero]
      have hright : (2 * ternaryPrefixValue f n +
          (ternaryPrefixValue f n + ternaryScale n)) / 3 =
          ternaryPrefixValue f n + ternaryScale (n+1) := by grind
      rw [hright]
    · rw [ternaryNext, ite_eq_right hz, ternaryRight_code]
      simp only [ternaryPrefixValue, ite_eq_right hz]
      have hleft : (ternaryPrefixValue f n +
          2 * (ternaryPrefixValue f n + ternaryScale n)) / 3 =
          ternaryPrefixValue f n + 2 * ternaryScale (n+1) := by grind
      have hright : ternaryPrefixValue f n + ternaryScale n =
          ternaryPrefixValue f n + 2 * ternaryScale (n+1) + ternaryScale (n+1) := by grind
      rw [hleft, hright]

/-- **Source:** Jech, Chapter 4, comparison of shrinking interval lengths,
pp.37,40,45. **Statement:** The length after n+1 ternary choices is below the nth dyadic radius.
**Proof:** The initial comparison is 1/3<1/2; dividing by three shrinks faster
than dividing by two, as induction and the dyadic doubling identity show.
**Formalization:** Supplies a cofinal quantitative bound for real metric convergence. -/
theorem ternaryScale_lt_dyadic (n : Nat) : ternaryScale (n+1) < dyadicRational n := by
  induction n with
  | zero =>
    unfold ternaryScale dyadicRational
    simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
    grind
  | succ n ih =>
    have ht := ternaryScale_succ (n+1)
    have hd := dyadicRational_double n
    have hp := dyadicRational_pos (n+1)
    grind

/-- **Source:** Jech, Chapter 4, decreasing ternary interval lengths,
pp.37,45. **Statement:** Increasing the natural stage weakly decreases the scale.
**Proof:** Each positive scale is divided by three, and induction composes the bounds.
**Formalization:** This comparison is later transferred to internal real radius cuts. -/
theorem ternaryScale_antitone {m n : Nat} (hmn : m ≤ n) : ternaryScale n ≤ ternaryScale m := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hmn
    exact Rat.le_refl
  | succ n ih =>
    rcases Nat.le_or_eq_of_le_succ hmn with h | h
    · have hn := ih h
      have hs := ternaryScale_succ n
      have hp := ternaryScale_pos n
      grind
    · subst m
      exact Rat.le_refl

/-!
## The infinite sum converges to the coded real

The canonical coded real lies in every interval of its branch. The
finite prefix sum is that interval's left endpoint, so its distance
from the coded real is at most $3^{-n}$. These lengths tend to zero:
after one more step they are smaller than the corresponding dyadic
radii, whose smallness was proved from the Archimedean property.

Consequently the internal sequence of real prefix sums converges to
the coded point. This gives the precise meaning of the source's
ternary series
$$\sum_{k=0}^{\infty}\frac{2a_k}{3^{k+1}},\qquad a_k\in\{0,1\}.$$
It is the limit of its finite sums in the constructed real metric.
The interval construction and the series therefore name the same
real number.

<details class="proof" markdown="1">
<summary>Proof of the distance bound and convergence</summary>

For two points in $[a,b]$, both differences of the points are bounded
above by $b-a$. Their absolute difference is therefore also bounded
by $b-a$. Apply this to the prefix left endpoint and the coded real
inside the stage-n interval. Its exact length is $3^{-n}$.

Given a positive error allowance, choose a dyadic radius smaller than
it. At the next ternary stage, the interval length is already below
that dyadic radius; later lengths are no larger. Thus every sufficiently
late prefix sum lies within the prescribed error of the coded real.
The same shrinking bound also proves that no other point belongs to
all the branch intervals.

</details>
-/

/-- **Source:** Jech, Chapter 4, weak real comparisons in interval estimates,
pp.37–40. **Statement:** A non-strict real-order comparison implies inclusion of the cuts.
**Proof:** Strict comparison already includes inclusion; equality gives reflexivity.
**Formalization:** Connects the strict-or-equality order convention with metric inequalities. -/
theorem real_orderLE_subset {a b : V} (h : OrderLE RealLT a b) : a ⊆ˢ b := by
  rcases h with h | rfl
  · exact h.1
  · exact Subset.refl _

/-- **Source:** Jech, Chapter 4, rational bounds for interval lengths, pp.37–40.
**Statement:** A weak rational inequality gives inclusion of the corresponding real cuts.
**Proof:** Split the rational comparison into strict inequality or equality.
**Formalization:** Uses the proved principal-cut order embedding. -/
theorem realOfRat_subset_of_le {p q : Rat} (hpq : p ≤ q) :
    (realOfRat p : V) ⊆ˢ realOfRat q := by
  rcases Rat.le_iff_lt_or_eq.mp hpq with h | rfl
  · exact ((realOfRat_lt_iff p q).mpr h).1
  · exact Subset.refl _

/-- **Source:** Jech, Chapter 4, diameter bounds for nested real intervals,
pp.37,40–41. **Statement:** The distance of two points in a closed interval
is bounded by the difference of its endpoints.
**Proof:** Both signed differences are bounded by the endpoint difference.
**Formalization:** The absolute value and subtraction are the actual cut operations. -/
theorem closedRealInterval_distance_bound {a b x y : V}
    (hx : x ∈ˢ closedOrderInterval RealLT realSet a b)
    (hy : y ∈ˢ closedOrderInterval RealLT realSet a b) :
    realDistance x y ⊆ˢ realSub b a := by
  obtain ⟨hxR, hax, hxb⟩ := mem_closedOrderInterval.mp hx
  obtain ⟨hyR, hay, hyb⟩ := mem_closedOrderInterval.mp hy
  unfold realDistance
  rw [realAbs_le_iff (realSub_mem_realSet hxR hyR), realNeg_sub hxR hyR]
  exact ⟨realAdd_mono (real_orderLE_subset hxb) (realNeg_mono (real_orderLE_subset hay)),
    realAdd_mono (real_orderLE_subset hyb) (realNeg_mono (real_orderLE_subset hax))⟩

private theorem closedOrdinalInterval_distance_bound {a b x y : V}
    (hx : x ∈ˢ closedOrderInterval CutLT realOrdinalSet a b)
    (hy : y ∈ˢ closedOrderInterval CutLT realOrdinalSet a b) :
    realOrdinalDistance x y ⊆ˢ realOrdinalSub b a := by
  obtain ⟨hxR, hax, hxb⟩ := mem_closedOrderInterval.mp hx
  obtain ⟨hyR, hay, hyb⟩ := mem_closedOrderInterval.mp hy
  unfold realOrdinalDistance
  rw [realOrdinalAbs_le_iff (realOrdinalSub_mem hxR hyR), realOrdinalSub, realOrdinalSub,
    realOrdinalNeg_add hxR (realOrdinalNeg_mem hyR), realOrdinalNeg_neg hyR, realOrdinalAdd_comm (realOrdinalNeg x) y]
  exact ⟨realOrdinalAdd_mono (real_orderLE_subset hxb) (realOrdinalNeg_mono (real_orderLE_subset hay)),
    realOrdinalAdd_mono (real_orderLE_subset hyb) (realOrdinalNeg_mono (real_orderLE_subset hax))⟩

/-- **Source:** Jech, Chapter 4, diameter of ternary prefix intervals, pp. 37, 45.
**Statement:** The ordinal metric distance between two points in a stage interval is bounded by its width.
**Proof:** Bound distance by cut subtraction of the endpoints and use the exact width recurrence.
**Formalization:** Both distance and its width bound are ordinal rational cuts. -/
theorem ternaryIntervalAt_ordinal_distance_bound (f : V) {n x y : V} (hn : n ∈ˢ (omega : V))
    (hx : x ∈ˢ ternaryClosedInterval (ternaryIntervalAt f n))
    (hy : y ∈ˢ ternaryClosedInterval (ternaryIntervalAt f n)) :
    realOrdinalDistance x y ⊆ˢ rationalOrdinalReal (ternaryOrdinalScale n) := by
  let p := ternaryIntervalAt f n
  change x ∈ˢ ternaryClosedInterval p at hx
  change y ∈ˢ ternaryClosedInterval p at hy
  have hp := interval_pair_coordinates (ternaryIntervalAt_native_valid f hn).1
  have h := closedOrdinalInterval_distance_bound hx hy
  change realOrdinalDistance x y ⊆ˢ realOrdinalSub (ternaryEndpoint (pairSecond p))
    (ternaryEndpoint (pairFirst p)) at h
  rw [ternaryEndpoint_eq_cut hp.1, ternaryEndpoint_eq_cut hp.2, realOrdinalSub,
    ← rationalOrdinalReal_neg hp.1, ← rationalOrdinalReal_add hp.2 (rationalOrdinalNeg_mem hp.1)] at h
  change realOrdinalDistance x y ⊆ˢ rationalOrdinalReal (ternaryOrdinalWidth (ternaryIntervalAt f n)) at h
  rwa [ternaryIntervalAt_width f hn] at h

/-- **Source:** Jech, Chapter 4, small ternary interval diameters, pp. 42, 45.
**Statement:** Every positive ordinal real radius exceeds the ternary scale of some internal stage.
**Proof:** Place a positive rational principal cut below the radius and choose a smaller dyadic weight.
The ternary scale at the next stage is smaller still.
**Formalization:** The choice of stage uses the finite ordinal denominator of the rational bound. -/
theorem ternaryOrdinalScale_cut_small {e : V} (he : e ∈ˢ (realOrdinalSet : V)) (hep : CutLT realOrdinalZero e) :
    ∃ n, n ∈ˢ (omega : V) ∧ CutLT (rationalOrdinalReal (ternaryOrdinalScale n)) e := by
  obtain ⟨q, hq, _, hqp, hqe⟩ := realOrdinal_positive_principal_below he hep
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hq
  have hap := (principalCut_order_iff rationalOrdinalLT_linearOrder rationalOrdinalZero_mem ha).mpr hqp
  obtain ⟨k, hk, hka⟩ := dyadicOrdinalWeight_small ha hap
  have hkn := vsucc_mem_omega hk
  have hscale := rationalOrdinalLT_linearOrder.trans (ternaryOrdinalScale_mem_pos hkn).1
    (dyadicOrdinalWeight_mem hk) ha (ternaryOrdinalScale_lt_dyadic hk) hka
  exact ⟨vsucc k, hkn, ((principalCut_order_iff rationalOrdinalLT_linearOrder
    (ternaryOrdinalScale_mem_pos hkn).1 ha).mp hscale).trans hqe⟩

/-- **Source:** Jech, Chapter 4, exact length of a ternary prefix interval, pp. 37, 45.
**Statement:** Two points in a stage-n ternary interval are at distance at most 3^(-n).
**Proof:** Transfer the ordinal metric bound using the exact comparison of the scale.
**Formalization:** This preserves the earlier statement with a typed natural index. -/
theorem ternaryIntervalAt_distance_bound (f : V) (n : Nat) {x y : V}
    (hx : x ∈ˢ ternaryClosedInterval (ternaryIntervalAt f (vnat n)))
    (hy : y ∈ˢ ternaryClosedInterval (ternaryIntervalAt f (vnat n))) :
    realDistance x y ⊆ˢ realOfRat (ternaryScale n) := by
  have h := ternaryIntervalAt_ordinal_distance_bound f (vnat_mem_omega n) hx hy
  rwa [realOrdinalDistance_eq, ternaryOrdinalScale_code,
    rationalOrdinalReal_eq_rationalReal (rationalCode_mem _)] at h

/-- **Source:** Jech, Chapter 4, ternary partial sums, p.37.
**Statement:** The embedded nth prefix sum is the left endpoint of its interval and belongs to it.
**Proof:** Use the endpoint formula and positivity of the ternary scale.
**Formalization:** Gives the membership needed to compare a partial sum with the coded real. -/
theorem ternaryPrefixValue_in_interval (f : V) (n : Nat) :
    realOfRat (ternaryPrefixValue f n) ∈ˢ ternaryClosedInterval (ternaryIntervalAt f (vnat n)) := by
  rw [ternaryIntervalAt_prefix_code, ternaryClosedInterval_code]
  apply closedOrderInterval_left (realOfRat_mem _)
  apply Or.inl
  apply (realOfRat_lt_iff _ _).mpr
  have h := ternaryScale_pos n
  grind

private theorem ternaryPartialSum_mem (f n : V) :
    ternaryEndpoint (pairFirst (ternaryIntervalAt f n)) ∈ˢ realOrdinalSet :=
  rationalOrdinalReal_mem (rationalOrdinalCodeOrZero_mem _)

/-- **Source:** Jech, Chapter 4, actual sequence of ternary partial sums, p. 37.
**Definition:** The omega graph sends each stage to its left endpoint cut.
**Rationale:** The successive left endpoints are the ternary partial sums.
**Formalization:** The graph is separated from omega times the ordinal cut carrier. -/
noncomputable def ternaryPartialSums (f : V) : V :=
  boundedGraph omega realOrdinalSet (fun n => ternaryEndpoint (pairFirst (ternaryIntervalAt f n)))

/-- **Source:** Jech, Chapter 4, actual sequence of ternary partial sums, p. 37.
**Statement:** The ordinal partial sums agree with the earlier graph formed from the typed finite sums.
**Proof:** Compare values by the exact prefix formula at each natural numeral.
**Formalization:** This proof compares the whole graph, including its domain. -/
theorem ternaryPartialSums_eq (f : V) : ternaryPartialSums f =
    graph omega (fun n => realOfRat (ternaryPrefixValue f (naturalValue n))) := by
  rw [ternaryPartialSums, boundedGraph_eq_graph (fun n _ => ternaryPartialSum_mem f n)]
  apply function_ext (graph_isFunction omega _) (graph_isFunction omega _)
  · rw [dom_graph, dom_graph]
  · intro n hn
    rw [dom_graph] at hn
    rw [value_graph_on omega _ hn, value_graph_on omega _ hn]
    obtain ⟨N, rfl⟩ := mem_omega_iff.mp hn
    rw [naturalValue_vnat, ternaryIntervalAt_prefix_code, rationalIntervalCode, pairFirst_kpair,
      ternaryEndpoint_eq_rationalReal]
    rfl

private theorem ternaryPartialSum_in_interval (f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    ternaryEndpoint (pairFirst (ternaryIntervalAt f n)) ∈ˢ ternaryClosedInterval (ternaryIntervalAt f n) := by
  apply closedOrderInterval_left (ternaryPartialSum_mem f n)
  have hp := ternaryIntervalAt_native_valid f hn
  have hc := interval_pair_coordinates hp.1
  rw [ternaryEndpoint_eq_cut hc.1, ternaryEndpoint_eq_cut hc.2]
  exact Or.inl ((principalCut_order_iff rationalOrdinalLT_linearOrder hc.1 hc.2).mp hp.2)

/-- **Source:** Jech, Chapter 4, agreement of ternary series and interval coding, p. 37.
**Statement:** The internal sequence of ternary partial sums converges in the ordinal real metric to the coded real.
**Proof:** Choose a stage whose width is below the requested radius. Every later left endpoint and the coded
point belong to that stage interval, so the diameter bound gives convergence.
**Formalization:** The eventual threshold is an internal ordinal and the metric is evaluated as a bounded graph. -/
theorem ternaryPartialSums_ordinal_converges (f : V) :
    RealOrdinalMetricConverges realOrdinalMetric realOrdinalSet (ternaryPartialSums f) (ternaryReal f) := by
  have hfun : IsFunctionFrom (ternaryPartialSums f) omega realOrdinalSet :=
    boundedGraph_isFunctionFrom (fun n _ => ternaryPartialSum_mem f n)
  refine ⟨hfun, (ternaryReal_native_spec f).1, ?_⟩
  intro e he hep
  obtain ⟨N, hN, hsmall⟩ := ternaryOrdinalScale_cut_small he hep
  refine ⟨N, hN, ?_⟩
  intro n hn hNn
  have hleft := omega_family_antitone (fun n => ternaryClosedInterval (ternaryIntervalAt f n))
    (fun _ hj => ternaryIntervalAt_nested f hj) hN hn hNn _ (ternaryPartialSum_in_interval f hn)
  have hdist := ternaryIntervalAt_ordinal_distance_bound f hN hleft ((ternaryReal_native_spec f).2 N hN)
  have hvalue : value (ternaryPartialSums f) n = ternaryEndpoint (pairFirst (ternaryIntervalAt f n)) :=
    value_boundedGraph hn (ternaryPartialSum_mem f n)
  rw [hvalue, realOrdinalDistance_eval (ternaryPartialSum_mem f n) (ternaryReal_native_spec f).1]
  exact CutLT.of_subset_of_lt hdist hsmall

/-- **Source:** Jech, Chapter 4, agreement of ternary series and interval coding, p. 37.
**Statement:** The internal ternary sequence converges to the coded real in the established real metric.
**Proof:** Transfer ordinal convergence across equality of the metric and carrier.
**Formalization:** Both predicates refer to the same internal sequence and limit. -/
theorem ternaryPartialSums_converges (f : V) :
    MetricConverges realMetric realSet (ternaryPartialSums f) (ternaryReal f) := by
  simpa only [realOrdinalMetric_eq, realOrdinalSet_eq_realSet] using
    realOrdinalMetricConverges_iff.mp (ternaryPartialSums_ordinal_converges f)

/-- **Source:** Jech, Chapter 4, uniqueness of ternary branch intersections, pp. 37, 45.
**Statement:** Any real point belonging to every stage interval is the coded real.
**Proof:** A positive distance between two points would exceed some stage's width, contradicting common membership.
**Formalization:** The shrinking bound and the distance use the ordinal real metric. -/
theorem ternary_intersection_unique {f x : V} (hx : x ∈ˢ (realSet : V))
    (hall : ∀ n, n ∈ˢ (omega : V) → x ∈ˢ ternaryClosedInterval (ternaryIntervalAt f n)) :
    x = ternaryReal f := by
  classical
  apply Classical.byContradiction
  intro hne
  have hx' : x ∈ˢ realOrdinalSet := (realOrdinalSet_eq_realSet (V := V)).symm ▸ hx
  have hy := (ternaryReal_native_spec f).1
  have hsub := realOrdinalSub_mem hx' hy
  have hdpos : CutLT realOrdinalZero (realOrdinalDistance x (ternaryReal f)) :=
    ⟨realOrdinalAbs_nonneg hsub, fun he => hne ((realOrdinalSub_eq_zero_iff hx' hy).mp
      ((realOrdinalAbs_eq_zero_iff hsub).mp he.symm))⟩
  obtain ⟨N, hN, hsmall⟩ := ternaryOrdinalScale_cut_small (realOrdinalDistance_mem hx' hy) hdpos
  have hbound := ternaryIntervalAt_ordinal_distance_bound f hN (hall N hN) ((ternaryReal_spec f).2 N hN)
  exact (CutLT.of_subset_of_lt hbound hsmall).2 rfl

/-- **Source:** Jech, Chapter 4, finite dependence of ternary prefixes,
pp.37,45. **Statement:** Agreement of the first n input values gives equal nth prefix sums.
**Proof:** Induct over the finite sum recurrence and use agreement of the last retained digit.
**Formalization:** Every queried input is the corresponding actual natural numeral. -/
theorem ternaryPrefixValue_eq_of_agree {f g : V} (n : Nat)
    (hagree : ∀ k, k < n → value f (vnat k) = value g (vnat k)) :
    ternaryPrefixValue f n = ternaryPrefixValue g n := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp := ih (fun k hk => hagree k (Nat.lt_succ_of_lt hk))
    have hv := hagree n (Nat.lt_succ_self n)
    change ternaryPrefixValue f n + (if value f (vnat n) = empty then 0 else 2 * ternaryScale (n+1)) =
      ternaryPrefixValue g n + (if value g (vnat n) = empty then 0 else 2 * ternaryScale (n+1))
    rw [hp, hv]

end Jech.Chapter04
