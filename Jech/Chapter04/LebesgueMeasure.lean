import Jech.Chapter04.LebesgueIntervals
import Jech.Chapter04.IntervalCoverLength
import Jech.Chapter04.CompactCovers

/-!
# Calibrating the constructed Lebesgue measure

The interval-cost construction and Borel inclusion have been proved.
We must still show that the resulting values really are lengths. The
substantive inequality says that a countable half-open interval cover
of a closed interval cannot have total length smaller than the
length of the covered interval.

Fix a positive error budget. Move the left endpoint of the n-th
cover interval slightly to the left, by its positive scaled dyadic
error. The resulting open interval contains the original half-open
interval and has exactly that extra length. Compactness of the
covered closed interval supplies a finite prefix of this open cover.
The proved finite interval-cover inequality bounds the covered length
by the corresponding finite sum, and hence by the total enlarged
cover cost. Series additivity and the error-budget bound make this
at most the original cost plus the prescribed error. Removing the
arbitrary error proves the countable-cover lower bound.

This compactness step itself uses no countable choice: each enlarged
interval is given by an explicit formula from the supplied cover.
The explicit countable-choice hypothesis enters the measure's
countable-subadditivity theorem, as recorded in the preceding module.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem subtract_positive_lt {a e : V} (ha : a ∈ˢ (realSet : V))
    (he : e ∈ˢ (realSet : V)) (hep : RealLT realZero e) : RealLT (realSub a e) a := by
  have hp := realAdd_lt_add_left (real_zero_one_mem (V := V)).1 he ha hep
  rw [realAdd_zero ha] at hp
  apply (realAdd_lt_iff (realSub_mem_realSet ha he) ha he).mp
  rw [realSub_add_cancel ha he]
  exact hp

private theorem length_enlarge_left {a b e : V} (ha : a ∈ˢ (realSet : V))
    (he : e ∈ˢ (realSet : V)) : realSub b (realSub a e) = realAdd (realSub b a) e := by
  change realAdd b (realNeg (realAdd a (realNeg e))) = realAdd (realAdd b (realNeg a)) e
  rw [realNeg_add ha (realNeg_mem_realSet he), realNeg_neg he, realAdd_assoc]

private theorem length_enlarge_right (a b e : V) :
    realSub (realAdd b e) a = realAdd (realSub b a) e := by
  change realAdd (realAdd b e) (realNeg a) = realAdd (realAdd b (realNeg a)) e
  rw [realAdd_assoc, realAdd_comm e (realNeg a), ← realAdd_assoc]

private theorem real_orderLE_subset {a b : V} : OrderLE RealLT a b ↔ a ⊆ˢ b := by
  constructor
  · intro h
    rcases h with h | he
    · exact h.1
    · rw [he]
      exact Subset.refl _
  · intro h
    exact (cut_le_iff.mpr h).elim Or.inr Or.inl

/-!
<details class="proof" markdown="1">
<summary>Proof that a countable interval cover cannot shorten a closed interval</summary>

If the cover has infinite total cost, the desired bound holds because
every finite nonnegative length is below infinity. Otherwise fix a
positive real budget and enlarge the intervals as described above.
All enlarged endpoints are actual reals and retain their increasing
order. Their open intervals cover the given compact interval, so
the compact countable-cover theorem supplies a natural prefix that
already covers it. The finite length theorem applies to this actual
endpoint sequence. Its length graph is pointwise the sum of the
original cost graph and the error graph, by real subtraction algebra.
The established nonnegative-series identities therefore give the
original cost plus at most the chosen budget as an upper bound.
The arbitrary-error theorem removes that budget.

</details>
-/

/-- **Source:** Jech, Chapter 4, interval-length calibration for
Lebesgue measure, p. 42. **Statement:** Any actual countable half-open
interval cover of an ordered closed real interval has cost at least
the length of that closed interval.
**Proof:** Explicitly enlarge each cover interval to an open interval
with a summable positive error, use compactness and the finite length
inequality, add the exact cost series, and remove the arbitrary error.
**Formalization:** The original cover, enlarged endpoint sequence,
open cover, finite prefix, and all cost sequences are internal graphs.
**Axiom note:** This calibration lemma requires no CountableChoice premise. -/
theorem lebesgue_closedInterval_le_cover {F a b : V}
    (hF : IsFunctionFrom F omega (lebesgueIntervalCodes : V))
    (ha : a ∈ˢ (realSet : V)) (hb : b ∈ˢ (realSet : V)) (hab : a ⊆ˢ b)
    (hcover : closedOrderInterval RealLT realSet a b ⊆ˢ coverUnion lebesgueCoverSets F) :
    realSub b a ⊆ˢ coverCost lebesgueCoverCosts F := by
  classical
  have hlenR := realSub_mem_realSet hb ha
  have hlen : realSub b a ∈ˢ (ennrealSet : V) := mem_ennrealSet.mpr
    (Or.inl ⟨hlenR, (realSub_nonneg_iff hb ha).mpr hab⟩)
  have hcost := coverCost_mem lebesgueCoverCosts_function hF
  by_cases htop : coverCost lebesgueCoverCosts F = (ennTop : V)
  · rw [htop]
    exact enn_subset_top hlen
  have hcostR := (enn_finite_of_ne_top hcost htop).1
  apply enn_subset_of_forall_pos_add hlen hcostR
  intro e he hep
  let errors : V := ennErrorSequence e
  have herr : IsFunctionFrom errors omega ennrealSet := ennErrorSequence_function he hep
  have hterm : ∀ n, n ∈ˢ (omega : V) → value errors n ∈ˢ (realSet : V) ∧ RealLT realZero (value errors n) :=
    fun _ hn => ennErrorSequence_term he hep hn
  have hcode : ∀ n, n ∈ˢ (omega : V) →
      pairFirst (value F n) ∈ˢ (realSet : V) ∧ pairSecond (value F n) ∈ˢ (realSet : V) ∧
        pairFirst (value F n) ⊆ˢ pairSecond (value F n) := by
    intro n hn
    have h := lebesgueIntervalCode_spec (function_value_mem hF hn)
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  let G : V := graph omega (fun n =>
    kpair (realSub (pairFirst (value F n)) (value errors n)) (pairSecond (value F n)))
  have hvG : ∀ n, n ∈ˢ (omega : V) → value G n =
      kpair (realSub (pairFirst (value F n)) (value errors n)) (pairSecond (value F n)) :=
    fun _ hn => value_graph_on _ _ hn
  have hG : IsFunctionFrom G omega (prod (realSet : V) realSet) := by
    apply graph_isFunctionFrom
    intro n hn
    exact kpair_mem_prod.mpr ⟨realSub_mem_realSet (hcode n hn).1 (hterm n hn).1, (hcode n hn).2.1⟩
  have hleft : ∀ n, n ∈ˢ (omega : V) →
      RealLT (realSub (pairFirst (value F n)) (value errors n)) (pairFirst (value F n)) :=
    fun n hn => subtract_positive_lt (hcode n hn).1 (hterm n hn).1 (hterm n hn).2
  have hord : ∀ n, n ∈ˢ (omega : V) → pairFirst (value G n) ⊆ˢ pairSecond (value G n) := by
    intro n hn
    rw [hvG n hn, pairFirst_kpair, pairSecond_kpair]
    exact Subset.trans (hleft n hn).1 (hcode n hn).2.2
  let H : V := graph omega (fun n => orderInterval RealLT realSet (pairFirst (value G n)) (pairSecond (value G n)))
  have hvH : ∀ n, n ∈ˢ (omega : V) → value H n =
      orderInterval RealLT realSet (pairFirst (value G n)) (pairSecond (value G n)) :=
    fun _ hn => value_graph_on _ _ hn
  have hH : IsFunctionFrom H omega (realTopology : V) := by
    apply graph_isFunctionFrom
    intro n hn
    rw [hvG n hn, pairFirst_kpair, pairSecond_kpair]
    exact (intervals_basis_orderTopology real_dense real_noEndpoints).1 _
      (mem_intervalBasis.mpr ⟨_, realSub_mem_realSet (hcode n hn).1 (hterm n hn).1,
        _, (hcode n hn).2.1, rfl⟩)
  have hcoverH : closedOrderInterval RealLT realSet a b ⊆ˢ sUnion (ran H) := by
    intro x hx
    obtain ⟨n, hn, hxI⟩ := mem_coverUnion.mp (hcover x hx)
    have hvU : value (lebesgueCoverSets : V) (value F n) =
        halfOpenRealInterval (pairFirst (value F n)) (pairSecond (value F n)) :=
      value_graph_on _ _ (function_value_mem hF hn)
    rw [hvU] at hxI
    have hx' := mem_halfOpenRealInterval.mp hxI
    refine mem_sUnion.mpr ⟨value H n, value_mem_ran hH.1 (hH.2.1.symm ▸ hn), ?_⟩
    rw [hvH n hn, hvG n hn, pairFirst_kpair, pairSecond_kpair]
    exact mem_orderInterval.mpr ⟨hx'.1, RealLT.of_lt_of_subset (hleft n hn) hx'.2.1, hx'.2.2⟩
  obtain ⟨N, hN, hcoverN⟩ := compact_countable_cover_prefix (real_closedInterval_compact ha hb) hH hcoverH
  have hcoverN' : closedOrderInterval RealLT realSet a b ⊆ˢ
      sUnion (image (fun i => orderInterval RealLT realSet
        (pairFirst (value G i)) (pairSecond (value G i))) N) := by
    intro x hx
    obtain ⟨i, hi, hxI⟩ := mem_setPrefixUnion.mp (hcoverN x hx)
    have hiω := (ordinal_omega (V := V)).subset_of_mem hN i hi
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨i, hi, rfl⟩, hvH i hiω ▸ hxI⟩
  have hfinite := finite_open_interval_cover_length hG hord hN ha hb hab hcoverN'
  have htotal := Subset.trans hfinite (ennPartialSum_subset_sum hN)
  let costs : V := graph omega (fun n => value (lebesgueCoverCosts : V) (value F n))
  have hcosts : IsFunctionFrom costs omega ennrealSet := graph_isFunctionFrom
    (fun _ hn => function_value_mem lebesgueCoverCosts_function (function_value_mem hF hn))
  have hvalues : ennSum (intervalLengthGraph G) = ennSum (ennSequenceAdd costs errors) := by
    apply ennSum_congr (intervalLengthGraph_function hG hord) (ennSequenceAdd_function hcosts herr)
    intro n hn
    rw [intervalLengthGraph_value _ hn, hvG n hn, pairFirst_kpair, pairSecond_kpair,
      length_enlarge_left (hcode n hn).1 (hterm n hn).1]
    have hvS : value (ennSequenceAdd costs errors) n = ennAdd (value costs n) (value errors n) :=
      value_graph_on _ _ hn
    have hvC : value costs n = value (lebesgueCoverCosts : V) (value F n) := value_graph_on _ _ hn
    have hvCost : value (lebesgueCoverCosts : V) (value F n) =
        realSub (pairSecond (value F n)) (pairFirst (value F n)) :=
      value_graph_on _ _ (function_value_mem hF hn)
    rw [hvS, hvC, hvCost]
    rfl
  rw [hvalues, ennSum_add hcosts herr] at htotal
  exact Subset.trans htotal (ennAdd_mono (Subset.refl _ ) (ennErrorSequence_sum_le he hep))

/-!
## Closed interval values and null endpoints

Taking the infimum of the countable-cover lower bound shows that a
closed interval has outer value at least its length. For the reverse
inequality, cover it by one slightly longer half-open interval and
remove the arbitrarily small extra length. Thus its outer value is
exactly its length.

A singleton is contained in half-open intervals of every positive
length, so it has outer value zero. Adding or deleting finitely many
endpoints consequently changes no interval value. This proves the
same length formula for half-open and open intervals as well.
-/

/-- **Source:** Jech, Chapter 4, lower interval-length bound for
Lebesgue outer measure, p. 42. **Statement:** The outer value of an
ordered closed interval is at least its length.
**Proof:** Every countable code cover has at least that cost, so the
length is a lower bound for the cover-cost infimum.
**Formalization:** The proof also covers an empty family of available covers.
**Axiom note:** This lower bound requires no CountableChoice premise. -/
theorem lebesgueOuter_closedInterval_ge {a b : V} (ha : a ∈ˢ (realSet : V))
    (hb : b ∈ˢ (realSet : V)) (hab : a ⊆ˢ b) :
    realSub b a ⊆ˢ value (lebesgueOuterMeasure : V) (closedOrderInterval RealLT realSet a b) := by
  have hv : value (lebesgueOuterMeasure : V) (closedOrderInterval RealLT realSet a b) =
      coverOuterValue lebesgueCoverSets lebesgueCoverCosts lebesgueIntervalCodes
        (closedOrderInterval RealLT realSet a b) := value_graph_on _ _ (mem_power.mpr sep_subset)
  rw [hv]
  apply subset_ennInf (mem_ennrealSet.mpr
    (Or.inl ⟨realSub_mem_realSet hb ha, (realSub_nonneg_iff hb ha).mpr hab⟩))
  intro c hc
  obtain ⟨F, hF, rfl⟩ := mem_image.mp hc
  exact lebesgue_closedInterval_le_cover (mem_outerCovers.mp hF).1 ha hb hab (mem_outerCovers.mp hF).2

/-- **Source:** Jech, Chapter 4, exact interval measure, p. 42.
**Statement:** The constructed Lebesgue outer value of an ordered
closed real interval is exactly its length.
**Proof:** The countable-cover lower bound gives one inequality. A
single half-open interval with slightly extended right endpoint gives
the reverse inequality after removal of arbitrary positive error.
**Formalization:** The result calibrates the actual cover infimum;
interval length is not assumed as a measure axiom.
**Axiom note:** The explicit CountableChoice argument supplies the outer-measure interface. -/
theorem lebesgueOuter_closedInterval (hCC : CountableChoice V) {a b : V}
    (ha : a ∈ˢ (realSet : V)) (hb : b ∈ˢ (realSet : V)) (hab : a ⊆ˢ b) :
    value (lebesgueOuterMeasure : V) (closedOrderInterval RealLT realSet a b) = realSub b a := by
  have hm := lebesgueOuter_isOuterMeasure hCC
  have hK : closedOrderInterval RealLT realSet a b ⊆ˢ (realSet : V) := sep_subset
  apply Subset.antisymm _ (lebesgueOuter_closedInterval_ge ha hb hab)
  apply enn_subset_of_forall_pos_add (hm.value_mem hK) (realSub_mem_realSet hb ha)
  intro e he hep
  have hbE := realAdd_mem_realSet hb he
  have hbLt := realAdd_lt_add_left (real_zero_one_mem (V := V)).1 he hb hep
  rw [realAdd_zero hb] at hbLt
  have hcover : closedOrderInterval RealLT realSet a b ⊆ˢ halfOpenRealInterval a (realAdd b e) := by
    intro x hx
    have hx' := mem_closedOrderInterval.mp hx
    exact mem_halfOpenRealInterval.mpr ⟨hx'.1, real_orderLE_subset.mp hx'.2.1,
      RealLT.of_subset_of_lt (real_orderLE_subset.mp hx'.2.2) hbLt⟩
  have h := Subset.trans (hm.monotone _ _ hK sep_subset hcover)
    (lebesgueOuter_interval_le ha hbE (Subset.trans hab hbLt.1))
  rw [length_enlarge_right] at h
  exact h

/-- **Source:** Jech, Chapter 4, null endpoints in interval measure,
p. 42. **Statement:** Every real singleton has Lebesgue outer value zero.
**Proof:** It lies in a half-open interval of every positive length;
remove the arbitrary bound and use nonnegativity.
**Formalization:** This proves the null value before invoking completeness
to infer measurability of arbitrary subsets of null sets.
**Axiom note:** CountableChoice is the explicit outer-measure construction premise. -/
theorem lebesgueOuter_singleton (hCC : CountableChoice V) {a : V}
    (ha : a ∈ˢ (realSet : V)) : value (lebesgueOuterMeasure : V) (sing a) = realZero := by
  have hm := lebesgueOuter_isOuterMeasure hCC
  have hA : sing a ⊆ˢ (realSet : V) := fun x hx => (mem_sing.mp hx).symm ▸ ha
  apply Subset.antisymm _ (enn_nonnegative (hm.value_mem hA))
  apply enn_subset_of_forall_pos_add (hm.value_mem hA) (real_zero_one_mem (V := V)).1
  intro e he hep
  have haE := realAdd_mem_realSet ha he
  have haLt := realAdd_lt_add_left (real_zero_one_mem (V := V)).1 he ha hep
  rw [realAdd_zero ha] at haLt
  have hcover : sing a ⊆ˢ halfOpenRealInterval a (realAdd a e) := by
    intro x hx
    obtain rfl := mem_sing.mp hx
    exact mem_halfOpenRealInterval.mpr ⟨ha, Subset.refl _, haLt⟩
  have h := Subset.trans (hm.monotone _ _ hA sep_subset hcover)
    (lebesgueOuter_interval_le ha haE haLt.1)
  have hlength : realSub (realAdd a e) a = e := by
    rw [length_enlarge_right]
    change realAdd (realAdd a (realNeg a)) e = e
    rw [realAdd_neg_cancel ha, realZero_add he]
  rw [hlength] at h
  change value (lebesgueOuterMeasure : V) (sing a) ⊆ˢ realAdd realZero e
  rw [realZero_add he]
  exact h

private theorem closed_eq_half_union_singleton {a b : V} (hb : b ∈ˢ (realSet : V))
    (hab : a ⊆ˢ b) :
    closedOrderInterval RealLT realSet a b = binUnion (halfOpenRealInterval a b) (sing b) := by
  apply ext
  intro x
  constructor
  · intro hx
    have h := mem_closedOrderInterval.mp hx
    rcases h.2.2 with hlt | he
    · exact mem_binUnion.mpr (Or.inl (mem_halfOpenRealInterval.mpr ⟨h.1, real_orderLE_subset.mp h.2.1, hlt⟩))
    · exact mem_binUnion.mpr (Or.inr (mem_sing.mpr he))
  · intro hx
    rcases mem_binUnion.mp hx with hx | hx
    · have h := mem_halfOpenRealInterval.mp hx
      exact mem_closedOrderInterval.mpr ⟨h.1, real_orderLE_subset.mpr h.2.1, Or.inl h.2.2⟩
    · obtain rfl := mem_sing.mp hx
      exact mem_closedOrderInterval.mpr ⟨hb, real_orderLE_subset.mpr hab, Or.inr rfl⟩

/-- **Source:** Jech, Chapter 4, half-open interval measure,
p. 42. **Statement:** The constructed Lebesgue outer value of an
ordered half-open interval is exactly its length.
**Proof:** Its one-generator upper bound is sharp because adjoining
its null right endpoint gives the closed interval of that length.
**Formalization:** Finite outer subadditivity proves that adding the endpoint
cannot increase the value.
**Axiom note:** CountableChoice remains an explicit construction argument. -/
theorem lebesgueOuter_halfOpen (hCC : CountableChoice V) {a b : V}
    (ha : a ∈ˢ (realSet : V)) (hb : b ∈ˢ (realSet : V)) (hab : a ⊆ˢ b) :
    value (lebesgueOuterMeasure : V) (halfOpenRealInterval a b) = realSub b a := by
  have hm := lebesgueOuter_isOuterMeasure hCC
  have hI : halfOpenRealInterval a b ⊆ˢ (realSet : V) := sep_subset
  have hB : sing b ⊆ˢ (realSet : V) := fun x hx => (mem_sing.mp hx).symm ▸ hb
  apply Subset.antisymm (lebesgueOuter_interval_le ha hb hab)
  have h := hm.binary_subadd hI hB
  rw [← closed_eq_half_union_singleton hb hab, lebesgueOuter_closedInterval hCC ha hb hab,
    lebesgueOuter_singleton hCC hb, ennAdd_zero (hm.value_mem hI)] at h
  exact h

private theorem endpoint_pair_subset {a b : V} (ha : a ∈ˢ (realSet : V))
    (hb : b ∈ˢ (realSet : V)) : binUnion (sing a) (sing b) ⊆ˢ (realSet : V) := by
  intro x hx
  rcases mem_binUnion.mp hx with hx | hx
  · exact (mem_sing.mp hx).symm ▸ ha
  · exact (mem_sing.mp hx).symm ▸ hb

private theorem closed_eq_open_union_endpoints {a b : V} (ha : a ∈ˢ (realSet : V))
    (hb : b ∈ˢ (realSet : V)) (hab : a ⊆ˢ b) :
    closedOrderInterval RealLT realSet a b =
      binUnion (orderInterval RealLT realSet a b) (binUnion (sing a) (sing b)) := by
  apply ext
  intro x
  constructor
  · intro hx
    have h := mem_closedOrderInterval.mp hx
    rcases h.2.1 with hal | hea
    · rcases h.2.2 with hbr | heb
      · exact mem_binUnion.mpr (Or.inl (mem_orderInterval.mpr ⟨h.1, hal, hbr⟩))
      · exact mem_binUnion.mpr (Or.inr (mem_binUnion.mpr (Or.inr (mem_sing.mpr heb))))
    · exact mem_binUnion.mpr (Or.inr (mem_binUnion.mpr (Or.inl (mem_sing.mpr hea.symm))))
  · intro hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact orderInterval_subset_closed RealLT realSet a b x hx
    · rcases mem_binUnion.mp hx with hx | hx
      · obtain rfl := mem_sing.mp hx
        exact mem_closedOrderInterval.mpr ⟨ha, Or.inr rfl, real_orderLE_subset.mpr hab⟩
      · obtain rfl := mem_sing.mp hx
        exact mem_closedOrderInterval.mpr ⟨hb, real_orderLE_subset.mpr hab, Or.inr rfl⟩

/-- **Source:** Jech, Chapter 4, finite endpoint sets are null,
p. 42. **Statement:** The two endpoints of an interval form a set
of Lebesgue outer value zero.
**Proof:** Binary subadditivity adds the two proved singleton zero values.
**Formalization:** Equal endpoints are permitted; no disjointness is required. -/
theorem lebesgueOuter_endpoints (hCC : CountableChoice V) {a b : V}
    (ha : a ∈ˢ (realSet : V)) (hb : b ∈ˢ (realSet : V)) :
    value (lebesgueOuterMeasure : V) (binUnion (sing a) (sing b)) = realZero := by
  have hm := lebesgueOuter_isOuterMeasure hCC
  have hA : sing a ⊆ˢ (realSet : V) := fun x hx => (mem_sing.mp hx).symm ▸ ha
  have hB : sing b ⊆ˢ (realSet : V) := fun x hx => (mem_sing.mp hx).symm ▸ hb
  have h := hm.binary_subadd hA hB
  rw [lebesgueOuter_singleton hCC ha, lebesgueOuter_singleton hCC hb,
    ennAdd_zero realZero_mem_ennrealSet] at h
  exact Subset.antisymm h (enn_nonnegative (hm.value_mem (endpoint_pair_subset ha hb)))

/-- **Source:** Jech, Chapter 4, open interval measure, p. 42.
**Statement:** The constructed Lebesgue outer value of an ordered
bounded open interval is exactly its length.
**Proof:** It is contained in the closed interval, and adjoining its
two null endpoints recovers that interval. Use monotonicity and binary
subadditivity together with the closed interval formula.
**Formalization:** The formula also covers equal endpoints, giving zero.
**Axiom note:** CountableChoice is an explicit construction premise. -/
theorem lebesgueOuter_openInterval (hCC : CountableChoice V) {a b : V}
    (ha : a ∈ˢ (realSet : V)) (hb : b ∈ˢ (realSet : V)) (hab : a ⊆ˢ b) :
    value (lebesgueOuterMeasure : V) (orderInterval RealLT realSet a b) = realSub b a := by
  have hm := lebesgueOuter_isOuterMeasure hCC
  have hO : orderInterval RealLT realSet a b ⊆ˢ (realSet : V) := sep_subset
  have hK : closedOrderInterval RealLT realSet a b ⊆ˢ (realSet : V) := sep_subset
  apply Subset.antisymm
  · have h := hm.monotone _ _ hO hK (orderInterval_subset_closed RealLT realSet a b)
    rw [lebesgueOuter_closedInterval hCC ha hb hab] at h
    exact h
  · have h := hm.binary_subadd hO (endpoint_pair_subset ha hb)
    rw [← closed_eq_open_union_endpoints ha hb hab, lebesgueOuter_closedInterval hCC ha hb hab,
      lebesgueOuter_endpoints hCC ha hb, ennAdd_zero (hm.value_mem hO)] at h
    exact h

/-!
## The completed Lebesgue measure and the source's Borel conclusion

The **Lebesgue measurable sets** are the actual Carathéodory family
of the interval-cover outer measure. The **Lebesgue measure graph**
is its restriction to that family. The general extension theorem
proves that this is a complete, countably additive measure, and the
preceding ray and countable-basis argument proves that every Borel
set belongs to its domain.

The interval formula is independent of endpoint convention. Any set
between the open interval $(a,b)$ and its closed interval $[a,b]$
differs from the open interval only by a subset of the two endpoints.
That subset is null and measurable by completeness. Its measure is
squeezed between the already equal open and closed interval values,
so it is $b-a$. This single theorem includes all four usual choices
of open or closed endpoints, including the degenerate case $a=b$.

<details class="proof" markdown="1">
<summary>Proof of the actual measure and all endpoint conventions</summary>

Restrict the outer graph to the already proved Carathéodory
sigma-algebra. The extension theorem gives completeness and exact
countable additivity for internal disjoint sequences. Open-set
measurability and Borel minimality give the concrete Borel containment.
For a set lying between an open and closed interval, its portion
outside the open interval is a subset of the null endpoint pair.
The outer-null subset theorem makes that portion measurable. Union
with the open interval recovers the set, and monotonicity bounds
its value between the common endpoint-independent length bounds.
The restriction preserves that outer value.

</details>
-/

/-- **Source:** Jech, Chapter 4, the Lebesgue measurable family,
p. 42. **Definition:** Lebesgue measurable subsets form the
Carathéodory family of the explicitly constructed interval outer measure.
**Rationale:** Provides the actual internal measurable domain assumed in the source.
**Formalization:** This is a defined bounded family, whose sigma-algebra
properties have been proved from the cover construction. -/
noncomputable def lebesgueMeasurableSets : V := caratheodorySets lebesgueOuterMeasure realSet

/-- **Source:** Jech, Chapter 4, Lebesgue measure, p. 42.
**Definition:** The Lebesgue measure graph restricts the constructed
interval outer-measure graph to its measurable family.
**Rationale:** Retains the actual internal measure map as the primary artifact.
**Formalization:** Its exact domain, complete-measure laws, Borel inclusion,
and interval calibration are established by the accompanying theorems. -/
noncomputable def lebesgueMeasure : V := caratheodoryMeasure lebesgueOuterMeasure realSet

/-- **Source:** Jech, Chapter 4, Lebesgue measurability, p. 42.
**Definition:** A set is Lebesgue measurable when it belongs to the
constructed measurable family.
**Rationale:** Gives the source terminology a concrete internal interpretation.
**Formalization:** This abbreviation is membership in an actual set. -/
def IsLebesgueMeasurable (A : V) : Prop := A ∈ˢ (lebesgueMeasurableSets : V)

/-- **Source:** Jech, Chapter 4, sigma-algebra of Lebesgue measurable
sets, p. 42. **Statement:** Under explicit countable choice, the
constructed Lebesgue family is an internal sigma-algebra on the real line.
**Proof:** Apply the proved Carathéodory sigma-algebra theorem to the
proved interval-cover outer measure.
**Formalization:** Countable closure concerns actual omega-domain set sequences.
**Axiom note:** CountableChoice is an explicit mathematical hypothesis. -/
theorem lebesgue_sigmaAlgebra (hCC : CountableChoice V) :
    IsSigmaAlgebra (lebesgueMeasurableSets : V) realSet :=
  caratheodory_sigmaAlgebra (lebesgueOuter_isOuterMeasure hCC)

/-- **Source:** Jech, Chapter 4, existence of the complete Lebesgue
measure used on p. 42. **Statement:** The defined Lebesgue measure
graph is a complete countably additive measure on the defined
Lebesgue sigma-algebra.
**Proof:** Apply the proved complete-measure extension to the actual
interval-cover outer measure.
**Formalization:** No measure structure or interval-value law is postulated.
**Axiom note:** The simultaneous near-optimal-cover choices are recorded
by the explicit CountableChoice premise. -/
theorem lebesgue_complete_measure (hCC : CountableChoice V) :
    IsCompleteMeasureOn (lebesgueMeasure : V) lebesgueMeasurableSets realSet :=
  caratheodoryMeasure_complete (lebesgueOuter_isOuterMeasure hCC)

/-- **Source:** Jech, Chapter 4, evaluating Lebesgue measure,
p. 42. **Statement:** The actual measure graph agrees with the
interval outer measure on every Lebesgue measurable set.
**Proof:** Restriction preserves its retained values.
**Formalization:** Membership in the actual measurable domain is explicit.
**Axiom note:** CountableChoice supplies the proved outer-measure interface. -/
theorem lebesgueMeasure_value (hCC : CountableChoice V) {A : V}
    (hA : IsLebesgueMeasurable A) : value (lebesgueMeasure : V) A = value lebesgueOuterMeasure A :=
  caratheodoryMeasure_value (lebesgueOuter_isOuterMeasure hCC) hA

/-- **Source:** Jech, Chapter 4, Borel sets are Lebesgue measurable,
p. 42. **Statement:** Every Borel set of the constructed real topology
is Lebesgue measurable in the defined measure's actual domain.
**Proof:** Use the concrete Borel inclusion proved by interval splitting
and the at most countable rational basis.
**Formalization:** This completes the source bridge with an existing
complete measure rather than a hypothetical sigma-algebra.
**Axiom note:** CountableChoice is explicit. -/
theorem borel_lebesgue_measurable (hCC : CountableChoice V) {A : V}
    (hA : IsBorel (realTopology : V) realSet A) : IsLebesgueMeasurable A :=
  lebesgue_borel_inclusion hCC A hA

/-- **Source:** Jech, Chapter 4, interval length independently of
endpoint convention, p. 42. **Statement:** Any set between the open
and closed intervals with ordered real endpoints is Lebesgue
measurable and has measure equal to the endpoint difference.
**Proof:** Its additional part is a subset of the null endpoint pair;
combine null-set completeness with open measurability and squeeze
its outer value between the equal open and closed interval values.
**Formalization:** Includes all four endpoint conventions and the
degenerate equal-endpoint case in one actual internal-set theorem.
**Axiom note:** The explicit CountableChoice premise supplies the measure. -/
theorem lebesgue_interval_measure (hCC : CountableChoice V) {a b I : V}
    (ha : a ∈ˢ (realSet : V)) (hb : b ∈ˢ (realSet : V)) (hab : a ⊆ˢ b)
    (hOI : orderInterval RealLT realSet a b ⊆ˢ I)
    (hIK : I ⊆ˢ closedOrderInterval RealLT realSet a b) :
    IsLebesgueMeasurable I ∧ value (lebesgueMeasure : V) I = realSub b a := by
  have hm := lebesgueOuter_isOuterMeasure hCC
  have hI : I ⊆ˢ (realSet : V) := Subset.trans hIK sep_subset
  have hO : orderInterval RealLT realSet a b ⊆ˢ (realSet : V) := sep_subset
  have hK : closedOrderInterval RealLT realSet a b ⊆ˢ (realSet : V) := sep_subset
  have hrem : diff I (orderInterval RealLT realSet a b) ⊆ˢ binUnion (sing a) (sing b) := by
    intro x hx
    have hx' := mem_diff.mp hx
    have hxK := hIK x hx'.1
    rw [closed_eq_open_union_endpoints ha hb hab] at hxK
    exact (mem_binUnion.mp hxK).resolve_left hx'.2
  have hnull := hm.null_subset (endpoint_pair_subset ha hb) (lebesgueOuter_endpoints hCC ha hb) hrem
  have hmeas := (lebesgue_openInterval_measurable hCC ha hb).union hnull.1
  have he : binUnion (orderInterval RealLT realSet a b) (diff I (orderInterval RealLT realSet a b)) = I := by
    apply ext
    intro x
    constructor
    · intro hx
      exact (mem_binUnion.mp hx).elim (hOI x) (fun h => (mem_diff.mp h).1)
    · intro hx
      by_cases hxO : x ∈ˢ orderInterval RealLT realSet a b
      · exact mem_binUnion.mpr (Or.inl hxO)
      · exact mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨hx, hxO⟩))
  rw [he] at hmeas
  have hmem : IsLebesgueMeasurable I := mem_caratheodorySets.mpr hmeas
  refine ⟨hmem, ?_⟩
  rw [lebesgueMeasure_value hCC hmem]
  have hlo := hm.monotone _ _ hO hI hOI
  have hhi := hm.monotone _ _ hI hK hIK
  rw [lebesgueOuter_openInterval hCC ha hb hab] at hlo
  rw [lebesgueOuter_closedInterval hCC ha hb hab] at hhi
  exact Subset.antisymm hhi hlo

/-- **Source:** Jech, Chapter 4, measure of an open interval, p. 42.
**Statement:** The actual Lebesgue measure of an ordered bounded open
interval is its length.
**Proof:** Specialize the endpoint-independent interval theorem.
**Formalization:** The theorem concerns evaluation of the actual measure graph.
**Axiom note:** CountableChoice is explicit. -/
theorem lebesgue_openInterval_measure (hCC : CountableChoice V) {a b : V}
    (ha : a ∈ˢ (realSet : V)) (hb : b ∈ˢ (realSet : V)) (hab : a ⊆ˢ b) :
    value (lebesgueMeasure : V) (orderInterval RealLT realSet a b) = realSub b a :=
  (lebesgue_interval_measure hCC ha hb hab (Subset.refl _)
    (orderInterval_subset_closed RealLT realSet a b)).2

/-- **Source:** Jech, Chapter 4, measure of a closed interval, p. 42.
**Statement:** The actual Lebesgue measure of an ordered bounded closed
interval is its length.
**Proof:** Specialize the endpoint-independent interval theorem.
**Formalization:** Equal endpoints give the proved zero singleton measure.
**Axiom note:** CountableChoice is explicit. -/
theorem lebesgue_closedInterval_measure (hCC : CountableChoice V) {a b : V}
    (ha : a ∈ˢ (realSet : V)) (hb : b ∈ˢ (realSet : V)) (hab : a ⊆ˢ b) :
    value (lebesgueMeasure : V) (closedOrderInterval RealLT realSet a b) = realSub b a :=
  (lebesgue_interval_measure hCC ha hb hab (orderInterval_subset_closed RealLT realSet a b)
    (Subset.refl _)).2

/-- **Source:** Jech, Chapter 4, measure of half-open intervals,
p. 42. **Statement:** The actual Lebesgue measure of an ordered
half-open real interval is its length.
**Proof:** Its measurable membership is known from ray differences,
and its outer value has been calibrated exactly.
**Formalization:** Transfers the constructed outer value through the
proved restriction-evaluation theorem.
**Axiom note:** CountableChoice is explicit. -/
theorem lebesgue_halfOpen_measure (hCC : CountableChoice V) {a b : V}
    (ha : a ∈ˢ (realSet : V)) (hb : b ∈ˢ (realSet : V)) (hab : a ⊆ˢ b) :
    value (lebesgueMeasure : V) (halfOpenRealInterval a b) = realSub b a := by
  have hI : IsLebesgueMeasurable (halfOpenRealInterval a b) :=
    mem_caratheodorySets.mpr (lebesgue_halfOpen_measurable hCC ha hb)
  rw [lebesgueMeasure_value hCC hI, lebesgueOuter_halfOpen hCC ha hb hab]

end Jech.Chapter04
