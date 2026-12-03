import Jech.Chapter04.CoverMeasurability

/-!
# Interval covers for Lebesgue measure

We now construct the real-line example assumed in the source's
measure-theory paragraph. The cover generators are bounded half-open
intervals

$$[a,b)=\{x\in\mathbb R:a\leq x<b\},\qquad a\leq b,$$

with assigned cost $b-a$. All endpoint pairs belong to the bounded
internal set of real pairs, so the set of countable covers and its
cost infimum are legitimate internal constructions. Allowing all
real endpoints makes the exact upper bound for each interval and its
splitting identities immediate to formulate. The rational interval
basis will still supply the countability argument for arbitrary open
sets. The extended values remain the existing real cuts, together
with the whole rational carrier representing infinity.

The equal-endpoint interval is empty and costs zero. It pads every
finite cover to an omega-sequence. The generic cover theorem therefore
gives an actual outer measure under the explicit countable-choice
hypothesis. A single interval, followed by empty padding, shows that
its outer value is at most its length. The opposite inequality will
be proved from compact interval covers; it is not part of the
definition of this outer value.

Splitting a half-open interval at a real threshold produces either
an empty piece and the original interval, or two adjacent half-open
intervals. Their lengths add exactly to the original length. The
generator criterion consequently makes every open lower ray
measurable. This is the first step toward the full Borel inclusion.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, interval lengths in the Lebesgue
measure paragraph, p. 42. **Definition:** The half-open interval
contains actual reals at least a and strictly below b.
**Rationale:** Adjacent intervals split without overlap at their common endpoint.
**Formalization:** The interval is bounded by the constructed real carrier. -/
noncomputable def halfOpenRealInterval (a b : V) : V :=
  sep realSet (fun x => a ⊆ˢ x ∧ RealLT x b)

/-- **Source:** Jech, Chapter 4, half-open interval membership,
p. 42. **Statement:** Membership is real-carrier membership and the
specified weak and strict endpoint comparisons.
**Proof:** Apply Separation membership.
**Formalization:** Endpoint comparison is the proved cut order. -/
theorem mem_halfOpenRealInterval {a b x : V} :
    x ∈ˢ halfOpenRealInterval a b ↔ x ∈ˢ (realSet : V) ∧ a ⊆ˢ x ∧ RealLT x b := mem_sep

/-- **Source:** Jech, Chapter 4, zero-length interval covers,
p. 42. **Statement:** An equal-endpoint half-open interval is empty.
**Proof:** A point cannot be both at least and strictly below the same endpoint.
**Formalization:** Supplies an actual empty interval code for cover padding. -/
theorem halfOpenRealInterval_self (a : V) : halfOpenRealInterval a a = empty := by
  apply eq_empty
  intro x hx
  have h := mem_halfOpenRealInterval.mp hx
  exact h.2.2.2 (Subset.antisymm h.2.2.1 h.2.1)

/-- **Source:** Jech, Chapter 4, endpoint comparison in measurable
interval splitting, p. 42. **Statement:** For actual real cuts, not
being strictly below an endpoint is exactly being at least that endpoint.
**Proof:** Use totality of cut inclusion and separate the equality case.
**Formalization:** This connects negated strict membership with weak interval bounds. -/
theorem real_not_lt_iff_subset {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) : (¬ RealLT x y) ↔ y ⊆ˢ x := by
  classical
  constructor
  · intro hnot
    rcases real_subset_total hy hx with hyx | hxy
    · exact hyx
    by_cases he : x = y
    · rw [he]
      exact Subset.refl _
    · exact False.elim (hnot ⟨hxy, he⟩)
  · intro hyx hxy
    exact hxy.2 (Subset.antisymm hxy.1 hyx)

/-- **Source:** Jech, Chapter 4, measurable rays in the Lebesgue
construction, p. 42. **Definition:** The open lower ray at r consists
of real points strictly below r.
**Rationale:** Splitting cover generators at one threshold proves its measurability.
**Formalization:** The ray is an actual subset of the real carrier. -/
noncomputable def realLowerRay (r : V) : V := sep realSet (fun x => RealLT x r)

/-- **Source:** Jech, Chapter 4, the bounded interval-code carrier,
p. 42. **Definition:** A cover code is an ordered pair of real endpoints
whose first endpoint is at most its second.
**Rationale:** Every assigned length is nonnegative, including zero.
**Formalization:** The code carrier is a separated subset of the actual real square. -/
noncomputable def lebesgueIntervalCodes : V :=
  sep (prod realSet realSet) (fun p => pairFirst p ⊆ˢ pairSecond p)

/-- **Source:** Jech, Chapter 4, code validity for real intervals,
p. 42. **Statement:** A pair of ordered real endpoints is a valid
Lebesgue cover code.
**Proof:** Cartesian membership and the pair decoder equations give the predicate.
**Formalization:** Endpoints themselves, rather than alternative real representations,
are the actual pair coordinates. -/
theorem lebesgueIntervalCode_mem {a b : V} (ha : a ∈ˢ (realSet : V))
    (hb : b ∈ˢ (realSet : V)) (hab : a ⊆ˢ b) : kpair a b ∈ˢ (lebesgueIntervalCodes : V) := by
  apply mem_sep.mpr
  refine ⟨kpair_mem_prod.mpr ⟨ha, hb⟩, ?_⟩
  simpa only [pairFirst_kpair, pairSecond_kpair] using hab

/-- **Source:** Jech, Chapter 4, decoding interval covers, p. 42.
**Statement:** Every interval code has real endpoints in increasing
weak order and reconstructs as their pair.
**Proof:** Decode the separated Cartesian carrier.
**Formalization:** Records the carrier and reconstruction facts used by all later evaluations. -/
theorem lebesgueIntervalCode_spec {p : V} (hp : p ∈ˢ (lebesgueIntervalCodes : V)) :
    pairFirst p ∈ˢ (realSet : V) ∧ pairSecond p ∈ˢ (realSet : V) ∧
      pairFirst p ⊆ˢ pairSecond p ∧ p = kpair (pairFirst p) (pairSecond p) := by
  obtain ⟨hp, hord⟩ := mem_sep.mp hp
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hp
  simpa only [pairFirst_kpair, pairSecond_kpair] using
    (show a ∈ˢ (realSet : V) ∧ b ∈ˢ (realSet : V) ∧ a ⊆ˢ b ∧ kpair a b = kpair a b from
      ⟨ha, hb, by simpa only [pairFirst_kpair, pairSecond_kpair] using hord, rfl⟩)

/-- **Source:** Jech, Chapter 4, set-valued interval interpretation,
p. 42. **Definition:** The interpretation graph assigns to each
endpoint code its actual half-open real interval.
**Rationale:** Connects the code carrier with the generic cover construction.
**Formalization:** This is an internal graph into the real power set. -/
noncomputable def lebesgueCoverSets : V :=
  graph lebesgueIntervalCodes (fun p => halfOpenRealInterval (pairFirst p) (pairSecond p))

/-- **Source:** Jech, Chapter 4, assigned interval costs, p. 42.
**Definition:** The cost graph assigns the difference of the right
and left endpoints to each ordered interval code.
**Rationale:** This is the intended interval length before outer-measure calibration.
**Formalization:** The endpoint-order predicate proves nonnegativity. -/
noncomputable def lebesgueCoverCosts : V :=
  graph lebesgueIntervalCodes (fun p => realSub (pairSecond p) (pairFirst p))

/-- **Source:** Jech, Chapter 4, actual coded subsets for interval
covers, p. 42. **Statement:** The interpretation graph is a function
from interval codes to subsets of the real carrier.
**Proof:** Every half-open interval is separated from the real carrier.
**Formalization:** Establishes the generic cover interpretation interface. -/
theorem lebesgueCoverSets_function :
    IsFunctionFrom (lebesgueCoverSets : V) lebesgueIntervalCodes (power realSet) :=
  graph_isFunctionFrom (fun _ _ => mem_power.mpr sep_subset)

/-- **Source:** Jech, Chapter 4, actual interval cost function,
p. 42. **Statement:** The interval-cost graph maps every valid code
to an extended nonnegative value, in fact a finite real.
**Proof:** Real subtraction is finite, and the endpoint order makes it nonnegative.
**Formalization:** Assigned lengths use the existing cut subtraction operation. -/
theorem lebesgueCoverCosts_function :
    IsFunctionFrom (lebesgueCoverCosts : V) lebesgueIntervalCodes ennrealSet := by
  apply graph_isFunctionFrom
  intro p hp
  have hs := lebesgueIntervalCode_spec hp
  exact mem_ennrealSet.mpr (Or.inl ⟨realSub_mem_realSet hs.2.1 hs.1,
    (realSub_nonneg_iff hs.2.1 hs.1).mpr hs.2.2.1⟩)

/-- **Source:** Jech, Chapter 4, evaluation of interval generators,
p. 42. **Statement:** An ordered endpoint code interprets as its
literal half-open interval.
**Proof:** Evaluate the graph and its two pair decoders.
**Formalization:** Supplies exact generator identities for splitting proofs. -/
theorem lebesgueCoverSets_value {a b : V} (ha : a ∈ˢ (realSet : V))
    (hb : b ∈ˢ (realSet : V)) (hab : a ⊆ˢ b) :
    value (lebesgueCoverSets : V) (kpair a b) = halfOpenRealInterval a b := by
  change value (graph lebesgueIntervalCodes _) (kpair a b) = _
  rw [value_graph_on _ _ (lebesgueIntervalCode_mem ha hb hab), pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, evaluation of interval lengths,
p. 42. **Statement:** The assigned cost of an ordered endpoint pair
is exactly its right endpoint minus its left endpoint.
**Proof:** Evaluate the cost graph and pair decoders.
**Formalization:** This is a cost identity; equality with outer measure is proved later. -/
theorem lebesgueCoverCosts_value {a b : V} (ha : a ∈ˢ (realSet : V))
    (hb : b ∈ˢ (realSet : V)) (hab : a ⊆ˢ b) :
    value (lebesgueCoverCosts : V) (kpair a b) = realSub b a := by
  change value (graph lebesgueIntervalCodes _) (kpair a b) = _
  rw [value_graph_on _ _ (lebesgueIntervalCode_mem ha hb hab), pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, zero-cost interval padding,
p. 42. **Statement:** The zero-zero endpoint pair is a valid code with
empty interpretation and zero assigned cost.
**Proof:** The equal-endpoint interval is empty and subtraction cancels.
**Formalization:** Supplies an explicit code rather than assuming an available padding element. -/
theorem lebesgue_zero_code :
    kpair (realZero : V) realZero ∈ˢ lebesgueIntervalCodes ∧
      value lebesgueCoverSets (kpair (realZero : V) realZero) = empty ∧
      value lebesgueCoverCosts (kpair (realZero : V) realZero) = realZero := by
  have hz := (real_zero_one_mem (V := V)).1
  refine ⟨lebesgueIntervalCode_mem hz hz (Subset.refl _), ?_, ?_⟩
  · rw [lebesgueCoverSets_value hz hz (Subset.refl _), halfOpenRealInterval_self]
  · rw [lebesgueCoverCosts_value hz hz (Subset.refl _)]
    exact realAdd_neg_cancel hz

/-- **Source:** Jech, Chapter 4, constructed Lebesgue outer measure,
p. 42. **Definition:** Apply the countable-cover infimum construction
to the actual half-open interval interpretation and length-cost graphs.
**Rationale:** Defines all real-subset outer values before measurable restriction.
**Formalization:** The result is an actual graph on the real power set. -/
noncomputable def lebesgueOuterMeasure : V :=
  coverOuterMeasure lebesgueCoverSets lebesgueCoverCosts lebesgueIntervalCodes realSet

/-- **Source:** Jech, Chapter 4, existence of Lebesgue outer measure,
p. 42. **Statement:** Under explicit countable choice, the constructed
real-line outer-measure graph satisfies all outer-measure laws.
**Proof:** Apply the proved cover construction to valid interval graphs
and the explicit zero-cost interval code.
**Formalization:** Countable subadditivity is inherited from the established
near-optimal-cover selection and flattening proof.
**Axiom note:** CountableChoice is supplied as an explicit premise. -/
theorem lebesgueOuter_isOuterMeasure (hCC : CountableChoice V) :
    IsOuterMeasure (lebesgueOuterMeasure : V) realSet :=
  coverOuterMeasure_isOuterMeasure lebesgueCoverSets_function lebesgueCoverCosts_function
    hCC lebesgue_zero_code.1 lebesgue_zero_code.2.2

/-- **Source:** Jech, Chapter 4, interval upper bounds in Lebesgue
measure, p. 42. **Statement:** The constructed outer value of an ordered
half-open interval is at most its ordinary length.
**Proof:** Use that interval as the one nonzero-cost generator of a
padded internal cover.
**Formalization:** This proved bound uses no Choice premise; the reverse
inequality requires the subsequent compact-cover argument. -/
theorem lebesgueOuter_interval_le {a b : V} (ha : a ∈ˢ (realSet : V))
    (hb : b ∈ˢ (realSet : V)) (hab : a ⊆ˢ b) :
    value (lebesgueOuterMeasure : V) (halfOpenRealInterval a b) ⊆ˢ realSub b a := by
  have h := coverOuterValue_le_generator (U := (lebesgueCoverSets : V)) lebesgueCoverCosts_function
    (lebesgueIntervalCode_mem ha hb hab) lebesgue_zero_code.1 lebesgue_zero_code.2.2
  rw [lebesgueCoverSets_value ha hb hab, lebesgueCoverCosts_value ha hb hab] at h
  have hv : value (lebesgueOuterMeasure : V) (halfOpenRealInterval a b) =
      coverOuterValue lebesgueCoverSets lebesgueCoverCosts lebesgueIntervalCodes (halfOpenRealInterval a b) :=
    value_graph_on _ _ (mem_power.mpr sep_subset)
  rw [hv]
  exact h

/-!
## Cutting generators at a threshold

If the threshold is at or below the left endpoint, the inside part
is empty. If it is at or above the right endpoint, the outside part
is empty. Otherwise the threshold is the new common endpoint of the
two adjacent pieces. All cases are part of the checked split theorem,
including degenerate intervals and thresholds equal to an endpoint.

<details class="proof" markdown="1">
<summary>Proof that lower rays are measurable</summary>

For each generator, clamp the threshold to its two endpoints. The
intersection with the lower ray is the half-open interval from the
left endpoint to the clamped point, and the difference is the interval
from the clamped point to the right endpoint. Their outer values are
bounded by their assigned lengths using the single-generator cover.
The lengths add to the original cost by the telescoping subtraction
identity. The proved generator-splitting criterion now gives the
Carathéodory test for every carrier subset, not only intervals.

</details>
-/

/-- **Source:** Jech, Chapter 4, splitting Lebesgue interval covers,
p. 42. **Statement:** Cutting an ordered half-open interval by an open
lower ray gives two adjacent ordered half-open intervals, with a real
common endpoint between the original endpoints.
**Proof:** Use the left endpoint, right endpoint, or threshold according
to whether the threshold is below, above, or between the endpoints.
**Formalization:** All boundary and zero-length cases are included. -/
theorem halfOpenRealInterval_split {a b r : V} (ha : a ∈ˢ (realSet : V))
    (hb : b ∈ˢ (realSet : V)) (hr : r ∈ˢ (realSet : V)) (hab : a ⊆ˢ b) :
    ∃ s, s ∈ˢ (realSet : V) ∧ a ⊆ˢ s ∧ s ⊆ˢ b ∧
      inter (halfOpenRealInterval a b) (realLowerRay r) = halfOpenRealInterval a s ∧
      diff (halfOpenRealInterval a b) (realLowerRay r) = halfOpenRealInterval s b := by
  classical
  by_cases hra : r ⊆ˢ a
  · have hno : ∀ x, x ∈ˢ halfOpenRealInterval a b → ¬ x ∈ˢ realLowerRay r := by
      intro x hx hxray
      have hI := mem_halfOpenRealInterval.mp hx
      have hlt := (mem_sep.mp hxray).2
      exact hlt.2 (Subset.antisymm hlt.1 (Subset.trans hra hI.2.1))
    refine ⟨a, ha, Subset.refl _, hab, ?_, ?_⟩
    · rw [halfOpenRealInterval_self]
      exact eq_empty (fun x hx => hno x (mem_inter.mp hx).1 (mem_inter.mp hx).2)
    · apply ext
      intro x
      constructor
      · intro hx
        exact (mem_diff.mp hx).1
      · intro hx
        exact mem_diff.mpr ⟨hx, hno x hx⟩
  by_cases hbr : b ⊆ˢ r
  · have hsub : halfOpenRealInterval a b ⊆ˢ realLowerRay r := by
      intro x hx
      have hI := mem_halfOpenRealInterval.mp hx
      exact mem_sep.mpr ⟨hI.1, RealLT.of_lt_of_subset hI.2.2 hbr⟩
    refine ⟨b, hb, hab, Subset.refl _, ?_, ?_⟩
    · apply ext
      intro x
      constructor
      · intro hx
        exact (mem_inter.mp hx).1
      · intro hx
        exact mem_inter.mpr ⟨hx, hsub x hx⟩
    · rw [halfOpenRealInterval_self]
      exact eq_empty (fun x hx => (mem_diff.mp hx).2 (hsub x (mem_diff.mp hx).1))
  have har := (real_subset_total ha hr).resolve_right hra
  have hrb := (real_subset_total hr hb).resolve_right hbr
  refine ⟨r, hr, har, hrb, ?_, ?_⟩
  · apply ext
    intro x
    constructor
    · intro hx
      have hi := mem_halfOpenRealInterval.mp (mem_inter.mp hx).1
      exact mem_halfOpenRealInterval.mpr ⟨hi.1, hi.2.1, (mem_sep.mp (mem_inter.mp hx).2).2⟩
    · intro hx
      have hi := mem_halfOpenRealInterval.mp hx
      exact mem_inter.mpr ⟨mem_halfOpenRealInterval.mpr
        ⟨hi.1, hi.2.1, RealLT.of_lt_of_subset hi.2.2 hrb⟩, mem_sep.mpr ⟨hi.1, hi.2.2⟩⟩
  · apply ext
    intro x
    constructor
    · intro hx
      have hi := mem_halfOpenRealInterval.mp (mem_diff.mp hx).1
      have hnot : ¬ RealLT x r := fun hlt => (mem_diff.mp hx).2 (mem_sep.mpr ⟨hi.1, hlt⟩)
      exact mem_halfOpenRealInterval.mpr ⟨hi.1, (real_not_lt_iff_subset hi.1 hr).mp hnot, hi.2.2⟩
    · intro hx
      have hi := mem_halfOpenRealInterval.mp hx
      refine mem_diff.mpr ⟨mem_halfOpenRealInterval.mpr ⟨hi.1, Subset.trans har hi.2.1, hi.2.2⟩, ?_⟩
      intro hray
      exact (real_not_lt_iff_subset hi.1 hr).mpr hi.2.1 (mem_sep.mp hray).2

/-- **Source:** Jech, Chapter 4, measurability of real rays in the
Lebesgue construction, p. 42. **Statement:** Every open lower real ray
is measurable for the actually constructed Lebesgue outer measure.
**Proof:** Split each half-open generator into adjacent intervals,
bound their outer values by lengths, telescope the lengths, and
apply the proved generator-splitting criterion.
**Formalization:** This proves the full test-set condition, not just
closure inside a proposed measurable family.
**Axiom note:** The explicit CountableChoice premise supplies the outer-measure law. -/
theorem lebesgue_lowerRay_measurable (hCC : CountableChoice V) {r : V}
    (hr : r ∈ˢ (realSet : V)) :
    IsCaratheodoryMeasurable (lebesgueOuterMeasure : V) realSet (realLowerRay r) := by
  have hm := lebesgueOuter_isOuterMeasure hCC
  apply cover_measurable_of_generator_split (A := realLowerRay r) lebesgueCoverSets_function lebesgueCoverCosts_function
    hm sep_subset
  intro z hz
  have hs := lebesgueIntervalCode_spec hz
  have hvU : value (lebesgueCoverSets : V) z = halfOpenRealInterval (pairFirst z) (pairSecond z) :=
    value_graph_on _ _ hz
  have hvC : value (lebesgueCoverCosts : V) z = realSub (pairSecond z) (pairFirst z) :=
    value_graph_on _ _ hz
  obtain ⟨s, hsR, has, hsb, hleft, hright⟩ :=
    halfOpenRealInterval_split hs.1 hs.2.1 hr hs.2.2.1
  rw [hvU, hvC, hleft, hright]
  have h := ennAdd_mono (lebesgueOuter_interval_le hs.1 hsR has)
    (lebesgueOuter_interval_le hsR hs.2.1 hsb)
  have he : ennAdd (realSub s (pairFirst z)) (realSub (pairSecond z) s) =
      realSub (pairSecond z) (pairFirst z) := by
    change realAdd (realSub s (pairFirst z)) (realSub (pairSecond z) s) = _
    rw [realAdd_comm, realSub_chain hs.2.1 hsR hs.1]
  rw [he] at h
  exact h

/-!
## From rays to all Borel sets

A half-open interval is the difference of two lower rays, so it is
measurable. An open upper ray is the union of the complements of
lower rays whose endpoints decrease to its endpoint along the
positive dyadic scale. This is an explicit countable sequence, and
the shrinking-scale theorem proves its union is exactly the upper
ray. Intersecting an upper and a lower ray now gives every bounded
open interval.

The rational endpoint intervals form an at most countable basis for
the already constructed real topology. Every open set is the union
of the basis members contained in it, and hence is measurable.
Borel minimality then puts the whole Borel sigma-algebra inside the
actual Carathéodory family of this interval outer measure.
-/

/-- **Source:** Jech, Chapter 4, half-open measurable intervals,
p. 42. **Statement:** Every half-open real interval is measurable for
the constructed Lebesgue outer measure.
**Proof:** It is the difference of the lower ray at its right endpoint
and the lower ray at its left endpoint.
**Formalization:** Equal and reversed endpoints are allowed and yield
the same exact difference identity.
**Axiom note:** The explicit CountableChoice premise supplies the outer measure. -/
theorem lebesgue_halfOpen_measurable (hCC : CountableChoice V) {a b : V}
    (ha : a ∈ˢ (realSet : V)) (hb : b ∈ˢ (realSet : V)) :
    IsCaratheodoryMeasurable (lebesgueOuterMeasure : V) realSet (halfOpenRealInterval a b) := by
  have hm := lebesgueOuter_isOuterMeasure hCC
  have hM := caratheodory_algebra hm
  have h := hM.diff_mem (mem_caratheodorySets.mpr (lebesgue_lowerRay_measurable hCC hb))
    (mem_caratheodorySets.mpr (lebesgue_lowerRay_measurable hCC ha))
  have he : diff (realLowerRay b) (realLowerRay a) = halfOpenRealInterval a b := by
    apply ext
    intro x
    constructor
    · intro hx
      have hl := mem_sep.mp (mem_diff.mp hx).1
      have hn : ¬ RealLT x a := fun hlt => (mem_diff.mp hx).2 (mem_sep.mpr ⟨hl.1, hlt⟩)
      exact mem_halfOpenRealInterval.mpr ⟨hl.1, (real_not_lt_iff_subset hl.1 ha).mp hn, hl.2⟩
    · intro hx
      have hi := mem_halfOpenRealInterval.mp hx
      refine mem_diff.mpr ⟨mem_sep.mpr ⟨hi.1, hi.2.2⟩, ?_⟩
      intro hl
      exact (real_not_lt_iff_subset hi.1 ha).mpr hi.2.1 (mem_sep.mp hl).2
  rw [he] at h
  exact mem_caratheodorySets.mp h

/-- **Source:** Jech, Chapter 4, open rays in the real Borel
construction, pp. 40–42. **Definition:** The upper ray at r consists
of real points strictly above r.
**Rationale:** Together with lower rays it generates all bounded open intervals.
**Formalization:** The ray is an actual separated real subset. -/
noncomputable def realUpperRay (r : V) : V := sep realSet (fun x => RealLT r x)

/-- **Source:** Jech, Chapter 4, countable measurable approximation
to open rays, p. 42. **Statement:** Every open upper real ray is
measurable for the constructed Lebesgue outer measure.
**Proof:** It is the union, over positive shrinking dyadic radii,
of the complements of lower rays at r plus that radius.
**Formalization:** The approximating family is an explicit omega graph;
dyadic coinitiality proves its exact union.
**Axiom note:** No countable selection is used beyond the explicit
CountableChoice argument inherited by the outer measure. -/
theorem lebesgue_upperRay_measurable (hCC : CountableChoice V) {r : V}
    (hr : r ∈ˢ (realSet : V)) :
    IsCaratheodoryMeasurable (lebesgueOuterMeasure : V) realSet (realUpperRay r) := by
  have hm := lebesgueOuter_isOuterMeasure hCC
  have hM := caratheodory_sigmaAlgebra hm
  let F : V := graph omega (fun n => diff realSet (realLowerRay (realAdd r (dyadicRadius n))))
  have hF : IsFunctionFrom F omega (caratheodorySets (lebesgueOuterMeasure : V) realSet) := by
    apply graph_isFunctionFrom
    intro n _
    exact mem_caratheodorySets.mpr
      (lebesgue_lowerRay_measurable hCC (realAdd_mem_realSet hr (dyadicRadius_mem n))).complement
  have he : sUnion (ran F) = realUpperRay r := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
      obtain ⟨n, hp⟩ := mem_ran.mp hA
      have hn : n ∈ˢ (omega : V) := hF.2.1 ▸ mem_dom.mpr ⟨A, hp⟩
      have hv : value F n = diff realSet (realLowerRay (realAdd r (dyadicRadius n))) := value_graph_on _ _ hn
      have hval : value F n = A := value_eq_of_pair hF.1 hp
      have hxD : x ∈ˢ diff realSet (realLowerRay (realAdd r (dyadicRadius n))) := (hval.symm.trans hv) ▸ hxA
      have hx' := mem_diff.mp hxD
      have hnot : ¬ RealLT x (realAdd r (dyadicRadius n)) :=
        fun hlt => hx'.2 (mem_sep.mpr ⟨hx'.1, hlt⟩)
      have hle := (real_not_lt_iff_subset hx'.1 (realAdd_mem_realSet hr (dyadicRadius_mem n))).mp hnot
      have hpos := realAdd_lt_add_left (real_zero_one_mem (V := V)).1 (dyadicRadius_mem n) hr (dyadicRadius_pos n)
      rw [realAdd_zero hr] at hpos
      exact mem_sep.mpr ⟨hx'.1, RealLT.of_lt_of_subset hpos hle⟩
    · intro hx
      have hx' := mem_sep.mp hx
      have hgap := (realSub_pos_iff hx'.1 hr).mpr hx'.2
      obtain ⟨n, hn, hsmall⟩ := dyadicRadius_small (realSub_mem_realSet hx'.1 hr) hgap
      have hlt := realAdd_lt_add_left (dyadicRadius_mem n) (realSub_mem_realSet hx'.1 hr) hr hsmall
      rw [realAdd_comm r (realSub x r), realSub_add_cancel hx'.1 hr] at hlt
      have hv : value F n = diff realSet (realLowerRay (realAdd r (dyadicRadius n))) := value_graph_on _ _ hn
      refine mem_sUnion.mpr ⟨value F n, value_mem_ran hF.1 (hF.2.1.symm ▸ hn), ?_⟩
      rw [hv]
      apply mem_diff.mpr
      refine ⟨hx'.1, ?_⟩
      intro hlow
      exact (real_not_lt_iff_subset hx'.1 (realAdd_mem_realSet hr (dyadicRadius_mem n))).mpr
        hlt.1 (mem_sep.mp hlow).2
  have h := hM.countable_union_mem F hF
  rw [he] at h
  exact mem_caratheodorySets.mp h

/-- **Source:** Jech, Chapter 4, open intervals are Lebesgue
measurable, p. 42. **Statement:** Every bounded open real interval is
measurable for the actually constructed interval outer measure.
**Proof:** Intersect the measurable upper and lower rays at its endpoints.
**Formalization:** Uses the existing real interval and topology definitions.
**Axiom note:** CountableChoice remains an explicit construction premise. -/
theorem lebesgue_openInterval_measurable (hCC : CountableChoice V) {a b : V}
    (ha : a ∈ˢ (realSet : V)) (hb : b ∈ˢ (realSet : V)) :
    IsCaratheodoryMeasurable (lebesgueOuterMeasure : V) realSet
      (orderInterval RealLT realSet a b) := by
  have hM := caratheodory_algebra (lebesgueOuter_isOuterMeasure hCC)
  have h := hM.inter_mem (mem_caratheodorySets.mpr (lebesgue_upperRay_measurable hCC ha))
    (mem_caratheodorySets.mpr (lebesgue_lowerRay_measurable hCC hb))
  have he : inter (realUpperRay a) (realLowerRay b) = orderInterval RealLT realSet a b := by
    apply ext
    intro x
    simp only [mem_inter, realUpperRay, realLowerRay, mem_sep, mem_orderInterval]
    grind
  rw [he] at h
  exact mem_caratheodorySets.mp h

/-- **Source:** Jech, Chapter 4, open sets are Lebesgue measurable,
p. 42. **Statement:** Every open set of the actual real topology is
measurable for the constructed interval outer measure.
**Proof:** Its at most countable rational interval basis is measurable;
apply the proved countable-basis sigma-algebra criterion.
**Formalization:** The union is over an actual separated subfamily of
the internal rational interval basis.
**Axiom note:** CountableChoice is the explicit measure-construction premise. -/
theorem lebesgue_open_measurable (hCC : CountableChoice V) {U : V}
    (hU : U ∈ˢ (realTopology : V)) :
    IsCaratheodoryMeasurable (lebesgueOuterMeasure : V) realSet U := by
  have hM := caratheodory_sigmaAlgebra (lebesgueOuter_isOuterMeasure hCC)
  have hB : intervalBasis RealLT (realSet : V) rationalRealImage ⊆ˢ
      caratheodorySets (lebesgueOuterMeasure : V) realSet := by
    intro I hI
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_intervalBasis.mp hI
    exact mem_caratheodorySets.mpr (lebesgue_openInterval_measurable hCC
      (rationalRealImage_dense.1 a ha) (rationalRealImage_dense.1 b hb))
  exact mem_caratheodorySets.mp
    (hM.contains_opens_of_countable_basis rational_intervals_basis
      (intervalBasis_atMostCountable RealLT realSet (Or.inr rationalRealImage_countable)) hB U hU)

/-- **Source:** Jech, Chapter 4, Borel sets are Lebesgue measurable,
p. 42. **Statement:** Every Borel subset of the actual real line lies
in the actual Carathéodory family of the constructed interval outer measure.
**Proof:** All open sets have just been proved measurable; apply Borel
minimality to the constructed sigma-algebra.
**Formalization:** This is a concrete containment theorem for defined
internal sets, not an assumed generic measurable-family bridge.
**Axiom note:** The only additional mathematical principle is the explicit
CountableChoice argument used in outer-measure construction. -/
theorem lebesgue_borel_inclusion (hCC : CountableChoice V) :
    borelSets (realTopology : V) realSet ⊆ˢ caratheodorySets (lebesgueOuterMeasure : V) realSet :=
  borel_subset_caratheodory (lebesgueOuter_isOuterMeasure hCC)
    (fun _ hU => lebesgue_open_measurable hCC hU)

end Jech.Chapter04
