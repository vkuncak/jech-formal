import Jech.Chapter11.PlaneOuterMeasure
import Jech.Chapter11.MeasurableEnvelopes

/-!
# Measurable rectangles and plane envelopes

A cut of a rectangle along either coordinate splits one side into two
adjacent half-open intervals. Their lengths add to the original side
length, so the two assigned areas add to the original area. The
one-generator outer bound for each piece supplies the Carathéodory
test for the coordinate ray. Intersections and differences of
coordinate rays then make the rectangle generators measurable.

The plane is covered by the countably many bounded rectangles with
rational endpoints. Their assigned areas are finite, so their outer
values are finite. The general envelope construction now applies to
the rectangle outer measure.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

private theorem mem_rectangle {p A B : V} :
    p ∈ˢ prod A B ↔ pairFirst p ∈ˢ A ∧ pairSecond p ∈ˢ B ∧
      p = kpair (pairFirst p) (pairSecond p) := by
  refine ⟨prod_coordinates, ?_⟩
  rintro ⟨ha, hb, he⟩
  exact he.symm ▸ kpair_mem_prod.mpr ⟨ha, hb⟩

private theorem rectangle_inter (A B C D : V) :
    inter (prod A B) (prod C D) = prod (inter A C) (inter B D) := by
  apply ext
  intro p
  simp only [mem_rectangle, mem_inter]
  grind

private theorem rectangle_diff_left {A B C D : V} (hB : B ⊆ˢ D) :
    diff (prod A B) (prod C D) = prod (diff A C) B := by
  apply ext
  intro p
  simp only [mem_diff, mem_rectangle]
  have hb : pairSecond p ∈ˢ B → pairSecond p ∈ˢ D := hB _
  grind

private theorem rectangle_diff_right {A B C D : V} (hA : A ⊆ˢ C) :
    diff (prod A B) (prod C D) = prod A (diff B D) := by
  apply ext
  intro p
  simp only [mem_diff, mem_rectangle]
  have ha : pairFirst p ∈ˢ A → pairFirst p ∈ˢ C := hA _
  grind

private theorem inter_of_subset {A B : V} (h : A ⊆ˢ B) : inter A B = A :=
  Subset.antisymm (inter_subset_left _ _) (fun x hx => mem_inter.mpr ⟨hx, h x hx⟩)

private theorem rectangle_bound {k l : V} (hk : k ∈ˢ lebesgueIntervalCodes)
    (hl : l ∈ˢ lebesgueIntervalCodes) :
    value planeOuterMeasure (prod (value lebesgueCoverSets k) (value lebesgueCoverSets l)) ⊆ˢ
      realMul (value lebesgueCoverCosts k) (value lebesgueCoverCosts l) := by
  have hp : kpair k l ∈ˢ (planeRectangleCodes : V) := kpair_mem_prod.mpr ⟨hk, hl⟩
  have h := planeOuter_le_rectangle hp
  rwa [planeCoverSets_value hp, planeCoverCosts_value hp, pairFirst_kpair, pairSecond_kpair] at h

/-- **Source:** Jech, Chapter 11, splitting rectangles in (11.15), p.147.
**Statement:** An interval code splits into two interval codes along a lower real ray, with lengths adding to the original length.
**Proof:** Clamp the ray endpoint inside the interval and use additivity of the adjacent side lengths.
**Formalization:** Both pieces are actual interval codes, including empty pieces. -/
theorem interval_code_split {k r : V} (hk : k ∈ˢ lebesgueIntervalCodes)
    (hr : r ∈ˢ (realSet : V)) :
    ∃ l u, l ∈ˢ lebesgueIntervalCodes ∧ u ∈ˢ lebesgueIntervalCodes ∧
      inter (value lebesgueCoverSets k) (realLowerRay r) = value lebesgueCoverSets l ∧
      diff (value lebesgueCoverSets k) (realLowerRay r) = value lebesgueCoverSets u ∧
      realAdd (value lebesgueCoverCosts l) (value lebesgueCoverCosts u) = value lebesgueCoverCosts k := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp (mem_sep.mp hk).1
  have hab : a ⊆ˢ b := by
    have h := (lebesgueIntervalCode_spec hk).2.2.1
    rwa [pairFirst_kpair, pairSecond_kpair] at h
  obtain ⟨s, hs, has, hsb, hleft, hright⟩ := halfOpenRealInterval_split ha hb hr hab
  refine ⟨kpair a s, kpair s b, lebesgueIntervalCode_mem ha hs has, lebesgueIntervalCode_mem hs hb hsb, ?_, ?_, ?_⟩
  · rw [lebesgueCoverSets_value ha hb hab, lebesgueCoverSets_value ha hs has, hleft]
  · rw [lebesgueCoverSets_value ha hb hab, lebesgueCoverSets_value hs hb hsb, hright]
  · rw [lebesgueCoverCosts_value ha hs has, lebesgueCoverCosts_value hs hb hsb,
      lebesgueCoverCosts_value ha hb hab, realAdd_comm, realSub_chain hb hs ha]

/-- **Source:** Jech, Chapter 11, measurable Euclidean intervals in (11.15), p.147.
**Statement:** The product of an open lower real ray with the real line is measurable for the plane rectangle outer measure.
**Proof:** Cut the first side of each cover rectangle at the ray endpoint. The area upper bounds on the two pieces
add to the original area by distributivity and the exact split of the side length.
**Formalization:** The generator splitting criterion proves the Carathéodory condition for all plane subsets. -/
theorem plane_leftRay_measurable (hCC : CountableChoice V) {r : V}
    (hr : r ∈ˢ (realSet : V)) :
    IsCaratheodoryMeasurable planeOuterMeasure (prod realSet realSet) (prod (realLowerRay r) realSet) := by
  apply cover_measurable_of_generator_split planeCoverSets_function planeCoverCosts_function
    (planeOuter_isOuterMeasure hCC) (product_subset sep_subset (Subset.refl _))
  intro p hp
  obtain ⟨hk, hl, _⟩ := prod_coordinates hp
  let k := pairFirst p
  let l := pairSecond p
  change k ∈ˢ lebesgueIntervalCodes at hk
  change l ∈ˢ lebesgueIntervalCodes at hl
  obtain ⟨u, v, hu, hv, hint, hdiff, hcost⟩ := interval_code_split hk hr
  have hL : value lebesgueCoverSets l ⊆ˢ (realSet : V) :=
    mem_power.mp (function_value_mem lebesgueCoverSets_function hl)
  rw [planeCoverSets_value hp, planeCoverCosts_value hp]
  change ennAdd (value planeOuterMeasure (inter (prod (value lebesgueCoverSets k) (value lebesgueCoverSets l))
      (prod (realLowerRay r) realSet)))
    (value planeOuterMeasure (diff (prod (value lebesgueCoverSets k) (value lebesgueCoverSets l))
      (prod (realLowerRay r) realSet))) ⊆ˢ realMul (value lebesgueCoverCosts k) (value lebesgueCoverCosts l)
  rw [rectangle_inter, inter_of_subset hL, rectangle_diff_left hL, hint, hdiff]
  have h := ennAdd_mono (rectangle_bound hu hl) (rectangle_bound hv hl)
  have he : ennAdd (realMul (value lebesgueCoverCosts u) (value lebesgueCoverCosts l))
      (realMul (value lebesgueCoverCosts v) (value lebesgueCoverCosts l)) =
        realMul (value lebesgueCoverCosts k) (value lebesgueCoverCosts l) := by
    change realAdd _ _ = _
    rw [← realMul_add_left (intervalCost_real hu) (intervalCost_real hv) (intervalCost_real hl), hcost]
  rwa [he] at h

/-- **Source:** Jech, Chapter 11, measurable Euclidean intervals in (11.15), p.147.
**Statement:** The product of the real line with an open lower real ray is measurable for the plane rectangle outer measure.
**Proof:** Cut the second side of each rectangle and apply the same two-area estimate in the second factor.
**Formalization:** The criterion is applied to the actual countable rectangle-cover outer measure. -/
theorem plane_rightRay_measurable (hCC : CountableChoice V) {r : V}
    (hr : r ∈ˢ (realSet : V)) :
    IsCaratheodoryMeasurable planeOuterMeasure (prod realSet realSet) (prod realSet (realLowerRay r)) := by
  apply cover_measurable_of_generator_split planeCoverSets_function planeCoverCosts_function
    (planeOuter_isOuterMeasure hCC) (product_subset (Subset.refl _) sep_subset)
  intro p hp
  obtain ⟨hk, hl, _⟩ := prod_coordinates hp
  let k := pairFirst p
  let l := pairSecond p
  change k ∈ˢ lebesgueIntervalCodes at hk
  change l ∈ˢ lebesgueIntervalCodes at hl
  obtain ⟨u, v, hu, hv, hint, hdiff, hcost⟩ := interval_code_split hl hr
  have hK : value lebesgueCoverSets k ⊆ˢ (realSet : V) :=
    mem_power.mp (function_value_mem lebesgueCoverSets_function hk)
  rw [planeCoverSets_value hp, planeCoverCosts_value hp]
  change ennAdd (value planeOuterMeasure (inter (prod (value lebesgueCoverSets k) (value lebesgueCoverSets l))
      (prod realSet (realLowerRay r))))
    (value planeOuterMeasure (diff (prod (value lebesgueCoverSets k) (value lebesgueCoverSets l))
      (prod realSet (realLowerRay r)))) ⊆ˢ realMul (value lebesgueCoverCosts k) (value lebesgueCoverCosts l)
  rw [rectangle_inter, inter_of_subset hK, rectangle_diff_right hK, hint, hdiff]
  have h := ennAdd_mono (rectangle_bound hk hu) (rectangle_bound hk hv)
  have he : ennAdd (realMul (value lebesgueCoverCosts k) (value lebesgueCoverCosts u))
      (realMul (value lebesgueCoverCosts k) (value lebesgueCoverCosts v)) =
        realMul (value lebesgueCoverCosts k) (value lebesgueCoverCosts l) := by
    change realAdd _ _ = _
    rw [← realMul_add (intervalCost_real hk) (intervalCost_real hu) (intervalCost_real hv), hcost]
  rwa [he] at h

private theorem ray_diff {a b : V} (ha : a ∈ˢ (realSet : V)) :
    diff (realLowerRay b) (realLowerRay a) = halfOpenRealInterval a b := by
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

/-- **Source:** Jech, Chapter 11, measurable Euclidean intervals in (11.15), p.147.
**Statement:** Every rectangle cover generator is measurable for the plane rectangle outer measure.
**Proof:** A half-open coordinate strip is a difference of measurable lower-ray strips.
Intersect the two coordinate strips to recover the rectangle.
**Formalization:** The resulting generator is a member of the actual Carathéodory measurable family. -/
theorem plane_rectangle_measurable (hCC : CountableChoice V) {p : V} (hp : p ∈ˢ planeRectangleCodes) :
    IsCaratheodoryMeasurable planeOuterMeasure (prod realSet realSet) (value planeCoverSets p) := by
  have hM := caratheodory_algebra (planeOuter_isOuterMeasure (V := V) hCC)
  obtain ⟨hk, hl, _⟩ := prod_coordinates hp
  obtain ⟨ha, hb, _, _⟩ := lebesgueIntervalCode_spec hk
  obtain ⟨hc, hd, _, _⟩ := lebesgueIntervalCode_spec hl
  have hleft := hM.diff_mem (mem_caratheodorySets.mpr (plane_leftRay_measurable hCC hb))
    (mem_caratheodorySets.mpr (plane_leftRay_measurable hCC ha))
  have hright := hM.diff_mem (mem_caratheodorySets.mpr (plane_rightRay_measurable hCC hd))
    (mem_caratheodorySets.mpr (plane_rightRay_measurable hCC hc))
  rw [rectangle_diff_left (Subset.refl _), ray_diff ha] at hleft
  rw [rectangle_diff_right (Subset.refl _), ray_diff hc] at hright
  have h := hM.inter_mem hleft hright
  rw [rectangle_inter, inter_of_subset (show halfOpenRealInterval (pairFirst (pairFirst p))
      (pairSecond (pairFirst p)) ⊆ˢ realSet from sep_subset),
    inter_comm realSet, inter_of_subset (show halfOpenRealInterval (pairFirst (pairSecond p))
      (pairSecond (pairSecond p)) ⊆ˢ realSet from sep_subset)] at h
  rw [planeCoverSets_value hp, show value lebesgueCoverSets (pairFirst p) =
    halfOpenRealInterval (pairFirst (pairFirst p)) (pairSecond (pairFirst p)) from value_graph_on _ _ hk,
    show value lebesgueCoverSets (pairSecond p) =
    halfOpenRealInterval (pairFirst (pairSecond p)) (pairSecond (pairSecond p)) from value_graph_on _ _ hl]
  exact mem_caratheodorySets.mp h

/-- **Source:** Jech, Chapter 11, measurable upper approximation for the plane, p.148.
**Statement:** The actual plane rectangle outer measure admits measurable upper approximations.
**Proof:** Rectangle generators are measurable, and their outer values are bounded by their assigned costs.
**Formalization:** Use the general measurable-cover-union criterion with the checked rectangle graphs. -/
theorem plane_measurableUpperApproximations (hCC : CountableChoice V) :
    HasMeasurableUpperApproximations (planeOuterMeasure : V) (prod realSet realSet) :=
  coverOuterMeasure_measurableUpperApproximations (planeOuter_isOuterMeasure hCC)
    planeCoverCosts_function (fun _ => plane_rectangle_measurable hCC) (fun _ => planeOuter_le_rectangle)


/-- **Source:** Jech, Chapter 11, the countable rectangle exhaustion in (11.15)(iv), p.147.
**Definition:** Keep just the interval codes whose endpoints are rational real cuts.
**Rationale:** They provide a countable family refining open real neighborhoods.
**Formalization:** This is an intersection of two internal code carriers. -/
noncomputable def rationalIntervalCodes : V :=
  inter (prod rationalRealImage rationalRealImage) lebesgueIntervalCodes

/-- **Source:** Jech, Chapter 11, rational rectangle covers for (11.15), p.147.
**Definition:** Rational rectangle codes are pairs of rational interval codes.
**Rationale:** They supply a countable family refining open subsets of the plane.
**Formalization:** The code family is the actual Cartesian product of the two interval-code families. -/
noncomputable def rationalRectangleCodes : V :=
  prod rationalIntervalCodes rationalIntervalCodes

/-- **Source:** Jech, Chapter 11, the countable rectangle exhaustion in (11.15)(iv), p.147.
**Statement:** The rational interval codes are at most countable.
**Proof:** They are a subset of the square of the countable rational-real image.
**Formalization:** Counts actual pairs of internal endpoint cuts. -/
theorem rationalIntervalCodes_countable : AtMostCountable (rationalIntervalCodes : V) :=
  atMostCountable_subset (atMostCountable_prod (Or.inr (rationalRealImage_countable (V := V)))
    (Or.inr rationalRealImage_countable)) (inter_subset_left _ _)

/-- **Source:** Jech, Chapter 11, rational rectangles in (11.15), p.147.
**Statement:** A rational interval code is an ordered interval code with two rational real endpoints.
**Proof:** Read the two conditions from its defining intersection.
**Formalization:** The coordinate pair tests are internal membership conditions. -/
theorem mem_rationalIntervalCodes {p : V} :
    p ∈ˢ rationalIntervalCodes ↔ p ∈ˢ prod rationalRealImage rationalRealImage ∧
      p ∈ˢ lebesgueIntervalCodes := mem_inter

/-- **Source:** Jech, Chapter 11, countable rectangle covers for (11.15), p.147.
**Statement:** The rational rectangle codes are at most countable.
**Proof:** Take the product of the two at most countable interval-code carriers.
**Formalization:** Counts code pairs even when distinct codes interpret as the same set. -/
theorem rationalRectangleCodes_countable : AtMostCountable (rationalRectangleCodes : V) :=
  atMostCountable_prod rationalIntervalCodes_countable rationalIntervalCodes_countable

/-- **Source:** Jech, Chapter 11, rectangle covers for (11.15), p.147.
**Statement:** Every rational rectangle code is a valid rectangle code.
**Proof:** Each rational interval code is an interval code.
**Formalization:** The inclusion compares the actual code carriers. -/
theorem rationalRectangleCodes_subset : (rationalRectangleCodes : V) ⊆ˢ planeRectangleCodes :=
  product_subset (inter_subset_right _ _) (inter_subset_right _ _)

/-- **Source:** Jech, Chapter 11, Euclidean Borel measurability in (11.15)(ii), p.147.
**Statement:** A point of an open real set lies in a half-open rational interval contained in that set.
**Proof:** Refine by a rational open interval, then move its left endpoint inward without passing the point.
**Formalization:** The witness is an actual interval code interpreted by the cover graph. -/
theorem real_open_rational_halfOpen {U x : V} (hU : U ∈ˢ (realTopology : V))
    (hx : x ∈ˢ U) :
    ∃ p, p ∈ˢ (rationalIntervalCodes : V) ∧ x ∈ˢ value lebesgueCoverSets p ∧
      value lebesgueCoverSets p ⊆ˢ U := by
  obtain ⟨W, hW, hxW, hWU⟩ := rational_intervals_basis.2.2 U hU x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_intervalBasis.mp hW
  obtain ⟨hxR, hax, hxb⟩ := mem_orderInterval.mp hxW
  obtain ⟨c, hc, hac, hcx⟩ := rationalRealImage_dense.2 a (rationalRealImage_dense.1 a ha) x hxR hax
  have hcR := rationalRealImage_dense.1 c hc
  have hbR := rationalRealImage_dense.1 b hb
  have hcb := Subset.trans hcx.1 hxb.1
  have hp := lebesgueIntervalCode_mem hcR hbR hcb
  refine ⟨kpair c b, mem_inter.mpr ⟨kpair_mem_prod.mpr ⟨hc, hb⟩, hp⟩, ?_, ?_⟩
  · rw [lebesgueCoverSets_value hcR hbR hcb]
    exact mem_halfOpenRealInterval.mpr ⟨hxR, hcx.1, hxb⟩
  · rw [lebesgueCoverSets_value hcR hbR hcb]
    intro y hy
    obtain ⟨hyR, hcy, hyb⟩ := mem_halfOpenRealInterval.mp hy
    exact hWU y (mem_orderInterval.mpr ⟨hyR, RealLT.of_lt_of_subset hac hcy, hyb⟩)

/-- **Source:** Jech, Chapter 11, rational cover refinement for (11.15), p.147.
**Statement:** Every point of a product-open set lies in a rational half-open rectangle contained in it.
**Proof:** Refine a product neighborhood by an interval of this form in each factor.
**Formalization:** The witness is an actual interpreted rectangle code. -/
theorem plane_open_rational_rectangle {U x : V}
    (hU : U ∈ˢ productTopology realTopology realSet realTopology realSet) (hx : x ∈ˢ U) :
    ∃ p, p ∈ˢ (rationalRectangleCodes : V) ∧ x ∈ˢ value planeCoverSets p ∧ value planeCoverSets p ⊆ˢ U := by
  obtain ⟨A, B, hA, hB, hxAB, hAB⟩ := (mem_productTopology.mp hU).2 x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hxAB
  obtain ⟨p, hp, hap, hpA⟩ := real_open_rational_halfOpen hA ha
  obtain ⟨q, hq, hbq, hqB⟩ := real_open_rational_halfOpen hB hb
  have hcode : kpair p q ∈ˢ rationalRectangleCodes := kpair_mem_prod.mpr ⟨hp, hq⟩
  refine ⟨kpair p q, hcode, ?_, ?_⟩
  · rw [planeCoverSets_value (rationalRectangleCodes_subset _ hcode), pairFirst_kpair, pairSecond_kpair]
    exact kpair_mem_prod.mpr ⟨hap, hbq⟩
  · rw [planeCoverSets_value (rationalRectangleCodes_subset _ hcode), pairFirst_kpair, pairSecond_kpair]
    exact Subset.trans (product_subset hpA hqB) hAB

/-- **Source:** Jech, Chapter 11, Euclidean Borel measurability in (11.15)(ii), p.147.
**Statement:** The measurable sets of the plane are the actual Carathéodory family of the rectangle outer measure.
**Rationale:** The family is the domain on which the constructed outer value is countably additive.
**Formalization:** It is a separated subfamily of the power set of the Cartesian real square. -/
noncomputable def planeMeasurableSets : V := caratheodorySets planeOuterMeasure (prod realSet realSet)

/-- **Source:** Jech, Chapter 11, Lebesgue measure of plane sets, p.147.
**Definition:** The plane measure is the restriction of the rectangle outer measure to its measurable family.
**Rationale:** Restriction supplies a measure graph on the verified domain.
**Formalization:** Values are the same extended nonnegative cut values as for the outer measure. -/
noncomputable def planeMeasure : V := caratheodoryMeasure planeOuterMeasure (prod realSet realSet)

/-- **Source:** Jech, Chapter 11, Euclidean measurability in (11.15)(ii)–(iii) and (v), p.147.
**Statement:** The constructed plane measure is a complete countably additive measure.
**Proof:** Apply the general Carathéodory measure theorem to the rectangle outer measure.
**Formalization:** The sigma-algebra, measure graph, and closure under subsets of null measurable sets all have the indicated plane carrier. -/
theorem plane_completeMeasure (hCC : CountableChoice V) :
    IsCompleteMeasureOn (planeMeasure : V) planeMeasurableSets (prod realSet realSet) :=
  caratheodoryMeasure_complete (planeOuter_isOuterMeasure hCC)

/-- **Source:** Jech, Chapter 11, Euclidean Borel measurability in (11.15)(ii), p.147.
**Statement:** Every product-open subset of the plane is measurable for the rectangle outer measure.
**Proof:** Each point has a rational half-open rectangle inside the open set. The countable family of all
such rectangles covers the open set, and each of its members is measurable.
**Formalization:** The union is an internal countable image of a separated subfamily of rectangle codes. -/
theorem plane_open_measurable (hCC : CountableChoice V) {U : V}
    (hU : U ∈ˢ productTopology realTopology realSet realTopology realSet) :
    U ∈ˢ (planeMeasurableSets : V) := by
  let D := sep rationalRectangleCodes (fun p => value planeCoverSets p ⊆ˢ U)
  let F := image (value planeCoverSets) D
  have hc : AtMostCountable F := atMostCountable_image
    (atMostCountable_subset rationalRectangleCodes_countable (show D ⊆ˢ rationalRectangleCodes from sep_subset)) _
  have hm : F ⊆ˢ (planeMeasurableSets : V) := by
    intro A hA
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hA
    exact mem_caratheodorySets.mpr
      (plane_rectangle_measurable hCC (rationalRectangleCodes_subset _ (mem_sep.mp hp).1))
  have he : U = sUnion F := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨p, hp, hxp, hsub⟩ := plane_open_rational_rectangle hU hx
      exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨p, mem_sep.mpr ⟨hp, hsub⟩, rfl⟩, hxp⟩
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hA
      exact (mem_sep.mp hp).2 x hxA
  exact he.symm ▸ (caratheodory_sigmaAlgebra (planeOuter_isOuterMeasure hCC)).atMostCountable_union_mem hc hm

/-- **Source:** Jech, Chapter 11, Borel inclusion in (11.15)(ii), p.147.
**Statement:** The plane measurable family contains every Borel subset of the real product.
**Proof:** It is a sigma-algebra containing all product-open subsets.
**Formalization:** Borelness is relative to the actual Cartesian carrier and product topology. -/
theorem plane_borel_inclusion (hCC : CountableChoice V) :
    borelSets (productTopology realTopology (realSet : V) realTopology realSet) (prod realSet realSet)
      ⊆ˢ planeMeasurableSets :=
  borel_minimal (caratheodory_sigmaAlgebra (planeOuter_isOuterMeasure hCC))
    (fun _ => plane_open_measurable hCC)

/-- **Source:** Jech, Chapter 11, sigma finiteness in (11.15)(iv), p.147.
**Statement:** The plane has an internal countable measurable exhaustion by sets of finite outer value.
**Proof:** Enumerate the rational rectangle codes. They cover the plane, and every rectangle has outer value
at most its finite assigned area.
**Formalization:** The exhaustion sequence is an actual omega-domain function graph. -/
theorem plane_finiteExhaustion (hCC : CountableChoice V) :
    ∃ E, IsFunctionFrom E omega (planeMeasurableSets : V) ∧ sUnion (ran E) = prod realSet realSet ∧
      ∀ n, n ∈ˢ (omega : V) → value planeOuterMeasure (value E n) ∈ˢ realSet := by
  let P := productTopology realTopology (realSet : V) realTopology realSet
  have hP := productTopology_isTopology (real_topology (V := V)) real_topology
  have hne : ∃ p, p ∈ˢ (rationalRectangleCodes : V) := by
    have hz := (real_zero_one_mem (V := V)).1
    obtain ⟨p, hp, _, _⟩ := plane_open_rational_rectangle (show prod realSet realSet ∈ˢ P from hP.whole_mem)
      (kpair_mem_prod.mpr ⟨hz, hz⟩)
    exact ⟨p, hp⟩
  obtain ⟨e, he⟩ := projectsOnto_of_cardinalLE rationalRectangleCodes_countable.cardinalLE hne
  let E := graph (omega : V) (fun n => value planeCoverSets (value e n))
  have hE : IsFunctionFrom E omega planeMeasurableSets :=
    graph_isFunctionFrom (fun _ hn => mem_caratheodorySets.mpr
      (plane_rectangle_measurable hCC (rationalRectangleCodes_subset _ (function_value_mem he.1 hn))))
  refine ⟨E, hE, ?_, ?_⟩
  · apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨n, hn, hxn⟩ := (mem_sequenceSup hE.1).mp hx
      have hnω : n ∈ˢ (omega : V) := hE.2.1 ▸ hn
      exact (mem_caratheodorySets.mp (function_value_mem hE hnω)).1 x hxn
    · intro hx
      obtain ⟨p, hp, hxp, _⟩ := plane_open_rational_rectangle (show prod realSet realSet ∈ˢ P from hP.whole_mem) hx
      obtain ⟨n, hn, heq⟩ := surjection_value_surjective he hp
      apply (mem_sequenceSup hE.1).mpr
      refine ⟨n, hE.2.1.symm ▸ hn, ?_⟩
      rwa [value_graph_on _ _ hn, heq]
  · intro n hn
    rw [value_graph_on _ _ hn]
    have hp := rationalRectangleCodes_subset _ (function_value_mem he.1 hn)
    exact enn_finite_of_subset_real ((planeOuter_isOuterMeasure hCC).value_mem
      (mem_power.mp (function_value_mem planeCoverSets_function hp)))
      (planeCoverCost_real hp) (planeOuter_le_rectangle hp)

/-- **Source:** Jech, Chapter 11, Lemma 11.13 for the plane, p.148.
**Statement:** Every plane subset has a measurable envelope whose measurable excess subsets have measure zero.
**Proof:** Apply the sigma-finite envelope construction to the measurable rectangle cover generators and rational rectangle exhaustion.
**Formalization:** The measure is the actual measurable restriction of the checked rectangle-cover outer measure. -/
theorem plane_measurableEnvelope {A : V} (hCC : CountableChoice V) (hA : A ⊆ˢ prod (realSet : V) realSet) :
    ∃ B, B ∈ˢ planeMeasurableSets ∧ A ⊆ˢ B ∧
      ∀ Z, Z ∈ˢ planeMeasurableSets → Z ⊆ˢ diff B A → value planeMeasure Z = realZero := by
  obtain ⟨E, hE, he, hf⟩ := plane_finiteExhaustion hCC
  obtain ⟨B, hB, hAB, hnull⟩ := exists_measurableEnvelope (planeOuter_isOuterMeasure hCC) hCC
    (plane_measurableUpperApproximations hCC) hE he hf hA
  refine ⟨B, mem_caratheodorySets.mpr hB, hAB, ?_⟩
  intro Z hZ hZB
  change value (caratheodoryMeasure planeOuterMeasure (prod realSet realSet)) Z = realZero
  rw [caratheodoryMeasure_value (planeOuter_isOuterMeasure hCC) hZ]
  exact hnull Z (mem_caratheodorySets.mp hZ) hZB

end Jech.Chapter11
