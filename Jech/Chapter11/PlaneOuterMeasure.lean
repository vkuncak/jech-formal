import Jech.Chapter04.LebesgueIntervals
import Jech.Chapter04.HilbertCube
import Jech.Chapter11.PolishProducts

/-!
# Rectangle covers of the real plane

A rectangle code is a pair of interval codes. It denotes the
Cartesian product of the two half-open real intervals. Its cost is
the product of their lengths. Taking the infimum of the costs of
countable rectangle covers gives an outer measure on the actual
Cartesian square of the real carrier.

The rectangle itself gives a one-generator cover, so its outer value
is at most its assigned area. This upper bound is sufficient for
checking measurability by cutting the rectangle generators along
coordinate rays.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 11, Euclidean intervals in (11.15), p.147.
**Definition:** A plane rectangle code is a pair of real interval codes.
**Rationale:** Each coordinate interval retains its endpoints and order condition.
**Formalization:** The code carrier is an actual Cartesian product. -/
noncomputable def planeRectangleCodes : V :=
  prod lebesgueIntervalCodes lebesgueIntervalCodes

/-- **Source:** Jech, Chapter 11, Euclidean intervals in (11.15), p.147.
**Definition:** Interpret a rectangle code as the Cartesian product of its two half-open intervals.
**Rationale:** A countable family of rectangle codes denotes a countable cover of a plane subset.
**Formalization:** This is a graph on the actual rectangle-code carrier. -/
noncomputable def planeCoverSets : V :=
  graph planeRectangleCodes (fun p =>
    prod (value lebesgueCoverSets (pairFirst p)) (value lebesgueCoverSets (pairSecond p)))

/-- **Source:** Jech, Chapter 11, rectangle volume in (11.15), p.147.
**Definition:** The assigned area of a plane rectangle is the product of the lengths of its two intervals.
**Rationale:** These nonnegative costs are summed to price countable covers.
**Formalization:** The multiplication is the real cut operation on values of the two interval cost graphs. -/
noncomputable def planeCoverCosts : V :=
  graph planeRectangleCodes (fun p =>
    realMul (value lebesgueCoverCosts (pairFirst p)) (value lebesgueCoverCosts (pairSecond p)))

/-- **Source:** Jech, Chapter 11, rectangle interpretation in (11.15), p.147.
**Statement:** Evaluation of the rectangle interpretation gives the product of the two interpreted intervals.
**Proof:** Evaluate the graph at a member of its domain.
**Formalization:** Both component codes are decoded as the actual coordinates of the pair. -/
theorem planeCoverSets_value {p : V} (hp : p ∈ˢ (planeRectangleCodes : V)) :
    value planeCoverSets p =
      prod (value lebesgueCoverSets (pairFirst p)) (value lebesgueCoverSets (pairSecond p)) :=
  value_graph_on _ _ hp

/-- **Source:** Jech, Chapter 11, rectangle area in (11.15), p.147.
**Statement:** Evaluation of the cost graph gives the product of the two interval lengths.
**Proof:** Evaluate the graph at a member of its domain.
**Formalization:** This is the assigned cover cost before any lower bound on the outer value. -/
theorem planeCoverCosts_value {p : V} (hp : p ∈ˢ (planeRectangleCodes : V)) :
    value planeCoverCosts p =
      realMul (value lebesgueCoverCosts (pairFirst p)) (value lebesgueCoverCosts (pairSecond p)) :=
  value_graph_on _ _ hp

/-- **Source:** Jech, Chapter 11, rectangle cover generators in (11.15), p.147.
**Statement:** Interpreted rectangles are subsets of the real plane.
**Proof:** Each interpreted interval lies in the real line.
**Formalization:** The interpretation graph has rectangle codes as its exact domain. -/
theorem planeCoverSets_function :
    IsFunctionFrom (planeCoverSets : V) planeRectangleCodes (power (prod realSet realSet)) := by
  apply graph_isFunctionFrom
  intro p hp
  obtain ⟨ha, hb, _⟩ := prod_coordinates hp
  exact mem_power.mpr (product_subset (mem_power.mp (function_value_mem lebesgueCoverSets_function ha))
    (mem_power.mp (function_value_mem lebesgueCoverSets_function hb)))

/-- **Source:** Jech, Chapter 11, finite real side lengths in (11.15), p.147.
**Statement:** Every ordered interval code has a finite length.
**Proof:** It is the difference of two real endpoints.
**Formalization:** The length is the value of the existing interval cost graph. -/
theorem intervalCost_real {p : V} (hp : p ∈ˢ (lebesgueIntervalCodes : V)) :
    value lebesgueCoverCosts p ∈ˢ (realSet : V) := by
  obtain ⟨ha, hb, _, _⟩ := lebesgueIntervalCode_spec hp
  rw [show value lebesgueCoverCosts p = realSub (pairSecond p) (pairFirst p) from value_graph_on _ _ hp]
  exact realSub_mem_realSet hb ha

/-- **Source:** Jech, Chapter 11, bounded rectangles in (11.15), p.147.
**Statement:** Every rectangle cost is a finite real value.
**Proof:** The product of the two finite side lengths belongs to the real carrier.
**Formalization:** The side lengths are evaluated from the actual interval codes. -/
theorem planeCoverCost_real {p : V} (hp : p ∈ˢ (planeRectangleCodes : V)) :
    value planeCoverCosts p ∈ˢ (realSet : V) := by
  obtain ⟨ha, hb, _⟩ := prod_coordinates hp
  rw [planeCoverCosts_value hp]
  exact realMul_mem_realSet (intervalCost_real ha) (intervalCost_real hb)

/-- **Source:** Jech, Chapter 11, nonnegative rectangle area in (11.15), p.147.
**Statement:** The rectangle cost graph takes extended nonnegative values.
**Proof:** Both interval lengths are nonnegative, hence so is their product.
**Formalization:** The codomain bound supports the extended countable-cover infimum. -/
theorem planeCoverCosts_function :
    IsFunctionFrom (planeCoverCosts : V) planeRectangleCodes ennrealSet := by
  apply graph_isFunctionFrom
  intro p hp
  obtain ⟨ha, hb, _⟩ := prod_coordinates hp
  have hval := planeCoverCost_real hp
  rw [planeCoverCosts_value hp] at hval
  apply mem_ennrealSet.mpr
  exact Or.inl ⟨hval, realMul_nonnegative (intervalCost_real ha) (intervalCost_real hb)
    (enn_nonnegative (function_value_mem lebesgueCoverCosts_function ha))
    (enn_nonnegative (function_value_mem lebesgueCoverCosts_function hb))⟩

private noncomputable def planeZeroCode : V :=
  kpair (kpair realZero realZero) (kpair realZero realZero)

private theorem planeZeroCode_mem : (planeZeroCode : V) ∈ˢ planeRectangleCodes :=
  kpair_mem_prod.mpr ⟨lebesgue_zero_code.1, lebesgue_zero_code.1⟩

private theorem planeZeroCode_cost : value planeCoverCosts (planeZeroCode : V) = realZero := by
  rw [planeCoverCosts_value planeZeroCode_mem, planeZeroCode, pairFirst_kpair, pairSecond_kpair,
    lebesgue_zero_code.2.2, realMul_zero real_zero_one_mem.1]

/-- **Source:** Jech, Chapter 11, Lebesgue outer value in the plane, p.147.
**Definition:** Take the outer measure generated by countable covers of the real plane by half-open rectangles priced by area.
**Rationale:** This is the rectangle-cover construction preceding the measurable restriction.
**Formalization:** Its domain is the actual power set of the real Cartesian square. -/
noncomputable def planeOuterMeasure : V :=
  coverOuterMeasure planeCoverSets planeCoverCosts planeRectangleCodes (prod realSet realSet)

/-- **Source:** Jech, Chapter 11, the plane outer measure in the measure review, p.147.
**Statement:** The rectangle-cover graph is an outer measure.
**Proof:** Apply the countable-cover theorem to the interpretation and nonnegative area graphs with a zero rectangle.
**Formalization:** CountableChoice is explicit for the simultaneous near-optimal cover selections. -/
theorem planeOuter_isOuterMeasure (hCC : CountableChoice V) :
    IsOuterMeasure (planeOuterMeasure : V) (prod realSet realSet) :=
  coverOuterMeasure_isOuterMeasure planeCoverSets_function planeCoverCosts_function
    hCC planeZeroCode_mem planeZeroCode_cost

/-- **Source:** Jech, Chapter 11, the rectangle estimate in (11.15), p.147.
**Statement:** The outer value of a coded rectangle is at most its assigned area.
**Proof:** Cover it by itself and pad the sequence with zero-area rectangles.
**Formalization:** This proves the one-sided generator estimate directly from an internal cover. -/
theorem planeOuter_le_rectangle {p : V} (hp : p ∈ˢ (planeRectangleCodes : V)) :
    value planeOuterMeasure (value planeCoverSets p) ⊆ˢ value planeCoverCosts p := by
  have hV := coverOuterValue_le_generator (U := (planeCoverSets : V))
    planeCoverCosts_function hp planeZeroCode_mem planeZeroCode_cost
  have he : value (planeOuterMeasure : V) (value planeCoverSets p) =
      coverOuterValue planeCoverSets planeCoverCosts planeRectangleCodes (value planeCoverSets p) :=
    value_graph_on _ _ (function_value_mem planeCoverSets_function hp)
  rw [he]
  exact hV

end Jech.Chapter11
