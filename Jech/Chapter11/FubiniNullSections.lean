import Jech.Chapter11.RectangleWeightBounds
import Jech.Chapter11.PlaneOuterMeasure
import Jech.Chapter11.KuratowskiUlam
import Jech.Chapter04.LebesgueMeasure

/-!
# Outer-null plane sets have null vertical sections almost everywhere

A rectangle cover of a plane set gives a cover of each vertical
section. The section's outer value is at most the sum of the vertical
side lengths of rectangles whose horizontal sides contain the base
point. The weighted rectangle bound controls the measure of the base
points at which this sum exceeds any positive threshold.

An outer-null plane set has covers of arbitrarily small total area.
Thus each positive threshold of its section outer values has outer
value zero. The ordinal dyadic radii decrease to zero, so the union of
their threshold sets contains every base point with a nonnull section.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter10

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, the interval lengths in the rectangle cover argument for Lemma 11.12, p. 148.
**Statement:** A coded interval is Lebesgue measurable and both its outer and measurable values equal its length.
**Proof:** Read its ordered endpoints and use the exact half-open interval formulas.
**Formalization:** Both measures evaluate the actual set named by the interval code. -/
theorem intervalCode_measure (hCC : CountableChoice V) {p : V}
    (hp : p ∈ˢ (lebesgueIntervalCodes : V)) :
    IsLebesgueMeasurable (value lebesgueCoverSets p) ∧
      value lebesgueOuterMeasure (value lebesgueCoverSets p) = value lebesgueCoverCosts p ∧
      value lebesgueMeasure (value lebesgueCoverSets p) = value lebesgueCoverCosts p := by
  obtain ⟨ha, hb, hab, he⟩ := lebesgueIntervalCode_spec hp
  rw [he, lebesgueCoverSets_value ha hb hab, lebesgueCoverCosts_value ha hb hab]
  have hM : IsLebesgueMeasurable (halfOpenRealInterval (pairFirst p) (pairSecond p)) :=
    mem_caratheodorySets.mpr (lebesgue_halfOpen_measurable hCC ha hb)
  have hO := lebesgueOuter_halfOpen hCC ha hb hab
  exact ⟨hM, hO, (lebesgueMeasure_value hCC hM).trans hO⟩

/-- **Source:** Jech, the rectangle cover argument in Lemma 11.12, p. 148.
**Definition:** Read the horizontal interval at each index of a rectangle sequence.
**Rationale:** These intervals determine which rectangles contribute to a vertical section.
**Formalization:** The horizontal sides form an internal sequence on omega. -/
noncomputable def horizontalRectangles (F : V) : V :=
  graph omega (fun i => value lebesgueCoverSets (pairFirst (value F i)))

/-- **Source:** Jech, the rectangle cover argument in Lemma 11.12, p. 148.
**Definition:** Read the vertical interval length at each index of a rectangle sequence.
**Rationale:** These lengths bound the outer value of a covered section.
**Formalization:** The length sequence evaluates the existing interval cost graph. -/
noncomputable def verticalLengths (F : V) : V :=
  graph omega (fun i => value lebesgueCoverCosts (pairSecond (value F i)))

/-- **Source:** Jech, the rectangle cover argument in Lemma 11.12, p. 148.
**Statement:** The outer value of a covered vertical section is at most the sum of the vertical lengths at its base coordinate.
**Proof:** Keep the vertical intervals of rectangles through the coordinate and use outer subadditivity.
**Formalization:** The retained intervals and their row weights are actual omega-indexed graphs. -/
theorem verticalSection_cover_bound (hCC : CountableChoice V) {A F x : V}
    (hF : IsFunctionFrom F omega planeRectangleCodes) (hCover : A ⊆ˢ coverUnion planeCoverSets F) :
    value lebesgueOuterMeasure (verticalSection realSet A x) ⊆ˢ
      ennSum (rectangleRowWeights (horizontalRectangles F) (verticalLengths F) x) := by
  classical
  let H := horizontalRectangles F
  let W := verticalLengths F
  let S := graph (omega : V) (fun i => if x ∈ˢ value H i
    then value lebesgueCoverSets (pairSecond (value F i)) else empty)
  have hm := lebesgueOuter_isOuterMeasure (V := V) hCC
  have hS : IsFunctionFrom S omega (power realSet) := by
    apply graph_isFunctionFrom
    intro i hi
    by_cases hx : x ∈ˢ value H i
    · rw [ite_eq_left hx]
      exact function_value_mem lebesgueCoverSets_function (prod_coordinates (function_value_mem hF hi)).2.1
    · rw [ite_eq_right hx]
      exact mem_power.mpr (empty_subset _)
  have hcover : verticalSection realSet A x ⊆ˢ sUnion (ran S) := by
    intro y hy
    obtain ⟨_, hxy⟩ := mem_verticalSection.mp hy
    obtain ⟨D, hD, hxyD⟩ := mem_sUnion.mp (hCover _ hxy)
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hD
    have hp := function_value_mem hF hi
    rw [planeCoverSets_value hp] at hxyD
    obtain ⟨hx, hy⟩ := kpair_mem_prod.mp hxyD
    have hx' : x ∈ˢ value H i :=
      (show value H i = _ from value_graph_on _ _ hi).symm ▸ hx
    have he : value S i = value lebesgueCoverSets (pairSecond (value F i)) := by
      rw [value_graph_on _ _ hi, ite_eq_left hx']
    exact mem_sUnion.mpr ⟨_, value_mem_ran hS.1 (hS.2.1.symm ▸ hi), he.symm ▸ hy⟩
  have hterms (i : V) (hi : i ∈ˢ (omega : V)) :
      value lebesgueOuterMeasure (value S i) =
        value (rectangleRowWeights H W x) i := by
    have hp := (prod_coordinates (function_value_mem hF hi)).2.1
    rw [value_graph_on _ _ hi, rectangleRowWeights, value_graph_on _ _ hi]
    by_cases hx : x ∈ˢ value H i
    · rw [ite_eq_left hx, ite_eq_left hx,
        show value W i = value lebesgueCoverCosts (pairSecond (value F i)) from value_graph_on _ _ hi]
      exact (intervalCode_measure hCC hp).2.1
    · rw [ite_eq_right hx, ite_eq_right hx, hm.empty_eq]
  have hRow : IsFunctionFrom (rectangleRowWeights H W x) omega ennrealSet := by
    apply graph_isFunctionFrom
    intro i hi
    rw [← (show value (rectangleRowWeights H W x) i = _ from value_graph_on _ _ hi), ← hterms i hi]
    exact function_value_mem hm.function (function_value_mem hS hi)
  have hsum : ennSum (graph omega (fun i => value lebesgueOuterMeasure (value S i))) =
      ennSum (rectangleRowWeights H W x) := by
    apply ennSum_congr (hm.sequence_function hS) hRow
    intro i hi
    rw [value_graph_on _ _ hi]
    exact hterms i hi
  have h := Subset.trans (hm.monotone _ _ (fun _ hy => (mem_verticalSection.mp hy).1)
    (setSequenceUnion_subset hS) hcover) (hm.countable_subadd S hS)
  rwa [hsum] at h

private noncomputable def positiveSectionThreshold (A t : V) : V :=
  sep realSet (fun x => RealLT t (value lebesgueOuterMeasure (verticalSection realSet A x)))

private theorem positiveSectionThreshold_subset (A t : V) :
    positiveSectionThreshold A t ⊆ˢ (realSet : V) := sep_subset

private theorem planeNull_has_small_cover {A e : V}
    (hA : A ⊆ˢ prod realSet realSet) (hzero : value planeOuterMeasure A = realZero)
    (he : e ∈ˢ realSet) (he0 : RealLT realZero e) :
    ∃ F, IsFunctionFrom F omega planeRectangleCodes ∧ A ⊆ˢ coverUnion planeCoverSets F ∧
      coverCost planeCoverCosts F ⊆ˢ e := by
  have h : RealLT (value planeOuterMeasure A) e := hzero.symm ▸ he0
  rw [planeOuterMeasure, coverOuterMeasure, value_graph_on _ _ (mem_power.mpr hA)] at h
  change CutLT (ennInf (image (coverCost planeCoverCosts) (outerCovers planeCoverSets planeRectangleCodes A))) e at h
  obtain ⟨c, hc, hce⟩ := (ennInf_lt_iff (coverCosts_subset planeCoverCosts_function) (mem_ennrealSet.mpr (Or.inl ⟨he, he0.1⟩))).mp h
  obtain ⟨F, hF, rfl⟩ := mem_image.mp hc
  obtain ⟨hF', hcover⟩ := mem_outerCovers.mp hF
  exact ⟨F, hF', hcover, hce.1⟩

private theorem planeNull_threshold_bound (hCC : CountableChoice V) {A t c : V}
    (hA : A ⊆ˢ prod realSet realSet) (hzero : value planeOuterMeasure A = realZero)
    (ht : t ∈ˢ realSet) (ht0 : RealLT realZero t) (hc : c ∈ˢ realSet) (hc0 : RealLT realZero c) :
    value lebesgueOuterMeasure (positiveSectionThreshold A t) ⊆ˢ c := by
  obtain ⟨F, hF, hCover, hbudget⟩ := planeNull_has_small_cover hA hzero
    (realMul_mem_realSet ht hc) (realMul_pos ht hc ht0 hc0)
  let H := horizontalRectangles F
  let W := verticalLengths F
  let C := graph (omega : V) (fun i => value planeCoverCosts (value F i))
  have hH : IsFunctionFrom H omega lebesgueMeasurableSets :=
    graph_isFunctionFrom (fun i hi => (intervalCode_measure hCC (prod_coordinates (function_value_mem hF hi)).1).1)
  have hHfin (i : V) (hi : i ∈ˢ (omega : V)) : value lebesgueMeasure (value H i) ∈ˢ realSet := by
    rw [show value H i = value lebesgueCoverSets (pairFirst (value F i)) from value_graph_on _ _ hi,
      (intervalCode_measure hCC (prod_coordinates (function_value_mem hF hi)).1).2.2]
    exact intervalCost_real (prod_coordinates (function_value_mem hF hi)).1
  have hW : IsFunctionFrom W omega realSet :=
    graph_isFunctionFrom (fun i hi => intervalCost_real (prod_coordinates (function_value_mem hF hi)).2.1)
  have hW0 (i : V) (hi : i ∈ˢ (omega : V)) : realZero ⊆ˢ value W i := by
    rw [show value W i = value lebesgueCoverCosts (pairSecond (value F i)) from value_graph_on _ _ hi]
    exact enn_nonnegative (function_value_mem lebesgueCoverCosts_function
      (prod_coordinates (function_value_mem hF hi)).2.1)
  have hC (i : V) (hi : i ∈ˢ (omega : V)) :
      realMul (value lebesgueMeasure (value H i)) (value W i) ⊆ˢ value C i := by
    have hp := function_value_mem hF hi
    rw [show value H i = value lebesgueCoverSets (pairFirst (value F i)) from value_graph_on _ _ hi,
      show value W i = value lebesgueCoverCosts (pairSecond (value F i)) from value_graph_on _ _ hi,
      show value C i = value planeCoverCosts (value F i) from value_graph_on _ _ hi,
      (intervalCode_measure hCC (prod_coordinates hp).1).2.2, planeCoverCosts_value hp]
    exact Subset.refl _
  obtain ⟨hM, hbound⟩ := rectangle_countable_threshold_bound (lebesgue_complete_measure hCC).1
    hH hHfin hW hW0 hC ht ht0 hc hc0.1 hbudget
  have hsub : positiveSectionThreshold A t ⊆ˢ rectangleSeriesThreshold realSet H W t := by
    intro x hx
    have h := (mem_sep.mp hx).2
    have hs := verticalSection_cover_bound hCC (x := x) hF hCover
    exact mem_sep.mpr ⟨(mem_sep.mp hx).1, Subset.trans h.1 hs,
      fun he => h.2 (Subset.antisymm h.1 (he.symm ▸ hs))⟩
  have hR : rectangleSeriesThreshold realSet H W t ⊆ˢ (realSet : V) := sep_subset
  rw [lebesgueMeasure_value hCC hM] at hbound
  exact Subset.trans ((lebesgueOuter_isOuterMeasure hCC).monotone _ _
    (positiveSectionThreshold_subset A t) hR hsub) hbound

private theorem planeNull_threshold_null (hCC : CountableChoice V) {A t : V}
    (hA : A ⊆ˢ prod realSet realSet) (hzero : value planeOuterMeasure A = realZero)
    (ht : t ∈ˢ realSet) (ht0 : RealLT realZero t) :
    value lebesgueOuterMeasure (positiveSectionThreshold A t) = realZero := by
  let Z := positiveSectionThreshold A t
  have h := (lebesgueOuter_isOuterMeasure hCC).value_mem (positiveSectionThreshold_subset A t)
  have hle (c : V) (hc : c ∈ˢ realSet) (hc0 : RealLT realZero c) : value lebesgueOuterMeasure Z ⊆ˢ c :=
    planeNull_threshold_bound hCC hA hzero ht ht0 hc hc0
  have hreal := enn_finite_of_subset_real h real_zero_one_mem.2 (hle realOne real_zero_one_mem.2 realZero_lt_one)
  apply Classical.byContradiction
  intro hn
  obtain ⟨n, hnω, hlt⟩ := dyadicOrdinalRadius_small hreal ⟨enn_nonnegative h, Ne.symm hn⟩
  exact hlt.2 (Subset.antisymm hlt.1
    (hle (dyadicOrdinalRadius n) (dyadicOrdinalRadius_mem hnω) (dyadicOrdinalRadius_pos hnω)))

/-- **Source:** Jech, the exceptional sections in Lemma 11.12, p. 148.
**Definition:** Select real coordinates at which the vertical section has nonzero outer value.
**Rationale:** The forward null-section result applies even without separately assuming section measurability.
**Formalization:** The exception is a Separation subset of the actual real carrier. -/
noncomputable def nonnullVerticalCoordinates (A : V) : V :=
  sep realSet (fun x => value lebesgueOuterMeasure (verticalSection realSet A x) ≠ realZero)

/-- **Source:** Jech, forward implication of Lemma 11.12, p. 148.
**Statement:** A plane outer-null set has outer-null vertical sections outside a real outer-null set of base coordinates.
**Proof:** Arbitrarily cheap rectangle covers make each positive section threshold null.
The nonnull-section coordinates lie in a countable union of thresholds at the positive ordinal dyadic radii.
**Formalization:** All covers, sections, exceptional coordinates and sequences of thresholds are actual internal sets. -/
theorem planeOuter_null_nonnullVerticalSections (hCC : CountableChoice V) {A : V}
    (hA : A ⊆ˢ prod realSet realSet) (hzero : value planeOuterMeasure A = realZero) :
    value lebesgueOuterMeasure (nonnullVerticalCoordinates A) = realZero := by
  let F := graph (omega : V) (fun n => positiveSectionThreshold A (dyadicOrdinalRadius n))
  have hm := lebesgueOuter_isOuterMeasure (V := V) hCC
  have hF : IsFunctionFrom F omega (power realSet) :=
    graph_isFunctionFrom (fun _ _ => mem_power.mpr (positiveSectionThreshold_subset _ _))
  have hcover : nonnullVerticalCoordinates A ⊆ˢ sUnion (ran F) := by
    intro x hx
    obtain ⟨hxR, hxN⟩ := mem_sep.mp hx
    have hmX := hm.value_mem (show verticalSection realSet A x ⊆ˢ realSet from sep_subset)
    have hex : ∃ n, n ∈ˢ (omega : V) ∧
        RealLT (dyadicOrdinalRadius n) (value lebesgueOuterMeasure (verticalSection realSet A x)) := by
      rcases mem_ennrealSet.mp hmX with h | h
      · exact dyadicOrdinalRadius_small h.1 ⟨h.2, Ne.symm hxN⟩
      · have hn := empty_mem_omega (V := V)
        have hr := dyadicOrdinalRadius_mem hn
        rw [h]
        exact ⟨empty, hn, (mem_realSet.mp hr).subset, real_ne_ennTop hr⟩
    obtain ⟨n, hn, hlt⟩ := hex
    refine mem_sUnion.mpr ⟨_, value_mem_ran hF.1 (hF.2.1.symm ▸ hn), ?_⟩
    rw [value_graph_on _ _ hn]
    exact mem_sep.mpr ⟨hxR, hlt⟩
  have hsum : ennSum (graph omega (fun n => value lebesgueOuterMeasure (value F n))) = realZero := by
    apply (ennSum_eq_zero_iff (hm.sequence_function hF)).mpr
    intro n hn
    rw [value_graph_on _ _ hn, value_graph_on _ _ hn]
    exact planeNull_threshold_null hCC hA hzero (dyadicOrdinalRadius_mem hn) (dyadicOrdinalRadius_pos hn)
  have hsub : nonnullVerticalCoordinates A ⊆ˢ realSet := sep_subset
  have hle := Subset.trans (hm.monotone _ _ hsub (setSequenceUnion_subset hF) hcover) (hm.countable_subadd F hF)
  rw [hsum] at hle
  exact Subset.antisymm hle (enn_nonnegative (hm.value_mem hsub))

end Jech.Chapter11
