import Jech.Chapter11.FubiniNullSections
import Jech.Chapter11.PlaneMeasurability
import Jech.Chapter11.PlaneProductBounds

/-!
# Exact area of a plane rectangle

In a countable cover of a rectangle, every point of its horizontal
side sees vertical intervals with total length at least the
rectangle's height. At any strictly smaller positive height
threshold, the weighted rectangle bound therefore controls the
measure of the entire horizontal side.

If a cover cost were strictly below the rectangle's area, choose a
positive height threshold still below the height but with horizontal
width times that threshold already above the cost. The weighted
bound would then make the horizontal width strictly smaller than
itself. This gives the reverse inequality to the single-rectangle
cover bound.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
  Jech.Chapter04 Jech.Chapter10

universe u
variable {V : Type u} [SetTheory V]

private theorem realMul_cancel_denominator {a b : V} (ha : a ∈ˢ (realSet : V))
    (hb : b ∈ˢ realSet) (hbne : b ≠ realZero) :
    realMul b (realMul a (realInv b)) = a := by
  have hInv := realInv_mem_realSet hb
  rw [realMul_comm hb (realMul_mem_realSet ha hInv), realMul_assoc ha hInv hb,
    realMul_comm hInv hb, realMul_inv_cancel hb hbne, realMul_one ha]

private theorem rectangle_cover_cost_ge (hCC : CountableChoice V) {p F : V}
    (hp : p ∈ˢ (planeRectangleCodes : V)) (hF : IsFunctionFrom F omega planeRectangleCodes)
    (hFcover : value planeCoverSets p ⊆ˢ coverUnion planeCoverSets F) :
    value planeCoverCosts p ⊆ˢ coverCost planeCoverCosts F := by
  classical
  let w := value lebesgueCoverCosts (pairFirst p)
  let h := value lebesgueCoverCosts (pairSecond p)
  let cost := coverCost planeCoverCosts F
  let A := value planeCoverSets p
  obtain ⟨h₁, h₂, _⟩ := prod_coordinates hp
  have hw := intervalCost_real h₁
  have hh := intervalCost_real h₂
  have hw0 := enn_nonnegative (function_value_mem lebesgueCoverCosts_function h₁)
  have hcost := coverCost_mem planeCoverCosts_function hF
  have harea := function_value_mem planeCoverCosts_function hp
  change value planeCoverCosts p ⊆ˢ cost
  apply Classical.byContradiction
  intro hn
  have hlt : RealLT cost (value planeCoverCosts p) := by
    refine ⟨(enn_subset_total harea hcost).resolve_left hn, ?_⟩
    intro he
    exact hn (he ▸ Subset.refl _)
  rw [planeCoverCosts_value hp] at hlt
  change RealLT cost (realMul w h) at hlt
  have hcostR := enn_finite_of_subset_real hcost (realMul_mem_realSet hw hh) hlt.1
  have hwpos : RealLT realZero w := by
    refine ⟨hw0, fun he => ?_⟩
    have hzero : realMul w h = realZero := he ▸ realZero_mul hh
    rw [hzero] at hlt
    exact hlt.2 (Subset.antisymm hlt.1 (enn_nonnegative hcost))
  let t₀ := realMul cost (realInv w)
  have ht₀ := realMul_mem_realSet hcostR (realInv_mem_realSet hw)
  have ht₀0 := realMul_nonnegative hcostR (realInv_mem_realSet hw)
    (enn_nonnegative hcost) (realInv_pos hw hwpos).1
  have hwt₀ : realMul w t₀ = cost := realMul_cancel_denominator hcostR hw hwpos.2.symm
  have ht₀h : RealLT t₀ h := by
    apply (realMul_lt_mul_left_iff hw ht₀ hh hwpos).mp
    rwa [hwt₀]
  obtain ⟨t, ht, ht₀t, hth⟩ := real_dense.between ht₀ hh ht₀h
  have htpos : RealLT realZero t := RealLT.of_subset_of_lt ht₀0 ht₀t
  have hwt : RealLT cost (realMul w t) := by
    rw [← hwt₀]
    exact (realMul_lt_mul_left_iff hw ht₀ ht hwpos).mpr ht₀t
  let c := realMul cost (realInv t)
  have hc := realMul_mem_realSet hcostR (realInv_mem_realSet ht)
  have hc0 := realMul_nonnegative hcostR (realInv_mem_realSet ht)
    (enn_nonnegative hcost) (realInv_pos ht htpos).1
  have htc : realMul t c = cost := realMul_cancel_denominator hcostR ht htpos.2.symm
  have hcw : RealLT c w := by
    apply (realMul_lt_mul_left_iff ht hc hw htpos).mp
    rw [htc, realMul_comm ht hw]
    exact hwt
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
    have hp' := function_value_mem hF hi
    rw [show value H i = value lebesgueCoverSets (pairFirst (value F i)) from value_graph_on _ _ hi,
      show value W i = value lebesgueCoverCosts (pairSecond (value F i)) from value_graph_on _ _ hi,
      show value C i = value planeCoverCosts (value F i) from value_graph_on _ _ hi,
      (intervalCode_measure hCC (prod_coordinates hp').1).2.2, planeCoverCosts_value hp']
    exact Subset.refl _
  have hbudget : ennSum C ⊆ˢ realMul t c := by
    rw [htc]
    exact Subset.refl _
  obtain ⟨hM, hbound⟩ := rectangle_countable_threshold_bound (lebesgue_complete_measure hCC).1
    hH hHfin hW hW0 hC ht htpos hc hc0 hbudget
  let I := value lebesgueCoverSets (pairFirst p)
  let J := value lebesgueCoverSets (pairSecond p)
  have hI : IsLebesgueMeasurable I := (intervalCode_measure hCC h₁).1
  have hIJ : I ⊆ˢ rectangleSeriesThreshold realSet H W t := by
    intro x hx
    have hxR := mem_power.mp (function_value_mem lebesgueCoverSets_function h₁) x hx
    have hJS : J ⊆ˢ verticalSection realSet A x := by
      intro y hy
      refine mem_verticalSection.mpr ⟨mem_power.mp (function_value_mem lebesgueCoverSets_function h₂) y hy, ?_⟩
      change kpair x y ∈ˢ value planeCoverSets p
      rw [planeCoverSets_value hp]
      exact kpair_mem_prod.mpr ⟨hx, hy⟩
    have hm := lebesgueOuter_isOuterMeasure (V := V) hCC
    have h := hm.monotone _ _ (mem_power.mp (function_value_mem lebesgueCoverSets_function h₂)) sep_subset hJS
    rw [(intervalCode_measure hCC h₂).2.1] at h
    have hrow := verticalSection_cover_bound hCC (x := x) hF hFcover
    exact mem_sep.mpr ⟨hxR, RealLT.of_lt_of_subset hth (Subset.trans h hrow)⟩
  have hle := Subset.trans (measure_monotone (lebesgue_complete_measure hCC).1 hI hM hIJ) hbound
  rw [(intervalCode_measure hCC h₁).2.2] at hle
  exact hcw.2 (Subset.antisymm hcw.1 hle)

/-- **Source:** Jech, Chapter 11, exact Euclidean rectangle area in (11.15)(i), p.147.
**Statement:** The plane outer value of a half-open rectangle equals its assigned area.
**Proof:** Cover the rectangle by itself for the upper bound. For the lower bound, every rectangle cover
has cost at least the original area by the weighted section estimate.
**Formalization:** The actual cut-valued rectangle outer graph is calibrated on every valid rectangle code. -/
theorem planeOuter_rectangle {p : V} (hCC : CountableChoice V) (hp : p ∈ˢ (planeRectangleCodes : V)) :
    value planeOuterMeasure (value planeCoverSets p) = value planeCoverCosts p := by
  apply Subset.antisymm (planeOuter_le_rectangle hp)
  have hv : value planeOuterMeasure (value planeCoverSets p) =
      coverOuterValue planeCoverSets planeCoverCosts planeRectangleCodes (value planeCoverSets p) :=
    value_graph_on _ _ (function_value_mem planeCoverSets_function hp)
  rw [hv]
  apply subset_ennInf (function_value_mem planeCoverCosts_function hp)
  intro cost hcost
  obtain ⟨F, hF, rfl⟩ := mem_image.mp hcost
  obtain ⟨hFfn, hFcov⟩ := mem_outerCovers.mp hF
  exact rectangle_cover_cost_ge hCC hp hFfn hFcov

/-- **Source:** Jech, Chapter 11, exact Euclidean rectangle measure in (11.15)(i), p.147.
**Statement:** The constructed plane measure assigns each half-open rectangle the product of its side lengths.
**Proof:** Its rectangle code represents a measurable set, so its value is the calibrated outer value.
**Formalization:** Both measure and area are actual graph values. -/
theorem planeMeasure_rectangle {p : V} (hCC : CountableChoice V) (hp : p ∈ˢ (planeRectangleCodes : V)) :
    value planeMeasure (value planeCoverSets p) = value planeCoverCosts p := by
  have hM := mem_caratheodorySets.mpr (plane_rectangle_measurable hCC hp)
  exact (caratheodoryMeasure_value (planeOuter_isOuterMeasure hCC) hM).trans (planeOuter_rectangle hCC hp)


private theorem line_pair_null (hCC : CountableChoice V) {a b : V}
    (ha : a ∈ˢ (realSet : V)) (hb : b ∈ˢ realSet) :
    value (lebesgueOuterMeasure : V) (upair a b) = realZero := by
  have hm := lebesgueOuter_isOuterMeasure (V := V) hCC
  have he : upair a b = binUnion (sing a) (sing b) := by
    apply ext
    intro x
    rw [mem_upair, mem_binUnion, mem_sing, mem_sing]
  rw [he, hm.union_null (fun x hx => (mem_sing.mp hx).symm ▸ ha)
    (fun x hx => (mem_sing.mp hx).symm ▸ hb) (lebesgueOuter_singleton hCC hb)]
  exact lebesgueOuter_singleton hCC ha

private theorem null_rectangle_product (hCC : CountableChoice V) {A B : V}
    (hA : A ⊆ˢ (realSet : V)) (hB : B ⊆ˢ realSet)
    (hAf : value lebesgueOuterMeasure A ∈ˢ realSet) (hBf : value lebesgueOuterMeasure B ∈ˢ realSet)
    (hzero : value lebesgueOuterMeasure A = realZero ∨ value lebesgueOuterMeasure B = realZero) :
    value (planeOuterMeasure : V) (prod A B) = realZero := by
  have hm := planeOuter_isOuterMeasure (V := V) hCC
  have h := planeOuter_product_le_finite hCC hA hB hAf hBf
  apply Subset.antisymm _ (enn_nonnegative (hm.value_mem (product_subset hA hB)))
  rcases hzero with ha | hb
  · rwa [ha, realMul_zero hBf] at h
  · rwa [hb, realZero_mul hAf] at h

private theorem orderInterval_subset_halfOpen (a b : V) :
    orderInterval RealLT (realSet : V) a b ⊆ˢ halfOpenRealInterval a b := by
  intro x hx
  obtain ⟨hxR, hax, hxb⟩ := mem_orderInterval.mp hx
  exact mem_halfOpenRealInterval.mpr ⟨hxR, hax.1, hxb⟩

private theorem halfOpen_subset_closedInterval (a b : V) :
    halfOpenRealInterval a b ⊆ˢ closedOrderInterval RealLT (realSet : V) a b := by
  classical
  intro x hx
  obtain ⟨hxR, hax, hxb⟩ := mem_halfOpenRealInterval.mp hx
  by_cases he : a = x
  · exact mem_closedOrderInterval.mpr ⟨hxR, Or.inr he, Or.inl hxb⟩
  · exact mem_closedOrderInterval.mpr ⟨hxR, Or.inl ⟨hax, he⟩, Or.inl hxb⟩

/-- **Source:** Jech, Chapter 11, exact Euclidean interval measure in (11.15)(i), p.147.
**Statement:** Every set between the open and closed rectangles of given ordered endpoints is measurable,
with measure the product of the side lengths.
**Proof:** The four boundary lines within the closed rectangle are null by the product upper estimate.
The set therefore agrees with the calibrated half-open rectangle away from a null set.
**Formalization:** The result covers all choices of endpoint inclusion, including degenerate rectangles. -/
theorem plane_rectangle_endpoint_measure (hCC : CountableChoice V) {a b c d R : V}
    (ha : a ∈ˢ (realSet : V)) (hb : b ∈ˢ realSet) (hc : c ∈ˢ realSet) (hd : d ∈ˢ realSet)
    (hab : a ⊆ˢ b) (hcd : c ⊆ˢ d)
    (hOR : prod (orderInterval RealLT realSet a b) (orderInterval RealLT realSet c d) ⊆ˢ R)
    (hRK : R ⊆ˢ prod (closedOrderInterval RealLT realSet a b) (closedOrderInterval RealLT realSet c d)) :
    R ∈ˢ (planeMeasurableSets : V) ∧
      value planeMeasure R = realMul (realSub b a) (realSub d c) := by
  let X := (realSet : V)
  let W := closedOrderInterval RealLT X a b
  let H := closedOrderInterval RealLT X c d
  let O := prod (orderInterval RealLT X a b) (orderInterval RealLT X c d)
  let K := prod W H
  let L := prod (halfOpenRealInterval a b) (halfOpenRealInterval c d)
  let N₁ := prod (upair a b) H
  let N₂ := prod W (upair c d)
  let N := binUnion N₁ N₂
  have hW : W ⊆ˢ X := sep_subset
  have hH : H ⊆ˢ X := sep_subset
  have h₁ : upair a b ⊆ˢ X := fun _ hx => (mem_upair.mp hx).elim (fun he => he.symm ▸ ha) (fun he => he.symm ▸ hb)
  have h₂ : upair c d ⊆ˢ X := fun _ hx => (mem_upair.mp hx).elim (fun he => he.symm ▸ hc) (fun he => he.symm ▸ hd)
  have hWfin : value lebesgueOuterMeasure W ∈ˢ X := by
    change value lebesgueOuterMeasure (closedOrderInterval RealLT X a b) ∈ˢ X
    rw [lebesgueOuter_closedInterval hCC ha hb hab]
    exact realSub_mem_realSet hb ha
  have hHfin : value lebesgueOuterMeasure H ∈ˢ X := by
    change value lebesgueOuterMeasure (closedOrderInterval RealLT X c d) ∈ˢ X
    rw [lebesgueOuter_closedInterval hCC hc hd hcd]
    exact realSub_mem_realSet hd hc
  have hz₁ := line_pair_null hCC ha hb
  have hz₂ := line_pair_null hCC hc hd
  have hN₁ : N₁ ⊆ˢ prod X X := product_subset h₁ hH
  have hN₂ : N₂ ⊆ˢ prod X X := product_subset hW h₂
  have hN : N ⊆ˢ prod X X := fun x hx => (mem_binUnion.mp hx).elim (hN₁ x) (hN₂ x)
  have hv₁ : value planeOuterMeasure N₁ = realZero :=
    null_rectangle_product hCC h₁ hH (hz₁.symm ▸ real_zero_one_mem.1) hHfin (Or.inl hz₁)
  have hv₂ : value planeOuterMeasure N₂ = realZero :=
    null_rectangle_product hCC hW h₂ hWfin (hz₂.symm ▸ real_zero_one_mem.1) (Or.inr hz₂)
  have hm := planeOuter_isOuterMeasure (V := V) hCC
  have hNz : value planeOuterMeasure N = realZero := (hm.union_null hN₁ hN₂ hv₂).trans hv₁
  have hKO (p : V) (hp : p ∈ˢ K) (hn : ¬ p ∈ˢ N) : p ∈ˢ O := by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    have hxne : ¬ x ∈ˢ upair a b := fun h => hn (mem_binUnion.mpr (Or.inl (kpair_mem_prod.mpr ⟨h, hy⟩)))
    have hyne : ¬ y ∈ˢ upair c d := fun h => hn (mem_binUnion.mpr (Or.inr (kpair_mem_prod.mpr ⟨hx, h⟩)))
    obtain ⟨hxR, hax, hxb⟩ := mem_closedOrderInterval.mp hx
    obtain ⟨hyR, hcy, hyd⟩ := mem_closedOrderInterval.mp hy
    exact kpair_mem_prod.mpr ⟨mem_orderInterval.mpr ⟨hxR,
      hax.resolve_right (fun he => hxne (mem_upair.mpr (Or.inl he.symm))),
      hxb.resolve_right (fun he => hxne (mem_upair.mpr (Or.inr he)))⟩, mem_orderInterval.mpr ⟨hyR,
      hcy.resolve_right (fun he => hyne (mem_upair.mpr (Or.inl he.symm))),
      hyd.resolve_right (fun he => hyne (mem_upair.mpr (Or.inr he)))⟩⟩
  have hOL : O ⊆ˢ L := product_subset (orderInterval_subset_halfOpen a b) (orderInterval_subset_halfOpen c d)
  have hLK : L ⊆ˢ K := product_subset (halfOpen_subset_closedInterval a b) (halfOpen_subset_closedInterval c d)
  have hAgree : ∀ x, x ∈ˢ prod X X → ¬ x ∈ˢ N → (x ∈ˢ L ↔ x ∈ˢ R) :=
    fun x _ hn => ⟨fun hx => hOR x (hKO x (hLK x hx) hn), fun hx => hOL x (hKO x (hRK x hx) hn)⟩
  let p := kpair (kpair a b) (kpair c d)
  have hp : p ∈ˢ (planeRectangleCodes : V) := kpair_mem_prod.mpr
    ⟨lebesgueIntervalCode_mem ha hb hab, lebesgueIntervalCode_mem hc hd hcd⟩
  have hpL : value planeCoverSets p = L := by
    rw [planeCoverSets_value hp]
    dsimp only [p]
    rw [pairFirst_kpair, pairSecond_kpair, lebesgueCoverSets_value ha hb hab, lebesgueCoverSets_value hc hd hcd]
  have hL := hpL ▸ plane_rectangle_measurable hCC hp
  have hRM := mem_caratheodorySets.mpr (hL.of_agree_off_null hm
    (Subset.trans hRK (product_subset hW hH)) hN hNz hAgree)
  refine ⟨hRM, ?_⟩
  have hEq := hm.eq_of_agree_off_null hL.1 (Subset.trans hRK (product_subset hW hH)) hN hNz hAgree
  have hA := planeOuter_rectangle hCC hp
  rw [hpL, planeCoverCosts_value hp] at hA
  dsimp only [p] at hA
  rw [pairFirst_kpair, pairSecond_kpair, lebesgueCoverCosts_value ha hb hab, lebesgueCoverCosts_value hc hd hcd] at hA
  change value (caratheodoryMeasure planeOuterMeasure (prod X X)) R = _
  rw [caratheodoryMeasure_value hm hRM, ← hEq, hA]

end Jech.Chapter11
