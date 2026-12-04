import Jech.Chapter11.FiniteEuclideanLebesgue
import Jech.Chapter11.FubiniNullSections

/-!
# Exact volume of finite Euclidean rectangles

In dimension one a countable rectangle cover projects to an interval
cover of the same total cost. At each later stage a rectangle is the
product of its base rectangle and its last-coordinate interval. At
every point of the base, a cover of the product supplies a cover of
this interval by the vertical sides that pass through the point.

The countable weighted threshold bound applies to the previously
constructed finite-dimensional base measure. The induction hypothesis
identifies its values on base rectangles with their finite volumes.
A threshold just below the height rules out any total cover cost
strictly below the rectangle's volume.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
  Jech.Chapter04 Jech.Chapter10

universe u
variable {V : Type u} [SetTheory V]

private theorem boxValue {n p : V} (hp : p ∈ˢ finiteRectangleCodes n) :
    value (finiteRectangleCoverSets n) p = finiteRectangle n p := value_graph_on _ _ hp

private theorem boxCost {n p : V} (hp : p ∈ˢ finiteRectangleCodes n) :
    value (finiteRectangleCoverCosts n) p = finiteRectangleVolume n p := value_graph_on _ _ hp

private theorem box_succ (p : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    finiteRectangle (vsucc n) p = prod (finiteRectangle n p) (value lebesgueCoverSets (value p n)) :=
  finiteCartesian_succ _ hn

private theorem lower_of_cover_costs {n p : V} (hn : n ∈ˢ (omega : V)) (hp : p ∈ˢ finiteRectangleCodes n)
    (hcost : ∀ F, IsFunctionFrom F omega (finiteRectangleCodes n) →
      finiteRectangle n p ⊆ˢ coverUnion (finiteRectangleCoverSets n) F →
        finiteRectangleVolume n p ⊆ˢ coverCost (finiteRectangleCoverCosts n) F) :
    finiteRectangleVolume n p ⊆ˢ value (finiteRectangleOuterMeasure n) (finiteRectangle n p) := by
  have hs := function_value_mem (finiteRectangleCoverSets_function hn) hp
  have hv := function_value_mem (finiteRectangleCoverCosts_function hn) hp
  rw [boxValue hp] at hs
  rw [boxCost hp] at hv
  rw [finiteRectangleOuterMeasure, coverOuterMeasure, value_graph_on _ _ hs]
  apply subset_ennInf hv
  intro c hc
  obtain ⟨F, hF, rfl⟩ := mem_image.mp hc
  obtain ⟨hF, hCov⟩ := mem_outerCovers.mp hF
  exact hcost F hF hCov

private theorem firstVolume (p : V) (hp : p ∈ˢ finiteRectangleCodes (vsucc empty)) :
    finiteRectangleVolume (vsucc empty) p = value lebesgueCoverCosts (value p empty) := by
  have hc := function_value_mem (mem_functionSet.mp hp) (self_mem_vsucc empty)
  have hr := intervalCost_real hc
  rw [finiteRectangleVolume_succ _ empty_mem_omega, finiteRectangleVolume_zero, realMul_comm real_zero_one_mem.2 hr,
    realMul_one hr]

private theorem firstBox_cover_cost_ge (hCC : CountableChoice V) {p F : V}
    (hp : p ∈ˢ finiteRectangleCodes (vsucc empty)) (hF : IsFunctionFrom F omega (finiteRectangleCodes (vsucc empty)))
    (hCover : finiteRectangle (vsucc empty) p ⊆ˢ coverUnion (finiteRectangleCoverSets (vsucc empty)) F) :
    finiteRectangleVolume (vsucc empty) p ⊆ˢ coverCost (finiteRectangleCoverCosts (vsucc empty)) F := by
  let J := value lebesgueCoverSets (value p empty)
  let u : V := baireExtend empty empty
  let G := graph (omega : V) (fun i => value (value F i) empty)
  have hk := function_value_mem (mem_functionSet.mp hp) (self_mem_vsucc empty)
  have hCode (i : V) (hi : i ∈ˢ (omega : V)) : value (value F i) empty ∈ˢ lebesgueIntervalCodes :=
    function_value_mem (mem_functionSet.mp (function_value_mem hF hi)) (self_mem_vsucc empty)
  have hG : IsFunctionFrom G omega lebesgueIntervalCodes := graph_isFunctionFrom hCode
  have hCov : J ⊆ˢ coverUnion lebesgueCoverSets G := by
    intro y hy
    have hxy : kpair u y ∈ˢ finiteRectangle (vsucc empty) p := by
      rw [box_succ _ empty_mem_omega, finiteRectangle, finiteCartesian_zero]
      exact kpair_mem_prod.mpr ⟨mem_sing.mpr rfl, hy⟩
    obtain ⟨i, hi, hxy'⟩ := mem_coverUnion.mp (hCover _ hxy)
    rw [boxValue (function_value_mem hF hi), box_succ _ empty_mem_omega] at hxy'
    apply mem_coverUnion.mpr
    refine ⟨i, hi, ?_⟩
    rw [show value G i = value (value F i) empty from value_graph_on _ _ hi]
    exact (kpair_mem_prod.mp hxy').2
  have he : coverCost lebesgueCoverCosts G = coverCost (finiteRectangleCoverCosts (vsucc empty)) F := by
    apply ennSum_congr
      (graph_isFunctionFrom (fun _ hi => function_value_mem lebesgueCoverCosts_function (function_value_mem hG hi)))
      (graph_isFunctionFrom (fun _ hi => function_value_mem (finiteRectangleCoverCosts_function (vsucc_mem_omega empty_mem_omega))
        (function_value_mem hF hi)))
    intro i hi
    rw [show value (graph omega (fun j => value lebesgueCoverCosts (value G j))) i =
      value lebesgueCoverCosts (value G i) from value_graph_on _ _ hi,
      show value (graph omega (fun j => value (finiteRectangleCoverCosts (vsucc empty)) (value F j))) i =
        value (finiteRectangleCoverCosts (vsucc empty)) (value F i) from value_graph_on _ _ hi,
      boxCost (function_value_mem hF hi), firstVolume _ (function_value_mem hF hi),
      show value G i = value (value F i) empty from value_graph_on _ _ hi]
  have h := coverOuterValue_le_cover lebesgueCoverCosts_function (mem_outerCovers.mpr ⟨hG, hCov⟩)
  have hJ := function_value_mem lebesgueCoverSets_function hk
  have hv : value lebesgueOuterMeasure J = coverOuterValue lebesgueCoverSets lebesgueCoverCosts
      lebesgueIntervalCodes J := value_graph_on _ _ hJ
  rw [← hv, (intervalCode_measure hCC hk).2.1, ← firstVolume p hp, he] at h
  exact h

private noncomputable def boxBases (n F : V) : V := graph omega (fun i => finiteRectangle n (value F i))

private noncomputable def boxHeights (n F : V) : V :=
  graph omega (fun i => value lebesgueCoverCosts (value (value F i) n))

private theorem finiteVertical_cover_bound (hCC : CountableChoice V) {n A F x : V}
    (hn : n ∈ˢ (omega : V)) (hF : IsFunctionFrom F omega (finiteRectangleCodes (vsucc n)))
    (hCover : A ⊆ˢ coverUnion (finiteRectangleCoverSets (vsucc n)) F) :
    value lebesgueOuterMeasure (verticalSection realSet A x) ⊆ˢ
      ennSum (rectangleRowWeights (boxBases n F) (boxHeights n F) x) := by
  classical
  let H := boxBases n F
  let W := boxHeights n F
  let S := graph (omega : V) (fun i => if x ∈ˢ value H i
    then value lebesgueCoverSets (value (value F i) n) else empty)
  have hm := lebesgueOuter_isOuterMeasure (V := V) hCC
  have hp (i : V) (hi : i ∈ˢ (omega : V)) : value (value F i) n ∈ˢ lebesgueIntervalCodes :=
    function_value_mem (mem_functionSet.mp (function_value_mem hF hi)) (self_mem_vsucc n)
  have hS : IsFunctionFrom S omega (power realSet) := by
    apply graph_isFunctionFrom
    intro i hi
    by_cases hx : x ∈ˢ value H i
    · rw [ite_eq_left hx]
      exact function_value_mem lebesgueCoverSets_function (hp i hi)
    · rw [ite_eq_right hx]
      exact mem_power.mpr (empty_subset _)
  have hcover : verticalSection realSet A x ⊆ˢ sUnion (ran S) := by
    intro y hy
    obtain ⟨_, hxy⟩ := mem_verticalSection.mp hy
    obtain ⟨i, hi, hxyD⟩ := mem_coverUnion.mp (hCover _ hxy)
    rw [boxValue (function_value_mem hF hi), box_succ _ hn] at hxyD
    obtain ⟨hx, hy⟩ := kpair_mem_prod.mp hxyD
    have hx' : x ∈ˢ value H i :=
      (show value H i = _ from value_graph_on _ _ hi).symm ▸ hx
    have he : value S i = value lebesgueCoverSets (value (value F i) n) := by
      rw [value_graph_on _ _ hi, ite_eq_left hx']
    exact mem_sUnion.mpr ⟨_, value_mem_ran hS.1 (hS.2.1.symm ▸ hi), he.symm ▸ hy⟩
  have hterms (i : V) (hi : i ∈ˢ (omega : V)) : value lebesgueOuterMeasure (value S i) =
      value (rectangleRowWeights H W x) i := by
    rw [value_graph_on _ _ hi, rectangleRowWeights, value_graph_on _ _ hi]
    by_cases hx : x ∈ˢ value H i
    · rw [ite_eq_left hx, ite_eq_left hx,
        show value W i = value lebesgueCoverCosts (value (value F i) n) from value_graph_on _ _ hi]
      exact (intervalCode_measure hCC (hp i hi)).2.1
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

private theorem realMul_cancel_denominator {a b : V} (ha : a ∈ˢ (realSet : V))
    (hb : b ∈ˢ realSet) (hbne : b ≠ realZero) : realMul b (realMul a (realInv b)) = a := by
  have hInv := realInv_mem_realSet hb
  rw [realMul_comm hb (realMul_mem_realSet ha hInv), realMul_assoc ha hInv hb,
    realMul_comm hInv hb, realMul_inv_cancel hb hbne, realMul_one ha]

private theorem weighted_rectangles_lower {m M X H W C I h : V}
    (hm : IsMeasureOn m M X) (hI : I ∈ˢ M) (hw : value m I ∈ˢ realSet)
    (hh : h ∈ˢ realSet) (hh0 : realZero ⊆ˢ h)
    (hH : IsFunctionFrom H omega M) (hHfin : ∀ i, i ∈ˢ (omega : V) → value m (value H i) ∈ˢ realSet)
    (hW : IsFunctionFrom W omega realSet) (hW0 : ∀ i, i ∈ˢ (omega : V) → realZero ⊆ˢ value W i)
    (hC : ∀ i, i ∈ˢ (omega : V) → realMul (value m (value H i)) (value W i) ⊆ˢ value C i)
    (hc : IsFunctionFrom C omega ennrealSet)
    (hrows : ∀ x, x ∈ˢ I → h ⊆ˢ ennSum (rectangleRowWeights H W x)) :
    realMul (value m I) h ⊆ˢ ennSum C := by
  classical
  let w := value m I
  let cost := ennSum C
  have hw0 := enn_nonnegative (function_value_mem hm.function hI)
  have hwR := realMul_mem_realSet hw hh
  have harea : realMul w h ∈ˢ ennrealSet := mem_ennrealSet.mpr (Or.inl ⟨hwR, realMul_nonnegative hw hh hw0 hh0⟩)
  have hcost := ennSum_mem hc
  change realMul w h ⊆ˢ cost
  apply Classical.byContradiction
  intro hn
  have hlt : RealLT cost (realMul w h) := by
    refine ⟨(enn_subset_total harea hcost).resolve_left hn, ?_⟩
    intro he
    exact hn (he ▸ Subset.refl _)
  have hcostR := enn_finite_of_subset_real hcost hwR hlt.1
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
  have hcR := realMul_mem_realSet hcostR (realInv_mem_realSet ht)
  have hc0 := realMul_nonnegative hcostR (realInv_mem_realSet ht)
    (enn_nonnegative hcost) (realInv_pos ht htpos).1
  have htc : realMul t c = cost := realMul_cancel_denominator hcostR ht htpos.2.symm
  have hcw : RealLT c w := by
    apply (realMul_lt_mul_left_iff ht hcR hw htpos).mp
    rw [htc, realMul_comm ht hw]
    exact hwt
  have hbudget : ennSum C ⊆ˢ realMul t c := by
    rw [htc]
    exact Subset.refl _
  obtain ⟨hM, hbound⟩ := rectangle_countable_threshold_bound hm hH hHfin hW hW0 hC ht htpos hcR hc0 hbudget
  have hIJ : I ⊆ˢ rectangleSeriesThreshold X H W t := by
    intro x hx
    exact mem_sep.mpr ⟨hm.sigmaAlgebra.toIsSetAlgebra.member_subset hI x hx,
      RealLT.of_lt_of_subset hth (hrows x hx)⟩
  have hle := Subset.trans (measure_monotone hm hI hM hIJ) hbound
  exact hcw.2 (Subset.antisymm hcw.1 hle)

private theorem prefixBox {n p : V} (hp : p ∈ˢ finiteRectangleCodes (vsucc n)) :
    restrict p n ∈ˢ finiteRectangleCodes n :=
  mem_functionSet.mpr (restrict_functionFrom (mem_functionSet.mp hp) (fun _ hi => mem_vsucc.mpr (Or.inl hi)))

private theorem prefixBox_values {n p i : V} (hp : p ∈ˢ finiteRectangleCodes (vsucc n)) (hi : i ∈ˢ n) :
    value (restrict p n) i = value p i := by
  have hf := mem_functionSet.mp hp
  exact value_restrict hf.1 (hf.2.1.symm ▸ mem_vsucc.mpr (Or.inl hi)) hi

private theorem prefixBox_set {n p : V} (hn : n ∈ˢ (omega : V)) (hp : p ∈ˢ finiteRectangleCodes (vsucc n)) :
    finiteRectangle n (restrict p n) = finiteRectangle n p := by
  apply finiteCartesian_congr hn
  intro i hi
  rw [prefixBox_values hp hi]

private theorem prefixBox_volume {n p : V} (hn : n ∈ˢ (omega : V)) (hp : p ∈ˢ finiteRectangleCodes (vsucc n)) :
    finiteRectangleVolume n (restrict p n) = finiteRectangleVolume n p :=
  finiteRectangleVolume_congr hn (fun _ hi => prefixBox_values hp hi)

private theorem successorBox_cover_cost_ge (hCC : CountableChoice V) {n p F : V}
    (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty)
    (hCal : ∀ q, q ∈ˢ finiteRectangleCodes n →
      value (finiteRectangleOuterMeasure n) (finiteRectangle n q) = finiteRectangleVolume n q)
    (hp : p ∈ˢ finiteRectangleCodes (vsucc n)) (hF : IsFunctionFrom F omega (finiteRectangleCodes (vsucc n)))
    (hCover : finiteRectangle (vsucc n) p ⊆ˢ coverUnion (finiteRectangleCoverSets (vsucc n)) F) :
    finiteRectangleVolume (vsucc n) p ⊆ˢ coverCost (finiteRectangleCoverCosts (vsucc n)) F := by
  let H := boxBases n F
  let W := boxHeights n F
  let C := graph (omega : V) (fun i => value (finiteRectangleCoverCosts (vsucc n)) (value F i))
  let I := finiteRectangle n p
  let J := value lebesgueCoverSets (value p n)
  let h := value lebesgueCoverCosts (value p n)
  have hm := (finiteEuclidean_completeMeasure hCC hn hn0).1
  have ho := finiteRectangleOuter_isOuterMeasure hCC hn hn0
  have hmeas {q : V} (hq : q ∈ˢ finiteRectangleCodes (vsucc n)) : finiteRectangle n q ∈ˢ finiteEuclideanMeasurableSets n := by
    rw [← prefixBox_set hn hq]
    exact mem_caratheodorySets.mpr (finiteRectangle_measurable hCC hn hn0 (prefixBox hq))
  have hmeasure {q : V} (hq : q ∈ˢ finiteRectangleCodes (vsucc n)) :
      value (finiteEuclideanLebesgueMeasure n) (finiteRectangle n q) = finiteRectangleVolume n q := by
    rw [finiteEuclideanLebesgueMeasure, caratheodoryMeasure_value ho (hmeas hq), ← prefixBox_set hn hq,
      hCal _ (prefixBox hq), prefixBox_volume hn hq]
  have hwR {q : V} (hq : q ∈ˢ finiteRectangleCodes (vsucc n)) : finiteRectangleVolume n q ∈ˢ realSet :=
    (finiteRectangleVolume_valid hn (fun i hi => function_value_mem (mem_functionSet.mp hq) (mem_vsucc.mpr (Or.inl hi)))).1
  have hhvalid {q : V} (hq : q ∈ˢ finiteRectangleCodes (vsucc n)) : value q n ∈ˢ lebesgueIntervalCodes :=
    function_value_mem (mem_functionSet.mp hq) (self_mem_vsucc n)
  have hH : IsFunctionFrom H omega (finiteEuclideanMeasurableSets n) :=
    graph_isFunctionFrom (fun i hi => hmeas (function_value_mem hF hi))
  have hHfin (i : V) (hi : i ∈ˢ (omega : V)) : value (finiteEuclideanLebesgueMeasure n) (value H i) ∈ˢ realSet := by
    rw [show value H i = finiteRectangle n (value F i) from value_graph_on _ _ hi,
      hmeasure (function_value_mem hF hi)]
    exact hwR (function_value_mem hF hi)
  have hW : IsFunctionFrom W omega realSet := graph_isFunctionFrom
    (fun i hi => intervalCost_real (hhvalid (function_value_mem hF hi)))
  have hW0 (i : V) (hi : i ∈ˢ (omega : V)) : realZero ⊆ˢ value W i := by
    rw [show value W i = value lebesgueCoverCosts (value (value F i) n) from value_graph_on _ _ hi]
    exact enn_nonnegative (function_value_mem lebesgueCoverCosts_function (hhvalid (function_value_mem hF hi)))
  have hC (i : V) (hi : i ∈ˢ (omega : V)) :
      realMul (value (finiteEuclideanLebesgueMeasure n) (value H i)) (value W i) ⊆ˢ value C i := by
    have hp' := function_value_mem hF hi
    rw [show value H i = finiteRectangle n (value F i) from value_graph_on _ _ hi,
      show value W i = value lebesgueCoverCosts (value (value F i) n) from value_graph_on _ _ hi,
      show value C i = value (finiteRectangleCoverCosts (vsucc n)) (value F i) from value_graph_on _ _ hi,
      hmeasure hp', boxCost hp', finiteRectangleVolume_succ _ hn]
    exact Subset.refl _
  have hCfun : IsFunctionFrom C omega ennrealSet := graph_isFunctionFrom (fun _ hi =>
    function_value_mem (finiteRectangleCoverCosts_function (vsucc_mem_omega hn)) (function_value_mem hF hi))
  have hrows (x : V) (hx : x ∈ˢ I) : h ⊆ˢ ennSum (rectangleRowWeights H W x) := by
    have hJS : J ⊆ˢ verticalSection realSet (finiteRectangle (vsucc n) p) x := by
      intro y hy
      refine mem_verticalSection.mpr ⟨mem_power.mp (function_value_mem lebesgueCoverSets_function (hhvalid hp)) y hy, ?_⟩
      rw [box_succ _ hn]
      exact kpair_mem_prod.mpr ⟨hx, hy⟩
    have hbase := (lebesgueOuter_isOuterMeasure (V := V) hCC).monotone _ _
      (mem_power.mp (function_value_mem lebesgueCoverSets_function (hhvalid hp))) sep_subset hJS
    rw [(intervalCode_measure hCC (hhvalid hp)).2.1] at hbase
    exact Subset.trans hbase (finiteVertical_cover_bound hCC hn hF hCover)
  have hw : value (finiteEuclideanLebesgueMeasure n) I ∈ˢ realSet := by
    change value (finiteEuclideanLebesgueMeasure n) (finiteRectangle n p) ∈ˢ realSet
    rw [hmeasure hp]
    exact hwR hp
  have hle := weighted_rectangles_lower hm (hmeas hp) hw (intervalCost_real (hhvalid hp))
    (enn_nonnegative (function_value_mem lebesgueCoverCosts_function (hhvalid hp))) hH hHfin hW hW0 hC hCfun hrows
  change realMul (value (finiteEuclideanLebesgueMeasure n) (finiteRectangle n p)) h ⊆ˢ
    coverCost (finiteRectangleCoverCosts (vsucc n)) F at hle
  rw [hmeasure hp, ← finiteRectangleVolume_succ p hn] at hle
  exact hle

/-- **Source:** Jech, Chapter 11, exact Euclidean volume in (11.15)(i), p. 147.
**Statement:** In every positive finite dimension, the rectangle outer measure equals the assigned volume on every half-open rectangle.
**Proof:** A single rectangle covers itself. For the reverse bound, project to interval covers in dimension one and induct on the dimension
using the weighted threshold bound in the last coordinate.
**Formalization:** The actual rectangle code is a function on the dimension ordinal and its volume is the internal finite product of lengths. -/
theorem finiteRectangleOuter_volume (hCC : CountableChoice V) {n p : V}
    (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) (hp : p ∈ˢ finiteRectangleCodes n) :
    value (finiteRectangleOuterMeasure n) (finiteRectangle n p) = finiteRectangleVolume n p := by
  apply natural_induction (fun n => n ≠ empty → ∀ p, p ∈ˢ finiteRectangleCodes n →
    value (finiteRectangleOuterMeasure n) (finiteRectangle n p) = finiteRectangleVolume n p) ?_ ?_ hn hn0 p hp
  · intro hn0
    exact (hn0 rfl).elim
  · intro n hn ih hne p hp
    apply Subset.antisymm (finiteRectangleOuter_le_volume (vsucc_mem_omega hn) hne hp)
    apply lower_of_cover_costs (vsucc_mem_omega hn) hp
    by_cases hn0 : n = empty
    · subst n
      exact fun _ hF hCover => firstBox_cover_cost_ge hCC hp hF hCover
    · exact fun _ hF hCover => successorBox_cover_cost_ge hCC hn hn0 (ih hn0) hp hF hCover

/-- **Source:** Jech, Chapter 11, exact Euclidean rectangle measure in (11.15)(i), p. 147.
**Statement:** The finite-dimensional Lebesgue measure of a half-open rectangle equals the product of the side lengths.
**Proof:** The rectangle is measurable, and the measure agrees with its calibrated outer value.
**Formalization:** Both the measure and the volume are values of actual graphs on the finite Euclidean product. -/
theorem finiteEuclidean_rectangle_volume (hCC : CountableChoice V) {n p : V}
    (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) (hp : p ∈ˢ finiteRectangleCodes n) :
    value (finiteEuclideanLebesgueMeasure n) (finiteRectangle n p) = finiteRectangleVolume n p := by
  have hm := finiteRectangleOuter_isOuterMeasure hCC hn hn0
  have hM := mem_caratheodorySets.mpr (finiteRectangle_measurable hCC hn hn0 hp)
  exact (caratheodoryMeasure_value hm hM).trans (finiteRectangleOuter_volume hCC hn hn0 hp)

end Jech.Chapter11
