import Jech.Chapter11.OpenCoverApproximation
import Jech.Chapter11.CompactProducts
import Jech.Chapter04.IntervalCompactness
import Jech.Chapter04.CompactHomeomorphisms
import Jech.Chapter04.CantorBendixson
import Jech.Chapter04.RealOrdinalNaturalGraphs
import Jech.Chapter10.MeasureContinuity

/-!
# Positive compact subsets of the plane

Countably many bounded closed rectangles cover the plane. Each has
finite outer value since it lies in a larger half-open rectangle.
A positive measurable set therefore has positive intersection with
at least one compact rectangle.

Within that rectangle, the complement of the measurable set has
strictly smaller measure than the rectangle. Enclose the complement
in an open set whose outer value is still smaller than the rectangle's
value. Removing this open set leaves a compact positive subset of the
original measurable set.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
  Jech.Chapter04 Jech.Chapter05 Jech.Chapter10

universe u
variable {V : Type u} [SetTheory V]

private noncomputable abbrev planeT := productTopology realTopology (realSet : V) realTopology realSet
private noncomputable abbrev planeX := prod (realSet : V) realSet

private theorem plane_hausdorff : IsHausdorffSpace (planeT (V := V)) (planeX (V := V)) := by
  change IsHausdorffSpace (productTopology realTopology (realSet : V) realTopology realSet)
    (prod realSet realSet)
  rw [← realMetric_topology, ← productMetric_topology real_metric real_metric]
  exact metricTopology_hausdorff (productMetric_isMetric real_metric real_metric)

private noncomputable def closedCodeInterval (p : V) : V :=
  closedOrderInterval RealLT realSet (pairFirst p) (pairSecond p)

private noncomputable def closedCodeBox (p : V) : V :=
  prod (closedCodeInterval (pairFirst p)) (closedCodeInterval (pairSecond p))

private theorem interval_subset_closedCode {p : V} (hp : p ∈ˢ lebesgueIntervalCodes) :
    value lebesgueCoverSets p ⊆ˢ closedCodeInterval p := by
  rw [show value lebesgueCoverSets p =
    halfOpenRealInterval (pairFirst p) (pairSecond p) from value_graph_on _ _ hp]
  intro x hx
  obtain ⟨hxR, hax, hxb⟩ := mem_halfOpenRealInterval.mp hx
  have hs := lebesgueIntervalCode_spec hp
  have hle : OrderLE RealLT (pairFirst p) x := by
    by_cases he : pairFirst p = x
    · exact Or.inr he
    · exact Or.inl ⟨hax, he⟩
  exact mem_closedOrderInterval.mpr ⟨hxR, hle, Or.inl hxb⟩

private theorem planeBox_finite (hCC : CountableChoice V) {p : V} (hp : p ∈ˢ planeRectangleCodes) :
    value planeOuterMeasure (closedCodeBox p) ∈ˢ (realSet : V) := by
  obtain ⟨hk, hl, _⟩ := prod_coordinates hp
  let k := pairFirst p
  let l := pairSecond p
  obtain ⟨ha, hb, hab, _⟩ := lebesgueIntervalCode_spec hk
  obtain ⟨hc, hd, hcd, _⟩ := lebesgueIntervalCode_spec hl
  obtain ⟨b', hb', hbb'⟩ := real_noEndpoints.above (pairSecond k) hb
  obtain ⟨d', hd', hdd'⟩ := real_noEndpoints.above (pairSecond l) hd
  have hab' := Subset.trans hab hbb'.1
  have hcd' := Subset.trans hcd hdd'.1
  let q := kpair (kpair (pairFirst k) b') (kpair (pairFirst l) d')
  have hq : q ∈ˢ planeRectangleCodes := kpair_mem_prod.mpr
    ⟨lebesgueIntervalCode_mem ha hb' hab', lebesgueIntervalCode_mem hc hd' hcd'⟩
  have hsub : closedCodeBox p ⊆ˢ value planeCoverSets q := by
    rw [planeCoverSets_value hq]
    dsimp only [q]
    rw [pairFirst_kpair, pairSecond_kpair, lebesgueCoverSets_value ha hb' hab',
      lebesgueCoverSets_value hc hd' hcd']
    apply product_subset
    · intro x hx
      obtain ⟨hxR, hax, hxb⟩ := mem_closedOrderInterval.mp hx
      have hax' : pairFirst k ⊆ˢ x := hax.elim (·.1) (fun he => he ▸ Subset.refl _)
      have hxb' : x ⊆ˢ pairSecond k := hxb.elim (·.1) (fun he => he ▸ Subset.refl _)
      exact mem_halfOpenRealInterval.mpr ⟨hxR, hax', RealLT.of_subset_of_lt hxb' hbb'⟩
    · intro y hy
      obtain ⟨hyR, hcy, hyd⟩ := mem_closedOrderInterval.mp hy
      have hcy' : pairFirst l ⊆ˢ y := hcy.elim (·.1) (fun he => he ▸ Subset.refl _)
      have hyd' : y ⊆ˢ pairSecond l := hyd.elim (·.1) (fun he => he ▸ Subset.refl _)
      exact mem_halfOpenRealInterval.mpr ⟨hyR, hcy', RealLT.of_subset_of_lt hyd' hdd'⟩
  have hμ := planeOuter_isOuterMeasure (V := V) hCC
  have hx := mem_power.mp (function_value_mem planeCoverSets_function hq)
  have hpx := Subset.trans hsub hx
  exact enn_finite_of_subset_real (hμ.value_mem hpx) (planeCoverCost_real hq)
    (Subset.trans (hμ.monotone _ _ hpx hx hsub) (planeOuter_le_rectangle hq))

/-- **Source:** Jech, Chapter 11, compact approximation for plane measurable sets in (11.15)(vi), p.147.
**Statement:** Each measurable plane set of nonzero outer value contains a compact subset of nonzero outer value
inside a product of two finite-length closed real intervals.
**Proof:** Find a positive portion in a bounded compact rectangle. Enclose its complement inside that rectangle
in an open set whose outer value remains strictly below the rectangle's value. The remaining closed portion is compact and positive.
**Formalization:** The compact subset and its bounding intervals are actual set witnesses. Their values use the
constructed rectangle outer measure and the line interval outer measure. -/
theorem plane_positive_measurable_contains_compact {A : V}
    (hAC : AxiomOfChoice V) (hCC : CountableChoice V) (hA : A ∈ˢ (planeMeasurableSets : V))
    (hpos : value planeOuterMeasure A ≠ realZero) :
    ∃ K W H, IsCompactSet (productTopology realTopology realSet realTopology realSet) (prod realSet realSet) K ∧
      K ⊆ˢ A ∧ K ⊆ˢ prod W H ∧ W ⊆ˢ realSet ∧ H ⊆ˢ realSet ∧
      value lebesgueOuterMeasure W ∈ˢ realSet ∧ value lebesgueOuterMeasure H ∈ˢ realSet ∧
      value planeOuterMeasure K ≠ realZero := by
  classical
  let μ := (planeOuterMeasure : V)
  have hm := planeOuter_isOuterMeasure (V := V) hCC
  have hTop := productTopology_isTopology (real_topology (V := V)) real_topology
  have hACM := mem_caratheodorySets.mp hA
  have hne : ∃ p, p ∈ˢ (rationalRectangleCodes : V) := by
    have hz := (real_zero_one_mem (V := V)).1
    obtain ⟨p, hp, _, _⟩ := plane_open_rational_rectangle hTop.whole_mem
      (kpair_mem_prod.mpr ⟨hz, hz⟩)
    exact ⟨p, hp⟩
  obtain ⟨e, he⟩ := projectsOnto_of_cardinalLE rationalRectangleCodes_countable.cardinalLE hne
  let F := graph (omega : V) (fun n => inter (closedCodeBox (value e n)) A)
  have hF : IsFunctionFrom F omega (power (planeX (V := V))) :=
    graph_isFunctionFrom (fun _ _ => mem_power.mpr (Subset.trans (inter_subset_right _ _) hACM.1))
  have hAF : A ⊆ˢ sUnion (ran F) := by
    intro x hx
    obtain ⟨p, hp, hxp, _⟩ := plane_open_rational_rectangle hTop.whole_mem (hACM.1 x hx)
    obtain ⟨n, hn, hv⟩ := surjection_value_surjective he hp
    have hp' := rationalRectangleCodes_subset _ hp
    have hxb : x ∈ˢ closedCodeBox p := by
      rw [planeCoverSets_value hp'] at hxp
      have hpc := prod_coordinates hp'
      exact product_subset (interval_subset_closedCode hpc.1) (interval_subset_closedCode hpc.2.1) x hxp
    apply (mem_sequenceSup hF.1).mpr
    refine ⟨n, hF.2.1.symm ▸ hn, ?_⟩
    rw [value_graph_on _ _ hn, hv]
    exact mem_inter.mpr ⟨hxb, hx⟩
  have hsome : ∃ n, n ∈ˢ (omega : V) ∧ value μ (value F n) ≠ realZero := by
    apply Classical.byContradiction
    intro hn
    let G := graph (omega : V) (fun n => value μ (value F n))
    have hG : IsFunctionFrom G omega ennrealSet := hm.sequence_function hF
    have hzero : ennSum G = realZero := (ennSum_eq_zero_iff hG).mpr (by
      intro n hnω
      rw [value_graph_on _ _ hnω]
      exact Classical.byContradiction (fun h => hn ⟨n, hnω, h⟩))
    have hle := hm.countable_subadd F hF
    change value μ (sUnion (ran F)) ⊆ˢ ennSum G at hle
    rw [hzero] at hle
    exact hpos (Subset.antisymm
      (Subset.trans (hm.monotone _ _ hACM.1 (setSequenceUnion_subset hF) hAF) hle)
      (enn_nonnegative (hm.value_mem hACM.1)))
  obtain ⟨n, hn, hnpos⟩ := hsome
  let p := value e n
  have hp := rationalRectangleCodes_subset _ (function_value_mem he.1 hn)
  let W := closedCodeInterval (pairFirst p)
  let H := closedCodeInterval (pairSecond p)
  let B := prod W H
  have hparts := prod_coordinates hp
  have hw := lebesgueIntervalCode_spec hparts.1
  have hh := lebesgueIntervalCode_spec hparts.2.1
  have hW : IsCompactSet realTopology realSet W := real_closedInterval_compact hw.1 hw.2.1
  have hH : IsCompactSet realTopology realSet H := real_closedInterval_compact hh.1 hh.2.1
  have hB : IsCompactSet (planeT (V := V)) planeX B := compact_product hAC real_topology hW hH
  have hBR : value μ B ∈ˢ (realSet : V) := planeBox_finite hCC hp
  let D := diff B A
  have hD : D ⊆ˢ (planeX (V := V)) := fun x hx => hB.1 x (mem_diff.mp hx).1
  have hDB : D ⊆ˢ B := fun x hx => (mem_diff.mp hx).1
  have hDR := enn_finite_of_subset_real (hm.value_mem hD) hBR
    (hm.monotone D B hD hB.1 hDB)
  have hEB : inter B A ⊆ˢ B := inter_subset_left _ _
  have hE := Subset.trans hEB hB.1
  have hER := enn_finite_of_subset_real (hm.value_mem hE) hBR
    (hm.monotone (inter B A) B hE hB.1 hEB)
  have hEpos : RealLT realZero (value μ (inter B A)) := by
    refine ⟨enn_nonnegative (hm.value_mem hE), fun heq => hnpos ?_⟩
    rw [value_graph_on _ _ hn]
    exact heq.symm
  have hsplit := hACM.2 B hB.1
  have hLt := realAdd_lt_add_right real_zero_one_mem.1 hER hDR hEpos
  rw [realZero_add hDR] at hLt
  change RealLT (value μ D) (ennAdd (value μ (inter B A)) (value μ D)) at hLt
  rw [← hsplit] at hLt
  obtain ⟨r, hr, hDr, hrB⟩ := real_dense.between hDR hBR hLt
  obtain ⟨U, hU, hDU, hUm⟩ := plane_outer_openUpper hCC hD hr hDr
  let K := diff B U
  have hBclosed := hB.closed_of_hausdorff hTop plane_hausdorff
  have hKe : K = inter B (diff planeX U) := by
    apply ext
    intro x
    change x ∈ˢ diff B U ↔ x ∈ˢ inter B (diff planeX U)
    simp only [mem_diff, mem_inter]
    exact ⟨fun h => ⟨h.1, hB.1 x h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hKclosed : IsClosed (planeT (V := V)) planeX K :=
    hKe.symm ▸ hTop.closed_inter hBclosed (hTop.closed_complement hU)
  have hKB : K ⊆ˢ B := fun x hx => (mem_diff.mp hx).1
  refine ⟨K, W, H, hB.closed_subset hKclosed hKB, ?_, hKB, hW.1, hH.1, ?_, ?_, ?_⟩
  · intro x hx
    apply Classical.byContradiction
    intro h
    exact (mem_diff.mp hx).2 (hDU x (mem_diff.mpr ⟨hKB x hx, h⟩))
  · change value lebesgueOuterMeasure (closedOrderInterval RealLT realSet
      (pairFirst (pairFirst p)) (pairSecond (pairFirst p))) ∈ˢ realSet
    rw [lebesgueOuter_closedInterval hCC hw.1 hw.2.1 hw.2.2.1]
    exact realSub_mem_realSet hw.2.1 hw.1
  · change value lebesgueOuterMeasure (closedOrderInterval RealLT realSet
      (pairFirst (pairSecond p)) (pairSecond (pairSecond p))) ∈ˢ realSet
    rw [lebesgueOuter_closedInterval hCC hh.1 hh.2.1 hh.2.2.1]
    exact realSub_mem_realSet hh.2.1 hh.1
  · intro hzero
    have hUM := mem_caratheodorySets.mp (plane_open_measurable hCC hU)
    have hmass := hUM.2 B hB.1
    change value μ B = ennAdd (value μ (inter B U)) (value μ K) at hmass
    change value μ K = realZero at hzero
    have hsub := inter_subset_right B U
    have hI := Subset.trans hsub hUM.1
    rw [hzero, ennAdd_zero (hm.value_mem hI)] at hmass
    have hle := Subset.trans (hm.monotone _ _ hI hUM.1 hsub) hUm
    rw [← hmass] at hle
    exact hrB.2 (Subset.antisymm hrB.1 hle)

private theorem orderLE_of_cut_subset {a b : V} (h : a ⊆ˢ b) : OrderLE RealLT a b := by
  by_cases he : a = b
  · exact Or.inr he
  · exact Or.inl ⟨h, he⟩

private theorem cut_subset_of_orderLE {a b : V} (h : OrderLE RealLT a b) : a ⊆ˢ b :=
  h.elim (·.1) (fun he => he ▸ Subset.refl _)

private theorem numeral_subset {n m : V} (hn : n ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V))
    (h : n ⊆ˢ m) : realOrdinalNat n ⊆ˢ realOrdinalNat m := by
  rcases (ordinal_natural hn).trichotomy (ordinal_natural hm) with hnm | he | hmn
  · exact ((realOrdinalNat_order_iff hn hm).mpr hnm).1
  · exact he ▸ Subset.refl _
  · exact ((ordinal_natural hm).not_mem_self (h _ hmn)).elim

private theorem minimumNumeral {n : V} (hn : n ∈ˢ (omega : V)) :
    realNeg (realOrdinalNat n) ⊆ˢ realOrdinalNat n := by
  have h0 : realZero ⊆ˢ realOrdinalNat n := by
    rw [← realOrdinalNat_zero]
    exact numeral_subset empty_mem_omega hn (empty_subset _)
  have hneg := realNeg_mono h0
  rw [realNeg_zero] at hneg
  exact Subset.trans hneg h0

private noncomputable def centeredInterval (n : V) : V :=
  closedOrderInterval RealLT realSet (realNeg (realOrdinalNat n)) (realOrdinalNat n)

private noncomputable def centeredBox (n : V) : V :=
  prod (centeredInterval n) (centeredInterval n)

private theorem centeredInterval_mono {n m : V} (hn : n ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V))
    (hnm : n ⊆ˢ m) : centeredInterval n ⊆ˢ centeredInterval m := by
  intro x hx
  obtain ⟨hxR, hl, hr⟩ := mem_closedOrderInterval.mp hx
  have hnm' := numeral_subset hn hm hnm
  exact mem_closedOrderInterval.mpr ⟨hxR,
    orderLE_of_cut_subset (Subset.trans (realNeg_mono hnm') (cut_subset_of_orderLE hl)),
    orderLE_of_cut_subset (Subset.trans (cut_subset_of_orderLE hr) hnm')⟩

private theorem centeredBox_compact (hAC : AxiomOfChoice V) {n : V} (hn : n ∈ˢ (omega : V)) :
    IsCompactSet (planeT (V := V)) planeX (centeredBox n) := by
  have h := real_closedInterval_compact (realNeg_mem_realSet (realOrdinalNat_mem hn))
    (realOrdinalNat_mem hn)
  exact compact_product hAC real_topology h h

private theorem centeredBox_finite (hCC : CountableChoice V) {n : V} (hn : n ∈ˢ (omega : V)) :
    value planeOuterMeasure (centeredBox n) ∈ˢ (realSet : V) := by
  let p := kpair (realNeg (realOrdinalNat n)) (realOrdinalNat n)
  have hp : p ∈ˢ lebesgueIntervalCodes := lebesgueIntervalCode_mem
    (realNeg_mem_realSet (realOrdinalNat_mem hn)) (realOrdinalNat_mem hn) (minimumNumeral hn)
  have h := planeBox_finite hCC (kpair_mem_prod.mpr ⟨hp, hp⟩ : kpair p p ∈ˢ planeRectangleCodes)
  simpa only [closedCodeBox, closedCodeInterval, centeredBox, centeredInterval, p, pairFirst_kpair,
    pairSecond_kpair] using h

private theorem commonNaturalBound {n m : V} (hn : n ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V)) :
    ∃ k, k ∈ˢ (omega : V) ∧ n ⊆ˢ k ∧ m ⊆ˢ k := by
  rcases (ordinal_natural hn).subset_total (ordinal_natural hm) with h | h
  · exact ⟨m, hm, h, Subset.refl _⟩
  · exact ⟨n, hn, Subset.refl _, h⟩

private theorem centeredInterval_exhaust {x : V} (hx : x ∈ˢ (realSet : V)) :
    ∃ n, n ∈ˢ (omega : V) ∧ x ∈ˢ centeredInterval n := by
  obtain ⟨i, hi, hxi⟩ := real_archimedean hx
  obtain ⟨j, hj, hxj⟩ := real_archimedean (realNeg_mem_realSet hx)
  rw [← realOrdinalNat_eq hi] at hxi
  rw [← realOrdinalNat_eq hj] at hxj
  obtain ⟨n, hn, hin, hjn⟩ := commonNaturalBound hi hj
  have hnneg := realNeg_mono (Subset.trans hxj.1 (numeral_subset hj hn hjn))
  rw [realNeg_neg hx] at hnneg
  exact ⟨n, hn, mem_closedOrderInterval.mpr ⟨hx, orderLE_of_cut_subset hnneg,
    orderLE_of_cut_subset (Subset.trans hxi.1 (numeral_subset hi hn hin))⟩⟩

private theorem centeredBox_exhaust {p : V} (hp : p ∈ˢ (planeX (V := V))) :
    ∃ n, n ∈ˢ (omega : V) ∧ p ∈ˢ centeredBox n := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
  obtain ⟨n, hn, hxn⟩ := centeredInterval_exhaust hx
  obtain ⟨m, hm, hym⟩ := centeredInterval_exhaust hy
  obtain ⟨k, hk, hnk, hmk⟩ := commonNaturalBound hn hm
  exact ⟨k, hk, kpair_mem_prod.mpr
    ⟨centeredInterval_mono hn hk hnk x hxn, centeredInterval_mono hm hk hmk y hym⟩⟩

private theorem compact_box_threshold {A B t : V} (hCC : CountableChoice V)
    (hA : A ∈ˢ (planeMeasurableSets : V)) (hB : IsCompactSet planeT planeX B)
    (hBR : value planeOuterMeasure B ∈ˢ (realSet : V)) (ht : t ∈ˢ (realSet : V))
    (ht0 : realZero ⊆ˢ t) (hlt : CutLT t (value planeOuterMeasure (inter B A))) :
    ∃ K, IsCompactSet planeT planeX K ∧ K ⊆ˢ A ∧ CutLT t (value planeOuterMeasure K) := by
  let μ := (planeOuterMeasure : V)
  let D := diff B A
  let E := inter B A
  have hm := planeOuter_isOuterMeasure (V := V) hCC
  have hTop := productTopology_isTopology (real_topology (V := V)) real_topology
  have hDB : D ⊆ˢ B := fun x hx => (mem_diff.mp hx).1
  have hD := Subset.trans hDB hB.1
  have hDR := enn_finite_of_subset_real (hm.value_mem hD) hBR (hm.monotone D B hD hB.1 hDB)
  have hEB : E ⊆ˢ B := inter_subset_left _ _
  have hE := Subset.trans hEB hB.1
  have hER := enn_finite_of_subset_real (hm.value_mem hE) hBR (hm.monotone E B hE hB.1 hEB)
  have hsplit : value μ B = realAdd (value μ E) (value μ D) :=
    (mem_caratheodorySets.mp hA).2 B hB.1
  let c := realSub (value μ B) t
  have hc := realSub_mem_realSet hBR ht
  have hct : realAdd c t = value μ B := realSub_add_cancel hBR ht
  have hDt : RealLT (realAdd (value μ D) t) (realAdd c t) := by
    rw [hct, hsplit, realAdd_comm (value μ D) t]
    exact realAdd_lt_add_right ht hER hDR hlt
  have hDc : RealLT (value μ D) c :=
    ⟨(realAdd_subset_iff hDR hc ht).mp hDt.1, fun he => hDt.2 (congrArg (fun x => realAdd x t) he)⟩
  obtain ⟨r, hr, hDr, hrc⟩ := real_dense.between hDR hc hDc
  obtain ⟨U, hU, hDU, hUm⟩ := plane_outer_openUpper hCC hD hr hDr
  let K := diff B U
  have hKB : K ⊆ˢ B := fun x hx => (mem_diff.mp hx).1
  have hK := Subset.trans hKB hB.1
  have hBclosed := hB.closed_of_hausdorff hTop plane_hausdorff
  have hKe : K = inter B (diff planeX U) := by
    apply ext
    intro x
    change x ∈ˢ diff B U ↔ x ∈ˢ inter B (diff planeX U)
    simp only [mem_diff, mem_inter]
    exact ⟨fun h => ⟨h.1, hB.1 x h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hKclosed : IsClosed planeT planeX K :=
    hKe.symm ▸ hTop.closed_inter hBclosed (hTop.closed_complement hU)
  refine ⟨K, hB.closed_subset hKclosed hKB, ?_, ?_⟩
  · intro x hx
    apply Classical.byContradiction
    intro h
    exact (mem_diff.mp hx).2 (hDU x (mem_diff.mpr ⟨hKB x hx, h⟩))
  · have hnot : ¬ value μ K ⊆ˢ t := by
      intro hle
      have hUM := mem_caratheodorySets.mp (plane_open_measurable hCC hU)
      have hmass := hUM.2 B hB.1
      have hI := Subset.trans (inter_subset_right B U) hUM.1
      have hμI := Subset.trans (hm.monotone _ _ hI hUM.1 (inter_subset_right B U)) hUm
      have hBr : value μ B ⊆ˢ realAdd r t := by
        rw [hmass]
        exact ennAdd_mono hμI hle
      have hrB := realAdd_lt_add_right hr hc ht hrc
      rw [hct] at hrB
      exact hrB.2 (Subset.antisymm hrB.1 hBr)
    rcases enn_subset_total (mem_ennrealSet.mpr (Or.inl ⟨ht, ht0⟩)) (hm.value_mem hK) with h | h
    · exact ⟨h, fun he => hnot (he ▸ Subset.refl _)⟩
    · exact (hnot h).elim

/-!
## Approximation at any measure threshold

An increasing sequence of compact squares covers the plane. Measure
continuity moves any threshold below the measure of a measurable set
to its intersection with one square. Inside the square, open
approximation of the complement leaves a compact set still above the
same threshold, even when the original measure is infinite.
-/

/-- **Source:** Jech, Chapter 11, (11.15)(vi), p.147.
**Statement:** Every finite nonnegative cut strictly below a measurable set's plane outer value
is strictly below the value of some compact subset.
**Proof:** Use continuity for the increasing exhaustion by closed squares. Approximate the complement in one
square from above by an open set, with error less than the difference between its intersection value and the threshold.
**Formalization:** The exhaustion is an internal omega sequence and the threshold is a real lower cut. -/
theorem plane_inner_approximation {A t : V} (hAC : AxiomOfChoice V) (hCC : CountableChoice V)
    (hA : A ∈ˢ (planeMeasurableSets : V)) (ht : t ∈ˢ (realSet : V)) (ht0 : realZero ⊆ˢ t)
    (hlt : CutLT t (value planeOuterMeasure A)) :
    ∃ K, IsCompactSet (productTopology realTopology realSet realTopology realSet) (prod realSet realSet) K ∧
      K ⊆ˢ A ∧ CutLT t (value planeOuterMeasure K) := by
  have hm := planeOuter_isOuterMeasure (V := V) hCC
  have hₘ := (plane_completeMeasure hCC).1
  have hTop := productTopology_isTopology (real_topology (V := V)) real_topology
  let F := graph (omega : V) (fun n => inter (centeredBox n) A)
  have hF : IsFunctionFrom F omega planeMeasurableSets := by
    apply graph_isFunctionFrom
    intro n hn
    have hBn := (centeredBox_compact hAC hn).closed_of_hausdorff hTop plane_hausdorff
    exact hₘ.sigmaAlgebra.toIsSetAlgebra.inter_mem
      (plane_borel_inclusion hCC _ (closed_isBorel hTop hBn)) hA
  have hAm := (mem_caratheodorySets.mp hA).1
  have hcover : sUnion (ran F) = A := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨i, hi, hxi⟩ := (mem_sequenceSup hF.1).mp hx
      rw [hF.2.1] at hi
      rw [value_graph_on _ _ hi] at hxi
      exact (mem_inter.mp hxi).2
    · intro hx
      obtain ⟨n, hn, hxn⟩ := centeredBox_exhaust (hAm x hx)
      apply (mem_sequenceSup hF.1).mpr
      refine ⟨n, hF.2.1.symm ▸ hn, ?_⟩
      rw [value_graph_on _ _ hn]
      exact mem_inter.mpr ⟨hxn, hx⟩
  have hmono : ∀ n, n ∈ˢ (omega : V) → ∀ i, i ∈ˢ n → value F i ⊆ˢ value F n := by
    intro n hn i hi
    have hiω := omega_transitive n i hn hi
    rw [value_graph_on _ _ hn, value_graph_on _ _ hiω]
    have hinc := centeredInterval_mono hiω hn (fun x hx => (ordinal_natural hn).transitive i x hi hx)
    intro x hx
    exact mem_inter.mpr ⟨product_subset hinc hinc x (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
  have htE : t ∈ˢ (ennrealSet : V) := mem_ennrealSet.mpr (Or.inl ⟨ht, ht0⟩)
  have hbelow : ∃ n, n ∈ˢ (omega : V) ∧ CutLT t (value planeOuterMeasure (value F n)) := by
    apply Classical.byContradiction
    intro hnone
    have hbound : ∀ n, n ∈ˢ (omega : V) → value planeMeasure (value F n) ⊆ˢ t := by
      intro n hn
      have hFn := function_value_mem hF hn
      rw [show value planeMeasure (value F n) = value planeOuterMeasure (value F n) from
        caratheodoryMeasure_value hm hFn]
      rcases enn_subset_total (hm.value_mem (mem_caratheodorySets.mp hFn).1) htE with h | h
      · exact h
      · by_cases he : t = value planeOuterMeasure (value F n)
        · exact he ▸ Subset.refl _
        · exact (hnone ⟨n, hn, h, he⟩).elim
    have hle := measure_increasing_union_le hₘ hF htE hmono hbound
    rw [hcover, show value planeMeasure A = value planeOuterMeasure A from
      caratheodoryMeasure_value hm hA] at hle
    exact hlt.2 (Subset.antisymm hlt.1 hle)
  obtain ⟨n, hn, hnlt⟩ := hbelow
  rw [value_graph_on _ _ hn] at hnlt
  exact compact_box_threshold hCC hA (centeredBox_compact hAC hn) (centeredBox_finite hCC hn)
    ht ht0 hnlt

/-- **Source:** Jech, Chapter 11, (11.15)(vi), p.147.
**Statement:** The outer value of a measurable plane set equals the supremum of the values of its compact subsets.
**Proof:** Monotonicity gives one bound. A strictly smaller supremum is finite and is exceeded by the value
of a compact subset by inner approximation, contradicting the definition of supremum.
**Formalization:** Separation forms the compact subsets of the given set, and Replacement records their values. -/
theorem plane_inner_regular {A : V} (hAC : AxiomOfChoice V) (hCC : CountableChoice V)
    (hA : A ∈ˢ (planeMeasurableSets : V)) :
    value planeOuterMeasure A =
      ennSup (image (value planeOuterMeasure)
        (sep (power A) (IsCompactSet (productTopology realTopology realSet realTopology realSet)
          (prod realSet realSet)))) := by
  let C := sep (power A) (IsCompactSet (planeT (V := V)) planeX)
  let S := image (value planeOuterMeasure) C
  change value planeOuterMeasure A = ennSup S
  have hm := planeOuter_isOuterMeasure (V := V) hCC
  have hAX := (mem_caratheodorySets.mp hA).1
  have hS : S ⊆ˢ (ennrealSet : V) := by
    intro x hx
    obtain ⟨K, hK, rfl⟩ := mem_image.mp hx
    exact hm.value_mem (mem_sep.mp hK).2.1
  have hs := ennSup_mem hS
  have hle := (ennSup_subset_iff (hm.value_mem hAX)).mpr (show ∀ x, x ∈ˢ S →
      x ⊆ˢ value planeOuterMeasure A from by
    intro x hx
    obtain ⟨K, hK, rfl⟩ := mem_image.mp hx
    exact hm.monotone K A (mem_sep.mp hK).2.1 hAX (mem_power.mp (mem_sep.mp hK).1))
  apply Classical.byContradiction
  intro hne
  have hsfin := enn_finite_of_ne_top hs (fun he =>
    hne (Subset.antisymm (he.symm ▸ enn_subset_top (hm.value_mem hAX)) hle))
  obtain ⟨K, hK, hKA, hlt⟩ := plane_inner_approximation hAC hCC hA hsfin.1
    (enn_nonnegative hs) ⟨hle, Ne.symm hne⟩
  have hKS : value planeOuterMeasure K ∈ˢ S :=
    mem_image.mpr ⟨K, mem_sep.mpr ⟨mem_power.mpr hKA, hK⟩, rfl⟩
  exact hlt.2 (Subset.antisymm hlt.1 (subset_ennSup hKS))

end Jech.Chapter11
