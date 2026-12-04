import Jech.Chapter10.BinaryExpansion
import Jech.Chapter10.MeasurePushforwards
import Jech.Chapter10.MeasurableFamilySums
import Jech.Chapter04.DyadicCylinderWeightsBridge
import Jech.Chapter04.LebesgueMeasure

/-!
# A measure on the unit interval from fair binary choices

The binary expansion map pushes a nontrivial measure on Cantor space
forward to a measure on the whole power set of $[0,1]$. Since each
fiber is at most countable, no point gains positive mass. A finite
binary cylinder maps into its closed dyadic interval and covers its
inverse image except possibly over the two endpoints. For a fair
cylinder measure the induced measure of this interval is therefore its
length.

<details class="proof" markdown="1">
<summary>Proof of the prefix interval equality</summary>

If a path starts with the prefix, the partial sum and remainder bounds
place it in the interval. If its first differing digit occurs within
the prefix, its expansion lies on the opposite side of a dividing
endpoint. It may still land at an endpoint of the closed interval,
but those two inverse-image fibers are countable and hence null. The
inverse image has the mass of the cylinder, which is its dyadic width.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, binary-expansion pushforward, p. 131.
**Definition:** The measure of a subset of the unit interval is the input measure of its full binary inverse image.
**Rationale:** A point with two expansions contributes through its complete fiber.
**Formalization:** The ordinary internal measure pushforward evaluates on the entire unit-interval power set. -/
noncomputable def binaryExpansionPushforward (m : V) : V :=
  measurePushforward m binaryExpansionMap unitInterval

/-- **Source:** Jech, Chapter 10, nontriviality of the binary-expansion pushforward, p. 131.
**Statement:** A nontrivial total measure on Cantor space pushes forward to a nontrivial total measure on the closed unit interval.
**Proof:** The pushforward is a probability, and all point fibers are countable and hence null.
**Formalization:** The measure and its domain are actual internal sets. -/
theorem binaryExpansionPushforward_nontrivial {m : V} (hm : IsNontrivialMeasure m (cantorSpace : V)) :
    IsNontrivialMeasure (binaryExpansionPushforward m) unitInterval := by
  apply (measurePushforward_nontrivial_iff hm.probability binaryExpansionMap_function).mpr
  intro x _
  exact hm.countable_null (preimage_subset binaryExpansionMap_function _) (binaryExpansionMap_fiber_atMostCountable x)

private theorem realLE_of_subset {a b : V} (h : a ⊆ˢ b) : OrderLE RealLT a b :=
  (cut_le_iff.mpr h).elim Or.inr Or.inl

private theorem subset_of_realLE {a b : V} (h : OrderLE RealLT a b) : a ⊆ˢ b :=
  h.elim (fun h => h.1) (fun he => he ▸ Subset.refl a)

/-- **Source:** Jech, Chapter 10, dyadic intervals of the induced measure, p. 131.
**Definition:** The closed prefix interval is the interval between the binary prefix sum and the sum plus its remaining dyadic budget.
**Rationale:** Endpoint values include both expansions of a dyadic boundary.
**Formalization:** Its endpoints are actual ordinal cut sums identified with the established real carrier. -/
noncomputable def binaryExpansionClosedPrefixInterval (s : V) : V :=
  closedOrderInterval RealLT realSet (binaryExpansionPartial s (dom s)) (binaryExpansionUpper s (dom s))

private theorem prefixLength_mem {s : V} (hs : s ∈ˢ finiteSequences (vsucc (vsucc (empty : V)))) :
    dom s ∈ˢ (omega : V) := by
  obtain ⟨n, hn, h⟩ := mem_finiteSequences.mp hs
  rwa [h.2.1]

private theorem closedPrefixInterval_subset_unit {s : V}
    (hs : s ∈ˢ finiteSequences (vsucc (vsucc (empty : V)))) :
    binaryExpansionClosedPrefixInterval s ⊆ˢ (unitInterval : V) := by
  have hp := binaryExpansionPrefix_endpoints s (prefixLength_mem hs)
  intro x hx
  obtain ⟨hxR, hL, hU⟩ := mem_closedOrderInterval.mp hx
  exact mem_unitInterval.mpr ⟨hxR, (mem_unitInterval.mp hp.1).2.1.trans (subset_of_realLE hL),
    (subset_of_realLE hU).trans (mem_unitInterval.mp hp.2.1).2.2⟩

/-- **Source:** Jech, Chapter 10, dyadic intervals of the induced measure, p. 131.
**Statement:** The inverse image of a closed prefix interval contains its cylinder and differs from it only by paths over the two endpoints.
**Proof:** Use the prefix bounds for the containment and the first differing digit for the exceptional set.
**Formalization:** The two exceptional fibers are literal inverse images of endpoint singletons. -/
theorem binaryExpansion_closedPrefix_preimage {s : V}
    (hs : s ∈ˢ finiteSequences (vsucc (vsucc (empty : V)))) :
    cantorCylinder s ⊆ˢ inverseImage (binaryExpansionMap : V) (binaryExpansionClosedPrefixInterval s) ∧
    diff (inverseImage (binaryExpansionMap : V) (binaryExpansionClosedPrefixInterval s)) (cantorCylinder s) ⊆ˢ
      binUnion (inverseImage binaryExpansionMap (sing (binaryExpansionPartial s (dom s))))
        (inverseImage binaryExpansionMap (sing (binaryExpansionUpper s (dom s)))) := by
  constructor
  · intro f hf
    have hfC := (mem_cantorCylinder.mp hf).1
    have h := binaryExpansionValue_cylinder_bounds hs hf
    apply (preimage_mem_iff binaryExpansionMap_function).mpr
    refine ⟨hfC, mem_closedOrderInterval.mpr ?_⟩
    rw [binaryExpansionMap_value hfC]
    have hr := unitInterval_subset _ (function_value_mem binaryExpansionMap_function hfC)
    rw [binaryExpansionMap_value hfC] at hr
    exact ⟨hr, realLE_of_subset h.1, realLE_of_subset h.2⟩
  · intro f hf
    obtain ⟨hpre, hnot⟩ := mem_diff.mp hf
    obtain ⟨hfC, hI⟩ := (preimage_mem_iff binaryExpansionMap_function).mp hpre
    obtain ⟨_, hL, hU⟩ := mem_closedOrderInterval.mp hI
    rw [binaryExpansionMap_value hfC] at hL hU
    rcases binaryExpansionValue_outside_cylinder hs hfC hnot with hbelow | habove
    · apply mem_binUnion.mpr
      apply Or.inl
      apply (preimage_mem_iff binaryExpansionMap_function).mpr
      exact ⟨hfC, mem_sing.mpr ((binaryExpansionMap_value hfC).trans
        (Subset.antisymm hbelow (subset_of_realLE hL)))⟩
    · apply mem_binUnion.mpr
      apply Or.inr
      apply (preimage_mem_iff binaryExpansionMap_function).mpr
      exact ⟨hfC, mem_sing.mpr ((binaryExpansionMap_value hfC).trans
        (Subset.antisymm (subset_of_realLE hU) habove))⟩

/-- **Source:** Jech, Chapter 10, exact dyadic masses of the induced measure, p. 131.
**Statement:** The binary pushforward of a nontrivial measure with fair cylinder masses assigns the closed prefix interval its dyadic width.
**Proof:** The inverse image contains the cylinder, and its extra points lie in two countable fibers of zero mass. Apply disjoint binary additivity.
**Formalization:** The equality uses the actual measure graph and includes prefix intervals touching either endpoint of the unit interval. -/
theorem binaryExpansionPushforward_closedPrefix {m s : V} (hm : IsNontrivialMeasure m (cantorSpace : V))
    (hfair : ∀ s, s ∈ˢ finiteSequences (vsucc (vsucc (empty : V))) →
      value m (cantorCylinder s) = dyadicCylinderCut (dom s))
    (hs : s ∈ˢ finiteSequences (vsucc (vsucc (empty : V)))) :
    value (binaryExpansionPushforward m) (binaryExpansionClosedPrefixInterval s) = dyadicCylinderCut (dom s) := by
  let C := cantorCylinder s
  let I := binaryExpansionClosedPrefixInterval s
  let W := inverseImage (binaryExpansionMap : V) I
  let D := diff W C
  have hC : C ⊆ˢ (cantorSpace : V) := sep_subset
  have hW : W ⊆ˢ (cantorSpace : V) := preimage_subset binaryExpansionMap_function _
  have hD : D ⊆ˢ (cantorSpace : V) := fun x hx => hW _ (mem_diff.mp hx).1
  have h := binaryExpansion_closedPrefix_preimage hs
  have hd := hm.countable_null hD (atMostCountable_subset
    (atMostCountable_binUnion (binaryExpansionMap_fiber_atMostCountable (binaryExpansionPartial s (dom s)))
      (binaryExpansionMap_fiber_atMostCountable (binaryExpansionUpper s (dom s)))) h.2)
  have he : binUnion C D = W := by
    classical
    apply ext
    intro x
    constructor
    · intro hx
      exact (mem_binUnion.mp hx).elim (h.1 x) (fun hy => (mem_diff.mp hy).1)
    · intro hx
      by_cases hxc : x ∈ˢ C
      · exact mem_binUnion.mpr (Or.inl hxc)
      · exact mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨hx, hxc⟩))
  have hadd := measure_binary_add hm.toIsMeasureOn (mem_power.mpr hC) (mem_power.mpr hD)
    (fun x hx hy => (mem_diff.mp hy).2 hx)
  rw [he, hd, ennAdd_zero (function_value_mem hm.function (mem_power.mpr hC)), hfair s hs] at hadd
  exact (measurePushforward_value (closedPrefixInterval_subset_unit hs)).trans hadd

/-!
## Comparing arbitrary intervals

For an arbitrary half-open interval, take a dyadic mesh finer than a
positive error bound. The prefixes of points mapping into the interval
cover its inverse image. The corresponding half-open prefix intervals
are disjoint and lie within a small enlargement of the original
interval. Their Lebesgue lengths equal the cylinder masses, so the
pushforward gives at most the length of the enlargement. Let the error
bound decrease to zero.
-/

private noncomputable def halfOpenPrefixInterval (s : V) : V :=
  halfOpenRealInterval (binaryExpansionPartial s (dom s)) (binaryExpansionUpper s (dom s))

private theorem prefixCylinders_disjoint {s t n : V} (hs : IsFunctionFrom s n (vsucc (vsucc empty)))
    (ht : IsFunctionFrom t n (vsucc (vsucc empty))) (hne : s ≠ t) :
    DisjointSets (cantorCylinder s) (cantorCylinder t) := by
  intro f hsf htf
  have hf := (mem_cantorSpace.mp (mem_cantorCylinder.mp hsf).1).1
  have hse := ((function_subset_iff hs.1 hf).mp (mem_cantorCylinder.mp hsf).2).2
  have hte := ((function_subset_iff ht.1 hf).mp (mem_cantorCylinder.mp htf).2).2
  apply hne
  have hdom := hs.2.1.trans ht.2.1.symm
  exact function_ext hs.1 ht.1 hdom (fun i hi => (hse i hi).trans (hte i (hdom ▸ hi)).symm)

private theorem halfOpenPrefix_disjoint {s t n : V} (hn : n ∈ˢ (omega : V))
    (hs : IsFunctionFrom s n (vsucc (vsucc empty))) (ht : IsFunctionFrom t n (vsucc (vsucc empty)))
    (hne : s ≠ t) : DisjointSets (halfOpenPrefixInterval s) (halfOpenPrefixInterval t) := by
  intro x hx hy
  have hsx := mem_halfOpenRealInterval.mp hx
  have htx := mem_halfOpenRealInterval.mp hy
  rw [hs.2.1] at hsx
  rw [ht.2.1] at htx
  rcases binaryExpansionPrefixes_separated hn hs ht hne with h | h
  · exact hsx.2.2.2 (Subset.antisymm hsx.2.2.1 (h.trans htx.2.1))
  · exact htx.2.2.2 (Subset.antisymm htx.2.2.1 (h.trans hsx.2.1))

private theorem images_disjoint_bijection {H : V} (F : V → V)
    (hne : ∀ i, i ∈ˢ H → ∃ x, x ∈ˢ F i)
    (hd : ∀ i j, i ∈ˢ H → j ∈ˢ H → i ≠ j → DisjointSets (F i) (F j)) :
    PairwiseDisjoint (image F H) ∧ IsBijectionFrom (graph H F) H (image F H) := by
  classical
  constructor
  · intro A B hA hB hAB
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hB
    exact hd i j hi hj (fun h => hAB (congrArg F h))
  · apply graph_isBijectionFrom (A := H) (B := image F H) (F := F)
      (fun i hi => mem_image.mpr ⟨i, hi, rfl⟩) ?_ ?_
    · intro i j hi hj he
      apply Classical.byContradiction
      intro hij
      obtain ⟨x, hx⟩ := hne i hi
      exact hd i j hi hj hij x hx (he ▸ hx)
    · intro y hy
      obtain ⟨i, hi, he⟩ := mem_image.mp hy
      exact ⟨i, hi, he.symm⟩

private theorem halfOpenPrefix_inside_expanded {s x a b d : V}
    (hs : s ∈ˢ finiteSequences (vsucc (vsucc (empty : V)))) (ha : a ∈ˢ (realSet : V))
    (hd : d ∈ˢ (realSet : V)) (hax : a ⊆ˢ x) (hxb : x ⊆ˢ b)
    (hL : binaryExpansionPartial s (dom s) ⊆ˢ x) (hU : x ⊆ˢ binaryExpansionUpper s (dom s))
    (hw : dyadicCylinderCut (dom s) ⊆ˢ d) :
    halfOpenPrefixInterval s ⊆ˢ halfOpenRealInterval (realSub a d) (realAdd b d) := by
  let L := binaryExpansionPartial s (dom s)
  let U := binaryExpansionUpper s (dom s)
  have h := binaryExpansionPrefix_endpoints s (prefixLength_mem hs)
  have hLr : L ∈ˢ (realSet : V) := (mem_unitInterval.mp h.1).1
  have hUeq : U = realAdd L (dyadicCylinderCut (dom s)) := realOrdinalAdd_eq _ _
  have hUd : U ⊆ˢ realAdd L d := hUeq.symm ▸ realAdd_mono (Subset.refl L) hw
  have hlo : realSub a d ⊆ˢ L := by
    apply (realAdd_subset_iff (realSub_mem_realSet ha hd) hLr hd).mp
    rw [realSub_add_cancel ha hd]
    exact hax.trans (hU.trans hUd)
  have hup : U ⊆ˢ realAdd b d := by
    rw [hUeq]
    exact realAdd_mono (hL.trans hxb) hw
  intro y hy
  have hy' := mem_halfOpenRealInterval.mp hy
  exact mem_halfOpenRealInterval.mpr ⟨hy'.1, hlo.trans hy'.2.1, hy'.2.2.of_lt_of_subset hup⟩

private theorem binaryExpansionPushforward_halfOpen_enlarged {m a b : V} (hCC : CountableChoice V)
    (hm : IsNontrivialMeasure m (cantorSpace : V))
    (hfair : ∀ s, s ∈ˢ finiteSequences (vsucc (vsucc (empty : V))) →
      value m (cantorCylinder s) = dyadicCylinderCut (dom s))
    (ha : a ∈ˢ (realSet : V)) (hb : b ∈ˢ (realSet : V)) (hab : a ⊆ˢ b) {n : V}
    (hn : n ∈ˢ (omega : V)) :
    value (binaryExpansionPushforward m) (inter unitInterval (halfOpenRealInterval a b)) ⊆ˢ
      realSub (realAdd b (dyadicCylinderCut n)) (realSub a (dyadicCylinderCut n)) := by
  let d := dyadicCylinderCut n
  let A := inter unitInterval (halfOpenRealInterval a b)
  let W := inverseImage (binaryExpansionMap : V) A
  let H := image (fun f => bairePrefix f n) W
  let C := image cantorCylinder H
  let D := image halfOpenPrefixInterval H
  have hW : W ⊆ˢ (cantorSpace : V) := preimage_subset binaryExpansionMap_function A
  have hP (s : V) (hs : s ∈ˢ H) : IsFunctionFrom s n (vsucc (vsucc empty)) := by
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hs
    exact cantorPrefix_function (hW f hf) hn
  have hH (s : V) (hs : s ∈ˢ H) : s ∈ˢ finiteSequences (vsucc (vsucc (empty : V))) :=
    mem_finiteSequences.mpr ⟨n, hn, hP s hs⟩
  have hcount := atMostCountable_subset binarySequences_atMostCountable hH
  have hCm : C ⊆ˢ power (cantorSpace : V) := by
    intro U hU
    obtain ⟨s, _, rfl⟩ := mem_image.mp hU
    exact mem_power.mpr sep_subset
  have hcd := images_disjoint_bijection (H := H) cantorCylinder
    (fun s hs => cantorCylinder_inhabited (hH s hs))
    (fun s t hs ht he => prefixCylinders_disjoint (hP s hs) (hP t ht) he)
  have hDd := images_disjoint_bijection (H := H) halfOpenPrefixInterval (by
    intro s hs
    have hend := binaryExpansionPrefix_endpoints s (prefixLength_mem (hH s hs))
    exact ⟨binaryExpansionPartial s (dom s),
      mem_halfOpenRealInterval.mpr ⟨(mem_unitInterval.mp hend.1).1, Subset.refl _, hend.2.2.1⟩⟩)
    (fun s t hs ht he => halfOpenPrefix_disjoint hn (hP s hs) (hP t ht) he)
  have hDm : D ⊆ˢ (lebesgueMeasurableSets : V) := by
    intro U hU
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hU
    have h := binaryExpansionPrefix_endpoints s (prefixLength_mem (hH s hs))
    exact mem_caratheodorySets.mpr (lebesgue_halfOpen_measurable hCC
      (mem_unitInterval.mp h.1).1 (mem_unitInterval.mp h.2.1).1)
  have hWC : W ⊆ˢ sUnion C := by
    intro f hf
    have hfc := hW f hf
    exact mem_sUnion.mpr ⟨cantorCylinder (bairePrefix f n), mem_image.mpr
      ⟨bairePrefix f n, mem_image.mpr ⟨f, hf, rfl⟩, rfl⟩, cantorPrefix_self_mem hfc⟩
  have hd : d ∈ˢ (realSet : V) := dyadicCylinderCut_mem hn
  have hDtarget : sUnion D ⊆ˢ halfOpenRealInterval (realSub a d) (realAdd b d) := by
    intro y hy
    obtain ⟨E, hE, hyE⟩ := mem_sUnion.mp hy
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hE
    obtain ⟨f, hf, hfs⟩ := mem_image.mp hs
    obtain ⟨hfC, hfA⟩ := (preimage_mem_iff binaryExpansionMap_function).mp hf
    have hfa := mem_halfOpenRealInterval.mp (mem_inter.mp hfA).2
    rw [binaryExpansionMap_value hfC] at hfa
    have hfI : f ∈ˢ cantorCylinder s := hfs ▸ cantorPrefix_self_mem hfC
    have hb := binaryExpansionValue_cylinder_bounds (hH s hs) hfI
    exact halfOpenPrefix_inside_expanded (hH s hs) ha hd hfa.2.1 hfa.2.2.1 hb.1 hb.2
      (by rw [(hP s hs).2.1]; exact Subset.refl _) y hyE
  let weights := graph H (fun _ => d)
  have hw (s : V) (hs : s ∈ˢ H) : value weights s ∈ˢ (ennrealSet : V) := by
    rw [show value weights s = d from value_graph_on _ _ hs]
    exact mem_ennrealSet.mpr (Or.inl ⟨hd, (dyadicCylinderCut_pos hn).1⟩)
  have hMC := measure_countable_measurable_family_add hm.toIsMeasureOn
    (atMostCountable_image hcount cantorCylinder) hCm hcd.1
  have hLeb := (lebesgue_complete_measure hCC).1
  have hdCount := atMostCountable_image hcount halfOpenPrefixInterval
  have hMD := measure_countable_measurable_family_add hLeb hdCount hDm hDd.1
  have heC := ennIndexedSum_bijection hcd.2 hw
    (fun i hi => function_value_mem hm.function (hCm i hi)) (by
      intro s hs
      rw [value_graph_on _ _ hs, value_graph_on _ _ hs, hfair s (hH s hs), (hP s hs).2.1])
  have heD := ennIndexedSum_bijection hDd.2 hw
    (fun i hi => function_value_mem hLeb.function (hDm i hi)) (by
      intro s hs
      have hp := binaryExpansionPrefix_endpoints s (prefixLength_mem (hH s hs))
      rw [value_graph_on _ _ hs, value_graph_on _ _ hs]
      unfold halfOpenPrefixInterval
      rw [lebesgue_halfOpen_measure hCC (mem_unitInterval.mp hp.1).1 (mem_unitInterval.mp hp.2.1).1 hp.2.2.1.1,
        ← realOrdinalSub_eq, hp.2.2.2, (hP s hs).2.1])
  have hmOverlap : value m (sUnion C) = value (lebesgueMeasure : V) (sUnion D) := by
    rw [hMC, hMD, ← heC, ← heD]
  have hCu : sUnion C ⊆ˢ (cantorSpace : V) := by
    intro x hx
    obtain ⟨E, hE, hxE⟩ := mem_sUnion.mp hx
    exact mem_power.mp (hCm E hE) x hxE
  have hDunion := hLeb.sigmaAlgebra.atMostCountable_union_mem hdCount hDm
  have hL := realSub_mem_realSet ha hd
  have hU := realAdd_mem_realSet hb hd
  have hdpos := (dyadicCylinderCut_pos hn).1
  have hleft : realSub a d ⊆ˢ a := by
    apply (realAdd_subset_iff hL ha hd).mp
    rw [realSub_add_cancel ha hd]
    have h := realAdd_mono (Subset.refl a) hdpos
    rwa [realAdd_zero ha] at h
  have hright : b ⊆ˢ realAdd b d := by
    have h := realAdd_mono (Subset.refl b) hdpos
    rwa [realAdd_zero hb] at h
  have hwide := lebesgue_halfOpen_measure hCC hL hU (hleft.trans (hab.trans hright))
  have hmW := measure_monotone hm.toIsMeasureOn (mem_power.mpr hW) (mem_power.mpr hCu) hWC
  have hMD' := measure_monotone hLeb hDunion
    (mem_caratheodorySets.mpr (lebesgue_halfOpen_measurable hCC hL hU)) hDtarget
  rw [hwide] at hMD'
  change value (measurePushforward m binaryExpansionMap unitInterval) A ⊆ˢ _
  rw [measurePushforward_value (inter_subset_left _ _)]
  rw [hmOverlap] at hmW
  exact hmW.trans hMD'

/-- **Source:** Jech, Chapter 10, agreement of the binary-expansion pushforward with interval lengths, p. 131.
**Statement:** The pushforward of a fair nontrivial binary measure assigns the trace of any bounded half-open interval at most its real length.
**Proof:** Use the mesh estimate with widths whose double is smaller than an arbitrary positive error. The two endpoint enlargements increase the width by exactly that doubled mesh.
**Formalization:** The estimate applies to the actual total unit-interval probability and needs no density assumption on the supplied measure. -/
theorem binaryExpansionPushforward_halfOpen_le {m a b : V} (hCC : CountableChoice V)
    (hm : IsNontrivialMeasure m (cantorSpace : V))
    (hfair : ∀ s, s ∈ˢ finiteSequences (vsucc (vsucc (empty : V))) →
      value m (cantorCylinder s) = dyadicCylinderCut (dom s))
    (ha : a ∈ˢ (realSet : V)) (hb : b ∈ˢ (realSet : V)) (hab : a ⊆ˢ b) :
    value (binaryExpansionPushforward m) (inter unitInterval (halfOpenRealInterval a b)) ⊆ˢ realSub b a := by
  have hν := binaryExpansionPushforward_nontrivial hm
  apply enn_subset_of_forall_pos_add
    (function_value_mem hν.function (mem_power.mpr (inter_subset_left _ _))) (realSub_mem_realSet hb ha)
  intro e he hep
  obtain ⟨k, hk, hke⟩ := dyadicOrdinalRadius_small he hep
  let n := vsucc (vsucc k)
  let d := dyadicCylinderCut n
  have hn : n ∈ˢ (omega : V) := vsucc_mem_omega (vsucc_mem_omega hk)
  have hd : d ∈ˢ (realSet : V) := dyadicCylinderCut_mem hn
  have h := binaryExpansionPushforward_halfOpen_enlarged hCC hm hfair ha hb hab hn
  have hw : realSub (realAdd b d) (realSub a d) = realAdd (realSub b a) (realAdd d d) := by
    unfold realSub
    rw [realNeg_add ha (realNeg_mem_realSet hd), realNeg_neg hd]
    exact ennAdd_interchange b d (realNeg a) d
  have hdbl : realAdd d d = dyadicOrdinalRadius k := by
    change realAdd (dyadicOrdinalRadius (vsucc k)) (dyadicOrdinalRadius (vsucc k)) = dyadicOrdinalRadius k
    exact dyadicOrdinalRadius_double hk
  rw [hw, hdbl] at h
  exact h.trans (ennAdd_mono (Subset.refl _) hke.1)

end Jech.Chapter10
