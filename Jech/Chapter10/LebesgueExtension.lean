import Jech.Chapter04.LebesgueMeasure
import Jech.Chapter04.UnitInterval
import Jech.Chapter10.MeasureContinuity
import Jech.Chapter10.FairCantorMeasure
import Jech.Chapter10.BinaryExpansionMeasure

/-!
# Identification of the measure on the unit interval

A total probability on the unit interval extending its ordinary interval
length bound agrees with Lebesgue measure on the entire Lebesgue measurable
family of the interval. There is no separate assumption about Borel
uniqueness or completion.

<details class="proof" markdown="1">
<summary>Proof from countable covers and finite complements</summary>

Use the interval bound on each member of any countable interval cover,
after intersecting all covering intervals with the unit interval.
Subadditivity bounds the new probability by every cover cost and hence by
the Lebesgue outer measure. For a Lebesgue measurable set inside the unit
interval, its complement in the interval is the other piece of the
Carathéodory split. Both ordinary outer values add to one. The two
probability values also add to one, so neither can be strictly smaller.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
  Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, extension of interval lengths to the Lebesgue measurable sets, p.131.
**Statement:** A total measure on the unit interval bounded on half-open interval traces by length is bounded on all subsets by Lebesgue outer measure.
**Proof:** Clip the members of any countable real interval cover to the carrier. Subadditivity and termwise comparison bound its measure by the cover cost, then take the infimum.
**Formalization:** The covers, clipped covering sequence and value series are the actual internal graphs. -/
theorem totalMeasure_unitInterval_le_lebesgueOuter {m A : V}
    (hm : IsMeasureOn m (power unitInterval) unitInterval) (hA : A ⊆ˢ (unitInterval : V))
    (interval_le : ∀ a b, a ∈ˢ (realSet : V) → b ∈ˢ (realSet : V) → a ⊆ˢ b →
      value m (inter unitInterval (halfOpenRealInterval a b)) ⊆ˢ realSub b a) :
    value m A ⊆ˢ value (lebesgueOuterMeasure : V) A := by
  have hAR := Subset.trans hA unitInterval_subset
  rw [lebesgueOuterMeasure, coverOuterMeasure, value_graph_on _ _ (mem_power.mpr hAR), coverOuterValue]
  apply subset_ennInf (function_value_mem hm.function (mem_power.mpr hA))
  intro q hq
  obtain ⟨F, hF, rfl⟩ := mem_image.mp hq
  obtain ⟨hF, hcover⟩ := mem_outerCovers.mp hF
  let G := graph omega (fun n => inter unitInterval (value lebesgueCoverSets (value F n)))
  have hG : IsFunctionFrom G omega (power unitInterval) :=
    graph_isFunctionFrom (fun _ _ => mem_power.mpr (fun _ hx => (mem_inter.mp hx).1))
  have hsub : A ⊆ˢ sUnion (ran G) := by
    intro x hx
    obtain ⟨n, hn, hxI⟩ := mem_coverUnion.mp (hcover x hx)
    refine mem_sUnion.mpr ⟨value G n, value_mem_ran hG.1 (hG.2.1.symm ▸ hn), ?_⟩
    rw [show value G n = inter unitInterval (value lebesgueCoverSets (value F n)) from value_graph_on _ _ hn]
    exact mem_inter.mpr ⟨hA x hx, hxI⟩
  have houter := total_measure_isOuterMeasure hm
  have hu : sUnion (ran G) ⊆ˢ (unitInterval : V) := by
    intro x hx
    obtain ⟨I, hI, hxI⟩ := mem_sUnion.mp hx
    exact mem_power.mp (hG.2.2 I hI) x hxI
  refine Subset.trans (houter.monotone A _ hA hu hsub) (Subset.trans (houter.countable_subadd G hG) ?_)
  unfold coverCost
  apply ennSum_mono (graph_isFunctionFrom (fun _ hn =>
    function_value_mem lebesgueCoverCosts_function (function_value_mem hF hn)))
  intro n hn
  simp only [G, value_graph_on _ _ hn]
  obtain ⟨ha, hb, hab, he⟩ := lebesgueIntervalCode_spec (function_value_mem hF hn)
  have hU := lebesgueCoverSets_value ha hb hab
  have hc := lebesgueCoverCosts_value ha hb hab
  rw [← he] at hU hc
  rw [hU, hc]
  exact interval_le _ _ ha hb hab

/-- **Source:** Jech, Chapter 10, extension on all Lebesgue measurable subsets of the unit interval, p.131.
**Statement:** A total probability on the unit interval bounded above on every interval trace by length agrees with Lebesgue measure on every Lebesgue measurable subset of the unit interval.
**Proof:** The cover bound applies both to a measurable subset and to its relative complement. Carathéodory additivity on the unit interval and probability normalization force equality for both pieces.
**Formalization:** Uses the exact Chapter 4 Lebesgue graph, and also applies to all real Borel subsets of the interval. -/
theorem unitInterval_probability_eq_lebesgue (hCC : CountableChoice V) {m A : V}
    (hm : IsProbabilityMeasureOn m (power unitInterval) unitInterval) (hA : A ⊆ˢ (unitInterval : V))
    (hLA : IsLebesgueMeasurable A)
    (interval_le : ∀ a b, a ∈ˢ (realSet : V) → b ∈ˢ (realSet : V) → a ⊆ˢ b →
      value m (inter unitInterval (halfOpenRealInterval a b)) ⊆ˢ realSub b a) :
    value m A = value (lebesgueMeasure : V) A := by
  let U := (unitInterval : V)
  let B := diff U A
  have hB : B ⊆ˢ U := sep_subset
  have hMeasureA := totalMeasure_unitInterval_le_lebesgueOuter hm.1 hA interval_le
  have hMeasureB := totalMeasure_unitInterval_le_lebesgueOuter hm.1 hB interval_le
  have hU := lebesgue_interval_measure hCC real_zero_one_mem.1 real_zero_one_mem.2 realZero_lt_one.1
    (I := U) (by
      intro x hx
      obtain ⟨hr, hleft, hright⟩ := mem_orderInterval.mp hx
      exact mem_unitInterval.mpr ⟨hr, hleft.1, hright.1⟩)
    (fun x hx => (unitInterval_eq_closedOrderInterval (V := V)) ▸ hx)
  have hOuterWhole : value (lebesgueOuterMeasure : V) U = realOne := by
    rw [← lebesgueMeasure_value hCC hU.1, hU.2, realSub, realNeg_zero, realAdd_zero real_zero_one_mem.2]
  have hsplit := (mem_caratheodorySets.mp hLA).2 U unitInterval_subset
  have hinter : inter U A = A :=
    Subset.antisymm (fun _ hx => (mem_inter.mp hx).2) (fun x hx => mem_inter.mpr ⟨hA x hx, hx⟩)
  rw [hinter, hOuterWhole] at hsplit
  have houter := lebesgueOuter_isOuterMeasure (V := V) hCC
  have hAr := probability_value_real hm (mem_power.mpr hA)
  have hBr := probability_value_real hm (mem_power.mpr hB)
  have hOuterReal : value (lebesgueOuterMeasure : V) A ∈ˢ (realSet : V) := by
    apply enn_finite_of_subset_real (function_value_mem houter.function (mem_power.mpr
      (Subset.trans hA unitInterval_subset))) real_zero_one_mem.2
    rw [← hOuterWhole]
    exact houter.monotone _ _ (Subset.trans hA unitInterval_subset) unitInterval_subset hA
  have hback : value (lebesgueOuterMeasure : V) A ⊆ˢ value m A := by
    apply (realAdd_subset_iff hOuterReal hAr hBr).mp
    change realAdd (value lebesgueOuterMeasure A) (value m B) ⊆ˢ realAdd (value m A) (value m B)
    rw [probability_complement_add_eq_one hm hA, hsplit]
    exact realAdd_mono (Subset.refl _) hMeasureB
  rw [lebesgueMeasure_value hCC hLA]
  exact Subset.antisymm hMeasureA hback

/-- **Source:** Jech, Chapter 10, the extension of Lebesgue measure constructed from the binary halving tree, p.131.
**Statement:** An atomless measure on any carrier gives a nontrivial measure on the full power set of the unit interval that agrees with Lebesgue measure on every Lebesgue measurable subset of the interval.
**Proof:** Induce the fair Cantor measure from exact halving, then push it along binary expansion. The dyadic calibration bounds all half-open interval traces, which identifies all measurable values by the cover and complement argument.
**Formalization:** The extension witness is the actual composite pushforward, and includes all Borel sets and all subsets of Lebesgue null sets. -/
theorem atomlessMeasure_extends_lebesgue_unitInterval (hAC : AxiomOfChoice V) {m S : V}
    (hm : IsAtomlessMeasure m S) : ∃ nu, IsNontrivialMeasure nu (unitInterval : V) ∧
      ∀ A, A ⊆ˢ (unitInterval : V) → IsLebesgueMeasurable A → value nu A = value lebesgueMeasure A := by
  obtain ⟨mu, hmu, hfair⟩ := exists_fairCantor_measure hAC hm
  have hnu := binaryExpansionPushforward_nontrivial hmu
  refine ⟨binaryExpansionPushforward mu, hnu, ?_⟩
  intro A hA hLA
  exact unitInterval_probability_eq_lebesgue hAC.countableChoice hnu.probability hA hLA
    (fun _ _ ha hb hab => binaryExpansionPushforward_halfOpen_le hAC.countableChoice hmu hfair ha hb hab)

end Jech.Chapter10
