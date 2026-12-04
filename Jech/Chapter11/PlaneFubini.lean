import Jech.Chapter11.FubiniNullSections
import Jech.Chapter11.PlaneCompactNullSections
import Jech.Chapter11.PlaneInnerRegularity

/-!
# Fubini's criterion for null sets

A plane-null set has null vertical sections except on a null set of
first coordinates. Conversely, if a measurable set had positive area,
inner regularity would give it a positive compact subset inside a
finite rectangle. This compact subset inherits the null-section
condition, so the compact area estimate forces it to have zero area.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 11, converse implication in Lemma 11.12, p.148.
**Statement:** A measurable plane set whose vertical sections are null outside a null exceptional set has outer area zero.
**Proof:** A positive measurable set contains a positive compact set in a finite rectangle. Its sections lie within the corresponding original sections, so the compact null criterion gives a contradiction.
**Formalization:** Uses compact inner regularity and the actual outer measures of the line and the plane. -/
theorem planeOuter_null_of_aeNull_sections (hAC : AxiomOfChoice V) {A E : V}
    (hA : A ∈ˢ (planeMeasurableSets : V)) (hE : E ⊆ˢ (realSet : V))
    (hEzero : value lebesgueOuterMeasure E = realZero)
    (hsections : ∀ x, x ∈ˢ (realSet : V) → ¬ x ∈ˢ E →
      value lebesgueOuterMeasure (verticalSection realSet A x) = realZero) :
    value planeOuterMeasure A = realZero := by
  apply Classical.byContradiction
  intro hpos
  have hCC := hAC.countableChoice
  obtain ⟨K, W, H, hK, hKA, hKbox, hW, hH, hWfin, hHfin, hKpos⟩ :=
    plane_positive_measurable_contains_compact hAC hCC hA hpos
  apply hKpos
  apply planeOuter_compact_null_of_aeNull_sections hCC hK hW hWfin hH hHfin hKbox hE hEzero
  intro x hx hxe
  exact ((lebesgueOuter_isOuterMeasure hCC).null_subset sep_subset
    (hsections x hx hxe) (verticalSection_mono hKA)).2

/-- **Source:** Jech, Chapter 11, Lemma 11.12 (Fubini null-section criterion), p.148.
**Statement:** A Lebesgue measurable plane set has measure zero exactly when the set of first coordinates whose vertical sections have nonzero outer measure is null.
**Proof:** Countable rectangle covers give the forward direction. Compact inner regularity and the finite rectangle estimate give the reverse direction.
**Formalization:** The exceptional set is defined by Separation on the actual real carrier and is null in line outer measure. -/
theorem lemma_11_12 (hAC : AxiomOfChoice V) {A : V} (hA : A ∈ˢ (planeMeasurableSets : V)) :
    value planeMeasure A = realZero ↔ value lebesgueOuterMeasure (nonnullVerticalCoordinates A) = realZero := by
  have hCC := hAC.countableChoice
  have hV : value planeMeasure A = value planeOuterMeasure A :=
    caratheodoryMeasure_value (planeOuter_isOuterMeasure hCC) hA
  rw [hV]
  constructor
  · exact planeOuter_null_nonnullVerticalSections hCC (mem_caratheodorySets.mp hA).1
  · intro hzero
    apply planeOuter_null_of_aeNull_sections hAC hA sep_subset hzero
    intro x hx hnot
    apply Classical.byContradiction
    intro hne
    exact hnot (mem_sep.mpr ⟨hx, hne⟩)

end Jech.Chapter11
