import Jech.Chapter04.RealBorel
import Jech.Chapter11.MeasurableEnvelopes

/-!
# Lebesgue measurability modulo a Borel set

The interval covers can be taken inside the Borel algebra. Each half-open
interval is Borel, so every covering union is Borel too. The measurable
envelope argument thus yields an actual Borel superset, even when the
outer value of the original set is infinite.

For a measurable original set, the entire difference with its Borel
envelope is measurable and null. Conversely, a modification of a Borel
set by a null symmetric difference is measurable by completeness.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

private theorem halfOpen_isBorel {a b : V} (ha : a ∈ˢ (realSet : V))
    (hb : b ∈ˢ (realSet : V)) (hab : a ⊆ˢ b) : IsBorel realTopology realSet (halfOpenRealInterval a b) := by
  classical
  by_cases he : a = b
  · rw [he, halfOpenRealInterval_self]
    exact real_borel_sigma.empty_mem
  have hu : halfOpenRealInterval a b = binUnion (orderInterval RealLT realSet a b) (sing a) := by
    apply ext
    intro x
    rw [mem_halfOpenRealInterval, mem_binUnion, mem_orderInterval, mem_sing]
    constructor
    · rintro ⟨hx, hax, hxb⟩
      by_cases h : a = x
      · exact Or.inr h.symm
      · exact Or.inl ⟨hx, ⟨hax, h⟩, hxb⟩
    · rintro (⟨hx, hax, hxb⟩ | rfl)
      · exact ⟨hx, hax.1, hxb⟩
      · exact ⟨ha, Subset.refl _, hab, he⟩
  rw [hu]
  exact real_borel_sigma.union_mem
    (real_open_isBorel ((intervals_basis_orderTopology real_dense real_noEndpoints).1 _
      (mem_intervalBasis.mpr ⟨a, ha, b, hb, rfl⟩)))
    (real_closed_isBorel (real_singleton_closed ha))

/-- **Source:** Jech, Chapter 11, Lebesgue representatives and Lemma 11.13, pp.147–148.
**Statement:** Every subset of the real line has a Borel envelope whose measurable excess subsets are all null.
**Proof:** Apply the sigma-finite envelope argument in the Borel algebra, using unions of the half-open interval covers for upper approximation.
**Formalization:** The Borel envelope belongs to the actual generated Borel family and uses the same Lebesgue measure as Chapter 4. -/
theorem lebesgue_borelEnvelope (hCC : CountableChoice V) {A : V} (hA : A ⊆ˢ (realSet : V)) :
    ∃ B, IsBorel realTopology realSet B ∧ A ⊆ˢ B ∧
      ∀ Z, IsLebesgueMeasurable Z → Z ⊆ˢ diff B A → value (lebesgueOuterMeasure : V) Z = realZero := by
  have houter := lebesgueOuter_isOuterMeasure (V := V) hCC
  have hB : borelSets (realTopology : V) realSet ⊆ˢ caratheodorySets lebesgueOuterMeasure realSet :=
    fun _ h => borel_lebesgue_measurable hCC h
  have hApprox : HasUpperApproximationsIn (lebesgueOuterMeasure : V) realSet (borelSets realTopology realSet) := by
    apply coverOuterMeasure_upperApproximationsIn houter lebesgueCoverCosts_function real_borel_sigma hB
    · intro p hp
      obtain ⟨ha, hb, hab, he⟩ := lebesgueIntervalCode_spec hp
      rw [he, lebesgueCoverSets_value ha hb hab]
      exact halfOpen_isBorel ha hb hab
    · intro p hp
      obtain ⟨ha, hb, hab, he⟩ := lebesgueIntervalCode_spec hp
      rw [he, lebesgueCoverSets_value ha hb hab, lebesgueCoverCosts_value ha hb hab]
      change value (lebesgueOuterMeasure : V) (halfOpenRealInterval _ _) ⊆ˢ _
      rw [lebesgueOuter_halfOpen hCC ha hb hab]
      exact Subset.refl _
  obtain ⟨E, hE, hEX, hfin⟩ := lebesgue_finiteExhaustion (V := V) hCC
  obtain ⟨B, hB, hAB, hnull⟩ := exists_measurableEnvelope_in houter hCC real_borel_sigma hB hApprox hE hEX hfin hA
  exact ⟨B, hB, hAB, fun Z hZ => hnull Z (mem_caratheodorySets.mp hZ)⟩

/-- **Source:** Jech, Chapter 11, Borel representatives of Lebesgue measurable sets, p.147.
**Statement:** Every Lebesgue measurable real set differs from a Borel set by a null set.
**Proof:** Take its Borel envelope; the difference is measurable and lies in the envelope's excess.
**Formalization:** Nullness is equality to zero for the actual outer measure on the internal symmetric difference. -/
theorem lebesgueMeasurable_has_borel_null_representative (hCC : CountableChoice V) {A : V}
    (hA : IsLebesgueMeasurable A) :
    ∃ B, IsBorel realTopology realSet B ∧ value lebesgueOuterMeasure (symmDiff A B) = realZero := by
  obtain ⟨B, hB, hAB, hnull⟩ := lebesgue_borelEnvelope hCC (mem_caratheodorySets.mp hA).1
  refine ⟨B, hB, ?_⟩
  have he : symmDiff A B = diff B A := by
    apply ext
    intro x
    rw [symmDiff, mem_binUnion]
    exact ⟨fun h => h.elim (fun hx => ((mem_diff.mp hx).2 (hAB x (mem_diff.mp hx).1)).elim) id, Or.inr⟩
  rw [he]
  exact hnull _ ((lebesgue_sigmaAlgebra hCC).toIsSetAlgebra.diff_mem (borel_lebesgue_measurable hCC hB) hA)
    (Subset.refl _)

/-- **Source:** Jech, Chapter 11, the Lebesgue measurable family modulo null sets, p.147.
**Statement:** A real subset belongs to the Lebesgue measurable family exactly when it agrees with a Borel set modulo a null symmetric difference.
**Proof:** In the reverse direction, remove and add the two null differences using completeness of the Carathéodory measure.
**Formalization:** Both null differences are actual subsets of the stipulated real carrier. -/
theorem lebesgueMeasurable_iff_borel_mod_null (hCC : CountableChoice V) {A : V} (hA : A ⊆ˢ (realSet : V)) :
    IsLebesgueMeasurable A ↔
      ∃ B, IsBorel realTopology realSet B ∧ value lebesgueOuterMeasure (symmDiff A B) = realZero := by
  refine ⟨lebesgueMeasurable_has_borel_null_representative hCC, ?_⟩
  rintro ⟨B, hB, hn⟩
  have hBM := borel_lebesgue_measurable hCC hB
  have hBR := (mem_caratheodorySets.mp hBM).1
  have hN : symmDiff A B ⊆ˢ (realSet : V) := fun x hx => (mem_binUnion.mp hx).elim
    (fun hx => hA x (mem_diff.mp hx).1) (fun hx => hBR x (mem_diff.mp hx).1)
  have houter := lebesgueOuter_isOuterMeasure (V := V) hCC
  have hn1 := (houter.null_subset hN hn (subset_binUnion_left (diff A B) (diff B A))).1
  have hn2 := (houter.null_subset hN hn (subset_binUnion_right (diff A B) (diff B A))).1
  have hAlg := (lebesgue_sigmaAlgebra (V := V) hCC).toIsSetAlgebra
  have hu : binUnion (diff B (diff B A)) (diff A B) = A := by
    apply ext
    intro x
    simp only [mem_binUnion, mem_diff]
    grind
  rw [← hu]
  exact hAlg.union_mem (hAlg.diff_mem hBM (mem_caratheodorySets.mpr hn2)) (mem_caratheodorySets.mpr hn1)

end Jech.Chapter11
