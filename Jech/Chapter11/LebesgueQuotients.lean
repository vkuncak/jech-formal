import Jech.Chapter11.BorelMeasureHull
import Jech.Chapter11.SetSubalgebraQuotients

/-!
# Borel and measurable sets modulo Lebesgue-null sets

A Lebesgue measurable set agrees with a Borel set outside a Lebesgue-null
set. Thus the classes of measurable sets modulo null sets and the classes
of Borel sets modulo Borel null sets form isomorphic Boolean algebras.
The isomorphism sends each class to its intersection with the Borel family.
A countable union of null sets is null, so both quotients have countable
suprema and infima.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter04
  Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 11, the Borel measure quotient after (11.15),
p.147. **Definition:** The quotient of the real Borel algebra by the
Borel Lebesgue-null ideal.
**Rationale:** Its elements are classes of Borel sets modulo null changes.
**Formalization:** The Borel carrier and the ambient null ideal are the
concrete previously constructed internal families. -/
noncomputable def borelLebesgueQuotient : V :=
  setSubalgebraQuotient realSet (borelSets realTopology realSet) lebesgueNullIdeal

/-- **Source:** Jech, Chapter 11, the measure quotient after (11.15),
p.147. **Definition:** The quotient of the real Lebesgue measurable
algebra by its null ideal.
**Rationale:** Its elements are classes of measurable sets modulo null changes.
**Formalization:** The measurable carrier is the Carathéodory sigma-algebra
of the actual real interval outer measure. -/
noncomputable def lebesgueMeasurableQuotient : V :=
  setSubalgebraQuotient realSet lebesgueMeasurableSets lebesgueNullIdeal

private theorem borel_lebesgue_subalgebra (hCC : CountableChoice V) :
    borelSets (realTopology : V) realSet ⊆ˢ lebesgueMeasurableSets :=
  fun _ hA => borel_lebesgue_measurable hCC hA

/-- **Source:** Jech, Chapter 11, the measure quotient after (11.15),
p.147. **Statement:** The Borel and Lebesgue measurable quotients are
canonically Boolean isomorphic.
**Proof:** Every measurable class has a Borel representative by the
verified Borel hull theorem. Apply the class-intersection isomorphism.
**Formalization:** The map restricts each measurable class to its actual
Borel members, and its two endpoints are independently formed quotients. -/
theorem lebesgueQuotients_isomorphic (hCC : CountableChoice V) :
    let hI := (exercise_7_14 hCC).toIsIdealOn
    IsBooleanIsomorphism
      (setSubalgebraQuotient_isBoolean hI (lebesgue_sigmaAlgebra hCC).toIsSetAlgebra)
      (setSubalgebraQuotient_isBoolean hI (real_borel_sigma (V := V)).toIsSetAlgebra)
      (setSubalgebraQuotientRestriction realSet (borelSets realTopology realSet)
        lebesgueMeasurableSets lebesgueNullIdeal) := by
  dsimp only
  apply setSubalgebraQuotientRestriction_isomorphic (exercise_7_14 hCC).toIsIdealOn
    real_borel_sigma.toIsSetAlgebra (lebesgue_sigmaAlgebra hCC).toIsSetAlgebra
    (borel_lebesgue_subalgebra hCC)
  intro A hA
  obtain ⟨B, hB, hnull⟩ := lebesgueMeasurable_has_borel_null_representative hCC hA
  have hAR := (mem_caratheodorySets.mp hA).1
  have hBR := (real_borel_sigma.toIsSetAlgebra.member_subset hB)
  refine ⟨B, hB, mem_outerNullFamily.mpr ⟨?_, hnull⟩⟩
  intro x hx
  exact (mem_binUnion.mp hx).elim
    (fun h => hAR x (mem_diff.mp h).1) (fun h => hBR x (mem_diff.mp h).1)

/-- **Source:** Jech, Chapter 11, countable completeness of the measure
quotients after (11.15), p.147.
**Statement:** Both the Borel and Lebesgue measurable quotients by null
sets are countably complete Boolean algebras.
**Proof:** Lebesgue-null sets form a countably complete ideal, and both
carrier families are sigma-algebras.
**Formalization:** The quotient objects and their suprema are internal.
Choice is explicit for representative selection. -/
theorem lebesgueQuotients_countablyComplete (hAC : AxiomOfChoice V) :
    let hCC := hAC.countableChoice
    let hI := (exercise_7_14 hCC).toIsIdealOn
    IsCountablyCompleteBooleanAlgebra
        (setSubalgebraQuotient_isBoolean hI (lebesgue_sigmaAlgebra hCC).toIsSetAlgebra) ∧
      IsCountablyCompleteBooleanAlgebra
        (setSubalgebraQuotient_isBoolean hI (real_borel_sigma (V := V)).toIsSetAlgebra) :=
  ⟨setSubalgebraQuotient_countablyComplete hAC (exercise_7_14 hAC.countableChoice)
      (lebesgue_sigmaAlgebra hAC.countableChoice),
    setSubalgebraQuotient_countablyComplete hAC (exercise_7_14 hAC.countableChoice) real_borel_sigma⟩

end Jech.Chapter11
