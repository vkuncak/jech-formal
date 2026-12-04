import Jech.Chapter10.VitaliCoverBounds
import Jech.Chapter10.LebesgueTranslations
import Jech.Chapter10.MeasurableFamilySums

/-!
# Exercise 10.1 — A Vitali set is not Lebesgue measurable

**Statement.** Let $M$ be a subset of $[0,1]$ that is maximal
under inclusion subject to the following property: whenever
$x,y\in M$ are distinct, the difference $x-y$ is irrational.
Prove that $M$ is not Lebesgue measurable.

The preceding constructions now supply all the objects in the
hint. The translates $M+q$, for rational $q\in[-1,1]$, form
an infinite, at most countable, pairwise disjoint family. Their
union contains $[0,1]$ and is contained in $[-1,2]$. Lebesgue
measure of these intervals is respectively one and three.

If $M$ were measurable, every translate would be measurable
and would have the same measure as $M$. There are only two
possibilities for that nonnegative value: zero or positive. The
two interval bounds exclude these possibilities in opposite ways.
This explains why the argument needs both coverage of a set of
positive measure and containment in a set of finite measure.

The theorem is conditional on the maximal set in the exercise.
Its proof uses the Countable Choice already recorded in the
construction of Lebesgue measure. To conclude that a nonmeasurable
subset actually exists, the following corollary supplies such an
$M$ through the previously proved Zorn construction under AC.
The same internal set is retained as the nonmeasurable witness.

<details class="proof" markdown="1">
<summary>Solution to Exercise 10.1</summary>

Assume $M$ is measurable and write $c=\mu(M)$. It is contained
in the unit interval, so $0\le c\le1$, and in particular
$c$ is a finite real. Translation invariance makes the measure
of every member of the translated family equal to $c$.

If $c=0$, countable additivity gives measure zero to the union.
Its containment of the unit interval would then give
$1\le0$, a contradiction.

If $c>0$, the union lies in the measurable interval $[-1,2]$,
whose measure is three. The finite-mass threshold theorem makes
any countable disjoint measurable family inside this interval
with all member measures at least $c$ finite. Our translated
family is infinite, again a contradiction. Thus $M$ cannot be
Lebesgue measurable. Finally, AC supplies a maximal representative
set, proving existence of an actual nonmeasurable unit-interval
subset.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, unit-interval bound in Exercise 10.1, p.137.
**Statement:** The unit interval is Lebesgue measurable and has measure one.
**Proof:** Specialize the already calibrated closed-interval theorem and simplify subtraction of zero.
**Formalization:** Uses the same actual unit carrier and Lebesgue graph as the earlier chapters. -/
theorem unitInterval_lebesgue_measure (hCC : CountableChoice V) :
    IsLebesgueMeasurable (unitInterval : V) ∧ value (lebesgueMeasure : V) unitInterval = realOne := by
  have h := lebesgue_interval_measure hCC real_zero_one_mem.1 real_zero_one_mem.2 realZero_lt_one.1
    (orderInterval_subset_closed RealLT (realSet : V) realZero realOne) (Subset.refl _)
  rw [← unitInterval_eq_closedOrderInterval] at h
  refine ⟨h.1, h.2.trans ?_⟩
  change realAdd (realOne : V) (realNeg realZero) = realOne
  rw [realNeg_zero, realAdd_zero real_zero_one_mem.2]

/-- **Source:** Jech, Chapter 10, three-unit-interval bound in Exercise 10.1, p.137.
**Statement:** The bounding interval from minus one to two is measurable and has measure three.
**Proof:** Apply the closed-interval length theorem and the successor equation of the ordinal real numeral.
**Formalization:** The endpoint and its length are ordinal rational principal cuts. -/
theorem vitaliBoundingInterval_measure_ordinal (hCC : CountableChoice V) :
    IsLebesgueMeasurable (vitaliBoundingInterval : V) ∧
      value (lebesgueMeasure : V) vitaliBoundingInterval = realOrdinalNat (vsucc (vsucc (vsucc empty))) := by
  let two := vsucc (vsucc (empty : V))
  have htwo : two ∈ˢ (omega : V) := vsucc_mem_omega (vsucc_mem_omega empty_mem_omega)
  have hlo : realNeg (realOne : V) ⊆ˢ realOrdinalNat two := by
    have hz := realNeg_mono (realZero_lt_one (V := V)).1
    rw [realNeg_zero] at hz
    have hu : (realOne : V) ⊆ˢ realOrdinalNat two := by
      change (realOne : V) ⊆ˢ realOrdinalNat (vsucc (vsucc empty))
      rw [realOrdinalNat_succ (vsucc_mem_omega empty_mem_omega), realOrdinalNat_one]
      have hh := realAdd_mono_right (z := (realOne : V)) realZero_lt_one.1
      rwa [realZero_add real_zero_one_mem.2] at hh
    exact Subset.trans hz (Subset.trans realZero_lt_one.1 hu)
  have h := lebesgue_interval_measure hCC (realNeg_mem_realSet real_zero_one_mem.2) (realOrdinalNat_mem htwo) hlo
    (orderInterval_subset_closed RealLT (realSet : V) (realNeg realOne) (realOrdinalNat two)) (Subset.refl _)
  refine ⟨h.1, h.2.trans ?_⟩
  change realAdd (realOrdinalNat two) (realNeg (realNeg realOne)) = realOrdinalNat (vsucc two)
  rw [realNeg_neg real_zero_one_mem.2, realOrdinalNat_succ htwo]

/-- **Source:** Jech, Chapter 10, three-unit-interval bound in Exercise 10.1, p.137.
**Statement:** The ordinal length-three result agrees with the earlier real numeral presentation.
**Proof:** Apply the ordinal measure result and compare the two representations of three.
**Formalization:** The measure and carrier are the same internal sets. -/
theorem vitaliBoundingInterval_measure (hCC : CountableChoice V) :
    IsLebesgueMeasurable (vitaliBoundingInterval : V) ∧
      value (lebesgueMeasure : V) vitaliBoundingInterval = realOfRat 3 := by
  have h := vitaliBoundingInterval_measure_ordinal (V := V) hCC
  have hthree := vsucc_mem_omega (vsucc_mem_omega (vsucc_mem_omega (empty_mem_omega (V := V))))
  exact ⟨h.1, h.2.trans ((realOrdinalNat_eq hthree).trans (realNat_vnat 3))⟩

/-- **Source:** Jech, Chapter 10, Exercise 10.1 (Vitali), p.137.
**Statement:** Every ordinal Vitali representative set is non-Lebesgue-measurable.
**Proof:** Its actual bounded rational translates are disjoint, countably infinite, cover a unit interval and lie in an interval of measure three. Zero common measure contradicts coverage; positive common measure contradicts finite-mass threshold finiteness.
**Formalization:** The translate family and interval bounds use ordinal rational cuts, with exact agreement at the Lebesgue measure interfaces.
**Axiom note:** CountableChoice supplies the previously constructed Lebesgue measure; no further Choice is needed for the conditional exercise. -/
theorem exercise_10_1_ordinal (hCC : CountableChoice V) {M : V} (hM : IsOrdinalVitaliRepresentative M) :
    ¬ IsLebesgueMeasurable M := by
  intro hmeas
  let W := ordinalVitaliTranslateFamily M
  have hR := realOrdinalSet_eq_realSet (V := V)
  have hI := ordinalUnitInterval_eq (V := V)
  have hB := ordinalVitaliBoundingInterval_eq (V := V)
  have hshift {q : V} (hq : q ∈ˢ ordinalRationalShiftParameters) : q ∈ˢ realSet :=
    hR ▸ ordinalRationalReals_subset q (mem_sep.mp hq).1
  have hm : IsMeasureOn (lebesgueMeasure : V) lebesgueMeasurableSets realSet := (lebesgue_complete_measure hCC).1
  have hu := unitInterval_lebesgue_measure (V := V) hCC
  have hb := vitaliBoundingInterval_measure_ordinal (V := V) hCC
  have hW : W ⊆ˢ lebesgueMeasurableSets := by
    intro A hA
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hA
    rw [ordinalRealTranslate_eq_realTranslate]
    exact IsLebesgueMeasurable.translate hmeas (hshift hq)
  have hc : AtMostCountable W := ordinalVitaliTranslateFamily_countable M
  have hd : PairwiseDisjoint W := ordinalVitaliTranslateFamily_disjoint hM
  have hsame : ∀ A, A ∈ˢ W → value (lebesgueMeasure : V) A = value lebesgueMeasure M := by
    intro A hA
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hA
    rw [ordinalRealTranslate_eq_realTranslate]
    exact lebesgueMeasure_translate hCC hmeas (hshift hq)
  have hval := function_value_mem hm.function hmeas
  have hupper := measure_monotone hm hmeas hu.1 (hI ▸ hM.1)
  rw [hu.2] at hupper
  have hreal := enn_finite_of_subset_real hval real_zero_one_mem.2 hupper
  by_cases hz : value (lebesgueMeasure : V) M = realZero
  · have hsum : ennIndexedSum (lebesgueMeasure : V) W = realZero :=
      ennIndexedSum_zero (fun A hA => (hsame A hA).trans hz)
    have hUnull := (measure_countable_measurable_family_add hm hc hW hd).trans hsum
    have hle := measure_monotone hm hu.1 (hm.sigmaAlgebra.atMostCountable_union_mem hc hW)
      (hI ▸ ordinalVitaliTranslateFamily_covers hM)
    rw [hu.2, hUnull] at hle
    exact (realZero_lt_one (V := V)).2 (Subset.antisymm realZero_lt_one.1 hle)
  · have hpositive : RealLT (realZero : V) (value lebesgueMeasure M) :=
      ⟨enn_nonnegative hval, fun he => hz he.symm⟩
    have hBreal : value (lebesgueMeasure : V) vitaliBoundingInterval ∈ˢ realSet := by
      rw [hb.2]
      exact realOrdinalNat_mem (vsucc_mem_omega (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega)))
    have hfin := measurable_disjoint_threshold_finite hm hc hW hd hb.1 hBreal
      (hB ▸ ordinalVitaliTranslateFamily_bounded hM.1) hreal hpositive (by
        intro A hA
        rw [hsame A hA]
        exact Subset.refl _)
    exact ordinalVitaliTranslateFamily_infinite hM hfin

/-- **Source:** Jech, Chapter 10, Exercise 10.1 (Vitali), p. 137.
**Statement:** Every maximal rationally separated subset of the unit interval is non-Lebesgue-measurable.
**Proof:** Identify the representative predicate with its ordinal rational cut version and apply the ordinal Vitali argument.
**Formalization:** The representative is the same internal set in both predicates. -/
theorem exercise_10_1 (hCC : CountableChoice V) {M : V} (hM : IsVitaliRepresentative M) :
    ¬ IsLebesgueMeasurable M :=
  exercise_10_1_ordinal hCC (isOrdinalVitaliRepresentative_iff.mpr hM)

/-- **Source:** Jech, Chapter 10, nonmeasurable sets preceding the Measure Problem and Exercise 10.1, pp.125,137.
**Statement:** Under AC there exists an actual non-Lebesgue-measurable subset of the unit interval.
**Proof:** Construct a maximal rationally separated subset by Zorn and apply the conditional Vitali exercise.
**Formalization:** The same constructed internal set is retained as the existential witness.
**Axiom note:** AC is explicit for the representative-set construction and supplies CountableChoice for Lebesgue measure. -/
theorem exists_nonmeasurable_unit_subset (hAC : AxiomOfChoice V) :
    ∃ M : V, M ⊆ˢ unitInterval ∧ ¬ IsLebesgueMeasurable M := by
  obtain ⟨M, hM⟩ := exists_ordinalVitaliRepresentative hAC
  exact ⟨M, (ordinalUnitInterval_eq (V := V)) ▸ hM.1, exercise_10_1_ordinal hAC.countableChoice hM⟩

end Jech.Chapter10
