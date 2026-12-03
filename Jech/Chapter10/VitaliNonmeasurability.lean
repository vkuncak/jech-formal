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
**Proof:** Apply the exact closed-interval length theorem and the proved rational arithmetic preservation laws.
**Formalization:** Supplies the finite bound used in the positive-measure case. -/
theorem vitaliBoundingInterval_measure (hCC : CountableChoice V) :
    IsLebesgueMeasurable (vitaliBoundingInterval : V) ∧
      value (lebesgueMeasure : V) vitaliBoundingInterval = realOfRat 3 := by
  have hlo : realNeg (realOne : V) ⊆ˢ realOfRat 2 := by
    have he : realNeg (realOne : V) = realOfRat (-1) := realNeg_realOfRat 1
    rw [he]
    exact ((realOfRat_lt_iff (V := V) (-1) 2).mpr (by decide)).1
  have h := lebesgue_interval_measure hCC (realNeg_mem_realSet real_zero_one_mem.2) (realOfRat_mem 2) hlo
    (orderInterval_subset_closed RealLT (realSet : V) (realNeg realOne) (realOfRat 2)) (Subset.refl _)
  refine ⟨h.1, h.2.trans ?_⟩
  change realAdd (realOfRat 2 : V) (realNeg (realNeg realOne)) = realOfRat 3
  rw [realNeg_neg real_zero_one_mem.2]
  have hr : (2 : Rat) + 1 = 3 := (Rat.natCast_add 2 1).symm
  change realAdd (realOfRat 2 : V) (realOfRat 1) = realOfRat 3
  rw [realAdd_realOfRat, hr]

/-- **Source:** Jech, Chapter 10, Exercise 10.1 (Vitali), p.137.
**Statement:** Every maximal rationally separated subset of the unit interval is not Lebesgue measurable.
**Proof:** Its actual bounded rational translates are disjoint, countably infinite, cover a unit interval and lie in an interval of measure three. Zero common measure contradicts coverage; positive common measure contradicts finite-mass threshold finiteness.
**Formalization:** All translates, interval bounds, countability/infinity witnesses, measure-domain facts and exact sums have been constructed and proved.
**Axiom note:** CountableChoice supplies the previously constructed Lebesgue measure; no further Choice is needed for the conditional exercise. -/
theorem exercise_10_1 (hCC : CountableChoice V) {M : V} (hM : IsVitaliRepresentative M) :
    ¬ IsLebesgueMeasurable M := by
  intro hmeas
  let W := vitaliTranslateFamily M
  have hm : IsMeasureOn (lebesgueMeasure : V) lebesgueMeasurableSets realSet := (lebesgue_complete_measure hCC).1
  have hu := unitInterval_lebesgue_measure (V := V) hCC
  have hb := vitaliBoundingInterval_measure (V := V) hCC
  have hW : W ⊆ˢ lebesgueMeasurableSets := by
    intro A hA
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hA
    exact IsLebesgueMeasurable.translate hmeas (rationalRealImage_dense.1 q (mem_rationalShiftParameters.mp hq).1)
  have hc : AtMostCountable W := vitaliTranslateFamily_countable M
  have hd : PairwiseDisjoint W := vitaliTranslateFamily_disjoint hM
  have hsame : ∀ A, A ∈ˢ W → value (lebesgueMeasure : V) A = value lebesgueMeasure M := by
    intro A hA
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hA
    exact lebesgueMeasure_translate hCC hmeas (rationalRealImage_dense.1 q (mem_rationalShiftParameters.mp hq).1)
  have hval := function_value_mem hm.function hmeas
  have hupper := measure_monotone hm hmeas hu.1 hM.1
  rw [hu.2] at hupper
  have hreal := enn_finite_of_subset_real hval real_zero_one_mem.2 hupper
  by_cases hz : value (lebesgueMeasure : V) M = realZero
  · have hsum : ennIndexedSum (lebesgueMeasure : V) W = realZero :=
      ennIndexedSum_zero (fun A hA => (hsame A hA).trans hz)
    have hUnull := (measure_countable_measurable_family_add hm hc hW hd).trans hsum
    have hle := measure_monotone hm hu.1 (hm.sigmaAlgebra.atMostCountable_union_mem hc hW)
      (vitaliTranslateFamily_covers hM)
    rw [hu.2, hUnull] at hle
    exact (realZero_lt_one (V := V)).2 (Subset.antisymm realZero_lt_one.1 hle)
  · have hpositive : RealLT (realZero : V) (value lebesgueMeasure M) :=
      ⟨enn_nonnegative hval, fun he => hz he.symm⟩
    have hBreal : value (lebesgueMeasure : V) vitaliBoundingInterval ∈ˢ realSet := by
      rw [hb.2]
      exact realOfRat_mem 3
    have hfin := measurable_disjoint_threshold_finite hm hc hW hd hb.1 hBreal
      (vitaliTranslateFamily_bounded hM.1) hreal hpositive (by
        intro A hA
        rw [hsame A hA]
        exact Subset.refl _)
    exact vitaliTranslateFamily_infinite hM hfin

/-- **Source:** Jech, Chapter 10, nonmeasurable sets preceding the Measure Problem and Exercise 10.1, pp.125,137.
**Statement:** Under AC there exists an actual non-Lebesgue-measurable subset of the unit interval.
**Proof:** Construct a maximal rationally separated subset by Zorn and apply the conditional Vitali exercise.
**Formalization:** The same constructed internal set is retained as the existential witness.
**Axiom note:** AC is explicit for the representative-set construction and supplies CountableChoice for Lebesgue measure. -/
theorem exists_nonmeasurable_unit_subset (hAC : AxiomOfChoice V) :
    ∃ M : V, M ⊆ˢ unitInterval ∧ ¬ IsLebesgueMeasurable M := by
  obtain ⟨M, hM⟩ := exists_vitaliRepresentative hAC
  exact ⟨M, hM.1, exercise_10_1 hAC.countableChoice hM⟩

end Jech.Chapter10
