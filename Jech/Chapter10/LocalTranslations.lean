import Jech.Chapter10.OrdinalDyadicTranslateFamilies
import Jech.Chapter10.VitaliTranslations
import Jech.Chapter10.TotalMeasures

/-!
# Translation invariance inside the unit interval

## The precise obstruction in the Measure Problem

Equation (10.2) is a geometric requirement in addition to the
measure axioms. For a measure whose carrier is $[0,1]$, it compares
$A$ with $A+t$ whenever both sets lie in that interval. There is
no need to evaluate the measure on a translate outside its domain.

The Vitali exercise proves that the usual Lebesgue measurable sets
do not contain every subset of the interval. A further argument is
needed for the stronger claim in the opening discussion: no
countably additive probability on **all** subsets of $[0,1]$ can
satisfy translation invariance. We prepare that argument using
only translations that stay within the carrier.

Write $h=1/2$ and $J=[0,h]$. If a rationally separated set
$N$ lies in $J$, its translates by the positive dyadic radii
$2^{-(n+1)}$ all stay in $[0,1]$. Distinct such translates
are disjoint. A finite measure cannot assign the same positive
mass to infinitely many disjoint members, so invariance will force
$N$ to be null.

Every rationally separated subset of the whole unit interval can
then be cut at $h$. Its lower part is already in $J$, while
translating its upper part by $-h$ puts that part in $J$ too.
This reduction avoids making any claim about a measure outside
the unit interval. Rational separation is preserved by taking
subsets and by every real translation, because translating both
endpoints leaves their difference unchanged.

<details class="proof" markdown="1">
<summary>Proof of the separation and half-interval facts</summary>

Subset inheritance follows directly from the defining condition.
For translation, write two translated points as $x+t$ and
$y+t$. Their difference is $x-y$, so rational separation of
the original set identifies $x$ and $y$ and hence the translated
points.

The first dyadic radius is $1/2$; its double is one and it is
positive and at most one. If $0\le x\le h$ and
$0\le q\le h$, addition gives $0\le x+q\le1$.
If $h\le x\le1$, subtraction gives
$0\le x-h\le h$. These are inequalities between the actual
Dedekind cuts, derived from the real-field laws already established.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, translation invariance (10.2), p.125.
**Definition:** A graph is translation invariant on the unit interval when every real translate staying in that carrier has the original value.
**Rationale:** The measure on the unit interval must only be evaluated on its own subsets.
**Formalization:** Both the original and translated domain conditions are explicit. -/
def IsTranslationInvariantOnUnit (m : V) : Prop :=
  ∀ A t, A ⊆ˢ unitInterval → t ∈ˢ (realSet : V) →
    realTranslate t A ⊆ˢ unitInterval → value m (realTranslate t A) = value m A

/-- **Source:** Jech, Chapter 10, local form of the Vitali argument, pp.125,137.
**Statement:** A subset of a rationally separated set is rationally separated.
**Proof:** Apply the original separation condition to the same two points.
**Formalization:** No representative or choice of points is added. -/
theorem IsRationallySeparated.subset {M N : V} (hM : IsRationallySeparated M)
    (hNM : N ⊆ˢ M) : IsRationallySeparated N :=
  fun x hx y hy hq => hM x (hNM x hx) y (hNM y hy) hq

/-- **Source:** Jech, Chapter 10, local form of the Vitali argument, pp.125,137.
**Statement:** Every real translation preserves rational separation of a real subset.
**Proof:** The difference of the translated points equals the original difference, so separation identifies the original points.
**Formalization:** Uses the actual Replacement image and proved cancellation identity. -/
theorem IsRationallySeparated.translate {M t : V} (hM : IsRationallySeparated M)
    (hMR : M ⊆ˢ realSet) (ht : t ∈ˢ (realSet : V)) :
    IsRationallySeparated (realTranslate t M) := by
  have hR := realOrdinalSet_eq_realSet (V := V)
  simpa only [isOrdinalRationallySeparated_iff, ordinalRealTranslate_eq_realTranslate] using
    (isOrdinalRationallySeparated_iff.mpr hM).translate (hR.symm ▸ hMR) (hR.symm ▸ ht)

/-- **Source:** Jech, Chapter 10, bounded translates in the proof of the obstruction after (10.2), p.125.
**Definition:** The half-unit interval is the separated subset of the unit interval bounded by the first dyadic radius.
**Rationale:** Positive dyadic translates of this carrier all remain in the unit interval.
**Formalization:** The endpoint is the actual previously constructed cut for one half. -/
noncomputable def halfUnitInterval : V := sep unitInterval (fun x => x ⊆ˢ dyadicRadius empty)

/-- **Source:** Jech, Chapter 10, the half-interval reduction after (10.2), p. 125.
**Statement:** The ordinal half-unit interval equals the existing half-unit interval.
**Proof:** The unit intervals and first dyadic radius agree.
**Formalization:** The equality is between the actual Separation subsets. -/
theorem ordinalHalfUnitInterval_eq : (ordinalHalfUnitInterval : V) = halfUnitInterval := by
  simp only [ordinalHalfUnitInterval, halfUnitInterval, ordinalUnitInterval_eq,
    dyadicOrdinalRadius_eq (empty_mem_omega (V := V))]

/-- **Source:** Jech, Chapter 10, half-interval reduction for (10.2), p.125.
**Statement:** Twice the first dyadic radius is one.
**Proof:** Compare the two descriptions of the first cut, then double the ordinal dyadic radius.
**Formalization:** Proves the equality of actual real cuts. -/
theorem firstDyadic_double :
    realAdd (dyadicRadius (empty : V)) (dyadicRadius empty) = realOne := by
  simpa only [realOrdinalAdd_eq, realOrdinalOne_eq, dyadicOrdinalRadius_eq (empty_mem_omega (V := V))]
    using (ordinalFirstDyadic_double (V := V))

/-- **Source:** Jech, Chapter 10, half-interval reduction for (10.2), p.125.
**Statement:** A half-unit point translated by a real between zero and one half remains in the unit interval.
**Proof:** Add the lower and upper bounds and use the doubled-half identity.
**Formalization:** Supplies the exact local-domain condition for translation invariance. -/
theorem halfUnit_translate_subset {N q : V} (hN : N ⊆ˢ halfUnitInterval)
    (hq : q ∈ˢ (realSet : V)) (hq0 : realZero ⊆ˢ q)
    (hqh : q ⊆ˢ dyadicRadius empty) : realTranslate q N ⊆ˢ unitInterval := by
  have hH := ordinalHalfUnitInterval_eq (V := V)
  have hR := realOrdinalSet_eq_realSet (V := V)
  have h0 := realOrdinalZero_eq (V := V)
  have hh := dyadicOrdinalRadius_eq (empty_mem_omega (V := V))
  simpa only [ordinalRealTranslate_eq_realTranslate, ordinalUnitInterval_eq] using
    ordinalHalfUnit_translate_subset (hH.symm ▸ hN) (hR.symm ▸ hq) (h0.symm ▸ hq0) (hh.symm ▸ hqh)

/-- **Source:** Jech, Chapter 10, upper-half reduction for the translation-invariance obstruction, p.125.
**Statement:** Translating a unit subset whose points lie above one half by negative one half puts it inside the half-unit interval.
**Proof:** Compare the translated point with half minus half and one minus half, then cancel using the doubled-half identity.
**Formalization:** Every arithmetic input is in the existing real carrier. -/
theorem upperHalf_translate_subset {N : V} (hN : N ⊆ˢ unitInterval)
    (hlo : ∀ x, x ∈ˢ N → dyadicRadius empty ⊆ˢ x) :
    realTranslate (realNeg (dyadicRadius empty)) N ⊆ˢ (halfUnitInterval : V) := by
  have hI := ordinalUnitInterval_eq (V := V)
  have hh := dyadicOrdinalRadius_eq (empty_mem_omega (V := V))
  have h := ordinalUpperHalf_translate_subset (hI.symm ▸ hN) (fun x hx => hh.symm ▸ hlo x hx)
  rw [hh] at h
  simpa only [ordinalRealTranslate_eq_realTranslate, realOrdinalNeg_eq, ordinalHalfUnitInterval_eq] using h

end Jech.Chapter10
