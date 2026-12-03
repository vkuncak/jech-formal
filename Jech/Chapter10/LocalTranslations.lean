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
  intro x hx y hy hq
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  rw [realSub_add_both (hMR b hb) (hMR a ha) ht] at hq
  exact congrArg (fun z => realAdd z t) (hM a ha b hb hq)

/-- **Source:** Jech, Chapter 10, bounded translates in the proof of the obstruction after (10.2), p.125.
**Definition:** The half-unit interval is the separated subset of the unit interval bounded by the first dyadic radius.
**Rationale:** Positive dyadic translates of this carrier all remain in the unit interval.
**Formalization:** The endpoint is the actual previously constructed cut for one half. -/
noncomputable def halfUnitInterval : V := sep unitInterval (fun x => x ⊆ˢ dyadicRadius empty)

/-- **Source:** Jech, Chapter 10, half-interval reduction for (10.2), p.125.
**Statement:** Twice the first dyadic radius is one.
**Proof:** Transfer the rational equality one half plus one half equals one through the arithmetic embedding.
**Formalization:** Proves the equality of actual real cuts. -/
theorem firstDyadic_double :
    realAdd (dyadicRadius (empty : V)) (dyadicRadius empty) = realOne := by
  have hr : dyadicRational 0 + dyadicRational 0 = 1 := by
    change (1 : Rat) / 2 + 1 / 2 = 1
    grind
  change realAdd (dyadicRadius (vnat 0 : V)) (dyadicRadius (vnat 0 : V)) = realOfRat 1
  rw [dyadicRadius_vnat, realAdd_realOfRat, hr]

/-- **Source:** Jech, Chapter 10, half-interval reduction for (10.2), p.125.
**Statement:** A half-unit point translated by a real between zero and one half remains in the unit interval.
**Proof:** Add the lower and upper bounds and use the doubled-half identity.
**Formalization:** Supplies the exact local-domain condition for translation invariance. -/
theorem halfUnit_translate_subset {N q : V} (hN : N ⊆ˢ halfUnitInterval)
    (hq : q ∈ˢ (realSet : V)) (hq0 : realZero ⊆ˢ q)
    (hqh : q ⊆ˢ dyadicRadius empty) : realTranslate q N ⊆ˢ unitInterval := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  have h := mem_sep.mp (hN x hx)
  have hxI := mem_unitInterval.mp h.1
  refine mem_unitInterval.mpr ⟨realAdd_mem_realSet hxI.1 hq, ?_, ?_⟩
  · have ha : realAdd realZero q ⊆ˢ realAdd x q := realAdd_mono_right hxI.2.1
    rw [realZero_add hq] at ha
    exact Subset.trans hq0 ha
  · have ha : realAdd x q ⊆ˢ realAdd (dyadicRadius empty) q := realAdd_mono_right h.2
    have hb : realAdd (dyadicRadius empty) q ⊆ˢ
        realAdd (dyadicRadius empty) (dyadicRadius empty) := by
      rw [realAdd_comm (dyadicRadius empty) q]
      exact realAdd_mono_right hqh
    exact Subset.trans ha (firstDyadic_double (V := V) ▸ hb)

/-- **Source:** Jech, Chapter 10, upper-half reduction for the translation-invariance obstruction, p.125.
**Statement:** Translating a unit subset whose points lie above one half by negative one half puts it inside the half-unit interval.
**Proof:** Compare the translated point with half minus half and one minus half, then cancel using the doubled-half identity.
**Formalization:** Every arithmetic input is in the existing real carrier. -/
theorem upperHalf_translate_subset {N : V} (hN : N ⊆ˢ unitInterval)
    (hlo : ∀ x, x ∈ˢ N → dyadicRadius empty ⊆ˢ x) :
    realTranslate (realNeg (dyadicRadius empty)) N ⊆ˢ (halfUnitInterval : V) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  have h := mem_unitInterval.mp (hN x hx)
  have hh : dyadicRadius (empty : V) ∈ˢ realSet := dyadicRadius_mem empty
  have hzR := realAdd_mem_realSet h.1 (realNeg_mem_realSet hh)
  have hz0 : realZero ⊆ˢ realAdd x (realNeg (dyadicRadius empty)) := by
    have ha := realAdd_mono_right (z := realNeg (dyadicRadius empty)) (hlo x hx)
    rw [realAdd_neg_cancel hh] at ha
    exact ha
  have hzh : realAdd x (realNeg (dyadicRadius empty)) ⊆ˢ dyadicRadius empty := by
    have ha := realAdd_mono_right (z := realNeg (dyadicRadius empty)) h.2.2
    have he : realAdd realOne (realNeg (dyadicRadius (empty : V))) = dyadicRadius empty := by
      rw [← firstDyadic_double (V := V), realAdd_assoc, realAdd_neg_cancel hh, realAdd_zero hh]
    rw [he] at ha
    exact ha
  have hh1 : dyadicRadius (empty : V) ⊆ˢ realOne :=
    (mem_rationalShiftParameters.mp (dyadicRadius_mem_shiftParameters empty_mem_omega)).2.2
  exact mem_sep.mpr ⟨mem_unitInterval.mpr ⟨hzR, hz0, Subset.trans hzh hh1⟩, hzh⟩

end Jech.Chapter10
