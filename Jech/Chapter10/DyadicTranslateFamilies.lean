import Jech.Chapter10.LocalTranslations

/-!
# Infinitely many translates that remain in the carrier

## A concrete family for the local measure argument

Let $N\subseteq[0,1/2]$ be rationally separated. Consider
the internal family

$$\mathcal D_N=\{N+2^{-(n+1)}:n<\omega\}.$$

Every member lies in $[0,1]$. The shifts are positive rationals
bounded by $1/2$, and they are all distinct. Consequently
distinct members of the family are disjoint. The family is at most
countable since it is the image of $\omega$.

If $N$ is nonempty, the family is infinite as well. This last
condition needs a proof: the image of an infinite set can be finite
when many parameters give the same value. Here equal translates
at distinct shifts would have a common point, contradicting
disjointness. Thus the actual parameter graph is injective.

This family will let us use countable additivity entirely inside
the unit interval. No extension of the measure to the real line
is part of the argument.

<details class="proof" markdown="1">
<summary>Proof of the countability, disjointness and bounds</summary>

Use the dyadic radius graph constructed for the Baire metric.
Its positive values are rational, and its monotonicity bounds
every value by its first value, one half. The half-interval
translation lemma therefore gives the carrier inclusion.

Decode two family members into their indices. Distinct translates
must have different shifts, and rational separation makes them
disjoint. For injectivity, fix one point of the nonempty original
set. If two parameters gave the same translated set, its translated
point would belong to both sets. Disjointness then identifies the
shifts; strict decrease of the dyadic radii identifies the indices.
The resulting injection of $\omega$ excludes finiteness.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, the translation-invariance obstruction after (10.2), p.125.
**Definition:** The dyadic translate family is the image of omega under translation of N by the corresponding dyadic radius.
**Rationale:** Gives infinitely many potential equal-mass disjoint sets inside the unit interval.
**Formalization:** An actual Replacement image using the existing dyadic cuts. -/
noncomputable def dyadicTranslateFamily (N : V) : V :=
  image (fun n => realTranslate (dyadicRadius n) N) omega

/-- **Source:** Jech, Chapter 10, countable additivity in the local Vitali argument, p.125.
**Statement:** Every dyadic translate family is at most countable.
**Proof:** It is an image of the countable internal natural carrier.
**Formalization:** This claim does not assume the image map is injective. -/
theorem dyadicTranslateFamily_countable (N : V) : AtMostCountable (dyadicTranslateFamily N) :=
  atMostCountable_image (Or.inr omega_countable) (fun n => realTranslate (dyadicRadius n) N)

/-- **Source:** Jech, Chapter 10, disjoint translates in the obstruction after (10.2), p.125.
**Statement:** The dyadic translate family of a rationally separated real subset is pairwise disjoint.
**Proof:** Decode the shifts; equal shifts would give equal members, and distinct rational shifts have disjoint translates.
**Formalization:** Checks literal disjointness of the internal family members. -/
theorem dyadicTranslateFamily_disjoint {N : V} (hN : IsRationallySeparated N)
    (hNR : N ⊆ˢ realSet) : PairwiseDisjoint (dyadicTranslateFamily N) := by
  intro A B hA hB hne
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hB
  exact rational_translates_disjoint hN hNR
    (mem_rationalShiftParameters.mp (dyadicRadius_mem_shiftParameters hi)).1
    (mem_rationalShiftParameters.mp (dyadicRadius_mem_shiftParameters hj)).1
    (fun he => hne (congrArg (fun q => realTranslate q N) he))

/-- **Source:** Jech, Chapter 10, keeping translations inside the domain in (10.2), p.125.
**Statement:** The union of all dyadic translates of a half-unit subset stays in the unit interval.
**Proof:** Every shift is positive and at most the first dyadic radius, so apply the local interval bound to each member.
**Formalization:** Supplies the exact measurable containing set for the later finite-mass bound. -/
theorem dyadicTranslateFamily_bounded {N : V} (hN : N ⊆ˢ halfUnitInterval) :
    sUnion (dyadicTranslateFamily N) ⊆ˢ (unitInterval : V) := by
  intro x hx
  obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hA
  exact halfUnit_translate_subset hN (dyadicRadius_mem n) (dyadicRadius_pos n).1
    (dyadicRadius_antitone empty_mem_omega hn (empty_subset n)) x hxA

/-- **Source:** Jech, Chapter 10, infinitude in the local Vitali argument, p.125.
**Statement:** For a nonempty rationally separated real subset, the dyadic translate graph is injective.
**Proof:** A fixed original point makes equal translates overlap; disjointness identifies their rational shifts, and strict decrease identifies their natural indices.
**Formalization:** The exact internal injection has omega as domain and the actual translate family as codomain. -/
theorem dyadicTranslate_injection {N : V} (hN : IsRationallySeparated N)
    (hNR : N ⊆ˢ realSet) (hne : ∃ x, x ∈ˢ N) :
    IsInjectionFrom (graph omega (fun n => realTranslate (dyadicRadius n) N))
      omega (dyadicTranslateFamily N) := by
  obtain ⟨x, hx⟩ := hne
  apply graph_isInjectionFrom
  · intro n hn
    exact mem_image.mpr ⟨n, hn, rfl⟩
  · intro i j hi hj he
    have hr : dyadicRadius i = dyadicRadius j := by
      apply Classical.byContradiction
      intro hne
      have hd := rational_translates_disjoint hN hNR
        (mem_rationalShiftParameters.mp (dyadicRadius_mem_shiftParameters hi)).1
        (mem_rationalShiftParameters.mp (dyadicRadius_mem_shiftParameters hj)).1 hne
      have hp : realAdd x (dyadicRadius i) ∈ˢ realTranslate (dyadicRadius i) N :=
        mem_image.mpr ⟨x, hx, rfl⟩
      exact hd _ hp (he ▸ hp)
    rcases (ordinal_natural hi).trichotomy (ordinal_natural hj) with hij | hij | hji
    · exact ((dyadicRadius_strict hi hj hij).2 hr.symm).elim
    · exact hij
    · exact ((dyadicRadius_strict hj hi hji).2 hr).elim

/-- **Source:** Jech, Chapter 10, infinitude in the local Vitali argument, p.125.
**Statement:** The dyadic translate family of a nonempty rationally separated real subset is infinite.
**Proof:** Its proved natural-indexed injection witnesses Dedekind infinitude, which implies infinitude.
**Formalization:** No Choice is used to infer infinity from a merely infinite parameter set. -/
theorem dyadicTranslateFamily_infinite {N : V} (hN : IsRationallySeparated N)
    (hNR : N ⊆ˢ realSet) (hne : ∃ x, x ∈ˢ N) :
    InfiniteSet (dyadicTranslateFamily N) :=
  (dedekindInfinite_of_omega_cardinalLE ⟨_, dyadicTranslate_injection hN hNR hne⟩).infinite

end Jech.Chapter10
