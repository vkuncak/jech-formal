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

/-- **Source:** Jech, Chapter 10, the local dyadic family after (10.2), p. 125.
**Statement:** The ordinal dyadic translate family equals the existing dyadic translate family.
**Proof:** At each finite ordinal index, the dyadic radius and its translated set agree.
**Formalization:** The exact equality compares the internal image sets. -/
theorem ordinalDyadicTranslateFamily_eq (N : V) :
    ordinalDyadicTranslateFamily N = dyadicTranslateFamily N := by
  apply ext
  intro A
  constructor
  · intro hA
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hA
    exact mem_image.mpr ⟨n, hn, by rw [ordinalRealTranslate_eq_realTranslate, dyadicOrdinalRadius_eq hn]⟩
  · intro hA
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hA
    exact mem_image.mpr ⟨n, hn, by rw [ordinalRealTranslate_eq_realTranslate, dyadicOrdinalRadius_eq hn]⟩

/-- **Source:** Jech, Chapter 10, the local dyadic family after (10.2), p. 125.
**Statement:** The ordinal dyadic translate graph equals the existing graph of dyadic translates.
**Proof:** Both graphs have domain omega and the same translated set as value at each index.
**Formalization:** The graphs themselves agree as sets of ordered pairs. -/
theorem ordinalDyadicTranslateGraph_eq (N : V) :
    ordinalDyadicTranslateGraph N = graph omega (fun n => realTranslate (dyadicRadius n) N) := by
  unfold ordinalDyadicTranslateGraph ordinalDyadicTranslateFamily
  rw [boundedGraph_eq_graph (fun n hn => mem_image.mpr ⟨n, hn, rfl⟩)]
  apply graph_congr
  intro n hn
  rw [ordinalRealTranslate_eq_realTranslate, dyadicOrdinalRadius_eq hn]

/-- **Source:** Jech, Chapter 10, countable additivity in the local Vitali argument, p.125.
**Statement:** Every dyadic translate family is at most countable.
**Proof:** It is an image of the countable internal natural carrier.
**Formalization:** This claim does not assume the image map is injective. -/
theorem dyadicTranslateFamily_countable (N : V) : AtMostCountable (dyadicTranslateFamily N) :=
  ordinalDyadicTranslateFamily_eq N ▸ ordinalDyadicTranslateFamily_countable N

/-- **Source:** Jech, Chapter 10, disjoint translates in the obstruction after (10.2), p.125.
**Statement:** The dyadic translate family of a rationally separated real subset is pairwise disjoint.
**Proof:** Decode the shifts; equal shifts would give equal members, and distinct rational shifts have disjoint translates.
**Formalization:** Checks literal disjointness of the internal family members. -/
theorem dyadicTranslateFamily_disjoint {N : V} (hN : IsRationallySeparated N)
    (hNR : N ⊆ˢ realSet) : PairwiseDisjoint (dyadicTranslateFamily N) := by
  have hR := realOrdinalSet_eq_realSet (V := V)
  simpa only [ordinalDyadicTranslateFamily_eq] using
    ordinalDyadicTranslateFamily_disjoint (isOrdinalRationallySeparated_iff.mpr hN) (hR.symm ▸ hNR)

/-- **Source:** Jech, Chapter 10, keeping translations inside the domain in (10.2), p.125.
**Statement:** The union of all dyadic translates of a half-unit subset stays in the unit interval.
**Proof:** Every shift is positive and at most the first dyadic radius, so apply the local interval bound to each member.
**Formalization:** Supplies the exact measurable containing set for the later finite-mass bound. -/
theorem dyadicTranslateFamily_bounded {N : V} (hN : N ⊆ˢ halfUnitInterval) :
    sUnion (dyadicTranslateFamily N) ⊆ˢ (unitInterval : V) := by
  have hH := ordinalHalfUnitInterval_eq (V := V)
  simpa only [ordinalDyadicTranslateFamily_eq, ordinalUnitInterval_eq] using
    ordinalDyadicTranslateFamily_bounded (hH.symm ▸ hN)

/-- **Source:** Jech, Chapter 10, infinitude in the local Vitali argument, p.125.
**Statement:** For a nonempty rationally separated real subset, the dyadic translate graph is injective.
**Proof:** A fixed original point makes equal translates overlap; disjointness identifies their rational shifts, and strict decrease identifies their natural indices.
**Formalization:** The exact internal injection has omega as domain and the actual translate family as codomain. -/
theorem dyadicTranslate_injection {N : V} (hN : IsRationallySeparated N)
    (hNR : N ⊆ˢ realSet) (hne : ∃ x, x ∈ˢ N) :
    IsInjectionFrom (graph omega (fun n => realTranslate (dyadicRadius n) N))
      omega (dyadicTranslateFamily N) := by
  have hR := realOrdinalSet_eq_realSet (V := V)
  simpa only [ordinalDyadicTranslateGraph_eq, ordinalDyadicTranslateFamily_eq] using
    ordinalDyadicTranslateGraph_injection (isOrdinalRationallySeparated_iff.mpr hN) (hR.symm ▸ hNR) hne

/-- **Source:** Jech, Chapter 10, infinitude in the local Vitali argument, p.125.
**Statement:** The dyadic translate family of a nonempty rationally separated real subset is infinite.
**Proof:** Its proved natural-indexed injection witnesses Dedekind infinitude, which implies infinitude.
**Formalization:** No Choice is used to infer infinity from a merely infinite parameter set. -/
theorem dyadicTranslateFamily_infinite {N : V} (hN : IsRationallySeparated N)
    (hNR : N ⊆ˢ realSet) (hne : ∃ x, x ∈ˢ N) :
    InfiniteSet (dyadicTranslateFamily N) := by
  have hR := realOrdinalSet_eq_realSet (V := V)
  simpa only [ordinalDyadicTranslateFamily_eq] using
    ordinalDyadicTranslateFamily_infinite (isOrdinalRationallySeparated_iff.mpr hN) (hR.symm ▸ hNR) hne

end Jech.Chapter10
