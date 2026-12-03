import Jech.Chapter07.Filters
import Jech.Chapter05.UnionBounds

/-!
# Intersecting more than finitely many large sets

## Countable and cardinal completeness

The filter axioms guarantee closure under finite intersections.
An infinite intersection need not belong to the filter: all the
tails of $\omega$ belong to the cofinite filter, while their
intersection is empty.

A filter is **countably complete**, or **sigma-complete**, when
the intersection of every at most countable family of its members
again belongs to the filter. Dually, a countably complete ideal is
closed under unions of at most countable families.

For a cardinal $\kappa$, **$\kappa$-completeness** requires closure
for families of size strictly less than $\kappa$. The source
usually takes $\kappa$ to be regular and uncountable. We define
the closure property for any bound and put those hypotheses on
the results that need them; this also permits the source's later
question about completeness at a singular cardinal.

All intersections are relative to the carrier $S$. In particular,
the intersection of the empty family is $S$, and the union of
the empty family is empty. These boundary values already belong
to every proper filter and ideal, respectively.

### The size of a family is preserved by duality

Complementation is a bijection between a family of subsets of
$S$ and its complement-image family. Thus it preserves every
cardinality bound used here. The De Morgan laws for arbitrary
families then show that completeness passes from a filter to its
dual ideal and back.

<details class="proof" markdown="1">
<summary>Proof that duality preserves completeness</summary>

Let $H$ be a small family of members of the ideal dual to a filter.
Every complement $S\setminus A$, for $A\in H$, belongs to the
filter. Double complementation makes the complement map injective
and onto its image, so this image family has the same size as $H$.
Its intersection therefore belongs to the complete filter.
That intersection is $S\setminus\bigcup H$, which says precisely
that $\bigcup H$ belongs to the dual ideal.

Starting with an ideal, use the other De Morgan identity:
the complement of an intersection is the union of the complements.
The same proof works with either a strict cardinal bound or
at most countable families.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, equation (7.8), p.77.
**Definition:** A k-complete filter is a proper filter closed under
relative intersections of internal member families of cardinality less than k.
**Rationale:** This extends finite intersection closure to a specified size bound.
**Formalization:** Family size is the actual injection-based CardinalLT;
regularity and cardinalhood of k are hypotheses of subsequent results. -/
structure IsKappaCompleteFilterOn (F S k : V) : Prop extends IsFilterOn F S where
  small_inter_mem : ∀ {H : V}, H ⊆ˢ F → CardinalLT H k → familyInter S H ∈ˢ F

/-- **Source:** Jech, Chapter 7, dual completeness after equation (7.8), p.77.
**Definition:** A k-complete ideal is a proper ideal closed under unions
of internal member families of cardinality less than k.
**Rationale:** Small unions of small sets remain small.
**Formalization:** The union is the internal sUnion, including the empty family. -/
structure IsKappaCompleteIdealOn (I S k : V) : Prop extends IsIdealOn I S where
  small_union_mem : ∀ {H : V}, H ⊆ˢ I → CardinalLT H k → sUnion H ∈ˢ I

/-- **Source:** Jech, Chapter 7, equation (7.7), p.77.
**Definition:** A countably complete filter is a proper filter closed
under relative intersections of at most countable member families.
**Rationale:** Countable intersections may carry strictly more information than finite ones.
**Formalization:** AtMostCountable includes finite and empty families. -/
structure IsCountablyCompleteFilterOn (F S : V) : Prop extends IsFilterOn F S where
  countable_inter_mem : ∀ {H : V}, H ⊆ˢ F → AtMostCountable H → familyInter S H ∈ˢ F

/-- **Source:** Jech, Chapter 7, sigma-ideals after equation (7.7), p.77.
**Definition:** A countably complete ideal is a proper ideal closed
under unions of at most countable member families.
**Rationale:** This is the ideal counterpart of countable filter completeness.
**Formalization:** Uses the same internal countability predicate as earlier chapters. -/
structure IsCountablyCompleteIdealOn (I S : V) : Prop extends IsIdealOn I S where
  countable_union_mem : ∀ {H : V}, H ⊆ˢ I → AtMostCountable H → sUnion H ∈ˢ I

/-- **Source:** Jech, Chapter 7, cardinality preservation in dual completeness, p.77.
**Statement:** Relative complementation is a bijection from a family of
carrier subsets onto its complement image.
**Proof:** Double complementation proves injectivity; image membership gives surjectivity.
**Formalization:** The bijection is an actual graph over the given internal family. -/
theorem complement_family_equinumerous {S H : V} (hH : H ⊆ˢ power S) :
    EquinumerousSets H (image (diff S) H) := by
  refine ⟨graph H (diff S), graph_isBijectionFrom
    (fun A hA => mem_image.mpr ⟨A, hA, rfl⟩) ?_ ?_⟩
  · intro A B hA hB he
    have hh := congrArg (diff S) he
    rwa [relativeComplement_involution (mem_power.mp (hH A hA)),
      relativeComplement_involution (mem_power.mp (hH B hB))] at hh
  · intro A hA
    obtain ⟨B, hB, he⟩ := mem_image.mp hA
    exact ⟨B, hB, he.symm⟩

private theorem complement_family_small {S H k : V}
    (hH : H ⊆ˢ power S) (hsmall : CardinalLT H k) :
    CardinalLT (image (diff S) H) k := by
  have he := complement_family_equinumerous hH
  apply cardinalLT_iff.mpr
  exact ⟨he.symm.cardinalLE.trans hsmall.1,
    fun h => (cardinalLT_iff.mp hsmall).2 (h.trans he.symm.cardinalLE)⟩

private theorem complement_image_in_original {S F H : V} (hH : H ⊆ˢ dualFamily S F) :
    image (diff S) H ⊆ˢ F := by
  intro A hA
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
  exact (mem_dualFamily.mp (hH B hB)).2

private theorem family_union_subset {S H : V} (hH : H ⊆ˢ power S) : sUnion H ⊆ˢ S := by
  intro x hx
  obtain ⟨A, hA, hx⟩ := mem_sUnion.mp hx
  exact mem_power.mp (hH A hA) x hx

/-- **Source:** Jech, Chapter 7, dual k-completeness, p.77.
**Statement:** The dual of a k-complete filter is a k-complete ideal.
**Proof:** Intersect the equally small complement-image family and apply De Morgan.
**Formalization:** No new selection principle is needed to transport the family size. -/
theorem IsKappaCompleteFilterOn.dual {F S k : V} (hF : IsKappaCompleteFilterOn F S k) :
    IsKappaCompleteIdealOn (dualFamily S F) S k := by
  refine ⟨hF.toIsFilterOn.dual, ?_⟩
  intro H hH hsmall
  have hHS : H ⊆ˢ power S := Subset.trans hH sep_subset
  apply mem_dualFamily.mpr
  refine ⟨family_union_subset hHS, ?_⟩
  rw [relativeComplement_sUnion]
  exact hF.small_inter_mem (complement_image_in_original hH)
    (complement_family_small hHS hsmall)

/-- **Source:** Jech, Chapter 7, dual k-completeness, p.77.
**Statement:** The dual of a k-complete ideal is a k-complete filter.
**Proof:** Union the equally small complement-image family and apply De Morgan.
**Formalization:** Empty families retain the relative-intersection convention. -/
theorem IsKappaCompleteIdealOn.dual {I S k : V} (hI : IsKappaCompleteIdealOn I S k) :
    IsKappaCompleteFilterOn (dualFamily S I) S k := by
  refine ⟨hI.toIsIdealOn.dual, ?_⟩
  intro H hH hsmall
  apply mem_dualFamily.mpr
  refine ⟨sep_subset, ?_⟩
  rw [relativeComplement_familyInter]
  exact hI.small_union_mem (complement_image_in_original hH)
    (complement_family_small (Subset.trans hH sep_subset) hsmall)

/-- **Source:** Jech, Chapter 7, dual countable completeness, p.77.
**Statement:** The dual of a countably complete filter is a countably complete ideal.
**Proof:** Images of at most countable families are at most countable; apply De Morgan.
**Formalization:** Requires no simultaneous choice of countable enumerations. -/
theorem IsCountablyCompleteFilterOn.dual {F S : V} (hF : IsCountablyCompleteFilterOn F S) :
    IsCountablyCompleteIdealOn (dualFamily S F) S := by
  refine ⟨hF.toIsFilterOn.dual, ?_⟩
  intro H hH hcount
  apply mem_dualFamily.mpr
  refine ⟨family_union_subset (Subset.trans hH sep_subset), ?_⟩
  rw [relativeComplement_sUnion]
  exact hF.countable_inter_mem (complement_image_in_original hH)
    (atMostCountable_image hcount _)

/-- **Source:** Jech, Chapter 7, dual countable completeness, p.77.
**Statement:** The dual of a countably complete ideal is a countably complete filter.
**Proof:** Apply the countable union law to the complement-image family.
**Formalization:** The proof uses actual family images, unions and relative complements. -/
theorem IsCountablyCompleteIdealOn.dual {I S : V} (hI : IsCountablyCompleteIdealOn I S) :
    IsCountablyCompleteFilterOn (dualFamily S I) S := by
  refine ⟨hI.toIsIdealOn.dual, ?_⟩
  intro H hH hcount
  apply mem_dualFamily.mpr
  refine ⟨sep_subset, ?_⟩
  rw [relativeComplement_familyInter]
  exact hI.countable_union_mem (complement_image_in_original hH)
    (atMostCountable_image hcount _)

end Jech.Chapter07
