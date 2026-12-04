import Jech.Chapter10.CompleteFilterTransport
import Jech.Chapter10.CardinalMeasures

/-!
# Small unions detected by a complete ultrafilter

## Preparing the measurable-cardinal tree argument

A $\kappa$-complete ultrafilter cannot regard a union of fewer
than $\kappa$ sets as large while regarding every member of that
family as small. Otherwise every complement would be large, their
small-family intersection would be large, and that intersection
would be disjoint from the large union. Properness excludes this.

This observation will select a large successor cone on each level
of a tree. It asserts existence of a large cone at one level at a
time; it does not select an unrelated family of witnesses. The
branch itself will be the actual set of **all** nodes with large
successor cones.

Before using the observation on a tree, transport the cardinal's
measure to the node carrier through an internal bijection. The
existing inverse-image construction already preserves ultrafilters
and $\kappa$-completeness. Small sets remain small under this
transport because the inverse image of a set under an injection
injects into that set. The proof retains that actual restricted
graph, so exclusion of small large sets is justified independently
of any informal identification of the tree with its cardinality.

<details class="proof" markdown="1">
<summary>Proof of the small-union and transport lemmas</summary>

For a small family $\mathcal H$, form its actual complement
image. The image is still smaller than $\kappa$ because
$\mathcal H$ is well-orderable by its size bound. Completeness
makes the intersection of all those complements large. Intersect
it with the proposed large union and take a point of the resulting
nonempty filter member. Union membership puts the point in one
original member; intersection membership puts it in that member's
complement, a contradiction.

For transport, restrict the given injection to the inverse image
of a target subset. Its value graph is an injection into the
target subset. A target subset of size below $\kappa$ therefore
has a small inverse image, which the original cardinal measure
excludes. Pushforward membership is precisely membership of that
inverse image, proving the required exclusion on the new carrier.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, small-level choice of a large cone in Lemma 10.18, p.134.
**Statement:** A large union of a family smaller than kappa has a large member in a kappa-complete ultrafilter.
**Proof:** Otherwise the small family of large complements has a large intersection disjoint from that large union.
**Formalization:** Uses an actual complement image, its proved size bound, and relative family intersection.
**Axiom note:** No additional Choice is needed. -/
theorem completeUltrafilter_small_union_member {U S k H : V} (hk : IsCardinal k)
    (hU : IsUltrafilterOn U S) (hc : IsKappaCompleteFilterOn U S k)
    (hH : H ⊆ˢ power S) (hsmall : CardinalLT H k) (hlarge : sUnion H ∈ˢ U) :
    ∃ A, A ∈ˢ H ∧ A ∈ˢ U := by
  apply Classical.byContradiction
  intro hnone
  let C := image (fun A => diff S A) H
  have hC : C ⊆ˢ U := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    exact (hU.not_mem_iff_complement (mem_power.mp (hH A hA))).mp
      (fun h => hnone ⟨A, hA, h⟩)
  have hi := hc.small_inter_mem hC (cardinalSmall_image hk hsmall (fun A => diff S A))
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr (hU.member_ne_empty (hU.inter_mem hlarge hi))
  have hx' := mem_inter.mp hx
  obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx'.1
  have hxC := (mem_familyInter.mp hx'.2).2 (diff S A) (mem_image.mpr ⟨A, hA, rfl⟩)
  exact (mem_diff.mp hxC).2 hxA

/-- **Source:** Jech, Chapter 10, transport to a tree carrier in Lemma 10.18, p.134.
**Statement:** The inverse image of any target subset under an injection injects into that subset.
**Proof:** Restrict the value graph to the inverse-image carrier; the original injection proves its injectivity.
**Formalization:** Supplies an actual internal cardinal-comparison witness. -/
theorem injection_preimage_cardinalLE {f S T A : V} (hf : IsInjectionFrom f S T) :
    CardinalLE (inverseImage f A) A := by
  refine ⟨graph (inverseImage f A) (value f), graph_isInjectionFrom ?_ ?_⟩
  · intro x hx
    exact ((preimage_mem_iff hf.1).mp hx).2
  · intro x y hx hy he
    exact hf.value_injective ((preimage_mem_iff hf.1).mp hx).1
      ((preimage_mem_iff hf.1).mp hy).1 he

/-- **Source:** Jech, Chapter 10, small sets excluded after measure transport in Lemma 10.18, p.134.
**Statement:** An injective pushforward of a cardinal measure excludes every target subset smaller than the measured cardinal.
**Proof:** Its inverse image injects into the smaller target set and hence is small; the original cardinal measure excludes it.
**Formalization:** No cardinal identification of source and target is assumed.
**Axiom note:** No additional Choice is required once the injection is supplied. -/
theorem IsCardinalMeasure.pushforward_small_not_mem {U k T f A : V}
    (hU : IsCardinalMeasure U k) (hf : IsInjectionFrom f k T)
    (hsmall : CardinalLT A k) : ¬ A ∈ˢ pushforwardFilter f U T := by
  intro hA
  have hpre := injection_preimage_cardinalLE (A := A) hf
  have hs : CardinalLT (inverseImage f A) k := cardinalLT_iff.mpr
    ⟨hpre.trans hsmall.1, fun h => (cardinalLT_iff.mp hsmall).2 (h.trans hpre)⟩
  exact hU.small_not_mem (preimage_subset hf.1 A) hs (mem_pushforwardFilter.mp hA).2

end Jech.Chapter10
