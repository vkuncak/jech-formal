import Jech.Chapter07.CountablePseudointersections
import Jech.Chapter07.IndexedCompleteness
import Jech.Chapter04.BackAndForth

/-!
# Decreasing sequences up to finite error

## Why countable histories have a next stage

In the transfinite construction of Theorem 7.8, each stage is an infinite
subset of $\omega$, and a later stage is almost contained in every earlier
stage. We call such an internal sequence an **almost decreasing sequence**.
At a countable stage, its range has an infinite pseudointersection.

The point needing verification is finite consistency. Take finitely many
members of the range. Choose their least indices, then take the greatest of
those finitely many indices. The set at that last index is almost contained
in each chosen member, hence almost contained in their intersection.
Because it is infinite, that intersection is infinite too. The preceding
countable pseudointersection theorem now applies to the whole range.

<details class="proof" markdown="1">
<summary>Finite histories, their last index, and countable lower bounds</summary>

Almost containment in a finite intersection follows by induction from the
binary intersection law: the new exception set is contained in the finite
union of the former exception sets. The empty intersection is the carrier.

For a nonempty finite range family, the least-preimage map gives a finite
family of indices in the ordinal domain. Its greatest member is still a
domain index; ordinal comparison identifies each selected index with that
last index or places it earlier. The sequence hypothesis supplies the
required almost containments. No witness is needed in the empty-family
case, whose intersection is $\omega$.

When the ordinal domain is at most countable, its range is also at most
countable by the canonical least-preimage injection. We therefore obtain
one infinite set almost contained in every value of the history, including
histories of length zero. All constructions are internal and require no
additional Choice hypothesis.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, finite-error calculus for Theorem 7.8, p.77.
**Statement:** Almost containment in every member of a finite family implies almost containment in its relative intersection.
**Proof:** Induct on the finite family using the binary intersection law.
**Formalization:** The original set lies in the relative carrier, handling the empty-family boundary. -/
theorem AlmostSubset.finite_familyInter {X S H : V} (hXS : X ⊆ˢ S)
    (hH : FiniteSet H) (hm : ∀ A, A ∈ˢ H → AlmostSubset X A) :
    AlmostSubset X (familyInter S H) := by
  apply finiteSet_induction
    (fun H => (∀ A, A ∈ˢ H → AlmostSubset X A) → AlmostSubset X (familyInter S H)) ?_ ?_ hH hm
  · intro _
    rw [familyInter_empty]
    exact almostSubset_of_subset hXS
  · intro K A _hk ih hmem
    rw [familyInter_adjoin]
    exact (ih (fun B hB => hmem B (mem_binUnion.mpr (Or.inl hB)))).inter
      (hmem A (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))))

/-- **Source:** Jech, Chapter 7, transfinite sequence in Theorem 7.8, p.77.
**Definition:** An almost decreasing sequence has infinite natural-subset values, with each later value almost contained in every earlier value.
**Rationale:** Finite-error coherence survives countable limit stages.
**Formalization:** The sequence is an actual function graph on its specified ordinal domain. -/
structure IsAlmostDecreasingSequence (f a : V) : Prop where
  isFunctionFrom : IsFunctionFrom f a (power omega)
  infinite : ∀ i, i ∈ˢ a → InfiniteSet (value f i)
  decreasing : ∀ i j, i ∈ˢ a → j ∈ˢ a → i ∈ˢ j → AlmostSubset (value f j) (value f i)

/-- **Source:** Jech, Chapter 7, finite consistency of the history in Theorem 7.8, p.77.
**Statement:** The range of an almost decreasing ordinal sequence has infinite intersections for every finite subfamily.
**Proof:** Take the greatest of the finite family's least preimage indices and compare its infinite value with the whole intersection.
**Formalization:** The least-index map and finite greatest element are explicitly constructed from the existing ordinal order. -/
theorem IsAlmostDecreasingSequence.strong_finiteIntersectionProperty {f a : V}
    (hT : IsAlmostDecreasingSequence f a) (ha : IsOrdinal a) :
    HasStrongFiniteIntersectionProperty (ran f) := by
  refine ⟨hT.isFunctionFrom.2.2,?_⟩
  intro H hH hHR
  by_cases he : H = empty
  · rw [he,familyInter_empty]
    exact omega_countable.infinite
  have hne : ∃ A, A ∈ˢ H := by
    apply Classical.byContradiction
    intro hn
    exact he (eq_empty (fun A hA => hn ⟨A,hA⟩))
  let first := firstPreimage f a
  have hs : ∀ A, A ∈ˢ H → first A ∈ˢ a ∧ value f (first A) = A := by
    intro A hA
    have hh := firstPreimage_spec ha hT.isFunctionFrom.1 hT.isFunctionFrom.2.1 (hHR A hA)
    exact ⟨hh.1,hh.2.1⟩
  let J := image first H
  have hJsub : J ⊆ˢ a := by
    intro i hi
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hi
    exact (hs A hA).1
  have hJne : ∃ i, i ∈ˢ J := by
    obtain ⟨A,hA⟩ := hne
    exact ⟨first A,mem_image.mpr ⟨A,hA,rfl⟩⟩
  obtain ⟨j,hj,hmax⟩ := finite_subset_greatest ha.wellOrder.toLinearOrderOn
    (finiteSet_image hH first) hJsub hJne
  have hja := hJsub j hj
  have halmost : AlmostSubset (value f j) (familyInter omega H) := by
    apply AlmostSubset.finite_familyInter
      (mem_power.mp (function_value_mem hT.isFunctionFrom hja)) hH
    intro A hA
    have hidx : first A ∈ˢ J := mem_image.mpr ⟨A,hA,rfl⟩
    have hrel : AlmostSubset (value f j) (value f (first A)) := by
      rcases hmax (first A) hidx with heq | hlt
      · rw [heq]
        exact almostSubset_of_subset (Subset.refl _)
      · exact hT.decreasing _ _ (hs A hA).1 hja hlt
    exact (hs A hA).2 ▸ hrel
  exact AlmostSubset.infinite halmost (hT.infinite j hja)

/-- **Source:** Jech, Chapter 7, countable-stage existence in Theorem 7.8, p.77.
**Statement:** Every almost decreasing sequence of countable ordinal length has an infinite pseudointersection of all its values.
**Proof:** Its range is at most countable and has strong finite intersection property; apply the canonical diagonal theorem.
**Formalization:** Length zero and finite lengths are included; the range size uses least ordinal preimages. -/
theorem IsAlmostDecreasingSequence.pseudointersection {f a : V}
    (hT : IsAlmostDecreasingSequence f a) (ha : IsOrdinal a) (hc : AtMostCountable a) :
    ∃ X, X ⊆ˢ (omega : V) ∧ InfiniteSet X ∧
      ∀ i, i ∈ˢ a → AlmostSubset X (value f i) := by
  have hR : AtMostCountable (ran f) := atMostCountable_iff_cardinalLE_omega.mpr
    ((ordinal_function_range_cardinalLE ha hT.isFunctionFrom).trans hc.cardinalLE)
  obtain ⟨X,hX,hInf,hall⟩ := countable_infinite_pseudointersection
    (hT.strong_finiteIntersectionProperty ha) hR
  exact ⟨X,hX,hInf,fun i hi => hall _
    (value_mem_ran hT.isFunctionFrom.1 (hT.isFunctionFrom.2.1.symm ▸ hi))⟩

end Jech.Chapter07
