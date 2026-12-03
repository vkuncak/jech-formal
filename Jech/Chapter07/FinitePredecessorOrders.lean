import Jech.Chapter04.BackAndForth

/-!
# When a linear order has type omega

## Recognizing the order from its finite initial segments

An infinite linear order in which every point has only finitely many
predecessors has order type $\omega$. Reversing the relation gives the
companion criterion for $\omega^*$: every point has only finitely many
successors. These criteria will turn the p-point property into the
order-theoretic conclusion of Exercise 7.8.

Notice that infinitude alone is not enough. A countable linear order can
be dense, have endpoints, or contain long gaps. The finite-predecessor
condition rules out all positions with an infinite initial segment and
also supplies a least point in every nonempty subset.

<details class="proof" markdown="1">
<summary>From finite predecessors to an exact natural order type</summary>

Given a nonempty subset, take one of its points $a$. Its members at or
below $a$ form a nonempty finite set, so they have a least member $m$.
Every remaining member lies above $a$ and therefore above $m$. This proves
that the whole order is a well-order.

Its ordinal type is the set of the types of its proper initial segments.
Every such segment is finite, so every member of the type is a natural
ordinal. The type is consequently at most $\omega$. If it were strictly
smaller, the whole carrier would have a finite counting bijection. Since
the carrier is infinite, its type is exactly $\omega$. The inverse of the
canonical order-type map supplies the actual increasing enumeration.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, order-theoretic step for Exercise 7.8, p.86.
**Statement:** A linear order with finite predecessors at every point is a well-order.
**Proof:** Minimize the nonempty finite part of a subset at or below one chosen point.
**Formalization:** Every least-member witness is obtained in its particular bounded finite set; no simultaneous Choice is used. -/
theorem wellOrder_of_finite_predecessors {r : V → V → Prop} {P : V}
    (hP : IsLinearOrderOn r P)
    (hfin : ∀ a, a ∈ˢ P → FiniteSet (initialSegment r P a)) : IsWellOrderOn r P := by
  classical
  refine ⟨hP,?_⟩
  intro A hAP hne
  obtain ⟨a,ha⟩ := hne
  let B := inter A (binUnion (initialSegment r P a) (sing a))
  have hBa : a ∈ˢ B := mem_inter.mpr ⟨ha,mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))⟩
  have hBfin : FiniteSet B := finiteSet_subset
    (finiteSet_binUnion (hfin a (hAP a ha)) (finiteSet_singleton a)) (inter_subset_right _ _)
  have hBP : B ⊆ˢ P := fun x hx => hAP x (mem_inter.mp hx).1
  obtain ⟨m,hm,hleast⟩ := finite_subset_least hP hBfin hBP ⟨a,hBa⟩
  refine ⟨m,(mem_inter.mp hm).1,?_⟩
  intro x hx
  by_cases hxB : x ∈ˢ B
  · exact hleast x hxB
  · have hax : r a x := by
      rcases hP.trichotomy (hAP a ha) (hAP x hx) with h | he | h
      · exact h
      · exact (hxB (he ▸ hBa)).elim
      · exact (hxB (mem_inter.mpr ⟨hx,mem_binUnion.mpr (Or.inl (mem_initialSegment.mpr ⟨hAP x hx,h⟩))⟩)).elim
    rcases mem_binUnion.mp (mem_inter.mp hm).2 with hmseg | hma
    · exact Or.inr (hP.trans (hBP m hm) (hAP a ha) (hAP x hx) (mem_initialSegment.mp hmseg).2 hax)
    · exact Or.inr (mem_sing.mp hma ▸ hax)

/-- **Source:** Jech, Chapter 7, exact order type used in Exercise 7.8, p.86.
**Statement:** An infinite linear order with finite predecessors has an actual order isomorphism from omega.
**Proof:** Every proper initial-segment type is finite, bounding the ordinal type by omega; infinitude excludes a smaller type.
**Formalization:** The isomorphism is the internal inverse canonical order-type graph, with exact domain and range. -/
theorem omega_type_of_finite_predecessors {r : V → V → Prop} {P : V}
    (hP : IsLinearOrderOn r P) (hinf : InfiniteSet P)
    (hfin : ∀ a, a ∈ˢ P → FiniteSet (initialSegment r P a)) :
    OrderIsomorphic Mem r (omega : V) P := by
  have hW := wellOrder_of_finite_predecessors hP hfin
  have hsub : orderType r P ⊆ˢ (omega : V) := by
    rw [orderType_eq_initialSegmentTypes hW]
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_initialSegmentTypes.mp ha
    apply (finite_ordinal_iff_mem_omega (orderType_isOrdinal (hW.initialSegment x))).mp
    obtain ⟨n,hn,hcount⟩ := hfin x hx
    obtain ⟨f,hf⟩ := orderType_isomorphic (hW.initialSegment x)
    exact ⟨n,hn,(show EquinumerousSets n (initialSegment r P x) from hcount).trans ⟨f,hf.1⟩⟩
  have he : orderType r P = (omega : V) := by
    apply Classical.byContradiction
    intro hne
    have hm := (orderType_isOrdinal hW).mem_of_subset_of_ne ordinal_omega hsub hne
    exact hinf ⟨orderType r P,hm,⟨inverse (orderTypeMap r P),(orderTypeMap_isomorphism hW).inverse.1⟩⟩
  exact he ▸ (orderType_isomorphic hW).symm

end Jech.Chapter07
