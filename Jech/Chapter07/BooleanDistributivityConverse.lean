import Jech.Chapter07.BooleanDistributivity

/-!
# Completing the distributivity equivalence

## Common partitions recover the full row identity

For each row $S_i$, choose a positive partition whose pieces
lie either below a member of $S_i$ or below the complement
of its sum. Such partitions were constructed from open dense
row-decision families. The Axiom of Choice selects one for
each internal index. Let $W$ be a common refining partition,
and put $u=\prod_i\sum S_i$.

Meeting the partition $W$ with $u$ gives a family with sum
$u$. Consider one nonzero member $v=u\cdot w$. For every
row, the piece $w$ refines a piece of the corresponding chosen
partition. That piece cannot take the outside-row alternative:
$v$ already lies below the row sum, and would then lie below
its complement as well. Hence $v$ lies below some member of
every row. The Axiom of Choice supplies an actual branch graph
selecting these members. The branch product lies above $v$,
so $v$ lies below the sum of all branch products.

All the zero members of the meet family also lie below that
sum. Summing gives $u\le R(F)$. The unconditional inequality
$R(F)\le u$ proved earlier gives equality.

<details class="proof" markdown="1">
<summary>Proof of Lemma 7.16, common refinements imply distributivity</summary>

The simultaneous partition choices form a graph into
$\mathcal P(B)$. A common partition is supplied by the assumed
refinement property. Its supremum is one, so finite meet
distribution makes $u$ the supremum of its meets with $u$.

For each nonzero such meet $v$ and index $i$, refine $w$ into
the selected row partition. The complementary alternative would
put $v$ below both $\sum S_i$ and its complement, forcing
$v=0$. The remaining alternative supplies a row member above
$v$. Bounded internal selection gives a graph with exact domain
equal to the index set and values in their respective rows.
The product universal property puts $v$ below its branch
product. The outer sum bounds that product, as required.

This argument is a precise form of the source's partition
refinement proof. Adding the complementary row alternative
avoids suppressing the passage to the relative algebra below
$u$. Every partition used here contains only positive pieces;
zero entries in the source rows are never treated as antichain
members. For an empty index set, the selection graph is empty
and its product is one, so the same argument still applies.

</details>

## Lemma 7.16

For a complete Boolean algebra, with the explicit Axiom of
Choice available, the following conditions on an internal
index set $I$ are equivalent:

1. Every $I$-indexed row family satisfies the full Boolean
   distributive identity.
2. Intersections of $I$-indexed open dense families are open dense.
3. Every $I$-indexed family of partitions has a common refining
   partition.

In the source, $I$ is the cardinal $\kappa$. The proofs also
work for any other actual index set. Only the implication from
distributivity to dense intersections is independent of the
additional Choice premise; the two converse construction steps
state their uses of Choice explicitly.
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, Lemma 7.16(iii) implies (i), pp.85–86.
**Statement:** Common refinements of indexed partitions imply the full indexed Boolean distributive identity.
**Proof:** Select partitions deciding each row or its complement, take a common refinement,
meet its pieces with the product of row sums, and bound each positive piece by a selected branch product.
**Formalization:** All simultaneous selections are actual internal graphs; empty indices and zero row terms are retained.
**Axiom note:** AC is explicit for the row partitions and for branch witnesses. -/
theorem HasBooleanCommonRefinements.distributive (hAC : AxiomOfChoice V)
    (hc : IsCompleteBooleanAlgebra hB) {I : V} (href : HasBooleanCommonRefinements hB I) :
    IsKappaDistributiveBooleanAlgebra hB I := by
  classical
  intro F hF
  have hL := booleanProductOfSums_spec hc hF
  have hR := booleanSumOfProducts_spec hc hF
  apply hB.le_antisymm hL.2.1 hR.2.1
  · obtain ⟨P, hP, hdecide⟩ := hAC.select I (power B)
      (fun i W => IsBooleanPartition hB W one ∧ ∀ w, w ∈ˢ W →
        (∃ x, x ∈ˢ value F i ∧ BooleanLE zero meet neg w x) ∨
          BooleanLE zero meet neg w (neg (booleanSum hB (value F i)))) (by
        intro i hi
        obtain ⟨W, hW, hw⟩ := boolean_row_partition hAC hc (booleanRow_subset hF hi)
        exact ⟨W, mem_power.mpr hW.1.subset, hW, hw⟩)
    obtain ⟨W, hW, hWP⟩ := href P hP (fun i hi => (hdecide i hi).1)
    have hmeet := hW.2.meet_left hL.2.1
    rw [hB.meet_one hL.2.1] at hmeet
    apply hmeet.2.2.2 _ hR.2.1
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    have hwB := hW.1.subset w hw
    have hvB := hB.meet_closed hL.2.1 hwB
    by_cases hvzero : meet (booleanProductOfSums hB I F) w = zero
    · rw [hvzero]
      exact hB.zero_le hR.2.1
    have hchoices : ∀ i, i ∈ˢ I → ∃ x, x ∈ˢ B ∧
        x ∈ˢ value F i ∧ BooleanLE zero meet neg (meet (booleanProductOfSums hB I F) w) x := by
      intro i hi
      have hrow := booleanSum_spec (hc _ (booleanRow_subset hF hi)).1
      obtain ⟨v, hv, hwv⟩ := hWP i hi w hw
      have hvrowB := (hdecide i hi).1.1.subset v hv
      have hvv : BooleanLE zero meet neg (meet (booleanProductOfSums hB I F) w) v :=
        hB.le_trans hvB hwB hvrowB (hB.meet_le_right hL.2.1 hwB) hwv
      rcases (hdecide i hi).2 v hv with hrowmem | houtside
      · obtain ⟨x, hx, hvx⟩ := hrowmem
        exact ⟨x, booleanRow_subset hF hi x hx, hx,
          hB.le_trans hvB hvrowB (booleanRow_subset hF hi x hx) hvv hvx⟩
      · have hvnot : BooleanLE zero meet neg (meet (booleanProductOfSums hB I F) w)
            (neg (booleanSum hB (value F i))) :=
          hB.le_trans hvB hvrowB (hB.neg_closed hrow.2.1) hvv houtside
        have hvyes : BooleanLE zero meet neg (meet (booleanProductOfSums hB I F) w)
            (booleanSum hB (value F i)) :=
          hB.le_trans hvB hL.2.1 hrow.2.1 (hB.meet_le_left hL.2.1 hwB)
            (hL.2.2.1 _ (mem_image.mpr ⟨i, hi, rfl⟩))
        have hz := hB.le_meet hvB hrow.2.1 (hB.neg_closed hrow.2.1) hvyes hvnot
        rw [hB.meet_neg hrow.2.1] at hz
        exact (hvzero ((hB.le_zero_iff hvB).mp hz)).elim
    obtain ⟨f, hf, hvals⟩ := hAC.select I B
      (fun i x => x ∈ˢ value F i ∧
        BooleanLE zero meet neg (meet (booleanProductOfSums hB I F) w) x) hchoices
    have hfprod : f ∈ˢ indexedProduct I F :=
      mem_indexedProduct.mpr ⟨hf.1, hf.2.1, fun i hi => (hvals i hi).1⟩
    have hp := booleanProduct_spec (hc _ hf.2.2).2
    have hvp : BooleanLE zero meet neg (meet (booleanProductOfSums hB I F) w)
        (booleanProduct hB (ran f)) := by
      apply hp.2.2.2 _ hvB
      intro x hx
      obtain ⟨i, hix⟩ := mem_ran.mp hx
      have hi : i ∈ˢ I := hf.2.1 ▸ mem_dom.mpr ⟨x, hix⟩
      have he := value_eq_of_pair hf.1 hix
      exact he ▸ (hvals i hi).2
    exact hB.le_trans hvB hp.2.1 hR.2.1 hvp
      (hR.2.2.1 _ (mem_image.mpr ⟨f, hfprod, rfl⟩))
  · exact boolean_distributivity_le hc hF

/-- **Source:** Jech, Chapter 7, Lemma 7.16, pp.85–86.
**Statement:** Under AC and completeness, indexed distributivity, open dense intersections,
and common partition refinements are pairwise equivalent.
**Proof:** Compose the three fully proved implications around the cycle.
**Formalization:** The index is an arbitrary actual set; taking a cardinal gives the stated kappa form.
**Axiom note:** The two construction implications retain the explicit AC premise. -/
theorem lemma_7_16 (hAC : AxiomOfChoice V) (hc : IsCompleteBooleanAlgebra hB) (I : V) :
    (IsKappaDistributiveBooleanAlgebra hB I ↔ HasBooleanDenseIntersections hB I) ∧
      (HasBooleanDenseIntersections hB I ↔ HasBooleanCommonRefinements hB I) := by
  constructor
  · constructor
    · exact IsKappaDistributiveBooleanAlgebra.denseIntersections hc
    · intro h
      exact (h.commonRefinements hAC).distributive hAC hc
  · constructor
    · exact HasBooleanDenseIntersections.commonRefinements hAC
    · intro h
      exact (h.distributive hAC hc).denseIntersections hc

end Jech.Chapter07
