import Jech.Chapter10.MeasureArithmetic
import Jech.Chapter10.FiniteSumEstimates
import Jech.Chapter03.Dedekind
import Jech.Chapter04.OrderedFieldGraphPrincipalRationals

/-!
# A probability space has only finitely many large disjoint pieces

## Finite additivity for a finite family

Countable additivity implies the familiar two-set addition law.
Repeated use of that law gives the version for an actual finite
disjoint family $E$:

$$\mu\!\left(\bigcup E\right)=\sum_{A\in E}\mu(A).$$

In a probability space the union has measure at most one. If each
member has mass at least $c>0$ and the family has $n$ members,
the finite counting estimate therefore gives $nc\le1$.

## A fixed positive threshold allows only finitely many pieces

It follows that any disjoint family whose members all have measure
at least a fixed positive $c$ is finite. Otherwise it would have
a finite subfamily of every natural size. The Archimedean property
of the real numbers supplies $n$ with $nc>1$, contradicting the
previous bound for a subfamily of that size.

This finiteness assertion needs no additional Choice. In particular,
the proof does not extract a countably infinite sequence from an
arbitrary infinite set. It uses just one finite subfamily at the
specific size supplied by the Archimedean bound. A later step will
explicitly use Countable Choice to combine the countably many finite
threshold families.

<details class="proof" markdown="1">
<summary>Proof of the finite additivity and threshold bounds</summary>

Induct on finite sets of pieces. The empty family has empty union
and zero sum. Adjoining a member already in the family changes
nothing. A new member is disjoint from the union of the old members,
so binary additivity agrees exactly with adjoining one new index
to the finite sum. This proves the finite-family equality.

Now fix a positive threshold. Choose a natural $n$ whose real
multiple of that threshold exceeds one. If the family were infinite,
the finite-subset-size theorem would give a subfamily of size $n$.
Its sum is at least $nc$ and, by finite additivity and probability
monotonicity, at most one. These opposite inequalities contradict
the strict Archimedean bound.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

private theorem familyUnion_subset {W S : V} (hW : W ⊆ˢ power S) : sUnion W ⊆ˢ S := by
  intro x hx
  obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
  exact mem_power.mp (hW A hA) x hxA

private theorem union_adjoin_piece (W A : V) :
    sUnion (binUnion W (sing A)) = binUnion (sUnion W) A := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
    rcases mem_binUnion.mp hB with hBW | he
    · exact mem_binUnion.mpr (Or.inl (mem_sUnion.mpr ⟨B, hBW, hxB⟩))
    · exact mem_binUnion.mpr (Or.inr ((mem_sing.mp he) ▸ hxB))
  · intro hx
    rcases mem_binUnion.mp hx with hW | hA
    · obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hW
      exact mem_sUnion.mpr ⟨B, mem_binUnion.mpr (Or.inl hB), hxB⟩
    · exact mem_sUnion.mpr ⟨A, mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)), hA⟩

/-- **Source:** Jech, Chapter 10, finite additivity in the disjoint-family argument (10.8), p.128.
**Statement:** The measure of the union of a finite disjoint family is its actual finite sum of measures.
**Proof:** Finite-set induction separates repeated adjunction from a new disjoint piece and applies binary additivity.
**Formalization:** Both the family and finite sum are internal objects; the sum counts each member once. -/
theorem measure_finite_family_add {m S W : V} (hm : IsMeasureOn m (power S) S)
    (hfin : FiniteSet W) (hW : W ⊆ˢ power S) (hd : PairwiseDisjoint W) :
    value m (sUnion W) = ennFiniteSum m W := by
  classical
  apply finiteSet_induction (fun W => W ⊆ˢ power S → PairwiseDisjoint W →
    value m (sUnion W) = ennFiniteSum m W) _ _ hfin hW hd
  · intro _ _
    have he : sUnion (empty : V) = empty := eq_empty (by
      intro x hx
      obtain ⟨A, hA, _⟩ := mem_sUnion.mp hx
      exact not_mem_empty A hA)
    rw [he, hm.empty_eq, ennFiniteSum_empty]
  · intro D A hDfin ih hDA hdis
    by_cases ha : A ∈ˢ D
    · have he : binUnion D (sing A) = D := by
        apply Subset.antisymm
        · intro X hX
          exact (mem_binUnion.mp hX).elim id (fun h => (mem_sing.mp h).symm ▸ ha)
        · exact subset_binUnion_left _ _
      rw [he] at hDA hdis ⊢
      exact ih hDA hdis
    · have hD : D ⊆ˢ power S := fun X hX => hDA X (mem_binUnion.mpr (Or.inl hX))
      have hAin : A ∈ˢ binUnion D (sing A) := mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
      have hA : A ⊆ˢ S := mem_power.mp (hDA A hAin)
      have hdD : PairwiseDisjoint D := fun X Y hX hY hne =>
        hdis X Y (mem_binUnion.mpr (Or.inl hX)) (mem_binUnion.mpr (Or.inl hY)) hne
      have hsep : DisjointSets (sUnion D) A := by
        intro x hx hxA
        obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
        exact hdis B A (mem_binUnion.mpr (Or.inl hB)) hAin
          (fun he => ha (he ▸ hB)) x hxB hxA
      rw [union_adjoin_piece, measure_binary_add hm (mem_power.mpr (familyUnion_subset hD))
        (mem_power.mpr hA) hsep, ih hD hdD, ennFiniteSum_adjoin hDfin ha, ennAdd_comm]

/-- **Source:** Jech, Chapter 10, total-mass bound for (10.8), p.128.
**Statement:** Every finite disjoint family of carrier subsets in a probability space has sum at most one.
**Proof:** Identify the sum with the measure of its union and apply the probability bound.
**Formalization:** The finite sum is the constructed enumeration-independent internal value. -/
theorem probability_finite_family_sum_le_one {m S W : V}
    (hm : IsProbabilityMeasureOn m (power S) S) (hfin : FiniteSet W)
    (hW : W ⊆ˢ power S) (hd : PairwiseDisjoint W) : ennFiniteSum m W ⊆ˢ realOne := by
  rw [← measure_finite_family_add hm.1 hfin hW hd]
  exact (probability_value_bounds hm (mem_power.mpr (familyUnion_subset hW))).2

private theorem ordinal_multiple_above_one {c : V} (hc : c ∈ˢ (realOrdinalSet : V))
    (hcp : CutLT realOrdinalZero c) :
    ∃ n, n ∈ˢ (omega : V) ∧ CutLT realOrdinalOne (realOrdinalMul (realOrdinalNat n) c) := by
  let F := (realOrdinalOrderedFieldGraph : V)
  have hF : IsOrderedFieldGraph F := realOrdinalOrderedFieldGraph_valid
  have hR := realOrdinalOrderedFieldGraph_coordinates (V := V)
  have hcinv := realOrdinalInv_mem hc
  have hcinvF : realOrdinalInv c ∈ˢ OrderedFieldGraph.carrier F := hR.1.symm ▸ hcinv
  have hcF : c ∈ˢ OrderedFieldGraph.carrier F := hR.1.symm ▸ hc
  have hp : OrderedFieldGraph.lt F (OrderedFieldGraph.zero F) c := by
    change OrderedFieldGraph.lt realOrdinalOrderedFieldGraph (OrderedFieldGraph.zero realOrdinalOrderedFieldGraph) c
    rw [hR.2.1]
    exact (realOrdinalOrderedFieldGraph_operations realOrdinalZero_mem hc).2.2.2.2.mpr hcp
  obtain ⟨n, hn, h⟩ := OrderedFieldGraph.archimedean hF realOrdinalOrderedFieldGraph_complete hcinvF
  have hnR : realOrdinalNat n ∈ˢ (realOrdinalSet : V) := rationalOrdinalReal_mem (rationalOrdinalNat_mem hn)
  have hnF : realOrdinalNat n ∈ˢ OrderedFieldGraph.carrier F := hR.1.symm ▸ hnR
  change OrderedFieldGraph.lt realOrdinalOrderedFieldGraph (realOrdinalInv c)
    (OrderedFieldGraph.natValue realOrdinalOrderedFieldGraph n) at h
  rw [OrderedFieldGraph.natValue_real hn] at h
  have hh := OrderedFieldGraph.mul_lt_mul_pos hF hcinvF hnF hcF hp h
  change OrderedFieldGraph.lt realOrdinalOrderedFieldGraph
    (OrderedFieldGraph.mul realOrdinalOrderedFieldGraph c (realOrdinalInv c))
    (OrderedFieldGraph.mul realOrdinalOrderedFieldGraph c (realOrdinalNat n)) at hh
  rw [(realOrdinalOrderedFieldGraph_operations hc hcinv).2.1,
    (realOrdinalOrderedFieldGraph_operations hc hnR).2.1] at hh
  have hlt := (realOrdinalOrderedFieldGraph_operations (realOrdinalMul_mem_realOrdinalSet hc hcinv)
    (realOrdinalMul_mem_realOrdinalSet hc hnR)).2.2.2.2.mp hh
  rw [realOrdinalMul_inv_cancel hc (fun hzero => hcp.2 hzero.symm), realOrdinalMul_comm hc hnR] at hlt
  exact ⟨n, hn, hlt⟩

/-- **Source:** Jech, Chapter 10, finiteness above a positive threshold in (10.8), p.128.
**Statement:** A disjoint family in a probability space with masses at least a fixed positive ordinal real is finite.
**Proof:** A large natural multiple of the threshold exceeds one. A subfamily of that size would contradict the probability bound and the native finite sum estimate.
**Formalization:** The multiple uses ordinal rational cuts; equality of the real unit transfers the upper bound from the existing measure interface. -/
theorem probability_ordinal_disjoint_threshold_finite {m S W c : V}
    (hm : IsProbabilityMeasureOn m (power S) S) (hW : W ⊆ˢ power S)
    (hd : PairwiseDisjoint W) (hc : c ∈ˢ (realOrdinalSet : V)) (hcp : CutLT realOrdinalZero c)
    (hbound : ∀ A, A ∈ˢ W → c ⊆ˢ value m A) : FiniteSet W := by
  apply Classical.byContradiction
  intro hinf
  obtain ⟨n, hn, hlarge⟩ := ordinal_multiple_above_one hc hcp
  obtain ⟨E, hEW, hsize⟩ := InfiniteSet.subset_of_size (show InfiniteSet W from hinf) hn
  have hE : FiniteSet E := ⟨n, hn, hsize⟩
  have hlo := ennFiniteSum_lower_ordinal_mul_constant hn hsize hc (fun A hA => hbound A (hEW A hA))
  have hhi := probability_finite_family_sum_le_one hm hE (hEW.trans hW)
    (fun A B hA hB hne => hd A B (hEW A hA) (hEW B hB) hne)
  rw [← realOrdinalOne_eq] at hhi
  exact hlarge.2 (Subset.antisymm hlarge.1 (hlo.trans hhi))

/-- **Source:** Jech, Chapter 10, finiteness above a positive threshold in (10.8), p.128.
**Statement:** A disjoint family of subsets of a probability space, each with mass at least a fixed positive real, is finite.
**Proof:** Otherwise take a finite subfamily of an Archimedean-chosen size; its common-lower-bound sum exceeds one while probability bounds it by one.
**Formalization:** Uses one finite-size witness, not an unproved countable subset of an arbitrary infinite set.
**Axiom note:** No additional Choice is needed for this finiteness conclusion. -/
theorem probability_disjoint_threshold_finite {m S W c : V}
    (hm : IsProbabilityMeasureOn m (power S) S) (hW : W ⊆ˢ power S)
    (hd : PairwiseDisjoint W) (hc : c ∈ˢ (realSet : V)) (hcp : RealLT realZero c)
    (hbound : ∀ A, A ∈ˢ W → c ⊆ˢ value m A) : FiniteSet W := by
  rw [← realOrdinalSet_eq_realSet] at hc
  rw [← realOrdinalZero_eq] at hcp
  exact probability_ordinal_disjoint_threshold_finite hm hW hd hc hcp hbound

end Jech.Chapter10
