import Jech.Chapter10.IndexedSumSupport
import Jech.Chapter10.TotalMeasures
import Jech.Chapter04.CompactHomeomorphisms

/-!
# Indexed disjoint families and their actual range

Equation (10.11) uses an indexed family $X_i$, whereas our preceding
additivity theorem uses a set of subsets. Passing from the indices
to the range needs care: an indexed family may repeat the empty set.
Such repetitions do not violate disjointness, and their measure
values are zero. We must therefore avoid assuming that the whole
indexing graph is injective.

On the positive support it is injective. If two distinct indices
gave the same positive set, disjointness would make that set
disjoint from itself, hence empty and null, a contradiction. The
index-to-set graph thus gives a bijection from the positive indices
to the positive members of the range. It preserves their measure
values. Reindexing along this actual bijection preserves the sum,
and restoring the zero terms on either side does not change it.

Consequently the sum of the indexed measure values equals the sum
of the measure graph over the actual range, with no assumption
that empty terms occur only once. This identity supplies the exact
bridge from family additivity to the source's indexed formula.

<details class="proof" markdown="1">
<summary>Proof of the range and sum correspondence</summary>

For two distinct members of the range, take their witnessing
indices. These indices are distinct, since a function has only
one value at an index. The indexed disjointness law therefore
makes the range a pairwise disjoint family.

Form the graph of measure values on the original index carrier.
Its positive support maps to the positive support of the measure
graph on the range. The preceding self-disjointness argument proves
injectivity, and every positive range member has a witnessing index,
which is positive by the exact value formula. This proves that the
restricted index-to-set graph is a bijection. Apply the indexed-sum
reindexing theorem, then the support restriction identities on
both sides. Every map and support in this argument is an actual
internal set, and no additional Choice is required.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, disjoint collections in equation (10.11), p.129.
**Definition:** An indexed set family is disjoint when its values at any two distinct carrier indices are disjoint.
**Rationale:** Generalizes the natural-indexed disjoint sequence to arbitrary internal index sets.
**Formalization:** Empty values may repeat; no injectivity is built into the definition. -/
def IsDisjointSetFamily (F I : V) : Prop :=
  ∀ i, i ∈ˢ I → ∀ j, j ∈ˢ I → i ≠ j → DisjointSets (value F i) (value F j)

/-- **Source:** Jech, Chapter 10, passage to a disjoint set family in Lemma 10.6, p.129.
**Statement:** The range of a disjoint indexed family is a pairwise disjoint set family.
**Proof:** Distinct range values have distinct witnessing indices, so apply indexed disjointness.
**Formalization:** Handles repeated empty values without assuming the indexing graph is injective. -/
theorem IsDisjointSetFamily.range_pairwise {F I S : V}
    (hd : IsDisjointSetFamily F I) (hF : IsFunctionFrom F I (power S)) :
    PairwiseDisjoint (ran F) := by
  intro A B hA hB hne
  obtain ⟨i, hiA⟩ := mem_ran.mp hA
  obtain ⟨j, hjB⟩ := mem_ran.mp hB
  have hi : i ∈ˢ I := hF.2.1 ▸ mem_dom.mpr ⟨A, hiA⟩
  have hj : j ∈ˢ I := hF.2.1 ▸ mem_dom.mpr ⟨B, hjB⟩
  have heA : value F i = A := value_eq_of_pair hF.1 hiA
  have heB : value F j = B := value_eq_of_pair hF.1 hjB
  have hij : i ≠ j := fun he => hne (heA.symm.trans ((congrArg (value F) he).trans heB))
  exact heA ▸ heB ▸ hd i hi j hj hij

/-- **Source:** Jech, Chapter 10, the summand family in (10.11), p.129.
**Definition:** The measure-value graph on an index set sends each index to the measure of its set-family value.
**Rationale:** Makes the right-hand side of the indexed additivity formula an actual graph and sum.
**Formalization:** Its domain is exactly the original internal index carrier. -/
noncomputable def measureFamilyValues (m F I : V) : V :=
  graph I (fun i => value m (value F i))

/-- **Source:** Jech, Chapter 10, summands in (10.11), p.129.
**Statement:** Each indexed measure value is exactly the measure of the corresponding family member.
**Proof:** Evaluate the graph on its stated domain.
**Formalization:** Values at indices outside the domain are not used. -/
theorem measureFamilyValues_value {m F I i : V} (hi : i ∈ˢ I) :
    value (measureFamilyValues m F I) i = value m (value F i) := value_graph_on _ _ hi

/-- **Source:** Jech, Chapter 10, nonnegative values of the family in (10.11), p.129.
**Statement:** A measured indexed subset family has an actual extended nonnegative value graph on the index carrier.
**Proof:** Every family value belongs to the measure's power-set domain.
**Formalization:** Preserves the exact indexing graph, without injectivity or an enumeration assumption. -/
theorem measureFamilyValues_function {m F I S : V} (hm : IsMeasureOn m (power S) S)
    (hF : IsFunctionFrom F I (power S)) :
    IsFunctionFrom (measureFamilyValues m F I) I ennrealSet :=
  graph_isFunctionFrom (fun _ hi => function_value_mem hm.function (function_value_mem hF hi))

/-- **Source:** Jech, Chapter 10, the actual-family/indexed-family bridge in Lemma 10.6, p.129.
**Statement:** The sum of measure values on a disjoint indexing graph equals the sum of measures over its actual range.
**Proof:** The graph is a value-preserving bijection between the two positive supports; restrict to support, reindex, and restore zero terms.
**Formalization:** Repeated empty values are permitted and rigorously contribute only zero. No full-index injectivity is assumed. -/
theorem measureFamilyValues_sum_range {m F I S : V} (hm : IsMeasureOn m (power S) S)
    (hF : IsFunctionFrom F I (power S)) (hd : IsDisjointSetFamily F I) :
    ennIndexedSum (measureFamilyValues m F I) I = ennIndexedSum m (ran F) := by
  classical
  let q := measureFamilyValues m F I
  let P := nonzeroIndices q I
  let R := nonzeroIndices m (ran F)
  let p := graph P (value F)
  have hq := measureFamilyValues_function hm hF
  have hP : P ⊆ˢ I := sep_subset
  have hR : R ⊆ˢ ran F := sep_subset
  have hvalues : ∀ i, i ∈ˢ P → value F i ∈ˢ R := by
    intro i hi
    refine mem_nonzeroIndices.mpr
      ⟨value_mem_ran hF.1 (hF.2.1.symm ▸ hP i hi), ?_⟩
    intro he
    exact (mem_nonzeroIndices.mp hi).2 ((measureFamilyValues_value (hP i hi)).trans he)
  have hp : IsBijectionFrom p P R := by
    apply graph_isBijectionFrom hvalues
    · intro i j hi hj he
      apply Classical.byContradiction
      intro hne
      have hempty : value F i = empty := by
        apply eq_empty
        intro x hx
        exact hd i (hP i hi) j (hP j hj) hne x hx (he ▸ hx)
      exact (mem_nonzeroIndices.mp hi).2
        ((measureFamilyValues_value (hP i hi)).trans
          ((congrArg (value m) hempty).trans hm.empty_eq))
    · intro A hA
      obtain ⟨hAran, hApos⟩ := mem_nonzeroIndices.mp hA
      obtain ⟨i, hpair⟩ := mem_ran.mp hAran
      have hi : i ∈ˢ I := hF.2.1 ▸ mem_dom.mpr ⟨A, hpair⟩
      have he : value F i = A := value_eq_of_pair hF.1 hpair
      refine ⟨i, mem_nonzeroIndices.mpr ⟨hi, ?_⟩, he⟩
      intro hz
      exact hApos ((congrArg (value m) he).symm.trans
        ((measureFamilyValues_value hi).symm.trans hz))
  have hbij : ennIndexedSum q P = ennIndexedSum m R := by
    apply ennIndexedSum_bijection hp
      (fun i hi => function_value_mem hq (hP i hi))
      (fun A hA => function_value_mem hm.function (hF.2.2 A (hR A hA)))
    intro i hi
    rw [value_graph_on _ _ hi]
    exact (measureFamilyValues_value (hP i hi)).symm
  calc
    ennIndexedSum q I = ennIndexedSum q P :=
      ennIndexedSum_support (fun i hi => function_value_mem hq hi)
    _ = ennIndexedSum m R := hbij
    _ = ennIndexedSum m (ran F) :=
      (ennIndexedSum_support (fun A hA => function_value_mem hm.function (hF.2.2 A hA))).symm

end Jech.Chapter10
