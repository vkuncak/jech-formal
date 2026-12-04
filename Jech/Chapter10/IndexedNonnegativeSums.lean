import Jech.Chapter10.FiniteNonnegativeSums
import Jech.Chapter03.Countability

/-!
# A nonnegative sum over an arbitrary index set

## The definition does not require an enumeration

A family of nonnegative numbers may have an index set much larger
than $\omega$. We can still give its sum a precise meaning. For
each finite subset $E$ of the index set $I$, form the finite subsum
already constructed. Then set

$$\sum_{i\in I}r_i
  =\sup\left\{\sum_{i\in E}r_i:E\subseteq I,\ E\text{ finite}\right\}.$$

This is equation (10.10). The family of finite subsets is an actual
set, and Replacement forms the set of its subsum values. Its
supremum is taken in the extended nonnegative numbers, so the answer
may be infinite. The empty finite subset is always allowed and has
subsum zero. In particular, the sum over an empty index set is zero.

For nonnegative terms this construction expresses everything that
a finite part of the family can contribute. There is no chosen order
of summation and no convergence condition on an enumeration. A
bound $b$ controls the whole sum exactly when it controls every
finite subsum. That characterization will be our principal tool.

## Basic comparisons

Restricting the index set can only lower the sum. Increasing every
term can only increase it. Each individual term is bounded by the
whole sum, because its singleton is one of the finite index sets.
When the full index set is finite, it is itself a permitted subsum,
and every other permitted subsum is smaller. Hence this definition
agrees exactly with the finite sum.

The same value graph may be evaluated on a smaller index set without
being replaced by a new graph. Only its values at the declared
indices occur in these statements. This will let us isolate the
positive support of a family while keeping the original values.

<details class="proof" markdown="1">
<summary>Proof of the arbitrary-sum laws</summary>

The finite-sum closure theorem puts every subsum in the extended
nonnegative carrier, so its supremum is valid. Membership of a finite
subset in the finite-subset family gives the lower bound for its
subsum. The universal property of the supremum gives the upper-bound
criterion. It also proves termwise comparison by first comparing
the corresponding finite sums.

If one index set is contained in another, so is its family of finite
subsets, and hence the image family of subsum values. Monotonicity of
the supremum gives index monotonicity. For a finite full index set,
finite-sum monotonicity bounds every subsum by the sum on that set,
while its own membership gives the reverse bound. The singleton and
zero cases follow from the corresponding finite-sum equalities.
All these arguments use actual set images and need no additional
Choice.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, equation (10.10), p.129.
**Definition:** The arbitrary indexed nonnegative sum is the supremum of the actual finite subsums.
**Rationale:** This gives order-independent summation for every internal index set, allowing infinity.
**Formalization:** Reuses the internal finite-subset family and the constructed extended supremum. -/
noncomputable def ennIndexedSum (f I : V) : V :=
  ennOrdinalSup (image (ennFiniteSum f) (finiteSubsets I))

/-- **Source:** Jech, Chapter 10, validity of the sum in (10.10), p.129.
**Statement:** A family of extended nonnegative values has an extended nonnegative indexed sum.
**Proof:** Every finite subsum is valid, and so is the supremum of their image family.
**Formalization:** The graph is constrained only at members of the specified index set. -/
theorem ennIndexedSum_ordinal_mem {f I : V}
    (hv : ∀ i, i ∈ˢ I → value f i ∈ˢ (ennOrdinalSet : V)) :
    ennIndexedSum f I ∈ˢ (ennOrdinalSet : V) := by
  apply ennOrdinalSup_image_mem
  intro E hE
  obtain ⟨hEI, hfin⟩ := mem_finiteSubsets.mp hE
  exact ennFiniteSum_ordinal_mem hfin (fun i hi => hv i (hEI i hi))

/-- **Source:** Jech, Chapter 10, finite lower bounds in (10.10), p.129.
**Statement:** Every finite subsum is bounded by the whole indexed sum.
**Proof:** Its finite index set belongs to the family defining the supremum.
**Formalization:** No enumeration of the full index set is used. -/
theorem ennFiniteSum_subset_indexedSum {f E I : V} (hE : FiniteSet E) (hEI : E ⊆ˢ I) :
    ennFiniteSum f E ⊆ˢ ennIndexedSum f I :=
  subset_ennOrdinalSup_image (ennFiniteSum f) (mem_finiteSubsets.mpr ⟨hEI, hE⟩)

/-- **Source:** Jech, Chapter 10, supremum characterization of (10.10), p.129.
**Statement:** An extended nonnegative value bounds the indexed sum exactly when it bounds every finite subsum.
**Proof:** Apply the indexed supremum universal property and unfold finite-subset membership.
**Formalization:** Includes empty index sets and infinite upper bounds. -/
theorem ennIndexedSum_ordinal_subset_iff {f I b : V} (hb : b ∈ˢ (ennOrdinalSet : V)) :
    ennIndexedSum f I ⊆ˢ b ↔
      ∀ E, E ⊆ˢ I → FiniteSet E → ennFiniteSum f E ⊆ˢ b := by
  constructor
  · intro h E hEI hE
    exact Subset.trans (ennFiniteSum_subset_indexedSum hE hEI) h
  · intro h
    apply (ennOrdinalSup_image_subset_iff (ennFiniteSum f) hb).mpr
    intro E hE
    obtain ⟨hEI, hfin⟩ := mem_finiteSubsets.mp hE
    exact h E hEI hfin


/-- **Source:** Jech, Chapter 10, validity of the sum in (10.10), p.129.
**Statement:** The indexed sum of extended nonnegative values belongs to the earlier carrier.
**Proof:** The ordinal and earlier extended nonnegative carriers agree.
**Formalization:** This is the membership comparison for callers of the earlier scalar API. -/
theorem ennIndexedSum_mem {f I : V}
    (hv : ∀ i, i ∈ˢ I → value f i ∈ˢ (ennrealSet : V)) :
    ennIndexedSum f I ∈ˢ (ennrealSet : V) := by
  rw [← ennOrdinalSet_eq] at hv ⊢
  exact ennIndexedSum_ordinal_mem hv

/-- **Source:** Jech, Chapter 10, supremum characterization of (10.10), p.129.
**Statement:** A bound in the earlier extended nonnegative carrier bounds the sum exactly when it bounds every finite subsum.
**Proof:** Move the bound to the equal ordinal carrier and apply the ordinal supremum criterion.
**Formalization:** The compared sums and inclusion order are sets in `V`. -/
theorem ennIndexedSum_subset_iff {f I b : V} (hb : b ∈ˢ (ennrealSet : V)) :
    ennIndexedSum f I ⊆ˢ b ↔ ∀ E, E ⊆ˢ I → FiniteSet E → ennFiniteSum f E ⊆ˢ b := by
  rw [← ennOrdinalSet_eq] at hb
  exact ennIndexedSum_ordinal_subset_iff hb

/-- **Source:** Jech, Chapter 10, index monotonicity of (10.10), p.129.
**Statement:** Restricting the index set cannot increase an arbitrary nonnegative sum.
**Proof:** Its family of finite subsets, and hence its family of finite subsum values, only shrinks.
**Formalization:** Uses inclusion of the actual supremum families. -/
theorem ennIndexedSum_mono {f I J : V} (hIJ : I ⊆ˢ J) :
    ennIndexedSum f I ⊆ˢ ennIndexedSum f J := by
  apply ennOrdinalSup_mono
  intro x hx
  obtain ⟨E, hE, rfl⟩ := mem_image.mp hx
  obtain ⟨hEI, hfin⟩ := mem_finiteSubsets.mp hE
  exact mem_image.mpr ⟨E, mem_finiteSubsets.mpr ⟨Subset.trans hEI hIJ, hfin⟩, rfl⟩

/-- **Source:** Jech, Chapter 10, termwise comparison for (10.10), p.129.
**Statement:** Increasing each summand on the same index set increases the indexed sum.
**Proof:** Compare finite subsums pointwise and apply the supremum bound criterion.
**Formalization:** The upper family's values may be infinite. -/
theorem ennIndexedSum_pointwise_mono {f g I : V}
    (hg : ∀ i, i ∈ˢ I → value g i ∈ˢ (ennrealSet : V))
    (hfg : ∀ i, i ∈ˢ I → value f i ⊆ˢ value g i) :
    ennIndexedSum f I ⊆ˢ ennIndexedSum g I := by
  apply (ennIndexedSum_subset_iff (ennIndexedSum_mem hg)).mpr
  intro E hEI hE
  exact Subset.trans (ennFiniteSum_pointwise_mono hE (fun i hi => hfg i (hEI i hi)))
    (ennFiniteSum_subset_indexedSum hE hEI)

/-- **Source:** Jech, Chapter 10, equality of indexed sums with the same values, p.129.
**Statement:** Equal nonnegative values at every specified index give equal arbitrary sums.
**Proof:** Apply termwise monotonicity in both directions.
**Formalization:** The two graphs may differ outside the specified index set. -/
theorem ennIndexedSum_congr {f g I : V}
    (hf : ∀ i, i ∈ˢ I → value f i ∈ˢ (ennrealSet : V))
    (hfg : ∀ i, i ∈ˢ I → value f i = value g i) :
    ennIndexedSum f I = ennIndexedSum g I := by
  have hg : ∀ i, i ∈ˢ I → value g i ∈ˢ (ennrealSet : V) :=
    fun i hi => hfg i hi ▸ hf i hi
  exact Subset.antisymm
    (ennIndexedSum_pointwise_mono hg (fun i hi => (hfg i hi) ▸ Subset.refl _))
    (ennIndexedSum_pointwise_mono hf (fun i hi => (hfg i hi).symm ▸ Subset.refl _))

/-- **Source:** Jech, Chapter 10, agreement of (10.10) with finite summation, p.129.
**Statement:** On a finite index set, the arbitrary indexed sum equals the finite sum.
**Proof:** Every subsum is bounded by the full finite sum, which is itself an allowed subsum.
**Formalization:** Establishes exact equality with the previously verified finite-set enumeration construction. -/
theorem ennIndexedSum_eq_finite {f I : V} (hI : FiniteSet I)
    (hv : ∀ i, i ∈ˢ I → value f i ∈ˢ (ennrealSet : V)) :
    ennIndexedSum f I = ennFiniteSum f I := by
  apply Subset.antisymm
  · exact (ennIndexedSum_subset_iff (ennFiniteSum_mem hI hv)).mpr
      (fun E hEI _ => ennFiniteSum_mono hI hEI hv)
  · exact ennFiniteSum_subset_indexedSum hI (Subset.refl I)

/-- **Source:** Jech, Chapter 10, individual bounds from (10.10), p.129.
**Statement:** Each nonnegative summand is at most the indexed sum.
**Proof:** Its singleton subsum equals that summand and is included in the supremum.
**Formalization:** The index must actually belong to the declared carrier. -/
theorem ennIndexedSum_term_subset {f I i : V} (hi : i ∈ˢ I)
    (hv : value f i ∈ˢ (ennrealSet : V)) : value f i ⊆ˢ ennIndexedSum f I := by
  rw [← ennFiniteSum_singleton hv]
  exact ennFiniteSum_subset_indexedSum (finiteSet_singleton i)
    (fun j hj => (mem_sing.mp hj).symm ▸ hi)

/-- **Source:** Jech, Chapter 10, zero summation in (10.10), p.129.
**Statement:** An arbitrary family of zero values has indexed sum zero.
**Proof:** Every finite subsum is zero; zero bounds the supremum and is its built-in lower bound.
**Formalization:** Does not require a cardinal bound or an enumeration of the index set. -/
theorem ennIndexedSum_zero {f I : V}
    (hz : ∀ i, i ∈ˢ I → value f i = realZero) : ennIndexedSum f I = (realZero : V) := by
  apply Subset.antisymm
  · apply (ennIndexedSum_subset_iff realZero_mem_ennrealSet).mpr
    intro E hEI hE
    rw [ennFiniteSum_zero hE (fun i hi => hz i (hEI i hi))]
    exact Subset.refl _
  · exact enn_nonnegative (ennIndexedSum_mem (fun i hi => (hz i hi).symm ▸ realZero_mem_ennrealSet))

/-- **Source:** Jech, Chapter 10, the empty-index convention in (10.10), p.129.
**Statement:** The arbitrary indexed sum over the empty set is zero.
**Proof:** All values on that empty domain are vacuously zero.
**Formalization:** Uses the same supremum definition as every other indexed sum. -/
theorem ennIndexedSum_empty (f : V) : ennIndexedSum f empty = (realZero : V) :=
  ennIndexedSum_zero (fun i hi => (not_mem_empty i hi).elim)

end Jech.Chapter10
