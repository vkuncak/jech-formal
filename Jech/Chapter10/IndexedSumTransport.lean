import Jech.Chapter10.IndexedNonnegativeSums
import Jech.Chapter10.FiniteSumTransport

/-!
# Transporting arbitrary nonnegative sums

The names of indices do not affect a nonnegative sum. If an
injection sends each source index to a target index with the same
value, the source sum is at most the target sum. When that map is
a bijection, the two sums are equal. The proof reduces both claims
to the finite-subsums definition, so it also works for infinite
totals and for index sets that are not well-orderable.

There is a second useful way to change an index set. Suppose
$J\subseteq I$ contains every index with a nonzero value. Then
the sum on $J$ equals the sum on $I$. In every finite subsum on
$I$, deleting the indices outside $J$ removes only zeros. Its
value is therefore already a finite subsum on $J$. The reverse
comparison follows from inclusion.

These are the bridges needed when a disjoint family of sets is
enumerated, relabelled, or split into positive and null members.
They preserve the actual constructed sum, rather than introducing
a separate enumerated interpretation of it.

<details class="proof" markdown="1">
<summary>Proof of reindexing and deletion of zero terms</summary>

Map a finite source subset along the injection. Its image is finite,
lies in the target, and has the same finite sum by the finite
transport theorem. Hence every finite source subsum is bounded by
the target indexed sum. The supremum bound criterion proves the
injection comparison. Apply it also to the actual inverse graph
of a bijection to obtain equality. Inverse evaluation and the
given correspondence of values verify the reverse comparison.

For a subset containing all nonzero terms, intersect each finite
source index set with that subset. The finite zero-deletion theorem
preserves its sum. This intersection is a finite target index set,
so the same supremum argument gives the required comparison. Index
monotonicity gives the reverse inequality. No additional Choice
is used in either proof.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, reindexing the sums in (10.10)–(10.11), p.129.
**Statement:** An injection preserving the values at corresponding indices gives a comparison of indexed sums.
**Proof:** Each finite source subsum is the equal subsum on its finite target image.
**Formalization:** The injection is an actual internal graph; neither a well-order nor a finite total is assumed. -/
theorem ennIndexedSum_ordinal_injection_le {f g p I J : V} (hp : IsInjectionFrom p I J)
    (hg : ∀ j, j ∈ˢ J → value g j ∈ˢ (ennOrdinalSet : V))
    (hvalues : ∀ i, i ∈ˢ I → value g (value p i) = value f i) :
    ennIndexedSum f I ⊆ˢ ennIndexedSum g J := by
  apply (ennIndexedSum_ordinal_subset_iff (ennIndexedSum_ordinal_mem hg)).mpr
  intro E hEI hE
  rw [← ennFiniteSum_injective_directImage hp hE hEI (fun x hx => hvalues x (hEI x hx))]
  apply ennFiniteSum_subset_indexedSum (finiteSet_directImage hp.1.1 hE)
  intro j hj
  obtain ⟨i, _, hij⟩ := mem_directImage.mp hj
  exact hp.1.2.2 j (mem_ran.mpr ⟨i, hij⟩)

/-- **Source:** Jech, Chapter 10, enumeration independence for the indexed sums in Lemma 10.6, p.129.
**Statement:** A bijection preserving values preserves the whole arbitrary indexed sum.
**Proof:** Apply the injection comparison to the bijection and to its actual inverse graph.
**Formalization:** Both directions use actual finite image sets and exact inverse evaluation, including empty carriers. -/
theorem ennIndexedSum_ordinal_bijection {f g p I J : V} (hp : IsBijectionFrom p I J)
    (hf : ∀ i, i ∈ˢ I → value f i ∈ˢ (ennOrdinalSet : V))
    (hg : ∀ j, j ∈ˢ J → value g j ∈ˢ (ennOrdinalSet : V))
    (hvalues : ∀ i, i ∈ˢ I → value g (value p i) = value f i) :
    ennIndexedSum f I = ennIndexedSum g J := by
  apply Subset.antisymm (ennIndexedSum_ordinal_injection_le ⟨hp.1, hp.2.1⟩ hg hvalues)
  have hi := inverse_isBijectionFrom hp
  apply ennIndexedSum_ordinal_injection_le ⟨hi.1, hi.2.1⟩ hf
  intro j hj
  obtain ⟨i, hiI, hij⟩ := surjection_value_surjective ⟨hp.1, hp.2.2⟩ hj
  have hinv := value_inverse_of_pair hp.2.1
    (pair_value_mem hp.1.1 (hp.1.2.1.symm ▸ hiI))
  rw [hij] at hinv
  rw [hinv, ← hvalues i hiI, hij]

/-- **Source:** Jech, Chapter 10, restriction to the positive support in (10.10) and Lemma 10.6, p.129.
**Statement:** Restricting to a subset that contains every nonzero term preserves the indexed sum.
**Proof:** Delete zero terms from each finite subsum and apply the supremum bound; inclusion gives the reverse inequality.
**Formalization:** The original graph is used on both index sets, so no external summation convention is introduced. -/
theorem ennIndexedSum_ordinal_restrict_of_zero {f I J : V} (hJI : J ⊆ˢ I)
    (hv : ∀ i, i ∈ˢ I → value f i ∈ˢ (ennOrdinalSet : V))
    (hz : ∀ i, i ∈ˢ I → ¬ i ∈ˢ J → value f i = realOrdinalZero) :
    ennIndexedSum f I = ennIndexedSum f J := by
  apply Subset.antisymm
  · apply (ennIndexedSum_ordinal_subset_iff (ennIndexedSum_ordinal_mem (fun j hj => hv j (hJI j hj)))).mpr
    intro E hEI hE
    rw [ennFiniteSum_ordinal_inter_of_zero hE (fun i hi => hv i (hEI i hi))
      (fun i hi hn => hz i (hEI i hi) hn)]
    exact ennFiniteSum_subset_indexedSum (finiteSet_subset hE (inter_subset_left E J))
      (inter_subset_right E J)
  · exact ennIndexedSum_mono hJI

/-- **Source:** Jech, Chapter 10, reindexing the sums in (10.10)–(10.11), p.129.
**Statement:** An injection preserving the values at corresponding indices gives a comparison of indexed sums.
**Proof:** Compare the scalar carriers and apply the corresponding ordinal transport result.
**Formalization:** The injection is an actual internal graph; neither a well-order nor a finite total is assumed. -/
theorem ennIndexedSum_injection_le {f g p I J : V} (hp : IsInjectionFrom p I J)
    (hg : ∀ j, j ∈ˢ J → value g j ∈ˢ (ennrealSet : V))
    (hvalues : ∀ i, i ∈ˢ I → value g (value p i) = value f i) :
    ennIndexedSum f I ⊆ˢ ennIndexedSum g J := by
  rw [← ennOrdinalSet_eq] at hg
  exact ennIndexedSum_ordinal_injection_le hp hg hvalues

/-- **Source:** Jech, Chapter 10, enumeration independence for the indexed sums in Lemma 10.6, p.129.
**Statement:** A bijection preserving values preserves the whole arbitrary indexed sum.
**Proof:** Compare the scalar carriers and apply the corresponding ordinal transport result.
**Formalization:** Both directions use actual finite image sets and exact inverse evaluation, including empty carriers. -/
theorem ennIndexedSum_bijection {f g p I J : V} (hp : IsBijectionFrom p I J)
    (hf : ∀ i, i ∈ˢ I → value f i ∈ˢ (ennrealSet : V))
    (hg : ∀ j, j ∈ˢ J → value g j ∈ˢ (ennrealSet : V))
    (hvalues : ∀ i, i ∈ˢ I → value g (value p i) = value f i) :
    ennIndexedSum f I = ennIndexedSum g J := by
  rw [← ennOrdinalSet_eq] at hf hg
  exact ennIndexedSum_ordinal_bijection hp hf hg hvalues

/-- **Source:** Jech, Chapter 10, restriction to the positive support in (10.10) and Lemma 10.6, p.129.
**Statement:** Restricting to a subset that contains every nonzero term preserves the indexed sum.
**Proof:** Compare the scalar carriers and apply the corresponding ordinal transport result.
**Formalization:** The original graph is used on both index sets, so no external summation convention is introduced. -/
theorem ennIndexedSum_restrict_of_zero {f I J : V} (hJI : J ⊆ˢ I)
    (hv : ∀ i, i ∈ˢ I → value f i ∈ˢ (ennrealSet : V))
    (hz : ∀ i, i ∈ˢ I → ¬ i ∈ˢ J → value f i = realZero) :
    ennIndexedSum f I = ennIndexedSum f J := by
  rw [← ennOrdinalSet_eq] at hv
  rw [← realOrdinalZero_eq] at hz
  exact ennIndexedSum_ordinal_restrict_of_zero hJI hv hz

end Jech.Chapter10
