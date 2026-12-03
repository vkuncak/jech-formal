import Jech.Chapter10.IndexedSumTransport
import Jech.Chapter10.FiniteSumEstimates
import Jech.Chapter03.Dedekind
import Jech.Chapter04.DyadicRadii
import Jech.Chapter05.CountableChoiceConsequences

/-!
# A finite nonnegative sum has countable positive support

## The support is the part that contributes

The **positive support** of a nonnegative family is the set of
indices where its value is not zero. Keeping only these indices
does not change the sum, by the zero-deletion theorem. Moreover,
the entire sum is zero exactly when every term is zero: each term
lies below the sum and is itself nonnegative.

Suppose now that the arbitrary indexed sum is finite. Although
the index set may be very large, its positive support is at most
countable under Countable Choice. This is the observation following
(10.10), and it explains why arbitrary nonnegative summation can
often be reduced to an ordinary series once its total is finite.

## Finitely many terms above each threshold

Let $b$ be a finite real upper bound for the sum, and fix $c>0$.
There are only finitely many indices with value at least $c$.
Otherwise, a finite subfamily of any prescribed natural size would
exist. Choose $n$ with $nc>b$. A subfamily of size $n$ then has
subsum at least $nc$, contradicting the bound $b$ on all finite
subsums.

Each positive term is itself finite, since it lies below the finite
total. It therefore exceeds some dyadic radius $2^{-n}$. The
positive support is covered by the countably many finite threshold
families. Countable Choice makes their union at most countable.
As with disjoint positive sets in a probability space, the finite
threshold bound needs no additional Choice; the countable union
step is where that assumption is used.

<details class="proof" markdown="1">
<summary>Proof of the support and countability statements</summary>

Separate the nonzero indices from the original carrier. Outside
this set the values are zero, so restriction preserves the sum.
If the sum is zero, the singleton-subsummand bound and nonnegativity
force every term to be zero. The converse is the arbitrary zero-sum
theorem.

For a positive threshold, assume the threshold family is infinite.
The Archimedean property supplies a natural size whose multiple
of the threshold exceeds the proposed finite upper bound. Take
one finite subset of that size. The common-lower-bound theorem
and the supremum definition give incompatible lower and upper
bounds for its sum.

Finally form the threshold family at every internal natural dyadic
radius. Replacement makes their family at most countable, and each
member is finite by the preceding argument. The countable-union
theorem under Countable Choice bounds its union. Every nonzero
term belongs to that union by nonnegativity, finite-total bounds
and dyadic coinitiality. Hence its positive support is at most
countable as claimed.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, nonzero summands after (10.10), p.129.
**Definition:** The nonzero support is the internal set of specified indices at which the graph value is not zero.
**Rationale:** For nonnegative families these are precisely the terms that contribute positive mass.
**Formalization:** Separation keeps the support bounded by the original internal index set. -/
noncomputable def nonzeroIndices (f I : V) : V := sep I (fun i => value f i ≠ realZero)

/-- **Source:** Jech, Chapter 10, support in the arbitrary nonnegative sum, p.129.
**Statement:** Support membership means original-index membership and a nonzero value.
**Proof:** Unfold the separated support.
**Formalization:** The carrier clause is retained even before value assumptions are made. -/
theorem mem_nonzeroIndices {f I i : V} :
    i ∈ˢ nonzeroIndices f I ↔ i ∈ˢ I ∧ value f i ≠ realZero := mem_sep

/-- **Source:** Jech, Chapter 10, deleting zero terms in (10.10), p.129.
**Statement:** Restricting a nonnegative family to its positive support preserves its indexed sum.
**Proof:** Every index outside the separated support has value zero; apply the restriction theorem.
**Formalization:** Uses the exact original value graph on the actual internal support. -/
theorem ennIndexedSum_support {f I : V}
    (hv : ∀ i, i ∈ˢ I → value f i ∈ˢ (ennrealSet : V)) :
    ennIndexedSum f I = ennIndexedSum f (nonzeroIndices f I) := by
  apply ennIndexedSum_restrict_of_zero sep_subset hv
  intro i hi hn
  apply Classical.byContradiction
  intro hne
  exact hn (mem_nonzeroIndices.mpr ⟨hi, hne⟩)

/-- **Source:** Jech, Chapter 10, vanishing criterion for (10.10), p.129.
**Statement:** A nonnegative indexed sum is zero exactly when every summand is zero.
**Proof:** Every summand lies between zero and the total; conversely all finite subsums of a zero family are zero.
**Formalization:** Applies to arbitrary internal index carriers without a Choice premise. -/
theorem ennIndexedSum_eq_zero_iff {f I : V}
    (hv : ∀ i, i ∈ˢ I → value f i ∈ˢ (ennrealSet : V)) :
    ennIndexedSum f I = (realZero : V) ↔ ∀ i, i ∈ˢ I → value f i = realZero := by
  constructor
  · intro he i hi
    have hb := ennIndexedSum_term_subset hi (hv i hi)
    rw [he] at hb
    exact Subset.antisymm hb (enn_nonnegative (hv i hi))
  · exact ennIndexedSum_zero

/-- **Source:** Jech, Chapter 10, finite positive-threshold bound after (10.10), p.129.
**Statement:** A family of indices with values above a fixed positive real is finite whenever the indexed sum has a finite real upper bound.
**Proof:** An infinite threshold family would contain a finite subfamily whose common-lower-bound sum exceeds that bound.
**Formalization:** Uses one finite-size witness and the exact supremum definition, with no additional Choice. -/
theorem ennIndexedSum_threshold_finite {f I W b c : V}
    (hb : b ∈ˢ (realSet : V)) (hc : c ∈ˢ (realSet : V)) (hcp : RealLT realZero c)
    (hbound : ennIndexedSum f I ⊆ˢ b) (hWI : W ⊆ˢ I)
    (hvalues : ∀ i, i ∈ˢ W → c ⊆ˢ value f i) : FiniteSet W := by
  apply Classical.byContradiction
  intro hinf
  obtain ⟨n, hn, hlarge⟩ := real_archimedean_multiples hb hc hcp
  obtain ⟨E, hEW, hsize⟩ := InfiniteSet.subset_of_size (show InfiniteSet W from hinf) hn
  have hlo := ennFiniteSum_lower_constant hn hsize hc (fun i hi => hvalues i (hEW i hi))
  have hhi := Subset.trans
    (ennFiniteSum_subset_indexedSum (show FiniteSet E from ⟨n, hn, hsize⟩) (Subset.trans hEW hWI)) hbound
  exact hlarge.2 (Subset.antisymm hlarge.1 (Subset.trans hlo hhi))

/-- **Source:** Jech, Chapter 10, the observation following (10.10), p.129.
**Statement:** Under Countable Choice, a nonnegative family with finite real indexed sum has at most countable positive support.
**Proof:** Its positive support is covered by the finite families above each dyadic threshold.
**Formalization:** Finite-total bounds first prove each positive term is an actual real; the countable cover consists of actual internal sets.
**Axiom note:** CountableChoice is explicit for the countable union of finite families. -/
theorem ennIndexedSum_support_countable (hCC : CountableChoice V) {f I : V}
    (hv : ∀ i, i ∈ˢ I → value f i ∈ˢ (ennrealSet : V))
    (hfinite : ennIndexedSum f I ∈ˢ (realSet : V)) : AtMostCountable (nonzeroIndices f I) := by
  let E : V → V := fun n => sep I (fun i => dyadicRadius n ⊆ˢ value f i)
  have hE : ∀ n, n ∈ˢ (omega : V) → FiniteSet (E n) := by
    intro n _
    exact ennIndexedSum_threshold_finite hfinite (dyadicRadius_mem n) (dyadicRadius_pos n)
      (Subset.refl _) sep_subset (fun i hi => (mem_sep.mp hi).2)
  have hcover : nonzeroIndices f I ⊆ˢ sUnion (image E (omega : V)) := by
    intro i hi
    obtain ⟨hiI, hnonzero⟩ := mem_nonzeroIndices.mp hi
    have hreal := enn_finite_of_subset_real (hv i hiI) hfinite
      (ennIndexedSum_term_subset hiI (hv i hiI))
    have hpositive : RealLT realZero (value f i) :=
      ⟨enn_nonnegative (hv i hiI), fun he => hnonzero he.symm⟩
    obtain ⟨n, hn, hsmall⟩ := dyadicRadius_small hreal hpositive
    exact mem_sUnion.mpr ⟨E n, mem_image.mpr ⟨n, hn, rfl⟩,
      mem_sep.mpr ⟨hiI, hsmall.1⟩⟩
  apply atMostCountable_subset (countableChoice_union hCC
    (atMostCountable_image (Or.inr omega_countable) E) ?_) hcover
  intro D hD
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hD
  exact Or.inl (hE n hn)

/-- **Source:** Jech, Chapter 10, finite-total condition immediately after (10.10), p.129.
**Statement:** If a nonnegative indexed sum is not infinity, its positive support is at most countable under Countable Choice.
**Proof:** A valid extended value different from infinity is a finite real; apply the support theorem.
**Formalization:** This is the source's literal not-infinity formulation.
**Axiom note:** Requires only the explicit CountableChoice used in the support theorem. -/
theorem ennIndexedSum_support_countable_of_ne_top (hCC : CountableChoice V) {f I : V}
    (hv : ∀ i, i ∈ˢ I → value f i ∈ˢ (ennrealSet : V))
    (hfinite : ennIndexedSum f I ≠ ennTop) : AtMostCountable (nonzeroIndices f I) :=
  ennIndexedSum_support_countable hCC hv (enn_finite_of_ne_top (ennIndexedSum_mem hv) hfinite).1

end Jech.Chapter10
