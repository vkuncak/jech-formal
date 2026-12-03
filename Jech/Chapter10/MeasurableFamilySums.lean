import Jech.Chapter10.CountableMeasureFamilies
import Jech.Chapter10.IndexedSumSupport
import Jech.Chapter10.MeasureArithmetic

/-!
# Adding a countable family of measurable sets

## Returning to a measure with a restricted domain

The measure problem asks about measures on every subset of a
carrier. Lebesgue measure instead has a specified sigma-algebra
as its domain. When we apply the preceding indexed-sum machinery
to the Vitali exercise, every set whose measure is used must
belong to that sigma-algebra.

For an at most countable pairwise disjoint family $W$ of
measurable sets, the usual family form of additivity is

$$\mu\!\left(\bigcup W\right)
=\sum_{A\in W}\mu(A).$$

The arbitrary indexed sum on the right is exactly the finite-subsum
supremum already constructed. The sequence-based measure axiom
gives this equality after an injected enumeration is padded by
empty sets. Every occupied position is measurable because it is
a member of $W$, and every empty padding position is measurable
because the domain is a sigma-algebra.

This gives a useful finite-mass consequence. Suppose all members
of such a disjoint family lie in a measurable set $B$ of finite
measure, and each has measure at least a fixed $c>0$. Then the
family is finite. Its indexed sum is bounded by $\mu(B)$, so
the proved positive-threshold theorem for arbitrary sums applies.
The conclusion needs only the supplied countability of the family;
it introduces no new Choice assumption.

<details class="proof" markdown="1">
<summary>Proof of family additivity and the finite-mass consequence</summary>

Take an actual injection of $W$ into $\omega$. Invert it on
its range and fill unused natural positions with the empty set.
The resulting sequence is measurable at every position and is
disjoint, including the empty positions. Its union is exactly
$\bigcup W$. Countable additivity gives its measure as a series.
The already proved zero-padded-series identity turns that series
into the indexed sum over $W$.

The countable union belongs to the sigma-algebra. If it is
contained in $B$, measure monotonicity bounds the sum by the
finite real $\mu(B)$. The arbitrary-sum threshold bound then
proves finiteness, since each index contributes at least $c$.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, countable measurable families in Exercise 10.1, p.137.
**Statement:** The padded inverse enumeration of a countable family in a sigma-algebra is a sequence in that sigma-algebra.
**Proof:** The inverse values are original family members; unoccupied labels use its measurable empty set.
**Formalization:** Establishes the precise restricted measure domain at every sequence position. -/
theorem countableSetFamilySequence_measurable {p W M S : V}
    (hp : IsInjectionFrom p W omega) (hM : IsSigmaAlgebra M S) (hW : W ⊆ˢ M) :
    IsFunctionFrom (countableSetFamilySequence p) omega M := by
  classical
  unfold countableSetFamilySequence
  apply graph_isFunctionFrom
  intro n _
  by_cases hn : n ∈ˢ ran p
  · rw [ite_eq_left hn]
    exact hW _ (function_value_mem (inverse_isBijectionFrom hp.toRange).1 hn)
  · rw [ite_eq_right hn]
    exact hM.empty_mem

/-- **Source:** Jech, Chapter 10, disjoint translated measurable sets in Exercise 10.1, p.137.
**Statement:** The measure of the union of a countable disjoint measurable family is its exact arbitrary indexed sum.
**Proof:** Apply countable additivity to the actual padded inverse enumeration and identify its measure series with the indexed sum.
**Formalization:** Works on an arbitrary supplied sigma-algebra rather than requiring a full power-set measure.
**Axiom note:** No additional Choice is used beyond the supplied countability witness. -/
theorem measure_countable_measurable_family_add {m M S W : V} (hm : IsMeasureOn m M S)
    (hcount : AtMostCountable W) (hW : W ⊆ˢ M) (hd : PairwiseDisjoint W) :
    value m (sUnion W) = ennIndexedSum m W := by
  classical
  obtain ⟨p, hp⟩ := hcount.cardinalLE
  have hF := countableSetFamilySequence_measurable hp hm.sigmaAlgebra hW
  have hWP : W ⊆ˢ power S := Subset.trans hW hm.sigmaAlgebra.toIsSetAlgebra.1
  have hv : ∀ A, A ∈ˢ W → value m A ∈ˢ (ennrealSet : V) :=
    fun A hA => function_value_mem hm.function (hW A hA)
  rw [← countableSetFamilySequence_union hp hWP,
    hm.countable_add _ hF (countableSetFamilySequence_disjoint hp hd),
    ennIndexedSum_eq_countableSequence hp hv]
  apply ennSum_congr
    (graph_isFunctionFrom (fun _ hn => function_value_mem hm.function (function_value_mem hF hn)))
    (ennCountableSequence_function hp hv)
  intro n hn
  rw [value_graph_on _ _ hn]
  unfold countableSetFamilySequence ennCountableSequence
  rw [value_graph_on _ _ hn, value_graph_on _ _ hn]
  by_cases hnR : n ∈ˢ ran p
  · simp only [hnR, ite_true]
  · simp only [hnR, ite_false, hm.empty_eq]

/-- **Source:** Jech, Chapter 10, bounded-union contradiction in Exercise 10.1, p.137.
**Statement:** A countable disjoint measurable family inside a finite-measure set is finite if its members have one common positive lower measure bound.
**Proof:** Family additivity and monotonicity bound its indexed sum by the finite containing-set measure; apply the positive-threshold finiteness theorem.
**Formalization:** Both the finite bound and every measure-domain membership are explicit. -/
theorem measurable_disjoint_threshold_finite {m M S W B c : V} (hm : IsMeasureOn m M S)
    (hcount : AtMostCountable W) (hW : W ⊆ˢ M) (hd : PairwiseDisjoint W)
    (hB : B ∈ˢ M) (hfinite : value m B ∈ˢ (realSet : V)) (hUB : sUnion W ⊆ˢ B)
    (hc : c ∈ˢ realSet) (hcp : RealLT realZero c)
    (hvalues : ∀ A, A ∈ˢ W → c ⊆ˢ value m A) : FiniteSet W := by
  apply ennIndexedSum_threshold_finite hfinite hc hcp (W := W)
    (I := W) (f := m) _ (Subset.refl W) hvalues
  rw [← measure_countable_measurable_family_add hm hcount hW hd]
  exact measure_monotone hm (hm.sigmaAlgebra.atMostCountable_union_mem hcount hW) hB hUB

end Jech.Chapter10
