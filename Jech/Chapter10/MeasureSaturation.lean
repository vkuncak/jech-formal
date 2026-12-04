import Jech.Chapter10.FiniteMeasureFamilies
import Jech.Chapter10.SigmaSaturatedIdeals
import Jech.Chapter10.MeasureNullIdeals
import Jech.Chapter05.CountableChoiceConsequences

/-!
# Why the null ideal is sigma-saturated

## Countably many positive pieces

Let $W$ be a family of pairwise disjoint subsets of a probability
space, all of positive measure. The measures need not have a common
positive lower bound: they may become arbitrarily small. Nevertheless,
there can be only countably many members of $W$.

For each natural $n$, put into $W_n$ the members with measure at
least $2^{-n}$. Each $W_n$ is finite by the preceding finite-mass
bound. Every positive real exceeds some dyadic radius, so every
member of $W$ belongs to one of these finite families. Consequently
$W$ is a countable union of finite sets and is at most countable.
The source uses reciprocal natural thresholds; dyadic thresholds
give the same cover and reuse our proved real-number estimates.

The last inference is where **Countable Choice** enters this
argument. It selects compatible enumerations of the countably many
finite families. The finite bound itself required no additional
Choice. We keep this distinction visible in the formal statements
instead of hiding a selection principle in the word “countable.”

## Applying the bound to negligible sets

For a nontrivial measure, the null family is already a proper
countably complete ideal and contains every singleton. A carrier
subset outside that ideal has strictly positive measure: all
measure values are nonnegative, and the only excluded possibility
is zero. The countability result therefore supplies the final
condition in (10.8). The null ideal is sigma-saturated in precisely
the literal-disjointness sense introduced above.

This observation turns the measure problem into an ideal problem.
Any obstruction to a sigma-saturated ideal is automatically an
obstruction to a nontrivial measure, under the same stated Choice
assumptions. Conversely, a sigma-saturated ideal alone does not yet
provide numerical measure values; no such converse is asserted here.

<details class="proof" markdown="1">
<summary>Proof of countability and null-ideal saturation</summary>

Separate $W_n$ from $W$ using the inequality
$2^{-n}\le\mu(A)$. The positive-threshold theorem makes it finite.
Replacement forms the actual family of these $W_n$ from $\omega$;
its image is at most countable even if several thresholds give
the same family. Countable Choice and the countable-union theorem
make its union at most countable. A member of $W$ has a positive
real measure, so the dyadic coinitiality theorem places it in one
of the $W_n$. Subsets of at most countable sets are at most countable,
which proves the desired bound on $W$.

For a nontrivial measure, use the previously proved countable
completeness and singleton-null laws. If a subset of the carrier is
not null, its nonnegative measure cannot equal zero. Hence it is
positive, and the bound just proved applies to every disjoint
family of ideal-positive sets. These are exactly the remaining
fields of the sigma-saturation assertion.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

private theorem ordinal_dyadic_radius_positive {n : V} (hn : n ∈ˢ (omega : V)) :
    CutLT realOrdinalZero (dyadicOrdinalRadius n) :=
  (principalCut_order_iff rationalOrdinalLT_linearOrder (rationalOrdinalNat_mem empty_mem_omega)
    (dyadicOrdinalWeight_mem hn)).mp (dyadicOrdinalWeight_pos hn)

private theorem ordinal_dyadic_radius_below {x : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hp : CutLT realOrdinalZero x) : ∃ n, n ∈ˢ (omega : V) ∧ CutLT (dyadicOrdinalRadius n) x := by
  have hd := principalCutImage_dense (rationalOrdinalDenseOrder (V := V)) rationalOrdinalNoEndpoints
  obtain ⟨u, hu, hzu, hux⟩ := hd.2 realOrdinalZero realOrdinalZero_mem x hx hp
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hu
  have hq0 := (principalCut_order_iff rationalOrdinalLT_linearOrder
    (rationalOrdinalNat_mem empty_mem_omega) hq).mpr hzu
  obtain ⟨n, hn, hsmall⟩ := dyadicOrdinalWeight_small hq hq0
  exact ⟨n, hn, ((principalCut_order_iff rationalOrdinalLT_linearOrder
    (dyadicOrdinalWeight_mem hn) hq).mp hsmall).trans hux⟩

/-- **Source:** Jech, Chapter 10, disjoint positive-family argument in (10.8), p.128.
**Statement:** Under Countable Choice, a disjoint family of positive subsets of a probability space is at most countable.
**Proof:** Cover it by the finite families above each positive ordinal dyadic threshold and apply the countable-union theorem.
**Formalization:** The thresholds are principal ordinal rational cuts. Their subfamilies and their countable image family are actual internal sets.
**Axiom note:** CountableChoice is explicit; no full AxiomOfChoice premise is used. -/
theorem probability_disjoint_positive_countable (hCC : CountableChoice V)
    {m S W : V} (hm : IsProbabilityMeasureOn m (power S) S)
    (hW : W ⊆ˢ power S) (hd : PairwiseDisjoint W)
    (hpos : ∀ A, A ∈ˢ W → RealLT realZero (value m A)) : AtMostCountable W := by
  let E : V → V := fun n => sep W (fun A => dyadicOrdinalRadius n ⊆ˢ value m A)
  have hfinite : ∀ n, n ∈ˢ (omega : V) → FiniteSet (E n) := by
    intro n hn
    apply probability_ordinal_disjoint_threshold_finite hm (Subset.trans sep_subset hW)
      (fun A B hA hB hne => hd A B (mem_sep.mp hA).1 (mem_sep.mp hB).1 hne)
      (rationalOrdinalReal_mem (dyadicOrdinalWeight_mem hn)) (ordinal_dyadic_radius_positive hn)
    intro A hA
    exact (mem_sep.mp hA).2
  have hcover : W ⊆ˢ sUnion (image E (omega : V)) := by
    intro A hA
    have hreal := probability_value_real hm (hW A hA)
    have hpositive := hpos A hA
    rw [← realOrdinalSet_eq_realSet] at hreal
    rw [← realOrdinalZero_eq] at hpositive
    obtain ⟨n, hn, hsmall⟩ := ordinal_dyadic_radius_below hreal hpositive
    exact mem_sUnion.mpr ⟨E n, mem_image.mpr ⟨n, hn, rfl⟩,
      mem_sep.mpr ⟨hA, hsmall.1⟩⟩
  apply atMostCountable_subset (countableChoice_union hCC
    (atMostCountable_image (Or.inr omega_countable) E) ?_) hcover
  intro D hD
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hD
  exact Or.inl (hfinite n hn)

/-- **Source:** Jech, Chapter 10, (10.7)–(10.8), p.128.
**Statement:** A subset outside the null ideal of a nontrivial measure has strictly positive measure.
**Proof:** Its measure is nonnegative, and equality to zero would put it in the null ideal.
**Formalization:** The carrier inclusion is retained explicitly; no Choice is needed. -/
theorem IsNontrivialMeasure.positive_of_not_null {m S A : V}
    (hm : IsNontrivialMeasure m S) (hA : A ⊆ˢ S)
    (hn : ¬ A ∈ˢ measureNullIdeal m S) : RealLT realZero (value m A) := by
  refine ⟨(probability_value_bounds hm.probability (mem_power.mpr hA)).1, ?_⟩
  intro he
  exact hn (mem_measureNullIdeal.mpr ⟨hA, he.symm⟩)

/-- **Source:** Jech, Chapter 10, the sigma-saturated null ideal in (10.8), p.128.
**Statement:** Under Countable Choice, the null ideal of a nontrivial measure is sigma-saturated.
**Proof:** Combine its proved proper countable completeness and null singletons with countability of disjoint positive families.
**Formalization:** Uses the exact literal-disjointness definition of sigma-saturation.
**Axiom note:** The CountableChoice hypothesis is inherited only from the countable union of finite threshold families. -/
theorem IsNontrivialMeasure.sigmaSaturatedNullIdeal (hCC : CountableChoice V)
    {m S : V} (hm : IsNontrivialMeasure m S) :
    IsSigmaSaturatedSetIdealOn (measureNullIdeal m S) S := by
  refine ⟨hm.nullIdeal, (fun x hx => hm.singleton_mem_nullIdeal hx), ?_⟩
  intro W hW hpositive hdisjoint
  exact probability_disjoint_positive_countable hCC hm.probability hW
    (fun A B hA hB hne => hdisjoint A hA B hB hne)
    (fun A hA => hm.positive_of_not_null (mem_power.mp (hW A hA)) (hpositive A hA))

end Jech.Chapter10
