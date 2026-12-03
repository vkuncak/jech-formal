import Jech.Chapter10.SmallDisjointMeasureFamilies
import Jech.Chapter10.DisjointIndexedFamilies
import Jech.Chapter10.LeastMeasure

/-!
# Kappa-additivity and completeness of the null ideal

## The exact indexed additivity law

For an uncountable cardinal $\kappa$, a measure is
**$\kappa$-additive** when every disjoint family indexed by an
ordinal $\gamma<\kappa$ satisfies

$$\mu\!\left(\bigcup_{\alpha<\gamma}X_\alpha\right)
   =\sum_{\alpha<\gamma}\mu(X_\alpha).$$

The right side is the supremum of finite subsums from (10.10).
Thus this is a precise extension of countable additivity to a
specified range of family sizes. Our predicate records this law
for any bound; the source's cardinal and uncountability conditions
are stated where they are used.

## Lemma 10.6: a complete null ideal gives additivity

Suppose the null ideal is $\kappa$-complete. The positive/null
decomposition already proves additivity for disjoint set families
of size less than $\kappa$. An ordinal-indexed family of length
$\gamma<\kappa$ has such a range: its range is the Replacement
image of $\gamma$, whose size is below $\kappa$. The exact
indexed-to-range sum bridge now proves (10.11), including repeated
empty members. This establishes **Lemma 10.6** under the explicit
Countable Choice used to count the positive members.

## Conversely, small null unions are null

If the null ideal were not $\kappa$-complete, the earlier
disjointification theorem would produce a positive set partitioned
into fewer than $\kappa$ null sets. Enumerate that partition by a
smaller cardinal and apply indexed additivity. Every summand is
zero, so the positive set would have measure zero, a contradiction.
This implication uses no additional Choice: the small partition
already admits a well-ordered enumeration from its cardinal bound.

## Corollary 10.7: the least measure carrier

Lemma 10.5(i) made the null ideal of every measure on the least
measure-carrying cardinal $\kappa$ complete for families smaller
than $\kappa$. Lemma 10.6 now makes that measure
$\kappa$-additive. This stronger additivity is therefore forced
by minimality; it need not be separately assumed for a measure on
the least carrier.

<details class="proof" markdown="1">
<summary>Proof of Lemma 10.6, its converse, and Corollary 10.7</summary>

For Lemma 10.6, bound the index ordinal below the cardinal
$\kappa$, then use the proved small-image theorem to bound its
range. The range is pairwise disjoint and consists of carrier
subsets. Apply the small-family additivity theorem and replace
its sum by the equal indexed sum using the positive-support
bijection. This gives the exact defining law.

In the reverse direction, first note that indexed additivity
implies additivity on every small disjoint set family. Choose
its smaller-cardinal enumeration, whose injectivity preserves
disjointness, and identify its range and sum. If null completeness
failed, apply this family law to the small null partition of a
positive set constructed earlier. Its arbitrary sum is zero,
contradicting positivity. Finally combine Lemma 10.5(i) with
Lemma 10.6 to obtain the least-carrier corollary.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, kappa-additivity in equation (10.11), p.129.
**Definition:** A nontrivial measure is kappa-additive when every disjoint family indexed by an ordinal below the bound satisfies the exact arbitrary-sum measure equality.
**Rationale:** Extends countable additivity while retaining the source's ordinal-indexed formulation.
**Formalization:** Both the set family and its measure-value graph are internal; cardinalhood and uncountability of the bound are separate hypotheses where required. -/
structure IsKappaAdditiveMeasure (m S k : V) : Prop extends IsNontrivialMeasure m S where
  /-- Additivity for the actual disjoint indexed family at every index ordinal below the bound. -/
  small_disjoint_add : ∀ a, a ∈ˢ k → ∀ F, IsFunctionFrom F a (power S) → IsDisjointSetFamily F a →
    value m (sUnion (ran F)) = ennIndexedSum (measureFamilyValues m F a) a

/-- **Source:** Jech, Chapter 10, Lemma 10.6, p.129.
**Statement:** A nontrivial measure with kappa-complete null ideal is kappa-additive for a cardinal bound.
**Proof:** Apply the positive/null family decomposition to the small disjoint range and then the exact indexed-to-range sum identity.
**Formalization:** Proves the literal ordinal-indexed law (10.11), allowing repeated empty values.
**Axiom note:** CountableChoice is explicit for the countable positive-family bound; no regularity or full Choice is assumed. -/
theorem lemma_10_6 (hCC : CountableChoice V) {m S k : V} (hk : IsCardinal k)
    (hm : IsNontrivialMeasure m S) (hI : IsKappaCompleteIdealOn (measureNullIdeal m S) S k) :
    IsKappaAdditiveMeasure m S k := by
  refine ⟨hm, ?_⟩
  intro a ha F hF hd
  have hasmall : CardinalLT a k := cardinalLT_iff.mpr
    ⟨cardinalLE_of_subset (hk.ordinal.subset_of_mem ha), hk.not_cardinalLE_smaller ha⟩
  have hrsmall : CardinalLT (ran F) k := by
    rw [← image_values_eq_range hF]
    exact cardinalSmall_image hk hasmall (value F)
  exact (kappaCompleteNullIdeal_family_add hCC hm hI hF.2.2 hrsmall (hd.range_pairwise hF)).trans
    (measureFamilyValues_sum_range hm.toIsMeasureOn hF hd).symm

/-- **Source:** Jech, Chapter 10, equivalence of indexed and family additivity in (10.11), p.129.
**Statement:** A kappa-additive measure is additive on each disjoint set family of size less than the cardinal kappa.
**Proof:** Enumerate the family by a smaller cardinal, use indexed additivity, and identify the exact range sum.
**Formalization:** The enumeration is an actual internal bijection obtained from the stated small-cardinality bound.
**Axiom note:** No additional Choice is required. -/
theorem IsKappaAdditiveMeasure.family_add {m S k W : V} (hm : IsKappaAdditiveMeasure m S k)
    (hk : IsCardinal k) (hW : W ⊆ˢ power S) (hsmall : CardinalLT W k)
    (hd : PairwiseDisjoint W) : value m (sUnion W) = ennIndexedSum m W := by
  obtain ⟨a, _ha, hak, e, he⟩ := small_family_cardinal_enumeration hk hsmall
  have hE : IsFunctionFrom e a (power S) :=
    ⟨he.1.1, he.1.2.1, fun X hX => hW X (he.1.2.2 X hX)⟩
  have hEd : IsDisjointSetFamily e a := by
    intro i hi j hj hij
    exact hd _ _ (function_value_mem he.1 hi) (function_value_mem he.1 hj)
      (fun hv => hij ((show IsInjectionFrom e a W from ⟨he.1, he.2.1⟩).value_injective hi hj hv))
  have h := (hm.small_disjoint_add a hak e hE hEd).trans
    (measureFamilyValues_sum_range hm.toIsMeasureOn hE hEd)
  rwa [he.2.2] at h

/-- **Source:** Jech, Chapter 10, converse observation preceding Lemma 10.6, p.129.
**Statement:** The null ideal of a kappa-additive measure is kappa-complete for a cardinal bound.
**Proof:** Failure of completeness gives a positive set partitioned into fewer than kappa null sets; additivity would make its measure zero.
**Formalization:** Uses the actual first-index disjointification and nonempty-fibre partition already constructed.
**Axiom note:** This implication needs no additional Choice. -/
theorem IsKappaAdditiveMeasure.nullIdeal_kappaComplete {m S k : V}
    (hm : IsKappaAdditiveMeasure m S k) (hk : IsCardinal k) :
    IsKappaCompleteIdealOn (measureNullIdeal m S) S k := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨A, hAS, hpositive, P, hpartition, hsmall, hPI⟩ :=
    not_kappaCompleteIdeal_small_partition hk hm.toIsNontrivialMeasure.nullIdeal.toIsIdealOn hn
  have hP : P ⊆ˢ power S := fun X hX =>
    mem_power.mpr (mem_measureNullIdeal.mp (hPI X hX)).1
  have hsum := hm.family_add hk hP hsmall hpartition.2.1
  have hz : ennIndexedSum m P = (realZero : V) :=
    ennIndexedSum_zero (fun X hX => (mem_measureNullIdeal.mp (hPI X hX)).2)
  rw [hpartition.2.2, hz] at hsum
  exact hpositive (mem_measureNullIdeal.mpr ⟨hAS, hsum⟩)

/-- **Source:** Jech, Chapter 10, Lemma 10.6 and its preceding converse, p.129.
**Statement:** For a nontrivial measure and cardinal bound, kappa-additivity is equivalent to completeness of the null ideal under Countable Choice.
**Proof:** Combine the exact indexed additivity theorem with the disjoint-null-partition converse.
**Formalization:** Equates the constructed measure-sum law with the established actual-family ideal closure property.
**Axiom note:** CountableChoice is needed only for the completeness-to-additivity direction. -/
theorem kappaAdditive_iff_nullIdeal_complete (hCC : CountableChoice V) {m S k : V}
    (hk : IsCardinal k) (hm : IsNontrivialMeasure m S) :
    IsKappaAdditiveMeasure m S k ↔ IsKappaCompleteIdealOn (measureNullIdeal m S) S k :=
  ⟨fun h => h.nullIdeal_kappaComplete hk, fun h => lemma_10_6 hCC hk hm h⟩

/-- **Source:** Jech, Chapter 10, Corollary 10.7, p.130.
**Statement:** Every nontrivial measure on the least measure-carrying cardinal kappa is kappa-additive under Countable Choice.
**Proof:** Lemma 10.5(i) gives the complete null ideal and Lemma 10.6 gives additivity.
**Formalization:** Applies to every actual measure graph on that least cardinal, not only one chosen witness.
**Axiom note:** The CountableChoice hypothesis is inherited from Lemma 10.6. -/
theorem corollary_10_7 (hCC : CountableChoice V) {m k : V}
    (hk : IsLeastNontrivialMeasureCardinal k) (hm : IsNontrivialMeasure m k) :
    IsKappaAdditiveMeasure m k k := lemma_10_6 hCC hk.1 hm (lemma_10_5_i hk hm)

end Jech.Chapter10
