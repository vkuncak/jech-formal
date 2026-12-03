import Jech.Chapter07.BooleanSaturation

/-!
# Completeness from small antichains

## Replacing an arbitrary family by incompatible pieces

A large family can have the same supremum as a much smaller
antichain. To find the latter, consider all positive elements
that lie below some member of the original family, and take an
antichain maximal within that collection. This uses the stated
Axiom of Choice through Zorn's lemma.

The crucial point is that one need not already know that the
original family has a supremum. If the selected antichain has
a supremum, that element automatically serves as the supremum
of the whole family. This observation turns a bound on the sizes
of antichains into a completeness theorem.

<details class="proof" markdown="1">
<summary>Why the two families have the same supremum</summary>

Let $W$ be maximal among the antichains of positive elements
below members of $X$, and suppose $s=\sum W$ exists. If some
$x\in X$ failed to lie below $s$, the difference $d=x-s$ would
be positive. It would be below $x$ and disjoint from every
member of $W$, since those members lie below $s$. Thus $d$
could be adjoined to $W$ inside the same prescribed collection.
Maximality would put $d$ into $W$, forcing it both below $s$
and disjoint from $s$, a contradiction.

Therefore $s$ bounds $X$. Any upper bound of $X$ also bounds
$W$, because every member of $W$ lies below a member of $X$.
Leastness of $s$ for $W$ now gives leastness for $X$.

</details>

## Exercise 7.33 — Small sums suffice under saturation

**Statement.** If a Boolean algebra is both $\kappa$-complete
and $\kappa$-saturated, prove that it is complete. Here saturation
uses the antichain chain condition, as explained in the preceding
section. State the Choice assumption used to select a maximal
antichain.

<details class="proof" markdown="1">
<summary>Solution of Exercise 7.33</summary>

Given any carrier family $X$, choose the relatively maximal
antichain described above. The chain condition and cardinal
comparability imply $|W|<\kappa$. Kappa-completeness supplies
$\sum W$, and the preceding argument makes it $\sum X$.
Thus every sum exists. The earlier completeness criterion then
supplies every product as well. No regularity assumption on
$\kappa$ is needed for this argument.

The same proof gives a useful special case: a countably complete
algebra with the countable chain condition is complete. Its
selected antichain is directly at most countable, so countable
completeness supplies the required sum.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, maximal-antichain argument for Exercise 7.33, p.88.
**Statement:** A supremum of an antichain maximal among the positive refinements of a family is a supremum of that family.
**Proof:** A positive difference from the proposed upper bound could be adjoined; leastness follows because every antichain member refines an original member.
**Formalization:** Does not assume completeness or invoke Choice; the relatively maximal antichain and its bound are supplied explicitly. -/
theorem maximal_refinement_supremum {X W s : V} (hX : X ⊆ˢ B)
    (hW : IsBooleanAntichain hB W) (hWX : W ⊆ˢ booleanFamilyDownward hB X)
    (hmax : ∀ Z, IsBooleanAntichain hB Z → Z ⊆ˢ booleanFamilyDownward hB X →
      W ⊆ˢ Z → Z = W)
    (hs : IsBooleanSupremum hB W s) : IsBooleanSupremum hB X s := by
  classical
  refine ⟨hX, hs.2.1, ?_, ?_⟩
  · intro x hx
    apply Classical.byContradiction
    intro hn
    let d := booleanDifference meet neg x s
    have hdB : d ∈ˢ B := hB.difference_closed (hX x hx) hs.2.1
    have hdne : d ≠ zero := hn
    have hdx : BooleanLE zero meet neg d x := hB.difference_le (hX x hx) hs.2.1
    have hdns : BooleanLE zero meet neg d (neg s) :=
      hB.meet_le_right (hX x hx) (hB.neg_closed hs.2.1)
    have hdD : d ∈ˢ booleanFamilyDownward hB X :=
      mem_sep.mpr ⟨mem_booleanPositive.mpr ⟨hdB, hdne⟩, x, hx, hdx⟩
    have hdis : ∀ w, w ∈ˢ W → meet d w = zero := by
      intro w hw
      apply (hB.disjoint_iff_le_neg hdB (hW.subset w hw)).mpr
      exact hB.le_trans hdB (hB.neg_closed hs.2.1) (hB.neg_closed (hW.subset w hw))
        hdns (hB.neg_antitone (hW.subset w hw) hs.2.1 (hs.2.2.1 w hw))
    have hz := hmax (binUnion W (sing d))
      (hW.adjoin (mem_booleanPositive.mpr ⟨hdB, hdne⟩) hdis)
      (fun z hz => (mem_binUnion.mp hz).elim (hWX z)
        (fun h => (mem_sing.mp h).symm ▸ hdD))
      (fun w hw => mem_binUnion.mpr (Or.inl hw))
    have hdW : d ∈ˢ W := hz ▸ mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
    have hd0 := hB.le_meet hdB hs.2.1 (hB.neg_closed hs.2.1) (hs.2.2.1 d hdW) hdns
    rw [hB.meet_neg hs.2.1] at hd0
    exact hdne ((hB.le_zero_iff hdB).mp hd0)
  · intro z hz hu
    apply hs.2.2.2 z hz
    intro w hw
    obtain ⟨_, x, hx, hwx⟩ := mem_sep.mp (hWX w hw)
    exact hB.le_trans (hW.subset w hw) (hX x hx) hz hwx (hu x hx)

/-- **Source:** Jech, Chapter 7, reduction of arbitrary sums to antichain sums, Exercise 7.33, p.88.
**Statement:** Under AC, existence of suprema for every antichain implies completeness.
**Proof:** Choose a relatively maximal antichain below each family, apply the preceding supremum lemma, and use the established sums-only criterion.
**Formalization:** The maximal antichain is an actual internal set, selected by the proved Zorn theorem.
**Axiom note:** Internal AC supplies the relatively maximal antichain. -/
theorem boolean_complete_of_antichain_suprema (hAC : AxiomOfChoice V)
    (h : ∀ W, IsBooleanAntichain hB W → ∃ s, IsBooleanSupremum hB W s) :
    IsCompleteBooleanAlgebra hB := by
  apply exercise_7_26.mpr
  intro X hX
  obtain ⟨W, hW, _, hWX, hmax⟩ := booleanAntichain_maximal_extension hAC
    (booleanAntichain_empty hB) (empty_subset (booleanFamilyDownward hB X))
  obtain ⟨s, hs⟩ := h W hW
  exact ⟨s, maximal_refinement_supremum hX hW hWX hmax hs⟩

/-- **Source:** Jech, Chapter 7, Exercise 7.33, p.88.
**Statement:** A kappa-complete algebra satisfying the kappa-chain condition is complete under AC.
**Proof:** Cardinal comparability makes every antichain smaller than kappa, so bounded completeness gives its sum; the antichain-sum criterion finishes the proof.
**Formalization:** Uses the antichain convention explicitly and does not assume that arbitrary sums already exist.
**Axiom note:** AC supplies cardinal comparability and maximal antichains. -/
theorem exercise_7_33 (hAC : AxiomOfChoice V) {k : V}
    (hc : IsKappaCompleteBooleanAlgebra hB k) (hs : IsKappaSaturatedBooleanAlgebra hB k) :
    IsCompleteBooleanAlgebra hB := by
  apply boolean_complete_of_antichain_suprema hAC
  intro W hW
  exact (hc W hW.subset ((kappaChainCondition_iff_small_antichains hAC k).mp hs W hW)).1

/-- **Source:** Jech, Chapter 7, countable instance of Exercise 7.33, p.88.
**Statement:** A countably complete algebra with the countable chain condition is complete under AC.
**Proof:** Every antichain is at most countable and hence has a supremum; apply the general antichain-sum criterion.
**Formalization:** Uses direct internal countability, without converting it to a cardinal threshold.
**Axiom note:** AC is used only to choose a relatively maximal antichain for each original family. -/
theorem IsCountablyCompleteBooleanAlgebra.complete_of_ccc (hc : IsCountablyCompleteBooleanAlgebra hB)
    (hAC : AxiomOfChoice V) (hcc : HasCountableBooleanChainCondition hB) :
    IsCompleteBooleanAlgebra hB :=
  boolean_complete_of_antichain_suprema hAC (fun W hW => (hc W hW.subset (hcc W hW)).1)

end Jech.Chapter07
