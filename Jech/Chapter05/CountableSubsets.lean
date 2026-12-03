import Jech.Chapter05.CountableChoiceConsequences
import Jech.Chapter03.Dedekind

/-!
# Countable subsets of infinite sets

## Exercise 5.6: making finite witnesses simultaneous

**Statement.** Assuming the Countable Axiom of Choice, every infinite
set has a countably infinite subset.

In Chapter 3 we proved, without Choice, that an infinite set contains
a subset of every finite size. We did not thereby choose one such
subset for every size. CC supplies exactly this missing passage.
It is convenient to select **ordered** finite lists of distinct
members, because their positions already tell us how to enumerate
all the selected values.

<details class="proof" markdown="1">
<summary>Solution to Exercise 5.6</summary>

For each $n\in\omega$, let $A_n$ be the set of injections from
$n$ into the given infinite set $A$. Finite-size existence makes
each $A_n$ nonempty. They are all contained in the actual set of
finite sequences in $A$, so bounded CC selects an injection $s_n$
for every $n$.

The selected graphs $s_n$ are distinct: equal graphs have equal
domains, and their domains are exactly their indices. Thus their
collection is countably infinite. Let $B$ consist of all entries
in these graphs. The double indexing by graph number and position
makes $B$ at most countable, by the enumeration theorem already
proved in Chapter 3. It is a subset of $A$.

The set $B$ cannot be finite. If it had $m$ members, the selected
injection $s_{m+1}$ would inject $m+1$ into an $m$-element set.
The finite cardinal comparison theorem rules that out. Hence $B$
is infinite and at most countable, which is exactly countable
infinitude. This also shows that, under CC, the distinction between
infinite and Dedekind infinite sets disappears.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, Exercise 5.6, p. 60.
**Statement:** Under CC every infinite set contains a countably infinite subset.
**Proof:** Select an injection of every finite length, collect their entries,
and use the impossibility of arbitrarily long injections into a finite set.
**Formalization:** Reuses actual finite-sequence graphs and the double
enumeration theorem from Chapter 3.
**Axiom note:** CC selects the finite injections; no full AC is invoked. -/
theorem countableChoice_countable_subset (hCC : CountableChoice V) {A : V}
    (hA : InfiniteSet A) : ∃ B, B ⊆ˢ A ∧ CountableSet B := by
  obtain ⟨F, hF, hsel⟩ := hCC.select (finiteSequences A)
    (fun n s => IsInjectionFrom s n A) (by
      intro n hn
      obtain ⟨X, hXA, s, hs⟩ := InfiniteSet.subset_of_size hA hn
      have hsA : IsFunctionFrom s n A := ⟨hs.1.1, hs.1.2.1,
        Subset.trans hs.1.2.2 hXA⟩
      exact ⟨s, mem_finiteSequences.mpr ⟨n, hn, hsA⟩, hsA, hs.2.1⟩)
  have hFinj : IsInjectionFrom F omega (finiteSequences A) := by
    refine ⟨hF, ?_⟩
    intro n m s hns hms
    have hn : n ∈ˢ (omega : V) := hF.2.1 ▸ mem_dom.mpr ⟨s, hns⟩
    have hm : m ∈ˢ (omega : V) := hF.2.1 ▸ mem_dom.mpr ⟨s, hms⟩
    have he := (value_eq_of_pair hF.1 hns).trans (value_eq_of_pair hF.1 hms).symm
    exact (hsel n hn).1.2.1.symm.trans ((congrArg dom he).trans (hsel m hm).1.2.1)
  have hC : CountableSet (ran F) :=
    (show EquinumerousSets (omega : V) (ran F) from ⟨F, hFinj.toRange⟩).symm
  let B := sequenceValues (ran F)
  have hBA : B ⊆ˢ A := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_sequenceValues.mp hx
    obtain ⟨n, hn, hsn⟩ := mem_finiteSequences.mp (hF.2.2 s hs)
    exact hsn.2.2 x hxs
  have hBc : AtMostCountable B := atMostCountable_sequenceValues hC hF.2.2
  have hBi : InfiniteSet B := by
    intro hBf
    obtain ⟨m, hm, g, hg⟩ := hBf
    let n := vsucc m
    have hn : n ∈ˢ (omega : V) := vsucc_mem_omega hm
    have hs := hsel n hn
    have hsB : IsInjectionFrom (value F n) n B := by
      refine ⟨⟨hs.1.1, hs.1.2.1, ?_⟩, hs.2⟩
      intro x hx
      exact mem_sequenceValues.mpr
        ⟨value F n, value_mem_ran hF.1 (hF.2.1.symm ▸ hn), hx⟩
    have hBm : EquinumerousSets B m :=
      (show EquinumerousSets m B from ⟨g, hg⟩).symm
    have hnm : n ⊆ˢ m :=
      (cardinalLE_iff_subset_of_cardinals (natural_isCardinal hn) (natural_isCardinal hm)).mp
        ((show CardinalLE n B from ⟨value F n, hsB⟩).trans hBm.cardinalLE)
    exact (ordinal_natural hm).not_mem_self (hnm m (mem_vsucc.mpr (Or.inr rfl)))
  exact ⟨B, hBA, countable_iff_atMostCountable_and_infinite.mpr ⟨hBc, hBi⟩⟩

/-- **Source:** Jech, Chapter 5, consequence of Exercise 5.6, p. 60.
**Statement:** Under CC every infinite set is Dedekind infinite.
**Proof:** Apply the proved equivalence between a countable subset and
Dedekind infinitude.
**Formalization:** The countable subset is the actual internal witness above. -/
theorem countableChoice_dedekindInfinite (hCC : CountableChoice V) {A : V}
    (hA : InfiniteSet A) : DedekindInfinite A :=
  dedekindInfinite_iff_countable_subset.mpr (countableChoice_countable_subset hCC hA)

end Jech.Chapter05
