import Jech.Chapter05.CountableChoiceConsequences
import Jech.Chapter03.Cofinality
import Jech.Chapter04.Continuum

/-!
# Two consequences for the real line and the first uncountable ordinal

## The real line is not a countable union of countable sets

Assuming CC, the countable-union theorem immediately prevents the
real line from being a countable union of countable sets. Such a
description would make the whole line at most countable, contradicting
the diagonal argument established in Chapter 4. No well-order of
the reals is required for this conclusion.

## Countable Choice makes the first uncountable cardinal regular

Let $\omega_1$ be the first uncountable ordinal, equivalently the
Hartogs ordinal of $\omega$. Every ordinal below $\omega_1$ is
at most countable. Suppose a shorter cofinal sequence reached
$\omega_1$. Its domain would be an ordinal below $\omega_1$,
so its range would form an at most countable family of at most
countable ordinals. Their union would then be at most countable
by CC. Cofinality says that this union is $\omega_1$, a contradiction.

Thus **$\aleph_1$ is regular under CC**. For arbitrary successor
cardinals we used full Choice to select many injections. Here every
relevant family is at most countable, so CC suffices.

<details class="proof" markdown="1">
<summary>Proof of the two consequences</summary>

For the real line, apply countable-union closure to the proposed
family and substitute the assertion that its union is the real
carrier. The resulting countability contradicts Chapter 4.

For regularity, use the regular-or-singular dichotomy for infinite
cardinals. In the singular case, take an actual increasing cofinal
sequence of length $\operatorname{cf}(\omega_1)<\omega_1$.
Hartogs's membership characterization supplies an injection of its
domain into $\omega$, and an injection of each value into
$\omega$. Its range is at most countable because it is an image
of its domain. Apply CC's union theorem. The range union is exactly
$\omega_1$, giving an injection $\omega_1\to\omega$ forbidden
by the defining Hartogs property.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, CC consequences for the real line, p. 50.
**Statement:** Under CC no at most countable family of at most countable
sets has union equal to the real carrier.
**Proof:** Union closure would contradict the proved uncountability of R.
**Formalization:** No well-orderability of the reals is assumed. -/
theorem countableChoice_reals_not_countable_union (hCC : CountableChoice V) {S : V}
    (hS : AtMostCountable S) (hm : ∀ A, A ∈ˢ S → AtMostCountable A) :
    sUnion S ≠ (realSet : V) := by
  intro he
  have hc := countableChoice_union hCC hS hm
  rw [he] at hc
  exact (uncountable_iff_not_atMostCountable.mp real_uncountable) hc

/-- **Source:** Jech, Chapter 5, regularity of aleph-one from CC, p. 50.
**Statement:** Under CC the cardinal successor of omega is regular.
**Proof:** A shorter cofinal sequence would express it as an at most
countable union of at most countable ordinals, contradicting Hartogs.
**Formalization:** Uses actual cofinal graphs and the exact Hartogs carrier.
**Axiom note:** CC is sufficient; the proof does not invoke full AC. -/
theorem countableChoice_omega_one_regular (hCC : CountableChoice V) :
    IsRegularCardinal (cardinalSuccessor (omega : V)) := by
  let k := cardinalSuccessor (omega : V)
  have hk : IsCardinal k := cardinalSuccessor_isCardinal omega
  have hω : (omega : V) ⊆ˢ k := hk.1.subset_of_mem (cardinalSuccessor_gt ordinal_omega)
  rcases infinite_cardinal_regular_or_singular hk hω with hr | hs
  · exact hr
  · have hl := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.1).mpr hω)
    have hn : k ≠ empty := ne_empty_of_mem (hω _ empty_mem_omega)
    obtain ⟨F, hF⟩ := (cofinality_spec hl hn).1
    have hc : AtMostCountable (cofinality k) :=
      atMostCountable_iff_cardinalLE_omega.mpr (mem_hartogs_iff.mp hs.2.2).2
    have hR : AtMostCountable (ran F) := by
      apply atMostCountable_of_cover hc (value F)
      · intro i hi
        exact value_mem_ran hF.1.1.1 (hF.1.1.2.1.symm ▸ hi)
      · intro a ha
        obtain ⟨i, hi⟩ := mem_ran.mp ha
        exact ⟨i, hF.1.1.2.1 ▸ mem_dom.mpr ⟨a, hi⟩, value_eq_of_pair hF.1.1.1 hi⟩
    have hm : ∀ a, a ∈ˢ ran F → AtMostCountable a := by
      intro a ha
      exact atMostCountable_iff_cardinalLE_omega.mpr
        (mem_hartogs_iff.mp (hF.1.1.2.2 a ha)).2
    have hu := countableChoice_union hCC hR hm
    change AtMostCountable (sequenceSup F) at hu
    rw [hF.1.2] at hu
    exact (hartogs_not_cardinalLE (omega : V) hu.cardinalLE).elim

/-- **Source:** Jech, Chapter 5, exact aleph notation for the CC regularity
consequence, p. 50. **Statement:** Aleph-one is regular under CC.
**Proof:** Unfold the zero and successor equations of the aleph sequence.
**Formalization:** Separates ordinal index one from the cardinal successor. -/
theorem countableChoice_aleph_one_regular (hCC : CountableChoice V) :
    IsRegularCardinal (aleph (vsucc (empty : V))) := by
  rw [aleph_succ ordinal_empty, aleph_zero]
  exact countableChoice_omega_one_regular hCC

end Jech.Chapter05
