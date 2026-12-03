import Jech.Chapter05.ChoicePrinciple
import Jech.Chapter03.Countability
import Jech.Chapter03.OrdinalSelections

/-!
# What countable Choice supplies

## Families and sequences express the same principle

The **Countable Axiom of Choice**, or **CC**, says that every countable
family of nonempty sets admits a choice function. An equivalent form
starts with a sequence $(A_n)_{n\in\omega}$ of nonempty sets and asks
for a sequence $(a_n)$ with $a_n\in A_n$. Chapter 4 used this second
form, with both sequences represented by actual set functions.

There is a small distinction between a family and an enumeration of
it. A sequence can repeat a set; a choice function on the family must
give that set one value. We resolve this by using its **first** position
in the sequence. The natural-number order makes this position uniquely
specified, so this passage consumes no further Choice.

Finite families already have choice functions. Thus including finite
families in the formulation, as we do below, does not strengthen CC.
The empty family is included as well.

<details class="proof" markdown="1">
<summary>Proof of the family–sequence equivalence</summary>

Enumerate a nonempty at most countable family by a surjection from
$\omega$. Apply sequence CC, then assign to each family member the
selected value at its least preimage. Conversely, the range of an
$\omega$-sequence is at most countable: least preimages inject it
into $\omega$. Choose on this range and compose with the original
sequence. Repeated input sets then receive the same selected value.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, Countable Axiom of Choice, p. 50.
**Statement:** Sequence CC supplies a choice function on every at most
countable family of nonempty sets.
**Proof:** Enumerate the family, apply CC, and use least preimages to remove
repetitions; the empty family has its finite choice function.
**Formalization:** Every enumeration and selector is an internal graph.
**Axiom note:** Only the displayed CC premise makes simultaneous selections. -/
theorem CountableChoice.choice_function (hCC : CountableChoice V) {S : V}
    (hS : AtMostCountable S) (hne : ¬ (empty : V) ∈ˢ S) :
    ∃ f, IsChoiceFunction f S := by
  classical
  by_cases he : S = empty
  · exact choice_function_finite (he.symm ▸ empty_finiteSet) hne
  obtain ⟨F, hF⟩ := projectsOnto_of_cardinalLE hS.cardinalLE
    (nonempty_iff_ne_empty.mpr he)
  obtain ⟨g, _, _, hg⟩ := hCC F hF.1.1 hF.1.2.1 (fun n hn =>
    empty_not_mem_iff_members_nonempty.mp hne _ (function_value_mem hF.1 hn))
  let f := graph S (fun X => value g (firstPreimage F omega X))
  refine ⟨f, graph_isFunction _ _, dom_graph _ _, ?_⟩
  intro X hX
  have hs := firstPreimage_spec ordinal_omega hF.1.1 hF.1.2.1 (hF.2.symm ▸ hX)
  rw [show value f X = value g (firstPreimage F omega X) from value_graph_on _ _ hX]
  have hv := hg _ hs.1
  rw [hs.2.1] at hv
  exact hv

/-- **Source:** Jech, Chapter 5, equivalence of the countable-family and
sequence forms of CC, p. 50.
**Statement:** The set-coded sequence principle is equivalent to choice
functions on all at most countable families of nonempty sets.
**Proof:** In the reverse direction choose on the range and compose.
**Formalization:** Covers finite families and repeated sequence values. -/
theorem countableChoice_iff_family_choice : CountableChoice V ↔
    ∀ S : V, AtMostCountable S → ¬ (empty : V) ∈ˢ S →
      ∃ f, IsChoiceFunction f S := by
  constructor
  · exact fun hCC _ hS hne => CountableChoice.choice_function hCC hS hne
  · intro h F hF hd hne
    have hr : AtMostCountable (ran F) := by
      apply atMostCountable_of_cover (Or.inr (EquinumerousSets.refl (omega : V))) (value F)
      · intro n hn
        exact value_mem_ran hF (hd.symm ▸ hn)
      · intro X hX
        obtain ⟨n, hn⟩ := mem_ran.mp hX
        exact ⟨n, hd ▸ mem_dom.mpr ⟨X, hn⟩, value_eq_of_pair hF hn⟩
    have hempty : ¬ (empty : V) ∈ˢ ran F := by
      intro he
      obtain ⟨n, hn⟩ := mem_ran.mp he
      obtain ⟨x, hx⟩ := hne n (hd ▸ mem_dom.mpr ⟨empty, hn⟩)
      rw [value_eq_of_pair hF hn] at hx
      exact not_mem_empty x hx
    obtain ⟨c, hc⟩ := h (ran F) hr hempty
    refine ⟨graph omega (fun n => value c (value F n)), graph_isFunction _ _, dom_graph _ _, ?_⟩
    intro n hn
    rw [value_graph_on _ _ hn]
    exact hc.2.2 _ (value_mem_ran hF (hd.symm ▸ hn))

/-!
## A countable union needs a countable set of enumerations

Suppose $A_0,A_1,\ldots$ are at most countable. Each $A_n$ has
an injection into $\omega$, but these separate existence statements
do not yet provide a sequence of injections. CC supplies that sequence.
For $x$ in the union, let $n(x)$ be the first index with $x\in A_{n(x)}$.
If $e_n$ is the chosen injection on $A_n$, then

$$x\longmapsto\bigl(n(x),e_{n(x)}(x)\bigr)$$

injects the union into $\omega\times\omega$. Chapter 3 already
constructed a bijection between this square and $\omega$.

Consequently, **a countable union of at most countable sets is at most
countable under CC**. If the family is nonempty and every member is
countably infinite, its union is countably infinite. This is the precise
form of the assertion associated with equation (5.3); it also explains
the empty and finite cases without assigning artificial values to
enumerations with shorter domains.

<details class="proof" markdown="1">
<summary>Proof of the countable-union theorem</summary>

Write $U=\bigcup_n A_n$. Every possible injection $A_n\to\omega$
is a subset of $U\times\omega$, so all candidate graphs lie in the
single set $\mathcal P(U\times\omega)$. Bounded relational CC
selects one graph for each natural index. First membership indices
exist because $x\in U$, and have least values because $\omega$
is well ordered. If two displayed pairs agree, their first coordinates
identify the same chosen injection. Its injectivity then identifies
the original elements.

For a family rather than a sequence, enumerate the nonempty family by
$\omega$ and apply the result to that sequence. If a family member
is countably infinite, it injects $\omega$ into the union, giving
the reverse cardinal inequality and hence an exact bijection.

</details>
-/

/-- **Source:** Jech, Chapter 5, equation (5.3), p. 49, and CC consequences,
p. 50. **Statement:** Under CC an omega-indexed union of at most countable
sets is at most countable.
**Proof:** Choose injections on a common bounded graph carrier and pair
the first containing index with the selected injection value.
**Formalization:** Does not assume a simultaneous enumeration in the premise.
**Axiom note:** CC is used once, to select the injection graphs. -/
theorem countableChoice_union_sequence (hCC : CountableChoice V) {F : V}
    (hF : IsFunction F) (hd : dom F = omega)
    (hm : ∀ n, n ∈ˢ (omega : V) → AtMostCountable (value F n)) :
    AtMostCountable (sUnion (ran F)) := by
  let U := sUnion (ran F)
  have hsub : ∀ n, n ∈ˢ (omega : V) → value F n ⊆ˢ U := by
    intro n hn x hx
    exact mem_sUnion.mpr ⟨value F n, value_mem_ran hF (hd.symm ▸ hn), hx⟩
  obtain ⟨E, _, hE⟩ := hCC.select (power (prod U omega))
    (fun n e => IsInjectionFrom e (value F n) omega) (by
      intro n hn
      obtain ⟨e, he⟩ := (hm n hn).cardinalLE
      refine ⟨e, mem_power.mpr ?_, he⟩
      intro p hp
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp (function_subset_prod he.1 p hp)
      exact kpair_mem_prod.mpr ⟨hsub n hn x hx, hy⟩)
  let N := fun x => ordinalLeast omega (fun n => x ∈ˢ value F n)
  have hN : ∀ x, x ∈ˢ U → N x ∈ˢ (omega : V) ∧ x ∈ˢ value F (N x) := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    obtain ⟨n, hn⟩ := mem_ran.mp hA
    have hs := ordinalLeast_spec ordinal_omega (fun n => x ∈ˢ value F n)
      ⟨n, hd ▸ mem_dom.mpr ⟨A, hn⟩, (value_eq_of_pair hF hn).symm ▸ hxA⟩
    exact ⟨hs.1, hs.2.1⟩
  have hi : CardinalLE U (prod (omega : V) omega) := by
    refine ⟨graph U (fun x => kpair (N x) (value (value E (N x)) x)),
      graph_isInjectionFrom ?_ ?_⟩
    · intro x hx
      exact kpair_mem_prod.mpr ⟨(hN x hx).1,
        function_value_mem (hE _ (hN x hx).1).1 (hN x hx).2⟩
    · intro x y hx hy he
      have hp := kpair_inj he
      have hxN := (hN x hx).2
      have heval := hp.2
      rw [hp.1] at hxN heval
      exact (hE _ (hN y hy).1).value_injective hxN (hN y hy).2 heval
  exact atMostCountable_iff_cardinalLE_omega.mpr
    (hi.trans omega_square_equinumerous.cardinalLE)

/-- **Source:** Jech, Chapter 5, countable-union consequence of CC, p. 50.
**Statement:** An at most countable family of at most countable sets has
at most countable union under CC.
**Proof:** Enumerate a nonempty family and apply the sequence theorem;
the empty family is covered by finite union closure.
**Formalization:** Both outer and inner finite cases are explicit. -/
theorem countableChoice_union (hCC : CountableChoice V) {S : V}
    (hS : AtMostCountable S) (hm : ∀ A, A ∈ˢ S → AtMostCountable A) :
    AtMostCountable (sUnion S) := by
  classical
  by_cases he : S = empty
  · exact atMostCountable_finite_sUnion (he.symm ▸ empty_finiteSet) hm
  obtain ⟨F, hF⟩ := projectsOnto_of_cardinalLE hS.cardinalLE
    (nonempty_iff_ne_empty.mpr he)
  have hu := countableChoice_union_sequence hCC hF.1.1 hF.1.2.1
    (fun n hn => hm _ (function_value_mem hF.1 hn))
  exact hF.2 ▸ hu

/-- **Source:** Jech, Chapter 5, equation (5.3), p. 49.
**Statement:** Under CC the union of a nonempty at most countable family
of countably infinite sets is countably infinite.
**Proof:** The upper bound is the union theorem; one member gives the
reverse injection. Apply Cantor–Bernstein.
**Formalization:** The nonempty premise is necessary for exact countability. -/
theorem countableChoice_countable_union (hCC : CountableChoice V) {S : V}
    (hS : AtMostCountable S) (hne : ∃ A, A ∈ˢ S)
    (hm : ∀ A, A ∈ˢ S → CountableSet A) : CountableSet (sUnion S) := by
  have hu := countableChoice_union hCC hS (fun A hA => Or.inr (hm A hA))
  obtain ⟨A, hA⟩ := hne
  exact cantor_bernstein hu.cardinalLE ((hm A hA).symm.cardinalLE.trans
    (cardinalLE_of_subset (fun x hx => mem_sUnion.mpr ⟨A, hA, hx⟩)))

end Jech.Chapter05
