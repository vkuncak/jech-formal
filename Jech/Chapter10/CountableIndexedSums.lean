import Jech.Chapter10.IndexedSumTransport
import Jech.Chapter10.IndexedSeriesBridge

/-!
# Reading a countable indexed sum as a series

An at most countable index set can be injected into $\omega$.
Given one such injection, place the value of each index in its
assigned natural position and put zero at every unused position.
This defines an actual nonnegative sequence. Its series equals
the indexed sum on the original carrier.

Using an injection is convenient because it handles finite,
countably infinite and empty index sets uniformly. No arbitrary
member is needed to pad the sequence. Zero fills unused positions,
and the inverse of the supplied injection recovers the unique
index at each used position. Consequently this conversion needs
no additional Choice once the countability witness is given.

<details class="proof" markdown="1">
<summary>Proof of the countable enumeration identity</summary>

View the injection as a bijection onto its actual range. Its
inverse gives a valid source index at every range member, so
the zero-padded graph on $\omega$ has valid nonnegative values.
At the image of an original index, inverse evaluation recovers
that index and proves the exact value formula.

The bijection reindexing theorem identifies the original indexed
sum with the sum on the range. All values outside the range are
zero, so expanding the index set to $\omega$ preserves that sum.
Finally the proved equality between an omega-indexed sum and the
earlier series identifies the resulting value with its series.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, countable enumeration in Lemma 10.6, p.129.
**Definition:** An injection into omega turns the indexed values into a sequence, with zero at unused positions.
**Rationale:** This handles finite and empty support without choosing padding members.
**Formalization:** The sequence is an actual graph using the internal inverse relation of the supplied injection. -/
noncomputable def ennCountableSequence (f p : V) : V := by
  classical
  exact graph omega (fun n => if n ∈ˢ ran p then value f (value (inverse p) n) else realZero)

/-- **Source:** Jech, Chapter 10, validity of the enumerated positive-value sequence, p.129.
**Statement:** The sequence formed from a countable-index injection has extended nonnegative values.
**Proof:** The inverse graph maps occupied positions to source indices; unused positions have value zero.
**Formalization:** The injection need not cover all of omega. -/
theorem ennCountableSequence_function {f p I : V} (hp : IsInjectionFrom p I omega)
    (hv : ∀ i, i ∈ˢ I → value f i ∈ˢ (ennrealSet : V)) :
    IsFunctionFrom (ennCountableSequence f p) omega ennrealSet := by
  classical
  have hpr : IsBijectionFrom p I (ran p) :=
    ⟨⟨hp.1.1, hp.1.2.1, Subset.refl _⟩, hp.2, rfl⟩
  have hi := inverse_isBijectionFrom hpr
  unfold ennCountableSequence
  apply graph_isFunctionFrom
  intro n _
  by_cases hn : n ∈ˢ ran p
  · rw [ite_eq_left hn]
    exact hv _ (function_value_mem hi.1 hn)
  · rw [ite_eq_right hn]
    exact realZero_mem_ennrealSet

/-- **Source:** Jech, Chapter 10, correspondence of enumerated values in Lemma 10.6, p.129.
**Statement:** At an original index's assigned position, the enumerated sequence has exactly its original value.
**Proof:** That position belongs to the injection's range and inverse evaluation recovers the index.
**Formalization:** Identifies values of actual graphs on their declared domains. -/
theorem ennCountableSequence_at_image {f p I i : V} (hp : IsInjectionFrom p I omega)
    (hi : i ∈ˢ I) : value (ennCountableSequence f p) (value p i) = value f i := by
  classical
  have hdom : i ∈ˢ dom p := hp.1.2.1.symm ▸ hi
  have hr := value_mem_ran hp.1.1 hdom
  have he := value_inverse_of_pair hp.2 (pair_value_mem hp.1.1 hdom)
  unfold ennCountableSequence
  rw [value_graph_on _ _ (function_value_mem hp.1 hi), ite_eq_left hr, he]

/-- **Source:** Jech, Chapter 10, zero padding of the countable sequence, p.129.
**Statement:** Every unused natural position of the enumerated sequence has value zero.
**Proof:** Evaluate the off-range branch of the defining graph.
**Formalization:** No value of the inverse graph is used at an unoccupied position. -/
theorem ennCountableSequence_off_range {f p n : V} (hn : n ∈ˢ (omega : V))
    (hr : ¬ n ∈ˢ ran p) : value (ennCountableSequence f p) n = (realZero : V) := by
  classical
  unfold ennCountableSequence
  rw [value_graph_on _ _ hn, ite_eq_right hr]

/-- **Source:** Jech, Chapter 10, countable reduction of (10.10) in Lemma 10.6, p.129.
**Statement:** The arbitrary sum on a countable index carrier equals the series of its actual zero-padded enumeration.
**Proof:** Reindex along the bijection onto the injection's range, add zero positions, and use the omega-series identity.
**Formalization:** Covers finite, infinite countable and empty carriers with the same graph construction.
**Axiom note:** A single countability witness suffices; no additional Choice is required. -/
theorem ennIndexedSum_eq_countableSequence {f p I : V} (hp : IsInjectionFrom p I omega)
    (hv : ∀ i, i ∈ˢ I → value f i ∈ˢ (ennrealSet : V)) :
    ennIndexedSum f I = ennSum (ennCountableSequence f p) := by
  have hpr : IsBijectionFrom p I (ran p) :=
    ⟨⟨hp.1.1, hp.1.2.1, Subset.refl _⟩, hp.2, rfl⟩
  have hq := ennCountableSequence_function hp hv
  have hbij := ennIndexedSum_bijection hpr hv
    (fun j hj => function_value_mem hq (hp.1.2.2 j hj))
    (fun i hi => ennCountableSequence_at_image hp hi)
  have hrestrict := ennIndexedSum_restrict_of_zero hp.1.2.2
    (fun n hn => function_value_mem hq hn)
    (fun n hn hr => ennCountableSequence_off_range hn hr)
  exact hbij.trans (hrestrict.symm.trans (ennIndexedSum_eq_series hq))

end Jech.Chapter10
