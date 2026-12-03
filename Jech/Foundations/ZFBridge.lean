import Jech.Foundations.ReplacementBridge

/-!
## From interface fields to mathematical statements

The following statements expose the elementary axioms as propositions
about the chosen membership relation. Extensionality turns agreement of
members into equality. Pairing, Union, and Power Set each assert the
existence of a set with a specified membership condition. Regularity
asserts a member of a nonempty set that shares no element with that set.

The proofs here are short because these laws are already supplied by
the foundational interface. Their role is to state the textbook forms
explicitly, so that later uses can be traced to recognizable principles.
A short bridge proof should not be confused with a derivation of the
axiom from logic alone: the interface is its hypothesis.

There is one deliberate qualification. Jech obtains the empty set by
Separation from an existing set. The pinned ConLeche implementation
instead obtains it using Regularity inside an inhabited transitive
universe. We retain that exact implementation and give its bridge a
name that records the stronger origin. The existence of at least one
set then follows by taking the supplied empty set as a witness.

<details class="proof" markdown="1">
<summary>Proof of the empty-set bootstrap</summary>

Here is the short bootstrap argument. Let $U$ be an inhabited transitive
universe. Regularity gives a member $e\in U$ with no common member
with $U$. If $z\in e$, transitivity of $U$ would put $z$ in $U$,
contradicting that minimality. Thus $e$ has no members. The extra universe
assumption supplies an inhabited transitive set in which this argument
can take place.

</details>

-/

universe u
namespace Jech.Foundations
open ConLeche ConLeche.SetTheory
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech p.3 item 1.1 and p.6, Extensionality.
**Statement:** Sets with the same members are equal.
**Proof idea:** Apply the primitive extensionality field.
**Formalization:** This is the exact native membership relation. -/
theorem extensionality {A B : V} (h : ∀ x, x ∈ˢ A ↔ x ∈ˢ B) : A = B :=
  SetTheory.ext h

/-- **Source:** Jech p.3 item 1.2 and pp.6–7, Pairing.
**Statement:** Any two sets have an unordered pair containing exactly them.
**Proof idea:** Exhibit the primitive pairing operation.
**Formalization:** The statement exposes existence rather than a selected operator. -/
theorem pairing (a b : V) : ∃ c : V, ∀ x, x ∈ˢ c ↔ x = a ∨ x = b :=
  ⟨upair a b, fun _ => mem_upair⟩

/-- **Source:** Jech p.3 item 1.4 and p.9 equation (1.5).
**Statement:** Every set has a union with exactly the members of its member sets.
**Proof idea:** Exhibit the primitive union operation.
**Formalization:** No universe bound or Replacement shortcut is used. -/
theorem union_axiom (A : V) : ∃ U : V, ∀ x, x ∈ˢ U ↔ ∃ a, a ∈ˢ A ∧ x ∈ˢ a :=
  ⟨sUnion A, fun _ => mem_sUnion⟩

/-- **Source:** Jech p.3 item 1.5 and p.9, Power Set.
**Statement:** Every set has a set containing exactly its subsets.
**Proof idea:** Exhibit the primitive power operation.
**Formalization:** Inclusion is non-strict, as in the textbook. -/
theorem power_set_axiom (A : V) : ∃ P : V, ∀ x, x ∈ˢ P ↔ x ⊆ˢ A :=
  ⟨power A, fun _ => mem_power⟩

/-- **Source:** Jech p.3 item 1.8, Regularity.
**Statement:** Every inhabited set has a member sharing no element with that set.
**Proof idea:** Read the minimal-member assertion directly from the Regularity field.
**Formalization:** Only the axiom is recorded here; Chapter 6's induction and rank development is outside Chapter 1. -/
theorem regularity_jech (A : V) (hA : ∃ a, a ∈ˢ A) :
    ∃ a, a ∈ˢ A ∧ ∀ x, x ∈ˢ a → ¬ x ∈ˢ A := by
  obtain ⟨a, ha, hmin⟩ := regularity A hA
  exact ⟨a, ha, fun x hx hXA => hmin ⟨x, hx, hXA⟩⟩

/-- **Source:** Jech p.8, empty-set existence; foundational adaptation.
**Statement:** An empty set exists in the ConLeche universe.
**Proof idea:** Reuse upstream's minimal member of an inhabited transitive universe.
**Formalization:** The name deliberately records this stronger bootstrap. In Jech, one obtains empty by Separation from any existing set.
**Axiom note:** This proof really uses `univChain`, transitivity and Regularity; the dependency is not claimed to disappear behind this alias. -/
theorem empty_exists_from_universe_chain : ∃ e : V, ∀ z, ¬ z ∈ˢ e :=
  empty_exists

/-- **Source:** Jech p.8, equation (1.4).
**Statement:** At least one set exists.
**Proof idea:** The constructed empty set is a witness.
**Formalization:** Lean types need not be inhabited automatically; this theorem supplies an actual set witness from the chosen foundation. -/
theorem set_exists : ∃ x : V, x = x := ⟨empty, rfl⟩

end Jech.Foundations
