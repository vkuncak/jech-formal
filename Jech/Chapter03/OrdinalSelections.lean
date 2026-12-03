import Jech.Chapter03.InitialOrdinals

/-!
# Canonical selections from ordinals

## Choosing the first witness

A surjection need not come with a preferred preimage of each value.
When its domain is an ordinal, however, there is a preferred preimage:
the **least** one. This simple observation will serve two purposes.
It turns an image of an ordinal into a set that injects back into that
ordinal, and it makes the selections used in cofinality arguments
explicit.

More generally, any nonempty collection of members of an ordinal has a
least member. We package that operation once. The operation returns zero
when the predicate has no least witness; every mathematical use below
supplies ordinalhood and existence, so the fallback is irrelevant.

<details class="proof" markdown="1">
<summary>Proof of the selection and section properties</summary>

Separate the witnesses inside the ordinal and use its well-order.
Two least witnesses must agree, since a strict comparison in either
direction would contradict the other one's leastness. For a value of
a function, apply this construction to its fibre. The resulting first
preimage maps back to the original value. Consequently different
values have different first preimages. Replacement collects these
uniquely determined pairs into an internal function graph.

</details>

The use of a uniquely determined least witness is distinct from choosing
arbitrary members of unrelated nonempty sets. These constructions do
not use the set-theoretic Axiom of Choice. As elsewhere in this
development, a class assignment is realized as a set on a specified
domain by the documented semantic Replacement bridge.
-/

namespace Jech.Chapter03

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 3, least-preimage arguments in Exercise 3.7
and the cofinality proofs, pp. 31–34.
**Definition:** Select the least member of an ordinal satisfying a predicate,
with zero as a totalization outside the successful cases.
**Rationale:** Ordinal order specifies a unique witness.
**Formalization:** The specification below proves existence and minimality;
this definition introduces no internal choice-function axiom. -/
noncomputable def ordinalLeast (a : V) (P : V → Prop) : V := by
  classical
  exact if h : ∃ m, m ∈ˢ a ∧ P m ∧ ∀ x, x ∈ˢ a → P x → x = m ∨ m ∈ˢ x
    then Classical.choose h else empty

/-- **Source:** Jech, Chapter 3, canonical choices from ordinal domains,
pp. 31–34. **Statement:** An inhabited predicate on an ordinal has the
selected least witness. **Proof:** The ordinal well-order supplies the
existential used in the successful branch of the definition.
**Formalization:** Leastness is stated as equality or internal membership. -/
theorem ordinalLeast_spec {a : V} (ha : IsOrdinal a) (P : V → Prop)
    (hne : ∃ x, x ∈ˢ a ∧ P x) :
    ordinalLeast a P ∈ˢ a ∧ P (ordinalLeast a P) ∧
      ∀ x, x ∈ˢ a → P x → x = ordinalLeast a P ∨ ordinalLeast a P ∈ˢ x := by
  classical
  have h := ha.wellOrder.least_of_predicate P hne
  unfold ordinalLeast
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- **Source:** Jech, Chapter 3, canonical selections used in cofinality,
pp. 31–33. **Statement:** The selected witness is at most any other witness.
**Proof:** Turn the least-witness comparison into ordinal inclusion.
**Formalization:** The comparison is usable without rewriting equal cases. -/
theorem ordinalLeast_subset {a x : V} (ha : IsOrdinal a) (P : V → Prop)
    (hx : x ∈ˢ a) (hP : P x) : ordinalLeast a P ⊆ˢ x := by
  rcases (ordinalLeast_spec ha P ⟨x, hx, hP⟩).2.2 x hx hP with h | h
  · rw [h]
    exact Subset.refl _
  · exact (ha.mem hx).subset_of_mem h

/-- **Source:** Jech, Chapter 3, Exercise 3.7 and Lemma 3.9(ii), pp. 32, 34.
**Definition:** The first preimage is the least domain position taking the
specified value. **Rationale:** An ordinal domain provides a canonical
section of a surjection. **Formalization:** The value and domain are explicit
internal sets; behaviour outside the range is deliberately unspecified. -/
noncomputable def firstPreimage (f a y : V) : V :=
  ordinalLeast a (fun x => value f x = y)

/-- **Source:** Jech, Chapter 3, Exercise 3.7, p. 34.
**Statement:** A range value has a least preimage in an ordinal domain.
**Proof:** A graph pair supplies a preimage, and ordinal least selection
finds the first one. **Formalization:** No surjectivity beyond the stated
range membership is required. -/
theorem firstPreimage_spec {f a y : V} (ha : IsOrdinal a)
    (hf : IsFunction f) (hd : dom f = a) (hy : y ∈ˢ ran f) :
    firstPreimage f a y ∈ˢ a ∧ value f (firstPreimage f a y) = y ∧
      ∀ x, x ∈ˢ a → value f x = y →
        x = firstPreimage f a y ∨ firstPreimage f a y ∈ˢ x := by
  obtain ⟨x, hxy⟩ := mem_ran.mp hy
  exact ordinalLeast_spec ha _
    ⟨x, hd ▸ mem_dom.mpr ⟨y, hxy⟩, value_eq_of_pair hf hxy⟩

/-- **Source:** Jech, Chapter 3, Exercise 3.7, p. 34.
**Definition:** The canonical section assigns to each codomain value its
first ordinal preimage. **Rationale:** This graph turns least-preimage
selection into an actual internal function.
**Formalization:** The intended surjection hypotheses enter the next theorem. -/
noncomputable def ordinalSection (f a B : V) : V :=
  graph B (firstPreimage f a)

/-- **Source:** Jech, Chapter 3, Exercise 3.7, p. 34.
**Statement:** The section of a surjection from an ordinal is an injection
back into that ordinal. **Proof:** Selected values lie in the domain; applying
the original function to equal selections recovers equal codomain values.
**Formalization:** Reuses Chapter 1's exact-domain, exact-range onto predicate. -/
theorem ordinalSection_isInjectionFrom {f a B : V} (ha : IsOrdinal a)
    (hf : IsFunctionOnto f a B) : IsInjectionFrom (ordinalSection f a B) B a := by
  have hs (y : V) (hy : y ∈ˢ B) :=
    firstPreimage_spec ha hf.1.1 hf.1.2.1 (hf.2.symm ▸ hy)
  apply graph_isInjectionFrom
  · exact fun y hy => (hs y hy).1
  · intro x y hx hy he
    exact (hs x hx).2.1.symm.trans ((congrArg (value f) he).trans (hs y hy).2.1)

/-- **Source:** Jech, Chapter 3, canonical sections and Exercise 3.7, p. 34.
**Statement:** Applying the surjection after its canonical section recovers
every codomain member. **Proof:** Evaluate the graph and use the least
preimage specification. **Formalization:** This is the section identity on
the actual carrier, without a claim about totalized values elsewhere. -/
theorem ordinalSection_rightInverse {f a B y : V} (ha : IsOrdinal a)
    (hf : IsFunctionOnto f a B) (hy : y ∈ˢ B) :
    value f (value (ordinalSection f a B) y) = y := by
  rw [ordinalSection, value_graph_on B (firstPreimage f a) hy]
  exact (firstPreimage_spec ha hf.1.1 hf.1.2.1 (hf.2.symm ▸ hy)).2.1

/-- **Source:** Jech, Chapter 3, Exercise 3.7, p. 34.
**Statement:** A surjective image of an ordinal injects into that ordinal.
**Proof:** Use the internal canonical section just constructed.
**Formalization:** The conclusion is an internal cardinal comparison and
does not assume a choice of arbitrary fibre representatives. -/
theorem cardinalLE_of_ordinal_surjection {f a B : V} (ha : IsOrdinal a)
    (hf : IsFunctionOnto f a B) : CardinalLE B a :=
  ⟨ordinalSection f a B, ordinalSection_isInjectionFrom ha hf⟩

/-!
## Increasing maps cannot shorten an ordinal

If $f:\alpha\to\beta$ is strictly increasing, then
$\xi\leq f(\xi)$ at every position. Therefore $\alpha\leq\beta$.
This is an order comparison, stronger than a mere comparison of
cardinalities. We will use it when an increasing enumeration is mapped
back to its first-occurrence positions in a longer sequence.

<details class="proof" markdown="1">
<summary>Proof</summary>

Induct along the domain ordinal. For each $\eta<\xi$, the induction
hypothesis gives $\eta\leq f(\eta)$ and strict increase gives
$f(\eta)<f(\xi)$. Hence $\eta<f(\xi)$. All predecessors of
$\xi$ lie in $f(\xi)$, which proves $\xi\leq f(\xi)$.
Since $f(\xi)<\beta$, every $\xi<\alpha$ belongs to $\beta$.

</details>
-/

/-- **Source:** Jech, Chapter 3, increasing subsequences in Lemma 3.7,
pp. 31–32; Chapter 2 ordinal comparison.
**Statement:** Every position of a strictly increasing ordinal map is at
most its image. **Proof:** Induction places every earlier position below
the current image. **Formalization:** Only the specified ordinal well-order
is used; global Regularity is unnecessary. -/
theorem ordinal_orderPreserving_extensive {f a b : V} (ha : IsOrdinal a)
    (hb : IsOrdinal b) (hf : OrderPreserving Mem Mem a b f)
    {x : V} (hx : x ∈ˢ a) : x ⊆ˢ value f x := by
  apply ha.wellOrder.induction (fun x => x ⊆ˢ value f x) _ hx
  intro x hx ih y hy
  have hya := ha.transitive x y hx hy
  have hfy := hb.mem (function_value_mem hf.1 hya)
  have hfx := hb.mem (function_value_mem hf.1 hx)
  have hless := hf.2 y hya x hx hy
  rcases ((ha.mem hya).subset_iff hfy).mp (ih y hya hy) with he | h
  · exact he ▸ hless
  · exact hfx.transitive (value f y) y hless h

/-- **Source:** Jech, Chapter 3, length comparison in Lemma 3.7, pp. 31–32.
**Statement:** A strictly increasing map of ordinals has domain no larger
than its target ordinal. **Proof:** Each position is at most its image,
which is below the target. **Formalization:** The map remains an internal
graph, and the conclusion is ordinal inclusion. -/
theorem ordinal_orderPreserving_bound {f a b : V} (ha : IsOrdinal a)
    (hb : IsOrdinal b) (hf : OrderPreserving Mem Mem a b f) : a ⊆ˢ b := by
  intro x hx
  have hfx := function_value_mem hf.1 hx
  rcases ((ha.mem hx).subset_iff (hb.mem hfx)).mp
      (ordinal_orderPreserving_extensive ha hb hf hx) with he | h
  · exact he ▸ hfx
  · exact hb.transitive (value f x) x hfx h

end Jech.Chapter03
