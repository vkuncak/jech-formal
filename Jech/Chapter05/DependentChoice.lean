import Jech.Chapter05.ChoicePrinciple
import Jech.Chapter03.Dedekind
import Jech.Chapter02.WellFounded

/-!
# Dependent choices and infinite descent

## A next step that depends on the preceding step

Countable Choice handles an already specified sequence of nonempty
sets. **Dependent Choice**, abbreviated **DC**, permits the set of
possible next values to depend on the current value.

Let $E$ be a relation on a nonempty set $A$. Suppose every $a\in A$
has some $b\in A$ with $bEa$. DC asserts that there is a sequence
in $A$ satisfying

$$a_{n+1}Ea_n\qquad(n\in\omega). \tag{5.4}$$

The direction of $E$ is the source's convention: the next value is
related to the preceding one. The relation need not be transitive,
irreflexive, or an order. Only the existence of an available next step
at every point is required. The sequence itself is a set function
with domain exactly $\omega$.

AC implies DC. Choose one allowed next point at every point of $A$,
obtaining a function $g:A\to A$, and iterate it from any one initial
member. Later we will prove that DC in turn implies Countable Choice.
The claims that these principles need not be equivalent over ZF concern
models of set theory; they are explanatory boundaries here, rather
than new local independence proofs.

<details class="proof" markdown="1">
<summary>Proof that AC supplies dependent choices</summary>

For each $a\in A$, the allowed-predecessor set
$\{b\in A:bEa\}$ is nonempty. The bounded relational-selection
form of AC supplies an internal map $g$ choosing from these sets.
Choose one starting point $a_0\in A$ and form the already verified
internal iteration $a_{n+1}=g(a_n)$. Natural induction keeps all
values in $A$, and the selection property gives $a_{n+1}Ea_n$.
No new selector is used at each recursion step: all simultaneous
selections have already occurred in the one invocation of AC.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, Principle of Dependent Choices and
equation (5.4), p. 50.
**Definition:** An actual serial relation on a nonempty set has an
internal omega-sequence of successive related values.
**Rationale:** Each permitted next choice may depend on the current value.
**Formalization:** Relation, carrier, and sequence are internal sets;
this proposition is not installed as an axiom or instance. -/
def DependentChoice (V : Type u) [SetTheory V] : Prop :=
  ∀ A E : V, IsRelationOn E A → (∃ a, a ∈ˢ A) →
    (∀ a, a ∈ˢ A → ∃ b, b ∈ˢ A ∧ RelationHolds E b a) →
    ∃ f, IsFunctionFrom f omega A ∧
      ∀ n, n ∈ˢ (omega : V) → RelationHolds E (value f (vsucc n)) (value f n)

/-- **Source:** Jech, Chapter 5, DC, p. 50.
**Statement:** DC applies to the predicate view of any bounded serial relation.
**Proof:** Encode that predicate as an internal relation graph, apply DC,
and unpack the exact pair-membership characterization.
**Formalization:** This is a proved bridge to the set-coded principle. -/
theorem DependentChoice.for_relation (hDC : DependentChoice V)
    (r : V → V → Prop) (A : V) (hne : ∃ a, a ∈ˢ A)
    (hstep : ∀ a, a ∈ˢ A → ∃ b, b ∈ˢ A ∧ r b a) :
    ∃ f, IsFunctionFrom f omega A ∧
      ∀ n, n ∈ˢ (omega : V) → r (value f (vsucc n)) (value f n) := by
  obtain ⟨f, hf, hrel⟩ := hDC A (relationGraph r A) (relationGraph_isRelationOn r A)
    hne (fun a ha => by
      obtain ⟨b, hb, hba⟩ := hstep a ha
      exact ⟨b, hb, relationHolds_graph.mpr ⟨hb, ha, hba⟩⟩)
  exact ⟨f, hf, fun n hn => (relationHolds_graph.mp (hrel n hn)).2.2⟩

/-- **Source:** Jech, Chapter 5, AC implies DC, p. 50.
**Statement:** Full Choice implies the Principle of Dependent Choices.
**Proof:** Use bounded Choice to select a permitted next point everywhere,
then iterate this function in the internal natural numbers.
**Formalization:** Reuses the set-coded omega-iteration construction.
**Axiom note:** The simultaneous point selections consume explicit AC. -/
theorem AxiomOfChoice.dependentChoice (hAC : AxiomOfChoice V) :
    DependentChoice V := by
  intro A E _ hne hstep
  obtain ⟨g, hg, hnext⟩ := hAC.select A A (fun a b => RelationHolds E b a) hstep
  obtain ⟨a, ha⟩ := hne
  let f := omegaIteration (value g) a
  have hs := omegaIteration_sequence (value g) a
  have hv : ∀ n, n ∈ˢ (omega : V) → value f n ∈ˢ A :=
    fun n hn => omegaIteration_mem_carrier (value g) ha
      (fun x hx => function_value_mem hg hx) hn
  have hf : IsFunctionFrom f omega A := by
    refine ⟨hs.2.1, hs.2.2, ?_⟩
    intro x hx
    obtain ⟨n, hn, rfl⟩ := (sequence_enumerates_range hs).mp hx
    exact hv n hn
  refine ⟨f, hf, ?_⟩
  intro n hn
  rw [show value f (vsucc n) = value g (value f n) from omegaIteration_succ _ _ hn]
  exact hnext _ (hv n hn)

/-!
## When infinite descent detects failure of well-foundedness

A relation is **well-founded** on $P$ when every nonempty subset
of $P$ has a member with no predecessor in that subset. Chapter 2
already proved that a well-founded relation has no infinite descending
sequence. The converse needs a way to keep choosing predecessors.
DC provides precisely that way.

**Lemma 5.5.** Assuming DC:

1. A linear order on $P$ is a well-order exactly when it has no
   infinite descending sequence.
2. A relation $E$ on $P$ is well-founded exactly when there is no
   sequence in $P$ with
   $$a_{n+1}Ea_n\qquad(n\in\omega). \tag{5.5}$$

The second assertion does not require order laws. The first follows
because, in a linear order, a minimal member of a subset is its least
member. Every sequence mentioned here has domain $\omega$ and all
its values in the stated carrier $P$.

<details class="proof" markdown="1">
<summary>Proof of both parts of Lemma 5.5</summary>

If a descending sequence existed in a well-founded relation, its range
would be a nonempty subset of $P$. A minimal value in that range is
one of the sequence values, but the next value is a predecessor in
the same range, a contradiction. This direction uses no DC.

Conversely, failure of well-foundedness gives a nonempty subset $X$
with no minimal member. Every point of $X$ therefore has a predecessor
in $X$. Apply DC to the relation restricted to $X$. The resulting
sequence in $X$ is also a descending sequence in $P$, contradicting
the assumed absence of such sequences.

For a linear order, least members are minimal, and comparison shows
that minimal members are least. Thus subset well-foundedness and
well-ordering agree, giving the first part.

</details>
-/

/-- **Source:** Jech, Chapter 5, Lemma 5.5(ii), p. 51.
**Statement:** Under DC, absence of an internal infinite descending
sequence implies well-foundedness of a relation on its carrier.
**Proof:** A nonempty subset without minimal members is serial in the
descending direction; DC would supply a forbidden sequence inside it.
**Formalization:** No transitivity or linearity is assumed.
**Axiom note:** The reverse implication's dependent selections are explicit. -/
theorem wellFounded_of_no_descending (hDC : DependentChoice V)
    {E : V → V → Prop} {P : V}
    (hno : ¬ ∃ f : V, IsFunctionFrom f omega P ∧
      ∀ n, n ∈ˢ (omega : V) → E (value f (vsucc n)) (value f n)) :
    IsWellFoundedOn E P := by
  classical
  intro X hXP hne
  apply Classical.byContradiction
  intro hnmin
  have hstep : ∀ a, a ∈ˢ X → ∃ b, b ∈ˢ X ∧ E b a := by
    intro a ha
    apply Classical.byContradiction
    intro hn
    exact hnmin ⟨a, ha, fun b hb hba => hn ⟨b, hb, hba⟩⟩
  obtain ⟨f, hf, hdesc⟩ := hDC.for_relation E X hne hstep
  exact hno ⟨f, ⟨hf.1, hf.2.1, Subset.trans hf.2.2 hXP⟩, hdesc⟩

/-- **Source:** Jech, Chapter 5, Lemma 5.5(ii) and equation (5.5), p. 51.
**Statement:** Under DC, well-foundedness is equivalent to absence of
an internal omega-indexed descending sequence.
**Proof:** Combine the Choice-free range-minimality argument with the
dependent-predecessor construction.
**Formalization:** Both directions concern the same internal sequence notion. -/
theorem wellFounded_iff_no_descending (hDC : DependentChoice V)
    {E : V → V → Prop} {P : V} :
    IsWellFoundedOn E P ↔ ¬ ∃ f : V, IsFunctionFrom f omega P ∧
      ∀ n, n ∈ˢ (omega : V) → E (value f (vsucc n)) (value f n) :=
  ⟨IsWellFoundedOn.no_descending_sequence, wellFounded_of_no_descending hDC⟩

/-- **Source:** Jech, Chapter 5, Lemma 5.5(i), pp. 50–51.
**Statement:** Under DC, a linear order is a well-order exactly when
it admits no internal infinite descending sequence.
**Proof:** Apply the relation theorem and the minimal/least equivalence
for a linear order.
**Formalization:** The carrier is P throughout, correcting the stray A
in the printed first part. -/
theorem wellOrder_iff_no_descending (hDC : DependentChoice V)
    {r : V → V → Prop} {P : V} (hr : IsLinearOrderOn r P) :
    IsWellOrderOn r P ↔ ¬ ∃ f : V, IsFunctionFrom f omega P ∧
      ∀ n, n ∈ˢ (omega : V) → r (value f (vsucc n)) (value f n) := by
  constructor
  · exact IsWellOrderOn.no_descending_sequence
  · intro hno
    have hw := wellFounded_of_no_descending hDC hno
    refine { toLinearOrderOn := hr, least := ?_ }
    intro X hXP hne
    obtain ⟨a, ha⟩ := hw X hXP hne
    exact ⟨a, (hr.minimal_iff_least hXP).mp ha⟩

end Jech.Chapter05
