import Jech.Chapter05.ChoicePrinciple
import Jech.Chapter03.Hartogs

/-!
# Well-ordering every set

## Choosing unused elements along the ordinals

**Theorem 5.1 (Zermelo).** Under AC, every set admits a well-order.

To well-order a set $A$, we will enumerate its elements without
repetition along an ordinal. A bijection from an ordinal onto $A$
transports the ordinal's membership order to $A$.

Apply AC once to the family of all nonempty subsets of $A$, obtaining
a choice function $c$. Having selected the earlier values, prescribe

$$a_\alpha=c\bigl(A\setminus\{a_\xi:\xi<\alpha\}\bigr)$$

whenever that remainder is nonempty. Each new value then belongs to
$A$ and differs from every previous value. The question is why this
process must reach all of $A$ at some set-sized stage.

Hartogs's theorem supplies the bound. There is an ordinal $h(A)$
that does not inject into $A$. Run the bounded recursion up to
$h(A)$, using ordinary totalized graph evaluation after the remainder
becomes empty. If no earlier stage had exhausted $A$, the values on
all of $h(A)$ would be distinct members of $A$, contradicting the
defining property of $h(A)$. Thus there is a first exhaustion stage.
Only the values before that stage are used in the final enumeration.

<details class="proof" markdown="1">
<summary>Proof of the stopping argument and the Well-Ordering Theorem</summary>

Let $f$ be the recursive graph on $h(A)$, and let the history at
$\alpha$ be $f\mathbin{\upharpoonright}\alpha$. If its range
has not covered $A$, the difference between $A$ and that range is
a nonempty subset of $A$, so it is in the domain of $c$. Its selected
member is the next value of $f$.

For $\alpha<\beta$, the value $f(\alpha)$ already belongs to
the history range at $\beta$. Therefore the fresh value at $\beta$
cannot equal $f(\alpha)$. If every stage below $h(A)$ were
unexhausted, these facts would give an injection of $h(A)$ into $A$.

Take the least stage $\theta<h(A)$ at which the history covers
$A$. Every earlier stage is unexhausted, so all values before
$\theta$ belong to $A$ and are distinct. Their range covers $A$
by the definition of $\theta$, and hence equals $A$. The resulting
graph is a bijection $\theta\to A$. Pull back the ordinal order
along its inverse. This gives an internal well-order relation on $A$.
If $A$ is empty, the first exhaustion stage is zero and the same
argument gives the empty well-order.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, proof of Theorem 5.1, p. 48.
**Definition:** The internal family of all nonempty subsets of A.
**Rationale:** A single choice function on this family serves every stage.
**Formalization:** Bounded Separation from the power set. -/
noncomputable def nonemptySubsets (A : V) : V :=
  sep (power A) (fun X => X ≠ empty)

/-- **Source:** Jech, Chapter 5, proof of Theorem 5.1, p. 48.
**Statement:** Membership in the selection family means nonempty subset.
**Proof:** Expand Separation and power-set membership.
**Formalization:** The empty input is excluded explicitly. -/
theorem mem_nonemptySubsets {A X : V} :
    X ∈ˢ nonemptySubsets A ↔ X ⊆ˢ A ∧ X ≠ empty := by
  unfold nonemptySubsets
  rw [mem_sep, mem_power_iff_subset]

/-- **Source:** Jech, Chapter 5, recursion in Theorem 5.1, p. 48.
**Definition:** The bounded sequence that evaluates c on the unused
remainder after each earlier history.
**Rationale:** Hartogs's ordinal gives a set-sized stopping bound.
**Formalization:** Uses the already proved transfinite recursion theorem;
values after exhaustion are totalized and never used in the final bijection. -/
noncomputable def choiceEnumeration (c A : V) : V :=
  recursionSequence (fun h => value c (diff A (ran h))) (hartogs_ordinal A)

/-- **Source:** Jech, Chapter 5, Theorem 5.1 recursion, p. 48.
**Statement:** The constructed enumeration is an internal function.
**Proof:** It is a bounded recursion sequence.
**Formalization:** Its exact domain is stated separately. -/
theorem choiceEnumeration_isFunction (c A : V) :
    IsFunction (choiceEnumeration c A) := recursionSequence_isFunction _ _

/-- **Source:** Jech, Chapter 5, Hartogs bound in Theorem 5.1, p. 48.
**Statement:** The auxiliary recursive graph has domain exactly h(A).
**Proof:** Use the domain theorem for bounded recursion.
**Formalization:** The final enumeration will be a shorter restriction. -/
theorem dom_choiceEnumeration (c A : V) :
    dom (choiceEnumeration c A) = hartogs A := dom_recursionSequence _ _

/-- **Source:** Jech, Chapter 5, displayed recursion in Theorem 5.1, p. 48.
**Statement:** The value at a stage is c applied to the unused remainder.
**Proof:** Specialize the bounded recursion equation.
**Formalization:** The earlier history is an actual graph restriction. -/
theorem choiceEnumeration_equation {c A a : V} (ha : a ∈ˢ hartogs A) :
    value (choiceEnumeration c A) a =
      value c (diff A (ran (restrict (choiceEnumeration c A) a))) :=
  recursionSequence_equation _ _ ha

/-- **Source:** Jech, Chapter 5, fresh selections in Theorem 5.1, p. 48.
**Statement:** At an unexhausted stage the next value belongs to A and
does not belong to the earlier history range.
**Proof:** The unused remainder is a nonempty subset of A, so the
choice-function membership law applies.
**Formalization:** Exhaustion is expressed as coverage of A by the history. -/
theorem choiceEnumeration_fresh {c A a : V}
    (hc : IsChoiceFunction c (nonemptySubsets A)) (ha : a ∈ˢ hartogs A)
    (hunfilled : ¬ A ⊆ˢ ran (restrict (choiceEnumeration c A) a)) :
    value (choiceEnumeration c A) a ∈ˢ A ∧
      ¬ value (choiceEnumeration c A) a ∈ˢ ran (restrict (choiceEnumeration c A) a) := by
  have hne : diff A (ran (restrict (choiceEnumeration c A) a)) ≠ empty := by
    intro he
    apply hunfilled
    intro x hx
    apply Classical.byContradiction
    intro hnot
    have hm := mem_diff.mpr ⟨hx, hnot⟩
    rw [he] at hm
    exact not_mem_empty x hm
  have hmember : diff A (ran (restrict (choiceEnumeration c A) a)) ∈ˢ
      nonemptySubsets A := mem_nonemptySubsets.mpr
        ⟨fun x hx => (mem_diff.mp hx).1, hne⟩
  rw [choiceEnumeration_equation ha]
  exact mem_diff.mp (hc.2.2 _ hmember)

/-- **Source:** Jech, Chapter 5, nonrepetition in Theorem 5.1, p. 48.
**Statement:** A value selected at an unexhausted later stage differs
from every earlier value.
**Proof:** Earlier evaluation pairs already occur in the later history.
**Formalization:** Uses exact membership of the restricted graph. -/
theorem choiceEnumeration_distinct {c A a b : V}
    (hc : IsChoiceFunction c (nonemptySubsets A)) (hb : b ∈ˢ hartogs A)
    (hab : a ∈ˢ b)
    (hunfilled : ¬ A ⊆ˢ ran (restrict (choiceEnumeration c A) b)) :
    value (choiceEnumeration c A) a ≠ value (choiceEnumeration c A) b := by
  intro he
  apply (choiceEnumeration_fresh hc hb hunfilled).2
  have ha := (hartogs_ordinal A).transitive b a hb hab
  have hpair := pair_value_mem (choiceEnumeration_isFunction c A)
    ((dom_choiceEnumeration c A).symm ▸ ha)
  rw [← he]
  exact mem_ran.mpr ⟨a, kpair_mem_restrict.mpr ⟨hpair, hab⟩⟩

/-- **Source:** Jech, Chapter 5, termination in Theorem 5.1, p. 48.
**Statement:** Some stage below h(A) has already covered A.
**Proof:** Otherwise all h(A) values give an injection into A, contradicting
Hartogs's theorem.
**Formalization:** Makes the source's eventual stopping argument explicit. -/
theorem choiceEnumeration_stops {c A : V}
    (hc : IsChoiceFunction c (nonemptySubsets A)) :
    ∃ a, a ∈ˢ hartogs A ∧ A ⊆ˢ ran (restrict (choiceEnumeration c A) a) := by
  apply Classical.byContradiction
  intro hnot
  have hu : ∀ a, a ∈ˢ hartogs A →
      ¬ A ⊆ˢ ran (restrict (choiceEnumeration c A) a) :=
    fun a ha hs => hnot ⟨a, ha, hs⟩
  apply hartogs_not_cardinalLE A
  refine ⟨graph (hartogs A) (value (choiceEnumeration c A)),
    graph_isInjectionFrom (fun a ha => (choiceEnumeration_fresh hc ha (hu a ha)).1) ?_⟩
  intro a b ha hb he
  rcases ((hartogs_ordinal A).mem ha).trichotomy ((hartogs_ordinal A).mem hb)
      with hab | hab | hba
  · exact (choiceEnumeration_distinct hc hb hab (hu b hb) he).elim
  · exact hab
  · exact (choiceEnumeration_distinct hc ha hba (hu a ha) he.symm).elim

/-- **Source:** Jech, Chapter 5, bijective enumeration in Theorem 5.1, p. 48.
**Statement:** A choice function on all nonempty subsets of A gives an
ordinal below h(A) and an internal bijection from it onto A.
**Proof:** Restrict to the least exhaustion stage; all earlier selections
are fresh, and exhaustion supplies surjectivity.
**Formalization:** The witness includes an actual ordinal-domain graph. -/
theorem ordinal_enumeration_of_choice {c A : V}
    (hc : IsChoiceFunction c (nonemptySubsets A)) :
    ∃ a f, a ∈ˢ hartogs A ∧ IsOrdinal a ∧ IsBijectionFrom f a A := by
  obtain ⟨a, ha, hcover, hleast⟩ := (hartogs_ordinal A).wellOrder.least_of_predicate
    (fun a => A ⊆ˢ ran (restrict (choiceEnumeration c A) a))
    (choiceEnumeration_stops hc)
  have haO := (hartogs_ordinal A).mem ha
  have hu : ∀ b, b ∈ˢ a → ¬ A ⊆ˢ ran (restrict (choiceEnumeration c A) b) := by
    intro b hb hfilled
    have hbH := (hartogs_ordinal A).transitive a b ha hb
    rcases hleast b hbH hfilled with he | hlt
    · subst b
      exact haO.not_mem_self hb
    · exact haO.not_mem_self (haO.transitive b a hb hlt)
  have hvalues : ∀ b, b ∈ˢ a → value (choiceEnumeration c A) b ∈ˢ A := by
    intro b hb
    exact (choiceEnumeration_fresh hc ((hartogs_ordinal A).transitive a b ha hb)
      (hu b hb)).1
  refine ⟨a, graph a (value (choiceEnumeration c A)), ha, haO,
    graph_isBijectionFrom hvalues ?_ ?_⟩
  · intro b d hb hd he
    rcases (haO.mem hb).trichotomy (haO.mem hd) with hbd | hbd | hdb
    · exact (choiceEnumeration_distinct hc ((hartogs_ordinal A).transitive a d ha hd)
        hbd (hu d hd) he).elim
    · exact hbd
    · exact (choiceEnumeration_distinct hc ((hartogs_ordinal A).transitive a b ha hb)
        hdb (hu b hb) he.symm).elim
  · intro x hx
    obtain ⟨b, hb⟩ := mem_ran.mp (hcover x hx)
    have hp := kpair_mem_restrict.mp hb
    exact ⟨b, hp.2, value_eq_of_pair (choiceEnumeration_isFunction c A) hp.1⟩

/-- **Source:** Jech, Chapter 5, Theorem 5.1 (Zermelo), p. 48.
**Statement:** Under AC every set admits an internal well-order relation.
**Proof:** Choose from its nonempty subsets, obtain a bijective ordinal
enumeration, and transport ordinal membership along the inverse.
**Formalization:** The construction terminates before the proved Hartogs bound.
**Axiom note:** The single simultaneous selection is the explicit AC premise. -/
theorem well_ordering_principle (hAC : AxiomOfChoice V) (A : V) :
    IsWellOrderable A := by
  have hne : ¬ (empty : V) ∈ˢ nonemptySubsets A :=
    fun h => (mem_nonemptySubsets.mp h).2 rfl
  obtain ⟨c, hc⟩ := hAC (nonemptySubsets A) hne
  obtain ⟨a, f, _, ha, hf⟩ := ordinal_enumeration_of_choice hc
  exact (show HasOrdinalCardinality A from
    ⟨a, ha, inverse f, inverse_isBijectionFrom hf⟩).wellOrderable

/-!
## The converse: well-ordering implies Choice

Suppose instead that every set can be well-ordered. Given a family $S$
of nonempty sets, well-order $\bigcup S$ and select the least member
of each $X\in S$. The earlier least-member construction produces
the required choice graph. Thus AC and the assertion that every set
can be well-ordered are equivalent.

This equivalence does not provide a distinguished well-order of every
set. It gives existence. A familiar set may have a particularly useful
order that fails to be a well-order, such as the usual order of the
reals, while still admitting some different well-order under AC.
-/

/-- **Source:** Jech, Chapter 5, converse following Theorem 5.1, p. 48.
**Statement:** If every set can be well-ordered, AC holds.
**Proof:** Well-order the union of the given family and select least members.
**Formalization:** The least-member graph is constructed without a selector. -/
theorem axiomOfChoice_of_well_ordering
    (hW : ∀ A : V, IsWellOrderable A) : AxiomOfChoice V := by
  intro S hS
  obtain ⟨R, hR⟩ := hW (sUnion S)
  exact ⟨graph S (leastMemberValue (RelationHolds R)),
    choice_function_of_wellOrdered_union hR.2 hS⟩

/-- **Source:** Jech, Chapter 5, equivalence of AC and Theorem 5.1, p. 48.
**Statement:** AC is equivalent to every set having an internal well-order.
**Proof:** Combine Zermelo's construction and least-member selection.
**Formalization:** Both implications expose their actual principle premise. -/
theorem axiomOfChoice_iff_well_ordering :
    AxiomOfChoice V ↔ ∀ A : V, IsWellOrderable A :=
  ⟨well_ordering_principle, axiomOfChoice_of_well_ordering⟩

end Jech.Chapter05
