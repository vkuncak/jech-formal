import Jech.Chapter01.Axioms
import Jech.Chapter03.FiniteCardinals
import Jech.Chapter04.MeasureChoice

/-!
# The Axiom of Choice

## One function for a whole family

Suppose $S$ is a set of nonempty sets. A **choice function** for $S$
has domain exactly $S$ and selects a member of each input set:

$$f(X)\in X\qquad(X\in S). \tag{5.1}$$

The inputs are sets, and the outputs are their selected elements. If two
inputs overlap, the function may select the same output for both. There
is no injectivity requirement. The empty family has the empty choice
function, so it creates no exception to the principle.

The **Axiom of Choice**, abbreviated **AC**, says that such a function
exists for every family of nonempty sets. The distinction to keep in mind
is between a separate existential assertion for each input and the
existence of a single set of ordered pairs making all the selections.
Once a uniquely specified selection rule is available, Replacement
collects its outputs. AC is useful precisely when the data supply no
such rule.

We expose AC as a proposition and pass it explicitly to the results
that use it. The chosen ConLeche foundation also proves this proposition
through the Chapter 1 choice bridge. That bridge uses its stronger
semantic Replacement and the ambient classical selector. It is not a
derivation of AC from first-order ZF. Keeping the proposition explicit
lets us distinguish a mathematical use of AC from an argument that
only uses a uniquely specified least element or finitely many choices.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, equation (5.1), p. 47.
**Definition:** An internal function with exact domain S whose value at
each member X of S belongs to X.
**Rationale:** Records the simultaneous selections as an actual graph.
**Formalization:** No codomain or injectivity is added to the source notion. -/
def IsChoiceFunction (f S : V) : Prop :=
  IsFunction f ∧ dom f = S ∧ ∀ X, X ∈ˢ S → value f X ∈ˢ X

/-- **Source:** Jech, Chapter 5, Axiom of Choice, p. 47.
**Definition:** Every family that does not contain the empty set admits
an internal choice function.
**Rationale:** Gives later implications an explicit Choice premise.
**Formalization:** This is a proposition, not a new axiom or an instance. -/
def AxiomOfChoice (V : Type u) [SetTheory V] : Prop :=
  ∀ S : V, ¬ (empty : V) ∈ˢ S → ∃ f, IsChoiceFunction f S

/-- **Source:** Jech, Chapter 5, nonempty-family convention, p. 47.
**Statement:** Exclusion of the empty set means every member is nonempty.
**Proof:** A member with no elements is empty by extensionality.
**Formalization:** Includes the vacuous empty-family case. -/
theorem empty_not_mem_iff_members_nonempty {S : V} :
    ¬ (empty : V) ∈ˢ S ↔ ∀ X, X ∈ˢ S → ∃ x, x ∈ˢ X := by
  constructor
  · intro h X hX
    apply nonempty_iff_ne_empty.mpr
    intro he
    exact h (he ▸ hX)
  · intro h he
    obtain ⟨x, hx⟩ := h empty he
    exact not_mem_empty x hx

/-- **Source:** Jech, Chapter 5, Axiom of Choice, p. 47; Chapter 1, item 1.9.
**Statement:** The adopted foundation supplies the stated AC proposition.
**Proof:** Apply the already verified set-coded choice-function bridge.
**Formalization:** The source mathematical principle is a named interface.
**Axiom note:** The significant metalevel selection remains in ChoiceBridge;
this does not assert first-order ZF proves AC. -/
theorem axiomOfChoice_from_foundation : AxiomOfChoice V := by
  intro S hS
  exact choice_function_exists S (empty_not_mem_iff_members_nonempty.mp hS)

/-- **Source:** Jech, Chapter 5, restriction of a choice function, p. 47.
**Statement:** A choice function restricts to any subfamily.
**Proof:** Restriction preserves each retained value and its exact domain.
**Formalization:** The restricted witness is the internal graph restriction. -/
theorem IsChoiceFunction.restrict {f S T : V} (hf : IsChoiceFunction f S)
    (hT : T ⊆ˢ S) : IsChoiceFunction (restrict f T) T := by
  refine ⟨restrict_isFunction hf.1 T,
    dom_restrict_eq_of_subset (fun x hx => hf.2.1.symm ▸ hT x hx), ?_⟩
  intro X hX
  rw [value_restrict hf.1 (hf.2.1.symm ▸ hT X hX) hX]
  exact hf.2.2 X (hT X hX)

/-!
## Cases with specified or finite selections

There are useful situations in which the selection rule needs no AC.

If every member of $S$ is a singleton, its unique element is specified.
For a singleton $X=\{x\}$, the set union $\bigcup X$ equals $x$.
Thus the assignment $X\mapsto\bigcup X$ supplies a choice function,
even when there are infinitely many singleton inputs.

If the family $S$ itself is finite, finitely many existential choices
suffice. This is different from requiring each member of $S$ to be
finite: there may be infinitely many finite inputs. Without an ordering
or another specified selection rule, that latter condition does not
give a ZF proof of a simultaneous choice function.

<details class="proof" markdown="1">
<summary>Proof of the singleton and finite-family cases</summary>

For singleton inputs, form the graph of $X\mapsto\bigcup X$ and
evaluate it on its domain. The union-of-a-singleton identity verifies
membership in every input.

For a finite family, induct by adjoining one input set. The empty graph
handles the initial family. If a choice function is already given on
$T$ and a nonempty set $A$ is adjoined, take one element $a\in A$.
On $T\cup\{A\}$ assign $a$ at $A$ and use the previous function
at all other inputs. This also works when $A$ was already in $T$:
changing that one value preserves the required membership condition.

</details>
-/

/-- **Source:** Jech, Chapter 5, elementary case (i), p. 47.
**Statement:** A family of singleton sets has a choice function without AC.
**Proof:** The union of each singleton is its unique member.
**Formalization:** Uses a specified assignment and internal graph. -/
theorem choice_function_singletons {S : V}
    (hS : ∀ X, X ∈ˢ S → ∃ x, X = sing x) :
    IsChoiceFunction (graph S sUnion) S := by
  refine ⟨graph_isFunction _ _, dom_graph _ _, ?_⟩
  intro X hX
  rw [value_graph_on _ _ hX]
  obtain ⟨x, rfl⟩ := hS X hX
  rw [sUnion_sing]
  exact mem_sing.mpr rfl

/-- **Source:** Jech, Chapter 5, elementary case (ii), p. 47.
**Statement:** A finite family of nonempty sets has an internal choice function.
**Proof:** Induct on the family, extending by one arbitrarily witnessed member.
**Formalization:** Only finitely many existential eliminations are used;
no simultaneous infinite selection or AC premise occurs. -/
theorem choice_function_finite {S : V} (hS : FiniteSet S)
    (hne : ¬ (empty : V) ∈ˢ S) : ∃ f, IsChoiceFunction f S := by
  classical
  apply finiteSet_induction
    (fun T : V => ¬ (empty : V) ∈ˢ T → ∃ f, IsChoiceFunction f T) ?_ ?_ hS hne
  · intro _
    exact ⟨graph empty (fun x : V => x), graph_isFunction _ _, dom_graph _ _,
      fun X hX => (not_mem_empty X hX).elim⟩
  · intro T A _ ih hnonempty
    have hT : ¬ (empty : V) ∈ˢ T :=
      fun h => hnonempty (mem_binUnion.mpr (Or.inl h))
    have hA : A ≠ empty := by
      intro he
      exact hnonempty (mem_binUnion.mpr (Or.inr (mem_sing.mpr he.symm)))
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hA
    obtain ⟨f, hf⟩ := ih hT
    let g := graph (binUnion T (sing A)) (fun X => if X = A then a else value f X)
    refine ⟨g, graph_isFunction _ _, dom_graph _ _, ?_⟩
    intro X hX
    rw [show value g X = (if X = A then a else value f X) from value_graph_on _ _ hX]
    by_cases he : X = A
    · rw [ite_eq_left he, he]
      exact ha
    · rw [ite_eq_right he]
      rcases mem_binUnion.mp hX with hXT | hXA
      · exact hf.2.2 X hXT
      · exact (he (mem_sing.mp hXA)).elim

/-!
## Least members supply a canonical rule

A second general method applies whenever the union of a family carries
a well-order. Every nonempty input set then has a unique least member,
so choosing least members gives a choice function. This observation will
prove the converse of the Well-Ordering Theorem.

The same reasoning applies to finite sets of real numbers using the
usual real order: each such nonempty set has a least member. Here the
order need not well-order the entire real line. The required property
is only that the particular input sets have least elements.

The source's example concerning two-element sets must be read with this
distinction in mind. Pairs of real numbers have a smaller member and
therefore admit a canonical selection. Pairs whose elements are
arbitrary sets of reals need not come with such an order. No independence
model for Choice is constructed in this chapter.

<details class="proof" markdown="1">
<summary>Proof of selection by least members</summary>

For an input $X$, separate its least elements. Strictness of the order
makes two least elements equal. If a least member $a$ exists, the
separated set is exactly $\{a\}$, whose union is $a$ itself.
Replacement therefore collects the uniquely determined selections
without invoking AC.

</details>
-/

/-- **Source:** Jech, Chapter 5, least-member selections, pp. 47–48.
**Definition:** The union of the set of least members of X in relation r.
**Rationale:** A singleton least-element set has its unique member as union.
**Formalization:** The definition uses only bounded Separation and Union. -/
noncomputable def leastMemberValue (r : V → V → Prop) (X : V) : V :=
  sUnion (sep X (fun x => ∀ y, y ∈ˢ X → y = x ∨ r x y))

/-- **Source:** Jech, Chapter 5, least-member selection, pp. 47–48.
**Statement:** On an ordered subset with least member a, the specified
least-member value is a.
**Proof:** Uniqueness of least members identifies the separated set with {a}.
**Formalization:** No selector is used in the definition or proof. -/
theorem leastMemberValue_eq {r : V → V → Prop} {U X a : V}
    (hr : IsStrictOrderOn r U) (hX : X ⊆ˢ U) (ha : IsLeastIn r X a) :
    leastMemberValue r X = a := by
  have he : sep X (fun x => ∀ y, y ∈ˢ X → y = x ∨ r x y) = sing a := by
    apply ext
    intro x
    constructor
    · intro hx
      exact mem_sing.mpr (hr.least_unique hX (mem_sep.mp hx) ha)
    · intro hx
      have hxa := mem_sing.mp hx
      subst x
      exact mem_sep.mpr ha
  unfold leastMemberValue
  rw [he, sUnion_sing]

/-- **Source:** Jech, Chapter 5, specified least-member choice, pp. 47–48.
**Statement:** A family of subsets with least members in a fixed strict
order has a specified internal choice function.
**Proof:** The least-member value equals the witnessed least member.
**Formalization:** Supports both well-ordered unions and finite ordered inputs. -/
theorem choice_function_of_least {r : V → V → Prop} {U S : V}
    (hr : IsStrictOrderOn r U)
    (hS : ∀ X, X ∈ˢ S → X ⊆ˢ U ∧ ∃ a, IsLeastIn r X a) :
    IsChoiceFunction (graph S (leastMemberValue r)) S := by
  refine ⟨graph_isFunction _ _, dom_graph _ _, ?_⟩
  intro X hX
  obtain ⟨hXU, a, ha⟩ := hS X hX
  rw [value_graph_on _ _ hX, leastMemberValue_eq hr hXU ha]
  exact ha.1

/-- **Source:** Jech, Chapter 5, converse after Theorem 5.1, p. 48.
**Statement:** A well-order of the union of a nonempty-valued family
supplies a choice function by selecting least members.
**Proof:** Every input is a nonempty subset of the well-ordered union.
**Formalization:** The well-order is supplied data; AC is not assumed. -/
theorem choice_function_of_wellOrdered_union {r : V → V → Prop} {S : V}
    (hr : IsWellOrderOn r (sUnion S)) (hS : ¬ (empty : V) ∈ˢ S) :
    IsChoiceFunction (graph S (leastMemberValue r)) S := by
  apply choice_function_of_least hr.toLinearOrderOn.toIsStrictOrderOn
  intro X hX
  have hsub : X ⊆ˢ sUnion S := fun x hx => mem_sUnion.mpr ⟨X, hX, hx⟩
  exact ⟨hsub, hr.least X hsub (empty_not_mem_iff_members_nonempty.mp hS X hX)⟩

/-!
## From full Choice to countable Choice

An indexed family can repeat an input set. To choose along an internal
sequence $F$ with domain $\omega$, apply AC to its range and then
compose its choice function with $F$. Repeated sets cause no problem:
they simply receive the same permitted choice wherever they occur.

The resulting sequence is exactly the countable-choice interface used
in the preceding measure constructions. We reuse that proposition here
instead of introducing a second convention for the same principle.
-/

/-- **Source:** Jech, Chapter 5, Countable Axiom of Choice, p. 50.
**Statement:** Full AC implies the internal countable-choice principle.
**Proof:** Choose from the range of the family sequence and evaluate that
choice at each indexed family member.
**Formalization:** Both family and output are actual omega-domain graphs.
**Axiom note:** The only simultaneous selection is the explicit AC argument. -/
theorem AxiomOfChoice.countableChoice (hAC : AxiomOfChoice V) :
    Jech.Chapter04.CountableChoice V := by
  intro F hF hdom hne
  have hR : ¬ (empty : V) ∈ˢ ran F := by
    intro he
    obtain ⟨n, hn⟩ := mem_ran.mp he
    have hnω : n ∈ˢ (omega : V) := hdom ▸ mem_dom.mpr ⟨empty, hn⟩
    obtain ⟨x, hx⟩ := hne n hnω
    rw [value_eq_of_pair hF hn] at hx
    exact not_mem_empty x hx
  obtain ⟨c, hc⟩ := hAC (ran F) hR
  let g := graph omega (fun n => value c (value F n))
  refine ⟨g, graph_isFunction _ _, dom_graph _ _, ?_⟩
  intro n hn
  rw [show value g n = value c (value F n) from value_graph_on _ _ hn]
  exact hc.2.2 _ (value_mem_ran hF (hdom.symm ▸ hn))

/-- **Source:** Jech, Chapter 5, simultaneous indexed selections in
Theorems 5.1, 5.4 and cardinal arithmetic, pp. 48–54.
**Statement:** Under AC, a bounded relation with an output at every
input in I has an internal selecting function from I into A.
**Proof:** Choose from the family of separated nonempty output fibres,
then evaluate that family choice at each input's fibre.
**Formalization:** The graph, index set, bound, and fibres are internal.
**Axiom note:** All simultaneous selection occurs at the explicit AC premise. -/
theorem AxiomOfChoice.select (hAC : AxiomOfChoice V) (I A : V)
    (R : V → V → Prop) (hne : ∀ i, i ∈ˢ I → ∃ x, x ∈ˢ A ∧ R i x) :
    ∃ f, IsFunctionFrom f I A ∧ ∀ i, i ∈ˢ I → R i (value f i) := by
  let fibre := fun i => sep A (R i)
  let S := image fibre I
  have hS : ¬ (empty : V) ∈ˢ S := by
    intro he
    obtain ⟨i, hi, heq⟩ := mem_image.mp he
    obtain ⟨x, hx, hRx⟩ := hne i hi
    have hm : x ∈ˢ fibre i := mem_sep.mpr ⟨hx, hRx⟩
    exact not_mem_empty x (heq.symm ▸ hm)
  obtain ⟨c, hc⟩ := hAC S hS
  have hv : ∀ i, i ∈ˢ I → value c (fibre i) ∈ˢ A ∧ R i (value c (fibre i)) := by
    intro i hi
    exact mem_sep.mp (hc.2.2 _ (mem_image.mpr ⟨i, hi, rfl⟩))
  let f := graph I (fun i => value c (fibre i))
  refine ⟨f, graph_isFunctionFrom (fun i hi => (hv i hi).1), ?_⟩
  intro i hi
  rw [show value f i = value c (fibre i) from value_graph_on _ _ hi]
  exact (hv i hi).2

end Jech.Chapter05
