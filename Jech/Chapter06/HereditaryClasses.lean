import Jech.Chapter06.MembershipRecursion

/-!
# Hereditary membership in a class

## A condition that persists downward

An object is **hereditarily in** a class $A$ when it belongs to $A$,
its members belong to $A$, their members belong to $A$, and the same
condition persists through every finite membership descent. This is
stronger than merely being a subset of $A$: the starting object itself
must also belong to $A$.

**Corollary 6.6.** There is a unique class $B$ satisfying

$$x\in B\quad\Longleftrightarrow\quad
x\in A\ \text{and}\ (\forall y\in x)\,y\in B.\tag{6.7}$$

Membership recursion makes this definition precise. Assign the value
$1$ to $x$ exactly when $x\in A$ and every member has already been
assigned $1$; assign $0$ otherwise. The class of inputs with value $1$
is the required hereditary class.

<details class="proof" markdown="1">
<summary>Proof of the hereditary fixed-class equation and uniqueness</summary>

The domain of the history at $x$ is $x$, and its value at $y\in x$
is the recursive indicator at $y$. Thus the indicator is $1$ exactly
under the condition in the displayed equation. If another class obeys
that equation, membership induction shows that the two membership
predicates agree: agreement at every member of $x$ makes the two
conditions at $x$ identical.

</details>
-/

namespace Jech.Chapter06

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def hereditaryRule (A : V → Prop) (s : V) : V := by
  classical
  exact if A (dom s) ∧ ∀ y, y ∈ˢ dom s → value s y = vsucc empty then
    vsucc empty else empty

/-- **Source:** Jech, Chapter 6, proof of Corollary 6.6, p. 66.
**Definition:** The hereditary indicator is the membership-recursive
zero-or-one assignment checking the current object and all earlier values.
**Rationale:** It implements the source's displayed recursive test.
**Formalization:** The rule recovers the current set as the history domain. -/
noncomputable def hereditaryIndicator (A : V → Prop) (x : V) : V :=
  membershipRecursion (hereditaryRule A) x

private theorem hereditaryIndicator_equation (A : V → Prop) (x : V) :
    hereditaryIndicator A x =
      (by classical exact if A x ∧ ∀ y, y ∈ˢ x →
        hereditaryIndicator A y = vsucc empty then vsucc empty else empty) := by
  classical
  unfold hereditaryIndicator
  rw [membershipRecursion_equation]
  unfold hereditaryRule
  rw [dom_graph]
  change (if A x ∧ ∀ y, y ∈ˢ x →
      value (graph x (membershipRecursion (hereditaryRule A))) y = vsucc empty then
    vsucc empty else empty) =
    (if A x ∧ ∀ y, y ∈ˢ x → membershipRecursion (hereditaryRule A) y = vsucc empty then
      vsucc empty else empty)
  by_cases h : A x ∧ ∀ y, y ∈ˢ x →
      membershipRecursion (hereditaryRule A) y = vsucc empty
  · have hh : A x ∧ ∀ y, y ∈ˢ x →
        value (graph x (membershipRecursion (hereditaryRule A))) y = vsucc empty := by
      refine ⟨h.1, ?_⟩
      intro y hy
      rw [value_graph_on x _ hy]
      exact h.2 y hy
    rw [ite_eq_left hh, ite_eq_left h]
  · have hh : ¬ (A x ∧ ∀ y, y ∈ˢ x →
        value (graph x (membershipRecursion (hereditaryRule A))) y = vsucc empty) := by
      intro he
      apply h
      refine ⟨he.1, ?_⟩
      intro y hy
      have hv := he.2 y hy
      rw [value_graph_on x _ hy] at hv
      exact hv
    rw [ite_eq_right hh, ite_eq_right h]

/-- **Source:** Jech, Chapter 6, Corollary 6.6 and hereditary terminology,
p. 66. **Definition:** A set is hereditarily in A when its recursive
indicator is one. **Rationale:** The recursion checks membership in A
at the object and at all levels below it.
**Formalization:** This is a class predicate on V, not a universal set. -/
def HereditarilyIn (A : V → Prop) (x : V) : Prop :=
  hereditaryIndicator A x = vsucc empty

/-- **Source:** Jech, Chapter 6, Corollary 6.6 and equation (6.7), p. 66.
**Statement:** Hereditary membership holds exactly when the current set
is in A and all of its members are hereditarily in A.
**Proof:** The recursive indicator equals one precisely in the positive
branch of its defining test; zero and one are distinct.
**Formalization:** This is the exact fixed-class equation. -/
theorem hereditarilyIn_iff (A : V → Prop) (x : V) :
    HereditarilyIn A x ↔ A x ∧ ∀ y, y ∈ˢ x → HereditarilyIn A y := by
  classical
  unfold HereditarilyIn
  rw [hereditaryIndicator_equation]
  by_cases h : A x ∧ ∀ y, y ∈ˢ x → hereditaryIndicator A y = vsucc empty
  · rw [ite_eq_left h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun he => (vsucc_ne_empty (empty : V) he.symm).elim,
      fun he => (h he).elim⟩

/-- **Source:** Jech, Chapter 6, hereditary subclass after Corollary 6.6,
p. 66. **Statement:** Hereditary membership implies membership in the
original class. **Proof:** Read the first conjunct of the fixed-class
equation. **Formalization:** The starting object is explicitly included. -/
theorem HereditarilyIn.mem {A : V → Prop} {x : V} (hx : HereditarilyIn A x) : A x :=
  ((hereditarilyIn_iff A x).mp hx).1

/-- **Source:** Jech, Chapter 6, Corollary 6.6 and Exercise 6.6(ii),
pp. 66, 70. **Statement:** The hereditary class is transitive.
**Proof:** The fixed-class equation says every member of a hereditary
object is hereditary. **Formalization:** Transitivity is a class property. -/
theorem hereditaryClass_transitive (A : V → Prop) : IsTransitiveClass (HereditarilyIn A) :=
  fun x hx y hy => ((hereditarilyIn_iff A x).mp hx).2 y hy

/-- **Source:** Jech, Chapter 6, uniqueness in Corollary 6.6, p. 66.
**Statement:** Any class satisfying the hereditary equation is exactly
the constructed hereditary class.
**Proof:** Membership induction compares the predicates at every set.
**Formalization:** Equality is equality of semantic class predicates. -/
theorem hereditaryClass_unique (A : V → Prop) {B : V → Prop}
    (hB : ∀ x, B x ↔ A x ∧ ∀ y, y ∈ˢ x → B y) : B = HereditarilyIn A := by
  funext x
  apply propext
  apply membership_induction (fun z => B z ↔ HereditarilyIn A z) _ x
  intro z ih
  rw [hB z, hereditarilyIn_iff]
  constructor
  · rintro ⟨hz, hall⟩
    exact ⟨hz, fun y hy => (ih y hy).mp (hall y hy)⟩
  · rintro ⟨hz, hall⟩
    exact ⟨hz, fun y hy => (ih y hy).mpr (hall y hy)⟩

/-- **Source:** Jech, Chapter 6, Corollary 6.6, p. 66.
**Statement:** There is a unique class satisfying the hereditary
fixed-point equation. **Proof:** The indicator construction supplies it,
and membership induction proves uniqueness.
**Formalization:** The existential witness is a predicate, not a set of all
hereditarily eligible objects. -/
theorem hereditary_class_exists_unique (A : V → Prop) :
    ∃ B : V → Prop, (∀ x, B x ↔ A x ∧ ∀ y, y ∈ˢ x → B y) ∧
      ∀ C : V → Prop, (∀ x, C x ↔ A x ∧ ∀ y, y ∈ˢ x → C y) → C = B :=
  ⟨HereditarilyIn A, hereditarilyIn_iff A, fun _ hC => hereditaryClass_unique A hC⟩

/-- **Source:** Jech, Chapter 6, hereditary equation at the empty set,
p. 66. **Statement:** The empty set is hereditarily in A exactly when
the empty set itself belongs to A.
**Proof:** There are no member conditions left to check.
**Formalization:** This boundary case exposes the role of the starting object. -/
theorem hereditarilyIn_empty_iff (A : V → Prop) :
    HereditarilyIn A (empty : V) ↔ A empty := by
  rw [hereditarilyIn_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, fun y hy => (not_mem_empty y hy).elim⟩⟩

/-!
## Exercise 6.6(ii): the largest transitive subclass

**Statement.** The class of sets hereditarily in $A$ is the largest
transitive subclass of $A$.

The fixed-class equation immediately supplies transitivity and inclusion
in $A$. The converse is useful: any transitive class already contained
in $A$ consists entirely of objects hereditarily in $A$.

<details class="proof" markdown="1">
<summary>Solution</summary>

Let $C\subseteq A$ be transitive. Use membership induction on $C$.
At $x\in C$, inclusion gives $x\in A$, while transitivity keeps
every member in $C$ and the induction hypothesis makes every member
hereditary. The fixed-class equation then makes $x$ hereditary.

</details>
-/

/-- **Source:** Jech, Chapter 6, Exercise 6.6(ii), p. 70.
**Statement:** Every transitive subclass of A is contained in its
hereditary class. **Proof:** Membership induction applies the hereditary
equation at each point. **Formalization:** Combined with transitivity and
the inclusion theorem, this is the full largest-subclass assertion. -/
theorem hereditaryClass_largest {A C : V → Prop} (hC : IsTransitiveClass C)
    (hCA : ∀ x, C x → A x) {x : V} (hx : C x) : HereditarilyIn A x := by
  apply membership_class_induction hC (HereditarilyIn A) _ hx
  intro y hy ih
  exact (hereditarilyIn_iff A y).mpr ⟨hCA y hy, ih⟩

/-- **Source:** Jech, Chapter 6, transitive closure used in Exercise
6.6, pp. 64, 70. **Statement:** A transitive class containing every member
of S contains every member of TC(S).
**Proof:** Induct on the finite union layers and take their union.
**Formalization:** The containing class need not be an internal set. -/
theorem transitiveClosure_subset_class {C : V → Prop} (hC : IsTransitiveClass C)
    {S : V} (hS : ∀ x, x ∈ˢ S → C x) :
    ∀ x, x ∈ˢ transitiveClosure S → C x := by
  have layers : ∀ n, n ∈ˢ (omega : V) →
      ∀ x, x ∈ˢ value (omegaIteration sUnion S) n → C x := by
    intro n hn
    apply natural_induction
      (fun n => ∀ x, x ∈ˢ value (omegaIteration sUnion S) n → C x) _ _ hn
    · intro x hx
      rw [omegaIteration_zero] at hx
      exact hS x hx
    · intro m hm ih x hx
      rw [omegaIteration_succ sUnion S hm] at hx
      obtain ⟨y, hy, hxy⟩ := mem_sUnion.mp hx
      exact hC y (ih y hy) x hxy
  intro x hx
  obtain ⟨n, hn, hxn⟩ := mem_transitiveClosure.mp hx
  exact layers n hn x hxn

/-!
## Exercise 6.6(i): a closure criterion, with the convention corrected

**Statement.** A set $x$ is hereditarily in $A$ exactly when
$\operatorname{TC}(\{x\})\subseteq A$. Equivalently,

$$x\in A\quad\text{and}\quad\operatorname{TC}(x)\subseteq A.$$

The supplied text prints only $\operatorname{TC}(x)\subseteq A$.
With its earlier definition of transitive closure as the least transitive
**superset** of $x$, this omits the condition on $x$ itself. For example,
when $A$ is empty, $\operatorname{TC}(\varnothing)=\varnothing$
is a subclass of $A$, but $\varnothing$ is not hereditarily in $A$.
The singleton version above includes the missing object and preserves
the book's convention for transitive closure.

<details class="proof" markdown="1">
<summary>Solution of the corrected statement</summary>

If $x$ is hereditary, the hereditary class is transitive and contains
$x$, so it contains every member of $\operatorname{TC}(\{x\})$.
All these objects belong to $A$. Conversely, if that closure is
contained in $A$, it is a transitive subclass of $A$ containing $x$.
The largest-subclass result puts $x$ in the hereditary class. Finally,
$\operatorname{TC}(\{x\})=\{x\}\cup\operatorname{TC}(x)$ gives
the equivalent two-part condition.

</details>
-/

/-- **Source:** Jech, Chapter 6, Exercise 6.6(i), corrected for the
transitive-closure convention, p. 70.
**Statement:** Hereditary membership is equivalent to containment of
TC({x}) in A. **Proof:** Apply transitivity in the forward direction and
the largest-transitive-subclass theorem in the reverse direction.
**Formalization:** The singleton includes the starting object explicitly. -/
theorem hereditarilyIn_iff_singletonClosure (A : V → Prop) (x : V) :
    HereditarilyIn A x ↔ ∀ y, y ∈ˢ transitiveClosure (sing x) → A y := by
  constructor
  · intro hx y hy
    apply HereditarilyIn.mem
    exact transitiveClosure_subset_class (hereditaryClass_transitive A)
      (fun z hz => (mem_sing.mp hz).symm ▸ hx) y hy
  · intro hall
    exact hereditaryClass_largest
      (TransitiveSet.isTransitiveClass (transitive_transitiveClosure (sing x))) hall
      (subset_transitiveClosure (sing x) x (mem_sing.mpr rfl))

/-- **Source:** Jech, Chapter 6, Exercise 6.6(i), corrected statement,
p. 70. **Statement:** Hereditary membership is equivalent to membership
in A of the object itself and every member of its transitive closure.
**Proof:** Expand the closure-of-singleton identity in the previous criterion.
**Formalization:** This displays exactly the condition missing in print. -/
theorem hereditarilyIn_iff_transitiveClosure (A : V → Prop) (x : V) :
    HereditarilyIn A x ↔ A x ∧ ∀ y, y ∈ˢ transitiveClosure x → A y := by
  rw [hereditarilyIn_iff_singletonClosure, transitiveClosure_singleton]
  constructor
  · intro h
    exact ⟨h x (mem_binUnion.mpr (Or.inl (mem_sing.mpr rfl))),
      fun y hy => h y (mem_binUnion.mpr (Or.inr hy))⟩
  · rintro ⟨hx, hall⟩ y hy
    rcases mem_binUnion.mp hy with hy | hy
    · exact (mem_sing.mp hy).symm ▸ hx
    · exact hall y hy

/-- **Source:** Jech, Chapter 6, correction to Exercise 6.6(i), p. 70.
**Statement:** The empty object in the empty class is a counterexample
to omitting the starting-object condition from the printed criterion.
**Proof:** Hereditary membership would imply False, whereas its transitive
closure is empty. **Formalization:** The source correction is itself checked. -/
theorem hereditary_printed_criterion_counterexample :
    ¬ HereditarilyIn (fun _ : V => False) empty ∧
      ∀ y : V, y ∈ˢ transitiveClosure empty → False := by
  constructor
  · intro h
    exact HereditarilyIn.mem h
  · intro y hy
    rw [transitiveClosure_empty] at hy
    exact not_mem_empty y hy

end Jech.Chapter06
