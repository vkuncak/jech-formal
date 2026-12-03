import Jech.Chapter06.ClassRecursion

/-!
# Membership recursion

## Defining an object from its members

**Theorem 6.5.** Let $T$ be a transitive class and let $G$ be a rule
on sets. There is a unique assignment $F$ on $T$ satisfying

$$F(x)=G\bigl(F\mathbin{\upharpoonright}x\bigr)
\qquad(x\in T).\tag{6.6}$$

The history is the function graph on the actual set $x$, assigning
the already determined value $F(y)$ to each $y\in x$. Transitivity
ensures that every such $y$ is still in the domain class $T$.

The general class-recursion theorem gives this case directly, since
membership on a class is well-founded and its predecessor set at a
point of a transitive class is exactly that point. We also construct
one global membership-recursive assignment. Restricting it to any
transitive class gives the source's solution; uniqueness concerns the
specified class, not the irrelevant values outside it.

<details class="proof" markdown="1">
<summary>Proof and local set-function description</summary>

Apply class recursion to membership and a rule that ignores the separate
current-point argument. The graph domain already records that point,
so the prescribed rule receives exactly its earlier history.

Two solutions agree by membership induction: agreement at every member
of $x$ identifies the two histories on $x$, and then the rule identifies
their values at $x$. For the local description in the book, place $x$
inside an actual predecessor-closed set contained in $T$. Transitivity
of $T$ makes this domain transitive. The graph of the global assignment
on that domain satisfies every local equation. Conversely, any local
solution agrees with the global assignment on its transitive domain by
the same induction. This proves the exact equivalence between the
global value and the book's existential local-function description.

</details>
-/

namespace Jech.Chapter06

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 6, Theorem 6.5, p. 66.
**Statement:** At a point of a transitive class, membership predecessors
in that class form exactly the point itself.
**Proof:** Transitivity supplies class membership for every member of x.
**Formalization:** This identifies the set history domain, not just its type. -/
theorem membership_predecessors_eq {T : V → Prop} (hT : IsTransitiveClass T)
    {x : V} (hx : T x) :
    classPredecessors (fun a b : V => a ∈ˢ b) T x = x := by
  apply classPredecessors_eq (membership_isWellFoundedClass T).setLike hx
  intro y
  exact ⟨fun hy => ⟨hT x hx y hy, hy⟩, fun hy => hy.2⟩

/-- **Source:** Jech, Chapter 6, Theorem 6.5, p. 66.
**Definition:** Membership recursion is the class-recursive assignment
on the universal class, with a rule depending only on the history graph.
**Rationale:** Its restrictions solve the same recursion on every transitive
class. **Formalization:** The universal class is a predicate, never a set. -/
noncomputable def membershipRecursion (G : V → V) (x : V) : V :=
  classRecursion (fun a b : V => a ∈ˢ b) (fun _ => True)
    (membership_isWellFoundedClass (fun _ => True)) (fun _ s => G s) x

/-- **Source:** Jech, Chapter 6, equation (6.6), p. 66.
**Statement:** The membership-recursive value at x is the rule applied
to its graph of earlier values on x.
**Proof:** Specialize the class-recursion equation and identify the
membership predecessor set with x.
**Formalization:** The history is an actual set-coded graph. -/
theorem membershipRecursion_equation (G : V → V) (x : V) :
    membershipRecursion G x = G (graph x (membershipRecursion G)) := by
  unfold membershipRecursion
  rw [classRecursion_equation _ _ True.intro,
    membership_predecessors_eq (fun _ _ _ _ => True.intro) True.intro]

/-- **Source:** Jech, Chapter 6, uniqueness in Theorem 6.5, p. 66.
**Statement:** Two assignments satisfying the membership recursion agree
on any common transitive domain class.
**Proof:** Membership induction identifies their graphs on each set of
members and then their current values.
**Formalization:** Uniqueness is explicitly restricted to the class. -/
theorem membership_recursion_unique {T : V → Prop} (hT : IsTransitiveClass T)
    {G F H : V → V}
    (hF : ∀ x, T x → F x = G (graph x F))
    (hH : ∀ x, T x → H x = G (graph x H))
    {x : V} (hx : T x) : F x = H x := by
  apply membership_class_induction hT (fun a => F a = H a) _ hx
  intro a ha ih
  rw [hF a ha, hH a ha]
  exact congrArg G (graph_congr_on ih)

/-- **Source:** Jech, Chapter 6, Theorem 6.5, p. 66.
**Statement:** Every rule has a membership-recursive assignment on a
transitive class, unique throughout that class.
**Proof:** Restrict the global constructed assignment and apply uniqueness.
**Formalization:** The entire class graph is not asserted to be a set. -/
theorem membership_recursion_exists_unique {T : V → Prop}
    (hT : IsTransitiveClass T) (G : V → V) :
    ∃ F : V → V, (∀ x, T x → F x = G (graph x F)) ∧
      ∀ H : V → V, (∀ x, T x → H x = G (graph x H)) →
        ∀ x, T x → H x = F x :=
  ⟨membershipRecursion G, fun x _ => membershipRecursion_equation G x,
    fun _ hH _ hx => membership_recursion_unique hT hH
      (fun z _ => membershipRecursion_equation G z) hx⟩

/-- **Source:** Jech, Chapter 6, restricted local histories in Theorem
6.5, p. 66. **Statement:** Restricting a function to a subset of its
domain gives the graph of its evaluation assignment on that subset.
**Proof:** Both graphs have the same domain and the same values there.
**Formalization:** This identifies two actual internal function graphs. -/
theorem restrict_eq_graph_value {f A : V} (hf : IsFunction f)
    (hA : A ⊆ˢ dom f) : restrict f A = graph A (value f) := by
  apply function_ext (restrict_isFunction hf A) (graph_isFunction A _)
    ((dom_restrict_eq_of_subset hA).trans (dom_graph A _).symm)
  intro x hx
  have hxA : x ∈ˢ A := dom_restrict_eq_of_subset hA ▸ hx
  rw [value_restrict hf (hA x hxA) hxA, value_graph_on A _ hxA]

/-- **Source:** Jech, Chapter 6, local-function proof of Theorem 6.5,
p. 66. **Definition:** A bounded membership-recursive solution has its
exact prescribed domain, that domain is transitive, and all its values
satisfy the restriction equation.
**Rationale:** These are the full local-function requirements in the source.
**Formalization:** The function and its domain are both sets in V. -/
def IsMembershipRecursionSolution (G : V → V) (A f : V) : Prop :=
  IsFunctionOn f A ∧ TransitiveSet A ∧
    ∀ x, x ∈ˢ A → value f x = G (restrict f x)

/-- **Source:** Jech, Chapter 6, local functions in Theorem 6.5, p. 66.
**Statement:** The graph of the global assignment on a transitive set
is a complete bounded membership-recursive solution.
**Proof:** Transitivity identifies each restricted graph with its history.
**Formalization:** Includes domain, functionality, transitivity, and recurrence. -/
theorem membershipRecursion_on_transitive_set (G : V → V) {A : V}
    (hA : TransitiveSet A) :
    IsMembershipRecursionSolution G A (graph A (membershipRecursion G)) := by
  refine ⟨⟨graph_isFunction _ _, dom_graph _ _⟩, hA, ?_⟩
  intro x hx
  rw [value_graph_on A _ hx, membershipRecursion_equation,
    restrict_graph_subset (fun y hy => hA x y hx hy)]

/-- **Source:** Jech, Chapter 6, uniqueness of local recursive functions,
p. 66. **Statement:** Every bounded membership solution is the graph of
the global assignment on its domain.
**Proof:** Membership-recursion uniqueness on that transitive domain
identifies all values; function extensionality identifies the graphs.
**Formalization:** No extension of the local domain is assumed. -/
theorem membership_local_solution_eq {G : V → V} {A f : V}
    (hf : IsMembershipRecursionSolution G A f) :
    f = graph A (membershipRecursion G) := by
  have hval : ∀ x, x ∈ˢ A → value f x = membershipRecursion G x := by
    intro x hx
    apply membership_recursion_unique
      (TransitiveSet.isTransitiveClass hf.2.1)
      (F := value f) (H := membershipRecursion G) (G := G) _ _ hx
    · intro a ha
      rw [hf.2.2 a ha, restrict_eq_graph_value hf.1.1]
      intro y hy
      exact hf.1.2.symm ▸ hf.2.1 a y ha hy
    · intro a _
      exact membershipRecursion_equation G a
  apply function_ext hf.1.1 (graph_isFunction A _)
    (hf.1.2.trans (dom_graph A _).symm)
  intro x hx
  have hxA : x ∈ˢ A := hf.1.2 ▸ hx
  rw [value_graph_on A _ hxA]
  exact hval x hxA

/-- **Source:** Jech, Chapter 6, existence of local functions in Theorem
6.5, p. 66. **Statement:** Each point of a transitive class lies in an
internal transitive subdomain of that class carrying a recursive solution.
**Proof:** A predecessor-closed set domain for membership is transitive
because the ambient class is transitive; restrict the global assignment.
**Formalization:** The source's local domain and graph witnesses are actual sets. -/
theorem membershipRecursion_local_solution {T : V → Prop}
    (hT : IsTransitiveClass T) (G : V → V) {x : V} (hx : T x) :
    ∃ A f : V, x ∈ˢ A ∧ (∀ y, y ∈ˢ A → T y) ∧
      IsMembershipRecursionSolution G A f ∧ value f x = membershipRecursion G x := by
  obtain ⟨A, hxA, hA, hclosed⟩ :=
    predecessor_closed_set_exists (membership_isWellFoundedClass T).setLike hx
  have htrans : TransitiveSet A := by
    intro y z hy hz
    exact hclosed y hy z (hT y (hA y hy) z hz) hz
  exact ⟨A, graph A (membershipRecursion G), hxA, hA,
    membershipRecursion_on_transitive_set G htrans, value_graph_on A _ hxA⟩

/-- **Source:** Jech, Chapter 6, displayed local-function description in
the proof of Theorem 6.5, p. 66.
**Statement:** A global recursive value equals y exactly when a local
internal solution on a transitive subdomain containing x has value y there.
**Proof:** Local existence gives one direction; uniqueness of local
solutions gives the other. **Formalization:** This is the source's full
existential graph description, including every domain requirement. -/
theorem membershipRecursion_local_characterization {T : V → Prop}
    (hT : IsTransitiveClass T) (G : V → V) {x y : V} (hx : T x) :
    membershipRecursion G x = y ↔
      ∃ f : V, x ∈ˢ dom f ∧ (∀ z, z ∈ˢ dom f → T z) ∧
        IsMembershipRecursionSolution G (dom f) f ∧ value f x = y := by
  constructor
  · intro he
    obtain ⟨A, f, hxA, hA, hf, hfx⟩ := membershipRecursion_local_solution hT G hx
    have hd := hf.1.2
    refine ⟨f, hd.symm ▸ hxA, ?_, ?_, hfx.trans he⟩
    · intro z hz
      exact hA z (hd ▸ hz)
    · exact hd.symm ▸ hf
  · rintro ⟨f, hxf, _, hf, hfy⟩
    have he := membership_local_solution_eq hf
    rw [he, value_graph_on _ _ hxf] at hfy
    exact hfy

end Jech.Chapter06
