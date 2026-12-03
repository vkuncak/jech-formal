import Jech.Chapter06.ClassWellFounded

/-!
# Recursion along a class relation

## A rule receives a bounded history

**Theorem 6.11.** Let $E$ be a well-founded relation on a class $P$,
and let $G$ assign a set to each pair consisting of a current input and
a history graph. There is a unique class assignment $F$ on $P$ such that

$$F(x)=G\bigl(x,F\mathbin{\upharpoonright}
  \operatorname{ext}_E(x)\bigr)\qquad(x\in P).\tag{6.10}$$

Here “class assignment” does not mean that the entire graph of $F$ is
a set. Its restriction to **each set domain** is a set by Replacement.
In particular, set-likeness makes the history at $x$ an actual graph
with domain $\operatorname{ext}_E(x)$, exactly the object expected by
$G$. The outputs need not have been bounded in advance.

The semantic operation $G$ is an external Lean assignment on the
stipulated universe. Formula-defined class rules are among these
assignments; the theorem does not claim that every external assignment
has a first-order definition.

<details class="proof" markdown="1">
<summary>Proof of the recursive assignment and uniqueness</summary>

The preceding class-induction theorem proves accessibility of every
carrier point. Well-founded recursion can therefore evaluate $x$ after
its predecessors. At each step, collect the already determined values
on the predecessor set into a graph and apply $G$ to that graph and
$x$. The checked recursion equation is precisely the displayed formula.

For uniqueness, compare two solutions at $x$, assuming they agree at
all predecessors. Their graphs on the predecessor set have the same
domain and the same value at every input, so they are equal. Applying
the same rule gives equal outputs at $x$. Class induction proves
agreement everywhere on $P$.

To connect this construction with the book's local-function proof, we
also construct, around every input, an actual predecessor-closed set
domain containing that input. The restriction of the class assignment
is a set function satisfying the entire bounded recursion specification.
Every other solution on such a domain is that same restriction. Thus
the local solutions exist and agree wherever their domains overlap.

</details>
-/

namespace Jech.Chapter06

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 6, Theorem 6.11 and equation (6.10), p. 68.
**Definition:** A class assignment is a solution when each carrier value
is obtained from the current input and its internal predecessor graph.
**Rationale:** The defining equation mentions the full earlier history.
**Formalization:** A solution is required only on P; behavior outside the
carrier has no mathematical significance. -/
def IsClassRecursionSolution (E : V → V → Prop) (P : V → Prop)
    (G : V → V → V) (F : V → V) : Prop :=
  ∀ x, P x → F x = G x (graph (classPredecessors E P x) F)

private noncomputable def classRecursionStep (E : V → V → Prop)
    (P : V → Prop) (h : IsWellFoundedClassOn E P) (G : V → V → V)
    (a : {x : V // P x})
    (previous : ∀ b : {x : V // P x}, E b.val a.val → V) : V := by
  classical
  exact G a.val (graph (classPredecessors E P a.val) (fun x =>
    if hx : x ∈ˢ classPredecessors E P a.val then
      previous ⟨x, ((mem_classPredecessors h.setLike a.property).mp hx).1⟩
        ((mem_classPredecessors h.setLike a.property).mp hx).2
    else empty))

private noncomputable def classRecursionValue (E : V → V → Prop)
    (P : V → Prop) (h : IsWellFoundedClassOn E P) (G : V → V → V) :
    {x : V // P x} → V :=
  h.wellFounded.fix (classRecursionStep E P h G)

/-- **Source:** Jech, Chapter 6, Theorem 6.11, p. 68.
**Definition:** The recursively constructed class assignment uses the
proved well-founded relation on carrier points, and is empty elsewhere.
**Rationale:** The totalized assignment can be collected on any set domain.
**Formalization:** Every recursive step receives a graph in V; the
accessibility bridge was proved from the source's two-part hypothesis. -/
noncomputable def classRecursion (E : V → V → Prop) (P : V → Prop)
    (h : IsWellFoundedClassOn E P) (G : V → V → V) (x : V) : V := by
  classical
  exact if hx : P x then classRecursionValue E P h G ⟨x, hx⟩ else empty

private theorem classRecursionValue_eq (E : V → V → Prop) (P : V → Prop)
    (h : IsWellFoundedClassOn E P) (G : V → V → V) (a : {x : V // P x}) :
    classRecursionValue E P h G a =
      G a.val (graph (classPredecessors E P a.val) (classRecursion E P h G)) := by
  classical
  rw [classRecursionValue, WellFounded.fix_eq]
  unfold classRecursionStep
  apply congrArg (G a.val)
  apply graph_congr_on
  intro x hx
  unfold classRecursion
  rw [dite_eq_left hx,
    dite_eq_left ((mem_classPredecessors h.setLike a.property).mp hx).1]
  rfl

/-- **Source:** Jech, Chapter 6, equation (6.10), p. 68.
**Statement:** The constructed assignment satisfies the exact class
recursion equation at every carrier point.
**Proof:** Unfold the checked well-founded recursion equation and identify
its earlier-value graph with the final assignment's bounded graph.
**Formalization:** The predecessor history remains an internal set. -/
theorem classRecursion_equation {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) (G : V → V → V) {x : V} (hx : P x) :
    classRecursion E P h G x =
      G x (graph (classPredecessors E P x) (classRecursion E P h G)) := by
  classical
  unfold classRecursion
  rw [dite_eq_left hx]
  exact classRecursionValue_eq E P h G ⟨x, hx⟩

/-- **Source:** Jech, Chapter 6, Theorem 6.11, p. 68.
**Statement:** The constructed assignment satisfies the full class
solution predicate. **Proof:** Apply its recursion equation at every
carrier point. **Formalization:** The domain condition is explicit. -/
theorem classRecursion_solution {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) (G : V → V → V) :
    IsClassRecursionSolution E P G (classRecursion E P h G) :=
  fun _ hx => classRecursion_equation h G hx

/-- **Source:** Jech, Chapter 6, uniqueness in Theorem 6.11, p. 68.
**Statement:** Two recursive class solutions agree on the carrier.
**Proof:** Class induction identifies their predecessor graphs and then
their outputs under the common rule.
**Formalization:** No agreement outside P is asserted or needed. -/
theorem class_recursion_unique {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) {G : V → V → V} {F H : V → V}
    (hF : IsClassRecursionSolution E P G F)
    (hH : IsClassRecursionSolution E P G H) {x : V} (hx : P x) : F x = H x := by
  apply h.induction (fun a => F a = H a) _ hx
  intro a ha ih
  rw [hF a ha, hH a ha]
  apply congrArg (G a)
  apply graph_congr_on
  intro y hy
  obtain ⟨hyP, hya⟩ := (mem_classPredecessors h.setLike ha).mp hy
  exact ih y hyP hya

/-- **Source:** Jech, Chapter 6, Theorem 6.11, p. 68.
**Statement:** Every rule has a recursive class solution, unique at all
carrier points. **Proof:** Use the constructed assignment and the
preceding uniqueness theorem. **Formalization:** Unique existence is
spelled out with domain-restricted equality of external assignments. -/
theorem class_recursion_exists_unique {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) (G : V → V → V) :
    ∃ F : V → V, IsClassRecursionSolution E P G F ∧
      ∀ H : V → V, IsClassRecursionSolution E P G H → ∀ x, P x → H x = F x :=
  ⟨classRecursion E P h G, classRecursion_solution h G,
    fun _ hH _ hx => class_recursion_unique h hH (classRecursion_solution h G) hx⟩

/-- **Source:** Jech, Chapter 6, bounded histories in equation (6.10),
p. 68. **Statement:** The history supplied to a recursion step is a
function on exactly the predecessor set.
**Proof:** The graph constructor has its prescribed domain and is functional.
**Formalization:** Both claims concern one actual object of V. -/
theorem classRecursion_history_function {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) (G : V → V → V) (x : V) :
    IsFunctionOn (graph (classPredecessors E P x) (classRecursion E P h G))
      (classPredecessors E P x) :=
  ⟨graph_isFunction _ _, dom_graph _ _⟩

/-- **Source:** Jech, Chapter 6, note after Theorem 6.11, p. 68.
**Statement:** For a rule depending only on the history, points with
equal predecessor extensions receive equal values.
**Proof:** Their internal history graphs are equal, so the rule returns
the same result. **Formalization:** Both points lie in the carrier. -/
theorem classRecursion_eq_of_predecessors_eq {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) (G : V → V) {x y : V} (hx : P x) (hy : P y)
    (he : classPredecessors E P x = classPredecessors E P y) :
    classRecursion E P h (fun _ s => G s) x =
      classRecursion E P h (fun _ s => G s) y := by
  rw [classRecursion_equation h _ hx, classRecursion_equation h _ hy, he]

/-!
## Actual local solutions and compatibility

A subset $A$ of $P$ is **closed under predecessors** when, for each
$x\in A$, all predecessors of $x$ in $P$ also belong to $A$. On such
a domain, a class history is the same graph as the restriction of the
local solution: no needed predecessor is missing.

Every point $x\in P$ belongs to such a set domain, namely
$\{x\}\cup T$, where $T$ is its predecessor closure from Lemma 6.9.
This realizes the local set-functions in the book's recursion proof,
and shows why merely declaring an external recursive function would
leave a genuine part of the construction unaccounted for.
-/

/-- **Source:** Jech, Chapter 6, local solutions in Theorems 6.5 and
6.11, pp. 66, 68. **Definition:** An internal domain is closed under the
carrier predecessors of each of its members.
**Rationale:** Its local histories then contain every required dependency.
**Formalization:** The domain is a V-set; P remains a class predicate. -/
def IsPredecessorClosed (E : V → V → Prop) (P : V → Prop) (A : V) : Prop :=
  ∀ x, x ∈ˢ A → ∀ y, P y → E y x → y ∈ˢ A

/-- **Source:** Jech, Chapter 6, local-function proof of class recursion,
pp. 66, 68. **Statement:** On a predecessor-closed internal domain, the
class predecessor set equals the relation's initial segment in that domain.
**Proof:** Closure supplies the forward carrier inclusion; membership of
the domain supplies the reverse class inclusion.
**Formalization:** Both histories consequently have the same actual set domain. -/
theorem classPredecessors_eq_initialSegment {E : V → V → Prop} {P : V → Prop}
    (h : IsSetLikeOn E P) {A x : V} (hA : ∀ y, y ∈ˢ A → P y)
    (hclosed : IsPredecessorClosed E P A) (hx : x ∈ˢ A) :
    classPredecessors E P x = initialSegment E A x := by
  apply ext
  intro y
  rw [mem_classPredecessors h (hA x hx), mem_initialSegment]
  exact ⟨fun hy => ⟨hclosed x hx y hy.1 hy.2, hy.2⟩,
    fun hy => ⟨hA y hy.1, hy.2⟩⟩

/-- **Source:** Jech, Chapter 6, local solutions in Theorem 6.11,
p. 68. **Statement:** Restricting the class assignment to a predecessor-
closed set gives a solution of the full bounded recursion specification.
**Proof:** Graph evaluation gives the class value, and closure identifies
the class history with the graph's internal restriction.
**Formalization:** Includes functionality, exact domain, and every recurrence. -/
theorem classRecursion_on_closed_set {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) (G : V → V → V) {A : V}
    (hA : ∀ x, x ∈ˢ A → P x) (hclosed : IsPredecessorClosed E P A) :
    IsWellFoundedRecursionSolution E G A (graph A (classRecursion E P h G)) := by
  refine ⟨graph_isFunction _ _, dom_graph _ _, ?_⟩
  intro x hx
  rw [value_graph_on _ _ hx, classRecursion_equation h G (hA x hx),
    restrict_graph_subset (initialSegment_subset E A x),
    classPredecessors_eq_initialSegment h.setLike hA hclosed hx]

/-- **Source:** Jech, Chapter 6, compatibility of local recursive
functions, pp. 66, 68. **Statement:** Every bounded solution on a
predecessor-closed domain equals the restriction of the class solution.
**Proof:** The relation is well-founded on the internal domain; bounded
recursion uniqueness compares the two exact specifications.
**Formalization:** Equality is equality of actual set-coded function graphs. -/
theorem bounded_solution_eq_class_graph {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) {G : V → V → V} {A f : V}
    (hA : ∀ x, x ∈ˢ A → P x) (hclosed : IsPredecessorClosed E P A)
    (hf : IsWellFoundedRecursionSolution E G A f) :
    f = graph A (classRecursion E P h G) := by
  have hset : IsWellFoundedOn E A :=
    fun X hX hne => h.minimal X (fun x hx => hA x (hX x hx)) hne
  exact wellFounded_recursion_solution_unique hset hf
    (classRecursion_on_closed_set h G hA hclosed)

/-- **Source:** Jech, Chapter 6, existence of bounded local domains in
class recursion, pp. 66–68. **Statement:** Every carrier point lies in
an internal predecessor-closed subset of the class.
**Proof:** Adjoin the point to its finite predecessor closure.
**Formalization:** This is a genuine bounded-set existence theorem and
uses set-likeness rather than a type-level substitute for the domain. -/
theorem predecessor_closed_set_exists {E : V → V → Prop} {P : V → Prop}
    (h : IsSetLikeOn E P) {x : V} (hx : P x) :
    ∃ A : V, x ∈ˢ A ∧ (∀ y, y ∈ˢ A → P y) ∧ IsPredecessorClosed E P A := by
  let A := binUnion (sing x) (predecessorClosure E P x)
  refine ⟨A, mem_binUnion.mpr (Or.inl (mem_sing.mpr rfl)), ?_, ?_⟩
  · intro y hy
    rcases mem_binUnion.mp hy with hy | hy
    · exact (mem_sing.mp hy).symm ▸ hx
    · exact predecessorClosure_subset_class h hx y hy
  · intro y hy z hz hzy
    apply mem_binUnion.mpr
    apply Or.inr
    rcases mem_binUnion.mp hy with hy | hy
    · have hyx := mem_sing.mp hy
      subst y
      exact classPredecessors_subset_closure E P x z
        ((mem_classPredecessors h hx).mpr ⟨hz, hzy⟩)
    · exact predecessorClosure_closed h hx hy hz hzy

/-- **Source:** Jech, Chapter 6, local-function construction for Theorem
6.11, p. 68. **Statement:** Around each carrier point there is an actual
closed set domain and an internal recursive solution with the class value
at that point. **Proof:** Use the predecessor-closed set just constructed
and the graph of the class assignment on it.
**Formalization:** Supplies the local set-function witnesses in full. -/
theorem classRecursion_local_solution {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) (G : V → V → V) {x : V} (hx : P x) :
    ∃ A f : V, x ∈ˢ A ∧ (∀ y, y ∈ˢ A → P y) ∧
      IsPredecessorClosed E P A ∧ IsWellFoundedRecursionSolution E G A f ∧
      value f x = classRecursion E P h G x := by
  obtain ⟨A, hxA, hA, hclosed⟩ := predecessor_closed_set_exists h.setLike hx
  exact ⟨A, graph A (classRecursion E P h G), hxA, hA, hclosed,
    classRecursion_on_closed_set h G hA hclosed, value_graph_on A _ hxA⟩

/-- **Source:** Jech, Chapter 6, compatibility in the recursion proof,
pp. 66, 68. **Statement:** Local recursive solutions on two closed
domains agree at every common input.
**Proof:** Each equals the restriction of the same class assignment.
**Formalization:** The domains need not be nested or equal. -/
theorem local_recursion_compatible {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) {G : V → V → V} {A B f g x : V}
    (hA : ∀ y, y ∈ˢ A → P y) (hB : ∀ y, y ∈ˢ B → P y)
    (hcA : IsPredecessorClosed E P A) (hcB : IsPredecessorClosed E P B)
    (hf : IsWellFoundedRecursionSolution E G A f)
    (hg : IsWellFoundedRecursionSolution E G B g)
    (hxA : x ∈ˢ A) (hxB : x ∈ˢ B) : value f x = value g x := by
  rw [bounded_solution_eq_class_graph h hA hcA hf,
    bounded_solution_eq_class_graph h hB hcB hg,
    value_graph_on _ _ hxA, value_graph_on _ _ hxB]

end Jech.Chapter06
