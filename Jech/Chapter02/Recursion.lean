import Jech.Chapter02.Limits

/-!
# Transfinite recursion

## A sequence contains its earlier history

A **transfinite sequence of length $\theta$** is a function whose domain
is the ordinal $\theta$. Its value at $\alpha<\theta$ is written
$a_\alpha$. Since an ordinal is the set of its predecessors, the
restriction $f\mathbin{\upharpoonright}\alpha$ is exactly the sequence
of values already assigned before stage $\alpha$.

Recursion prescribes a rule for producing the next value from that entire
earlier sequence. Given a class operation $G$, we seek

$$a_\alpha=G(\langle a_\xi:\xi<\alpha\rangle).$$

This includes ordinary successor recursion but is more flexible. At a limit
stage there need not be a last previously assigned value; the rule receives
the whole earlier graph. At zero its input is the empty function.

The argument first constructs a sequence on each fixed ordinal domain.
We then prove that these bounded constructions agree on overlaps, which
allows them to define one class function on all ordinals. At no point do
we form a set of all ordinals or a set containing the entire global graph.
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 2, transfinite sequences and recursion,
pp. 21–22. **Definition:** A solution on `A` is a set-coded function with
domain exactly `A`, whose value at each stage is obtained by applying the
rule to its earlier restriction. **Rationale:** This states the complete
recursive specification, including its domain. **Formalization:** `G` is
an external semantic operation; formula-definable class operations are
included. No set-coded function on all sets is asserted. -/
def IsRecursionSolution (G : V → V) (A f : V) : Prop :=
  IsFunction f ∧ dom f = A ∧
    ∀ a, a ∈ˢ A → value f a = G (restrict f a)

/-!
### Restricting a history

Two elementary graph facts make the recursive equation precise. The graph
of an assignment on $A$, restricted to $B\subseteq A$, is the graph of
the same assignment on $B$. Also, if $C\subseteq B$, restricting first
to $B$ and then to $C$ is the same as restricting directly to $C$.

<details class="proof" markdown="1">
<summary>Proof of the restriction facts</summary>

A pair survives restriction precisely when its first coordinate belongs
to the restricting set. Thus the restricted graph of an assignment has
exactly the pairs $(x,F(x))$ with $x\in B$. For nested restrictions,
the two membership tests on the first coordinate reduce to membership in
$C$, because $C\subseteq B$.

</details>
-/

/-- **Source:** Jech, Chapter 2, sequence restrictions in the recursion
theorem, pp. 21–22. **Statement:** A constructed graph evaluates to its
assigned value on its domain. **Proof:** Its characteristic pair belongs
to the graph. **Formalization:** Reuses Chapter 1's untagged evaluation. -/
theorem value_graph_on (A : V) (F : V → V) {x : V} (hx : x ∈ˢ A) :
    value (graph A F) x = F x :=
  value_eq_of_pair (graph_isFunction A F) (kpair_mem_graph.mpr ⟨hx, rfl⟩)

/-- **Source:** Jech, Chapter 2, extensionality of sequence assignments,
pp. 21–22. **Statement:** Assignments agreeing on a carrier have the same
set-coded graph there. **Proof:** Replacement images have the same assigned
ordered pairs. **Formalization:** Values outside the carrier are irrelevant. -/
theorem graph_congr_on {A : V} {F H : V → V}
    (h : ∀ x, x ∈ˢ A → F x = H x) : graph A F = graph A H := by
  apply image_congr
  intro x hx
  rw [h x hx]

/-- **Source:** Jech, Chapter 2, restriction of a sequence to a shorter
domain, pp. 21–22. **Statement:** Restricting a graph to a subset gives
the graph of the same assignment on that subset. **Proof:** Compare its
ordered-pair membership conditions. **Formalization:** The subset
hypothesis ensures no new inputs are introduced. -/
theorem restrict_graph_subset {A B : V} (hBA : B ⊆ˢ A) (F : V → V) :
    restrict (graph A F) B = graph B F := by
  apply ext
  intro p
  constructor
  · intro hp
    have hpG := (mem_sep.mp hp).1
    obtain ⟨x, _, rfl⟩ := mem_graph.mp hpG
    exact kpair_mem_graph.mpr ⟨(kpair_mem_restrict.mp hp).2, rfl⟩
  · intro hp
    obtain ⟨x, hx, rfl⟩ := mem_graph.mp hp
    exact kpair_mem_restrict.mpr ⟨kpair_mem_graph.mpr ⟨hBA x hx, rfl⟩, hx⟩

/-- **Source:** Jech, Chapter 2, nested earlier histories in Theorem 2.15,
p. 22. **Statement:** Restriction to a subset of the domain has exactly
that subset as its domain. **Proof:** The general intersection formula
reduces to the smaller set. **Formalization:** Functionality is not needed. -/
theorem dom_restrict_eq_of_subset {f B : V} (hB : B ⊆ˢ dom f) :
    dom (restrict f B) = B := by
  apply ext
  intro x
  constructor
  · intro hx
    exact (mem_dom_restrict.mp hx).2
  · intro hx
    exact mem_dom_restrict.mpr ⟨hB x hx, hx⟩

/-- **Source:** Jech, Chapter 2, nested earlier histories in Theorem 2.15,
p. 22. **Statement:** Two successive restrictions reduce to the smaller
restricting set. **Proof:** Membership in the smaller set implies the
first restriction's condition as well. **Formalization:** Valid for
arbitrary set graphs, independently of functionality. -/
theorem restrict_restrict_subset (f : V) {B C : V} (hCB : C ⊆ˢ B) :
    restrict (restrict f B) C = restrict f C := by
  apply ext
  intro p
  constructor
  · intro hp
    obtain ⟨hpB, hC⟩ := mem_sep.mp hp
    exact mem_sep.mpr ⟨(mem_sep.mp hpB).1, hC⟩
  · intro hp
    obtain ⟨hpf, x, y, he, hxC⟩ := mem_sep.mp hp
    exact mem_sep.mpr ⟨mem_sep.mpr ⟨hpf, x, y, he, hCB x hxC⟩,
      x, y, he, hxC⟩

/-!
## Existence on a fixed ordinal

**Bounded form of Theorem 2.15.** For every ordinal $\theta$ and every
class operation $G$, there is exactly one function $f$ with domain
$\theta$ satisfying

$$f(\alpha)=G(f\mathbin{\upharpoonright}\alpha)
\qquad(\alpha<\theta).$$

We first establish existence. The uniqueness argument follows separately.
There is no assumption that the outputs are ordinals or that they lie in
a previously fixed common set.

<details class="proof" markdown="1">
<summary>Proof of bounded existence</summary>

Membership well-orders $\theta$. At stage $\alpha$, suppose values have
already been assigned at all $\xi\in\alpha$. Replacement forms the
graph of those earlier assignments on the set $\alpha$. Apply $G$ to
that graph to obtain the value at $\alpha$. Well-founded recursion on
the members of $\theta$ constructs the assignment. A final application
of the graph construction turns the assignment on $\theta$ into a
single set-coded function.

The earlier graph used in the recursive step is exactly the restriction
of this final graph to $\alpha$, by the restriction identities above.
Thus the constructed function satisfies the stated equation.

The implementation uses Lean's well-founded recursion after proving that
the book's least-element property yields the required well-foundedness.
This is a semantic implementation of the recursion argument. It is not
an appeal to global Regularity or to a larger universe containing all
possible intermediate values.

</details>
-/

private noncomputable def recursionStep (G : V → V) {A : V} (hA : IsOrdinal A)
    (a : {a : V // a ∈ˢ A})
    (previous : ∀ b : {b : V // b ∈ˢ A}, b.val ∈ˢ a.val → V) : V := by
  classical
  exact G (graph a.val (fun x => if hx : x ∈ˢ a.val then
    previous ⟨x, hA.transitive a.val x a.property hx⟩ hx else empty))

private noncomputable def recursiveValue (G : V → V) {A : V} (hA : IsOrdinal A) :
    {a : V // a ∈ˢ A} → V :=
  hA.wellOrder.wellFounded.fix (recursionStep G hA)

private noncomputable def recursionAssignment (G : V → V) {A : V}
    (hA : IsOrdinal A) (a : V) : V := by
  classical
  exact if ha : a ∈ˢ A then recursiveValue G hA ⟨a, ha⟩ else empty

/-- **Source:** Jech, Chapter 2, bounded recursion preceding Theorem 2.15,
pp. 21–22. **Definition:** The recursive sequence on an ordinal is the
set graph of the well-founded recursive assignment. **Rationale:** The
result is an internal function, not merely an external assignment.
**Formalization:** Lean's well-founded recursion is used only after the
carrier's well-order has been proved. **Axiom note:** The existing graph
bridge uses semantic Replacement to collect the values into a set. -/
noncomputable def recursionSequence (G : V → V) {A : V} (hA : IsOrdinal A) : V :=
  graph A (recursionAssignment G hA)

private theorem recursiveValue_eq (G : V → V) {A : V} (hA : IsOrdinal A)
    (a : {a : V // a ∈ˢ A}) :
    recursiveValue G hA a = G (graph a.val (recursionAssignment G hA)) := by
  classical
  rw [recursiveValue, WellFounded.fix_eq]
  unfold recursionStep
  apply congrArg G
  apply graph_congr_on
  intro x hx
  unfold recursionAssignment
  rw [dite_eq_left hx, dite_eq_left (hA.transitive a.val x a.property hx)]
  rfl

/-- **Source:** Jech, Chapter 2, bounded recursion preceding Theorem 2.15,
pp. 21–22. **Statement:** The constructed recursive graph is a function.
**Proof:** Every graph of an assignment is single-valued.
**Formalization:** Reuses the Chapter 1 graph theorem. -/
theorem recursionSequence_isFunction (G : V → V) {A : V} (hA : IsOrdinal A) :
    IsFunction (recursionSequence G hA) := graph_isFunction A _

/-- **Source:** Jech, Chapter 2, bounded recursion preceding Theorem 2.15,
pp. 21–22. **Statement:** The constructed sequence has the prescribed
ordinal as its domain. **Proof:** Its graph includes exactly one pair
at every carrier member. **Formalization:** Domain equality is internal. -/
theorem dom_recursionSequence (G : V → V) {A : V} (hA : IsOrdinal A) :
    dom (recursionSequence G hA) = A := dom_graph A _

/-- **Source:** Jech, Chapter 2, recursive equation in Theorem 2.15, p. 22.
**Statement:** At every stage of its domain the sequence applies the rule
to its earlier restriction. **Proof:** Unfold the well-founded recursion
equation and identify its earlier graph with a restriction.
**Formalization:** Inputs of the recursive call are actual predecessor
ordinals, justified by transitivity of the domain. -/
theorem recursionSequence_equation (G : V → V) {A a : V}
    (hA : IsOrdinal A) (ha : a ∈ˢ A) :
    value (recursionSequence G hA) a = G (restrict (recursionSequence G hA) a) := by
  classical
  unfold recursionSequence
  rw [value_graph_on A _ ha, recursionAssignment, dite_eq_left ha]
  rw [recursiveValue_eq]
  rw [restrict_graph_subset (hA.subset_of_mem ha)]

/-- **Source:** Jech, Chapter 2, bounded recursion preceding Theorem 2.15,
pp. 21–22. **Statement:** The constructed graph satisfies the complete
recursive specification. **Proof:** Combine functionality, domain, and
the recursive equation. **Formalization:** Packages the three exact claims. -/
theorem recursionSequence_solution (G : V → V) {A : V} (hA : IsOrdinal A) :
    IsRecursionSolution G A (recursionSequence G hA) :=
  ⟨recursionSequence_isFunction G hA, dom_recursionSequence G hA,
    fun _ ha => recursionSequence_equation G hA ha⟩

/-!
### Why the sequence is unique

<details class="proof" markdown="1">
<summary>Proof of bounded uniqueness</summary>

Let $f$ and $g$ be two solutions on the same ordinal $\theta$.
Induct on $\alpha<\theta$. If their values agree at all earlier
indices, then their restrictions to $\alpha$ have the same domain
and the same values, and so are equal as function graphs. Both values
at $\alpha$ are obtained by applying the same operation $G$ to that
common graph. They therefore agree at $\alpha$ as well.

Induction gives agreement throughout the domain. Function extensionality
then identifies the two set-coded sequences.

</details>
-/

/-- **Source:** Jech, Chapter 2, proof of Theorem 2.15, p. 22, uniqueness
of a recursively defined sequence. **Statement:** Two recursive solutions
on the same ordinal domain are equal. **Proof:** Induction identifies
earlier restrictions, then the next values. **Formalization:** Equality is
proved for internal function graphs, not only pointwise assignments. -/
theorem recursion_solution_unique {G : V → V} {A f g : V}
    (hA : IsOrdinal A) (hf : IsRecursionSolution G A f)
    (hg : IsRecursionSolution G A g) : f = g := by
  apply function_ext hf.1 hg.1 (hf.2.1.trans hg.2.1.symm)
  intro x hx
  have hxA : x ∈ˢ A := hf.2.1 ▸ hx
  apply hA.wellOrder.induction (fun a => value f a = value g a) _ hxA
  intro a ha ih
  rw [hf.2.2 a ha, hg.2.2 a ha]
  apply congrArg G
  apply function_ext (restrict_isFunction hf.1 a) (restrict_isFunction hg.1 a)
  · rw [dom_restrict, dom_restrict, hf.2.1, hg.2.1]
  · intro y hy
    obtain ⟨hyf, hya⟩ := mem_dom_restrict.mp hy
    have hyA : y ∈ˢ A := hf.2.1 ▸ hyf
    have hyg : y ∈ˢ dom g := hg.2.1.symm ▸ hyA
    rw [value_restrict hf.1 hyf hya, value_restrict hg.1 hyg hya]
    exact ih y hyA hya

/-- **Source:** Jech, Chapter 2, bounded transfinite recursion, pp. 21–22.
**Statement:** Every rule has exactly one recursive solution on each
ordinal domain. **Proof:** Use the constructed sequence and the uniqueness
theorem. **Formalization:** Unique existence is written explicitly because
the pinned Lean core has no `ExistsUnique` notation. -/
theorem bounded_recursion_exists_unique (G : V → V) {A : V} (hA : IsOrdinal A) :
    ∃ f, IsRecursionSolution G A f ∧ ∀ g, IsRecursionSolution G A g → g = f :=
  ⟨recursionSequence G hA, recursionSequence_solution G hA,
    fun _ hg => recursion_solution_unique hA hg (recursionSequence_solution G hA)⟩


/-!
## Compatible bounded solutions

A recursive construction on a longer ordinal cannot change values already
constructed on a shorter one. More precisely, if $\beta\subseteq\theta$,
then restricting the solution on $\theta$ to $\beta$ gives the solution
on $\beta$.

<details class="proof" markdown="1">
<summary>Proof of compatibility</summary>

The restriction is a function with domain $\beta$. At a stage
$\alpha\in\beta$, it has the same value as the original solution.
Its earlier history is also unchanged: transitivity gives
$\alpha\subseteq\beta$, so the nested restriction to $\alpha$
reduces to the original restriction to $\alpha$. Thus the restricted
function satisfies the recursive equation on $\beta$. Uniqueness on
that domain identifies it with the solution constructed there.

</details>
-/

/-- **Source:** Jech, Chapter 2, compatible recursive sequences in the
proof of Theorem 2.15, p. 22. **Statement:** Restricting a recursive
solution to an ordinal subset yields a solution on that smaller ordinal.
**Proof:** Restriction preserves values, and transitivity identifies
nested earlier histories. **Formalization:** The larger domain need not
be assumed ordinal once its solution and the subset inclusion are given. -/
theorem recursion_solution_restrict {G : V → V} {A B f : V}
    (hB : IsOrdinal B) (hBA : B ⊆ˢ A) (hf : IsRecursionSolution G A f) :
    IsRecursionSolution G B (restrict f B) := by
  refine ⟨restrict_isFunction hf.1 B, ?_, ?_⟩
  · apply dom_restrict_eq_of_subset
    intro x hx
    exact hf.2.1.symm ▸ hBA x hx
  · intro a ha
    have had : a ∈ˢ dom f := hf.2.1.symm ▸ hBA a ha
    rw [value_restrict hf.1 had ha, hf.2.2 a (hBA a ha)]
    rw [restrict_restrict_subset f (hB.subset_of_mem ha)]

/-- **Source:** Jech, Chapter 2, proof of Theorem 2.15, p. 22.
**Statement:** The constructed bounded sequences agree under restriction
from a larger ordinal to a smaller one. **Proof:** Both restricted and
independently constructed graphs solve the same bounded problem.
**Formalization:** Uniqueness removes dependence on the chosen domain bound. -/
theorem recursionSequence_restrict (G : V → V) {A B : V}
    (hA : IsOrdinal A) (hB : IsOrdinal B) (hBA : B ⊆ˢ A) :
    restrict (recursionSequence G hA) B = recursionSequence G hB :=
  recursion_solution_unique hB
    (recursion_solution_restrict hB hBA (recursionSequence_solution G hA))
    (recursionSequence_solution G hB)

/-- **Source:** Jech, Chapter 2, equation (2.6) in Theorem 2.15, p. 22.
**Definition:** The canonical history at an ordinal is its unique bounded
recursive solution. **Rationale:** This packages all bounded histories
as an external operation without making their collection a set.
**Formalization:** At a nonordinal input it is the empty set; those values
are outside the theorem's stated domain. -/
noncomputable def canonicalSequence (G : V → V) (A : V) : V := by
  classical
  exact if hA : IsOrdinal A then recursionSequence G hA else empty

/-- **Source:** Jech, Chapter 2, equation (2.6), p. 22.
**Statement:** On an ordinal input the canonical history is its constructed
bounded solution. **Proof:** Select the ordinal branch of its definition.
**Formalization:** Proof irrelevance makes the ordinal witness immaterial. -/
theorem canonicalSequence_eq (G : V → V) {A : V} (hA : IsOrdinal A) :
    canonicalSequence G A = recursionSequence G hA := by
  unfold canonicalSequence
  rw [dite_eq_left hA]

/-- **Source:** Jech, Chapter 2, equation (2.6), p. 22.
**Statement:** The canonical history solves the bounded recursion problem.
**Proof:** It is the already verified bounded sequence.
**Formalization:** Its function and exact domain conditions are retained. -/
theorem canonicalSequence_solution (G : V → V) {A : V} (hA : IsOrdinal A) :
    IsRecursionSolution G A (canonicalSequence G A) := by
  rw [canonicalSequence_eq G hA]
  exact recursionSequence_solution G hA

/-- **Source:** Jech, Chapter 2, compatible histories in Theorem 2.15,
p. 22. **Statement:** Canonical ordinal histories restrict to the canonical
history on every smaller ordinal. **Proof:** Apply compatibility of the
bounded constructions. **Formalization:** This is an equality of set graphs. -/
theorem canonicalSequence_restrict (G : V → V) {A B : V}
    (hA : IsOrdinal A) (hB : IsOrdinal B) (hBA : B ⊆ˢ A) :
    restrict (canonicalSequence G A) B = canonicalSequence G B := by
  rw [canonicalSequence_eq G hA, canonicalSequence_eq G hB]
  exact recursionSequence_restrict G hA hB hBA

/-!
## The class function on all ordinals

**Theorem 2.15 (Transfinite Recursion).** Given a class operation $G$
on sets, there is a unique class function $F$ on the ordinals such that

$$F(\alpha)=G(F\mathbin{\upharpoonright}\alpha)$$

for every ordinal $\alpha$.

Here $F\mathbin{\upharpoonright}\alpha$ is a set-coded function.
Replacement ensures that collecting the earlier values on the set
$\alpha$ produces a set even though the domain of the full class function
is proper. Uniqueness concerns ordinal inputs; nothing is prescribed at
nonordinals.

<details class="proof" markdown="1">
<summary>Proof</summary>

Let $f_\alpha$ be the unique bounded solution on $\alpha$ and put
$F(\alpha)=G(f_\alpha)$. For $\xi\in\alpha$, compatibility gives
$f_\alpha\mathbin{\upharpoonright}\xi=f_\xi$. Consequently the
recursion equation for $f_\alpha$ says

$$f_\alpha(\xi)=G(f_\xi)=F(\xi).$$

Thus $f_\alpha$ is exactly the restriction of $F$ to $\alpha$, proving
the claimed equation for $F$.

If another class function satisfies the same equation, transfinite
induction identifies the two functions. At stage $\alpha$, the induction
hypothesis identifies their entire earlier graphs, and applying $G$
then identifies their values at $\alpha$.

</details>

The book's equation (2.6) expresses the construction without naming a
canonical history: $F(\alpha)=x$ precisely when some recursively correct
$\alpha$-sequence $f$ satisfies $x=G(f)$. Bounded uniqueness shows that
this description yields the same class function. The formal theorem
below records that equivalence as well as the recursive equation.
-/

/-- **Source:** Jech, Chapter 2, Theorem 2.15 and equation (2.6), p. 22.
**Definition:** The class-recursive value at an ordinal is the rule applied
to its canonical earlier history. **Rationale:** Compatible bounded
histories define a single operation on all ordinals.
**Formalization:** This external assignment represents the class function;
its behavior at nonordinals is deliberately outside the specification. -/
noncomputable def ordinalRecursion (G : V → V) (a : V) : V :=
  G (canonicalSequence G a)

/-- **Source:** Jech, Chapter 2, proof of Theorem 2.15, p. 22.
**Statement:** The canonical history on an ordinal is exactly the graph
of the global recursive assignment on that ordinal.
**Proof:** Compatibility of bounded solutions identifies their values.
**Formalization:** The global assignment is restricted to an actual set
before its graph is formed. **Axiom note:** This is the Replacement step
that makes each earlier history a set. -/
theorem canonicalSequence_eq_graph (G : V → V) {A : V} (hA : IsOrdinal A) :
    canonicalSequence G A = graph A (ordinalRecursion G) := by
  have hs := canonicalSequence_solution G hA
  apply function_ext hs.1 (graph_isFunction A _) (hs.2.1.trans (dom_graph A _).symm)
  intro a ha
  have haA : a ∈ˢ A := hs.2.1 ▸ ha
  rw [hs.2.2 a haA, value_graph_on A _ haA]
  unfold ordinalRecursion
  rw [canonicalSequence_restrict G hA (hA.mem haA) (hA.subset_of_mem haA)]

/-- **Source:** Jech, Chapter 2, Theorem 2.15, p. 22.
**Statement:** The global recursive assignment satisfies its defining
class recursion equation at every ordinal.
**Proof:** Its canonical history is the set-coded graph of all earlier
values. **Formalization:** The restriction of a class assignment is
represented by the Chapter 1 graph construction. -/
theorem ordinalRecursion_equation (G : V → V) {a : V} (ha : IsOrdinal a) :
    ordinalRecursion G a = G (graph a (ordinalRecursion G)) := by
  change G (canonicalSequence G a) = G (graph a (ordinalRecursion G))
  rw [canonicalSequence_eq_graph G ha]

/-- **Source:** Jech, Chapter 2, uniqueness clause of Theorem 2.15, p. 22.
**Statement:** Two class assignments satisfying the recursive equation
agree on every ordinal. **Proof:** Transfinite induction identifies the
previous graphs and hence their images under the same rule.
**Formalization:** Uniqueness is correctly restricted to the ordinal domain. -/
theorem ordinal_recursion_unique {G F H : V → V}
    (hF : ∀ a, IsOrdinal a → F a = G (graph a F))
    (hH : ∀ a, IsOrdinal a → H a = G (graph a H)) :
    ∀ a, IsOrdinal a → F a = H a := by
  apply ordinal_induction (fun a => F a = H a)
  intro a ha ih
  rw [hF a ha, hH a ha]
  apply congrArg G
  exact graph_congr_on ih

/-- **Source:** Jech, Chapter 2, Theorem 2.15, p. 22.
**Statement:** There exists a class-recursive assignment and it is unique
on ordinal inputs. **Proof:** Use `ordinalRecursion` for existence and
transfinite induction for uniqueness. **Formalization:** External total
assignments represent class functions; agreement is asserted exactly on
Ord, without an incorrect uniqueness claim at nonordinal arguments. -/
theorem transfinite_recursion_exists_unique (G : V → V) :
    ∃ F : V → V, (∀ a, IsOrdinal a → F a = G (graph a F)) ∧
      ∀ H : V → V, (∀ a, IsOrdinal a → H a = G (graph a H)) →
        ∀ a, IsOrdinal a → H a = F a := by
  refine ⟨ordinalRecursion G, fun a ha => ordinalRecursion_equation G ha, ?_⟩
  intro H hH
  exact ordinal_recursion_unique hH (fun a ha => ordinalRecursion_equation G ha)

/-- **Source:** Jech, Chapter 2, equation (2.6), p. 22.
**Statement:** A class-recursive value is exactly the result of applying
the rule to a bounded history satisfying all earlier recursive equations.
**Proof:** Existence uses the canonical history; bounded uniqueness
identifies any other witness with it. **Formalization:** Both conditions
in the printed definition, recursive correctness and the next value,
are represented explicitly. -/
theorem ordinalRecursion_eq_iff (G : V → V) {a x : V} (ha : IsOrdinal a) :
    ordinalRecursion G a = x ↔
      ∃ f, IsRecursionSolution G a f ∧ x = G f := by
  constructor
  · intro hx
    exact ⟨canonicalSequence G a, canonicalSequence_solution G ha, hx.symm⟩
  · rintro ⟨f, hf, rfl⟩
    apply congrArg G
    exact recursion_solution_unique ha (canonicalSequence_solution G ha) hf

/-!
## Recursion with values in a prescribed set

Sometimes the construction must remain inside a fixed set $X$. For example,
a recursion may build a sequence of subsets of an already specified set.
The rule only needs to be defined on histories of the lengths that can
actually occur, and it must return a member of $X$ from every such history.

**Corollary 2.16.** Let $X$ be a set and $\theta$ an ordinal. Suppose
$G$ is a function whose domain is the set of all functions from some
$\alpha<\theta$ into $X$, and whose values belong to $X$. Then there
is a unique function $f:\theta\to X$ such that

$$f(\alpha)=G(f\mathbin{\upharpoonright}\alpha)
\qquad(\alpha<\theta).$$

The collection of allowed histories is a set. For each
$\alpha\in\theta$, Chapter 1 constructed the set $X^\alpha$ of all
functions from $\alpha$ to $X$. Replacement collects these function
spaces as $\alpha$ varies over $\theta$, and Union combines them into
one set of histories. In this corollary both the rule and the resulting
sequence are therefore ordinary set-coded functions.

<details class="proof" markdown="1">
<summary>Proof</summary>

Evaluate the given function $G$ on its domain, using the existing total
evaluation operation elsewhere. Bounded transfinite recursion constructs
a sequence $f$ on $\theta$. Inductively suppose that all values before
$\alpha$ belong to $X$. Then $f\mathbin{\upharpoonright}\alpha$
is a function from $\alpha$ to $X$, so it belongs to the stated domain
of $G$. The recursive equation and the range assumption on $G$ imply
that $f(\alpha)\in X$. Transfinite induction proves this at every
stage. Thus evaluation only encounters arguments in the rule's actual
domain. Uniqueness follows from bounded recursion uniqueness.

</details>
-/

/-- **Source:** Jech, Chapter 2, range preservation in Corollary 2.16,
p. 22. **Statement:** A bounded recursive solution takes values in `X`
if its rule maps every eligible earlier `X`-valued history into `X`.
**Proof:** Induction on the ordinal domain makes each earlier restriction
an `X`-valued function before the rule is applied. **Formalization:** This
intermediate lemma accepts an external rule and proves the entire
set-coded function-from assertion. -/
theorem recursion_solution_range {G : V → V} {A X f : V}
    (hA : IsOrdinal A) (hf : IsRecursionSolution G A f)
    (hclosed : ∀ a, a ∈ˢ A → ∀ s, IsFunctionFrom s a X → G s ∈ˢ X) :
    IsFunctionFrom f A X := by
  have hvalues : ∀ a, a ∈ˢ A → value f a ∈ˢ X := by
    intro a ha
    apply hA.wellOrder.induction (fun a => value f a ∈ˢ X) _ ha
    intro a ha ih
    rw [hf.2.2 a ha]
    apply hclosed a ha (restrict f a)
    refine ⟨restrict_isFunction hf.1 a, ?_, ?_⟩
    · apply dom_restrict_eq_of_subset
      intro x hx
      exact hf.2.1.symm ▸ hA.transitive a x ha hx
    · intro y hy
      obtain ⟨x, hxy⟩ := mem_ran.mp hy
      obtain ⟨hxf, hxa⟩ := kpair_mem_restrict.mp hxy
      rw [← value_eq_of_pair hf.1 hxf]
      exact ih x (hA.transitive a x ha hxa) hxa
  refine ⟨hf.1, hf.2.1, ?_⟩
  intro y hy
  obtain ⟨a, hay⟩ := mem_ran.mp hy
  have ha : a ∈ˢ A := hf.2.1 ▸ mem_dom.mpr ⟨y, hay⟩
  rw [← value_eq_of_pair hf.1 hay]
  exact hvalues a ha

/-- **Source:** Jech, Chapter 2, domain of the recursion rule in
Corollary 2.16, p. 22. **Definition:** `sequenceSpace X A` collects all
functions from a member of `A` into `X`. **Rationale:** When `A` is an
ordinal these are exactly the `X`-valued transfinite sequences of length
less than `A`. **Formalization:** Replacement is used through the existing
graph construction, followed by Range and Union. -/
noncomputable def sequenceSpace (X A : V) : V :=
  sUnion (ran (graph A (fun a => functionSet a X)))

/-- **Source:** Jech, Chapter 2, domain of the rule in Corollary 2.16,
p. 22. **Statement:** Membership in the sequence space means being an
`X`-valued function with domain some member of `A`. **Proof:** Unpack the
union of the range of the family of function spaces. **Formalization:**
The characterization applies to arbitrary carriers; the corollary supplies
the ordinal hypothesis. -/
theorem mem_sequenceSpace {X A f : V} :
    f ∈ˢ sequenceSpace X A ↔ ∃ a, a ∈ˢ A ∧ IsFunctionFrom f a X := by
  constructor
  · intro hf
    obtain ⟨F, hFR, hfF⟩ := mem_sUnion.mp hf
    obtain ⟨a, haF⟩ := mem_ran.mp hFR
    obtain ⟨ha, hF⟩ := kpair_mem_graph.mp haF
    exact ⟨a, ha, mem_functionSet.mp (hF ▸ hfF)⟩
  · rintro ⟨a, ha, hf⟩
    apply mem_sUnion.mpr
    refine ⟨functionSet a X, ?_, mem_functionSet.mpr hf⟩
    exact mem_ran.mpr ⟨a, kpair_mem_graph.mpr ⟨ha, rfl⟩⟩

/-- **Source:** Jech, Chapter 2, Corollary 2.16, p. 22.
**Statement:** A set-coded rule on all shorter `X`-valued histories,
with values in `X`, determines exactly one `X`-valued sequence on an
ordinal. **Proof:** Apply bounded recursion to evaluation of the rule,
prove range preservation by induction, and use bounded uniqueness.
**Formalization:** Both `G` and the resulting sequence are actual sets;
the domain of `G` is precisely the sequence space in the book. -/
theorem set_recursion_exists_unique {A X G : V} (hA : IsOrdinal A)
    (hG : IsFunctionFrom G (sequenceSpace X A) X) :
    ∃ f, IsFunctionFrom f A X ∧
      (∀ a, a ∈ˢ A → value f a = value G (restrict f a)) ∧
      ∀ g, IsFunctionFrom g A X →
        (∀ a, a ∈ˢ A → value g a = value G (restrict g a)) → g = f := by
  have hs := recursionSequence_solution (value G) hA
  refine ⟨recursionSequence (value G) hA, ?_, hs.2.2, ?_⟩
  · apply recursion_solution_range hA hs
    intro a ha s hsX
    have hsD : s ∈ˢ dom G :=
      hG.2.1.symm ▸ mem_sequenceSpace.mpr ⟨a, ha, hsX⟩
    exact hG.2.2 _ (value_mem_ran hG.1 hsD)
  · intro g hg hgeq
    exact recursion_solution_unique hA ⟨hg.1, hg.2.1, hgeq⟩ hs

end Jech.Chapter02
