import Jech.Chapter02.Recursion

/-!
# Well-founded relations

## Minimal elements without a linear order

A well-order does two jobs: it compares every pair of elements, and it
prevents a nonempty set from having no first member. Many recursive
constructions need only the second property. A dependency relation can
branch, leaving two inputs incomparable, while still allowing every value
to be determined from values at its predecessors.

Let $E$ be a binary relation on a set $P$. The relation is
**well-founded on $P$** if every nonempty subset $X$ of $P$ has an
$E$-minimal member. This means that some $a\in X$ has no $x\in X$
with $xEa$. The word minimal does not say that $a$ precedes all other
members of $X$. Neither linearity nor transitivity is required of $E$.

For example, a relation can describe the immediate dependencies in a
finite expression: a subexpression precedes the expression immediately
containing it. Different branches need not be comparable, and an indirect
dependency need not be an edge of the relation. The absence of a cycle
still lets us evaluate every subexpression before the expression that
uses it.

We continue to use a predicate for the relation and an actual set for its
carrier. Bounded Separation forms every predecessor set needed below.
The definition quantifies over all nonempty set subsets, exactly as in
the book. The connection to Lean's accessibility predicate is proved;
well-foundedness of the ambient membership relation is not assumed.
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 2, well-founded relations, p. 25.
**Definition:** Every nonempty subset of the carrier has an `E`-minimal
member. **Rationale:** This keeps the terminating-descent property of a
well-order without imposing comparability or transitivity.
**Formalization:** The subsets are internal sets and minimality is the
same predicate introduced for orders. -/
def IsWellFoundedOn (E : V → V → Prop) (P : V) : Prop :=
  ∀ X : V, X ⊆ˢ P → (∃ x, x ∈ˢ X) → ∃ a, IsMinimalIn E X a

/-- **Source:** Jech, Chapter 2, well-founded relations, p. 25.
**Statement:** Restricting the carrier preserves well-foundedness.
**Proof:** Every nonempty subset of the smaller carrier is also a subset
of the larger one. **Formalization:** No closure under predecessors is
required for this restriction of the relation. -/
theorem IsWellFoundedOn.mono {E : V → V → Prop} {P Q : V}
    (h : IsWellFoundedOn E P) (hQP : Q ⊆ˢ P) : IsWellFoundedOn E Q := by
  intro X hX hne
  exact h X (fun x hx => hQP x (hX x hx)) hne

/-- **Source:** Jech, Chapter 2, observation preceding Theorem 2.27, p. 25.
**Statement:** Every well-order is well-founded.
**Proof:** A least member is minimal, because opposite comparisons would
contradict the strict-order laws. **Formalization:** The conclusion uses
the exact subset-minimality definition, not an assumed accessibility fact. -/
theorem IsWellOrderOn.isWellFoundedOn {E : V → V → Prop} {P : V}
    (h : IsWellOrderOn E P) : IsWellFoundedOn E P := by
  intro X hX hne
  obtain ⟨a, ha, hleast⟩ := h.least X hX hne
  refine ⟨a, ha, ?_⟩
  intro x hx hxa
  rcases hleast x hx with rfl | hax
  · exact h.irrefl (hX x hx) hxa
  · exact h.toLinearOrderOn.toIsStrictOrderOn.asymm (hX a ha) (hX x hx) hax hxa

/-!
### The principle of well-founded induction

Suppose a property holds of $x$ whenever it holds of every predecessor
$yEx$ in $P$. Then it holds throughout $P$. This is **well-founded
induction**. It is often the most useful way to apply minimality: to
prove a universal assertion, assume the assertion at all dependencies
and prove it at the current element.

<details class="proof" markdown="1">
<summary>Proof of well-founded induction and the accessibility bridge</summary>

If the assertion failed anywhere, Separation would form its nonempty set
of counterexamples. Choose an $E$-minimal counterexample $a$. None of
its predecessors in $P$ is a counterexample, so the induction step proves
the assertion at $a$, a contradiction.

Lean expresses well-foundedness by accessibility: an element is accessible
when all its predecessors are accessible. Apply the induction principle
just proved to this assertion, on the type of members of $P$. The
accessibility constructor supplies the induction step. This gives the
precise bridge used by the recursion construction below. The argument
uses only the stated relation hypothesis and Separation, not Regularity.

</details>
-/

/-- **Source:** Jech, Chapter 2, minimal-counterexample arguments for
well-founded relations, p. 25. **Statement:** Any inhabited predicate on
the carrier has an `E`-minimal witness. **Proof:** Apply subset minimality
to its Separation subset. **Formalization:** Minimality is restricted to
witnesses of the predicate. -/
theorem IsWellFoundedOn.minimal_of_predicate {E : V → V → Prop} {P : V}
    (h : IsWellFoundedOn E P) (C : V → Prop)
    (hne : ∃ x, x ∈ˢ P ∧ C x) :
    ∃ a, a ∈ˢ P ∧ C a ∧ ∀ x, x ∈ˢ P → C x → ¬ E x a := by
  obtain ⟨x, hxP, hxC⟩ := hne
  obtain ⟨a, ha, hmin⟩ := h (sep P C) sep_subset
    ⟨x, mem_sep.mpr ⟨hxP, hxC⟩⟩
  obtain ⟨haP, haC⟩ := mem_sep.mp ha
  exact ⟨a, haP, haC, fun y hyP hyC => hmin y (mem_sep.mpr ⟨hyP, hyC⟩)⟩

/-- **Source:** Jech, Chapter 2, well-founded induction underlying
Theorem 2.27 and Exercise 2.15, pp. 25–26. **Statement:** A property
inherited from all predecessors holds on the whole carrier.
**Proof:** An `E`-minimal counterexample contradicts the induction step.
**Formalization:** No linearity or transitivity is imposed on `E`. -/
theorem IsWellFoundedOn.induction {E : V → V → Prop} {P : V}
    (h : IsWellFoundedOn E P) (C : V → Prop)
    (step : ∀ x, x ∈ˢ P → (∀ y, y ∈ˢ P → E y x → C y) → C x)
    {x : V} (hx : x ∈ˢ P) : C x := by
  classical
  apply Classical.byContradiction
  intro hbad
  obtain ⟨a, ha, haBad, hmin⟩ :=
    h.minimal_of_predicate (fun y => ¬ C y) ⟨x, hx, hbad⟩
  apply haBad
  apply step a ha
  intro y hy hya
  apply Classical.byContradiction
  intro hyBad
  exact hmin y hy hyBad hya

/-- **Source:** Jech, Chapter 2, well-founded recursion bridge for
Exercise 2.15, p. 26. **Statement:** The relation on the subtype of carrier
members is well-founded in Lean's accessibility sense.
**Proof:** Well-founded induction constructs accessibility at each member.
**Formalization:** This bridge is proved from subset minimality and does
not appeal to global Regularity. -/
theorem IsWellFoundedOn.wellFounded {E : V → V → Prop} {P : V}
    (h : IsWellFoundedOn E P) :
    WellFounded (fun x y : {z : V // z ∈ˢ P} => E x.val y.val) := by
  constructor
  intro x
  have ha : ∀ hx : x.val ∈ˢ P,
      Acc (fun a b : {z : V // z ∈ˢ P} => E a.val b.val) ⟨x.val, hx⟩ := by
    apply h.induction (fun y => ∀ hy : y ∈ˢ P,
      Acc (fun a b : {z : V // z ∈ˢ P} => E a.val b.val) ⟨y, hy⟩)
    · intro y hy ih hy'
      constructor
      intro z hzy
      exact ih z.val z.property hzy z.property
    · exact x.property
  exact ha x.property

/-!
## Exercise 2.14: an infinite descent is impossible

**Statement.** If $E$ is well-founded on $P$, there is no sequence
$(a_n:n\in\omega)$ of members of $P$ with

$$a_{n+1}Ea_n\qquad\text{for every }n\in\omega.$$

The sequence here is an actual function with domain the set $\omega$.
It need not be injective. Its range, however, is a nonempty set, so the
well-foundedness assumption applies directly to it.

<details class="proof" markdown="1">
<summary>Solution</summary>

Let $a_n$ be an $E$-minimal member of the range. The next value
$a_{n+1}$ is also in the range, and the descent assumption gives
$a_{n+1}Ea_n$. This contradicts minimality. There is no choice of an
infinite sequence in this proof: the proposed sequence is already given.

</details>
-/

/-- **Source:** Jech, Chapter 2, Exercise 2.14, p. 26.
**Statement:** A well-founded relation admits no descending set-coded
omega sequence in its carrier. **Proof:** An `E`-minimal member of the
sequence's range has a later predecessor in that same range.
**Formalization:** Quantifies over internal function graphs on omega;
no dependent-choice principle is used. -/
theorem IsWellFoundedOn.no_descending_sequence {E : V → V → Prop} {P : V}
    (h : IsWellFoundedOn E P) :
    ¬ ∃ f : V, IsFunctionFrom f omega P ∧
      ∀ n, n ∈ˢ omega → E (value f (vsucc n)) (value f n) := by
  intro hex
  obtain ⟨f, hf, hdesc⟩ := hex
  have hz : (empty : V) ∈ˢ dom f := hf.2.1.symm ▸ empty_mem_omega
  obtain ⟨a, ha, hmin⟩ := h (ran f) hf.2.2
    ⟨value f empty, value_mem_ran hf.1 hz⟩
  obtain ⟨n, hna⟩ := mem_ran.mp ha
  have hn : n ∈ˢ omega := hf.2.1 ▸ mem_dom.mpr ⟨a, hna⟩
  have hsn : vsucc n ∈ˢ dom f := hf.2.1.symm ▸ vsucc_mem_omega hn
  apply hmin (value f (vsucc n)) (value_mem_ran hf.1 hsn)
  rw [← value_eq_of_pair hf.1 hna]
  exact hdesc n hn

/-!
## Exercise 2.5: no descending sequence in a well-order

**Statement.** If $W$ is well-ordered, there is no sequence of elements
of $W$ with $a_0>a_1>a_2>\cdots$.

<details class="proof" markdown="1">
<summary>Solution</summary>

Every well-order is well-founded, as proved above. Apply Exercise 2.14
to its strict comparison relation. Equivalently, take the least value
in the range of a proposed sequence; the following value would be
strictly smaller.

</details>
-/

/-- **Source:** Jech, Chapter 2, Exercise 2.5, p. 26.
**Statement:** A well-order admits no strictly descending omega sequence.
**Proof:** Apply the general well-founded no-descent result.
**Formalization:** Both the sequence and its carrier remain internal sets. -/
theorem IsWellOrderOn.no_descending_sequence {E : V → V → Prop} {P : V}
    (h : IsWellOrderOn E P) :
    ¬ ∃ f : V, IsFunctionFrom f omega P ∧
      ∀ n, n ∈ˢ omega → E (value f (vsucc n)) (value f n) :=
  h.isWellFoundedOn.no_descending_sequence

/-!
## Exercise 2.15: recursion on an arbitrary well-founded relation

**Statement.** Let $E$ be well-founded on a set $P$, and let $G$ be a
rule producing a value from an element $x$ and a function on its
predecessors. There is a function $F$ with domain $P$ satisfying

$$F(x)=G\bigl(x,F\mathbin{\upharpoonright}
\{y\in P:yEx\}\bigr)\qquad(x\in P).$$

In fact this function is unique. The explicit occurrence of $x$ allows
different elements to use different instructions. The second argument
retains the names of the predecessors as well as their assigned values;
it is a restricted function graph, not merely a set of earlier values.

The notation `initialSegment E P x` denotes the predecessor set
$\{y\in P:yEx\}$. Its use here does not assert that $E$ is an order.
The same Separation construction works for any binary relation.

<details class="proof" markdown="1">
<summary>Solution: existence and uniqueness</summary>

Use well-founded recursion on the members of $P$. To assign the value
at $x$, the recursion hypothesis supplies a value at every $yEx$.
Replacement turns these earlier assignments into a function on the
predecessor set. Apply $G$ to $x$ and that function. Replacement then
collects all the assignments into one function $F$ on $P$.

The earlier graph used at the recursive step equals the restriction of
the completed graph to the predecessor set. Consequently $F$ satisfies
the displayed equation.

For uniqueness, use well-founded induction. If two solutions agree on
all predecessors of $x$, their restrictions to the predecessor set are
the same function. Applying the same rule $G$ gives equal values at $x$.
They therefore agree everywhere, and graph extensionality identifies
the functions.

The construction below uses Lean's checked well-founded recursion, after
the explicit accessibility bridge already proved. The rule $G$ is an
external semantic operation on the stipulated set universe. Formula
definable rules are included. The existing semantic Replacement
interface collects its values on a set domain; no set of all sets or
global graph is introduced.

</details>
-/

/-- **Source:** Jech, Chapter 2, Exercise 2.15, p. 26.
**Definition:** A recursive solution is a function on the exact carrier
whose values obey the rule on their predecessor restrictions.
**Rationale:** The whole specification includes functionality and domain.
**Formalization:** `G` takes the current element and an internal history graph. -/
def IsWellFoundedRecursionSolution (E : V → V → Prop) (G : V → V → V)
    (P f : V) : Prop :=
  IsFunction f ∧ dom f = P ∧
    ∀ x, x ∈ˢ P → value f x = G x (restrict f (initialSegment E P x))

private noncomputable def wellFoundedStep (E : V → V → Prop) (G : V → V → V)
    (P : V) (a : {x : V // x ∈ˢ P})
    (previous : ∀ b : {x : V // x ∈ˢ P}, E b.val a.val → V) : V := by
  classical
  exact G a.val (graph (initialSegment E P a.val) (fun x =>
    if hx : x ∈ˢ initialSegment E P a.val then
      previous ⟨x, (mem_initialSegment.mp hx).1⟩ (mem_initialSegment.mp hx).2
    else empty))

private noncomputable def wellFoundedValue (E : V → V → Prop) (G : V → V → V)
    {P : V} (h : IsWellFoundedOn E P) : {x : V // x ∈ˢ P} → V :=
  h.wellFounded.fix (wellFoundedStep E G P)

private noncomputable def wellFoundedAssignment (E : V → V → Prop)
    (G : V → V → V) {P : V} (h : IsWellFoundedOn E P) (x : V) : V := by
  classical
  exact if hx : x ∈ˢ P then wellFoundedValue E G h ⟨x, hx⟩ else empty

/-- **Source:** Jech, Chapter 2, Exercise 2.15, p. 26.
**Definition:** The function graph constructed by well-founded recursion.
**Rationale:** A fixed carrier bounds the graph while output values need
not lie in a previously chosen common set. **Formalization:** Uses the
proved accessibility bridge and the existing Replacement graph constructor.
**Axiom note:** The semantic operation is collected only over a set domain. -/
noncomputable def wellFoundedRecursion (E : V → V → Prop) (G : V → V → V)
    {P : V} (h : IsWellFoundedOn E P) : V :=
  graph P (wellFoundedAssignment E G h)

private theorem wellFoundedValue_eq (E : V → V → Prop) (G : V → V → V)
    {P : V} (h : IsWellFoundedOn E P) (a : {x : V // x ∈ˢ P}) :
    wellFoundedValue E G h a =
      G a.val (graph (initialSegment E P a.val) (wellFoundedAssignment E G h)) := by
  classical
  rw [wellFoundedValue, WellFounded.fix_eq]
  unfold wellFoundedStep
  apply congrArg (G a.val)
  apply graph_congr_on
  intro x hx
  unfold wellFoundedAssignment
  rw [dite_eq_left hx, dite_eq_left (mem_initialSegment.mp hx).1]
  rfl

/-- **Source:** Jech, Chapter 2, Exercise 2.15, p. 26.
**Statement:** The constructed graph is a function on precisely `P`.
**Proof:** Every graph of an assignment is functional with its given domain.
**Formalization:** This proves the internal set-coded domain claim. -/
theorem wellFoundedRecursion_isFunctionOn (E : V → V → Prop) (G : V → V → V)
    {P : V} (h : IsWellFoundedOn E P) :
    IsFunctionOn (wellFoundedRecursion E G h) P :=
  ⟨graph_isFunction P _, dom_graph P _⟩

/-- **Source:** Jech, Chapter 2, Exercise 2.15, p. 26.
**Statement:** The constructed function satisfies the predecessor-history
equation. **Proof:** Unfold the checked recursion equation and identify the
history graph with the final graph's restriction. **Formalization:** Both
sides evaluate internal set-coded functions. -/
theorem wellFoundedRecursion_equation (E : V → V → Prop) (G : V → V → V)
    {P x : V} (h : IsWellFoundedOn E P) (hx : x ∈ˢ P) :
    value (wellFoundedRecursion E G h) x =
      G x (restrict (wellFoundedRecursion E G h) (initialSegment E P x)) := by
  classical
  unfold wellFoundedRecursion
  rw [value_graph_on P _ hx, wellFoundedAssignment, dite_eq_left hx]
  rw [wellFoundedValue_eq]
  rw [restrict_graph_subset (initialSegment_subset E P x)]

/-- **Source:** Jech, Chapter 2, Exercise 2.15, p. 26.
**Statement:** The recursive graph satisfies the complete solution
specification. **Proof:** Combine functionality, exact domain, and the
recursive equation. **Formalization:** Packages the preceding checked facts. -/
theorem wellFoundedRecursion_solution (E : V → V → Prop) (G : V → V → V)
    {P : V} (h : IsWellFoundedOn E P) :
    IsWellFoundedRecursionSolution E G P (wellFoundedRecursion E G h) :=
  ⟨(wellFoundedRecursion_isFunctionOn E G h).1,
    (wellFoundedRecursion_isFunctionOn E G h).2,
    fun _ hx => wellFoundedRecursion_equation E G h hx⟩

/-- **Source:** Jech, Chapter 2, Exercise 2.15, p. 26, uniqueness
strengthening. **Statement:** Two recursive solutions on the same
well-founded carrier are equal. **Proof:** Well-founded induction equates
their predecessor histories, then their current values.
**Formalization:** Extensionality gives equality of internal function graphs. -/
theorem wellFounded_recursion_solution_unique {E : V → V → Prop}
    {G : V → V → V} {P f g : V} (h : IsWellFoundedOn E P)
    (hf : IsWellFoundedRecursionSolution E G P f)
    (hg : IsWellFoundedRecursionSolution E G P g) : f = g := by
  apply function_ext hf.1 hg.1 (hf.2.1.trans hg.2.1.symm)
  intro x hx
  have hxP : x ∈ˢ P := hf.2.1 ▸ hx
  apply h.induction (fun a => value f a = value g a) _ hxP
  intro a ha ih
  rw [hf.2.2 a ha, hg.2.2 a ha]
  apply congrArg (G a)
  apply function_ext (restrict_isFunction hf.1 _) (restrict_isFunction hg.1 _)
  · rw [dom_restrict, dom_restrict, hf.2.1, hg.2.1]
  · intro y hy
    obtain ⟨hyf, hya⟩ := mem_dom_restrict.mp hy
    obtain ⟨hyP, hyaE⟩ := mem_initialSegment.mp hya
    have hyg : y ∈ˢ dom g := hg.2.1.symm ▸ hyP
    rw [value_restrict hf.1 hyf hya, value_restrict hg.1 hyg hya]
    exact ih y hyP hyaE

/-- **Source:** Jech, Chapter 2, Exercise 2.15, p. 26.
**Statement:** Every operation has exactly one set-coded recursive
solution on a well-founded carrier. **Proof:** Use the constructed solution
and the uniqueness theorem. **Formalization:** Unique existence is written
explicitly, with no additional axiom asserting recursion. -/
theorem wellFounded_recursion_exists_unique (E : V → V → Prop)
    (G : V → V → V) {P : V} (h : IsWellFoundedOn E P) :
    ∃ f, IsWellFoundedRecursionSolution E G P f ∧
      ∀ g, IsWellFoundedRecursionSolution E G P g → g = f :=
  ⟨wellFoundedRecursion E G h, wellFoundedRecursion_solution E G h,
    fun _ hg => wellFounded_recursion_solution_unique h hg
      (wellFoundedRecursion_solution E G h)⟩

/-!
## Theorem 2.27: rank measures the depth of a dependency

A well-founded relation need not be a linear order, so an element need
not have a single position in an ordering. It nevertheless has an ordinal
**rank**. The rank of $x$ must be larger than every predecessor's rank,
and we choose the smallest ordinal meeting that requirement:

$$\rho(x)=\sup\{\rho(y)+1:y\in P\text{ and }yEx\}.$$

The successor is essential. Taking the supremum of the predecessor ranks
alone would not require a strict increase. With successors, a minimal
element has rank zero, an element whose predecessors all have rank zero
has rank one when it has any predecessors, and elements can have limit
rank when their predecessors' ranks have no greatest value.

**Theorem 2.27.** Every well-founded relation $E$ on a set $P$ has a
unique ordinal-valued rank function satisfying this equation. Its range
is an ordinal, called the **height** of $E$ on $P$.

For a set of ordinals, supremum is union. Thus the equation asks us to
take the union of the successors of all predecessor ranks. The recursion
theorem supplies the function before we prove that its values are
ordinals; well-founded induction then verifies that assertion.

<details class="proof" markdown="1">
<summary>Proof of existence, ordinal-valuedness, and uniqueness</summary>

Apply Exercise 2.15 to the rule that takes a predecessor history, forms
its range, replaces each value by its successor, and takes the union.
The range of the history consists exactly of the values assigned to
predecessors of the current element, so the recursive equation is the
displayed rank equation.

Assume inductively that every predecessor of $x$ has ordinal rank.
Their successors are ordinals, and a union of ordinals is an ordinal.
Hence the recursively constructed value at $x$ is an ordinal.

If two functions satisfy the rank equation, assume that their values
agree at every predecessor of $x$. The two sets of successor ranks in
the equation are equal, so their unions, the ranks at $x$, are equal.
Well-founded induction and function extensionality give uniqueness.

This proves the theorem through the well-founded recursion principle.
The book instead first constructs increasing stages $P_\alpha$ and
identifies rank with the least stage at which an element appears. The
equivalence to that stage construction is proved in the following
stage-construction section, including the least stationary stage and
the least entry ordinal for every element.

</details>
-/

/-- **Source:** Jech, Chapter 2, equation (2.7) and its predecessor-value
set, p. 25. **Statement:** Applying an operation to the range of a
restricted function equals applying it to the values at the restricting
inputs. **Proof:** Convert range witnesses to function pairs in one
direction and use the canonical value pair in the other.
**Formalization:** The restricting set is explicitly a subset of the domain. -/
theorem image_range_restriction {f X : V} (hf : IsFunction f)
    (hX : X ⊆ˢ dom f) (H : V → V) :
    image H (ran (restrict f X)) = image (fun x => H (value f x)) X := by
  apply ext
  intro z
  constructor
  · intro hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    obtain ⟨x, hxa⟩ := mem_ran.mp ha
    obtain ⟨hxf, hxX⟩ := kpair_mem_restrict.mp hxa
    exact mem_image.mpr ⟨x, hxX, congrArg H (value_eq_of_pair hf hxf).symm⟩
  · intro hz
    obtain ⟨x, hxX, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨value f x,
      mem_ran.mpr ⟨x, kpair_mem_restrict.mpr
        ⟨pair_value_mem hf (hX x hxX), hxX⟩⟩, rfl⟩

/-- **Source:** Jech, Chapter 2, Theorem 2.27 and equation (2.7), p. 25.
**Definition:** The rank graph is the recursive function that unions the
successors of the values in its predecessor history.
**Rationale:** A successor forces strict increase along every relation edge.
**Formalization:** Uses the proved general recursion theorem; ordinalhood
of the values is proved separately below. -/
noncomputable def wellFoundedRank (E : V → V → Prop) {P : V}
    (h : IsWellFoundedOn E P) : V :=
  wellFoundedRecursion E (fun _ previous => sUnion (image vsucc (ran previous))) h

/-- **Source:** Jech, Chapter 2, Theorem 2.27, p. 25.
**Statement:** The rank graph is a function with domain exactly the carrier.
**Proof:** This is the domain theorem for well-founded recursion.
**Formalization:** The rank function is an internal set, not merely an
external assignment. -/
theorem wellFoundedRank_isFunctionOn (E : V → V → Prop) {P : V}
    (h : IsWellFoundedOn E P) : IsFunctionOn (wellFoundedRank E h) P :=
  wellFoundedRecursion_isFunctionOn E _ h

/-- **Source:** Jech, Chapter 2, equation (2.7), p. 25.
**Statement:** The rank at `x` is the union of the successor ranks of its
predecessors in the carrier. **Proof:** Rewrite the general recursive
equation using the range-of-restriction identity.
**Formalization:** Union and Replacement express the textbook supremum. -/
theorem wellFoundedRank_equation (E : V → V → Prop) {P x : V}
    (h : IsWellFoundedOn E P) (hx : x ∈ˢ P) :
    value (wellFoundedRank E h) x =
      sUnion (image (fun y => vsucc (value (wellFoundedRank E h) y))
        (initialSegment E P x)) := by
  have hf := wellFoundedRank_isFunctionOn E h
  have hX : initialSegment E P x ⊆ˢ dom (wellFoundedRank E h) :=
    fun y hy => hf.2.symm ▸ (mem_initialSegment.mp hy).1
  change value (wellFoundedRecursion E _ h) x = _
  rw [wellFoundedRecursion_equation E _ h hx]
  exact congrArg sUnion (image_range_restriction hf.1 hX vsucc)

/-- **Source:** Jech, Chapter 2, Theorem 2.27, p. 25.
**Statement:** Every rank value is an ordinal.
**Proof:** Well-founded induction reduces the assertion to closure of the
ordinals under successor and union. **Formalization:** Values are proved
ordinal after construction; this is not an axiom or a premise of recursion. -/
theorem wellFoundedRank_ordinal (E : V → V → Prop) {P x : V}
    (h : IsWellFoundedOn E P) (hx : x ∈ˢ P) :
    IsOrdinal (value (wellFoundedRank E h) x) := by
  apply h.induction (fun x => IsOrdinal (value (wellFoundedRank E h) x)) _ hx
  intro a ha ih
  rw [wellFoundedRank_equation E h ha]
  apply ordinal_union
  intro b hb
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  obtain ⟨hyP, hya⟩ := mem_initialSegment.mp hy
  exact (ih y hyP hya).succ

/-- **Source:** Jech, Chapter 2, Theorem 2.27, p. 25.
**Definition:** A rank function is an ordinal-valued function on the exact
carrier satisfying the successor-supremum equation.
**Rationale:** This states all parts of the book's rank specification.
**Formalization:** Ordinal-valuedness is pointwise; no set of all ordinals
is used as a codomain. -/
def IsRankFunction (E : V → V → Prop) (P f : V) : Prop :=
  IsFunction f ∧ dom f = P ∧
    (∀ x, x ∈ˢ P → IsOrdinal (value f x)) ∧
    ∀ x, x ∈ˢ P → value f x =
      sUnion (image (fun y => vsucc (value f y)) (initialSegment E P x))

/-- **Source:** Jech, Chapter 2, Theorem 2.27, p. 25.
**Statement:** The constructed rank satisfies the full rank specification.
**Proof:** Combine its exact domain, ordinal values, and rank equation.
**Formalization:** All properties concern the same internal graph. -/
theorem wellFoundedRank_isRankFunction (E : V → V → Prop) {P : V}
    (h : IsWellFoundedOn E P) : IsRankFunction E P (wellFoundedRank E h) :=
  ⟨(wellFoundedRank_isFunctionOn E h).1, (wellFoundedRank_isFunctionOn E h).2,
    fun _ hx => wellFoundedRank_ordinal E h hx,
    fun _ hx => wellFoundedRank_equation E h hx⟩

/-- **Source:** Jech, Chapter 2, uniqueness in Theorem 2.27, p. 25.
**Statement:** Two rank functions on the same well-founded carrier are equal.
**Proof:** Inductively equate predecessor values, then their successor
images and unions. **Formalization:** Concludes equality of the function
graphs by extensionality. -/
theorem rank_function_unique {E : V → V → Prop} {P f g : V}
    (h : IsWellFoundedOn E P) (hf : IsRankFunction E P f)
    (hg : IsRankFunction E P g) : f = g := by
  apply function_ext hf.1 hg.1 (hf.2.1.trans hg.2.1.symm)
  intro x hx
  have hxP : x ∈ˢ P := hf.2.1 ▸ hx
  apply h.induction (fun a => value f a = value g a) _ hxP
  intro a ha ih
  rw [hf.2.2.2 a ha, hg.2.2.2 a ha]
  apply congrArg sUnion
  apply image_congr
  intro y hy
  obtain ⟨hyP, hya⟩ := mem_initialSegment.mp hy
  rw [ih y hyP hya]

/-!
### Strict increase and the least possible bound

If $yEx$, then $\rho(y)<\rho(x)$. Indeed, $\rho(y)$ belongs to
its successor, and that successor contributes to the union defining
$\rho(x)$. More precisely, for an ordinal $\alpha$,

$$\rho(x)\leq\alpha
\quad\Longleftrightarrow\quad
\rho(y)<\alpha\text{ for every }y\in P\text{ with }yEx.$$

Here non-strict ordinal comparison is inclusion. This characterizes
the rank at $x$ as the least ordinal strictly exceeding every
predecessor rank. It also covers a minimal element: there are no
predecessors, so zero is an available bound and its rank is zero.

<details class="proof" markdown="1">
<summary>Proof of the rank bounds</summary>

For an edge $yEx$, the successor of $\rho(y)$ appears in the union
defining $\rho(x)$, so its member $\rho(y)$ lies in that union.
For the equivalence, a union is a subset of $\alpha$ precisely when
every contributing set is a subset of $\alpha$. Since $\alpha$ is
an ordinal, $\rho(y)+1\subseteq\alpha$ is equivalent to
$\rho(y)\in\alpha$.

</details>
-/

/-- **Source:** Jech, Chapter 2, proof of Theorem 2.27, p. 25.
**Statement:** Rank strictly increases along each edge of the relation.
**Proof:** A predecessor's rank belongs to its successor, which contributes
to the union defining the current rank. **Formalization:** Strict ordinal
comparison is membership between the proved ordinal values. -/
theorem wellFoundedRank_lt (E : V → V → Prop) {P x y : V}
    (h : IsWellFoundedOn E P) (hx : x ∈ˢ P) (hy : y ∈ˢ P) (hyx : E y x) :
    value (wellFoundedRank E h) y ∈ˢ value (wellFoundedRank E h) x := by
  rw [wellFoundedRank_equation E h hx]
  exact mem_sUnion.mpr ⟨vsucc (value (wellFoundedRank E h) y),
    mem_image.mpr ⟨y, mem_initialSegment.mpr ⟨hy, hyx⟩, rfl⟩,
    self_mem_vsucc _⟩

/-- **Source:** Jech, Chapter 2, supremum interpretation of equation (2.7),
p. 25. **Statement:** The rank at an element is at most an ordinal exactly
when every predecessor rank is strictly below that ordinal.
**Proof:** Apply the union bound criterion and the ordinal successor bound
criterion. **Formalization:** Non-strict ordinal comparison is inclusion. -/
theorem wellFoundedRank_subset_iff (E : V → V → Prop) {P x a : V}
    (h : IsWellFoundedOn E P) (hx : x ∈ˢ P) (ha : IsOrdinal a) :
    value (wellFoundedRank E h) x ⊆ˢ a ↔
      ∀ y, y ∈ˢ P → E y x → value (wellFoundedRank E h) y ∈ˢ a := by
  rw [wellFoundedRank_equation E h hx, union_subset_iff]
  constructor
  · intro hb y hy hyx
    apply ha.succ_subset_iff.mp
    exact hb _ (mem_image.mpr ⟨y, mem_initialSegment.mpr ⟨hy, hyx⟩, rfl⟩)
  · intro hb b hbi
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hbi
    obtain ⟨hyP, hyx⟩ := mem_initialSegment.mp hy
    exact ha.succ_subset_iff.mpr (hb y hyP hyx)

/-!
### The height is a range with no missing ranks

It is possible for many elements to have the same rank. Nevertheless,
the set of ranks cannot have a gap: whenever $\beta<\rho(x)$, some
element of $P$ has rank $\beta$. Thus the range is a transitive set
of ordinals and is itself an ordinal.

This ordinal is the height. Each actual rank is strictly below it. The
height need not be attained as a rank; in fact, as an ordinal containing
exactly the attained ranks, it is never a member of its own range.
For an empty carrier the range and the height are both zero.

<details class="proof" markdown="1">
<summary>Proof that the range is an ordinal</summary>

Prove by well-founded induction on $x$ that every ordinal below
$\rho(x)$ occurs as a rank. If $\beta\in\rho(x)$, the union equation
gives a predecessor $yEx$ with $\beta\in\rho(y)+1$. Either
$\beta=\rho(y)$, which already occurs, or $\beta\in\rho(y)$, in
which case the induction hypothesis at $y$ gives an occurrence.

Now take any member $\alpha$ of the rank range and any
$\beta\in\alpha$. Choose $x$ whose rank is $\alpha$ and apply the
just-proved assertion. This proves transitivity of the range. Every
member of the range is an ordinal by ordinal-valuedness. A transitive
set of ordinals is an ordinal, which proves the height assertion.

</details>
-/

/-- **Source:** Jech, Chapter 2, range assertion in Theorem 2.27, p. 25.
**Statement:** Every member of an attained rank is also attained as a rank.
**Proof:** Induct on the element whose rank is given and unpack the union
of successor ranks. **Formalization:** Membership in the internal range
expresses actual attainment by an element of the carrier. -/
theorem wellFoundedRank_member_in_range (E : V → V → Prop) {P x b : V}
    (h : IsWellFoundedOn E P) (hx : x ∈ˢ P)
    (hb : b ∈ˢ value (wellFoundedRank E h) x) :
    b ∈ˢ ran (wellFoundedRank E h) := by
  have hf := wellFoundedRank_isFunctionOn E h
  have hall : ∀ b, b ∈ˢ value (wellFoundedRank E h) x →
      b ∈ˢ ran (wellFoundedRank E h) := by
    apply h.induction (fun a => ∀ b, b ∈ˢ value (wellFoundedRank E h) a →
      b ∈ˢ ran (wellFoundedRank E h)) _ hx
    intro a ha ih z hz
    rw [wellFoundedRank_equation E h ha] at hz
    obtain ⟨s, hs, hzs⟩ := mem_sUnion.mp hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
    obtain ⟨hyP, hya⟩ := mem_initialSegment.mp hy
    rcases mem_vsucc.mp hzs with hzy | rfl
    · exact ih y hyP hya z hzy
    · exact value_mem_ran hf.1 (hf.2.symm ▸ hyP)
  exact hall b hb

/-- **Source:** Jech, Chapter 2, initial-segment assertion in Theorem 2.27,
p. 25. **Statement:** The range of the rank function is transitive.
**Proof:** Represent a range member as a rank and apply the no-gap lemma.
**Formalization:** Transitivity is proved for the actual internal range set. -/
theorem wellFoundedRank_range_transitive (E : V → V → Prop) {P : V}
    (h : IsWellFoundedOn E P) : TransitiveSet (ran (wellFoundedRank E h)) := by
  have hf := wellFoundedRank_isFunctionOn E h
  intro a b ha hba
  obtain ⟨x, hxa⟩ := mem_ran.mp ha
  have hx : x ∈ˢ P := hf.2 ▸ mem_dom.mpr ⟨a, hxa⟩
  rw [← value_eq_of_pair hf.1 hxa] at hba
  exact wellFoundedRank_member_in_range E h hx hba

/-- **Source:** Jech, Chapter 2, height assertion in Theorem 2.27, p. 25.
**Statement:** The range of the rank function is an ordinal.
**Proof:** It is a transitive set all of whose members are ordinals.
**Formalization:** This proves that the attained ranks form an initial
segment of the ordinal class without assuming such a segment exists. -/
theorem wellFoundedRank_range_ordinal (E : V → V → Prop) {P : V}
    (h : IsWellFoundedOn E P) : IsOrdinal (ran (wellFoundedRank E h)) := by
  have hf := wellFoundedRank_isFunctionOn E h
  apply ordinal_of_transitive_of_members (wellFoundedRank_range_transitive E h)
  intro a ha
  obtain ⟨x, hxa⟩ := mem_ran.mp ha
  have hx : x ∈ˢ P := hf.2 ▸ mem_dom.mpr ⟨a, hxa⟩
  rw [← value_eq_of_pair hf.1 hxa]
  exact wellFoundedRank_ordinal E h hx

/-- **Source:** Jech, Chapter 2, Theorem 2.27, p. 25.
**Statement:** There is a unique ordinal-valued rank function satisfying
equation (2.7), and its range is an ordinal.
**Proof:** Combine the constructed rank, its range theorem, and uniqueness.
**Formalization:** Proves the full theorem's function and height assertions;
the book's alternative stage construction is not invoked. -/
theorem wellFounded_rank_exists_unique (E : V → V → Prop) {P : V}
    (h : IsWellFoundedOn E P) :
    ∃ f, IsRankFunction E P f ∧ IsOrdinal (ran f) ∧
      ∀ g, IsRankFunction E P g → g = f :=
  ⟨wellFoundedRank E h, wellFoundedRank_isRankFunction E h,
    wellFoundedRank_range_ordinal E h,
    fun _ hg => rank_function_unique h hg (wellFoundedRank_isRankFunction E h)⟩

/-- **Source:** Jech, Chapter 2, height of a well-founded relation, p. 25.
**Definition:** The height is the range of the unique rank function.
**Rationale:** The no-gap theorem makes the set of attained ranks an ordinal.
**Formalization:** This is an internal set defined from the constructed graph. -/
noncomputable def wellFoundedHeight (E : V → V → Prop) {P : V}
    (h : IsWellFoundedOn E P) : V := ran (wellFoundedRank E h)

/-- **Source:** Jech, Chapter 2, height of a well-founded relation, p. 25.
**Statement:** The height is an ordinal.
**Proof:** Apply the ordinal-range theorem for the rank function.
**Formalization:** The same theorem also covers the empty carrier. -/
theorem wellFoundedHeight_ordinal (E : V → V → Prop) {P : V}
    (h : IsWellFoundedOn E P) : IsOrdinal (wellFoundedHeight E h) :=
  wellFoundedRank_range_ordinal E h

/-- **Source:** Jech, Chapter 2, ranks below the height in Theorem 2.27,
p. 25. **Statement:** Every element's rank is strictly below the height.
**Proof:** Its value belongs to the rank function's range.
**Formalization:** Strict comparison is membership in the height ordinal. -/
theorem wellFoundedRank_mem_height (E : V → V → Prop) {P x : V}
    (h : IsWellFoundedOn E P) (hx : x ∈ˢ P) :
    value (wellFoundedRank E h) x ∈ˢ wellFoundedHeight E h := by
  have hf := wellFoundedRank_isFunctionOn E h
  exact value_mem_ran hf.1 (hf.2.symm ▸ hx)

end Jech.Chapter02
