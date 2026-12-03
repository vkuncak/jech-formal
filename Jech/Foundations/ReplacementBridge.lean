import Jech.Foundations.Core

/-!
## Collecting the outputs of a rule

Separation selects from a set already large enough to contain the desired
objects. Sometimes we have a set of *inputs* and a rule assigning
outputs, but no known bound on the outputs. Replacement addresses that
situation. It says that the outputs of a functional rule, applied to a
set of inputs, themselves form a set.

Write $R(x,y)$ for “$y$ is an output assigned to $x$.” The essential
hypothesis is *single-valuedness*:

$$R(x,y)\ \text{and}\ R(x,z)\quad\Longrightarrow\quad y=z.$$

There is at most one output for each input. There need not be an output
for every input. For any set $A$, the conclusion is a set $B$ with

$$y\in B\quad\Longleftrightarrow\quad
\exists x\,(x\in A\ \text{and}\ R(x,y)).$$

Thus $B$ contains exactly the outputs actually produced on $A$. Repeated
outputs are collected only once, as usual for sets. Inputs at which the
rule is undefined contribute nothing. No codomain set needs to be named
in advance: this is the gain over simply separating inside a known
codomain.

As an example, the rule $R(x,y)$ given by $y=\{x\}$ is single-valued
and total. Replacement collects $\{\{x\}:x\in A\}$. A rule saying
“$x\ne\varnothing$ and $y=\{x\}$” is single-valued but undefined at
the empty set. The same Replacement statement covers both types of rule.

In the first-order schema the rule is described by a formula, possibly
with fixed parameters. The formal bridge below works with external Lean
predicates as well; the language section supplies the first-order
instances. The broader semantic interface is part of the chosen
foundation, not an assertion that every external predicate is definable
by a formula.
-/

universe u
namespace Jech.Foundations
open ConLeche ConLeche.SetTheory
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech p.13, premise of equation (1.7).
**Definition:** A binary class predicate is single-valued when an input has at most one output.
**Rationale:** Undefined inputs are allowed, as in the textbook.
**Formalization:** Class predicates are external Lean predicates on the ConLeche universe. -/
def SingleValued (R : V → V → Prop) : Prop :=
  ∀ x y z, R x y → R x z → y = z

/-!
### Representing a partial rule using a total operation

The primitive image operation in our formal foundation accepts a total
assignment.

**Claim.** From that operation, together with the empty set, singletons,
and Union, one can obtain the exact image statement for a partial
single-valued rule. This derivation does not first use Separation.

<details class="proof" markdown="1">
<summary>Proof</summary>

For each input $x$, make a small output set: use $\{y\}$ if $R(x,y)$
holds for some $y$, and use $\varnothing$ if there is no output.
Single-valuedness guarantees that the singleton is independent of any
choice of witness.

This prescription assigns a set to *every* input. Collect these small
sets for $x\in A$ using total-function Replacement, then take their
union. A defined input contributes its unique output through a
singleton, and an undefined input contributes no member through the
empty set. Consequently the union has exactly the required members.

For a direct verification, a member of the union lies in one of the
small output sets. That set cannot be empty, so the member is its unique
output and is related to an input in $A$. Conversely, an actual output
$y$ for $x\in A$ equals the chosen witness by single-valuedness. It
therefore belongs to the corresponding singleton and then to the union.
These are the two implications of the exact membership law.

This construction explains why partiality is a substantive feature of
the statement. Sending an undefined input directly to some default
*value* would introduce unwanted outputs. Sending it to the empty
*output set*, and taking a union afterwards, avoids that problem.

</details>
-/

open Classical in
/-- **Source:** Jech p.13, Replacement implementation bridge.
**Definition:** The relational image collects the selected output of each defined input in the domain set.
**Rationale:** Empty and singleton output sets allow a total image operation to represent a partial relation.
**Formalization:** Correctness requires single-valuedness. The implementation uses unique description in classical Lean and the native image and union fields; it does not use Separation.
**Axiom note:** The empty-set branch inherits ConLeche's documented universe-chain bootstrap. -/
noncomputable def relationalImage (R : V → V → Prop) (A : V) : V :=
  sUnion (image (fun x => if h : ∃ y, R x y then sing (Classical.choose h) else empty) A)

/-- **Source:** Jech p.13, equation (1.7).
**Statement:** The image of a partial single-valued relation contains exactly the outputs related to inputs in the domain set.
**Proof idea:** Membership in the union of singleton-or-empty images is equivalent to membership in one of the defined singleton outputs; uniqueness identifies the chosen output with any related one.
**Formalization:** This derives partial Replacement from total Lean-function image without Separation. Classical unique description is confined to the bridge. -/
theorem mem_relationalImage {R : V → V → Prop} (hR : SingleValued R) {A y : V} :
    y ∈ˢ relationalImage R A ↔ ∃ x, x ∈ˢ A ∧ R x y := by
  classical
  unfold relationalImage
  constructor
  · intro hy
    obtain ⟨s, hs, hys⟩ := mem_sUnion.mp hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
    by_cases h : ∃ z, R x z
    · rw [dite_eq_left h] at hys
      obtain rfl := mem_sing.mp hys
      exact ⟨x, hx, Classical.choose_spec h⟩
    · rw [dite_eq_right h] at hys
      exact False.elim (not_mem_empty y hys)
  · rintro ⟨x, hx, hxy⟩
    have hex : ∃ z, R x z := ⟨y, hxy⟩
    refine mem_sUnion.mpr ⟨_, mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
    rw [dite_eq_left hex]
    exact mem_sing.mpr (hR x y _ hxy (Classical.choose_spec hex))

/-- **Source:** Jech p.13, Replacement Schema.
**Definition:** The semantic partial Replacement principle asserts an exact image set for every single-valued binary class predicate and every domain set.
**Rationale:** It preserves the partial-function antecedent of (1.7).
**Formalization:** This is a named proposition, not a new axiom or instance. -/
def PartialReplacement : Prop :=
  ∀ R : V → V → Prop, SingleValued R → ∀ A : V,
    ∃ B : V, ∀ y, y ∈ˢ B ↔ ∃ x, x ∈ˢ A ∧ R x y

/-- **Source:** Jech p.13, equation (1.7).
**Statement:** Jech-shaped partial functional Replacement holds in the given ConLeche universe.
**Proof idea:** Take the relational image constructed above.
**Formalization:** No totality premise or Separation lemma is used. The arbitrary-predicate scope and classical unique description are explicit bridge adaptations. -/
theorem replacement_for_functional_relation : PartialReplacement (V := V) :=
  fun R hR A => ⟨relationalImage R A, fun _ => mem_relationalImage hR⟩

/-!
## Exercise 1.14: Separation from partial Replacement

**Statement.** Assume partial Replacement: every single-valued class
relation, possibly undefined at some inputs, has a set of exactly its
outputs on any given set. Prove the Separation schema. Explicitly, for
every set $A$ and condition $P(x)$, there is a set $B$ such that

$$\forall y\quad
\bigl(y\in B\ \Longleftrightarrow\ y\in A\ \text{and}\ P(y)\bigr).$$

In the first-order formulation, $P$ is a formula with fixed parameters.
The semantic formulation used in the code also permits an external
predicate. The requested implication must use the Replacement hypothesis
without assuming Separation independently.

<details class="proof" markdown="1">
<summary>Solution</summary>

Let $A$ be a set and let $P(x)$ be the condition by which we wish to
select its elements. Define the partial identity rule

$$R(x,y)\quad\Longleftrightarrow\quad y=x\ \text{and}\ P(x).$$

If both $R(x,y)$ and $R(x,z)$ hold, then $y=x=z$, so the rule is
single-valued. Its image on $A$ exists by partial Replacement. Now

$$\exists x\in A\ R(x,y)
\quad\Longleftrightarrow\quad y\in A\ \text{and}\ P(y).$$

For the forward implication, substitute $y=x$ in the witness. For the
reverse implication, take $x=y$. Hence the image is exactly the set
required by Separation. No independent filtering operation has been
used. This proves the requested implication.

The qualification “partial” matters to this short proof. When $P(x)$
fails, the rule has no output; the argument does not pretend that it is
the identity function on all of $A$. It is also important that the
formal proof takes Replacement as an explicit hypothesis and actually
uses that hypothesis. Appealing to Separation already present in the
ambient interface would not establish the implication being studied.

Whenever a membership specification produces a set, extensionality
proves its uniqueness. Thus the Separation consequence gives a uniquely
determined subset of $A$, even though its existence was obtained by an
image construction.

</details>
-/

/-- **Source:** Jech p.14, Exercise 1.14.
**Statement:** Partial Replacement implies Separation for any predicate on a given set.
**Proof idea:** Replace each input satisfying the predicate by itself and leave all other inputs undefined.
**Formalization:** The proof uses only its explicit Replacement hypothesis and logical equality; it does not call the already-derived Separation construction. This isolates the implication being asked for in the exercise. -/
theorem separation_of_partial_replacement
    (hrep : PartialReplacement (V := V)) (P : V → Prop) (A : V) :
    ∃ B : V, ∀ y, y ∈ˢ B ↔ y ∈ˢ A ∧ P y := by
  have hfun : SingleValued (fun x y : V => y = x ∧ P x) := by
    intro x y z hy hz
    exact hy.1.trans hz.1.symm
  obtain ⟨B, hB⟩ := hrep (fun x y => y = x ∧ P x) hfun A
  refine ⟨B, fun y => ?_⟩
  rw [hB]
  constructor
  · rintro ⟨x, hx, rfl, hP⟩
    exact ⟨hx, hP⟩
  · rintro ⟨hy, hP⟩
    exact ⟨y, hy, rfl, hP⟩

/-- **Source:** Jech pp.7–8, equations (1.2)–(1.3).
**Statement:** Every predicate can be separated from a set, with a unique resulting set.
**Proof idea:** Use the native characteristic law, then extensionality for uniqueness.
**Formalization:** This is the stable textbook-facing Separation bridge. Formula instances are given in the language module. -/
theorem separation (P : V → Prop) (A : V) :
    ∃ B : V, (∀ y, y ∈ˢ B ↔ y ∈ˢ A ∧ P y) ∧
      ∀ C, (∀ y, y ∈ˢ C ↔ y ∈ˢ A ∧ P y) → C = B :=
  ⟨sep A P, fun _ => mem_sep,
    fun _ h => SetTheory.ext fun z => (h z).trans mem_sep.symm⟩

/-!
## When a class function becomes a set function

A class function may be defined on all sets, so its full graph need not
be a set. Replacement gives two useful conclusions once its inputs are
bounded by a set.

**Claim.** If a single-valued class relation has a set as its entire
domain, its entire range has a set representative.

<details class="proof" markdown="1">
<summary>Proof</summary>

Apply Replacement to the domain set $A$. Every actual output has an
input, and that input belongs to $A$ by the domain assumption, so no
output is omitted. The replacement image is therefore the entire range.

</details>

**Claim.** Restricting a single-valued class relation $R$ to any set $A$
has a set graph, even if the original domain is larger or the rule is only
partially defined on $A$. The domain of this graph is exactly

$$\{x\in A:\exists y\ R(x,y)\}.$$

It equals all of $A$ precisely when the original class function is defined
at every member of $A$.

<details class="proof" markdown="1">
<summary>Proof</summary>

Replace each defined input $x$ by the ordered pair $\langle x,y\rangle$,
where $R(x,y)$. This new rule is single-valued because $R$ is, and
therefore its image is the desired set of graph entries. The graph has a
pair with first coordinate $x$ exactly when $x\in A$ and there is an
output $y$ with $R(x,y)$. This gives the stated domain condition and its
criterion for equality with $A$.

</details>

Keeping this domain condition explicit avoids silently strengthening a
partial restriction into a total function.
-/

/-- **Source:** Jech p.13, class functions with set domain.
**Statement:** If a single-valued class relation has a set as its domain, its entire range has a set representative.
**Proof idea:** Apply partial Replacement to the domain; its specification includes every related input.
**Formalization:** The range is expressed by an existential predicate, preserving partial functionality. -/
theorem set_range_of_set_domain {R : V → V → Prop} (hR : SingleValued R)
    (A : V) (hA : ∀ x, x ∈ˢ A ↔ ∃ y, R x y) :
    ∃ B : V, ∀ y, y ∈ˢ B ↔ ∃ x, R x y := by
  obtain ⟨B, hB⟩ := replacement_for_functional_relation R hR A
  refine ⟨B, fun y => ?_⟩
  rw [hB]
  exact ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩,
    fun ⟨x, h⟩ => ⟨x, (hA x).mpr ⟨y, h⟩, h⟩⟩

/-- **Source:** Jech p.13, restriction formulation of Replacement.
**Statement:** Restricting a partial class function to a set gives a set of ordered pairs with exactly the specified graph members.
**Proof idea:** Replace every defined input by its ordered pair with the unique output.
**Formalization:** This theorem exposes the graph representation without depending on a later function API. Undefined inputs contribute no pair. -/
theorem class_function_restriction_exists {R : V → V → Prop}
    (hR : SingleValued R) (A : V) :
    ∃ f : V, ∀ p, p ∈ˢ f ↔ ∃ x, x ∈ˢ A ∧ ∃ y, R x y ∧ p = kpair x y := by
  let S : V → V → Prop := fun x p => ∃ y, R x y ∧ p = kpair x y
  have hS : SingleValued S := by
    rintro x p q ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    rw [hR x y z hy hz]
  exact replacement_for_functional_relation S hS A

end Jech.Foundations
