import Jech.Chapter01.Axioms
import Jech.Chapter01.Classes

/-!
## Final exercises about the axioms

The last two exercises examine the shape of the axioms themselves.
Exercise 1.14, which asks for Separation from partial Replacement, has its
complete statement and optional solution in the Replacement section. Its
formal result is recorded again below to keep the exercise inventory
explicit.

The final exercise compares exact existence conditions with weaker bounds.
An exact condition specifies all and only the intended members; a weak
bound may also contain extra members. The question is whether the exact
principles can be recovered when Separation is available.
-/

universe u
namespace Jech.Chapter01
open ConLeche ConLeche.SetTheory
open Jech.Foundations
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech p.14, Exercise 1.14.
**Statement:** The partial Replacement schema implies Separation.
**Proof idea:** Apply Replacement to the identity relation restricted by the desired predicate.
**Formalization:** The explicit Replacement hypothesis is the only set-existence principle used by this implication. The underlying bridge's derivation itself avoids Separation. -/
theorem separation_from_replacement (hrep : PartialReplacement (V := V))
    (P : V → Prop) (A : V) : ∃ B : V, ∀ x, x ∈ˢ B ↔ x ∈ˢ A ∧ P x :=
  separation_of_partial_replacement hrep P A

/-!
## Exercise 1.15: exact axioms from weak bounds

**Statement.** Assume the Separation schema: for every set $B$ and
condition $Q(x)$ there is a set consisting exactly of the $x\in B$
satisfying $Q(x)$. Prove each of the following three implications. The
weak principle in each part is an additional hypothesis; do not assume
the corresponding exact axiom in that part's proof.

**(a) Weak Union implies exact Union.** Suppose that for every set $A$
there is a set $B$ such that

$$\forall a\in A\ \forall x\in a\quad x\in B.$$

Prove that for every set $A$ there is a set $U$ such that

$$\forall x\quad
\bigl(x\in U\ \Longleftrightarrow\ \exists a\in A\ (x\in a)\bigr).$$

**(b) Weak Power Set implies exact Power Set.** Suppose that for every
set $A$ there is a set $B$ containing every subset of $A$:

$$\forall x\quad x\subseteq A\ \Longrightarrow\ x\in B.$$

Prove that for every set $A$ there is a set $P$ such that

$$\forall x\quad
\bigl(x\in P\ \Longleftrightarrow\ x\subseteq A\bigr).$$

**(c) Weak partial Replacement implies exact partial Replacement.**
Suppose that for every single-valued class relation $R$ and every set
$A$, there is a set $B$ such that

$$\forall x\in A\ \forall y\quad R(x,y)\ \Longrightarrow\ y\in B.$$

Prove that for every such $R$ and $A$ there is a set $Y$ such that

$$\forall y\quad
\bigl(y\in Y\ \Longleftrightarrow\ \exists x\in A\ R(x,y)\bigr).$$

Here single-valuedness means that $R(x,y)$ and $R(x,z)$ imply $y=z$;
the relation need not have an output at every input. For schema instances,
the selecting conditions and relations are given by formulas with fixed
parameters. The semantic version in the code allows external predicates.

The weak hypotheses permit additional members in their bounding set $B$.
All three requested conclusions require exact membership conditions.
-/

/-- **Source:** Jech p.14, Exercise 1.15, reference to (1.3).
**Definition:** Semantic Separation supplies the exact subset specified by any predicate within a given set.
**Rationale:** Naming the principle lets the exercise state a genuine implication from weakened axioms.
**Formalization:** This proposition is not installed as a new axiom; its formula instances can be restricted to the first-order syntax. -/
def SeparationPrinciple : Prop :=
  ∀ P : V → Prop, ∀ A : V, ∃ B : V, ∀ x, x ∈ˢ B ↔ x ∈ˢ A ∧ P x

/-- **Source:** Jech p.14, Exercise 1.15, equation (1.8).
**Definition:** Weak Union only asks for a set containing all members of all members of a given set.
**Rationale:** Extra elements in the bounding set are permitted.
**Formalization:** The formula avoids invoking the actual union operator, so its use as a weakened premise is explicit. -/
def WeakUnionPrinciple : Prop :=
  ∀ A : V, ∃ B : V, ∀ a, a ∈ˢ A → ∀ x, x ∈ˢ a → x ∈ˢ B

/-- **Source:** Jech p.14, Exercise 1.15, equation (1.9).
**Definition:** Weak Power Set supplies a set containing every subset of a given set.
**Rationale:** Unlike the exact axiom, the bounding set may also contain other elements.
**Formalization:** It is expressed directly using membership and inclusion. -/
def WeakPowerPrinciple : Prop :=
  ∀ A : V, ∃ B : V, ∀ x, x ⊆ˢ A → x ∈ˢ B

/-- **Source:** Jech p.14, Exercise 1.15, equation (1.10).
**Definition:** Weak Replacement supplies a set containing every output of a partial functional relation on a domain set.
**Rationale:** Extra elements are allowed and totality is not required.
**Formalization:** This semantic principle matches Jech's partial class-function convention. -/
def WeakReplacementPrinciple : Prop :=
  ∀ R : V → V → Prop, SingleValued R → ∀ A : V,
    ∃ B : V, ∀ x, x ∈ˢ A → ∀ y, R x y → y ∈ˢ B

/-!
### Part (a): exact Union

<details class="proof" markdown="1">
<summary>Solution to part (a)</summary>

Take a weak union bound $B$ for $A$, and separate from it the set

$$U=\{x\in B:\exists a\in A\ (x\in a)\}.$$

If $x\in U$, the defining condition immediately says that $x$ belongs
to a member of $A$. Conversely, suppose $x\in a$ for some $a\in A$.
The weak Union hypothesis puts $x$ in $B$, and the same witness $a$
verifies the selecting condition. Hence $x\in U$. Both directions of
the exact Union law now hold. We used the weak bound and Separation;
we did not use a pre-existing exact union set to choose the bound.

The general method is to separate the intended objects from a containing
set. A weak bound guarantees that no intended object is missing, while
Separation removes every unintended extra. An existence proof can thus
be split into a coarse construction giving a large enough set and a
precise selection inside it. The difficult part is frequently obtaining
the bound, not trimming away the extras.

</details>
-/

/-- **Source:** Jech p.14, Exercise 1.15, Union part.
**Statement:** Separation and weak Union imply the exact Union axiom.
**Proof idea:** Separate from a weak bound exactly the elements which belong to a member of the input set.
**Formalization:** Only the two explicit hypotheses supply sets; the primitive union field is not used in this proof. -/
theorem union_of_weak_union (hsep : SeparationPrinciple (V := V))
    (hweak : WeakUnionPrinciple (V := V)) (A : V) :
    ∃ U : V, ∀ x, x ∈ˢ U ↔ ∃ a, a ∈ˢ A ∧ x ∈ˢ a := by
  obtain ⟨B, hB⟩ := hweak A
  obtain ⟨U, hU⟩ := hsep (fun x => ∃ a, a ∈ˢ A ∧ x ∈ˢ a) B
  refine ⟨U, fun x => ?_⟩
  rw [hU]
  exact ⟨fun h => h.2, fun h => ⟨by
    obtain ⟨a, ha, hx⟩ := h
    exact hB a ha x hx, h⟩⟩

/-!
### Part (b): exact Power Set

<details class="proof" markdown="1">
<summary>Solution to part (b)</summary>

Choose a weak power-set bound $B$ for $A$ and form

$$P=\{x\in B:x\subseteq A\}.$$

Every member of $P$ is a subset of $A$ by its definition. If $x$ is
any subset of $A$, the weak hypothesis gives $x\in B$, so it passes
the filter and belongs to $P$. Thus $P$ contains exactly the subsets
of $A$. Notice that the bound must contain *every* subset; a set of
some familiar examples would not justify the converse implication.

</details>
-/

/-- **Source:** Jech p.14, Exercise 1.15, Power Set part.
**Statement:** Separation and weak Power Set imply the exact Power Set axiom.
**Proof idea:** Remove all elements of a weak bound which are not subsets of the input set.
**Formalization:** The proof does not use the ambient power-set field; it uses the weakened premise and Separation as hypotheses. -/
theorem power_of_weak_power (hsep : SeparationPrinciple (V := V))
    (hweak : WeakPowerPrinciple (V := V)) (A : V) :
    ∃ P : V, ∀ x, x ∈ˢ P ↔ x ⊆ˢ A := by
  obtain ⟨B, hB⟩ := hweak A
  obtain ⟨P, hP⟩ := hsep (fun x => x ⊆ˢ A) B
  exact ⟨P, fun x => (hP x).trans ⟨fun h => h.2, fun h => ⟨hB x h, h⟩⟩⟩

/-!
### Part (c): exact partial Replacement

<details class="proof" markdown="1">
<summary>Solution to part (c)</summary>

Let $R$ be single-valued, and let $B$ be a weak bound for its outputs
on $A$. Separate

$$Y=\{y\in B:\exists x\in A\ R(x,y)\}.$$

A member of $Y$ is an actual output by the selecting condition. Every
actual output lies in $B$ by weak Replacement, so it belongs to $Y$.
This proves the exact partial Replacement statement, with undefined
inputs still allowed. Single-valuedness is needed to invoke the weak
principle; the final trimming step itself only uses the output predicate.

In all three parts, the weak premise provides the direction “intended
object implies member of the bound.” Separation supplies the missing
reverse direction in a smaller set. Keeping these premises explicit lets
us inspect the argument independently of the strong operations already
available elsewhere in the project.

</details>

Each exact principle also implies its weak counterpart. Consequently,
in the presence of Separation, each exact principle is equivalent to
its weakened version.

<details class="proof" markdown="1">
<summary>Proof</summary>

An exact union, power set, or replacement image is itself a containing
set for the intended objects, so it witnesses the corresponding weak
principle. Combining these immediate implications with parts (a)–(c)
gives the equivalences. Extensionality then identifies any two sets
with the same exact membership specification.

</details>

This concludes the fifteen exercises. Their placement throughout the
chapter follows their prerequisites: ordered-pair injectivity and the
diagonal argument appear early, natural-number structure and finiteness
follow Infinity, and the final exercises clarify how the construction
principles support one another.
-/

/-- **Source:** Jech p.14, Exercise 1.15, Replacement part.
**Statement:** Separation and weak partial Replacement imply exact partial Replacement.
**Proof idea:** Separate from the bounding set precisely the outputs related to inputs in the domain set.
**Formalization:** This establishes an implication between named principles and never calls the ambient Replacement operation. -/
theorem replacement_of_weak_replacement (hsep : SeparationPrinciple (V := V))
    (hweak : WeakReplacementPrinciple (V := V)) : PartialReplacement (V := V) := by
  intro R hR A
  obtain ⟨B, hB⟩ := hweak R hR A
  obtain ⟨Y, hY⟩ := hsep (fun y => ∃ x, x ∈ˢ A ∧ R x y) B
  refine ⟨Y, fun y => ?_⟩
  rw [hY]
  exact ⟨fun h => h.2, fun h => ⟨by
    obtain ⟨x, hx, hxy⟩ := h
    exact hB x hx y hxy, h⟩⟩

/-- **Source:** Jech pp.7–8, Separation; used to instantiate Exercise 1.15.
**Statement:** The explicit Separation principle is available in the ConLeche foundation.
**Proof idea:** Take the first two components of the established Separation bridge.
**Formalization:** This theorem is kept separate from the hypothetical implication proofs. -/
theorem separationPrinciple : SeparationPrinciple (V := V) := by
  intro P A
  obtain ⟨B, hB, _⟩ := Jech.Foundations.separation P A
  exact ⟨B, hB⟩

end Jech.Chapter01
