import Jech.Foundations.ZFBridge
import Jech.Foundations.ChoiceBridge
import Jech.Chapter01.Functions
import Jech.Chapter01.Finiteness

/-!
## Returning to the list of axioms

We can now read the opening list with concrete meanings for its terms.
Extensionality determines equality by membership. Pairing, Union, and
Power Set provide basic collections; Separation selects within a known
bound; Replacement collects functional outputs from a set of inputs.
Infinity supplies an inductive set, from which we extracted the least
one and developed the natural numbers and finiteness.

Regularity says that every nonempty set $A$ has a member $a$ with
$a\cap A=\varnothing$. This is a minimal-member condition for
membership: no member of $a$ is also a member of $A$. It does not say
that $a$ is a subset of all members of $A$, nor that it is unique. The
later theory will study its wider consequences. The finite minimality
arguments in this chapter were proved directly so that their content
was visible without a shortcut through general Regularity.

The remaining axiom concerns making selections across a whole family.
We now have the set-coded functions needed to state it precisely.

### Choosing one member from every nonempty set in a family

Let $A$ be a set all of whose members are nonempty sets. Choice asserts
that there is a function $f$ with domain $A$ such that

$$f(x)\in x\qquad(x\in A).$$

The inputs are the member sets of $A$, and the selected outputs belong
to those inputs. Distinct inputs may have the same selected output if
they overlap; injectivity is not required. For the empty family the
empty function works, since there are no choices to make.

It is tempting to confuse the hypothesis that each member set has an
element with the conclusion that a single function makes all these
choices. The conclusion is a simultaneous assignment whose graph is a
set. This is the additional assertion supplied by Choice in the
first-order theory.

<details class="proof" markdown="1">
<summary>Proof in the chosen formal foundation</summary>

The formal foundation has a classical selector $s$. Applying it to each
$x\in A$ and collecting the pairs $\langle x,s(x)\rangle$ by
Replacement produces a graph $f$. Pair injectivity establishes its exact
domain and uniqueness of output; its value at $x\in A$ is $s(x)$, and
the selector's membership law gives $f(x)\in x$. This explains how the chosen foundation supplies the
axiom, rather than claiming that first-order ZF proves Choice.

</details>

-/

universe u
namespace Jech.Chapter01
open ConLeche ConLeche.SetTheory
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech p.3, item 1.9.
**Statement:** Every family of nonempty sets has a function on that family selecting a member of each set.
**Proof idea:** Use the foundational choice-graph bridge, then identify its exact domain and evaluate its unique graph outputs.
**Formalization:** The witness is an ordinary set-coded function; its values are used only on its domain.
**Axiom note:** Significant metalevel Choice is isolated in `ChoiceBridge`; this theorem consumes its set-level result. -/
theorem choice_function_exists (A : V)
    (hA : ∀ x, x ∈ˢ A → ∃ y, y ∈ˢ x) :
    ∃ f : V, IsFunction f ∧ dom f = A ∧
      ∀ x, x ∈ˢ A → value f x ∈ˢ x := by
  obtain ⟨f, hrel, hfun, hdom, hchoice⟩ :=
    Jech.Foundations.choice_function_graph_exists A hA
  have hf : IsFunction f := ⟨hrel, hfun⟩
  have hd : dom f = A := SetTheory.ext fun x => mem_dom.trans (hdom x)
  refine ⟨f, hf, hd, ?_⟩
  intro x hx
  exact hchoice x (value f x) (pair_value_mem hf (hd ▸ hx))

/-!
### Why Infinity really yields an infinite set

At the start, Infinity asserted a set containing $\varnothing$ and
closed under successor. We have
now justified its name using the chapter's precise definition of
finiteness. A finite set is one in bijection with a natural number.

**Proposition.** The set $\omega$ is infinite: it is not in bijection
with any natural number.

<details class="proof" markdown="1">
<summary>Proof</summary>

We proved that every such set is Tarski-finite, while $\omega$ is not
Tarski-finite. Indeed, the family $\omega$ itself is a nonempty subfamily
of $\mathcal P(\omega)$: every natural number is a subset of $\omega$.
This family has no inclusion-maximal member, because each natural number
has a strictly larger successor in the same family.

Consequently $\omega$ cannot be in bijection with any natural number.
It is an infinite set in the counting sense.

</details>

The conclusion depends on
having first proved the properties of natural numbers and the
connection between the two notions of finiteness; closure alone was
not being used as an unexplained substitute for those arguments.
-/

/-- **Source:** Jech p.3 item 1.6 and exercise preamble pp.13–14.
**Statement:** An infinite set exists, where finite means bijective with a set-coded natural number.
**Proof idea:** The least inductive set is Tarski-infinite, whereas every finite set is Tarski-finite.
**Formalization:** The complete finiteness definition is supplied by the exercise development.
**Axiom note:** The existence of `omega` enters through the explicitly documented Infinity bridge. -/
theorem infinite_set_exists : ∃ X : V, InfiniteSet X :=
  ⟨omega, omega_infiniteSet⟩

/-!
### Replacement in the language of ordinary functions

The class-restriction theorem from the Replacement discussion can now
be read in the chapter's ordinary function vocabulary. If $R$ is a single-valued
class relation and $A$ is a set, then

$$\{\langle x,y\rangle:x\in A\ \text{and}\ R(x,y)\}$$

is a set function. Its domain consists exactly of the members of $A$
where $R$ is defined.

<details class="proof" markdown="1">
<summary>Proof</summary>

The proof first obtains the set of pairs by
Replacement, then checks that every member is a pair and that equal
first coordinates have equal second coordinates. These checks turn an
existence result about sets into the promised function result.

</details>

-/

/-- **Source:** Jech p.13, restriction form of Replacement.
**Statement:** Restricting a partial single-valued class relation to a set gives an ordinary set-coded function whose graph has exactly the intended pairs.
**Proof idea:** Construct the graph by partial Replacement and use pair injectivity to verify its functionality.
**Formalization:** The domain is the part of the restricting set where the class relation is defined; totality is not presumed. -/
theorem class_function_restriction_isFunction {R : V → V → Prop}
    (hR : Jech.Foundations.SingleValued R) (A : V) :
    ∃ f : V, IsFunction f ∧
      (∀ x y, kpair x y ∈ˢ f ↔ x ∈ˢ A ∧ R x y) ∧
      ∀ x, x ∈ˢ dom f ↔ x ∈ˢ A ∧ ∃ y, R x y := by
  obtain ⟨f, hmem⟩ := Jech.Foundations.class_function_restriction_exists hR A
  have hp : ∀ x y, kpair x y ∈ˢ f ↔ x ∈ˢ A ∧ R x y := by
    intro x y
    constructor
    · intro h
      obtain ⟨a, ha, b, hab, he⟩ := (hmem _).mp h
      obtain ⟨rfl, rfl⟩ := kpair_inj he
      exact ⟨ha, hab⟩
    · rintro ⟨hx, hxy⟩
      exact (hmem _).mpr ⟨x, hx, y, hxy, rfl⟩
  refine ⟨f, ⟨?_, ?_⟩, hp, ?_⟩
  · intro p h
    obtain ⟨x, _, y, _, he⟩ := (hmem p).mp h
    exact ⟨x, y, he⟩
  · intro x y z hy hz
    exact hR x y z ((hp x y).mp hy).2 ((hp x z).mp hz).2
  · intro x
    rw [mem_dom]
    exact ⟨fun ⟨y, hy⟩ => ⟨((hp x y).mp hy).1, y, ((hp x y).mp hy).2⟩,
      fun ⟨hx, y, hxy⟩ => ⟨y, (hp x y).mpr ⟨hx, hxy⟩⟩⟩

/-!
### What the chapter has established

Starting with membership, we have acquired a language for sets and
classes, justified the familiar elementary operations, encoded ordered
data, and developed relations, functions, equivalence classes, natural
numbers, and finiteness. These constructions give later mathematics a
common foundation. The point of the encodings is that their defining
laws have been proved; once those laws are available, one can reason
about functions and numbers through their mathematical properties.

The distinction between a class description and an existing set remains
our guiding discipline. Later chapters extend these constructions and
investigate the strength of the axioms. In particular, the ordinal
approach to natural numbers belongs to Chapter 2, the systematic study
of Choice to Chapter 5, and Regularity and the treatment of proper
class equivalence classes to Chapter 6. Those are forward references,
not additional results proved in the present chapter.

### Historical perspective

The historical outline in Jech's notes (Chapter 1, p. 15) places the
axioms after the mathematical ideas they were designed to support.
Bolzano's early work considered infinite collections and introduced
the term *Menge*. Cantor developed set theory into a systematic subject,
with one-to-one correspondences as the central tool for comparing
sizes. This led to cardinal numbers, while the study of order led to
ordinal numbers; his work on the real line also helped shape topology.
These themes organize much of the next three chapters.

Two dates in that development mark different kinds of question.
Cantor's 1874 work showed that the real numbers are uncountable while
the algebraic real numbers are countable. His 1878 formulation of the
Continuum Hypothesis asked how the size of the real line fits among
infinite cardinalities. The present chapter supplies the language of
sets and functions in which those questions can be made precise;
it does not yet prove the later cardinality results.

Jech attributes the 1908 axiomatization to Zermelo, with Replacement
and Regularity absent from that original list. Replacement was added
through the work of Fraenkel in 1922 and Skolem. The finiteness
comparison used in Exercises 1.12 and 1.13 is credited to Tarski's
1925 work. Its role here is instructive: an apparently qualitative
condition on families of subsets recovers the numerical notion of
having finitely many elements.

For historical sources, Jech points to Cantor's collected works
(1932), Hausdorff's 1914 book, and the cited collected work of Skolem
(1970, pp. 137–152), among the references in the supplied volume.
These are historical pointers, not additional formal assumptions.
The appendices below explain the precise foundation and the scope of
the verification used for this Lean development.
-/

end Jech.Chapter01
