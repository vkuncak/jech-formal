import Jech.Chapter01.Classes
import Init.Data.Fin.Lemmas

/-!
## Why we need a language

A phrase such as “the elements satisfying a property” is useful only if
we know what counts as a property. We will use first-order formulas built
from equality and membership. This makes the axioms precise without
restricting us to a short list of familiar examples.

An *atomic formula* has one of the forms $x=y$ or $x\in y$. Starting with
these, we form conjunctions, disjunctions, negations, implications, and
logical equivalences. We can also quantify over sets. Thus

$$\forall z\,(z\in x\rightarrow z\in y)$$

is a formula. It says that $x$ is a subset of $y$. The symbol $\subseteq$
will be an abbreviation for this formula, not an extra primitive relation.
Likewise, the convenient symbols we introduce for pairs, unions, and
functions will acquire meanings through their membership descriptions.

A formula is a finite expression, even though a quantifier can range over
an infinite universe of sets. This distinction matters. An axiom schema
has an instance for each finite formula; it is not a permission to add an
infinitely long conjunction or a condition expressed in some unspecified
richer language.
-/

namespace Jech.Chapter01

open ConLeche ConLeche.SetTheory

universe u

/--
**Source:** Jech, Chapter 1, p. 5, formulas of set theory.
**Definition.** Formulas are finite expressions built from variable equality,
membership, propositional connectives, and quantifiers over sets.
**Rationale.** The language has no primitive set constructors or function
symbols. **Formalization.** `Formula n` has `n` available free-variable slots;
a quantified body has one extra slot for the bound variable.
-/
inductive Formula : Nat → Type where
  /-- Equality of two variable slots; the atomic equality formula of p. 5. -/
  | equal {n : Nat} (i j : Fin n) : Formula n
  /-- Membership of two variable slots; the atomic membership formula of p. 5. -/
  | member {n : Nat} (i j : Fin n) : Formula n
  /-- Negation of a formula; the propositional connective of p. 5. -/
  | neg {n : Nat} (φ : Formula n) : Formula n
  /-- Conjunction of two formulas; both conjuncts use the same free slots. -/
  | conj {n : Nat} (φ ψ : Formula n) : Formula n
  /-- Disjunction of two formulas; either constituent may hold. -/
  | disj {n : Nat} (φ ψ : Formula n) : Formula n
  /-- Implication between formulas, included as the book's logical abbreviation. -/
  | imp {n : Nat} (φ ψ : Formula n) : Formula n
  /-- Equivalence between formulas, included as the book's logical abbreviation. -/
  | iff {n : Nat} (φ ψ : Formula n) : Formula n
  /-- Universal quantification: slot zero is bound and older slots shift by one. -/
  | forallF {n : Nat} (φ : Formula (n + 1)) : Formula n
  /-- Existential quantification with the same de Bruijn slot convention. -/
  | existsF {n : Nat} (φ : Formula (n + 1)) : Formula n

variable {V : Type u} [SetTheory V]

/-!
### Free variables and fixed parameters

In the subset formula above, $x$ and $y$ are free: changing their assigned
values can change whether the formula is true. The variable $z$ is bound
by the quantifier. Its role is to test all possible members, and renaming
that bound variable does not change the mathematical condition.

A *parameter* is simply a free variable whose value we temporarily hold
fixed. For example, with a set $a$ fixed, the formula $x\in a$ describes a
condition on $x$. The same formula can define different collections when
the parameter $a$ is changed. There is no new kind of object called a
parameter; it is a role played by an ordinary set.

Our notation $\varphi(x,p_1,\ldots,p_n)$ promises that all free variables
are among the displayed ones. It does not promise that each displayed
variable actually occurs. A condition independent of $p_n$ is still
allowed. Keeping this distinction avoids unnecessary special cases in
schemas with a fixed list of available variables.

The formal representation assigns finite slots to variables. Under a
quantifier, a new slot receives the quantified value and the existing
slots move over. Readers need not manage those slot numbers to understand
the mathematics; they ensure that the code implements binding without
accidentally capturing a free variable.
-/

/--
**Source:** Jech, Chapter 1, p. 5, quantifier interpretation.
**Definition.** Extend an assignment by putting the quantified value in slot
zero and shifting the old variables to successor slots.
**Rationale.** This implements binding without variable-name capture.
**Formalization.** Assignments are external finite functions into the same `V`.
-/
def extendEnv {n : Nat} (x : V) (ρ : Fin n → V) : Fin (n + 1) → V :=
  Fin.cases x ρ

/-!
### A formula and its meaning are different objects

The written formula $x\in y$ is a piece of syntax. Whether it holds depends
on which sets are assigned to $x$ and $y$. Interpreting a formula means
replacing each atomic assertion by its truth in the set universe and then
following the logical connectives and quantifiers recursively.

For instance, interpreting $\exists z\,(z\in x\land z\notin y)$ asks for a
set belonging to $x$ but not to $y$. Its negation says that no such witness
exists, which is exactly the subset condition. This example illustrates
how a definition can be checked by expanding it into the basic language.

Two assignments that give every available variable the same value must
give the same truth value to every formula. The next formal result records
that elementary invariance. It is about the meanings of formulas; it does
not silently identify syntax with truth.
-/

/--
**Source:** Jech, Chapter 1, p. 5, meanings of formulas.
**Definition.** Interpret equality and membership in `V`, use Lean's logical
connectives for propositional structure, and quantify over `V` for set
quantifiers. **Rationale.** This recursively assigns a proposition to finite
syntax and an assignment. **Formalization.** It is a shallow semantic
interpretation in the stipulated ConLeche universe, not a new model foundation.
-/
def Formula.Realize : {n : Nat} → Formula n → (Fin n → V) → Prop
  | _, .equal i j, ρ => ρ i = ρ j
  | _, .member i j, ρ => ρ i ∈ˢ ρ j
  | _, .neg φ, ρ => ¬ φ.Realize ρ
  | _, .conj φ ψ, ρ => φ.Realize ρ ∧ ψ.Realize ρ
  | _, .disj φ ψ, ρ => φ.Realize ρ ∨ ψ.Realize ρ
  | _, .imp φ ψ, ρ => φ.Realize ρ → ψ.Realize ρ
  | _, .iff φ ψ, ρ => φ.Realize ρ ↔ ψ.Realize ρ
  | _, .forallF φ, ρ => ∀ x : V, φ.Realize (extendEnv x ρ)
  | _, .existsF φ, ρ => ∃ x : V, φ.Realize (extendEnv x ρ)

/--
**Source:** Jech, Chapter 1, p. 5, interpretation of free variables.
**Statement.** Pointwise equal variable assignments give equivalent
interpretations of any formula. **Proof.** Function extensionality identifies
the assignments. **Formalization.** This is semantic assignment invariance,
not a syntactic substitution theorem.
-/
theorem realize_congr {n : Nat} (φ : Formula n) {ρ σ : Fin n → V}
    (h : ∀ i, ρ i = σ i) : φ.Realize ρ ↔ φ.Realize σ := by
  have he : ρ = σ := funext h
  rw [he]

/-!
### Sentences and bounded quantifiers

A formula with no free variables is a *sentence*. Once the membership
universe has been fixed, a sentence makes a claim without requiring a
further assignment of parameters. The axioms of Extensionality, Pairing,
and Union can each be expressed as sentences. A schema supplies many
sentences by filling a formula-shaped place in a general pattern.

Two abbreviations will occur constantly:

$$
(\forall x\in A)\,P(x)\quad\text{means}\quad
\forall x\,(x\in A\rightarrow P(x)),
$$

$$
(\exists x\in A)\,P(x)\quad\text{means}\quad
\exists x\,(x\in A\land P(x)).
$$

Notice the different connectives. A bounded universal statement puts no
requirement on objects outside $A$, so it uses implication. A bounded
existential statement must produce a witness inside $A$, so it uses
conjunction. If $A$ is empty, the first statement is true and the second
is false. This is often the quickest way to detect an incorrectly expanded
bounded quantifier.
-/

/--
**Source:** Jech, Chapter 1, p. 5, sentences.
**Definition.** A sentence is a formula with no free-variable slots.
**Rationale.** It needs no variable assignment to specify its meaning.
**Formalization.** This is the arity-zero type of the same syntax.
-/
abbrev Sentence := Formula 0

/--
**Source:** Jech, Chapter 1, p. 5, sentences and axioms.
**Definition.** A sentence holds when its interpretation under the unique
empty assignment holds. **Rationale.** There are no free variables to choose.
**Formalization.** Truth is relative to the given `SetTheory V` instance.
-/
def SentenceHolds (φ : Sentence) : Prop :=
  Formula.Realize (V := V) φ (fun i => Fin.elim0 i)

/--
**Source:** Jech, Chapter 1, p. 9, bounded universal quantification.
**Definition.** A bounded universal quantifier is an ordinary quantifier
whose body is conditional on membership in the bound set.
**Rationale.** It expands the book's displayed abbreviation.
**Formalization.** The bounding variable is shifted under the new quantifier.
-/
def Formula.boundedForall {n : Nat} (bound : Fin n)
    (φ : Formula (n + 1)) : Formula n :=
  .forallF (.imp (.member 0 bound.succ) φ)

/--
**Source:** Jech, Chapter 1, p. 9, bounded existential quantification.
**Definition.** A bounded existential quantifier requires both membership
in the bound set and the body formula.
**Rationale.** It expands the book's other displayed bounded-quantifier
abbreviation. **Formalization.** The old bound slot is shifted by one.
-/
def Formula.boundedExists {n : Nat} (bound : Fin n)
    (φ : Formula (n + 1)) : Formula n :=
  .existsF (.conj (.member 0 bound.succ) φ)

/--
**Source:** Jech, Chapter 1, p. 9, bounded universal abbreviation.
**Statement.** Interpreting a bounded universal formula means that every
member of the interpreted bound satisfies its body.
**Proof.** Expand the connective, quantifier, and assignment definitions.
**Formalization.** The equivalence is definitional and uses no set axiom.
-/
theorem realize_boundedForall {n : Nat} (bound : Fin n)
    (φ : Formula (n + 1)) (ρ : Fin n → V) :
    (Formula.boundedForall bound φ).Realize ρ ↔
      ∀ x, x ∈ˢ ρ bound → φ.Realize (extendEnv x ρ) := Iff.rfl

/--
**Source:** Jech, Chapter 1, p. 9, bounded existential abbreviation.
**Statement.** Interpreting a bounded existential formula means that some
member of the interpreted bound satisfies its body.
**Proof.** Expand the syntax and interpretation definitions.
**Formalization.** This is the exact semantics of the displayed abbreviation.
-/
theorem realize_boundedExists {n : Nat} (bound : Fin n)
    (φ : Formula (n + 1)) (ρ : Fin n → V) :
    (Formula.boundedExists bound φ).Realize ρ ↔
      ∃ x, x ∈ˢ ρ bound ∧ φ.Realize (extendEnv x ρ) := Iff.rfl

/-!
## Describing a class by a formula

Fix values of the parameters in $\varphi(x,p_1,\ldots,p_n)$. The condition
now describes a *class*: the sets $x$ for which the formula holds. Calling
this a class does not assert that its members can be collected into a set.
It gives us a convenient way to discuss a condition and its satisfying
objects together.

A class is *definable with parameters* when it has such a description by
one finite formula and finitely many fixed sets. It is definable without
parameters when no fixed sets are needed. For example, the class of
members of a particular set $A$ is defined by $x\in A$, using $A$ as a
parameter. The universal class is defined without parameters by $x=x$.
Russell's class is also definable without parameters, using $x\notin x$.

The last example already warns us that definability and set existence are
different questions. Russell's condition is an exceptionally simple
formula, yet it cannot have a set representative. A more complicated
formula may define a subset of a known set and therefore have a perfectly
legitimate set representative by Separation.

For convenience, the formal development can also discuss an arbitrary
external predicate on sets. A separate definability condition records when
that predicate comes from first-order syntax with finite parameters.
Keeping that witness separate prevents the convenience of the surrounding
logic from becoming an unnoticed claim about the expressiveness of the
membership language.
-/

/--
**Source:** Jech, Chapter 1, pp. 5–6, classes given by formulas.
**Definition.** Fixing finitely many parameter values in a formula with one
additional free slot defines a class of sets.
**Rationale.** The extra slot ranges over potential class members.
**Formalization.** The resulting class is a Lean predicate, with the formula
and finite parameter list retained as explicit data.
-/
def formulaClass {n : Nat} (φ : Formula (n + 1)) (p : Fin n → V) : Class V :=
  fun x => φ.Realize (extendEnv x p)

/--
**Source:** Jech, Chapter 1, pp. 5–6, definable classes with parameters.
**Definition.** A class is first-order definable with finite parameters if
some formula and finite parameter assignment define exactly its members.
**Rationale.** This marks which arbitrary external class predicates have
object-language descriptions. **Formalization.** No assertion that every
Lean predicate is definable is made.
-/
def DefinableClass (C : Class V) : Prop :=
  ∃ n : Nat, ∃ φ : Formula (n + 1), ∃ p : Fin n → V,
    ∀ x, C x ↔ formulaClass φ p x

/--
**Source:** Jech, Chapter 1, pp. 5–6, defining a class by a formula.
**Statement.** Every class obtained from an explicit formula and finite
parameter assignment is first-order definable with parameters.
**Proof.** The given syntax and assignment are the required witnesses.
**Formalization.** This is a representation fact, with no set-sizedness claim.
-/
theorem formulaClass_definable {n : Nat} (φ : Formula (n + 1)) (p : Fin n → V) :
    DefinableClass (formulaClass φ p) :=
  ⟨n, φ, p, fun _ => Iff.rfl⟩

/--
**Source:** Jech, Chapter 1, p. 6, every set as a class.
**Statement.** The member class of a set is first-order definable using that
set as a parameter. **Proof.** Use the atomic membership formula.
**Formalization.** The distinguished variable is slot zero and the single
parameter is slot one.
-/
theorem classOf_definable (A : V) : DefinableClass (classOf A) :=
  ⟨1, .member 0 1, fun _ => A, fun _ => Iff.rfl⟩

/--
**Source:** Jech, Chapter 1, p. 6, the universal class.
**Statement.** The class of all sets is definable without parameters.
**Proof.** Every set satisfies its equality with itself.
**Formalization.** A parameter-free one-variable formula witnesses definability.
-/
theorem universalClass_definable : DefinableClass (universalClass : Class V) := by
  refine ⟨0, .equal 0 0, fun i => Fin.elim0 i, ?_⟩
  intro x
  exact ⟨fun _ => rfl, fun _ => True.intro⟩

/-!
### How a schema acquires a particular instance

Let $A$ be a set and fix the parameters of a formula $\varphi(x,p)$.
Separation gives a set $B$ characterized by

$$x\in B\quad\Longleftrightarrow\quad
x\in A\land\varphi(x,p).$$

The bound $A$ is indispensable. The formula may describe a proper class
when considered over the whole universe; Separation asks only for the
members of that class already lying in $A$. Extensionality ensures that
$B$ is unique.

For example, the formula $x\notin x$ can safely be used to separate a
subset of any specified $A$. The contradiction in unrestricted
comprehension did not make this formula unusable. It showed that no set
can represent its satisfying objects throughout the entire universe.

Several parameters present no new mathematical difficulty. We can keep a
finite tuple of their values fixed, or work with a formula having several
available parameter slots. Later, the injectivity of the tuple encoding
will justify recovering all the individual parameter values from the
packed tuple. The formal results here provide actual instances for every
finite list of parameters.
-/

/--
**Source:** Jech, Chapter 1, pp. 7–8, Separation equations (1.2)–(1.3).
**Statement.** Every first-order formula with one distinguished variable
and finitely many fixed parameters separates a unique subset of a set.
**Proof.** Apply the semantic Separation bridge to the interpreted formula.
**Formalization.** The formula argument ensures genuine finite first-order
syntax, unlike the more general arbitrary-predicate bridge.
**Axiom note.** The instance inherits the bridge's documented dependencies.
-/
theorem formula_separation {n : Nat} (φ : Formula (n + 1))
    (p : Fin n → V) (A : V) :
    ∃ B : V, (∀ x, x ∈ˢ B ↔ x ∈ˢ A ∧ formulaClass φ p x) ∧
      ∀ C, (∀ x, x ∈ˢ C ↔ x ∈ˢ A ∧ formulaClass φ p x) → C = B :=
  Jech.Foundations.separation (formulaClass φ p) A

/-!
### Functional formulas and Replacement

A formula with two distinguished free variables can describe a relation
between an input $x$ and an output $y$. The property needed for Replacement
is *single-valuedness*: whenever the formula relates the same input to
$y$ and to $z$, the outputs must agree. An input is allowed to have no
output at all.

With this hypothesis, the outputs associated with inputs in a set $A$
form a set:

$$B=\{y:(\exists x\in A)\,\varphi(x,y,p)\}.$$

Unlike Separation, this principle does not require a set of possible
outputs to be supplied in advance. The inputs provide the size control,
and uniqueness prevents one input from contributing an arbitrary class
of outputs. We will return to the construction and its partial-function
qualification after developing functions and finite sets.
-/

/--
**Source:** Jech, Chapter 1, p. 13, formulas defining class functions.
**Definition.** A formula with two distinguished variables and finitely
many parameters defines an external binary relation.
**Rationale.** Slots zero and one represent input and output.
**Formalization.** The other slots carry the fixed finite parameter assignment.
-/
def formulaRelation {n : Nat} (φ : Formula (n + 2))
    (p : Fin n → V) : ClassRelation V :=
  fun x y => φ.Realize (extendEnv x (extendEnv y p))

/--
**Source:** Jech, Chapter 1, p. 13, Replacement equation (1.7).
**Statement.** If a first-order formula with fixed finite parameters defines
a single-valued relation, its outputs on inputs from any set form a set.
**Proof.** Apply the partial relational Replacement bridge to its interpretation.
**Formalization.** There is no totality premise: inputs without a related
output contribute nothing, exactly as in (1.7).
**Axiom note.** The implementation bridge uses ConLeche's stronger total
Lean-function image internally and records that adaptation explicitly.
-/
theorem formula_replacement {n : Nat} (φ : Formula (n + 2)) (p : Fin n → V)
    (hφ : Jech.Foundations.SingleValued (formulaRelation φ p)) (A : V) :
    ∃ B : V, ∀ y, y ∈ˢ B ↔ ∃ x, x ∈ˢ A ∧ formulaRelation φ p x y :=
  Jech.Foundations.replacement_for_functional_relation (formulaRelation φ p) hφ A

/-!
### Checking the language against an axiom

Extensionality says that two sets with exactly the same members are equal.
In the basic language it becomes the closed sentence

$$\forall x\,\forall y\,
\bigl[(\forall z\,(z\in x\leftrightarrow z\in y))\rightarrow x=y\bigr].$$

The variables $x$ and $y$ name the sets being compared; $z$ is the arbitrary
test member. This is a useful example of how nested quantifiers organize
an otherwise familiar mathematical statement. Interpreting the encoded
sentence gives precisely the extensionality principle of our set universe.
The check connects the syntax we have just introduced with an actual axiom.

The final two results put the earlier warning in a compact form: Russell's
class has a parameter-free definition, and it has no set representative.
A definition can succeed as a formula while failing as a proposed set.
That distinction will guide every construction that follows.
-/

/--
**Source:** Jech, Chapter 1, pp. 3 and 6, Extensionality.
**Definition.** The closed first-order extensionality sentence says that two
sets with the same members are equal.
**Rationale.** It illustrates the exact syntax of a textbook axiom.
**Formalization.** De Bruijn indices refer to the two outer set variables
and the innermost test member.
-/
def extensionalitySentence : Sentence :=
  .forallF (.forallF (.imp
    (.forallF (.iff (.member 0 2) (.member 0 1)))
    (.equal 1 0)))

/--
**Source:** Jech, Chapter 1, pp. 3 and 6, Extensionality.
**Statement.** The given ConLeche universe satisfies the first-order
extensionality sentence. **Proof.** Its interpretation is exactly the
primitive extensionality field.
**Formalization.** This checks the syntax-to-semantics connection on an axiom.
**Axiom note.** Uses only membership and Extensionality.
-/
theorem extensionalitySentence_holds : SentenceHolds (V := V) extensionalitySentence := by
  change ∀ x y : V, (∀ z : V, z ∈ˢ x ↔ z ∈ˢ y) → x = y
  intro x y h
  exact SetTheory.ext h

/--
**Source:** Jech, Chapter 1, p. 4, Russell's definable class.
**Statement.** The class of sets not belonging to themselves is definable
without parameters. **Proof.** Negate the atomic self-membership formula.
**Formalization.** Definability does not entail having a set representative.
-/
theorem russellClass_definable : DefinableClass (fun x : V => ¬ x ∈ˢ x) :=
  ⟨0, .neg (.member 0 0), fun i => Fin.elim0 i, fun _ => Iff.rfl⟩

/--
**Source:** Jech, Chapter 1, p. 4, Russell's paradox.
**Statement.** The first-order-definable Russell class is a proper class.
**Proof.** A set representative would give the contradictory self-membership
equivalence of Russell's argument.
**Formalization.** Together with `russellClass_definable`, this separates
being first-order definable from being set-sized.
**Axiom note.** No Regularity, Separation, or universe-chain field is used.
-/
theorem russellClass_proper : ProperClass (fun x : V => ¬ x ∈ˢ x) := by
  rintro ⟨R, hR⟩
  exact russell_no_set ⟨R, fun x => (hR x).symm⟩

end Jech.Chapter01
