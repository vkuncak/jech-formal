import Jech.Chapter02.CantorNormalFormBridge

/-!
# Sentences as finite syntax

## What the Lindenbaum example must identify

The logical example on p.79 starts with an arbitrary first-order
language. Its Boolean elements are classes of **sentences**, and the
equivalence relation is **provable** equivalence. Truth in one chosen
structure would give a different relation. We therefore construct
syntax and a finite proof calculus before forming the quotient.

A language consists of two sets of symbols and arity functions into
$\omega$: function symbols, including constants of arity zero, and
relation symbols. Equality is logical and is available even when both
symbol sets are empty. Variables have natural-number names. An
argument list is finite, and its length must equal the symbol's arity.
No countability assumption is placed on either symbol set.

The auxiliary datatype below distinguishes terms, argument lists and
formulas in a single finite tree. The well-formedness test checks their
sorts at every constructor. This representation makes structural
induction explicit; it does not replace the internal set of syntax.
The next module injectively codes these trees by tagged ordered pairs
and constructs the actual sentence carrier by Separation.

### Binding and substitution

In $\forall x\,\varphi$, occurrences of $x$ governed by this quantifier
are bound. A sentence has no free occurrences of any variable.
Substitution replaces only free occurrences and stops at a quantifier
binding the variable being replaced. The familiar *free-for* condition
prevents a variable of the replacement term from being captured by a
different quantifier. Our proof calculus retains that condition in its
quantifier and equality schemes.

There is a sentence in every language: $\forall x\,(x=x)$.
It will supply a fixed tautology; conjoining it with its negation supplies
a contradiction. Thus the example does not require a named constant or
a relation symbol to furnish its zero and unit.

<details class="proof" markdown="1">
<summary>Why substitution preserves the grammatical sorts</summary>

A substituted variable is replaced by a term, so its sort remains the
term sort. At an application or relation, substitution preserves the
argument-list spine and hence its length; each argument remains a term.
At a connective the induction hypotheses preserve the formula inputs.
At a quantifier binding the substituted variable the expression stays
unchanged, and otherwise the induction hypothesis applies to its body.
These observations give both sort preservation and well-formedness.
They are syntactic statements and require no interpretation or Choice.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, arbitrary first-order language in the
Lindenbaum example, p.79. **Definition:** Function and relation symbols
form internal sets with internal arity maps into omega.
**Rationale:** This includes arbitrary set-sized languages and constants.
**Formalization:** Both arity functions are actual set-coded graphs. -/
structure FirstOrderLanguage (V : Type u) [SetTheory V] where
  functions : V
  relations : V
  functionArity : V
  relationArity : V
  functionArity_function : IsFunctionFrom functionArity functions omega
  relationArity_function : IsFunctionFrom relationArity relations omega

/-- **Source:** Jech, Chapter 7, finite first-order syntax underlying p.79.
**Definition:** Finite raw syntax has variables, symbol applications,
finite argument-list constructors, equality, relations, connectives and
quantifiers. **Rationale:** One finite tree supports structural induction.
**Formalization:** This auxiliary datatype is injectively coded into the
same internal universe in the following module; it is not the algebra carrier. -/
inductive FirstOrderSyntax (V : Type u) where
  | var (x : Nat)
  | func (f : V) (args : FirstOrderSyntax V)
  | nil
  | cons (term args : FirstOrderSyntax V)
  | equal (s t : FirstOrderSyntax V)
  | rel (r : V) (args : FirstOrderSyntax V)
  | neg (φ : FirstOrderSyntax V)
  | conj (φ ψ : FirstOrderSyntax V)
  | disj (φ ψ : FirstOrderSyntax V)
  | imp (φ ψ : FirstOrderSyntax V)
  | iff (φ ψ : FirstOrderSyntax V)
  | all (x : Nat) (φ : FirstOrderSyntax V)
  | ex (x : Nat) (φ : FirstOrderSyntax V)

namespace FirstOrderSyntax

/-- **Source:** Jech, Chapter 7, grammatical distinctions in the
Lindenbaum example, p.79. **Definition:** The root sort is term, argument
list or formula, represented by zero, one or two.
**Rationale:** Well-formedness checks every constructor's input sorts.
**Formalization:** The tag alone does not assert well-formedness. -/
def sort : FirstOrderSyntax V → Nat
  | .var _ | .func _ _ => 0
  | .nil | .cons _ _ => 1
  | _ => 2

/-- **Source:** Jech, Chapter 7, finite symbol arities in the p.79
example. **Definition:** The length of an argument-list spine.
**Rationale:** A symbol application must have its stipulated number of
arguments. **Formalization:** Ill-sorted expressions are rejected separately. -/
def argumentLength : FirstOrderSyntax V → Nat
  | .cons _ args => args.argumentLength + 1
  | _ => 0

/-- **Source:** Jech, Chapter 7, well-formed first-order expressions,
p.79. **Definition:** Recursively check symbol membership, exact arities
and all input sorts. **Rationale:** Terms and formulas are finite
grammatical objects, not arbitrary predicates.
**Formalization:** Arity equality uses the internal numeral and arity graph. -/
def WellFormed (L : FirstOrderLanguage V) : FirstOrderSyntax V → Prop
  | .var _ => True
  | .func f args => f ∈ˢ L.functions ∧ args.WellFormed L ∧ args.sort = 1 ∧
      (vnat args.argumentLength : V) = value L.functionArity f
  | .nil => True
  | .cons t args => t.WellFormed L ∧ t.sort = 0 ∧ args.WellFormed L ∧ args.sort = 1
  | .equal s t => s.WellFormed L ∧ s.sort = 0 ∧ t.WellFormed L ∧ t.sort = 0
  | .rel r args => r ∈ˢ L.relations ∧ args.WellFormed L ∧ args.sort = 1 ∧
      (vnat args.argumentLength : V) = value L.relationArity r
  | .neg φ => φ.WellFormed L ∧ φ.sort = 2
  | .conj φ ψ | .disj φ ψ | .imp φ ψ | .iff φ ψ =>
      φ.WellFormed L ∧ φ.sort = 2 ∧ ψ.WellFormed L ∧ ψ.sort = 2
  | .all _ φ | .ex _ φ => φ.WellFormed L ∧ φ.sort = 2

/-- **Source:** Jech, Chapter 7, terms in a first-order language, p.79.
**Definition:** A term is a well-formed expression of the term sort.
**Rationale:** It may replace a free variable in a formula.
**Formalization:** Its symbol and arity conditions are included. -/
def IsTerm (L : FirstOrderLanguage V) (t : FirstOrderSyntax V) : Prop :=
  t.WellFormed L ∧ t.sort = 0

/-- **Source:** Jech, Chapter 7, formulas in a first-order language,
p.79. **Definition:** A formula is a well-formed expression of the
formula sort. **Rationale:** Free variables are allowed at this stage.
**Formalization:** The sentence predicate adds closedness. -/
def IsFormula (L : FirstOrderLanguage V) (φ : FirstOrderSyntax V) : Prop :=
  φ.WellFormed L ∧ φ.sort = 2

/-- **Source:** Jech, Chapter 7, sentences in the Lindenbaum example,
p.79. **Definition:** A variable is free unless an enclosing quantifier
with the same name binds it. **Rationale:** Sentences require no assignment.
**Formalization:** Occurrence is recursively defined on the finite syntax. -/
def Free (x : Nat) : FirstOrderSyntax V → Prop
  | .var y => x = y
  | .func _ args | .rel _ args => args.Free x
  | .nil => False
  | .cons s t | .equal s t | .conj s t | .disj s t | .imp s t | .iff s t =>
      s.Free x ∨ t.Free x
  | .neg φ => φ.Free x
  | .all y φ | .ex y φ => x ≠ y ∧ φ.Free x

/-- **Source:** Jech, Chapter 7, the set S of all sentences, p.79.
**Definition:** A sentence is a formula with no free variable.
**Rationale:** Provable equivalence is later restricted to this carrier.
**Formalization:** The condition quantifies over all natural variable names. -/
def IsSentence (L : FirstOrderLanguage V) (φ : FirstOrderSyntax V) : Prop :=
  φ.IsFormula L ∧ ∀ x, ¬ φ.Free x

/-- **Source:** Jech, Chapter 7, first-order proof calculus behind
provability on p.79. **Definition:** Replace free occurrences of a
variable by a term, stopping at a quantifier binding that variable.
**Rationale:** Quantifier and equality schemes use this syntactic operation.
**Formalization:** Capture prevention is the separate explicit free-for condition. -/
def substitute : FirstOrderSyntax V → Nat → FirstOrderSyntax V → FirstOrderSyntax V
  | .var y, x, t => if x = y then t else .var y
  | .func f args, x, t => .func f (args.substitute x t)
  | .nil, _, _ => .nil
  | .cons s args, x, t => .cons (s.substitute x t) (args.substitute x t)
  | .equal s r, x, t => .equal (s.substitute x t) (r.substitute x t)
  | .rel r args, x, t => .rel r (args.substitute x t)
  | .neg φ, x, t => .neg (φ.substitute x t)
  | .conj φ ψ, x, t => .conj (φ.substitute x t) (ψ.substitute x t)
  | .disj φ ψ, x, t => .disj (φ.substitute x t) (ψ.substitute x t)
  | .imp φ ψ, x, t => .imp (φ.substitute x t) (ψ.substitute x t)
  | .iff φ ψ, x, t => .iff (φ.substitute x t) (ψ.substitute x t)
  | .all y φ, x, t => if x = y then .all y φ else .all y (φ.substitute x t)
  | .ex y φ, x, t => if x = y then .ex y φ else .ex y (φ.substitute x t)

/-- **Source:** Jech, Chapter 7, legitimate substitutions in the
first-order provability example, p.79. **Definition:** No binder passed
by a substituted occurrence captures a variable of the replacement term.
**Rationale:** This is the usual free-for side condition.
**Formalization:** A binder of the replaced variable blocks substitution. -/
def FreeFor : FirstOrderSyntax V → Nat → FirstOrderSyntax V → Prop
  | .var _, _, _ | .nil, _, _ => True
  | .func _ args, x, t | .rel _ args, x, t => args.FreeFor x t
  | .cons s r, x, t | .equal s r, x, t | .conj s r, x, t |
      .disj s r, x, t | .imp s r, x, t | .iff s r, x, t =>
      s.FreeFor x t ∧ r.FreeFor x t
  | .neg φ, x, t => φ.FreeFor x t
  | .all y φ, x, t | .ex y φ, x, t => x = y ∨ ((φ.Free x → ¬ t.Free y) ∧ φ.FreeFor x t)

omit [SetTheory V] in
/-- **Source:** Jech, Chapter 7, substitution infrastructure for p.79.
**Statement:** Substituting a term preserves every root sort and every
argument-list length. **Proof:** Structural induction; a variable is
replaced only by another term. **Formalization:** This is syntactic and
does not depend on any model or Choice principle. -/
theorem substitute_shape (x : Nat) {t : FirstOrderSyntax V} (ht : t.sort = 0)
    (φ : FirstOrderSyntax V) :
    (φ.substitute x t).sort = φ.sort ∧
      (φ.substitute x t).argumentLength = φ.argumentLength := by
  have htlen : t.argumentLength = 0 := by
    cases t <;> simp_all [sort, argumentLength]
  induction φ with
  | var y =>
      by_cases h : x = y
      · simp only [substitute, ite_eq_left h]
        exact ⟨ht, htlen⟩
      · simp [substitute, h, sort, argumentLength]
  | all y φ ih => by_cases h : x = y <;> simp [substitute, h, sort, argumentLength]
  | ex y φ ih => by_cases h : x = y <;> simp [substitute, h, sort, argumentLength]
  | cons s args ihs ihargs => simp [substitute, sort, argumentLength, ihargs.2]
  | _ => simp [substitute, sort, argumentLength]

/-- **Source:** Jech, Chapter 7, substitution infrastructure for the
Lindenbaum example, p.79. **Statement:** Substitution of a well-formed
term preserves well-formedness. **Proof:** Induct through the finite
syntax and retain the argument-list lengths.
**Formalization:** Capture is addressed independently by `FreeFor`. -/
theorem substitute_wellFormed {L : FirstOrderLanguage V} (x : Nat)
    {t φ : FirstOrderSyntax V} (ht : t.IsTerm L) (hφ : φ.WellFormed L) :
    (φ.substitute x t).WellFormed L := by
  induction φ with
  | var y => by_cases h : x = y <;> simp [substitute, h, WellFormed, ht.1]
  | nil => trivial
  | func f args ih =>
      exact ⟨hφ.1, ih hφ.2.1, (substitute_shape x ht.2 args).1.trans hφ.2.2.1,
        by rw [(substitute_shape x ht.2 args).2]; exact hφ.2.2.2⟩
  | rel r args ih =>
      exact ⟨hφ.1, ih hφ.2.1, (substitute_shape x ht.2 args).1.trans hφ.2.2.1,
        by rw [(substitute_shape x ht.2 args).2]; exact hφ.2.2.2⟩
  | cons s r ihs ihr | equal s r ihs ihr | conj s r ihs ihr | disj s r ihs ihr | imp s r ihs ihr | iff s r ihs ihr =>
      exact ⟨ihs hφ.1, (substitute_shape x ht.2 s).1.trans hφ.2.1,
        ihr hφ.2.2.1, (substitute_shape x ht.2 r).1.trans hφ.2.2.2⟩
  | neg φ ih => exact ⟨ih hφ.1, (substitute_shape x ht.2 φ).1.trans hφ.2⟩
  | all y φ ih | ex y φ ih =>
      by_cases he : x = y
      · simpa only [substitute, ite_eq_left he] using hφ
      · simp only [substitute, ite_eq_right he, WellFormed]
        exact ⟨ih hφ.1, (substitute_shape x ht.2 φ).1.trans hφ.2⟩

/-- **Source:** Jech, Chapter 7, first-order logical substitution,
p.79. **Statement:** Substituting a term in a formula gives a formula.
**Proof:** Combine well-formedness and sort preservation.
**Formalization:** The result has the same finite syntactic representation. -/
theorem IsFormula.substitute {L : FirstOrderLanguage V} {φ t : FirstOrderSyntax V}
    (hφ : φ.IsFormula L) (ht : t.IsTerm L) (x : Nat) :
    (φ.substitute x t).IsFormula L :=
  ⟨substitute_wellFormed x ht hφ.1, (substitute_shape x ht.2 φ).1.trans hφ.2⟩

/-- **Source:** Jech, Chapter 7, a tautology available in every
language, p.79. **Definition:** The sentence universally asserting
self-equality. **Rationale:** Empty symbol sets still supply a sentence.
**Formalization:** Uses only equality and the variable named zero. -/
def truth : FirstOrderSyntax V := .all 0 (.equal (.var 0) (.var 0))

/-- **Source:** Jech, Chapter 7, a contradiction in every language,
p.79. **Definition:** Conjoin the fixed tautology with its negation.
**Rationale:** This will represent the Boolean zero class.
**Formalization:** It is ordinary finite first-order syntax. -/
def falsity : FirstOrderSyntax V := .conj truth (.neg truth)

/-- **Source:** Jech, Chapter 7, existence of the zero and unit
representatives, p.79. **Statement:** The fixed tautology and
contradiction are sentences of every language.
**Proof:** Their only variable is bound by the universal quantifier.
**Formalization:** No nonlogical symbol or choice of sentence is assumed. -/
theorem truth_falsity_sentences (L : FirstOrderLanguage V) :
    (truth : FirstOrderSyntax V).IsSentence L ∧ falsity.IsSentence L := by
  simp [truth, falsity, IsSentence, IsFormula, WellFormed, sort, Free]

end FirstOrderSyntax
end Jech.Chapter07
