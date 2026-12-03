import Jech.Chapter07.ProvableEquivalence

/-!
# A set-sized interpretation for pure logic

## Realizing the consistency witness in the same universe

The singleton interpretation used in the soundness proof can itself
be presented entirely by internal sets. Take the domain
$D=\{\varnothing\}$. For a function symbol of arity $n$, its
interpretation is the constant graph from the internal tuple space
$D^n$ to $D$. For a relation symbol of arity $n$, its interpretation
is the empty subset of $D^n$. The assignments of interpretations to
all symbols are internal function graphs as well.

Every term has the unique possible value $\varnothing$. Interpreted
argument lists are the corresponding constant tuples. A universal
quantifier ranges over the actual set $D$, and an existential quantifier
asks for a member of that same set. Since $D$ contains exactly one
element, these two clauses reduce to the truth of their body. Thus the
earlier singleton truth function agrees exactly with this set-sized
interpretation on all well-formed expressions.

<details class="proof" markdown="1">
<summary>The internal model and the semantic bridge</summary>

Graph construction supplies the symbol assignments. Evaluating the
function-symbol graph returns the constant operation on the prescribed
tuple space; evaluating the relation-symbol graph returns the empty
relation. Each constant tuple has the required finite domain and values
in $D$. For formulas, structural induction handles the connectives.
For either quantifier, the witness $\varnothing\in D$ proves one
direction, and the induction hypothesis supplies the other. Hence the
proved finite-proof soundness theorem applies to this actual internal
model, with no additional model-existence assumption.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter04
open FirstOrderSyntax

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, interpretation used to establish
nontriviality of the p.79 example. **Definition:** A set-sized structure
has a nonempty internal carrier and actual symbol-interpretation graphs,
with operations and relations on the stipulated tuple spaces.
**Rationale:** This states the usual data of a first-order structure.
**Formalization:** Every carrier, tuple space, relation and operation graph is a V-object. -/
structure FirstOrderSetStructure (L : FirstOrderLanguage V) where
  carrier : V
  nonempty : ∃ x, x ∈ˢ carrier
  functions : V
  functions_on : IsFunctionOn functions L.functions
  function_typed : ∀ f, f ∈ˢ L.functions →
    IsFunctionFrom (value functions f) (functionSet (value L.functionArity f) carrier) carrier
  relations : V
  relations_on : IsFunctionOn relations L.relations
  relation_typed : ∀ r, r ∈ˢ L.relations →
    value relations r ⊆ˢ functionSet (value L.relationArity r) carrier

/-- **Source:** Jech, Chapter 7, consistency witness for pure logic,
p.79. **Definition:** The singleton-domain structure interprets every
function constantly and every relation as empty.
**Rationale:** It exists for every language, including empty symbol sets.
**Formalization:** The complete structure data and all typing laws are constructed internally. -/
noncomputable def firstOrderSingletonModel (L : FirstOrderLanguage V) : FirstOrderSetStructure L where
  carrier := sing empty
  nonempty := ⟨empty, mem_sing.mpr rfl⟩
  functions := graph L.functions
    (fun f => graph (functionSet (value L.functionArity f) (sing empty)) (fun _ => empty))
  functions_on := ⟨graph_isFunction _ _, dom_graph _ _⟩
  function_typed := by
    intro f hf
    rw [value_graph_on _ _ hf]
    exact graph_isFunctionFrom (fun _ _ => mem_sing.mpr rfl)
  relations := graph L.relations (fun _ => empty)
  relations_on := ⟨graph_isFunction _ _, dom_graph _ _⟩
  relation_typed := by
    intro r hr
    rw [value_graph_on _ _ hr]
    exact empty_subset _

/-- **Source:** Jech, Chapter 7, interpretation of relation symbols
in the p.79 consistency witness. **Statement:** Every stipulated
relation symbol has exactly the empty interpretation.
**Proof:** Evaluate its constant symbol-assignment graph.
**Formalization:** The symbol membership premise fixes the graph's domain. -/
theorem firstOrderSingletonModel_relation {L : FirstOrderLanguage V} {r : V}
    (hr : r ∈ˢ L.relations) : value (firstOrderSingletonModel L).relations r = empty :=
  value_graph_on _ _ hr

/-- **Source:** Jech, Chapter 7, interpretation of finite argument
lists, p.79. **Definition:** The constant internal tuple of the
argument list's exact finite length.
**Rationale:** Every term has the unique singleton-domain value.
**Formalization:** The tuple is an actual function graph on an internal finite ordinal. -/
noncomputable def FirstOrderSyntax.singletonTuple (args : FirstOrderSyntax V) : V :=
  graph (vnat args.argumentLength) (fun _ => empty)

/-- **Source:** Jech, Chapter 7, typed singleton tuples, p.79.
**Statement:** Interpreted arguments form a tuple of exactly their
finite length in the singleton domain.
**Proof:** Its graph is constant with that domain.
**Formalization:** Symbol arities agree with this domain by syntactic well-formedness. -/
theorem FirstOrderSyntax.singletonTuple_function (args : FirstOrderSyntax V) :
    IsFunctionFrom args.singletonTuple (vnat args.argumentLength) (sing empty) :=
  graph_isFunctionFrom (fun _ _ => mem_sing.mpr rfl)

/-- **Source:** Jech, Chapter 7, function-symbol interpretation in
the p.79 witness. **Statement:** A well-formed function application
evaluates to the unique singleton member.
**Proof:** The argument tuple has the prescribed arity and the operation
graph is constant. **Formalization:** Checks the actual nested graph evaluations. -/
theorem firstOrderSingletonModel_application {L : FirstOrderLanguage V}
    {f : V} {args : FirstOrderSyntax V} (h : (FirstOrderSyntax.func f args).WellFormed L) :
    value (value (firstOrderSingletonModel L).functions f) args.singletonTuple = empty := by
  have htuple : args.singletonTuple ∈ˢ functionSet (value L.functionArity f) (sing empty) := by
    apply mem_functionSet.mpr
    rw [← h.2.2.2]
    exact args.singletonTuple_function
  change value (value (graph L.functions _) f) args.singletonTuple = empty
  rw [value_graph_on _ _ h.1, value_graph_on _ _ htuple]

/-- **Source:** Jech, Chapter 7, actual singleton-model formula
interpretation, p.79. **Definition:** Interpret atomic formulas by the
singleton structure, connectives logically, and quantifiers over its
actual internal carrier.
**Rationale:** This realizes the earlier soundness witness as a set-sized model.
**Formalization:** Variable assignments are unique; every term denotes the empty set. -/
noncomputable def FirstOrderSyntax.singletonRealize (L : FirstOrderLanguage V) :
    FirstOrderSyntax V → Prop
  | .equal _ _ => (empty : V) = empty
  | .rel r args => args.singletonTuple ∈ˢ value (firstOrderSingletonModel L).relations r
  | .neg φ => ¬ φ.singletonRealize L
  | .conj φ ψ => φ.singletonRealize L ∧ ψ.singletonRealize L
  | .disj φ ψ => φ.singletonRealize L ∨ ψ.singletonRealize L
  | .imp φ ψ => φ.singletonRealize L → ψ.singletonRealize L
  | .iff φ ψ => φ.singletonRealize L ↔ ψ.singletonRealize L
  | .all _ φ => ∀ a, a ∈ˢ (firstOrderSingletonModel L).carrier → φ.singletonRealize L
  | .ex _ φ => ∃ a, a ∈ˢ (firstOrderSingletonModel L).carrier ∧ φ.singletonRealize L
  | _ => False

/-- **Source:** Jech, Chapter 7, exact semantic bridge for the
Lindenbaum consistency witness, p.79. **Statement:** The actual internal
singleton interpretation agrees with the proved singleton truth function.
**Proof:** Structural induction, using the empty relation interpretation
and the singleton's unique member for both quantifiers.
**Formalization:** Every quantifier in the interpretation ranges over the same internal set. -/
theorem FirstOrderSyntax.singletonRealize_iff {L : FirstOrderLanguage V}
    {φ : FirstOrderSyntax V} (hφ : φ.WellFormed L) :
    φ.singletonRealize L ↔ φ.singletonTruth := by
  induction φ with
  | rel r args _ =>
      rw [singletonRealize, firstOrderSingletonModel_relation hφ.1]
      exact ⟨fun h => not_mem_empty _ h, False.elim⟩
  | neg φ ih => exact not_congr (ih hφ.1)
  | conj φ ψ ihφ ihψ => exact and_congr (ihφ hφ.1) (ihψ hφ.2.2.1)
  | disj φ ψ ihφ ihψ => exact or_congr (ihφ hφ.1) (ihψ hφ.2.2.1)
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ hφ.1) (ihψ hφ.2.2.1)
  | iff φ ψ ihφ ihψ => exact iff_congr (ihφ hφ.1) (ihψ hφ.2.2.1)
  | all x φ ih =>
      exact ⟨fun h => (ih hφ.1).mp (h empty (mem_sing.mpr rfl)),
        fun h _ _ => (ih hφ.1).mpr h⟩
  | ex x φ ih =>
      exact ⟨fun ⟨_, _, h⟩ => (ih hφ.1).mp h,
        fun h => ⟨empty, mem_sing.mpr rfl, (ih hφ.1).mpr h⟩⟩
  | _ => simp [singletonRealize, singletonTruth]

/-- **Source:** Jech, Chapter 7, proved consistency interpretation,
p.79. **Statement:** Every formula with an internal finite proof is
true in the constructed singleton set model.
**Proof:** Combine concrete proof soundness with the exact semantic bridge.
**Formalization:** This supplies a model and a soundness theorem rather
than an additional consistency premise for the algebra construction. -/
theorem FirstOrderProvable.singleton_model_sound {L : FirstOrderLanguage V}
    {φ : FirstOrderSyntax V} (h : FirstOrderProvable L φ) : φ.singletonRealize L :=
  (FirstOrderSyntax.singletonRealize_iff h.formula.1).mpr h.singleton_sound

end Jech.Chapter07
