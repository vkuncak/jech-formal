import Jech.Chapter07.FirstOrderSyntaxCodes

/-!
# Provability and its finite witnesses

## The equivalence relation is syntactic

Write $\vdash\varphi$ when a finite proof derives $\varphi$ in pure
classical first-order logic with equality. There are no nonlogical
axioms here. Our Hilbert presentation permits propositional tautologies,
universal instantiation, distribution of a universal quantifier over
implication, vacuous quantification, the existential/universal duality,
reflexivity of equality, and substitution of equals. The inference
rules are modus ponens and universal generalization. Substitution
schemes require the explicit free-for conditions from the syntax module.

A propositional tautology is a formula whose propositional arrangement
holds under every valuation of its nonpropositional subformulas.
Quantified formulas are treated as whole atoms for this test. Thus the
test is about the finite Boolean structure of an expression; it is not
an oracle for validity in arbitrary first-order structures. We prove
that testing these valuations is equivalent to testing Boolean
assignments to the finite list of propositional atoms of the formula.

Proofs themselves are finite trees of actual sets. A leaf records a
logical scheme instance. A modus-ponens node records its two preceding
proofs, and a generalization node records a variable and a preceding
proof. Distinct tags distinguish the three rules. Pair closure bounds
all such codes, so Separation yields a genuine internal set of proofs.
Provability asserts the existence of one of these finite set witnesses.

### Why zero and unit remain distinct

Every language has a one-element interpretation: all function symbols
have their unique possible value, equality is true, and all relation
symbols are interpreted as false. In this interpretation both quantifiers
have the truth value of their body. Substitution of terms cannot change
a formula's truth value because all terms denote the same object.

Every logical scheme and inference rule preserves truth in this
interpretation. Hence a provable formula is true there, while the fixed
contradiction is false. This proves the nontriviality needed for the
Lindenbaum algebra. It is a soundness argument for an explicitly given
interpretation, not a completeness theorem and not an assumption that
truth and provability coincide.

<details class="proof" markdown="1">
<summary>Soundness and the internal proof bound</summary>

Induct on a proof. A tautological leaf is true under the valuation supplied
by the one-element interpretation. Universal instantiation and equality
substitution preserve truth by the substitution lemma. Quantifier
distribution and vacuity become implications of propositions into
themselves; existential duality is classical double negation. Equality
reflexivity is true. Modus ponens applies a true implication to its true
antecedent, and generalization preserves the truth of its body.

The same induction bounds the proof code. A leaf pairs a natural tag
with a well-formed formula code. Each inference forms finitely many
pairs from previous codes and natural tags. Every such pair belongs to
the already constructed closure. Thus no unbounded collection or
additional Choice principle is needed to collect the proof witnesses.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

namespace FirstOrderSyntax

/-- **Source:** Jech, Chapter 7, formula closure in the p.79 example.
**Statement:** Negation preserves formulas.
**Proof:** Its unique input has the formula sort.
**Formalization:** All language conditions are retained. -/
theorem IsFormula.neg {L : FirstOrderLanguage V} {φ : FirstOrderSyntax V}
    (hφ : φ.IsFormula L) : φ.neg.IsFormula L := ⟨hφ, rfl⟩

/-- **Source:** Jech, Chapter 7, formula closure in the p.79 example.
**Statement:** Conjunction preserves formulas.
**Proof:** Check its two well-formed formula inputs.
**Formalization:** This is syntactic closure, before any quotient. -/
theorem IsFormula.conj {L : FirstOrderLanguage V} {φ ψ : FirstOrderSyntax V}
    (hφ : φ.IsFormula L) (hψ : ψ.IsFormula L) : (φ.conj ψ).IsFormula L :=
  ⟨⟨hφ.1, hφ.2, hψ.1, hψ.2⟩, rfl⟩

/-- **Source:** Jech, Chapter 7, formula closure in the p.79 example.
**Statement:** Disjunction preserves formulas.
**Proof:** Check its two well-formed formula inputs.
**Formalization:** This supplies the syntax underlying Boolean join. -/
theorem IsFormula.disj {L : FirstOrderLanguage V} {φ ψ : FirstOrderSyntax V}
    (hφ : φ.IsFormula L) (hψ : ψ.IsFormula L) : (φ.disj ψ).IsFormula L :=
  ⟨⟨hφ.1, hφ.2, hψ.1, hψ.2⟩, rfl⟩

/-- **Source:** Jech, Chapter 7, implication in provability, p.79.
**Statement:** Implication preserves formulas.
**Proof:** Check its two formula inputs.
**Formalization:** Used by the explicit modus-ponens rule. -/
theorem IsFormula.imp {L : FirstOrderLanguage V} {φ ψ : FirstOrderSyntax V}
    (hφ : φ.IsFormula L) (hψ : ψ.IsFormula L) : (φ.imp ψ).IsFormula L :=
  ⟨⟨hφ.1, hφ.2, hψ.1, hψ.2⟩, rfl⟩

/-- **Source:** Jech, Chapter 7, provable equivalence, p.79.
**Statement:** Equivalence preserves formulas.
**Proof:** Check both formula inputs.
**Formalization:** This supplies the expression used in the quotient relation. -/
theorem IsFormula.iff {L : FirstOrderLanguage V} {φ ψ : FirstOrderSyntax V}
    (hφ : φ.IsFormula L) (hψ : ψ.IsFormula L) : (φ.iff ψ).IsFormula L :=
  ⟨⟨hφ.1, hφ.2, hψ.1, hψ.2⟩, rfl⟩

/-- **Source:** Jech, Chapter 7, first-order quantifiers in the
p.79 example. **Statement:** Either quantifier applied to a formula
is a formula. **Proof:** Its body has the formula sort.
**Formalization:** Free-variable conditions are separate from grammatical closure. -/
theorem IsFormula.quantifiers {L : FirstOrderLanguage V} {φ : FirstOrderSyntax V}
    (hφ : φ.IsFormula L) (x : Nat) : (FirstOrderSyntax.all x φ).IsFormula L ∧ (FirstOrderSyntax.ex x φ).IsFormula L :=
  ⟨⟨hφ, rfl⟩, ⟨hφ, rfl⟩⟩

/-- **Source:** Jech, Chapter 7, sentence closure for the Lindenbaum
operations, p.79. **Statement:** Negation, conjunction, disjunction and
equivalence of sentences are sentences.
**Proof:** These connectives introduce no free variable.
**Formalization:** Includes every operation and the equivalence test. -/
theorem IsSentence.connectives {L : FirstOrderLanguage V} {φ ψ : FirstOrderSyntax V}
    (hφ : φ.IsSentence L) (hψ : ψ.IsSentence L) :
    φ.neg.IsSentence L ∧ (φ.conj ψ).IsSentence L ∧
      (φ.disj ψ).IsSentence L ∧ (φ.iff ψ).IsSentence L := by
  have hfree : ∀ x, ¬ (φ.Free x ∨ ψ.Free x) := by
    intro x h
    exact h.elim (hφ.2 x) (hψ.2 x)
  exact ⟨⟨hφ.1.neg, hφ.2⟩, ⟨hφ.1.conj hψ.1, hfree⟩,
    ⟨hφ.1.disj hψ.1, hfree⟩, ⟨hφ.1.iff hψ.1, hfree⟩⟩

/-- **Source:** Jech, Chapter 7, propositional part of first-order
provability, p.79. **Definition:** Evaluate propositional connectives,
treating other formulas as whole atoms under a supplied valuation.
**Rationale:** Logical schemes include every propositional tautology.
**Formalization:** Quantified subformulas are not evaluated by a model here. -/
def propositionalValue (v : FirstOrderSyntax V → Prop) : FirstOrderSyntax V → Prop
  | .neg φ => ¬ φ.propositionalValue v
  | .conj φ ψ => φ.propositionalValue v ∧ ψ.propositionalValue v
  | .disj φ ψ => φ.propositionalValue v ∨ ψ.propositionalValue v
  | .imp φ ψ => φ.propositionalValue v → ψ.propositionalValue v
  | .iff φ ψ => φ.propositionalValue v ↔ ψ.propositionalValue v
  | φ => v φ

/-- **Source:** Jech, Chapter 7, finite propositional schemes in the
p.79 calculus. **Definition:** List the nonpropositional subformulas
seen by propositional evaluation.
**Rationale:** Tautology testing depends on only finitely many inputs.
**Formalization:** Repetitions are harmless and retained in this finite list. -/
def propositionalAtoms : FirstOrderSyntax V → List (FirstOrderSyntax V)
  | .neg φ => φ.propositionalAtoms
  | .conj φ ψ | .disj φ ψ | .imp φ ψ | .iff φ ψ =>
      φ.propositionalAtoms ++ ψ.propositionalAtoms
  | φ => [φ]

omit [SetTheory V] in
/-- **Source:** Jech, Chapter 7, finiteness of propositional validity
tests, p.79. **Statement:** Valuations agreeing on the listed atoms
give equivalent propositional values.
**Proof:** Induct through the propositional connectives.
**Formalization:** Quantified subformulas occur as single atoms. -/
theorem propositionalValue_congr (φ : FirstOrderSyntax V)
    {v w : FirstOrderSyntax V → Prop}
    (h : ∀ ψ, ψ ∈ φ.propositionalAtoms → (v ψ ↔ w ψ)) :
    φ.propositionalValue v ↔ φ.propositionalValue w := by
  induction φ with
  | neg φ ih => exact not_congr (ih h)
  | conj φ ψ ihφ ihψ =>
      exact and_congr (ihφ (fun a ha => h a (List.mem_append.mpr (Or.inl ha))))
        (ihψ (fun a ha => h a (List.mem_append.mpr (Or.inr ha))))
  | disj φ ψ ihφ ihψ =>
      exact or_congr (ihφ (fun a ha => h a (List.mem_append.mpr (Or.inl ha))))
        (ihψ (fun a ha => h a (List.mem_append.mpr (Or.inr ha))))
  | imp φ ψ ihφ ihψ =>
      exact imp_congr (ihφ (fun a ha => h a (List.mem_append.mpr (Or.inl ha))))
        (ihψ (fun a ha => h a (List.mem_append.mpr (Or.inr ha))))
  | iff φ ψ ihφ ihψ =>
      exact iff_congr (ihφ (fun a ha => h a (List.mem_append.mpr (Or.inl ha))))
        (ihψ (fun a ha => h a (List.mem_append.mpr (Or.inr ha))))
  | _ => exact h _ (by simp [propositionalAtoms])

/-- **Source:** Jech, Chapter 7, finite truth-table form of logical
schemes, p.79. **Definition:** Evaluate using a Boolean assignment to
the finitely many atom-list positions.
**Rationale:** This makes the propositional test explicitly finite.
**Formalization:** An atom is assigned true if one of its positions is true. -/
def propositionalTable (φ : FirstOrderSyntax V)
    (b : Fin φ.propositionalAtoms.length → Bool) : Prop :=
  φ.propositionalValue (fun ψ => ∃ i, φ.propositionalAtoms.get i = ψ ∧ b i = true)

omit [SetTheory V] in
/-- **Source:** Jech, Chapter 7, finite checking of propositional
scheme instances, p.79. **Statement:** Universal propositional validity
is equivalent to the finite Boolean-assignment truth-table test.
**Proof:** Each table gives a valuation; conversely record a valuation's
truth values at the listed atoms and use evaluation invariance.
**Formalization:** Justifies the tautology schema without any first-order semantic oracle. -/
theorem propositional_finite_test (φ : FirstOrderSyntax V) :
    (∀ v, φ.propositionalValue v) ↔ ∀ b, φ.propositionalTable b := by
  classical
  constructor
  · intro h b
    exact h _
  · intro h v
    let b : Fin φ.propositionalAtoms.length → Bool :=
      fun i => decide (v (φ.propositionalAtoms.get i))
    have hc : φ.propositionalValue v ↔ φ.propositionalTable b := by
      apply propositionalValue_congr
      intro ψ hψ
      constructor
      · intro hv
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hψ
        refine ⟨i, hi, ?_⟩
        simp only [b, hi, decide_eq_true_eq]
        exact hv
      · rintro ⟨i, hi, hb⟩
        have hv := of_decide_eq_true hb
        exact hi ▸ hv
    exact hc.mpr (h b)

/-- **Source:** Jech, Chapter 7, consistency needed for the p.79
algebra. **Definition:** Interpret formulas in the one-element structure
whose relations are all false.
**Rationale:** Every language admits this interpretation.
**Formalization:** Equality is true and both quantifiers reduce to their body. -/
def singletonTruth : FirstOrderSyntax V → Prop
  | .equal _ _ => True
  | .neg φ => ¬ φ.singletonTruth
  | .conj φ ψ => φ.singletonTruth ∧ ψ.singletonTruth
  | .disj φ ψ => φ.singletonTruth ∨ ψ.singletonTruth
  | .imp φ ψ => φ.singletonTruth → ψ.singletonTruth
  | .iff φ ψ => φ.singletonTruth ↔ ψ.singletonTruth
  | .all _ φ | .ex _ φ => φ.singletonTruth
  | _ => False

omit [SetTheory V] in
/-- **Source:** Jech, Chapter 7, propositional soundness for p.79.
**Statement:** The singleton interpretation supplies a propositional
valuation with exactly the same truth values.
**Proof:** Structural induction over the connectives.
**Formalization:** Only the propositional part is compared. -/
theorem propositionalValue_singleton (φ : FirstOrderSyntax V) :
    φ.propositionalValue singletonTruth ↔ φ.singletonTruth := by
  induction φ <;> simp_all [propositionalValue, singletonTruth]

omit [SetTheory V] in
/-- **Source:** Jech, Chapter 7, singleton soundness of substitution,
p.79. **Statement:** Substituting a term leaves singleton truth unchanged.
**Proof:** All terms have the one possible denotation; induct on syntax.
**Formalization:** The singleton claim is even valid without a free-for
condition; the calculus still requires the usual condition. -/
theorem singletonTruth_substitute {t : FirstOrderSyntax V} (ht : t.sort = 0)
    (φ : FirstOrderSyntax V) (x : Nat) :
    (φ.substitute x t).singletonTruth ↔ φ.singletonTruth := by
  have htt : ¬ t.singletonTruth := by
    cases t <;> simp_all [sort, singletonTruth]
  induction φ with
  | var y => by_cases h : x = y <;> simp [substitute, h, singletonTruth, htt]
  | all y φ ih | ex y φ ih =>
      by_cases h : x = y <;> simp [substitute, h, singletonTruth, ih]
  | _ => simp_all [substitute, singletonTruth]

end FirstOrderSyntax

open FirstOrderSyntax

/-- **Source:** Jech, Chapter 7, pure first-order provability in the
Lindenbaum example, p.79. **Definition:** The classical propositional,
quantifier and equality schemes of a Hilbert calculus.
**Rationale:** Provability is supplied by explicit logical syntax rather
than assumed equivalence laws. **Formalization:** Every scheme carries
its language and free-for side conditions; there are no nonlogical axioms. -/
inductive FirstOrderLogicalAxiom (L : FirstOrderLanguage V) : FirstOrderSyntax V → Prop
  | tautology {φ : FirstOrderSyntax V} (hφ : φ.IsFormula L) (h : ∀ v, φ.propositionalValue v) :
      FirstOrderLogicalAxiom L φ
  | specialize {φ t : FirstOrderSyntax V} (hφ : φ.IsFormula L) (ht : t.IsTerm L) (x : Nat)
      (hfree : φ.FreeFor x t) :
      FirstOrderLogicalAxiom L ((FirstOrderSyntax.all x φ).imp (φ.substitute x t))
  | distribute {φ ψ : FirstOrderSyntax V} (hφ : φ.IsFormula L) (hψ : ψ.IsFormula L) (x : Nat) :
      FirstOrderLogicalAxiom L ((FirstOrderSyntax.all x (φ.imp ψ)).imp ((FirstOrderSyntax.all x φ).imp (FirstOrderSyntax.all x ψ)))
  | vacuous {φ : FirstOrderSyntax V} (hφ : φ.IsFormula L) (x : Nat) (hfree : ¬ φ.Free x) :
      FirstOrderLogicalAxiom L (φ.imp (FirstOrderSyntax.all x φ))
  | existential {φ : FirstOrderSyntax V} (hφ : φ.IsFormula L) (x : Nat) :
      FirstOrderLogicalAxiom L ((FirstOrderSyntax.ex x φ).iff (FirstOrderSyntax.neg (FirstOrderSyntax.all x φ.neg)))
  | reflexive {t : FirstOrderSyntax V} (ht : t.IsTerm L) : FirstOrderLogicalAxiom L (FirstOrderSyntax.equal t t)
  | equality {φ s t : FirstOrderSyntax V} (hφ : φ.IsFormula L) (hs : s.IsTerm L) (ht : t.IsTerm L)
      (x : Nat) (hfs : φ.FreeFor x s) (hft : φ.FreeFor x t) :
      FirstOrderLogicalAxiom L ((FirstOrderSyntax.equal s t).imp ((φ.substitute x s).imp (φ.substitute x t)))

/-- **Source:** Jech, Chapter 7, well-formedness of logical scheme
instances, p.79. **Statement:** Every logical scheme instance is a formula.
**Proof:** Use constructor closure and substitution preservation.
**Formalization:** The calculus never derives ill-sorted syntax as a leaf. -/
theorem FirstOrderLogicalAxiom.formula {L : FirstOrderLanguage V} {φ : FirstOrderSyntax V}
    (h : FirstOrderLogicalAxiom L φ) : φ.IsFormula L := by
  cases h with
  | tautology hφ _ => exact hφ
  | specialize hφ ht x _ => exact (hφ.quantifiers x).1.imp (hφ.substitute ht x)
  | distribute hφ hψ x =>
      exact ((hφ.imp hψ).quantifiers x).1.imp
        ((hφ.quantifiers x).1.imp (hψ.quantifiers x).1)
  | vacuous hφ x _ => exact hφ.imp (hφ.quantifiers x).1
  | existential hφ x => exact (hφ.quantifiers x).2.iff (hφ.neg.quantifiers x).1.neg
  | reflexive ht => exact ⟨⟨ht.1, ht.2, ht.1, ht.2⟩, rfl⟩
  | equality hφ hs ht x _ _ =>
      exact IsFormula.imp ⟨⟨hs.1, hs.2, ht.1, ht.2⟩, rfl⟩
        ((hφ.substitute hs x).imp (hφ.substitute ht x))

/-- **Source:** Jech, Chapter 7, consistency of the logical example,
p.79. **Statement:** Every logical scheme is true in the singleton
interpretation. **Proof:** Propositional evaluation, substitution
invariance and classical double negation verify the seven cases.
**Formalization:** This is a proved interpretation, not an assumed consistency principle. -/
theorem FirstOrderLogicalAxiom.singleton_sound {L : FirstOrderLanguage V}
    {φ : FirstOrderSyntax V} (h : FirstOrderLogicalAxiom L φ) : φ.singletonTruth := by
  classical
  cases h with
  | tautology _ h => exact (propositionalValue_singleton _).mp (h singletonTruth)
  | specialize hφ ht x _ =>
      intro h
      exact (singletonTruth_substitute ht.2 _ x).mpr h
  | distribute _ _ _ => exact fun h hφ => h hφ
  | vacuous _ _ _ => exact fun h => h
  | existential _ _ => exact ⟨fun h hn => hn h, fun h => Classical.byContradiction h⟩
  | reflexive _ => trivial
  | equality hφ hs ht x _ _ =>
      exact fun _ h => (singletonTruth_substitute ht.2 _ x).mpr
        ((singletonTruth_substitute hs.2 _ x).mp h)

/-- **Source:** Jech, Chapter 7, finite proofs underlying provable
equivalence, p.79. **Definition:** A proof code is a tagged logical leaf,
modus-ponens pair, or generalization node.
**Rationale:** Every provability witness is an actual finite set tree.
**Formalization:** The inductive predicate validates V-coded proof trees;
the formula datatype is only the faithful syntax description. -/
inductive FirstOrderProof (L : FirstOrderLanguage V) : V → FirstOrderSyntax V → Prop
  | logical {φ : FirstOrderSyntax V} (h : FirstOrderLogicalAxiom L φ) :
      FirstOrderProof L (kpair (vnat 0) φ.code) φ
  | mp {p q : V} {φ ψ : FirstOrderSyntax V} (hp : FirstOrderProof L p (φ.imp ψ)) (hq : FirstOrderProof L q φ) :
      FirstOrderProof L (kpair (vnat 1) (kpair p q)) ψ
  | generalize {p : V} {φ : FirstOrderSyntax V} (x : Nat) (hp : FirstOrderProof L p φ) :
      FirstOrderProof L (kpair (vnat 2) (kpair (vnat x) p)) (FirstOrderSyntax.all x φ)

/-- **Source:** Jech, Chapter 7, grammatical soundness of finite
proofs, p.79. **Statement:** Every conclusion of a valid proof is a
formula. **Proof:** Induct over the three proof constructors.
**Formalization:** Modus ponens extracts the consequent's checked syntax. -/
theorem FirstOrderProof.formula {L : FirstOrderLanguage V} {p : V} {φ : FirstOrderSyntax V}
    (hp : FirstOrderProof L p φ) : φ.IsFormula L := by
  induction hp with
  | logical h => exact h.formula
  | mp _ _ ih _ => exact ⟨ih.1.2.2.1, ih.1.2.2.2⟩
  | generalize x _ ih => exact (ih.quantifiers x).1

/-- **Source:** Jech, Chapter 7, bounded internal proof carrier,
p.79. **Statement:** Every valid proof code belongs to the same
pair-closure bound as the syntax.
**Proof:** Logical leaves use syntax boundedness; both rules form finitely
many pairs of prior codes and natural tags.
**Formalization:** This justifies Separation for the actual proof set. -/
theorem FirstOrderProof.code_mem {L : FirstOrderLanguage V} {p : V} {φ : FirstOrderSyntax V}
    (hp : FirstOrderProof L p φ) :
    p ∈ˢ syntaxPairClosure (binUnion L.functions L.relations) := by
  have hn : ∀ n : Nat, (vnat n : V) ∈ˢ syntaxPairClosure (binUnion L.functions L.relations) :=
    fun n => (syntaxPairClosure_base _).2 _ (vnat_mem_omega n)
  induction hp with
  | logical h => exact syntaxPairClosure_pair (hn 0) (FirstOrderSyntax.code_mem h.formula.1)
  | mp _ _ ihp ihq => exact syntaxPairClosure_pair (hn 1) (syntaxPairClosure_pair ihp ihq)
  | generalize x _ ih => exact syntaxPairClosure_pair (hn 2) (syntaxPairClosure_pair (hn x) ih)

/-- **Source:** Jech, Chapter 7, singleton-model soundness, p.79.
**Statement:** The conclusion of every valid finite proof is true in
the singleton interpretation. **Proof:** Induct on the proof; modus
ponens applies implication and generalization leaves singleton truth unchanged.
**Formalization:** Soundness is proved for the concrete rules and proof codes. -/
theorem FirstOrderProof.singleton_sound {L : FirstOrderLanguage V} {p : V}
    {φ : FirstOrderSyntax V} (hp : FirstOrderProof L p φ) : φ.singletonTruth := by
  induction hp with
  | logical h => exact h.singleton_sound
  | mp _ _ ihp ihq => exact ihp ihq
  | generalize _ _ ih => exact ih

/-- **Source:** Jech, Chapter 7, finite proofs as a set, p.79.
**Definition:** Separate valid proof codes from their proved pair-closure
bound. **Rationale:** Provability quantifies over actual finite set witnesses.
**Formalization:** The defining validation predicate has only the stated finite rules. -/
noncomputable def firstOrderProofs (L : FirstOrderLanguage V) : V :=
  sep (syntaxPairClosure (binUnion L.functions L.relations))
    (fun p => ∃ φ : FirstOrderSyntax V, FirstOrderProof L p φ)

/-- **Source:** Jech, Chapter 7, the symbol for provability in the
Lindenbaum example, p.79. **Definition:** A formula is provable when an
internal proof code validates it as conclusion.
**Rationale:** This distinguishes derivation from semantic truth.
**Formalization:** The witness is bounded by the actual set of finite proofs. -/
def FirstOrderProvable (L : FirstOrderLanguage V) (φ : FirstOrderSyntax V) : Prop :=
  ∃ p, p ∈ˢ firstOrderProofs L ∧ FirstOrderProof L p φ

/-- **Source:** Jech, Chapter 7, exact finite-proof bridge for p.79.
**Statement:** Existence of a valid proof tree is equivalent to bounded
internal provability. **Proof:** Every valid tree lies in the proved bound.
**Formalization:** No proof tree is omitted by the internal proof carrier. -/
theorem firstOrderProvable_iff {L : FirstOrderLanguage V} {φ : FirstOrderSyntax V} :
    FirstOrderProvable L φ ↔ ∃ p, FirstOrderProof L p φ := by
  constructor
  · rintro ⟨p, _, hp⟩
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, mem_sep.mpr ⟨hp.code_mem, φ, hp⟩, hp⟩

/-- **Source:** Jech, Chapter 7, logical leaves in the p.79 calculus.
**Statement:** Every logical scheme instance is provable.
**Proof:** Its one-node proof has the explicit tagged code.
**Formalization:** Supplies an actual internal witness. -/
theorem FirstOrderLogicalAxiom.provable {L : FirstOrderLanguage V} {φ : FirstOrderSyntax V}
    (h : FirstOrderLogicalAxiom L φ) : FirstOrderProvable L φ :=
  firstOrderProvable_iff.mpr ⟨_, FirstOrderProof.logical h⟩

/-- **Source:** Jech, Chapter 7, modus ponens for provability, p.79.
**Statement:** A provable implication and antecedent yield a provable
consequent. **Proof:** Pair their proof codes under the modus-ponens tag.
**Formalization:** No unrecorded derivation rule is used. -/
theorem FirstOrderProvable.mp {L : FirstOrderLanguage V} {φ ψ : FirstOrderSyntax V}
    (hp : FirstOrderProvable L (φ.imp ψ)) (hq : FirstOrderProvable L φ) :
    FirstOrderProvable L ψ := by
  obtain ⟨p, _, hp⟩ := hp
  obtain ⟨q, _, hq⟩ := hq
  exact firstOrderProvable_iff.mpr ⟨_, FirstOrderProof.mp hp hq⟩

/-- **Source:** Jech, Chapter 7, generalization in pure logic, p.79.
**Statement:** A provable formula may be universally generalized.
**Proof:** Tag its proof and the variable name.
**Formalization:** There are no undischarged nonlogical assumptions. -/
theorem FirstOrderProvable.generalize {L : FirstOrderLanguage V} {φ : FirstOrderSyntax V}
    (h : FirstOrderProvable L φ) (x : Nat) : FirstOrderProvable L (FirstOrderSyntax.all x φ) := by
  obtain ⟨p, _, hp⟩ := h
  exact firstOrderProvable_iff.mpr ⟨_, FirstOrderProof.generalize x hp⟩

/-- **Source:** Jech, Chapter 7, consistency required by the
Lindenbaum example, p.79. **Statement:** Provability implies truth in
the fixed singleton interpretation.
**Proof:** Extract the actual proof and apply the proved soundness induction.
**Formalization:** No completeness or semantic definition of provability is used. -/
theorem FirstOrderProvable.singleton_sound {L : FirstOrderLanguage V} {φ : FirstOrderSyntax V}
    (h : FirstOrderProvable L φ) : φ.singletonTruth := by
  obtain ⟨_, _, hp⟩ := h
  exact hp.singleton_sound

/-- **Source:** Jech, Chapter 7, distinct logical zero and unit,
p.79. **Statement:** The fixed tautology is provable and the fixed
contradiction is not. **Proof:** Generalize equality reflexivity;
singleton soundness rules out the contradiction.
**Formalization:** Holds in every stipulated first-order language. -/
theorem firstOrder_truth_and_not_falsity (L : FirstOrderLanguage V) :
    FirstOrderProvable L FirstOrderSyntax.truth ∧
      ¬ FirstOrderProvable L FirstOrderSyntax.falsity := by
  constructor
  · exact (FirstOrderLogicalAxiom.reflexive
      (t := FirstOrderSyntax.var 0) ⟨True.intro, rfl⟩).provable.generalize 0
  · intro h
    have hh := h.singleton_sound
    exact hh.2 hh.1

end Jech.Chapter07
