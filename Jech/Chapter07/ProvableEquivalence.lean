import Jech.Chapter07.FirstOrderCalculus
import Jech.Chapter07.BooleanQuotientOperations

/-!
# Provable equivalence of sentence codes

## Logical deductions, then an internal relation

Reflexivity, symmetry and transitivity of provable equivalence are
logical deductions. For example, from proofs of $\varphi\leftrightarrow\psi$
and $\psi\leftrightarrow\chi$, a propositional tautology and two uses of
modus ponens produce a proof of $\varphi\leftrightarrow\chi$.
The same method proves that equivalence is preserved by negation,
conjunction and disjunction.

These statements must be proved about the chosen calculus before we
form the relation on sentence codes. We then separate from the square
of the sentence set exactly those pairs whose decoded equivalence has
an internal proof witness. Its equivalence laws follow from the
deductions just described. In particular, the relation is neither
assumed to be an equivalence nor defined by truth in a model.

The connectives on sentence codes are also actual operations: decode
the uniquely represented syntax, apply the constructor, and encode it.
The exact code equations prove closure and compatibility. Decoding here
recovers the original syntax; it never chooses a representative of a
provable-equivalence class.

<details class="proof" markdown="1">
<summary>How the finite deductions give the equivalence and congruence laws</summary>

A propositional consequence of a provable formula is obtained by a
tautological implication followed by modus ponens. For two premises,
use the curried implication and apply modus ponens twice. Symmetry,
transitivity and connective compatibility are instances of these two
constructions. Each resulting proof therefore has a finite internal code.

To transfer the laws to sets, decode each sentence code using the exact
syntax bridge. Relation membership becomes precisely the corresponding
provability assertion. Apply the proved deduction and re-encode. No
change of the logical equivalence relation is introduced in this transfer.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter04
open FirstOrderSyntax

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, provability on sentences, p.79.
**Statement:** A provable expression is a formula.
**Proof:** Extract its proof and apply grammatical soundness.
**Formalization:** This is a consequence of the concrete proof rules. -/
theorem FirstOrderProvable.formula {L : FirstOrderLanguage V} {φ : FirstOrderSyntax V}
    (h : FirstOrderProvable L φ) : φ.IsFormula L := by
  obtain ⟨_, _, hp⟩ := h
  exact hp.formula

/-- **Source:** Jech, Chapter 7, propositional derivations used by
the Lindenbaum example, p.79. **Statement:** Every tautological formula
has a finite internal proof.
**Proof:** Use its logical-scheme leaf.
**Formalization:** The supplied condition is propositional truth under all valuations. -/
theorem firstOrder_propositional {L : FirstOrderLanguage V} {φ : FirstOrderSyntax V}
    (hφ : φ.IsFormula L) (h : ∀ v, φ.propositionalValue v) : FirstOrderProvable L φ :=
  (FirstOrderLogicalAxiom.tautology hφ h).provable

/-- **Source:** Jech, Chapter 7, derived finite logical deductions,
p.79. **Statement:** A propositional consequence of a provable formula
is provable. **Proof:** A tautological implication followed by modus ponens.
**Formalization:** This constructs a proof with the existing rules. -/
theorem FirstOrderProvable.consequence {L : FirstOrderLanguage V} {φ ψ : FirstOrderSyntax V}
    (hφ : FirstOrderProvable L φ) (hψ : ψ.IsFormula L)
    (h : ∀ v, φ.propositionalValue v → ψ.propositionalValue v) : FirstOrderProvable L ψ :=
  (firstOrder_propositional (hφ.formula.imp hψ) h).mp hφ

/-- **Source:** Jech, Chapter 7, finite logical deductions underlying
transitivity and congruence, p.79. **Statement:** A propositional
consequence of two provable premises is provable.
**Proof:** Apply a curried tautological implication twice.
**Formalization:** Both premise witnesses occur in the resulting finite proof tree. -/
theorem FirstOrderProvable.consequence_two {L : FirstOrderLanguage V}
    {φ ψ χ : FirstOrderSyntax V} (hφ : FirstOrderProvable L φ) (hψ : FirstOrderProvable L ψ)
    (hχ : χ.IsFormula L)
    (h : ∀ v, φ.propositionalValue v → ψ.propositionalValue v → χ.propositionalValue v) :
    FirstOrderProvable L χ :=
  (hφ.consequence (hψ.formula.imp hχ) h).mp hψ

/-- **Source:** Jech, Chapter 7, reflexivity of provable equivalence,
p.79. **Statement:** Every formula is provably equivalent to itself.
**Proof:** Its equivalence is a propositional tautology.
**Formalization:** Supplies an actual logical-leaf proof. -/
theorem firstOrder_iff_refl {L : FirstOrderLanguage V} {φ : FirstOrderSyntax V}
    (hφ : φ.IsFormula L) : FirstOrderProvable L (φ.iff φ) :=
  firstOrder_propositional (hφ.iff hφ) (fun _ => Iff.rfl)

/-- **Source:** Jech, Chapter 7, symmetry of provable equivalence,
p.79. **Statement:** A provable equivalence can be reversed.
**Proof:** Apply the propositional symmetry implication.
**Formalization:** Derived from the stated finite calculus. -/
theorem FirstOrderProvable.iff_symm {L : FirstOrderLanguage V} {φ ψ : FirstOrderSyntax V}
    (h : FirstOrderProvable L (φ.iff ψ)) : FirstOrderProvable L (ψ.iff φ) := by
  have hf := h.formula
  exact h.consequence (IsFormula.iff ⟨hf.1.2.2.1, hf.1.2.2.2⟩ ⟨hf.1.1, hf.1.2.1⟩)
    (fun _ he => he.symm)

/-- **Source:** Jech, Chapter 7, transitivity of provable equivalence,
p.79. **Statement:** Composable provable equivalences have a provable
composite. **Proof:** Use the two-premise propositional consequence rule.
**Formalization:** No equivalence axiom is added to the calculus. -/
theorem FirstOrderProvable.iff_trans {L : FirstOrderLanguage V} {φ ψ χ : FirstOrderSyntax V}
    (h : FirstOrderProvable L (φ.iff ψ)) (k : FirstOrderProvable L (ψ.iff χ)) :
    FirstOrderProvable L (φ.iff χ) := by
  have hf := h.formula
  have kf := k.formula
  exact h.consequence_two k
    (IsFormula.iff ⟨hf.1.1, hf.1.2.1⟩ ⟨kf.1.2.2.1, kf.1.2.2.2⟩)
    (fun _ he ke => he.trans ke)

/-- **Source:** Jech, Chapter 7, well-defined complement of a logical
class, p.79. **Statement:** Negations of provably equivalent formulas
are provably equivalent. **Proof:** Apply the negation congruence tautology.
**Formalization:** This is proved for the actual first-order calculus. -/
theorem FirstOrderProvable.iff_neg {L : FirstOrderLanguage V} {φ ψ : FirstOrderSyntax V}
    (h : FirstOrderProvable L (φ.iff ψ)) : FirstOrderProvable L (φ.neg.iff ψ.neg) := by
  have hf := h.formula
  exact h.consequence
    ((IsFormula.neg ⟨hf.1.1, hf.1.2.1⟩).iff (IsFormula.neg ⟨hf.1.2.2.1, hf.1.2.2.2⟩))
    (fun _ he => not_congr he)

/-- **Source:** Jech, Chapter 7, well-defined meet and join of logical
classes, p.79. **Statement:** Conjunction and disjunction preserve
provable equivalence in both inputs.
**Proof:** Apply the two corresponding two-premise propositional tautologies.
**Formalization:** The resulting equivalences have internal proof witnesses. -/
theorem FirstOrderProvable.iff_binary {L : FirstOrderLanguage V}
    {φ φ' ψ ψ' : FirstOrderSyntax V} (h : FirstOrderProvable L (φ.iff φ'))
    (k : FirstOrderProvable L (ψ.iff ψ')) :
    FirstOrderProvable L ((φ.conj ψ).iff (φ'.conj ψ')) ∧
      FirstOrderProvable L ((φ.disj ψ).iff (φ'.disj ψ')) := by
  have hf := h.formula
  have kf := k.formula
  have hφ : φ.IsFormula L := ⟨hf.1.1, hf.1.2.1⟩
  have hφ' : φ'.IsFormula L := ⟨hf.1.2.2.1, hf.1.2.2.2⟩
  have hψ : ψ.IsFormula L := ⟨kf.1.1, kf.1.2.1⟩
  have hψ' : ψ'.IsFormula L := ⟨kf.1.2.2.1, kf.1.2.2.2⟩
  exact ⟨h.consequence_two k ((hφ.conj hψ).iff (hφ'.conj hψ'))
      (fun _ he ke => and_congr he ke),
    h.consequence_two k ((hφ.disj hψ).iff (hφ'.disj hψ'))
      (fun _ he ke => or_congr he ke)⟩

/-- **Source:** Jech, Chapter 7, relation on the actual sentence set,
p.79. **Definition:** Relate exactly those sentence codes whose
decoded equivalence has an internal finite proof.
**Rationale:** This is the source's provable-equivalence relation.
**Formalization:** A bounded relation graph is formed on the actual carrier S. -/
noncomputable def firstOrderEquivalence (L : FirstOrderLanguage V) : V :=
  relationGraph (fun x y => FirstOrderProvable L ((firstOrderDecode x).iff (firstOrderDecode y)))
    (firstOrderSentences L)

/-- **Source:** Jech, Chapter 7, exact relation membership, p.79.
**Statement:** Relatedness of genuine sentence codes is exactly
provability of their syntactic equivalence.
**Proof:** Expand the relation graph and use exact decoding.
**Formalization:** Both directions identify the internal relation with the source condition. -/
theorem firstOrderEquivalence_codes {L : FirstOrderLanguage V} {φ ψ : FirstOrderSyntax V}
    (hφ : φ.IsSentence L) (hψ : ψ.IsSentence L) :
    kpair φ.code ψ.code ∈ˢ firstOrderEquivalence L ↔ FirstOrderProvable L (φ.iff ψ) := by
  have hx := mem_firstOrderSentences.mpr ⟨φ, hφ, rfl⟩
  have hy := mem_firstOrderSentences.mpr ⟨ψ, hψ, rfl⟩
  change RelationHolds (relationGraph _ _) _ _ ↔ _
  rw [relationHolds_graph, and_iff_right hx, and_iff_right hy,
    firstOrderDecode_code, firstOrderDecode_code]

/-- **Source:** Jech, Chapter 7, equivalence relation in the
Lindenbaum example, p.79. **Statement:** The constructed provability
relation is an equivalence relation on the actual sentence carrier.
**Proof:** Decode its finitely many inputs and use the derived logical
reflexivity, symmetry and transitivity theorems.
**Formalization:** All equivalence laws are proved for the actual internal relation. -/
theorem firstOrderEquivalence_equivalence (L : FirstOrderLanguage V) :
    IsEquivalenceOn (firstOrderEquivalence L) (firstOrderSentences L) := by
  refine ⟨relationGraph_isRelationOn _ _, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨φ, hφ, rfl⟩ := mem_firstOrderSentences.mp hx
    exact (firstOrderEquivalence_codes hφ hφ).mpr (firstOrder_iff_refl hφ.1)
  · intro x y hx hy hxy
    obtain ⟨φ, hφ, rfl⟩ := mem_firstOrderSentences.mp hx
    obtain ⟨ψ, hψ, rfl⟩ := mem_firstOrderSentences.mp hy
    exact (firstOrderEquivalence_codes hψ hφ).mpr
      ((firstOrderEquivalence_codes hφ hψ).mp hxy).iff_symm
  · intro x y z hx hy hz hxy hyz
    obtain ⟨φ, hφ, rfl⟩ := mem_firstOrderSentences.mp hx
    obtain ⟨ψ, hψ, rfl⟩ := mem_firstOrderSentences.mp hy
    obtain ⟨χ, hχ, rfl⟩ := mem_firstOrderSentences.mp hz
    exact (firstOrderEquivalence_codes hφ hχ).mpr
      (((firstOrderEquivalence_codes hφ hψ).mp hxy).iff_trans
        ((firstOrderEquivalence_codes hψ hχ).mp hyz))

/-- **Source:** Jech, Chapter 7, disjunction and conjunction on
sentence codes, p.79. **Definition:** Decode, apply a supplied binary
syntax constructor, and encode again.
**Rationale:** This is a total operation with exact behavior on the carrier.
**Formalization:** It does not choose any equivalence-class representative. -/
noncomputable def firstOrderBinary (op : FirstOrderSyntax V → FirstOrderSyntax V → FirstOrderSyntax V)
    (x y : V) : V := (op (firstOrderDecode x) (firstOrderDecode y)).code

/-- **Source:** Jech, Chapter 7, negation on sentence codes, p.79.
**Definition:** Decode a syntax code, negate and re-encode.
**Rationale:** This supplies the operation underlying class complement.
**Formalization:** Values outside the sentence carrier are irrelevant. -/
noncomputable def firstOrderNegation (x : V) : V := (firstOrderDecode x).neg.code

/-- **Source:** Jech, Chapter 7, exact connective code equations,
p.79. **Statement:** The internal operations on genuine codes are
exactly the codes of their syntax constructors.
**Proof:** Decode each code uniquely.
**Formalization:** These are equalities of actual internal set codes. -/
theorem firstOrder_operations_codes
    (op : FirstOrderSyntax V → FirstOrderSyntax V → FirstOrderSyntax V)
    (φ ψ : FirstOrderSyntax V) :
    firstOrderBinary op φ.code ψ.code = (op φ ψ).code ∧
      firstOrderNegation φ.code = φ.neg.code := by
  simp only [firstOrderBinary, firstOrderNegation, firstOrderDecode_code, and_self]

/-- **Source:** Jech, Chapter 7, closure of the logical quotient
operations, p.79. **Statement:** Disjunction, conjunction and negation
of sentence codes remain sentence codes.
**Proof:** Decode, use sentence closure, and encode.
**Formalization:** The actual set carrier contains every operation output. -/
theorem firstOrder_operations_closed {L : FirstOrderLanguage V} {x y : V}
    (hx : x ∈ˢ firstOrderSentences L) (hy : y ∈ˢ firstOrderSentences L) :
    firstOrderBinary FirstOrderSyntax.disj x y ∈ˢ firstOrderSentences L ∧
      firstOrderBinary FirstOrderSyntax.conj x y ∈ˢ firstOrderSentences L ∧
      firstOrderNegation x ∈ˢ firstOrderSentences L := by
  obtain ⟨φ, hφ, rfl⟩ := mem_firstOrderSentences.mp hx
  obtain ⟨ψ, hψ, rfl⟩ := mem_firstOrderSentences.mp hy
  rw [(firstOrder_operations_codes FirstOrderSyntax.disj φ ψ).1,
    (firstOrder_operations_codes FirstOrderSyntax.conj φ ψ).1,
    (firstOrder_operations_codes FirstOrderSyntax.disj φ ψ).2]
  have hc := hφ.connectives hψ
  exact ⟨mem_firstOrderSentences.mpr ⟨_, hc.2.2.1, rfl⟩,
    mem_firstOrderSentences.mpr ⟨_, hc.2.1, rfl⟩,
    mem_firstOrderSentences.mpr ⟨_, hc.1, rfl⟩⟩

/-- **Source:** Jech, Chapter 7, well-defined logical class
operations, p.79. **Statement:** The actual equivalence relation is
preserved by disjunction, conjunction and negation.
**Proof:** Translate to the checked finite logical congruence deductions.
**Formalization:** Establishes compatibility for the representative-free quotient lift. -/
theorem firstOrder_operations_congr {L : FirstOrderLanguage V} {x x' y y' : V}
    (hx : x ∈ˢ firstOrderSentences L) (hx' : x' ∈ˢ firstOrderSentences L)
    (hy : y ∈ˢ firstOrderSentences L) (hy' : y' ∈ˢ firstOrderSentences L)
    (hxx : kpair x x' ∈ˢ firstOrderEquivalence L)
    (hyy : kpair y y' ∈ˢ firstOrderEquivalence L) :
    kpair (firstOrderBinary FirstOrderSyntax.disj x y)
      (firstOrderBinary FirstOrderSyntax.disj x' y') ∈ˢ firstOrderEquivalence L ∧
    kpair (firstOrderBinary FirstOrderSyntax.conj x y)
      (firstOrderBinary FirstOrderSyntax.conj x' y') ∈ˢ firstOrderEquivalence L ∧
    kpair (firstOrderNegation x) (firstOrderNegation x') ∈ˢ firstOrderEquivalence L := by
  obtain ⟨φ, hφ, rfl⟩ := mem_firstOrderSentences.mp hx
  obtain ⟨φ', hφ', rfl⟩ := mem_firstOrderSentences.mp hx'
  obtain ⟨ψ, hψ, rfl⟩ := mem_firstOrderSentences.mp hy
  obtain ⟨ψ', hψ', rfl⟩ := mem_firstOrderSentences.mp hy'
  have hp := (firstOrderEquivalence_codes hφ hφ').mp hxx
  have hq := (firstOrderEquivalence_codes hψ hψ').mp hyy
  simp only [firstOrderBinary, firstOrderNegation, firstOrderDecode_code]
  have hc := hφ.connectives hψ
  have hc' := hφ'.connectives hψ'
  exact ⟨(firstOrderEquivalence_codes hc.2.2.1 hc'.2.2.1).mpr (hp.iff_binary hq).2,
    (firstOrderEquivalence_codes hc.2.1 hc'.2.1).mpr (hp.iff_binary hq).1,
    (firstOrderEquivalence_codes hc.1 hc'.1).mpr hp.iff_neg⟩

end Jech.Chapter07
