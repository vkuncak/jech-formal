import Jech.Chapter07.SingletonFirstOrderModel

/-!
# The Lindenbaum algebra

## Logical operations become Boolean operations

Let $S$ be the actual set of sentence codes of a first-order language.
For sentences $\varphi,\psi$, put them in the same class exactly when
$\vdash\varphi\leftrightarrow\psi$. The preceding modules constructed
this relation from finite internal proofs and verified its equivalence
and compatibility laws. We may therefore form its actual quotient set.

The **Lindenbaum algebra** has operations

$$
[\varphi]+[\psi]=[\varphi\lor\psi],\qquad
[\varphi]\cdot[\psi]=[\varphi\land\psi],\qquad
-[\varphi]=[\neg\varphi].
$$

Its zero is the class of a contradiction and its unit is the class of
a tautology. The choice of sentence used to write these representatives
does not matter: for every sentence $\varphi$,

$$0=[\varphi\land\neg\varphi],\qquad
1=[\varphi\lor\neg\varphi].$$

For the definitions we use the sentence asserting universal
self-equality, which exists in every language. The theorem below proves
the displayed equations for every other sentence as well.

### Why this really is a Boolean algebra

Each Boolean identity becomes a propositional tautology when written
with sentence representatives. Commutativity, associativity,
distributivity, absorption and complementation therefore have finite
logical proofs. Equal classes record those proofs. Nontriviality needs
one further argument: a proof equating a contradiction with a tautology
would violate the proved singleton-interpretation soundness theorem.

The quotient operations are defined without choosing representatives
simultaneously. As in the earlier quotient construction, their definitions
use all members of the input classes and take the common output class.
Congruence proves that this representative-free construction has exactly
the displayed values. Finally, restricting each operation to the actual
carrier produces internal function graphs, completing the set-theoretic
interpretation of the example.

<details class="proof" markdown="1">
<summary>Checking every algebra law on actual classes</summary>

Every member of the quotient has a sentence representative. For finitely
many inputs, take those witnesses and use the proved class equations
for join, meet and complement. The desired equality then asks whether
the corresponding syntactic equivalence has a proof. Its propositional
valuation is one of the ordinary Boolean identities, so a logical leaf
supplies that proof. This argument proves all the source laws, including
both distributive and both absorption laws.

If the zero and unit classes were equal, the exact class-equality
criterion would supply a proof of their equivalence. Soundness in the
one-element interpretation would then identify false with true. Thus
the two distinguished classes are distinct. No completeness theorem,
semantic quotient, or extra consistency hypothesis enters the argument.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter04
open FirstOrderSyntax

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, Lindenbaum algebra carrier, p.79.
**Definition:** The actual quotient of the internal sentence set by
the constructed provable-equivalence relation.
**Rationale:** Its elements identify precisely provably equivalent sentences.
**Formalization:** Uses internal equivalence classes, not an external quotient type. -/
noncomputable def lindenbaumAlgebra (L : FirstOrderLanguage V) : V :=
  quotient (firstOrderEquivalence L) (firstOrderSentences L)

/-- **Source:** Jech, Chapter 7, sentence class notation, p.79.
**Definition:** The provable-equivalence class of a sentence code.
**Rationale:** This gives the source notation an actual internal set value.
**Formalization:** Sentence membership is stipulated in the theorems using it. -/
noncomputable def lindenbaumClass (L : FirstOrderLanguage V) (φ : FirstOrderSyntax V) : V :=
  equivClass (firstOrderEquivalence L) (firstOrderSentences L) φ.code

/-- **Source:** Jech, Chapter 7, logical Boolean join, p.79.
**Definition:** Lift disjunction to the actual sentence classes.
**Rationale:** Proven congruence makes the operation independent of representatives.
**Formalization:** Uses the representative-free union-of-output-classes construction. -/
noncomputable def lindenbaumJoin (L : FirstOrderLanguage V) : V → V → V :=
  booleanQuotientBinary (firstOrderEquivalence L) (firstOrderSentences L)
    (firstOrderBinary FirstOrderSyntax.disj)

/-- **Source:** Jech, Chapter 7, logical Boolean meet, p.79.
**Definition:** Lift conjunction to the actual sentence classes.
**Rationale:** This is the source's multiplication of logical classes.
**Formalization:** No representative-choice function is used. -/
noncomputable def lindenbaumMeet (L : FirstOrderLanguage V) : V → V → V :=
  booleanQuotientBinary (firstOrderEquivalence L) (firstOrderSentences L)
    (firstOrderBinary FirstOrderSyntax.conj)

/-- **Source:** Jech, Chapter 7, logical Boolean complement, p.79.
**Definition:** Lift negation to the actual sentence classes.
**Rationale:** Equivalent sentences have provably equivalent negations.
**Formalization:** Uses the representative-free unary quotient construction. -/
noncomputable def lindenbaumNegation (L : FirstOrderLanguage V) : V → V :=
  booleanQuotientUnary (firstOrderEquivalence L) (firstOrderSentences L) firstOrderNegation

/-- **Source:** Jech, Chapter 7, zero of the Lindenbaum algebra,
p.79. **Definition:** The class of the fixed contradiction.
**Rationale:** All contradictions have this same class.
**Formalization:** The displayed arbitrary-sentence characterization is proved below. -/
noncomputable def lindenbaumZero (L : FirstOrderLanguage V) : V :=
  lindenbaumClass L FirstOrderSyntax.falsity

/-- **Source:** Jech, Chapter 7, unit of the Lindenbaum algebra,
p.79. **Definition:** The class of excluded middle for the fixed
self-equality sentence. **Rationale:** Every language supplies this representative.
**Formalization:** The arbitrary-sentence formula for the unit is proved below. -/
noncomputable def lindenbaumOne (L : FirstOrderLanguage V) : V :=
  lindenbaumClass L (FirstOrderSyntax.truth.disj FirstOrderSyntax.truth.neg)

/-- **Source:** Jech, Chapter 7, exact logical quotient carrier,
p.79. **Statement:** Every element of the algebra is the class of a
sentence, and every such class belongs to it.
**Proof:** Combine the exact internal sentence bridge with quotient membership.
**Formalization:** This proves full coverage by actual sentence codes. -/
theorem mem_lindenbaumAlgebra {L : FirstOrderLanguage V} {U : V} :
    U ∈ˢ lindenbaumAlgebra L ↔
      ∃ φ : FirstOrderSyntax V, φ.IsSentence L ∧ U = lindenbaumClass L φ := by
  constructor
  · intro hU
    obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hU
    obtain ⟨φ, hφ, rfl⟩ := mem_firstOrderSentences.mp hx
    exact ⟨φ, hφ, rfl⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact mem_quotient.mpr ⟨φ.code, mem_firstOrderSentences.mpr ⟨φ, hφ, rfl⟩, rfl⟩

/-- **Source:** Jech, Chapter 7, exact equality of logical classes,
p.79. **Statement:** Sentence classes are equal exactly when their
equivalence is provable in the concrete first-order calculus.
**Proof:** Apply the equivalence-class equality theorem and exact relation membership.
**Formalization:** Both directions retain actual bounded proof witnesses. -/
theorem lindenbaumClass_eq_iff {L : FirstOrderLanguage V} {φ ψ : FirstOrderSyntax V}
    (hφ : φ.IsSentence L) (hψ : ψ.IsSentence L) :
    lindenbaumClass L φ = lindenbaumClass L ψ ↔ FirstOrderProvable L (φ.iff ψ) := by
  exact (equivClass_eq_iff (firstOrderEquivalence_equivalence L)
    (mem_firstOrderSentences.mpr ⟨φ, hφ, rfl⟩)
    (mem_firstOrderSentences.mpr ⟨ψ, hψ, rfl⟩)).trans (firstOrderEquivalence_codes hφ hψ)

/-- **Source:** Jech, Chapter 7, class equation for logical join,
p.79. **Statement:** Joining sentence classes gives the class of their
disjunction. **Proof:** Apply the representative-free binary lift using
the proved logical congruence.
**Formalization:** This evaluates the actual internal quotient operation. -/
theorem lindenbaumJoin_class {L : FirstOrderLanguage V} {φ ψ : FirstOrderSyntax V}
    (hφ : φ.IsSentence L) (hψ : ψ.IsSentence L) :
    lindenbaumJoin L (lindenbaumClass L φ) (lindenbaumClass L ψ) =
      lindenbaumClass L (φ.disj ψ) := by
  have hx := mem_firstOrderSentences.mpr ⟨φ, hφ, rfl⟩
  have hy := mem_firstOrderSentences.mpr ⟨ψ, hψ, rfl⟩
  have hc := booleanQuotientBinary_class (firstOrderEquivalence_equivalence L)
    (fun hx hy => (firstOrder_operations_closed hx hy).1)
    (fun hx hx' hy hy' hxx hyy => (firstOrder_operations_congr hx hx' hy hy' hxx hyy).1) hx hy
  simpa only [lindenbaumJoin, lindenbaumClass, firstOrderBinary, firstOrderDecode_code] using hc

/-- **Source:** Jech, Chapter 7, class equation for logical meet,
p.79. **Statement:** Meeting sentence classes gives the class of their
conjunction. **Proof:** Apply the compatible binary quotient lift.
**Formalization:** Evaluates the actual operation without chosen representatives. -/
theorem lindenbaumMeet_class {L : FirstOrderLanguage V} {φ ψ : FirstOrderSyntax V}
    (hφ : φ.IsSentence L) (hψ : ψ.IsSentence L) :
    lindenbaumMeet L (lindenbaumClass L φ) (lindenbaumClass L ψ) =
      lindenbaumClass L (φ.conj ψ) := by
  have hx := mem_firstOrderSentences.mpr ⟨φ, hφ, rfl⟩
  have hy := mem_firstOrderSentences.mpr ⟨ψ, hψ, rfl⟩
  have hc := booleanQuotientBinary_class (firstOrderEquivalence_equivalence L)
    (fun hx hy => (firstOrder_operations_closed hx hy).2.1)
    (fun hx hx' hy hy' hxx hyy => (firstOrder_operations_congr hx hx' hy hy' hxx hyy).2.1) hx hy
  simpa only [lindenbaumMeet, lindenbaumClass, firstOrderBinary, firstOrderDecode_code] using hc

/-- **Source:** Jech, Chapter 7, class equation for complement,
p.79. **Statement:** Complementing a sentence class gives the class
of its negation. **Proof:** Apply the compatible unary quotient lift.
**Formalization:** This is equality of the constructed actual sets. -/
theorem lindenbaumNegation_class {L : FirstOrderLanguage V} {φ : FirstOrderSyntax V}
    (hφ : φ.IsSentence L) :
    lindenbaumNegation L (lindenbaumClass L φ) = lindenbaumClass L φ.neg := by
  have hx := mem_firstOrderSentences.mpr ⟨φ, hφ, rfl⟩
  have hc := booleanQuotientUnary_class (firstOrderEquivalence_equivalence L)
    (fun hx => (firstOrder_operations_closed hx hx).2.2)
    (fun hx hy hxy => (firstOrder_operations_congr hx hy hx hy hxy hxy).2.2) hx
  simpa only [lindenbaumNegation, lindenbaumClass, firstOrderNegation,
    firstOrderDecode_code] using hc

/-- **Source:** Jech, Chapter 7, Boolean identities as logical
tautologies, p.79. **Statement:** Propositionally equivalent sentences
have equal logical classes.
**Proof:** A tautology leaf proves their equivalence; use the exact equality criterion.
**Formalization:** This is a sufficient proof construction, not a semantic definition of class equality. -/
theorem lindenbaumClass_eq_of_propositional {L : FirstOrderLanguage V}
    {φ ψ : FirstOrderSyntax V} (hφ : φ.IsSentence L) (hψ : ψ.IsSentence L)
    (h : ∀ v, φ.propositionalValue v ↔ ψ.propositionalValue v) :
    lindenbaumClass L φ = lindenbaumClass L ψ :=
  (lindenbaumClass_eq_iff hφ hψ).mpr (firstOrder_propositional (hφ.1.iff hψ.1) h)

private theorem lindenbaum_unit_sentence (L : FirstOrderLanguage V) :
    (FirstOrderSyntax.truth.disj FirstOrderSyntax.truth.neg).IsSentence L := by
  have ht := (truth_falsity_sentences L).1
  exact (ht.connectives (ht.connectives ht).1).2.2.1

/-- **Source:** Jech, Chapter 7, arbitrary representatives of zero
and unit, p.79. **Statement:** Every sentence's excluded middle
represents the unit and its contradiction represents zero.
**Proof:** The corresponding equivalences are propositional tautologies.
**Formalization:** Proves the exact source formulas independently of the fixed defining sentence. -/
theorem lindenbaum_zero_one_classes {L : FirstOrderLanguage V} {φ : FirstOrderSyntax V}
    (hφ : φ.IsSentence L) :
    lindenbaumClass L (φ.disj φ.neg) = lindenbaumOne L ∧
      lindenbaumClass L (φ.conj φ.neg) = lindenbaumZero L := by
  classical
  have hn := (hφ.connectives hφ).1
  constructor
  · exact lindenbaumClass_eq_of_propositional (hφ.connectives hn).2.2.1
      (lindenbaum_unit_sentence L) (fun _ => ⟨fun _ => Classical.em _, fun _ => Classical.em _⟩)
  · exact lindenbaumClass_eq_of_propositional (hφ.connectives hn).2.1
      (truth_falsity_sentences L).2
      (fun _ => ⟨fun h => False.elim (h.2 h.1), fun h => False.elim (h.2 h.1)⟩)

/-- **Source:** Jech, Chapter 7, the Lindenbaum algebra assertion,
p.79. **Statement:** The actual quotient of all sentences by provable
equivalence is a nontrivial Boolean algebra with the displayed operations.
**Proof:** Evaluate operations on sentence classes, derive every Boolean
identity as a propositional tautology, and use singleton soundness for
nontriviality. **Formalization:** The language is arbitrary and set-sized;
syntax, finite proofs, equivalence classes and operations are all internally represented. -/
theorem lindenbaum_isBoolean (L : FirstOrderLanguage V) :
    IsBooleanAlgebraOn (lindenbaumAlgebra L) (lindenbaumZero L) (lindenbaumOne L)
      (lindenbaumJoin L) (lindenbaumMeet L) (lindenbaumNegation L) := by
  have hc : ∀ φ : FirstOrderSyntax V, φ.IsSentence L → lindenbaumClass L φ ∈ˢ lindenbaumAlgebra L :=
    fun φ hφ => mem_lindenbaumAlgebra.mpr ⟨φ, hφ, rfl⟩
  have hzero := (truth_falsity_sentences L).2
  have hone := lindenbaum_unit_sentence L
  refine ⟨hc _ hzero, hc _ hone, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro he
    have hp := ((lindenbaumClass_eq_iff hzero hone).mp he).singleton_sound
    have hz := hp.mpr (Or.inl True.intro)
    exact hz.2 hz.1
  · intro U W hU hW
    obtain ⟨φ, hφ, rfl⟩ := mem_lindenbaumAlgebra.mp hU
    obtain ⟨ψ, hψ, rfl⟩ := mem_lindenbaumAlgebra.mp hW
    rw [lindenbaumJoin_class hφ hψ]
    exact hc _ (hφ.connectives hψ).2.2.1
  · intro U W hU hW
    obtain ⟨φ, hφ, rfl⟩ := mem_lindenbaumAlgebra.mp hU
    obtain ⟨ψ, hψ, rfl⟩ := mem_lindenbaumAlgebra.mp hW
    rw [lindenbaumMeet_class hφ hψ]
    exact hc _ (hφ.connectives hψ).2.1
  · intro U hU
    obtain ⟨φ, hφ, rfl⟩ := mem_lindenbaumAlgebra.mp hU
    rw [lindenbaumNegation_class hφ]
    exact hc _ (hφ.connectives hφ).1
  · intro U W hU hW
    obtain ⟨φ, hφ, rfl⟩ := mem_lindenbaumAlgebra.mp hU
    obtain ⟨ψ, hψ, rfl⟩ := mem_lindenbaumAlgebra.mp hW
    rw [lindenbaumJoin_class hφ hψ, lindenbaumJoin_class hψ hφ]
    exact lindenbaumClass_eq_of_propositional (hφ.connectives hψ).2.2.1
      (hψ.connectives hφ).2.2.1 (fun _ => or_comm)
  · intro U W hU hW
    obtain ⟨φ, hφ, rfl⟩ := mem_lindenbaumAlgebra.mp hU
    obtain ⟨ψ, hψ, rfl⟩ := mem_lindenbaumAlgebra.mp hW
    rw [lindenbaumMeet_class hφ hψ, lindenbaumMeet_class hψ hφ]
    exact lindenbaumClass_eq_of_propositional (hφ.connectives hψ).2.1
      (hψ.connectives hφ).2.1 (fun _ => and_comm)
  · intro U W Z hU hW hZ
    obtain ⟨φ, hφ, rfl⟩ := mem_lindenbaumAlgebra.mp hU
    obtain ⟨ψ, hψ, rfl⟩ := mem_lindenbaumAlgebra.mp hW
    obtain ⟨χ, hχ, rfl⟩ := mem_lindenbaumAlgebra.mp hZ
    have hφψ := (hφ.connectives hψ).2.2.1
    have hψχ := (hψ.connectives hχ).2.2.1
    rw [lindenbaumJoin_class hφ hψ, lindenbaumJoin_class hφψ hχ,
      lindenbaumJoin_class hψ hχ, lindenbaumJoin_class hφ hψχ]
    exact lindenbaumClass_eq_of_propositional (hφψ.connectives hχ).2.2.1
      (hφ.connectives hψχ).2.2.1 (fun _ => or_assoc)
  · intro U W Z hU hW hZ
    obtain ⟨φ, hφ, rfl⟩ := mem_lindenbaumAlgebra.mp hU
    obtain ⟨ψ, hψ, rfl⟩ := mem_lindenbaumAlgebra.mp hW
    obtain ⟨χ, hχ, rfl⟩ := mem_lindenbaumAlgebra.mp hZ
    have hφψ := (hφ.connectives hψ).2.1
    have hψχ := (hψ.connectives hχ).2.1
    rw [lindenbaumMeet_class hφ hψ, lindenbaumMeet_class hφψ hχ,
      lindenbaumMeet_class hψ hχ, lindenbaumMeet_class hφ hψχ]
    exact lindenbaumClass_eq_of_propositional (hφψ.connectives hχ).2.1
      (hφ.connectives hψχ).2.1 (fun _ => and_assoc)
  · intro U W Z hU hW hZ
    obtain ⟨φ, hφ, rfl⟩ := mem_lindenbaumAlgebra.mp hU
    obtain ⟨ψ, hψ, rfl⟩ := mem_lindenbaumAlgebra.mp hW
    obtain ⟨χ, hχ, rfl⟩ := mem_lindenbaumAlgebra.mp hZ
    have ho := (hψ.connectives hχ).2.2.1
    have hm1 := (hφ.connectives hψ).2.1
    have hm2 := (hφ.connectives hχ).2.1
    rw [lindenbaumJoin_class hψ hχ, lindenbaumMeet_class hφ ho,
      lindenbaumMeet_class hφ hψ, lindenbaumMeet_class hφ hχ, lindenbaumJoin_class hm1 hm2]
    exact lindenbaumClass_eq_of_propositional (hφ.connectives ho).2.1
      (hm1.connectives hm2).2.2.1 (fun _ => and_or_left)
  · intro U W Z hU hW hZ
    obtain ⟨φ, hφ, rfl⟩ := mem_lindenbaumAlgebra.mp hU
    obtain ⟨ψ, hψ, rfl⟩ := mem_lindenbaumAlgebra.mp hW
    obtain ⟨χ, hχ, rfl⟩ := mem_lindenbaumAlgebra.mp hZ
    have hm := (hψ.connectives hχ).2.1
    have ho1 := (hφ.connectives hψ).2.2.1
    have ho2 := (hφ.connectives hχ).2.2.1
    rw [lindenbaumMeet_class hψ hχ, lindenbaumJoin_class hφ hm,
      lindenbaumJoin_class hφ hψ, lindenbaumJoin_class hφ hχ, lindenbaumMeet_class ho1 ho2]
    exact lindenbaumClass_eq_of_propositional (hφ.connectives hm).2.2.1
      (ho1.connectives ho2).2.1 (fun _ => or_and_left)
  · intro U W hU hW
    obtain ⟨φ, hφ, rfl⟩ := mem_lindenbaumAlgebra.mp hU
    obtain ⟨ψ, hψ, rfl⟩ := mem_lindenbaumAlgebra.mp hW
    have ho := (hφ.connectives hψ).2.2.1
    rw [lindenbaumJoin_class hφ hψ, lindenbaumMeet_class hφ ho]
    exact lindenbaumClass_eq_of_propositional (hφ.connectives ho).2.1 hφ
      (fun _ => ⟨And.left, fun h => ⟨h, Or.inl h⟩⟩)
  · intro U W hU hW
    obtain ⟨φ, hφ, rfl⟩ := mem_lindenbaumAlgebra.mp hU
    obtain ⟨ψ, hψ, rfl⟩ := mem_lindenbaumAlgebra.mp hW
    have hm := (hφ.connectives hψ).2.1
    rw [lindenbaumMeet_class hφ hψ, lindenbaumJoin_class hφ hm]
    exact lindenbaumClass_eq_of_propositional (hφ.connectives hm).2.2.1 hφ
      (fun _ => ⟨fun h => h.elim id And.left, Or.inl⟩)
  · intro U hU
    obtain ⟨φ, hφ, rfl⟩ := mem_lindenbaumAlgebra.mp hU
    rw [lindenbaumNegation_class hφ, lindenbaumJoin_class hφ (hφ.connectives hφ).1]
    exact (lindenbaum_zero_one_classes hφ).1
  · intro U hU
    obtain ⟨φ, hφ, rfl⟩ := mem_lindenbaumAlgebra.mp hU
    rw [lindenbaumNegation_class hφ, lindenbaumMeet_class hφ (hφ.connectives hφ).1]
    exact (lindenbaum_zero_one_classes hφ).2

/-- **Source:** Jech, Chapter 7, internal operations for the logical
Boolean algebra, p.79. **Statement:** Its join, meet and negation give
actual function graphs on the algebra square and algebra carrier.
**Proof:** Restrict the proved carrier-closed operations to graphs.
**Formalization:** Completes the internal set-and-operation representation. -/
theorem lindenbaum_operation_graphs (L : FirstOrderLanguage V) :
    IsFunctionFrom (booleanBinaryGraph (lindenbaumAlgebra L) (lindenbaumJoin L))
      (prod (lindenbaumAlgebra L) (lindenbaumAlgebra L)) (lindenbaumAlgebra L) ∧
    IsFunctionFrom (booleanBinaryGraph (lindenbaumAlgebra L) (lindenbaumMeet L))
      (prod (lindenbaumAlgebra L) (lindenbaumAlgebra L)) (lindenbaumAlgebra L) ∧
    IsFunctionFrom (graph (lindenbaumAlgebra L) (lindenbaumNegation L))
      (lindenbaumAlgebra L) (lindenbaumAlgebra L) := by
  have hB := lindenbaum_isBoolean L
  exact ⟨booleanBinaryGraph_function hB.join_closed, booleanBinaryGraph_function hB.meet_closed,
    graph_isFunctionFrom (fun _ hx => hB.neg_closed hx)⟩

end Jech.Chapter07
