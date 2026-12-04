import Jech.Chapter05.FieldGraphAlgebraicity
import Jech.Chapter05.FieldGraphEmbeddingBridge
import Jech.Chapter05.AlgebraicFieldExtensions
import Jech.Chapter05.PolynomialGraphEvaluationBridge

/-!
# Comparing algebraic closure predicates

The normalized set graph and typed polynomial have the same support
length. Consequently they agree on which polynomials are zero and which
have positive degree. The evaluation comparison then identifies the two
formulations of algebraic extensions and algebraically closed fields.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

private theorem dom_ofFieldPolynomial {F : InternalField V} (p : FieldPolynomial F.Point) :
    dom (PolynomialGraph.ofFieldPolynomial p).val = vnat p.size := by
  change dom (graph (vnat p.size) (fun i => (p.coeff (naturalValue i)).val)) = vnat p.size
  exact dom_graph _ _

private theorem dom_toFieldPolynomial {F : InternalField V} (p : PolynomialGraph F) :
    dom p.val = vnat p.toFieldPolynomial.size := by
  have h := dom_ofFieldPolynomial p.toFieldPolynomial
  simpa only [PolynomialGraph.ofFieldPolynomial_toFieldPolynomial] using h

private theorem ofFieldPolynomial_zero {F : InternalField V} :
    (PolynomialGraph.ofFieldPolynomial (0 : FieldPolynomial F.Point)).val = empty := by
  have h : (0 : FieldPolynomial F.Point).size = 0 := FieldPolynomial.size_eq_zero_iff.mpr rfl
  change graph (vnat (0 : FieldPolynomial F.Point).size)
    (fun i => ((0 : FieldPolynomial F.Point).coeff (naturalValue i)).val) = empty
  rw [h]
  apply ConLeche.SetTheory.ext
  intro p
  constructor
  · intro hp
    obtain ⟨a, ha, _⟩ := Jech.Chapter01.mem_graph.mp hp
    exact (not_mem_empty a ha).elim
  · intro hp
    exact (not_mem_empty p hp).elim

private theorem polynomial_zero_iff_empty {F : InternalField V} (p : PolynomialGraph F) :
    p.toFieldPolynomial = 0 ↔ p.val = empty := by
  constructor
  · intro h
    rw [← PolynomialGraph.ofFieldPolynomial_toFieldPolynomial p, h]
    exact ofFieldPolynomial_zero
  · intro h
    have hp : p = PolynomialGraph.ofFieldPolynomial (0 : FieldPolynomial F.Point) :=
      Subtype.ext (h.trans ofFieldPolynomial_zero.symm)
    rw [hp, PolynomialGraph.toFieldPolynomial_ofFieldPolynomial]

private theorem polynomial_positive_iff_index_one {F : InternalField V} (p : PolynomialGraph F) :
    1 < p.toFieldPolynomial.size ↔ vsucc (empty : V) ∈ˢ dom p.val := by
  rw [dom_toFieldPolynomial]
  exact finiteOrdinal_mem_iff.symm

private noncomputable def codeFor {F : V} (hF : IsFieldGraph F) {p : V}
    (hp : p ∈ˢ polynomialGraphSet (FieldGraph.carrier F) (FieldGraph.zero F)) :
    PolynomialGraph hF.toInternalField :=
  ⟨p, by simpa only [hF.toInternalField_carrier, hF.toInternalField_zero] using hp⟩

private theorem codeFor_mem {F : V} (hF : IsFieldGraph F) (p : PolynomialGraph hF.toInternalField) :
    p.val ∈ˢ polynomialGraphSet (FieldGraph.carrier F) (FieldGraph.zero F) := by
  simpa only [hF.toInternalField_carrier, hF.toInternalField_zero] using p.property

private theorem evaluation_agrees {F G e : V} (hF : IsFieldGraph F) (hG : IsFieldGraph G)
    (he : IsFieldGraphEmbedding F G e) (x : hG.toInternalField.Point)
    (p : PolynomialGraph hF.toInternalField) :
    polynomialGraphEvaluate G e x.val p.val =
      (FieldPolynomial.evalMap (he.toFieldEmbedding hF hG) x p.toFieldPolynomial).val := by
  simpa only [he.toFieldEmbedding_internalGraph hF hG] using
    polynomialGraphEvaluate_toFieldPolynomial hF hG (he.toFieldEmbedding hF hG) x p

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** An internal member of the target is algebraic over the base graph precisely when its typed member is algebraic over the corresponding typed embedding.
**Proof:** Read or encode an annihilating polynomial. The representation preserves nonzeroness and evaluation.
**Formalization:** The two formulations agree on the same underlying target set. -/
theorem fieldGraphAlgebraicElement_iff {F G e : V} (hF : IsFieldGraph F) (hG : IsFieldGraph G)
    (he : IsFieldGraphEmbedding F G e) (x : hG.toInternalField.Point) :
    IsFieldGraphAlgebraicElement F G e x.val ↔ IsAlgebraicElement (he.toFieldEmbedding hF hG) x := by
  constructor
  · rintro ⟨p, hp, hn, hz⟩
    let q := codeFor hF hp
    refine ⟨q.toFieldPolynomial, fun h => hn ((polynomial_zero_iff_empty q).mp h), Subtype.ext ?_⟩
    exact (evaluation_agrees hF hG he x q).symm.trans (hz.trans hG.toInternalField_zero.symm)
  · rintro ⟨p, hn, hz⟩
    let q := PolynomialGraph.ofFieldPolynomial p
    have heq : q.toFieldPolynomial = p := PolynomialGraph.toFieldPolynomial_ofFieldPolynomial p
    refine ⟨q.val, codeFor_mem hF q, ?_, ?_⟩
    · intro h
      exact hn (heq.symm.trans ((polynomial_zero_iff_empty q).mpr h))
    · rw [evaluation_agrees hF hG he x q, heq, hz, hG.toInternalField_zero]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The algebraicity predicates for the graph extension and its typed view are equivalent.
**Proof:** Apply the element comparison to all members of the same carrier.
**Formalization:** The graph predicate quantifies over the actual carrier, and the typed predicate uses its member subtype. -/
theorem fieldGraphAlgebraic_iff {F G e : V} (hF : IsFieldGraph F) (hG : IsFieldGraph G)
    (he : IsFieldGraphEmbedding F G e) :
    IsFieldGraphAlgebraic F G e ↔ IsAlgebraic (he.toFieldEmbedding hF hG) := by
  constructor
  · intro h x
    exact (fieldGraphAlgebraicElement_iff hF hG he x).mp (h _ x.property)
  · intro h x hx
    exact (fieldGraphAlgebraicElement_iff hF hG he ⟨x, hx⟩).mpr (h ⟨x, hx⟩)

private theorem identity_evaluation_agrees {F : V} (hF : IsFieldGraph F)
    (x : hF.toInternalField.Point) (p : PolynomialGraph hF.toInternalField) :
    polynomialGraphEvaluate F (fieldGraphIdentity F) x.val p.val =
      (FieldPolynomial.evalMap id x p.toFieldPolynomial).val := by
  let e := (fieldGraphIdentity_embedding hF).toFieldEmbedding hF hF
  have heq : e.toFun = id := funext (fun a => Subtype.ext (fieldGraphIdentity_value a.property))
  have h := evaluation_agrees hF hF (fieldGraphIdentity_embedding hF) x p
  change polynomialGraphEvaluate F (fieldGraphIdentity F) x.val p.val =
    (FieldPolynomial.evalMap e.toFun x p.toFieldPolynomial).val at h
  simpa only [heq] using h

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** A field code is algebraically closed precisely when the typed field on its members is algebraically closed.
**Proof:** The polynomial representations agree on positive degree, and evaluation along the identity agrees for each root candidate.
**Formalization:** The witness in the internal field is the underlying set of the typed root. -/
theorem fieldGraphAlgebraicallyClosed_iff {F : V} (hF : IsFieldGraph F) :
    IsFieldGraphAlgebraicallyClosed F ↔ IsAlgebraicallyClosed hF.toInternalField.Point := by
  constructor
  · intro h p hp
    let q := PolynomialGraph.ofFieldPolynomial p
    have heq : q.toFieldPolynomial = p := PolynomialGraph.toFieldPolynomial_ofFieldPolynomial p
    have hq : 1 < q.toFieldPolynomial.size := heq.symm ▸ hp
    obtain ⟨x, hx, hroot⟩ := h q.val (codeFor_mem hF q) ((polynomial_positive_iff_index_one q).mp hq)
    let y : hF.toInternalField.Point := ⟨x, hx⟩
    refine ⟨y, Subtype.ext ?_⟩
    have he := identity_evaluation_agrees hF y q
    rw [heq] at he
    exact he.symm.trans (hroot.trans hF.toInternalField_zero.symm)
  · intro h p hp hn
    let q := codeFor hF hp
    obtain ⟨y, hy⟩ := h q.toFieldPolynomial ((polynomial_positive_iff_index_one q).mpr hn)
    refine ⟨y.val, y.property, ?_⟩
    rw [show p = q.val from rfl, identity_evaluation_agrees hF y q, hy, hF.toInternalField_zero]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** An internal graph extension is an algebraic closure exactly when its typed extension is an algebraic closure.
**Proof:** Combine the algebraicity and algebraic-closedness comparisons.
**Formalization:** The typed extension reads the specified base graph, so the comparison retains the same base map. -/
theorem fieldGraphAlgebraicClosure_iff {F G e : V} (hF : IsFieldGraph F) (hG : IsFieldGraph G)
    (he : IsFieldGraphEmbedding F G e) :
    IsFieldGraphAlgebraicClosure F G e ↔ IsAlgebraicClosure (he.toFieldEmbedding hF hG) :=
  ⟨fun h => ⟨(fieldGraphAlgebraic_iff hF hG he).mp h.algebraic,
      (fieldGraphAlgebraicallyClosed_iff hG).mp h.closed⟩,
    fun h => ⟨he, (fieldGraphAlgebraic_iff hF hG he).mpr h.1,
      (fieldGraphAlgebraicallyClosed_iff hG).mpr h.2⟩⟩

end Jech.Chapter05
