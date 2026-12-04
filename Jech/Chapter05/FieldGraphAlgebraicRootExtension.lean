import Jech.Chapter05.FieldGraphAdjoinAlgebraic
import Jech.Chapter05.PolynomialGraphAdjoinIrreducible
import Jech.Chapter05.PolynomialGraphEvaluationMultiplicative

/-!
# Finding a root in an algebraic graph extension

For any nonconstant graph polynomial, take an irreducible factor and
adjoin a root of that factor. The principal quotient field is algebraic
over the base. Evaluation of the original polynomial at the new point
is zero because evaluation respects multiplication.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn,
p. 50. **Statement:** Each nonconstant graph polynomial has a root in
an algebraic extension given by a field code and an embedding graph.
**Proof:** Select an irreducible factor, form its actual quotient field,
and apply multiplicative evaluation to the factorization.
**Formalization:** The root is the residue of the variable.
**Axiom note:** The explicit Choice hypothesis supplies bounded
selections in the finite span algebraicity proof. -/
theorem exists_algebraicFieldGraph_extension_with_root (hAC : AxiomOfChoice V) {F p : V}
    (hF : IsFieldGraph F) (hp : IsPolynomialCode (FieldGraph.carrier F) (FieldGraph.zero F) p)
    (hpos : vsucc (empty : V) ∈ˢ dom p) :
    ∃ G j x, IsFieldGraph G ∧ IsFieldGraphEmbedding F G j ∧ IsFieldGraphAlgebraic F G j ∧
      x ∈ˢ FieldGraph.carrier G ∧ polynomialGraphEvaluate G j x p = FieldGraph.zero G := by
  obtain ⟨q, t, hq, ht, he⟩ := exists_irreducible_polynomialGraph_factor hF hp hpos
  have hqne : q ≠ empty := by
    rintro rfl
    obtain ⟨y, hy⟩ := mem_dom.mp hq.2.1
    exact not_mem_empty _ hy
  let G := FieldGraph.adjoinRoot F q
  let j := FieldGraph.adjoinRootBase F q
  let x := FieldGraph.adjoinedRoot F q
  have hdata := FieldGraph.PolynomialAdjoinData.of_irreducible hF hq
  have hG : IsFieldGraph G := FieldGraph.adjoinRoot_isFieldGraph hdata
  have hj : IsFieldGraphEmbedding F G j := FieldGraph.adjoinRootBase_isEmbedding hF hdata
  have hx : x ∈ˢ FieldGraph.carrier G := FieldGraph.adjoinedRoot_mem hF
  have htval := polynomialGraphEvaluate_mem hG hx hj.isInjectionFrom.1 ht.domain.1 ht.domain.2
  refine ⟨G, j, x, hG, hj, FieldGraph.adjoinRoot_isAlgebraic hAC hF hdata hqne, hx, ?_⟩
  rw [he, polynomialGraphEvaluate_mul hF hG hj hx hq.1 ht,
    show polynomialGraphEvaluate G j x q = FieldGraph.zero G from FieldGraph.adjoinedRoot_equation hF hdata,
    hG.zero_mul htval]

end Jech.Chapter05
