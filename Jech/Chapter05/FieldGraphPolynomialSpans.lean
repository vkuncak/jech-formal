import Jech.Chapter05.FieldGraphAdjoinSpan

/-!
# Powers of an algebraic element

An internal monomial with coefficient one evaluates to the associated
power. Dividing that monomial by an annihilating polynomial reduces
each power to a combination of the powers below the degree.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** A monomial with coefficient one evaluates to the corresponding power.
**Proof:** In the sum over its coefficient graph, the term indexed by the degree
is the power itself and every other term is zero.
**Formalization:** The exponent and the coefficient graph's domain are internal ordinals. -/
theorem polynomialGraphEvaluate_monomial_one {K F e x i : V}
    (hK : IsFieldGraph K) (hF : IsFieldGraph F) (he : IsFieldGraphEmbedding K F e)
    (hx : x ∈ˢ FieldGraph.carrier F) (hi : i ∈ˢ (omega : V)) :
    polynomialGraphEvaluate F e x
        (polynomialGraphMonomial (FieldGraph.carrier K) (FieldGraph.zero K) (FieldGraph.one K) i) =
      fieldGraphPower F x i := by
  classical
  let p := polynomialGraphMonomial (FieldGraph.carrier K) (FieldGraph.zero K) (FieldGraph.one K) i
  have hp : IsPolynomialCode (FieldGraph.carrier K) (FieldGraph.zero K) p :=
    polynomialGraphMonomial_isPolynomialCode hK.zero_mem hK.one_mem hi
  have hdom : dom p = vsucc i :=
    polynomialGraphMonomial_dom hK.zero_mem hK.one_mem hi hK.zero_ne_one.symm
  let s := fieldGraphPowerSequence F x (vsucc i)
  let t := fieldGraphCombinationTerms F e s p (vsucc i)
  have hmem (j : V) (hj : j ∈ˢ vsucc i) : fieldGraphPower F x j ∈ˢ FieldGraph.carrier F :=
    fieldGraphPower_mem hF hx (omega_transitive _ _ (vsucc_mem_omega hi) hj)
  have hterm (j : V) (hj : j ∈ˢ vsucc i) :
      value t j = FieldGraph.mul F
        (value e (if j = i then FieldGraph.one K else FieldGraph.zero K))
        (fieldGraphPower F x j) := by
    have hjp : j ∈ˢ dom p := hdom.symm ▸ hj
    have hc : value p j = if j = i then FieldGraph.one K else FieldGraph.zero K := by
      have h := polynomialGraphCoefficient_monomial hK.zero_mem hK.one_mem hi j
      change polynomialGraphCoefficient (FieldGraph.zero K) p j = _ at h
      rw [polynomialGraphCoefficient, ite_eq_left hjp] at h
      exact h
    have hs : value s j = fieldGraphPower F x j :=
      fieldGraphPowerSequence_value hF hx (vsucc_mem_omega hi) hj
    have hcm : value p j ∈ˢ FieldGraph.carrier K := by
      rw [hc]
      split
      · exact hK.one_mem
      · exact hK.zero_mem
    rw [show t = fieldGraphCombinationTerms F e s p (vsucc i) from rfl,
      fieldGraphCombinationTerms_value hF he hj hcm (hs.symm ▸ hmem j hj), hc, hs]
  have ht (j : V) (hj : j ∈ˢ vsucc i) : value t j ∈ˢ FieldGraph.carrier F := by
    rw [hterm j hj]
    apply hF.mul_closed _ (hmem j hj)
    split
    · rw [he.map_one]
      exact hF.one_mem
    · rw [he.map_zero]
      exact hF.zero_mem
  have hz (j : V) (hj : j ∈ˢ vsucc i) (hne : j ≠ i) : value t j = FieldGraph.zero F := by
    rw [hterm j hj, ite_eq_right hne, he.map_zero, hF.zero_mul (hmem j hj)]
  change polynomialGraphEvaluate F e x p = _
  rw [polynomialGraphEvaluate_eq_linearCombination hF he hx hp.domain.1 hp.domain.2, hdom]
  change fieldGraphFiniteSum F t (vsucc i) = _
  rw [fieldGraphFiniteSum_eq_single hF (vsucc_mem_omega hi) (self_mem_vsucc i) ht hz,
    hterm i (self_mem_vsucc i), ite_eq_left rfl, he.map_one, hF.one_mul (fieldGraphPower_mem hF hx hi)]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** If a nonzero polynomial annihilates a point, the powers of
that point lie in the span of the powers below the polynomial's degree.
**Proof:** Represent each power by a monomial and reduce it by division
by the annihilator. The remainder has the same value at the point.
**Formalization:** The generators and the coefficients of the combination
are function graphs on the same internal ordinal. -/
theorem fieldGraphPower_in_span_of_algebraic {K F e x p i : V}
    (hK : IsFieldGraph K) (hF : IsFieldGraph F) (he : IsFieldGraphEmbedding K F e)
    (hx : x ∈ˢ FieldGraph.carrier F)
    (hp : IsPolynomialCode (FieldGraph.carrier K) (FieldGraph.zero K) p)
    (hpne : p ≠ empty) (hpzero : polynomialGraphEvaluate F e x p = FieldGraph.zero F)
    (hi : i ∈ˢ (omega : V)) :
    InFieldGraphSpan K F e (fieldGraphPowerSequence F x (polynomialGraphDegree p))
      (fieldGraphPower F x i) := by
  rw [← polynomialGraphEvaluate_monomial_one hK hF he hx hi]
  exact FieldGraph.polynomialGraphEvaluate_in_reduced_span hK hF he hx
    (polynomialGraphMonomial_isPolynomialCode hK.zero_mem hK.one_mem hi) hp hpne hpzero

end Jech.Chapter05
