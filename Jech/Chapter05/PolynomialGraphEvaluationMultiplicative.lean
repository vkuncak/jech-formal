import Jech.Chapter05.PolynomialGraphEvaluationLaws
import Jech.Chapter05.PolynomialGraphMultiplication

/-!
# Multiplicative evaluation of polynomial graphs

Evaluation sends a constant to its image in the target field and sends
a shift to multiplication by the evaluation point. Internal induction
on the length of a polynomial then proves compatibility with
convolution, using the constant-and-tail decomposition.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u

variable {V : Type u} [SetTheory V]

variable {F G e x p q : V}

local notation "K" => FieldGraph.carrier F
local notation "L" => FieldGraph.carrier G
local notation "z" => FieldGraph.zero F
local notation "Code" => IsPolynomialCode (FieldGraph.carrier F) (FieldGraph.zero F)
local notation "eval" => polynomialGraphEvaluate G e x

private theorem eval_mem (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding F G e)
    (hx : x ∈ˢ L) (hp : Code p) : eval p ∈ˢ L :=
  polynomialGraphEvaluate_mem hG hx he.isInjectionFrom.1 hp.domain.1 hp.domain.2

/-- **Source:** Jech, Chapter 5, polynomial evaluation for root adjunction, p. 50.
**Statement:** Evaluation of the product with a source constant gives
the polynomial value multiplied by the image of that constant.
**Proof:** Multiplication of two constants agrees with the field product.
Induct on the polynomial and use the zero, addition and shift laws.
**Formalization:** The induction takes place on the exact internal graph
domain and evaluates the given embedding graph on the constants. -/
theorem polynomialGraphEvaluate_mul_constant (hF : IsFieldGraph F) (hG : IsFieldGraph G)
    (he : IsFieldGraphEmbedding F G e) (hx : x ∈ˢ L) (hp : Code p)
    {a : V} (ha : a ∈ˢ K) :
    eval (FieldGraph.polynomialMul F p (polynomialGraphConstant K z a)) =
      FieldGraph.mul G (eval p) (value e a) := by
  let c := polynomialGraphConstant K z a
  have hc : Code c := polynomialGraphConstant_isPolynomialCode ha
  have hea := he.value_mem ha
  apply FieldGraph.polynomial_induction hF
    (fun p => eval (FieldGraph.polynomialMul F p c) = FieldGraph.mul G (eval p) (value e a)) _ _ hp
  · rw [FieldGraph.polynomialMul_zero_left hF hc, polynomialGraphEvaluate_zero hG he hx, hG.zero_mul hea]
  · intro b t hb ht ih
    let d := polynomialGraphConstant K z b
    let tX := polynomialGraphMulVariable K z t
    let tC := FieldGraph.polynomialMul F t c
    let tCX := polynomialGraphMulVariable K z tC
    have hd : Code d := polynomialGraphConstant_isPolynomialCode hb
    have htX : Code tX := polynomialGraphMulVariable_isPolynomialCode hF.zero_mem ht
    have htC : Code tC := FieldGraph.polynomialMul_isPolynomialCode hF ht hc
    have htCX : Code tCX := polynomialGraphMulVariable_isPolynomialCode hF.zero_mem htC
    have hbc := hF.mul_closed hb ha
    have hdbc : Code (polynomialGraphConstant K z (FieldGraph.mul F b a)) :=
      polynomialGraphConstant_isPolynomialCode hbc
    change eval (FieldGraph.polynomialMul F (FieldGraph.polynomialAdd F d tX) c) = _
    rw [FieldGraph.polynomialMul_add_left hF hd htX hc, FieldGraph.polynomialMul_constants hF hb ha]
    have hshift : FieldGraph.polynomialMul F tX c = tCX := FieldGraph.polynomialMul_shift_left hF ht hc
    rw [hshift, polynomialGraphEvaluate_add hF hG he hx hdbc htCX,
      polynomialGraphEvaluate_constant hF hG he hx hbc,
      polynomialGraphEvaluate_mulVariable hF hG he hx htC]
    change FieldGraph.add G (value e (FieldGraph.mul F b a)) (FieldGraph.mul G x (eval tC)) =
      FieldGraph.mul G (eval (FieldGraph.polynomialAdd F d tX)) (value e a)
    change eval tC = _ at ih
    rw [ih, he.map_mul hb ha, polynomialGraphEvaluate_add hF hG he hx hd htX,
      polynomialGraphEvaluate_constant hF hG he hx hb, polynomialGraphEvaluate_mulVariable hF hG he hx ht,
      ← hG.mul_assoc hx (eval_mem hG he hx ht) hea,
      hG.add_mul (he.value_mem hb) (hG.mul_closed hx (eval_mem hG he hx ht)) hea]

/-- **Source:** Jech, Chapter 5, polynomial evaluation for root adjunction, p. 50.
**Statement:** Evaluating a polynomial product gives the product of the
two evaluations, along any internal field embedding.
**Proof:** Induct on the right operand. Split off its constant, apply the
constant-scaling equation, and use the successor shift law on the tail.
**Formalization:** All polynomials, recursions and embeddings are set graphs.
Associativity, commutativity and distributivity are applied in the target
field to its carrier elements. -/
theorem polynomialGraphEvaluate_mul (hF : IsFieldGraph F) (hG : IsFieldGraph G)
    (he : IsFieldGraphEmbedding F G e) (hx : x ∈ˢ L) (hp : Code p) (hq : Code q) :
    eval (FieldGraph.polynomialMul F p q) = FieldGraph.mul G (eval p) (eval q) := by
  apply FieldGraph.polynomial_induction hF
    (fun q => eval (FieldGraph.polynomialMul F p q) = FieldGraph.mul G (eval p) (eval q)) _ _ hq
  · rw [FieldGraph.polynomialMul_zero_right hF hp, polynomialGraphEvaluate_zero hG he hx,
      hG.mul_zero (eval_mem hG he hx hp)]
  · intro a t ha ht ih
    let c := polynomialGraphConstant K z a
    let tX := polynomialGraphMulVariable K z t
    let pt := FieldGraph.polynomialMul F p t
    let ptX := polynomialGraphMulVariable K z pt
    have hc : Code c := polynomialGraphConstant_isPolynomialCode ha
    have htX : Code tX := polynomialGraphMulVariable_isPolynomialCode hF.zero_mem ht
    have hpt : Code pt := FieldGraph.polynomialMul_isPolynomialCode hF hp ht
    have hptX : Code ptX := polynomialGraphMulVariable_isPolynomialCode hF.zero_mem hpt
    have hpc := FieldGraph.polynomialMul_isPolynomialCode hF hp hc
    change eval (FieldGraph.polynomialMul F p (FieldGraph.polynomialAdd F c tX)) = _
    rw [FieldGraph.polynomialMul_add_right hF hp hc htX]
    have hs : FieldGraph.polynomialMul F p tX = ptX := FieldGraph.polynomialMul_shift_right hF hp ht
    rw [hs, polynomialGraphEvaluate_add hF hG he hx hpc hptX,
      polynomialGraphEvaluate_mul_constant hF hG he hx hp ha,
      polynomialGraphEvaluate_mulVariable hF hG he hx hpt]
    change eval pt = _ at ih
    change FieldGraph.add G (FieldGraph.mul G (eval p) (value e a)) (FieldGraph.mul G x (eval pt)) =
      FieldGraph.mul G (eval p) (eval (FieldGraph.polynomialAdd F c tX))
    have hpL := eval_mem hG he hx hp
    have htL := eval_mem hG he hx ht
    rw [ih, polynomialGraphEvaluate_add hF hG he hx hc htX,
      polynomialGraphEvaluate_constant hF hG he hx ha, polynomialGraphEvaluate_mulVariable hF hG he hx ht,
      hG.mul_add hpL (he.value_mem ha) (hG.mul_closed hx htL),
      ← hG.mul_assoc hx hpL htL, hG.mul_comm hx hpL, hG.mul_assoc hpL hx htL]

end Jech.Chapter05
