import Jech.Chapter05.AlgebraicFieldExtensions
import Jech.Chapter05.FiniteFieldSpans

namespace Jech.Chapter05

open Lean.Grind

universe u v
variable {K : Type u} {L : Type v} [Field K] [Field L]

private theorem sum_split_head (n : Nat) (a : Nat → L) :
    fieldSum (n+1) a = a 0 + fieldSum n (fun i => a (i+1)) := by
  induction n with
  | zero => simp only [fieldSum]; grind
  | succ n ih =>
    change fieldSum (n+1) a + a (n+1) =
      a 0 + (fieldSum n (fun i => a (i+1)) + a (n+1))
    rw [ih]
    grind

private theorem sum_factor (n : Nat) (x : L) (a : Nat → L) :
    fieldSum n (fun i => x * a i) = x * fieldSum n a := by
  induction n with
  | zero => simp [fieldSum, Semiring.mul_zero]
  | succ n ih => simp only [fieldSum, ih]; grind

private theorem coeff_ofFn (c : Nat → K) {n i : Nat} (hi : i < n) :
    (FieldPolynomial.ofList (List.ofFn (fun j : Fin n => c j.val))).coeff i = c i := by
  induction n generalizing c i with
  | zero => omega
  | succ n ih =>
    rw [List.ofFn_succ, FieldPolynomial.ofList_cons]
    cases i with
    | zero =>
      simp only [FieldPolynomial.coeff_add, FieldPolynomial.coeff_C_zero,
        FieldPolynomial.coeff_X_mul_zero, Semiring.add_zero]
      rfl
    | succ i =>
      simp only [FieldPolynomial.coeff_add, FieldPolynomial.coeff_C_succ,
        FieldPolynomial.coeff_X_mul_succ]
      rw [Semiring.add_comm, Semiring.add_zero]
      exact ih (fun j => c (j+1)) (by omega)

private theorem eval_ofFn_sum {f : K → L} (hf : FieldMap f) (x : L) (n : Nat) (c : Nat → K) :
    FieldPolynomial.evalMap f x (FieldPolynomial.ofList (List.ofFn (fun i : Fin n => c i.val))) =
      fieldSum n (fun i => f (c i) * x ^ i) := by
  induction n generalizing c with
  | zero =>
    rw [List.ofFn_zero, FieldPolynomial.ofList_nil]
    exact (FieldPolynomial.evalMap_isFieldMap x hf).map_zero
  | succ n ih =>
    have hEval := FieldPolynomial.evalMap_isFieldMap x hf
    rw [List.ofFn_succ, FieldPolynomial.ofList_cons, hEval.map_add, hEval.map_mul,
      FieldPolynomial.evalMap_C _ hf, FieldPolynomial.evalMap_X _ hf, sum_split_head]
    change f (c 0) + x * FieldPolynomial.evalMap f x
      (FieldPolynomial.ofList (List.ofFn (fun i : Fin n => c (i.val+1)))) =
        f (c 0) * x ^ (0 : Nat) + fieldSum n (fun i => f (c (i+1)) * x ^ (i+1))
    rw [ih (fun i => c (i+1)), ← sum_factor, Semiring.pow_zero, Semiring.mul_one]
    congr 1
    apply congrArg (fieldSum n)
    funext i
    rw [Semiring.pow_succ]
    grind

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** An element whose powers lie in a finite span over the
base field is algebraic over that field.
**Proof:** A nonzero linear dependence among its powers supplies a
coefficient list for an annihilating polynomial.
**Formalization:** The coefficient witness proves the polynomial itself
is nonzero even when the coefficient list ends in zeros. -/
theorem IsAlgebraicElement.of_powers_inFieldSpan (f : FieldEmbedding K L) (x : L)
    (s : List L) (hs : ∀ i : Nat, inFieldSpan f.toFun s (x ^ i)) : IsAlgebraicElement f x := by
  obtain ⟨n,c,⟨i,hi,hc⟩,hz⟩ := finiteFieldSpan_dependence f.toFieldMap s (fun i => x^i) hs
  refine ⟨FieldPolynomial.ofList (List.ofFn (fun j : Fin n => c j.val)), ?_, ?_⟩
  · intro h
    have he := congrArg (fun p : FieldPolynomial K => p.coeff i) h
    rw [coeff_ofFn c hi, FieldPolynomial.coeff_zero] at he
    exact hc he
  · exact (eval_ofFn_sum f.toFieldMap x n c).trans hz

end Jech.Chapter05
