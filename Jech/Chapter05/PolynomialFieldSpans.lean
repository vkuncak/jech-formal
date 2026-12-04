import Jech.Chapter05.FieldPolynomials
import Jech.Chapter05.FiniteFieldSpans

/-!
# Evaluation and spans of powers

Evaluating a polynomial produces a linear combination of powers of
its argument. If a nonzero polynomial vanishes there, division by
that polynomial lets us replace every evaluation by one of bounded
degree. Thus the list of powers below that degree spans all such
values over the coefficient field.
-/

namespace Jech.Chapter05.FieldPolynomial

open Lean.Grind

universe u v
variable {K : Type u} {L : Type v} [Field K] [Field L] {f : K → L}

private theorem monomial_zero (a : K) : monomial 0 a = C a := by
  apply ext
  intro i
  cases i with
  | zero => simp [monomial]
  | succ i => simp [monomial]

private theorem monomial_succ (n : Nat) (a : K) : monomial (n + 1) a = X * monomial n a := by
  apply ext
  intro i
  cases i with
  | zero => simp [monomial]
  | succ i => simp [monomial]

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Statement:** A monomial evaluates to its scalar coefficient times
the corresponding power.
**Proof idea:** Use the multiplicativity of evaluation and induction on the exponent.
**Formalization:** The coefficient is first transported to the target field. -/
theorem evalMap_monomial (hf : FieldMap f) (x : L) (n : Nat) (a : K) :
    evalMap f x (monomial n a) = f a * x ^ n := by
  induction n with
  | zero => rw [monomial_zero, evalMap_C x hf, Semiring.pow_zero, Semiring.mul_one]
  | succ n ih =>
    rw [monomial_succ, (evalMap_isFieldMap x hf).map_mul, evalMap_X x hf, ih, Semiring.pow_succ]
    grind

private def truncate (p : FieldPolynomial K) (n : Nat) : FieldPolynomial K where
  coeff i := if i < n then p.coeff i else 0
  bounded := ⟨n, fun _ hi => ite_eq_right (by omega)⟩

private theorem truncate_eq {p : FieldPolynomial K} {n : Nat} (hn : p.size ≤ n) :
    truncate p n = p := by
  apply ext
  intro i
  change (if i < n then p.coeff i else 0) = p.coeff i
  split
  · rfl
  · exact (coeff_eq_zero_of_size_le (by omega)).symm

private theorem truncate_succ (p : FieldPolynomial K) (n : Nat) :
    truncate p (n + 1) = truncate p n + monomial n (p.coeff n) := by
  apply ext
  intro i
  rw [coeff_add]
  change (if i < n + 1 then p.coeff i else 0) =
    (if i < n then p.coeff i else 0) + (if i = n then p.coeff n else 0)
  by_cases hi : i < n
  · simp [hi, show i < n + 1 by omega, show i ≠ n by omega, Semiring.add_zero]
  · by_cases he : i = n
    · subst i
      simp [AddCommMonoid.zero_add]
    · simp [hi, he, show ¬ i < n + 1 by omega, Semiring.add_zero]

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Statement:** Evaluation equals the finite sum of coefficients times
the corresponding powers, summed up to any support bound.
**Proof idea:** Increase the coefficient cutoff one monomial at a time
and use additivity of evaluation.
**Formalization:** The bound may exceed the minimal support cutoff. -/
theorem evalMap_eq_fieldSum_of_size_le (hf : FieldMap f) (x : L)
    (p : FieldPolynomial K) (n : Nat) (hn : p.size ≤ n) :
    evalMap f x p = fieldSum n (fun i => f (p.coeff i) * x ^ i) := by
  have hsum (m : Nat) : evalMap f x (truncate p m) = fieldSum m (fun i => f (p.coeff i) * x ^ i) := by
    induction m with
    | zero =>
      have he : truncate p 0 = 0 := ext (fun i => by simp [truncate])
      rw [he, (evalMap_isFieldMap x hf).map_zero]
      rfl
    | succ m ih =>
      rw [truncate_succ, (evalMap_isFieldMap x hf).map_add, ih, evalMap_monomial hf]
      rfl
  exact (congrArg (evalMap f x) (truncate_eq hn).symm).trans (hsum n)

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Statement:** The value of a polynomial belongs to the span of powers
with indices below any bound on its coefficient support.
**Proof idea:** Expand evaluation as a finite sum and use the closure
of the span under scalars and addition.
**Formalization:** The generators are the actual finite list of powers at the evaluation argument. -/
theorem evalMap_inFieldSpan (hf : FieldMap f) (x : L) {p : FieldPolynomial K}
    {n : Nat} (hn : p.size ≤ n) :
    inFieldSpan f (List.ofFn (fun i : Fin n => x ^ (i : Nat))) (evalMap f x p) := by
  let g := List.ofFn (fun i : Fin n => x ^ (i : Nat))
  let a (i : Nat) := f (p.coeff i) * x ^ i
  have hs (m : Nat) (hm : m ≤ n) : inFieldSpan f g (fieldSum m a) := by
    induction m with
    | zero => exact inFieldSpan.zero hf g
    | succ m ih =>
      apply inFieldSpan.add hf (ih (by omega))
      exact inFieldSpan.scale hf (p.coeff m) (inFieldSpan.of_mem hf
        (List.mem_ofFn.mpr ⟨⟨m, by omega⟩, rfl⟩))
  rw [evalMap_eq_fieldSum_of_size_le hf x p n hn]
  exact hs n (Nat.le_refl n)

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Statement:** If a nonzero polynomial vanishes at a point, all
polynomial values at that point belong to the span of powers below
its degree.
**Proof idea:** Division expresses each value as a remainder of smaller
degree because the divisor evaluates to zero.
**Formalization:** The polynomial evaluated in the conclusion is arbitrary. -/
theorem evalMap_inFieldSpan_of_root (hf : FieldMap f) (x : L)
    {p : FieldPolynomial K} (hp : p ≠ 0) (hz : evalMap f x p = 0) (q : FieldPolynomial K) :
    inFieldSpan f (List.ofFn (fun i : Fin (p.size - 1) => x ^ (i : Nat))) (evalMap f x q) := by
  obtain ⟨d, r, hq, hr⟩ := divRem q p hp
  have hm := evalMap_isFieldMap x hf
  rw [hq, hm.map_add, hm.map_mul, hz, Semiring.zero_mul, AddCommMonoid.zero_add]
  exact evalMap_inFieldSpan hf x (by omega)

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Statement:** The powers of a root of a nonzero polynomial belong to
the span of powers below the degree of that polynomial.
**Proof idea:** Apply reduction to a monomial with unit coefficient.
**Formalization:** The asserted span includes all exponents, including zero. -/
theorem powers_inFieldSpan (hf : FieldMap f) (x : L)
    {p : FieldPolynomial K} (hp : p ≠ 0) (hz : evalMap f x p = 0) (k : Nat) :
    inFieldSpan f (List.ofFn (fun i : Fin (p.size - 1) => x ^ (i : Nat))) (x ^ k) := by
  have h := evalMap_inFieldSpan_of_root hf x hp hz (monomial k 1)
  rw [evalMap_monomial hf, hf.map_one, Semiring.one_mul] at h
  exact h

end Jech.Chapter05.FieldPolynomial
