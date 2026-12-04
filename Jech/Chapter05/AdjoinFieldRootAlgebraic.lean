import Jech.Chapter05.AdjoinFieldRoot
import Jech.Chapter05.AlgebraicSpanDependence
import Jech.Chapter05.PolynomialFieldSpans

/-!
# Algebraicity of the single-root extension

Polynomial division reduces every residue to a linear combination of the
powers of the root of exponent less than the degree of the modulus.
The same finite list spans all powers of every element of the extension,
so those powers satisfy a nontrivial linear relation over the base field.
-/

namespace Jech.Chapter05.FieldPolynomial.AdjoinRoot

open Lean.Grind

universe u

variable {K : Type u} [Field K] {p : FieldPolynomial K} (hp : Irreducible p)

/-- **Source:** Jech, Chapter 5, single-root extension, p. 50.
**Definition:** The base-field embedding of the quotient extension.
**Rationale:** Its function sends each scalar to its constant residue class.
**Formalization:** The embedding retains the checked zero, one, addition, and multiplication equations. -/
noncomputable def ofEmbedding : FieldEmbedding K (AdjoinRoot hp) :=
  FieldEmbedding.ofFieldMap (of_isFieldMap hp)

/-- **Source:** Jech, Chapter 5, single-root extension, p. 50.
**Statement:** The finite powers below the degree of the modulus span
the entire quotient field over its coefficient field.
**Proof idea:** Choose a polynomial representative and reduce it modulo
the defining polynomial, which vanishes at the distinguished root.
**Formalization:** The bound is the degree of the defining polynomial. -/
theorem in_power_span (z : AdjoinRoot hp) :
    inFieldSpan (of hp) (List.ofFn (fun i : Fin (p.size - 1) => root hp ^ (i : Nat))) z := by
  have hp0 : p ≠ 0 := by
    intro heq
    have hz := size_eq_zero_iff.mpr heq
    have hn := hp.1
    omega
  obtain ⟨q, rfl⟩ := mk_surjective hp z
  rw [← evalMap_of_root]
  exact evalMap_inFieldSpan_of_root (of_isFieldMap hp) (root hp) hp0 (root_equation hp) q

/-- **Source:** Jech, Chapter 5, single-root extension, p. 50.
**Statement:** Adjoining a root by the irreducible polynomial quotient gives an algebraic extension.
**Proof idea:** The fixed finite spanning family contains all powers of every element,
and a finite-span dependence gives a nonzero polynomial annihilator.
**Formalization:** The polynomial witness is nonzero over the original coefficient field. -/
theorem isAlgebraic : IsAlgebraic (ofEmbedding hp) := by
  intro z
  exact IsAlgebraicElement.of_powers_inFieldSpan (ofEmbedding hp) z
    (List.ofFn (fun i : Fin (p.size - 1) => root hp ^ (i : Nat)))
    (fun i => in_power_span hp (z ^ i))

end Jech.Chapter05.FieldPolynomial.AdjoinRoot
