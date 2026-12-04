import Jech.Chapter05.PolynomialGraphBridge
import Jech.Chapter05.PolynomialGraphMultiplication
import Jech.Chapter05.FieldGraphBridge

/-!
# Comparing the two polynomial representations

The normalized set graphs are the inputs of the polynomial constructions.
A separate comparison reads their coefficients as typed polynomials. The
comparison checks that the two presentations agree on arithmetic and on
the length through the leading coefficient.
-/

namespace Jech.Chapter05.FieldGraph

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Lean.Grind

universe u

variable {V : Type u} [SetTheory V]

variable {F p q : V}

local notation "K" => carrier F
local notation "z" => zero F
local notation "Code" => IsPolynomialCode (carrier F) (zero F)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** Read a normalized graph as an eventually zero typed polynomial.
**Rationale:** This lets the independent polynomial representations be compared.
**Formalization:** Off the graph carrier the result defaults to zero. -/
noncomputable def toTypedPolynomial (hF : IsFieldGraph F) (p : V) :
    FieldPolynomial hF.toInternalField.Point := by
  classical
  exact if hp : Code p then
    PolynomialGraph.toFieldPolynomial ⟨p, mem_polynomialGraphSet.mpr hp⟩
  else 0

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** On a valid code the comparison reads the corresponding member
of the normalized coefficient graph carrier.
**Proof:** Reduce the valid branch of the definition.
**Formalization:** The membership proof is in the real set carrier. -/
theorem toTypedPolynomial_eq (hF : IsFieldGraph F) (hp : Code p) :
    toTypedPolynomial hF p =
      PolynomialGraph.toFieldPolynomial (F := hF.toInternalField)
        ⟨p, mem_polynomialGraphSet.mpr hp⟩ := by
  classical
  rw [toTypedPolynomial, dite_eq_left hp]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Comparison reads a graph coefficient at the corresponding
von Neumann index.
**Proof:** Unfold the valid polynomial reading.
**Formalization:** This is a comparison lemma between representations. -/
theorem toTypedPolynomial_coeff (hF : IsFieldGraph F) (hp : Code p) (i : Nat) :
    ((toTypedPolynomial hF p).coeff i).val = polynomialGraphCoefficient z p (vnat i) := by
  rw [toTypedPolynomial_eq hF hp]
  rfl

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Distinct normalized graph polynomials have distinct readings.
**Proof:** Equal readings give equal coefficients at every internal natural index.
**Formalization:** The numeral bridge represents each member of omega. -/
theorem toTypedPolynomial_inj (hF : IsFieldGraph F) (hp : Code p) (hq : Code q)
    (he : toTypedPolynomial hF p = toTypedPolynomial hF q) : p = q := by
  apply polynomialGraph_ext hp hq
  intro i hi
  obtain ⟨n, rfl⟩ := mem_omega_iff.mp hi
  rw [← toTypedPolynomial_coeff hF hp, ← toTypedPolynomial_coeff hF hq, he]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Every typed polynomial is the reading of a normalized graph.
**Proof:** Encode the polynomial by the inverse coefficient construction.
**Formalization:** The resulting witness is an actual internal set. -/
theorem toTypedPolynomial_surjective (hF : IsFieldGraph F)
    (a : FieldPolynomial hF.toInternalField.Point) :
    ∃ p, Code p ∧ toTypedPolynomial hF p = a := by
  let p := PolynomialGraph.ofFieldPolynomial a
  have hp : Code p.val := mem_polynomialGraphSet.mp p.property
  refine ⟨p.val, hp, ?_⟩
  rw [toTypedPolynomial_eq hF hp]
  exact PolynomialGraph.toFieldPolynomial_ofFieldPolynomial a

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The domain of a normalized graph is the numeral for the size of
its reading.
**Proof:** The inverse reading constructs precisely that support graph.
**Formalization:** Size is the count through the leading coefficient,
and both sizes are zero for the zero polynomial. -/
theorem dom_toTypedPolynomial (hF : IsFieldGraph F) (hp : Code p) :
    dom p = vnat (toTypedPolynomial hF p).size := by
  have h : (PolynomialGraph.ofFieldPolynomial (toTypedPolynomial hF p)).val = p := by
    rw [toTypedPolynomial_eq hF hp, PolynomialGraph.ofFieldPolynomial_toFieldPolynomial]
  calc
    dom p = dom (PolynomialGraph.ofFieldPolynomial (toTypedPolynomial hF p)).val := congrArg dom h.symm
    _ = _ := dom_graph _ _

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The empty polynomial graph reads as the typed zero polynomial.
**Proof:** Both readings have zero coefficients at all indices.
**Formalization:** Extensionality compares the two coefficient functions. -/
theorem toTypedPolynomial_zero (hF : IsFieldGraph F) : toTypedPolynomial hF empty = 0 := by
  apply FieldPolynomial.ext
  intro i
  apply Subtype.ext
  rw [toTypedPolynomial_coeff hF (polynomialGraphZero_isPolynomialCode K z),
    polynomialGraphCoefficient_zero, FieldPolynomial.coeff_zero, hF.toInternalField_zero]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The constant graph reads as the typed constant polynomial.
**Proof:** Both have the specified coefficient at index zero and zero elsewhere.
**Formalization:** The coefficient value passes through the typed field's
carrier subtype. -/
theorem toTypedPolynomial_constant (hF : IsFieldGraph F) (a : hF.toInternalField.Point) :
    toTypedPolynomial hF (polynomialGraphConstant K z a.val) = FieldPolynomial.C a := by
  classical
  have ha : a.val ∈ˢ K := a.property
  apply FieldPolynomial.ext
  intro i
  apply Subtype.ext
  rw [toTypedPolynomial_coeff hF (polynomialGraphConstant_isPolynomialCode ha),
    polynomialGraphCoefficient_constant ha]
  cases i with
  | zero =>
    rw [FieldPolynomial.coeff_C_zero]
    exact ite_eq_left rfl
  | succ i =>
    rw [FieldPolynomial.coeff_C_succ, hF.toInternalField_zero]
    exact ite_eq_right (vsucc_ne_empty (vnat i))

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The unit graph reads as the typed unit polynomial.
**Proof:** It is constant with the multiplicative unit as coefficient.
**Formalization:** The field bridge identifies the unit of the subtype
with the specified field-code unit. -/
theorem toTypedPolynomial_one (hF : IsFieldGraph F) :
    toTypedPolynomial hF (polynomialOne F) = 1 := by
  rw [polynomialOne, ← hF.toInternalField_one, toTypedPolynomial_constant,
    FieldPolynomial.C_one]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Reading polynomial graphs carries their sum to the typed sum.
**Proof:** The graph addition and typed addition agree on each coefficient.
**Formalization:** Only values in the actual coefficient carrier are compared. -/
theorem toTypedPolynomial_add (hF : IsFieldGraph F) (hp : Code p) (hq : Code q) :
    toTypedPolynomial hF (polynomialAdd F p q) = toTypedPolynomial hF p + toTypedPolynomial hF q := by
  apply FieldPolynomial.ext
  intro i
  apply Subtype.ext
  rw [toTypedPolynomial_coeff hF (polynomialAdd_isPolynomialCode hF hp hq), FieldPolynomial.coeff_add,
    hF.toInternalField_add, toTypedPolynomial_coeff hF hp, toTypedPolynomial_coeff hF hq,
    coefficient_polynomialAdd hF hp hq]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Reading polynomial graphs carries the negative to the typed negative.
**Proof:** Negation agrees at each padded coefficient.
**Formalization:** Extensionality follows after comparing field carrier members. -/
theorem toTypedPolynomial_neg (hF : IsFieldGraph F) (hp : Code p) :
    toTypedPolynomial hF (polynomialNeg F p) = -toTypedPolynomial hF p := by
  apply FieldPolynomial.ext
  intro i
  apply Subtype.ext
  rw [toTypedPolynomial_coeff hF (polynomialNeg_isPolynomialCode hF hp), FieldPolynomial.coeff_neg,
    hF.toInternalField_neg, toTypedPolynomial_coeff hF hp, coefficient_polynomialNeg hF hp]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Shifting a polynomial graph reads as typed multiplication by the variable.
**Proof:** Apply the existing comparison of the two coefficient shifts.
**Formalization:** Both operands are normalized graph representatives. -/
theorem toTypedPolynomial_shift (hF : IsFieldGraph F) (hp : Code p) :
    toTypedPolynomial hF (polynomialGraphMulVariable K z p) =
      FieldPolynomial.X * toTypedPolynomial hF p := by
  rw [toTypedPolynomial_eq hF (polynomialGraphMulVariable_isPolynomialCode hF.zero_mem hp),
    toTypedPolynomial_eq hF hp]
  exact PolynomialGraph.toFieldPolynomial_mulVariable
    (F := hF.toInternalField) ⟨p, mem_polynomialGraphSet.mpr hp⟩

private theorem toTypedPolynomial_mul_constant (hF : IsFieldGraph F) (hp : Code p)
    (a : hF.toInternalField.Point) :
    toTypedPolynomial hF (polynomialMul F p (polynomialGraphConstant K z a.val)) =
      toTypedPolynomial hF p * FieldPolynomial.C a := by
  have ha : a.val ∈ˢ K := a.property
  have hc : Code (polynomialGraphConstant K z a.val) := polynomialGraphConstant_isPolynomialCode ha
  apply FieldPolynomial.ext
  intro i
  apply Subtype.ext
  rw [toTypedPolynomial_coeff hF (polynomialMul_isPolynomialCode hF hp hc),
    coefficient_polynomialMul_constant_right hF hp ha (vnat_mem_omega i)]
  rw [CommRing.mul_comm (toTypedPolynomial hF p) _, FieldPolynomial.coeff_C_mul,
    hF.toInternalField_mul, toTypedPolynomial_coeff hF hp]
  exact hF.mul_comm (polynomialGraphCoefficient_mem hF.zero_mem hp _) ha

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Reading normalized graph polynomial products gives the
typed polynomial product.
**Proof:** Constants scale coefficients in both representations. Induct
on the right graph, using the two distributive and shift formulas.
**Formalization:** The induction uses the normalized internal graph domain
and transports only the resulting equality across the bridge. -/
theorem toTypedPolynomial_mul (hF : IsFieldGraph F) (hp : Code p) (hq : Code q) :
    toTypedPolynomial hF (polynomialMul F p q) = toTypedPolynomial hF p * toTypedPolynomial hF q := by
  apply polynomial_induction hF
    (fun q => toTypedPolynomial hF (polynomialMul F p q) =
      toTypedPolynomial hF p * toTypedPolynomial hF q) _ _ hq
  · rw [polynomialMul_zero_right hF hp, toTypedPolynomial_zero hF, Semiring.mul_zero]
  · intro a t ha ht ih
    let c := polynomialGraphConstant K z a
    let tX := polynomialGraphMulVariable K z t
    let pt := polynomialMul F p t
    let ptX := polynomialGraphMulVariable K z pt
    have hc : Code c := polynomialGraphConstant_isPolynomialCode ha
    have htX : Code tX := polynomialGraphMulVariable_isPolynomialCode hF.zero_mem ht
    have hpt : Code pt := polynomialMul_isPolynomialCode hF hp ht
    have hptX : Code ptX := polynomialGraphMulVariable_isPolynomialCode hF.zero_mem hpt
    have hpc := polynomialMul_isPolynomialCode hF hp hc
    change toTypedPolynomial hF (polynomialMul F p (polynomialAdd F c tX)) = _
    rw [polynomialMul_add_right hF hp hc htX]
    have hs : polynomialMul F p tX = ptX := polynomialMul_shift_right hF hp ht
    rw [hs, toTypedPolynomial_add hF hpc hptX,
      toTypedPolynomial_mul_constant hF hp (⟨a, ha⟩ : hF.toInternalField.Point),
      toTypedPolynomial_shift hF hpt]
    change toTypedPolynomial hF pt = _ at ih
    change _ = toTypedPolynomial hF p * toTypedPolynomial hF (polynomialAdd F c tX)
    rw [ih, toTypedPolynomial_add hF hc htX,
      toTypedPolynomial_constant hF (⟨a, ha⟩ : hF.toInternalField.Point), toTypedPolynomial_shift hF ht]
    grind

end Jech.Chapter05.FieldGraph
