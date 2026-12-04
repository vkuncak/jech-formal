import Jech.Chapter04.Integers
import Jech.Chapter05.FieldPolynomials
import Jech.Chapter05.InternalFields
import Jech.Chapter05.PolynomialGraphShift

/-!
# Comparing the two polynomial representations

A normalized coefficient graph and an eventually zero sequence encode
the same polynomial. To read a graph as a sequence, translate each
index into its von Neumann ordinal and use zero past the end of the
graph. In the other direction, use the polynomial's support length as
the domain of the graph. The last coefficient is nonzero whenever that
length is positive.

These maps are inverse. The translation of indices belongs at this
boundary, so theorems about coefficient graphs can work directly with
members of $\omega$.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04
open Lean.Grind

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, polynomial carriers for root adjunction, p. 50.
**Definition:** A polynomial graph over an internal field is a member of
the set of normalized coefficient graphs on its carrier.
**Rationale:** This lets the comparison maps take the internal carrier as input.
**Formalization:** The underlying value of each graph is a set. -/
abbrev PolynomialGraph (F : InternalField V) :=
  {p : V // p ∈ˢ polynomialGraphSet F.carrier (0 : F.Point).val}

namespace PolynomialGraph

variable {F : InternalField V}

/-- **Source:** Jech, Chapter 5, polynomial representation for root adjunction, p. 50.
**Definition:** Read a normalized graph as a finite-support coefficient function.
**Rationale:** Its graph length is a bound on its support.
**Formalization:** The numeral map sends the typed index to a member of omega. -/
noncomputable def toFieldPolynomial (p : PolynomialGraph F) : FieldPolynomial F.Point where
  coeff i := ⟨polynomialGraphCoefficient (0 : F.Point).val p.val (vnat i),
    polynomialGraphCoefficient_mem (0 : F.Point).property (mem_polynomialGraphSet.mp p.property) _⟩
  bounded := by
    classical
    have hp := mem_polynomialGraphSet.mp p.property
    obtain ⟨n, hn⟩ := mem_omega_iff.mp hp.domain.1
    refine ⟨n, fun i hi => Subtype.ext ?_⟩
    change polynomialGraphCoefficient (0 : F.Point).val p.val (vnat i) = (0 : F.Point).val
    have hout : ¬ (vnat i : V) ∈ˢ dom p.val := by
      rw [hn, finiteOrdinal_mem_iff]
      exact Nat.not_lt.mpr hi
    simp only [polynomialGraphCoefficient, ite_eq_right hout]

private theorem toFieldPolynomial_injective :
    Function.Injective (toFieldPolynomial (F := F)) := by
  intro p q he
  apply Subtype.ext
  apply polynomialGraph_ext (mem_polynomialGraphSet.mp p.property)
    (mem_polynomialGraphSet.mp q.property)
  intro i hi
  obtain ⟨n, rfl⟩ := mem_omega_iff.mp hi
  exact congrArg (fun r : FieldPolynomial F.Point => (r.coeff n).val) he

private noncomputable def supportGraph (p : FieldPolynomial F.Point) : V :=
  graph (vnat p.size) (fun i => (p.coeff (naturalValue i)).val)

private theorem supportGraph_isPolynomialCode (p : FieldPolynomial F.Point) :
    IsPolynomialCode F.carrier (0 : F.Point).val (supportGraph p) := by
  refine ⟨mem_finiteSequences.mpr ⟨vnat p.size, vnat_mem_omega _,
    graph_isFunctionFrom (fun i _ => (p.coeff (naturalValue i)).property)⟩, ?_⟩
  intro m hm he
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hm
  have hdom : dom (supportGraph p) = vnat p.size := dom_graph _ _
  have hsize : p.size = k + 1 := vnat_inj (hdom.symm.trans he)
  have hindex : (vnat k : V) ∈ˢ vnat p.size := finiteOrdinal_mem_iff.mpr (by omega)
  have hvalue : value (supportGraph p) (vnat k) = (p.coeff k).val := by
    rw [supportGraph, value_graph_on _ _ hindex, naturalValue_vnat]
  have hnonzero : p ≠ 0 := by
    intro h
    have h0 := FieldPolynomial.size_eq_zero_iff.mpr h
    omega
  have htop := FieldPolynomial.top_ne_zero hnonzero
  rw [show p.size - 1 = k by omega] at htop
  intro hz
  exact htop (Subtype.ext (hvalue.symm.trans hz))

/-- **Source:** Jech, Chapter 5, polynomial representation for root adjunction, p. 50.
**Definition:** Encode a polynomial as the graph of its coefficients on its support length.
**Rationale:** The support length trims precisely the trailing zeroes.
**Formalization:** Replacement forms the graph on that finite ordinal, and
the leading coefficient law guarantees normalization. -/
noncomputable def ofFieldPolynomial (p : FieldPolynomial F.Point) : PolynomialGraph F :=
  ⟨supportGraph p, mem_polynomialGraphSet.mpr (supportGraph_isPolynomialCode p)⟩

/-- **Source:** Jech, Chapter 5, polynomial representation for root adjunction, p. 50.
**Statement:** Reading a polynomial's graph returns the original polynomial.
**Proof:** Within the support length, the graph evaluates to the original
coefficient. Both coefficients are zero beyond it.
**Formalization:** Polynomial equality is by equality of the coefficient functions. -/
theorem toFieldPolynomial_ofFieldPolynomial (p : FieldPolynomial F.Point) :
    (ofFieldPolynomial p).toFieldPolynomial = p := by
  classical
  apply FieldPolynomial.ext
  intro i
  apply Subtype.ext
  change polynomialGraphCoefficient (0 : F.Point).val (supportGraph p) (vnat i) = (p.coeff i).val
  have hdom : dom (supportGraph p) = vnat p.size := dom_graph _ _
  by_cases h : i < p.size
  · have hmem : (vnat i : V) ∈ˢ vnat p.size := finiteOrdinal_mem_iff.mpr h
    have hd : (vnat i : V) ∈ˢ dom (supportGraph p) := hdom.symm ▸ hmem
    rw [polynomialGraphCoefficient, ite_eq_left hd, supportGraph,
      value_graph_on _ _ hmem, naturalValue_vnat]
  · have hout : ¬ (vnat i : V) ∈ˢ dom (supportGraph p) := by
      rw [hdom, finiteOrdinal_mem_iff]
      exact h
    rw [polynomialGraphCoefficient, ite_eq_right hout,
      FieldPolynomial.coeff_eq_zero_of_size_le (Nat.le_of_not_lt h)]

/-- **Source:** Jech, Chapter 5, polynomial representation for root adjunction, p. 50.
**Statement:** Encoding the polynomial read from a normalized graph returns the original graph.
**Proof:** The other round trip gives equality of the readings, and
injectivity follows from normalized graph extensionality.
**Formalization:** This is equality of the original set codes with their membership evidence. -/
theorem ofFieldPolynomial_toFieldPolynomial (p : PolynomialGraph F) :
    ofFieldPolynomial p.toFieldPolynomial = p :=
  toFieldPolynomial_injective (toFieldPolynomial_ofFieldPolynomial p.toFieldPolynomial)

/-- **Source:** Jech, Chapter 5, polynomial representation for root adjunction, p. 50.
**Statement:** Normalized coefficient graphs and the polynomial type correspond bijectively.
**Proof:** Use graph extensionality for injectivity and the explicit encoder for surjectivity.
**Formalization:** Both representations are available through the two inverse maps. -/
theorem toFieldPolynomial_bijective :
    Function.Injective (toFieldPolynomial (F := F)) ∧
      Function.Surjective (toFieldPolynomial (F := F)) :=
  ⟨toFieldPolynomial_injective, fun p => ⟨ofFieldPolynomial p, toFieldPolynomial_ofFieldPolynomial p⟩⟩

/-- **Source:** Jech, Chapter 5, polynomial arithmetic for root adjunction, p. 50.
**Definition:** Multiply a normalized polynomial graph by the variable.
**Rationale:** Shift the coefficient graph forward by one successor.
**Formalization:** The closure law supplies membership in the normalized graph carrier. -/
noncomputable def mulVariable (p : PolynomialGraph F) : PolynomialGraph F :=
  ⟨polynomialGraphMulVariable F.carrier (0 : F.Point).val p.val,
    mem_polynomialGraphSet.mpr (polynomialGraphMulVariable_isPolynomialCode
      (0 : F.Point).property (mem_polynomialGraphSet.mp p.property))⟩

/-- **Source:** Jech, Chapter 5, polynomial arithmetic for root adjunction, p. 50.
**Statement:** Reading a shifted graph agrees with multiplication by the variable
in the current polynomial type.
**Proof:** Compare the coefficient at zero and at each successor using the two
shift laws in the two representations.
**Formalization:** The numeral map identifies the typed successor with the
von Neumann successor at the bridge. -/
theorem toFieldPolynomial_mulVariable (p : PolynomialGraph F) :
    p.mulVariable.toFieldPolynomial = FieldPolynomial.X * p.toFieldPolynomial := by
  have hp := mem_polynomialGraphSet.mp p.property
  apply FieldPolynomial.ext
  intro i
  cases i with
  | zero =>
    rw [FieldPolynomial.coeff_X_mul_zero]
    exact Subtype.ext (polynomialGraphMulVariable_coefficient_zero (0 : F.Point).property hp)
  | succ i =>
    rw [FieldPolynomial.coeff_X_mul_succ]
    exact Subtype.ext (polynomialGraphMulVariable_coefficient_succ
      (0 : F.Point).property hp (vnat_mem_omega i))

end PolynomialGraph
end Jech.Chapter05
