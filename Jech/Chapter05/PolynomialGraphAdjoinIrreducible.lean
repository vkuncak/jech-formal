import Jech.Chapter05.PolynomialGraphBezout
import Jech.Chapter05.PolynomialGraphRingConditions

/-!
# Adjoining a root of an irreducible graph polynomial

A positive-degree modulus cannot divide one, and the Bézout identity
provides an inverse for each nonzero residue of an irreducible
modulus. Thus the normalized coefficient graph of an irreducible
polynomial suffices to construct the extension field.
-/

namespace Jech.Chapter05.FieldGraph

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, adjoining a root in the algebraic-closure
application, p. 50. **Statement:** An irreducible polynomial code meets
all the conditions for the principal quotient field.
**Proof:** Use the checked operation graphs, positive degree, and the
Bézout identity. **Formalization:** The modulus and quotient witnesses
refer to the same normalized graph polynomial carrier. -/
theorem PolynomialAdjoinData.of_irreducible {F p : V} (hF : IsFieldGraph F)
    (hp : IsIrreduciblePolynomialCode F p) : PolynomialAdjoinData F p := by
  have hpm := mem_polynomialGraphSet.mpr hp.1
  refine ⟨polynomialRingConditions hF, hpm, ?_, ?_⟩
  · rintro ⟨r, hr, he⟩
    rw [polynomialMulGraph_value hpm hr] at he
    exact polynomialOne_not_multiple hF hp.1 hp.2.1 ⟨r, mem_polynomialGraphSet.mp hr, he⟩
  · intro a ha hnot
    have hnot' : ¬ ∃ q, IsPolynomialCode (carrier F) (zero F) q ∧
        a = polynomialMul F p q := by
      rintro ⟨q, hq, he⟩
      have hqm := mem_polynomialGraphSet.mpr hq
      exact hnot ⟨q, hqm, he.trans (polynomialMulGraph_value hpm hqm).symm⟩
    obtain ⟨s, hs, t, ht, he⟩ := polynomialBezout_of_irreducible hF hp
      (mem_polynomialGraphSet.mp ha) hnot'
    have hsm := mem_polynomialGraphSet.mpr hs
    have htm := mem_polynomialGraphSet.mpr ht
    refine ⟨s, hsm, t, htm, ?_⟩
    change value (polynomialAddGraph F)
      (kpair (value (polynomialMulGraph F) (kpair a s))
        (value (polynomialMulGraph F) (kpair p t))) = polynomialOne F
    rw [polynomialMulGraph_value ha hsm, polynomialMulGraph_value hpm htm,
      polynomialAddGraph_value (mem_polynomialGraphSet.mpr (polynomialMul_isPolynomialCode hF
        (mem_polynomialGraphSet.mp ha) hs)) (mem_polynomialGraphSet.mpr
        (polynomialMul_isPolynomialCode hF hp.1 ht))]
    exact he

end Jech.Chapter05.FieldGraph
