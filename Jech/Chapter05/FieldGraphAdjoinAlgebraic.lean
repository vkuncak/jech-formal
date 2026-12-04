import Jech.Chapter05.FieldGraphAdjoinSpan
import Jech.Chapter05.FieldGraphLinearDependence

/-!
# The simple extension is algebraic

The span obtained by polynomial division contains every power of every
point of the quotient. Internal finite linear dependence therefore gives
each such point a nonzero annihilating coefficient graph over the base.
-/

namespace Jech.Chapter05.FieldGraph

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, p. 50, algebraicity after adjoining one root.
**Statement:** The internal single-root quotient by a nonzero polynomial is algebraic over its coefficient field.
**Proof:** All powers of a quotient element belong to the one finite span of powers of the distinguished root.
Finite linear dependence supplies a nonzero polynomial equation.
**Formalization:** The extension, the embedding, and the annihilating coefficient graph are internal. -/
theorem adjoinRoot_isAlgebraic {F p : V} (hAC : AxiomOfChoice V) (hF : IsFieldGraph F)
    (h : PolynomialAdjoinData F p) (hpne : p ≠ empty) :
    IsFieldGraphAlgebraic F (adjoinRoot F p) (adjoinRootBase F p) := by
  intro x hx
  have hQ := adjoinRoot_isFieldGraph h
  have hE := adjoinRootBase_isEmbedding hF h
  have hR : adjoinedRoot F p ∈ˢ carrier (adjoinRoot F p) := adjoinedRoot_mem hF
  have hn := ((mem_polynomialGraphSet.mp h.modulus_mem).degree_spec hpne).1
  have hs := fieldGraphPowerSequence_isFunctionFrom hQ hR hn
  exact IsFieldGraphAlgebraicElement.of_powers_in_span hAC hF hQ hE hx (hs.2.1.symm ▸ hn)
    (hs.2.1.symm ▸ hs) (fun i hi => adjoinRoot_in_span hF h hpne (fieldGraphPower_mem hQ hx hi))

end Jech.Chapter05.FieldGraph
