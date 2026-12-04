import Jech.Chapter04.RealOrdinalOrderedField
import Jech.Chapter05.GraphHahnBanachNorms

/-!
# Hahn–Banach over the ordinal real field

The scalar field here is the ordered code of Dedekind cuts of ordinal
rationals. The cut order is complete, so the graph Hahn–Banach theorem
gives a dominated extension over this specific real field.
-/

namespace Jech.Chapter05.VectorSpaceGraph

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, the named Hahn–Banach Extension Theorem, p. 50.
**Statement:** Every dominated real linear functional on a subspace of a coded
vector space over the ordinal real field extends to the full space.
**Proof:** Apply the ordered-field graph theorem with the native real code's laws and completeness.
**Formalization:** The extension is an actual scalar-valued graph preserving the prescribed bound.
**Axiom note:** The explicit Choice premise enters through Zorn's lemma. -/
theorem hahnBanach_realOrdinal {S W f p : V} (hAC : AxiomOfChoice V) (hS : IsVectorSpaceGraph S)
    (hcode : scalarField S = pairFirst realOrdinalOrderedFieldGraph)
    (hf : IsGraphLinearFunctional S W f)
    (hp : IsGraphSublinear S (OrderedFieldGraph.lt realOrdinalOrderedFieldGraph) p)
    (hdom : GraphFunctionalDominated (OrderedFieldGraph.lt realOrdinalOrderedFieldGraph) f p W) :
    ∃ g, IsGraphLinearFunctional S (carrier S) g ∧ f ⊆ˢ g ∧
      GraphFunctionalDominated (OrderedFieldGraph.lt realOrdinalOrderedFieldGraph) g p (carrier S) :=
  hahnBanach_orderedFieldGraph hAC hS realOrdinalOrderedFieldGraph_valid hcode
    realOrdinalOrderedFieldGraph_complete hf hp hdom

/-- **Source:** Jech, Chapter 5, norm-preserving real Hahn–Banach, p. 50.
**Statement:** A bounded linear functional over the coded ordinal real field extends with the same operator norm.
**Proof:** Use the norm-preserving extension theorem with the established completeness of the real order graph.
**Formalization:** The extending graph and its shared norm are actual internal sets.
**Axiom note:** Choice is used by the extending-graph theorem. -/
theorem hahnBanach_realOrdinal_normPreserving {S W f N : V} (hAC : AxiomOfChoice V)
    (hS : IsVectorSpaceGraph S) (hcode : scalarField S = pairFirst realOrdinalOrderedFieldGraph)
    (hf : IsGraphLinearFunctional S W f)
    (hN : IsGraphNorm S (OrderedFieldGraph.lt realOrdinalOrderedFieldGraph) N)
    (hbounded : ∃ D, D ∈ˢ FieldGraph.carrier (scalarField S) ∧
      OrderLE (OrderedFieldGraph.lt realOrdinalOrderedFieldGraph) (FieldGraph.zero (scalarField S)) D ∧
      GraphFunctionalNormBound S (OrderedFieldGraph.lt realOrdinalOrderedFieldGraph) f N W D) :
    ∃ g C, IsGraphLinearFunctional S (carrier S) g ∧ f ⊆ˢ g ∧
      IsGraphFunctionalNorm S (OrderedFieldGraph.lt realOrdinalOrderedFieldGraph) f N W C ∧
      IsGraphFunctionalNorm S (OrderedFieldGraph.lt realOrdinalOrderedFieldGraph) g N (carrier S) C := by
  apply hahnBanach_normPreserving hAC hS _ _ hf hN hbounded
  · rw [hcode]
    exact realOrdinalOrderedFieldGraph_valid.toIsOrderedFieldOn
  · rw [hcode]
    exact realOrdinalOrderedFieldGraph_complete

end Jech.Chapter05.VectorSpaceGraph
