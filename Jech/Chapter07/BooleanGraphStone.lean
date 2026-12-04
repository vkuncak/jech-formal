import Jech.Chapter07.BooleanGraphBounded
import Jech.Chapter07.BooleanGraphHomomorphisms
import Jech.Chapter07.StoneRepresentation

/-!
# Stone representation of a Boolean code

The representing family consists of the subsets of the actual
ultrafilter space determined by members of the original algebra.
Union, intersection and relative complement have bounded operation
graphs on this family. The representation map is itself a bounded
graph, and ultrafilter separation gives its injectivity.
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

namespace BooleanGraph

variable {B : V}

/-- **Source:** Jech, Chapter 7, Stone representation Theorem 7.11, p. 81.
**Definition:** The bounded graph code of the field of represented sets.
**Rationale:** The original Boolean operations become union, intersection
and relative complement on the ultrafilter space.
**Formalization:** The carrier is the existing set of represented subsets,
and all three operation graphs are bounded by that carrier. -/
noncomputable def stoneRepresentation (hB : IsBooleanGraph B) : V :=
  ofBoundedOperations (stoneAlgebra hB.toIsBooleanAlgebraOn)
    empty (booleanUltrafilterSet hB.toIsBooleanAlgebraOn) binUnion inter
    (diff (booleanUltrafilterSet hB.toIsBooleanAlgebraOn))

/-- **Source:** Jech, Chapter 7, Stone representation Theorem 7.11, p. 81.
**Statement:** The Stone code has the family of represented subsets as its carrier.
**Proof:** Read the first coordinate of the bounded encoding.
**Formalization:** The family and the ultrafilter space are sets of the same universe. -/
@[simp] theorem carrier_stoneRepresentation (hB : IsBooleanGraph B) :
    carrier (stoneRepresentation hB) = stoneAlgebra hB.toIsBooleanAlgebraOn := by
  simp [stoneRepresentation, ofBoundedOperations]

/-- **Source:** Jech, Chapter 7, Stone representation Theorem 7.11, p. 81.
**Statement:** The Stone code is the encoding of the previous representing field of sets.
**Proof:** The ordinary set-algebra operations are closed in the representing field.
**Formalization:** Equality compares the full tuple of the carrier and operation graphs.
**Axiom note:** Uses the explicit Choice hypothesis for nontriviality of the Stone space. -/
theorem stoneRepresentation_eq_ofSetAlgebra (hAC : AxiomOfChoice V) (hB : IsBooleanGraph B) :
    stoneRepresentation hB =
      ofSetAlgebra (stoneAlgebra hB.toIsBooleanAlgebraOn) (booleanUltrafilterSet hB.toIsBooleanAlgebraOn) :=
  ofBoundedOperations_eq (setAlgebra_isBoolean (stoneAlgebra_isSetAlgebra hB.toIsBooleanAlgebraOn)
    (booleanUltrafilterSet_ne_empty hAC hB.toIsBooleanAlgebraOn))

/-- **Source:** Jech, Chapter 7, Stone representation Theorem 7.11, p. 81.
**Statement:** The bounded Stone code is a valid Boolean algebra code.
**Proof:** Apply the Boolean laws of an algebra of subsets of a nonempty set.
**Formalization:** The exact operation graphs form the target code.
**Axiom note:** Nonemptiness follows from Boolean ultrafilter existence under Choice. -/
theorem isBooleanGraph_stoneRepresentation (hAC : AxiomOfChoice V) (hB : IsBooleanGraph B) :
    IsBooleanGraph (stoneRepresentation hB) :=
  isBooleanGraph_ofBoundedOperations
    (setAlgebra_isBoolean (stoneAlgebra_isSetAlgebra hB.toIsBooleanAlgebraOn)
      (booleanUltrafilterSet_ne_empty hAC hB.toIsBooleanAlgebraOn))

/-- **Source:** Jech, Chapter 7, Stone map in Theorem 7.11, p. 81.
**Definition:** The bounded graph taking each element to its representing subset.
**Rationale:** All represented sets belong to the Stone code's carrier.
**Formalization:** The graph is separated from the product of source and target carriers. -/
noncomputable def stoneRepresentationMap (hB : IsBooleanGraph B) : V :=
  boundedGraph (carrier B) (carrier (stoneRepresentation hB)) (stoneSet hB.toIsBooleanAlgebraOn)

/-- **Source:** Jech, Chapter 7, Stone map in Theorem 7.11, p. 81.
**Statement:** The bounded Stone map is exactly the established representation graph.
**Proof:** Each value belongs to the image family and gives the same graph pair.
**Formalization:** This equality compares the internal functions. -/
theorem stoneRepresentationMap_eq (hB : IsBooleanGraph B) :
    stoneRepresentationMap hB = stoneMap hB.toIsBooleanAlgebraOn := by
  unfold stoneRepresentationMap stoneMap
  apply boundedGraph_eq_graph
  intro x hx
  rw [carrier_stoneRepresentation]
  exact mem_image.mpr ⟨x, hx, rfl⟩

/-- **Source:** Jech, Chapter 7, Stone representation Theorem 7.11, p. 81.
**Statement:** The bounded Stone map is a Boolean graph isomorphism onto the representing code.
**Proof:** The comparison identifies the bounded map with the bijective Stone map,
and operation agreement carries the homomorphism to the bounded operation graphs.
**Formalization:** The source, target and map are all actual internal graph data.
**Axiom note:** Uses the explicit Choice hypothesis for separation by ultrafilters. -/
theorem stoneRepresentation_isomorphism (hAC : AxiomOfChoice V) (hB : IsBooleanGraph B) :
    IsBooleanGraphIsomorphism B (stoneRepresentation hB) (stoneRepresentationMap hB) := by
  let hA := hB.toIsBooleanAlgebraOn
  let hStone := setAlgebra_isBoolean (stoneAlgebra_isSetAlgebra hA) (booleanUltrafilterSet_ne_empty hAC hA)
  have hi := stone_representation hAC hA
  have hh := (isBooleanGraphHomomorphism_ofOperations_iff hA hStone).mpr hi.1
  rw [hB.ofOperations_eq] at hh
  rw [stoneRepresentationMap_eq]
  refine ⟨⟨?_, hi.2.2.1⟩, ?_⟩
  · rw [stoneRepresentation_eq_ofSetAlgebra hAC hB]
    exact hh
  · rw [carrier_stoneRepresentation]
    exact hi.2.2.2

end BooleanGraph
end Jech.Chapter07
