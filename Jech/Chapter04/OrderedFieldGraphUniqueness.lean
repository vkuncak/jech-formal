import Jech.Chapter04.OrderedFieldGraphNativeUniqueness
import Jech.Chapter04.OrderedNumberFieldGraphs
import Jech.Chapter04.OrderedFieldUniqueness

/-!
# Complete ordered field uniqueness for graph codes

The uniqueness statement reads the fields' operations and orders from
internal sets. Its comparison with the carrier-operation formulation
uses the same isomorphism graph in both directions.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
open OrderedFieldGraph

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, uniqueness of complete ordered fields, p. 37.
**Statement:** A graph is an isomorphism from the coded reals exactly when it is an
isomorphism in the carrier-operation presentation of the reals.
**Proof:** Pair membership and graph evaluation read precisely the established real
order and operations. Rewrite the isomorphism conditions on the source carrier.
**Formalization:** Reading the target code gives the same target operations in both predicates. -/
theorem realOrderedFieldGraph_isomorphism_iff {F g : V} (hF : IsOrderedFieldGraph F) :
    IsOrderedFieldGraphIsomorphism realOrderedFieldGraph F g ↔
      IsOrderedFieldIsomorphism real_orderedField hF.toIsOrderedFieldOn g := by
  have hR := realOrderedFieldGraph_coordinates (V := V)
  constructor
  · intro h
    refine ⟨⟨⟨?_, h.order.1.2, h.ran_eq⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hR.1 ▸ h.order.1.1
    · intro x hx y hy
      exact ((realOrderedFieldGraph_operations hx hy).2.2.2.2).symm.trans
        (h.order.2 x (hR.1.symm ▸ hx) y (hR.1.symm ▸ hy))
    · exact hR.2.1 ▸ h.map_zero
    · exact hR.2.2 ▸ h.map_one
    · intro x hx y hy
      change value g (realAdd x y) = _
      rw [← (realOrderedFieldGraph_operations hx hy).1]
      exact h.map_add (hR.1.symm ▸ hx) (hR.1.symm ▸ hy)
    · intro x hx y hy
      change value g (realMul x y) = _
      rw [← (realOrderedFieldGraph_operations hx hy).2.1]
      exact h.map_mul (hR.1.symm ▸ hx) (hR.1.symm ▸ hy)
    · intro x hx
      change value g (realNeg x) = _
      rw [← (realOrderedFieldGraph_operations hx hx).2.2.1]
      exact h.map_neg (hR.1.symm ▸ hx)
    · intro x hx
      change value g (realInv x) = _
      rw [← (realOrderedFieldGraph_operations hx hx).2.2.2.1]
      exact h.map_inv (hR.1.symm ▸ hx)
  · intro h
    refine ⟨⟨⟨⟨?_, h.order.1.2.1⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, h.order.1.2.2⟩
    · exact hR.1.symm ▸ h.order.1.1
    · intro x hx y hy
      exact ((realOrderedFieldGraph_operations (hR.1 ▸ hx) (hR.1 ▸ hy)).2.2.2.2).trans
        (h.order.2 x (hR.1 ▸ hx) y (hR.1 ▸ hy))
    · exact hR.2.1.symm ▸ h.map_zero
    · exact hR.2.2.symm ▸ h.map_one
    · intro x y hx hy
      rw [(realOrderedFieldGraph_operations (hR.1 ▸ hx) (hR.1 ▸ hy)).1]
      exact h.map_add x (hR.1 ▸ hx) y (hR.1 ▸ hy)
    · intro x y hx hy
      rw [(realOrderedFieldGraph_operations (hR.1 ▸ hx) (hR.1 ▸ hy)).2.1]
      exact h.map_mul x (hR.1 ▸ hx) y (hR.1 ▸ hy)
    · intro x hx
      rw [(realOrderedFieldGraph_operations (hR.1 ▸ hx) (hR.1 ▸ hx)).2.2.1]
      exact h.map_neg x (hR.1 ▸ hx)
    · intro x hx
      rw [(realOrderedFieldGraph_operations (hR.1 ▸ hx) (hR.1 ▸ hx)).2.2.2.1]
      exact h.map_inv x (hR.1 ▸ hx)

/-- **Source:** Jech, Chapter 4, uniqueness of complete ordered fields, p. 37.
**Statement:** Every complete ordered field code receives a unique ordered-field isomorphism
from the real field code.
**Proof:** Use the ordinal rational cut field uniqueness theorem and the exact agreement
of the two field codes.
**Formalization:** Both inputs and the isomorphism witness are internal sets. -/
theorem complete_orderedFieldGraph_unique {F : V} (hF : IsOrderedFieldGraph F)
    (hC : IsCompleteOrderOn (lt F) (carrier F)) :
    ∃ g, IsOrderedFieldGraphIsomorphism realOrderedFieldGraph F g ∧
      ∀ f, IsOrderedFieldGraphIsomorphism realOrderedFieldGraph F f → f = g := by
  simpa only [realOrdinalOrderedFieldGraph_eq] using complete_orderedFieldGraph_unique_native hF hC

end Jech.Chapter04
