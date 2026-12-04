import Jech.Chapter04.RealOrdinalMultiplicationBridge
import Jech.Chapter04.RealOrdinalReciprocalLaws
import Jech.Chapter04.OrderedNumberFieldGraphs

/-!
# Ordered field of ordinal rational cuts

The entire real field is one code. Its carrier is the Dedekind
completion of the ordinal rational order. The operation graphs
are separated from the products of their exact domains with that
carrier. The strict order is the set of pairs of cuts related by
proper inclusion.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
open OrderedFieldGraph

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, the complete ordered real field, pp. 37–39.
**Definition:** Encode the ordinal rational cut field with bounded arithmetic graphs
and the proper-inclusion relation.
**Rationale:** One set records all the data of the real field.
**Formalization:** Every operation graph uses the ordinal rational cut carrier and its
stipulated domain as its product bound. -/
noncomputable def realOrdinalOrderedFieldGraph : V :=
  encode realOrdinalSet realOrdinalZero realOrdinalOne
    (boundedGraph (prod realOrdinalSet realOrdinalSet) realOrdinalSet
      (fun p => realOrdinalAdd (pairFirst p) (pairSecond p)))
    realOrdinalMulGraph
    (boundedGraph realOrdinalSet realOrdinalSet realOrdinalNeg) realOrdinalInvGraph
    (relationGraph CutLT realOrdinalSet)

/-- **Source:** Jech, Chapter 4, the complete ordered real field, pp. 37–39.
**Statement:** The ordinal rational cut field code equals the established real field code.
**Proof:** The carriers, constants and orders agree. The bounded operation graphs
equal the established graphs by comparison on their exact domains.
**Formalization:** The comparison is equality of the entire internal tuple. -/
theorem realOrdinalOrderedFieldGraph_eq : (realOrdinalOrderedFieldGraph : V) = realOrderedFieldGraph := by
  have hAdd (p : V) (hp : p ∈ˢ prod (realSet : V) realSet) :
      realAdd (pairFirst p) (pairSecond p) ∈ˢ (realSet : V) := by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    rw [pairFirst_kpair, pairSecond_kpair]
    exact realAdd_mem_realSet hx hy
  have hNeg : (realOrdinalNeg : V → V) = realNeg := funext realOrdinalNeg_eq
  unfold realOrdinalOrderedFieldGraph realOrderedFieldGraph ofOperations
  simp only [realOrdinalSet_eq_realSet, realOrdinalZero_eq, realOrdinalOne_eq, realOrdinalAdd_eq,
    realOrdinalMulGraph_eq, realOrdinalInvGraph_eq, hNeg]
  rw [boundedGraph_eq_graph hAdd, boundedGraph_eq_graph (fun _ hx => realNeg_mem_realSet hx)] <;> rfl

private theorem realOrdinalBinaryGraph_eq_graph (f : V → V → V)
    (hf : ∀ {x y}, x ∈ˢ (realOrdinalSet : V) → y ∈ˢ realOrdinalSet → f x y ∈ˢ realOrdinalSet) :
    boundedGraph (prod realOrdinalSet realOrdinalSet) realOrdinalSet
      (fun p => f (pairFirst p) (pairSecond p)) =
    graph (prod realOrdinalSet realOrdinalSet) (fun p => f (pairFirst p) (pairSecond p)) := by
  apply boundedGraph_eq_graph
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
  rw [pairFirst_kpair, pairSecond_kpair]
  exact hf hx hy

/-- **Source:** Jech, Chapter 4, real ordered-field axioms, pp. 37–39.
**Statement:** The bounded ordinal rational cut code is a valid ordered field graph.
**Proof:** Closure identifies each bounded graph with the graph of the native operation on
its exact domain. The ordinal cut laws furnish the ordered field axioms.
**Formalization:** Validity checks the operation graphs and strict order relation. -/
theorem realOrdinalOrderedFieldGraph_valid : IsOrderedFieldGraph (realOrdinalOrderedFieldGraph : V) := by
  have hEq : (realOrdinalOrderedFieldGraph : V) =
      ofOperations realOrdinalSet realOrdinalZero realOrdinalOne
        realOrdinalAdd realOrdinalMul realOrdinalNeg realOrdinalInv CutLT := by
    unfold realOrdinalOrderedFieldGraph ofOperations realOrdinalMulGraph realOrdinalInvGraph
    rw [realOrdinalBinaryGraph_eq_graph realOrdinalAdd realOrdinalAdd_mem,
      realOrdinalBinaryGraph_eq_graph realOrdinalMul realOrdinalMul_mem_realOrdinalSet,
      boundedGraph_eq_graph (fun _ hx => realOrdinalNeg_mem hx),
      boundedGraph_eq_graph (fun _ hx => realOrdinalInv_mem hx)]
  exact hEq ▸ isOrderedFieldGraph_ofOperations realOrdinal_orderedField

/-- **Source:** Jech, Chapter 4, the complete ordered real field, pp. 37–39.
**Statement:** The code records the ordinal rational cut carrier, zero and unit.
**Proof:** Evaluate the first three projections of the encoded tuple.
**Formalization:** The constants are the principal cuts of the fractions zero and one. -/
theorem realOrdinalOrderedFieldGraph_coordinates :
    carrier (realOrdinalOrderedFieldGraph : V) = realOrdinalSet ∧
      zero (realOrdinalOrderedFieldGraph : V) = realOrdinalZero ∧
      one (realOrdinalOrderedFieldGraph : V) = realOrdinalOne := by
  simp [realOrdinalOrderedFieldGraph]

private theorem realOrdinalOrderedFieldGraph_lt {x y : V}
    (hx : x ∈ˢ (realOrdinalSet : V)) (hy : y ∈ˢ realOrdinalSet) :
    lt realOrdinalOrderedFieldGraph x y ↔ CutLT x y := by
  simpa only [lt, realOrdinalOrderedFieldGraph, orderGraph_encode, hx, hy, true_and] using
    (relationHolds_graph (r := CutLT) (A := realOrdinalSet) (x := x) (y := y))

/-- **Source:** Jech, Chapter 4, real operation graphs, pp. 37–39.
**Statement:** The arithmetic and comparison of the code use the ordinal rational cut operations.
**Proof:** Evaluate each bounded graph on the cut or pair of cuts in its domain.
**Formalization:** The formulas refer to points of the actual ordinal rational cut carrier. -/
theorem realOrdinalOrderedFieldGraph_operations {x y : V}
    (hx : x ∈ˢ (realOrdinalSet : V)) (hy : y ∈ˢ (realOrdinalSet : V)) :
    add realOrdinalOrderedFieldGraph x y = realOrdinalAdd x y ∧
      mul realOrdinalOrderedFieldGraph x y = realOrdinalMul x y ∧
      neg realOrdinalOrderedFieldGraph x = realOrdinalNeg x ∧
      inv realOrdinalOrderedFieldGraph x = realOrdinalInv x ∧
      (lt realOrdinalOrderedFieldGraph x y ↔ CutLT x y) := by
  have hpair : kpair x y ∈ˢ prod realOrdinalSet realOrdinalSet := kpair_mem_prod.mpr ⟨hx, hy⟩
  have hadd : realOrdinalAdd (pairFirst (kpair x y)) (pairSecond (kpair x y)) ∈ˢ realOrdinalSet := by
    rw [pairFirst_kpair, pairSecond_kpair]
    exact realOrdinalAdd_mem hx hy
  have hmul : realOrdinalMul (pairFirst (kpair x y)) (pairSecond (kpair x y)) ∈ˢ realOrdinalSet := by
    rw [pairFirst_kpair, pairSecond_kpair]
    exact realOrdinalMul_mem_realOrdinalSet hx hy
  refine ⟨?_, ?_, ?_, ?_, realOrdinalOrderedFieldGraph_lt hx hy⟩
  · rw [add, realOrdinalOrderedFieldGraph, addGraph_encode, value_boundedGraph hpair hadd,
      pairFirst_kpair, pairSecond_kpair]
  · rw [mul, realOrdinalOrderedFieldGraph, mulGraph_encode, realOrdinalMulGraph, value_boundedGraph hpair hmul,
      pairFirst_kpair, pairSecond_kpair]
  · rw [neg, realOrdinalOrderedFieldGraph, negGraph_encode, value_boundedGraph hx (realOrdinalNeg_mem hx)]
  · rw [inv, realOrdinalOrderedFieldGraph, invGraph_encode, realOrdinalInvGraph,
      value_boundedGraph hx (realOrdinalInv_mem hx)]

private theorem realOrdinalOrderedFieldGraph_upperBound {X b : V} (hX : X ⊆ˢ realOrdinalSet) :
    IsUpperBoundOf (lt realOrdinalOrderedFieldGraph) (carrier realOrdinalOrderedFieldGraph) X b ↔
      IsUpperBoundOf CutLT realOrdinalSet X b := by
  rw [(realOrdinalOrderedFieldGraph_coordinates (V := V)).1]
  constructor
  · rintro ⟨hb, hle⟩
    exact ⟨hb, fun x hx => (hle x hx).imp_right (realOrdinalOrderedFieldGraph_lt (hX x hx) hb).mp⟩
  · rintro ⟨hb, hle⟩
    exact ⟨hb, fun x hx => (hle x hx).imp_right (realOrdinalOrderedFieldGraph_lt (hX x hx) hb).mpr⟩

/-- **Source:** Jech, Chapter 4, order completeness of the reals, pp. 37–39.
**Statement:** The strict order of the ordinal rational cut field code is complete.
**Proof:** A nonempty family bounded above has its supremum given by
the union cut. Transfer upper bounds and leastness through the relation graph.
**Formalization:** The supremum belongs to the encoded carrier. -/
theorem realOrdinalOrderedFieldGraph_complete :
    IsCompleteOrderOn (lt (realOrdinalOrderedFieldGraph : V)) (carrier realOrdinalOrderedFieldGraph) where
  toIsLinearOrderOn := realOrdinalOrderedFieldGraph_valid.toIsOrderedFieldOn.toIsLinearOrderOn
  supremum X hX hne hbound := by
    have hX' : X ⊆ˢ realOrdinalSet := (realOrdinalOrderedFieldGraph_coordinates (V := V)).1 ▸ hX
    have hbound' : ∃ b, IsUpperBoundOf CutLT realOrdinalSet X b :=
      hbound.imp (fun _ => (realOrdinalOrderedFieldGraph_upperBound hX').mp)
    obtain ⟨s, hs, hleast⟩ := realOrdinalSet_complete.supremum X hX' hne hbound'
    refine ⟨s, (realOrdinalOrderedFieldGraph_upperBound hX').mpr hs, ?_⟩
    intro b hb
    have hb' := (realOrdinalOrderedFieldGraph_upperBound hX').mp hb
    exact (hleast b hb').imp_right (realOrdinalOrderedFieldGraph_lt hs.1 hb'.1).mpr

end Jech.Chapter04
