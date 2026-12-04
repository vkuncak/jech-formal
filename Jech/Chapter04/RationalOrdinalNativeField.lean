import Jech.Chapter04.RationalOrdinalRing
import Jech.Chapter04.RationalOrdinalOrder
import Jech.Chapter04.OrderedFieldGraphs

/-!
# The ordered field of reduced ordinal fractions

The ring identities, reciprocal law and order laws combine to make the
reduced ordinal rationals an ordered field. The bounded operation
graphs put its data into a single internal set.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, the ordered rational field, pp. 37–39.
**Statement:** Reduced ordinal fractions form an ordered field with their ordinal arithmetic.
**Proof:** Assemble the internal fraction ring identities, reciprocal law, linear order, translation and positivity laws.
**Formalization:** Both identities are the internal reduced pairs with denominator one. -/
theorem rationalOrdinalNativeOrderedField :
    IsOrderedFieldOn RationalOrdinalLT (rationalOrdinalSet : V) rationalOrdinalZero rationalOrdinalOne
      rationalOrdinalAdd rationalOrdinalMul rationalOrdinalNeg rationalOrdinalInv where
  toIsLinearOrderOn := rationalOrdinalLT_linearOrder
  zero_mem := rationalOrdinalZero_mem
  one_mem := rationalOrdinalOne_mem
  add_closed := rationalOrdinalAdd_mem
  mul_closed := rationalOrdinalMul_mem
  neg_closed := rationalOrdinalNeg_mem
  inv_closed := rationalOrdinalInv_mem
  add_assoc := rationalOrdinalAdd_assoc
  add_comm := rationalOrdinalAdd_comm
  add_zero := rationalOrdinalAdd_zero
  neg_add_cancel := rationalOrdinalNeg_add
  mul_assoc := rationalOrdinalMul_assoc
  mul_comm := rationalOrdinalMul_comm
  mul_one := rationalOrdinalMul_one
  mul_add := rationalOrdinalMul_add
  inv_zero := rationalOrdinalInv_zero
  mul_inv_cancel := rationalOrdinalMul_inv_cancel
  zero_lt_one := rationalOrdinalZero_lt_one
  add_lt_add_left ha hb hc := (rationalOrdinalAdd_lt_add_left_iff ha hb hc).mpr
  mul_pos := rationalOrdinalMul_pos

/-- **Source:** Jech, Chapter 4, the ordered rational field, pp. 37–39.
**Definition:** Encode the ordinal rational arithmetic and strict comparison as bounded graphs.
**Rationale:** The field can be used by reading operations from one set.
**Formalization:** Each operation graph is a subset of the product of its domain and the reduced carrier. -/
noncomputable def rationalOrdinalNativeOrderedFieldGraph : V :=
  let Q : V := rationalOrdinalSet
  OrderedFieldGraph.encode Q rationalOrdinalZero rationalOrdinalOne
    (boundedGraph (prod Q Q) Q (fun p => rationalOrdinalAdd (pairFirst p) (pairSecond p)))
    (boundedGraph (prod Q Q) Q (fun p => rationalOrdinalMul (pairFirst p) (pairSecond p)))
    (boundedGraph Q Q rationalOrdinalNeg) (boundedGraph Q Q rationalOrdinalInv)
    (relationGraph RationalOrdinalLT Q)

private theorem boundedGraph_eq_graph {A B : V} {f : V → V} (hf : ∀ x, x ∈ˢ A → f x ∈ˢ B) :
    boundedGraph A B f = graph A f := by
  have h := boundedGraph_isFunctionFrom hf
  apply function_ext h.1 (graph_isFunction A f) (h.2.1.trans (dom_graph A f).symm)
  intro x hx
  have hxA : x ∈ˢ A := h.2.1 ▸ hx
  rw [value_boundedGraph hxA (hf x hxA), value_graph_on A f hxA]

private theorem rationalOrdinalBinaryGraph_eq_graph (f : V → V → V)
    (hf : ∀ {x y}, x ∈ˢ (rationalOrdinalSet : V) → y ∈ˢ rationalOrdinalSet → f x y ∈ˢ rationalOrdinalSet) :
    boundedGraph (prod rationalOrdinalSet rationalOrdinalSet) rationalOrdinalSet
      (fun p => f (pairFirst p) (pairSecond p)) =
      graph (prod rationalOrdinalSet rationalOrdinalSet) (fun p => f (pairFirst p) (pairSecond p)) := by
  apply boundedGraph_eq_graph
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
  rw [pairFirst_kpair, pairSecond_kpair]
  exact hf hx hy

/-- **Source:** Jech, Chapter 4, the ordered rational field, pp. 37–39.
**Statement:** The bounded ordinal rational code agrees with the generic graph construction from the same native operations.
**Proof:** Operation closure gives all expected pairs in each bounded graph.
**Formalization:** Both codes have the same internal constants and strict comparison. -/
theorem rationalOrdinalNativeGraph_eq_ofOperations :
    (rationalOrdinalNativeOrderedFieldGraph : V) =
      OrderedFieldGraph.ofOperations rationalOrdinalSet rationalOrdinalZero rationalOrdinalOne
        rationalOrdinalAdd rationalOrdinalMul rationalOrdinalNeg rationalOrdinalInv RationalOrdinalLT := by
  simp only [rationalOrdinalNativeOrderedFieldGraph, OrderedFieldGraph.ofOperations]
  rw [rationalOrdinalBinaryGraph_eq_graph rationalOrdinalAdd rationalOrdinalAdd_mem,
    rationalOrdinalBinaryGraph_eq_graph rationalOrdinalMul rationalOrdinalMul_mem,
    boundedGraph_eq_graph (fun _ hx => rationalOrdinalNeg_mem hx),
    boundedGraph_eq_graph (fun _ hx => rationalOrdinalInv_mem hx)]

/-- **Source:** Jech, Chapter 4, the ordered rational field, pp. 37–39.
**Statement:** The bounded ordinal rational code is a valid ordered field graph.
**Proof:** Its graphs are precisely the operation graphs on the carrier, and the operations satisfy the ordered-field laws.
**Formalization:** Each function graph has the exact stipulated domain and codomain bound. -/
theorem rationalOrdinalNativeOrderedFieldGraph_valid : IsOrderedFieldGraph (rationalOrdinalNativeOrderedFieldGraph : V) := by
  rw [rationalOrdinalNativeGraph_eq_ofOperations]
  exact OrderedFieldGraph.isOrderedFieldGraph_ofOperations rationalOrdinalNativeOrderedField

end Jech.Chapter04
