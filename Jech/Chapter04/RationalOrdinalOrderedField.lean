import Jech.Chapter04.RationalOrdinalNativeField
import Jech.Chapter04.RationalOrdinalReciprocalBridge

/-!
# The ordered field of ordinal rational codes

Reduced fractions define the carrier, and operations on signed integers
and finite ordinals determine their arithmetic and strict order. Each
operation graph is separated from the product of its domain and the
reduced rational carrier. The native proofs establish the field laws.
The comparisons identify these operations with the existing rational
operations on the same codes.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
open OrderedFieldGraph

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, rational addition, pp. 37–38.
**Statement:** Ordinal rational addition agrees with the established sum on the rational carrier.
**Proof:** Apply both sum comparisons to reduced rational codes.
**Formalization:** The outputs are equal internal sets. -/
theorem rationalOrdinalAdd_eq {p q : V} (hp : p ∈ˢ (rationalSet : V)) (hq : q ∈ˢ rationalSet) :
    rationalOrdinalAdd p q = rationalAdd p q := by
  obtain ⟨p, rfl⟩ := mem_rationalSet.mp hp
  obtain ⟨q, rfl⟩ := mem_rationalSet.mp hq
  rw [rationalOrdinalAdd_code, rationalAdd_code]

/-- **Source:** Jech, Chapter 4, rational multiplication, pp. 37–38.
**Statement:** Ordinal rational multiplication agrees with the established product on the rational carrier.
**Proof:** Apply both product comparisons to reduced rational codes.
**Formalization:** The outputs are equal internal sets. -/
theorem rationalOrdinalMul_eq {p q : V} (hp : p ∈ˢ (rationalSet : V)) (hq : q ∈ˢ rationalSet) :
    rationalOrdinalMul p q = rationalMul p q := by
  obtain ⟨p, rfl⟩ := mem_rationalSet.mp hp
  obtain ⟨q, rfl⟩ := mem_rationalSet.mp hq
  rw [rationalOrdinalMul_code, rationalMul_code]

/-- **Source:** Jech, Chapter 4, the rational ordered field, pp. 37–38.
**Statement:** Reduced ordinal fractions form an ordered field under ordinal rational operations and cross-product comparison.
**Proof:** Apply the native ring, reciprocal, and order laws.
**Formalization:** The constants are reduced pairs with internal denominator one. -/
theorem rationalOrdinalOrderedField :
    IsOrderedFieldOn RationalOrdinalLT (rationalOrdinalSet : V) rationalOrdinalZero rationalOrdinalOne
      rationalOrdinalAdd rationalOrdinalMul rationalOrdinalNeg rationalOrdinalInv :=
  rationalOrdinalNativeOrderedField

/-- **Source:** Jech, Chapter 4, the rational ordered field, pp. 37–38.
**Definition:** The ordered-field code packages the reduced ordinal fractions, their constants, and their arithmetic and order graphs.
**Rationale:** Every operation can be read from one internal set.
**Formalization:** Separation bounds each graph by the product of the stipulated domain and codomain. -/
noncomputable def rationalOrdinalOrderedFieldGraph : V :=
  rationalOrdinalNativeOrderedFieldGraph

private theorem boundedGraph_agree_graph {A B : V} {f g : V → V}
    (hb : ∀ x, x ∈ˢ A → f x ∈ˢ B) (he : ∀ x, x ∈ˢ A → f x = g x) :
    boundedGraph A B f = graph A g := by
  have hf := boundedGraph_isFunctionFrom hb
  apply function_ext hf.1 (graph_isFunction A g) (hf.2.1.trans (dom_graph A g).symm)
  intro x hx
  have hxA : x ∈ˢ A := hf.2.1 ▸ hx
  rw [value_boundedGraph hxA (hb x hxA), value_graph_on A g hxA, he x hxA]

private theorem rationalOrdinalBinaryGraph_agree (f g : V → V → V)
    (hg : ∀ {x y}, x ∈ˢ (rationalSet : V) → y ∈ˢ rationalSet → g x y ∈ˢ rationalSet)
    (he : ∀ {x y}, x ∈ˢ (rationalSet : V) → y ∈ˢ rationalSet → f x y = g x y) :
    boundedGraph (prod rationalSet rationalSet) rationalSet (fun p => f (pairFirst p) (pairSecond p)) =
      graph (prod rationalSet rationalSet) (fun p => g (pairFirst p) (pairSecond p)) := by
  apply boundedGraph_agree_graph
  · intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    rw [pairFirst_kpair, pairSecond_kpair, he hx hy]
    exact hg hx hy
  · intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    rw [pairFirst_kpair, pairSecond_kpair, he hx hy]

private theorem rationalOrdinalOrderGraph_eq :
    relationGraph RationalOrdinalLT (rationalSet : V) = relationGraph RationalLT rationalSet := by
  classical
  apply ext
  intro p
  by_cases hp : p ∈ˢ prod (rationalSet : V) rationalSet
  · obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    change RelationHolds (relationGraph RationalOrdinalLT rationalSet) x y ↔
      RelationHolds (relationGraph RationalLT rationalSet) x y
    rw [relationHolds_graph, relationHolds_graph, rationalOrdinalLT_iff hx hy]
  · exact ⟨fun h => (hp (relationGraph_isRelationOn RationalOrdinalLT _ _ h)).elim,
      fun h => (hp (relationGraph_isRelationOn RationalLT _ _ h)).elim⟩

/-- **Source:** Jech, Chapter 4, the rational ordered field, pp. 37–38.
**Statement:** The bounded graph code of ordinal fractions equals the graph code formed from the established rational operations.
**Proof:** Compare each graph on its entire domain and compare the two bounded strict orders.
**Formalization:** The codes agree as sets, including the ordered pairs of every operation. -/
theorem rationalOrdinalOrderedFieldGraph_eq :
    (rationalOrdinalOrderedFieldGraph : V) =
      ofOperations rationalSet rationalZero rationalOne rationalAdd rationalMul rationalNeg rationalInv RationalLT := by
  have h := rational_orderedField (V := V)
  have hn (x : V) (hx : x ∈ˢ rationalSet) : rationalOrdinalNeg x ∈ˢ rationalSet :=
    (rationalOrdinalNeg_eq hx).symm ▸ h.neg_closed hx
  have hi (x : V) (hx : x ∈ˢ rationalSet) : rationalOrdinalInv x ∈ˢ rationalSet :=
    (rationalOrdinalInv_eq hx).symm ▸ h.inv_closed hx
  simp only [rationalOrdinalOrderedFieldGraph, rationalOrdinalNativeOrderedFieldGraph,
    rationalOrdinalSet_eq_rationalSet, ofOperations]
  rw [rationalOrdinalBinaryGraph_agree rationalOrdinalAdd rationalAdd h.add_closed rationalOrdinalAdd_eq,
    rationalOrdinalBinaryGraph_agree rationalOrdinalMul rationalMul h.mul_closed rationalOrdinalMul_eq,
    boundedGraph_agree_graph hn (fun _ hx => rationalOrdinalNeg_eq hx),
    boundedGraph_agree_graph hi (fun _ hx => rationalOrdinalInv_eq hx),
    rationalOrdinalOrderGraph_eq]
  rfl

/-- **Source:** Jech, Chapter 4, the rational ordered field, pp. 37–38.
**Statement:** The bounded ordinal rational graph code is a valid ordered field.
**Proof:** Use the native ordered-field laws and the bounded operation graphs.
**Formalization:** Every operation graph is total on the encoded domain. -/
theorem rationalOrdinalOrderedFieldGraph_valid : IsOrderedFieldGraph (rationalOrdinalOrderedFieldGraph : V) :=
  rationalOrdinalNativeOrderedFieldGraph_valid

/-- **Source:** Jech, Chapter 4, the rational ordered field, pp. 37–38.
**Statement:** The ordinal rational graph code contains the reduced carrier, zero and one.
**Proof:** Evaluate the first three coordinates of the tuple.
**Formalization:** The constants have denominator one. -/
theorem rationalOrdinalOrderedFieldGraph_coordinates :
    carrier (rationalOrdinalOrderedFieldGraph : V) = rationalOrdinalSet ∧
      zero (rationalOrdinalOrderedFieldGraph : V) = rationalOrdinalZero ∧
      one (rationalOrdinalOrderedFieldGraph : V) = rationalOrdinalOne := by
  simp [rationalOrdinalOrderedFieldGraph, rationalOrdinalNativeOrderedFieldGraph]

/-- **Source:** Jech, Chapter 4, the rational ordered field, pp. 37–38.
**Statement:** The code evaluates the ordinal operations and strict comparison on its reduced carrier.
**Proof:** Evaluate the operation graphs on the carrier and read the bounded order relation.
**Formalization:** Both graph evaluation and strict comparison refer to the same internal code. -/
theorem rationalOrdinalOrderedFieldGraph_operations {x y : V}
    (hx : x ∈ˢ (rationalOrdinalSet : V)) (hy : y ∈ˢ (rationalOrdinalSet : V)) :
    add rationalOrdinalOrderedFieldGraph x y = rationalOrdinalAdd x y ∧
      mul rationalOrdinalOrderedFieldGraph x y = rationalOrdinalMul x y ∧
      neg rationalOrdinalOrderedFieldGraph x = rationalOrdinalNeg x ∧
      inv rationalOrdinalOrderedFieldGraph x = rationalOrdinalInv x ∧
      (lt rationalOrdinalOrderedFieldGraph x y ↔ RationalOrdinalLT x y) := by
  rw [rationalOrdinalOrderedFieldGraph, rationalOrdinalNativeGraph_eq_ofOperations]
  exact ⟨add_ofOperations hx hy, mul_ofOperations hx hy, neg_ofOperations hx, inv_ofOperations hx,
    lt_ofOperations.trans ⟨fun h => h.2.2, fun h => ⟨hx, hy, h⟩⟩⟩

end Jech.Chapter04
