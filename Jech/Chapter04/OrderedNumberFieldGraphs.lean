import Jech.Chapter04.OrderedFieldGraphMorphisms
import Jech.Chapter04.RationalOrdinalOrderedField
import Jech.Chapter04.RealMultiplication

/-!
# Graph codes for the ordered rational and real fields

The rational field uses the normalized-fraction carrier. The real field
uses the Dedekind-cut carrier on those rationals. Each code records its
proved arithmetic and strict comparison as internal graphs. The principal
cut embedding preserves the order and the four arithmetic operations.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
open OrderedFieldGraph

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, the rational ordered field, pp. 37–38.
**Definition:** Encode the normalized rational carrier and its arithmetic and order graphs.
**Rationale:** This presents the internal fraction field as a single set.
**Formalization:** The operations and comparison use the internal signed ordinal fractions. -/
noncomputable def rationalOrderedFieldGraph : V :=
  rationalOrdinalOrderedFieldGraph

/-- **Source:** Jech, Chapter 4, the rational ordered field, pp. 37–38.
**Statement:** The normalized rational graph code is an ordered field.
**Proof:** Apply the native rational ordered-field graph theorem.
**Formalization:** Addition and multiplication have the rational square as their domain. -/
theorem rationalOrderedFieldGraph_valid : IsOrderedFieldGraph (rationalOrderedFieldGraph : V) :=
  rationalOrdinalOrderedFieldGraph_valid

/-- **Source:** Jech, Chapter 4, the rational ordered field, pp. 37–38.
**Statement:** The graph code has the original rational carrier and constants.
**Proof:** Read the first three coordinates of the tuple.
**Formalization:** The carrier is the set of normalized internal fractions. -/
theorem rationalOrderedFieldGraph_coordinates : carrier (rationalOrderedFieldGraph : V) = rationalSet ∧
    zero (rationalOrderedFieldGraph : V) = rationalZero ∧ one (rationalOrderedFieldGraph : V) = rationalOne := by
  have h := rationalOrdinalOrderedFieldGraph_coordinates (V := V)
  exact ⟨h.1.trans rationalOrdinalSet_eq_rationalSet, h.2.1, h.2.2⟩

/-- **Source:** Jech, Chapter 4, the rational ordered field, pp. 37–38.
**Statement:** Graph operations and comparisons on rational members agree with fraction arithmetic and order.
**Proof:** Apply the value and order comparisons for an encoded field.
**Formalization:** The equations apply to the original internal rational points. -/
theorem rationalOrderedFieldGraph_operations {x y : V} (hx : x ∈ˢ rationalSet) (hy : y ∈ˢ rationalSet) :
    add rationalOrderedFieldGraph x y = rationalAdd x y ∧
    mul rationalOrderedFieldGraph x y = rationalMul x y ∧
    neg rationalOrderedFieldGraph x = rationalNeg x ∧ inv rationalOrderedFieldGraph x = rationalInv x ∧
    (lt rationalOrderedFieldGraph x y ↔ RationalLT x y) :=
  by
    rw [rationalOrderedFieldGraph, rationalOrdinalOrderedFieldGraph_eq]
    exact ⟨add_ofOperations hx hy, mul_ofOperations hx hy, neg_ofOperations hx, inv_ofOperations hx,
      lt_ofOperations.trans ⟨fun h => h.2.2, fun h => ⟨hx, hy, h⟩⟩⟩

/-- **Source:** Jech, Chapter 4, the ordered real field, pp. 37–39.
**Definition:** Encode the real cut carrier and its arithmetic and order graphs.
**Rationale:** This presents the field of Dedekind cuts as a single set.
**Formalization:** All the data use the existing lower cuts of the rational carrier. -/
noncomputable def realOrderedFieldGraph : V :=
  ofOperations realSet realZero realOne realAdd realMul realNeg realInv RealLT

/-- **Source:** Jech, Chapter 4, the ordered real field, pp. 37–39.
**Statement:** The Dedekind real graph code is an ordered field.
**Proof:** Transfer the established cut laws to the graphs of those operations and order.
**Formalization:** Each graph has the exact domain indicated by the encoded carrier. -/
theorem realOrderedFieldGraph_valid : IsOrderedFieldGraph (realOrderedFieldGraph : V) :=
  isOrderedFieldGraph_ofOperations real_orderedField

/-- **Source:** Jech, Chapter 4, the ordered real field, pp. 37–39.
**Statement:** The graph code has the original real carrier and constants.
**Proof:** Read the first three coordinates of the tuple.
**Formalization:** The carrier is the set of internal rational cuts. -/
theorem realOrderedFieldGraph_coordinates : carrier (realOrderedFieldGraph : V) = realSet ∧
    zero (realOrderedFieldGraph : V) = realZero ∧ one (realOrderedFieldGraph : V) = realOne := by
  simp only [realOrderedFieldGraph, ofOperations, carrier_encode, zero_encode, one_encode, and_self]

/-- **Source:** Jech, Chapter 4, the ordered real field, pp. 37–39.
**Statement:** Graph operations and comparisons on real members agree with cut arithmetic and order.
**Proof:** Apply the value and order comparisons for an encoded field.
**Formalization:** The equations apply to the original internal cut points. -/
theorem realOrderedFieldGraph_operations {x y : V} (hx : x ∈ˢ realSet) (hy : y ∈ˢ realSet) :
    add realOrderedFieldGraph x y = realAdd x y ∧ mul realOrderedFieldGraph x y = realMul x y ∧
    neg realOrderedFieldGraph x = realNeg x ∧ inv realOrderedFieldGraph x = realInv x ∧
    (lt realOrderedFieldGraph x y ↔ RealLT x y) :=
  ⟨add_ofOperations hx hy, mul_ofOperations hx hy, neg_ofOperations hx, inv_ofOperations hx,
    lt_ofOperations.trans ⟨fun h => h.2.2, fun h => ⟨hx, hy, h⟩⟩⟩

private theorem realGraph_upperBound_iff {X b : V} (hX : X ⊆ˢ (realSet : V)) :
    IsUpperBoundOf (lt realOrderedFieldGraph) (carrier realOrderedFieldGraph) X b ↔
      IsUpperBoundOf RealLT realSet X b := by
  rw [realOrderedFieldGraph_coordinates.1]
  constructor
  · rintro ⟨hb, hle⟩
    exact ⟨hb, fun x hx => (hle x hx).imp_right ((realOrderedFieldGraph_operations (hX x hx) hb).2.2.2.2.mp)⟩
  · rintro ⟨hb, hle⟩
    exact ⟨hb, fun x hx => (hle x hx).imp_right ((realOrderedFieldGraph_operations (hX x hx) hb).2.2.2.2.mpr)⟩

/-- **Source:** Jech, Chapter 4, completeness of the reals, pp. 37–39.
**Statement:** The strict order recorded by the real code is complete.
**Proof:** Apply the real cut supremum theorem and transfer upper bounds and leastness
through the exact relation comparison.
**Formalization:** The supremum is the original internal cut for the same subset. -/
theorem realOrderedFieldGraph_complete :
    IsCompleteOrderOn (lt (realOrderedFieldGraph : V)) (carrier realOrderedFieldGraph) where
  toIsLinearOrderOn := realOrderedFieldGraph_valid.toIsOrderedFieldOn.toIsLinearOrderOn
  supremum X hX hne hbound := by
    have hX' : X ⊆ˢ realSet := (realOrderedFieldGraph_coordinates (V := V)).1 ▸ hX
    have hbound' : ∃ b, IsUpperBoundOf RealLT realSet X b := hbound.imp
      (fun _ h => (realGraph_upperBound_iff hX').mp h)
    obtain ⟨s, hs, hleast⟩ := real_complete.supremum X hX' hne hbound'
    refine ⟨s, (realGraph_upperBound_iff hX').mpr hs, ?_⟩
    intro b hb
    have hb' := (realGraph_upperBound_iff hX').mp hb
    exact (hleast b hb').imp_right ((realOrderedFieldGraph_operations hs.1 hb'.1).2.2.2.2.mpr)

private theorem rationalRealMap_value {x : V} (hx : x ∈ˢ (rationalSet : V)) :
    value (rationalRealMap : V) x = rationalReal x := value_graph_on _ _ hx

/-- **Source:** Jech, Chapter 4, the rational subfield of the reals, pp. 37–39.
**Statement:** The principal cut graph embeds the coded rational ordered field into the coded real field.
**Proof:** Apply the existing order embedding and principal-cut operation laws after reading the codes.
**Formalization:** The embedding is the actual graph of rational principal cuts. -/
theorem rationalRealMap_orderedFieldGraphEmbedding :
    IsOrderedFieldGraphEmbedding rationalOrderedFieldGraph realOrderedFieldGraph (rationalRealMap : V) := by
  have hQ := rationalOrderedFieldGraph_coordinates (V := V)
  have hR := realOrderedFieldGraph_coordinates (V := V)
  have hq {x : V} (hx : x ∈ˢ carrier rationalOrderedFieldGraph) : x ∈ˢ rationalSet := hQ.1 ▸ hx
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hQ.1, hR.1] using rationalRealMap_embedding.1
  · intro x hx y hy
    have hx' := hq hx
    have hy' := hq hy
    rw [(rationalOrderedFieldGraph_operations hx' hy').2.2.2.2,
      rationalRealMap_value hx', rationalRealMap_value hy',
      (realOrderedFieldGraph_operations (rationalReal_mem hx') (rationalReal_mem hy')).2.2.2.2,
      rationalReal_lt_iff hx' hy']
  · rw [hQ.2.1, hR.2.1, rationalRealMap_value rational_orderedField.zero_mem]
    rfl
  · rw [hQ.2.2, hR.2.2, rationalRealMap_value rational_orderedField.one_mem]
    rfl
  · intro x y hx hy
    have hx' := hq hx
    have hy' := hq hy
    rw [(rationalOrderedFieldGraph_operations hx' hy').1, rationalRealMap_value (rational_orderedField.add_closed hx' hy'),
      rationalRealMap_value hx', rationalRealMap_value hy',
      (realOrderedFieldGraph_operations (rationalReal_mem hx') (rationalReal_mem hy')).1,
      (rationalReal_add_neg hx' hy').1]
  · intro x y hx hy
    have hx' := hq hx
    have hy' := hq hy
    rw [(rationalOrderedFieldGraph_operations hx' hy').2.1,
      rationalRealMap_value (rational_orderedField.mul_closed hx' hy'),
      rationalRealMap_value hx', rationalRealMap_value hy',
      (realOrderedFieldGraph_operations (rationalReal_mem hx') (rationalReal_mem hy')).2.1,
      (rationalReal_mul_inv hx' hy').1]
  · intro x hx
    have hx' := hq hx
    rw [(rationalOrderedFieldGraph_operations hx' hx').2.2.1, rationalRealMap_value (rational_orderedField.neg_closed hx'),
      rationalRealMap_value hx', (realOrderedFieldGraph_operations (rationalReal_mem hx') (rationalReal_mem hx')).2.2.1,
      (rationalReal_add_neg hx' hx').2]
  · intro x hx
    have hx' := hq hx
    rw [(rationalOrderedFieldGraph_operations hx' hx').2.2.2.1,
      rationalRealMap_value (rational_orderedField.inv_closed hx'), rationalRealMap_value hx',
      (realOrderedFieldGraph_operations (rationalReal_mem hx') (rationalReal_mem hx')).2.2.2.1,
      (rationalReal_mul_inv hx' hx').2]

end Jech.Chapter04
