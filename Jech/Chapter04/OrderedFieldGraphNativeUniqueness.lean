import Jech.Chapter04.OrderedFieldGraphCompletion
import Jech.Chapter04.OrderedFieldGraphDenseArithmetic
import Jech.Chapter04.OrderedFieldGraphPrincipalRationals
import Jech.Chapter04.RationalOrdinalPrincipalProducts
import Jech.Chapter04.RealOrdinalOrderedField

/-!
# Uniqueness of the ordinal real field

Extend the correspondence between ordinal rational values as an order
isomorphism. Its agreement on principal cuts then forces preservation of
arithmetic. Every ordered-field isomorphism induces the same rational
correspondence.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 OrderedFieldGraph

universe u
variable {V : Type u} [SetTheory V]

private theorem realOrdinalOrderIsomorphism_iff {F g : V} :
    IsOrderIsomorphism (lt realOrdinalOrderedFieldGraph) (lt F)
        (carrier realOrdinalOrderedFieldGraph) (carrier F) g ↔
      IsOrderIsomorphism CutLT (lt F) realOrdinalSet (carrier F) g := by
  have hR := realOrdinalOrderedFieldGraph_coordinates (V := V)
  constructor
  · intro h
    refine ⟨hR.1 ▸ h.1, ?_⟩
    intro x hx y hy
    exact (realOrdinalOrderedFieldGraph_operations hx hy).2.2.2.2.symm.trans
      (h.2 x (hR.1.symm ▸ hx) y (hR.1.symm ▸ hy))
  · intro h
    refine ⟨hR.1.symm ▸ h.1, ?_⟩
    intro x hx y hy
    exact (realOrdinalOrderedFieldGraph_operations (hR.1 ▸ hx) (hR.1 ▸ hy)).2.2.2.2.trans
      (h.2 x (hR.1 ▸ hx) y (hR.1 ▸ hy))

/-- **Source:** Jech, Chapter 4, uniqueness of complete ordered fields, p. 37.
**Statement:** An order isomorphism from the ordinal real cut field respecting the
canonical rational correspondence is an ordered-field isomorphism.
**Proof:** Principal cuts are dense and obey the rational addition, negation and
multiplication laws. Transfer arithmetic using strict translations and scalings.
**Formalization:** The order isomorphism and ordered-field isomorphism use the same graph. -/
theorem realOrdinalOrderIsomorphism_preserves_arithmetic {F g : V}
    (hF : IsOrderedFieldGraph F)
    (hg : IsOrderIsomorphism CutLT (lt F) realOrdinalSet (carrier F) g)
    (hq : ∀ q, q ∈ˢ rationalOrdinalSet → value g (rationalOrdinalReal q) = ordinalRationalValue F q) :
    IsOrderedFieldGraphIsomorphism realOrdinalOrderedFieldGraph F g := by
  let D : V := principalCutImage RationalOrdinalLT rationalOrdinalSet
  have hR := realOrdinalOrderedFieldGraph_coordinates (V := V)
  have hC : IsDenseSubset CutLT realOrdinalSet D :=
    principalCutImage_dense rationalOrdinalDenseOrder rationalOrdinalNoEndpoints
  have hD : IsDenseSubset (lt realOrdinalOrderedFieldGraph)
      (carrier realOrdinalOrderedFieldGraph) D := by
    refine ⟨fun x hx => hR.1.symm ▸ hC.1 x hx, ?_⟩
    intro x hx y hy hxy
    have hxR : x ∈ˢ realOrdinalSet := hR.1 ▸ hx
    have hyR : y ∈ˢ realOrdinalSet := hR.1 ▸ hy
    obtain ⟨d, hd, hxd, hdy⟩ := hC.2 x hxR y hyR
      ((realOrdinalOrderedFieldGraph_operations hxR hyR).2.2.2.2.mp hxy)
    exact ⟨d, hd, (realOrdinalOrderedFieldGraph_operations hxR (hC.1 d hd)).2.2.2.2.mpr hxd,
      (realOrdinalOrderedFieldGraph_operations (hC.1 d hd) hyR).2.2.2.2.mpr hdy⟩
  refine ⟨orderIsomorphism_preserves_arithmetic_of_dense realOrdinalOrderedFieldGraph_valid hF
    (realOrdinalOrderIsomorphism_iff.mpr hg) hD ?_ ?_ ?_ ?_ ?_, hg.1.2.2⟩
  · rw [hR.2.1]
    exact (hq rationalOrdinalZero rationalOrdinalZero_mem).trans (ordinalRationalValue_zero hF)
  · rw [hR.2.2]
    exact (hq rationalOrdinalOne rationalOrdinalOne_mem).trans (ordinalRationalValue_one hF)
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    have hpR := rationalOrdinalReal_mem hp
    change neg realOrdinalOrderedFieldGraph (rationalOrdinalReal p) ∈ˢ D
    rw [(realOrdinalOrderedFieldGraph_operations hpR hpR).2.2.1, ← rationalOrdinalReal_neg hp]
    exact mem_image.mpr ⟨rationalOrdinalNeg p, rationalOrdinalNeg_mem hp, rfl⟩
  · intro a b ha hb
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    obtain ⟨q, hq', rfl⟩ := mem_image.mp hb
    change value g (add realOrdinalOrderedFieldGraph (rationalOrdinalReal p) (rationalOrdinalReal q)) =
      add F (value g (rationalOrdinalReal p)) (value g (rationalOrdinalReal q))
    rw [(realOrdinalOrderedFieldGraph_operations (rationalOrdinalReal_mem hp)
        (rationalOrdinalReal_mem hq')).1, ← rationalOrdinalReal_add hp hq',
      hq _ (rationalOrdinalAdd_mem hp hq'), hq p hp, hq q hq']
    exact ordinalRationalValue_add hF hp hq'
  · intro a b ha hb
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    obtain ⟨q, hq', rfl⟩ := mem_image.mp hb
    change value g (mul realOrdinalOrderedFieldGraph (rationalOrdinalReal p) (rationalOrdinalReal q)) =
      mul F (value g (rationalOrdinalReal p)) (value g (rationalOrdinalReal q))
    rw [(realOrdinalOrderedFieldGraph_operations (rationalOrdinalReal_mem hp)
        (rationalOrdinalReal_mem hq')).2.1, rationalOrdinalReal_mul hp hq',
      hq _ (rationalOrdinalMul_mem hp hq'), hq p hp, hq q hq']
    exact ordinalRationalValue_mul hF hp hq'

/-- **Source:** Jech, Chapter 4, uniqueness of complete ordered fields, p. 37.
**Statement:** Every complete ordered field code receives a unique ordered-field
isomorphism from the ordinal real cut field.
**Proof:** Extend the canonical rational correspondence to the complete orders,
use density to recover arithmetic, and observe that any field isomorphism
agrees on canonical rational values.
**Formalization:** The source field and the isomorphism witness are actual
sets constructed using the ordinal rational field. -/
theorem complete_orderedFieldGraph_unique_native {F : V} (hF : IsOrderedFieldGraph F)
    (hC : IsCompleteOrderOn (lt F) (carrier F)) :
    ∃ g, IsOrderedFieldGraphIsomorphism realOrdinalOrderedFieldGraph F g ∧
      ∀ f, IsOrderedFieldGraphIsomorphism realOrdinalOrderedFieldGraph F f → f = g := by
  obtain ⟨g, hg, hq, huniq⟩ := complete_order_unique hF hC
  refine ⟨g, realOrdinalOrderIsomorphism_preserves_arithmetic hF hg hq, ?_⟩
  intro f hf
  have hfo : IsOrderIsomorphism (lt realOrdinalOrderedFieldGraph) (lt F)
      (carrier realOrdinalOrderedFieldGraph) (carrier F) f :=
    ⟨⟨hf.order.1.1, hf.order.1.2, hf.ran_eq⟩, hf.order.2⟩
  exact huniq f (realOrdinalOrderIsomorphism_iff.mp hfo)
    (fun q hq' => ordinalRationalValue_real_map hF hf.toIsOrderedFieldGraphEmbedding hq')

end Jech.Chapter04
