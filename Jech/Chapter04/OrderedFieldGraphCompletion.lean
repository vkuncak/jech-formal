import Jech.Chapter04.OrderedFieldGraphRationals
import Jech.Chapter04.RealOrdinalCuts

/-!
# Canonical order identification of complete ordered field codes

The native rational embedding has dense range in every complete ordered
field code. The principal cuts of the same rational order form a dense
subset of the ordinal real field. Matching these two rational copies
gives their dense-suborder isomorphism. Completeness and the absence of
endpoints extend it to a unique isomorphism of the full orders.
-/

namespace Jech.Chapter04.OrderedFieldGraph

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, lack of endpoints in an ordered field, p. 37.
**Statement:** Every valid ordered field code has points below and above each carrier member.
**Proof:** Subtract the positive unit or add it.
**Formalization:** Both witnesses are obtained from field operation graphs. -/
theorem noEndpoints {F : V} (hF : IsOrderedFieldGraph F) : HasNoEndpoints (lt F) (carrier F) := by
  constructor
  · intro x hx
    have hn := hF.neg_closed hF.one_mem
    have hnlt := hF.add_lt_add_left hF.zero_mem hF.one_mem hn hF.zero_lt_one
    rw [hF.add_zero hn, hF.neg_add_cancel hF.one_mem] at hnlt
    have hlt := hF.add_lt_add_left hn hF.zero_mem hx hnlt
    rw [hF.add_zero hx] at hlt
    exact ⟨_, hF.add_closed hx hn, hlt⟩
  · intro x hx
    have hlt := hF.add_lt_add_left hF.zero_mem hF.one_mem hx hF.zero_lt_one
    rw [hF.add_zero hx] at hlt
    exact ⟨_, hF.add_closed hx hF.one_mem, hlt⟩

/-- **Source:** Jech, Chapter 4, density of the canonical rational copy, pp. 37–38.
**Statement:** The range of the ordinal rational graph is dense in a complete ordered field code.
**Proof:** The rational interval theorem supplies an input whose graph value lies between the two endpoints.
**Formalization:** Density refers to the actual range of the rational embedding. -/
theorem ordinalRationalGraph_dense {F : V} (hF : IsOrderedFieldGraph F)
    (hC : IsCompleteOrderOn (lt F) (carrier F)) :
    IsDenseSubset (lt F) (carrier F) (ran (ordinalRationalGraph F)) := by
  have hfn := (ordinalRationalGraph_isOrderEmbedding hF).1.1
  refine ⟨hfn.2.2, ?_⟩
  intro x hx y hy hxy
  obtain ⟨q, hq, hxq, hqy⟩ := ordinalRational_between hF hC hx hy hxy
  refine ⟨ordinalRationalValue F q, ?_, hxq, hqy⟩
  rw [← ordinalRationalGraph_value hF hq]
  exact value_mem_ran hfn.1 (hfn.2.1.symm ▸ hq)

/-- **Source:** Jech, Chapter 4, complete-field uniqueness through the rational order, p. 37.
**Statement:** The ordinal real order has a unique isomorphism onto any complete
ordered field code that sends every principal rational cut to its canonical field value.
**Proof:** Match the two dense rational copies and apply uniqueness of extensions to complete orders.
**Formalization:** The isomorphism and the dense rational maps are actual internal graphs. -/
theorem complete_order_unique {F : V} (hF : IsOrderedFieldGraph F)
    (hC : IsCompleteOrderOn (lt F) (carrier F)) :
    ∃ g, IsOrderIsomorphism CutLT (lt F) realOrdinalSet (carrier F) g ∧
      (∀ q, q ∈ˢ rationalOrdinalSet → value g (rationalOrdinalReal q) = ordinalRationalValue F q) ∧
      ∀ h, IsOrderIsomorphism CutLT (lt F) realOrdinalSet (carrier F) h →
        (∀ q, q ∈ˢ rationalOrdinalSet → value h (rationalOrdinalReal q) = ordinalRationalValue F q) →
        h = g := by
  let D : V := principalCutImage RationalOrdinalLT rationalOrdinalSet
  let e : V := principalCutMap RationalOrdinalLT rationalOrdinalSet
  let f := compose (ordinalRationalGraph F) (inverse e)
  have hE : IsOrderIsomorphism RationalOrdinalLT CutLT rationalOrdinalSet D e :=
    principalCutMap_isomorphism rationalOrdinalDenseOrder rationalOrdinalNoEndpoints
  have hQ := (ordinalRationalGraph_isOrderEmbedding hF).toRange
  have hf : IsOrderIsomorphism CutLT (lt F) D (ran (ordinalRationalGraph F)) f :=
    hQ.compose hE.inverse
  have hval (q : V) (hq : q ∈ˢ (rationalOrdinalSet : V)) :
      value f (rationalOrdinalReal q) = ordinalRationalValue F q := by
    have hqD : rationalOrdinalReal q ∈ˢ D := mem_image.mpr ⟨q, hq, rfl⟩
    have he : value e q = rationalOrdinalReal q := value_graph_on _ _ hq
    change value (compose (ordinalRationalGraph F) (inverse e)) (rationalOrdinalReal q) = _
    rw [value_compose_from hQ.1.1 hE.inverse.1.1 hqD, ← he, bijection_inverse_value hE.1 hq,
      ordinalRationalGraph_value hF hq]
  obtain ⟨g, hg, hgd, huniq⟩ := dense_isomorphism_extension_unique realOrdinalSet_complete
    (dedekindCuts_noEndpoints rationalOrdinalDenseOrder rationalOrdinalNoEndpoints)
    (principalCutImage_dense rationalOrdinalDenseOrder rationalOrdinalNoEndpoints)
    hC (noEndpoints hF) (ordinalRationalGraph_dense hF hC) hf
  refine ⟨g, hg, fun q hq => (hgd _ (mem_image.mpr ⟨q, hq, rfl⟩)).trans (hval q hq), ?_⟩
  intro h hh hq
  apply huniq h hh
  intro x hx
  obtain ⟨q, hq', rfl⟩ := mem_image.mp hx
  exact (hq q hq').trans (hval q hq').symm

end Jech.Chapter04.OrderedFieldGraph
