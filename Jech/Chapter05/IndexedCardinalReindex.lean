import Jech.Chapter05.IndexedCardinalBounds

/-!
# Reindexing and retaining part of a product

The indices of a product label its coordinates. A bijection of index
sets therefore changes only the labels, provided each factor travels
with its label. Pull a tuple back along the index bijection, and pull
it back along the inverse bijection to recover the original tuple.

An injection of index sets gives a useful weaker comparison. The
smaller product records only the selected coordinates. If all the
factors in the large product are nonempty, fix one tuple there and
overwrite its selected coordinates with the smaller tuple. Reading
those coordinates back proves that this extension is injective.

<details class="proof" markdown="1">
<summary>Internal coordinate maps</summary>

Every relabeled tuple is a Replacement graph on its stated domain.
The inverse of an index injection is used only on its actual range,
where it is a bijection. Outside that range the extension uses a
fixed large-product tuple, obtained by the explicit AC premise.
The relabeling bijection itself needs no Choice, since its inverse
already specifies every coordinate.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, suprema of explicitly specified fibres, pp.52–54.
**Statement:** The indexed union of an assignment graph is the union of its Replacement image.
**Proof:** Evaluate the family graph at each index and unpack the two union membership laws.
**Formalization:** Identifies two actual internal constructions of the same family supremum. -/
theorem indexedUnion_graph (I : V) (H : V → V) :
    indexedUnion I (graph I H) = sUnion (image H I) := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨i, hi, hx⟩ := mem_indexedUnion.mp hx
    rw [value_graph_on I H hi] at hx
    exact mem_sUnion.mpr ⟨H i, mem_image.mpr ⟨i, hi, rfl⟩, hx⟩
  · intro hx
    obtain ⟨B, hB, hx⟩ := mem_sUnion.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hB
    apply mem_indexedUnion.mpr
    exact ⟨i, hi, (value_graph_on I H hi).symm ▸ hx⟩

/-- **Source:** Jech, Chapter 5, coordinate families in equations (5.14)–(5.16), p.53.
**Statement:** Pointwise equal fibre assignments define equal product carriers.
**Proof:** The exact-domain and coordinate-membership descriptions are identical.
**Formalization:** No Choice is needed when the fibres are literally equal. -/
theorem indexedProduct_eq_of_values {I F G : V}
    (h : ∀ i, i ∈ˢ I → value F i = value G i) : indexedProduct I F = indexedProduct I G := by
  apply ext
  intro f
  rw [mem_indexedProduct, mem_indexedProduct]
  constructor
  · rintro ⟨hf, hd, hv⟩
    exact ⟨hf, hd, fun i hi => h i hi ▸ hv i hi⟩
  · rintro ⟨hf, hd, hv⟩
    exact ⟨hf, hd, fun i hi => (h i hi).symm ▸ hv i hi⟩

/-- **Source:** Jech, Chapter 5, reindexing products in equations (5.14)–(5.16), p.53.
**Statement:** Relabeling coordinates along an internal bijection preserves the product's cardinality.
**Proof:** Pull tuple graphs back along the index bijection and its inverse, and check both inverse equations by evaluation.
**Formalization:** The family on the relabeled domain and both tuple maps are actual internal graphs. -/
theorem indexedProduct_reindex {I J F e : V} (he : IsBijectionFrom e J I) :
    EquinumerousSets (indexedProduct I F)
      (indexedProduct J (graph J (fun j => value F (value e j)))) := by
  let G := graph J (fun j => value F (value e j))
  let T := fun f => graph J (fun j => value f (value e j))
  let S := fun g => graph I (fun i => value g (value (Jech.Chapter01.inverse e) i))
  have hi := inverse_isBijectionFrom he
  have hT : ∀ f, f ∈ˢ indexedProduct I F → T f ∈ˢ indexedProduct J G := by
    intro f hf
    apply graph_mem_indexedProduct
    intro j hj
    change value f (value e j) ∈ˢ value (graph J _) j
    rw [value_graph_on J _ hj]
    exact (mem_indexedProduct.mp hf).2.2 _ (function_value_mem he.1 hj)
  have hS : ∀ g, g ∈ˢ indexedProduct J G → S g ∈ˢ indexedProduct I F := by
    intro g hg
    apply graph_mem_indexedProduct
    intro i hiI
    have h := (mem_indexedProduct.mp hg).2.2 _ (function_value_mem hi.1 hiI)
    change value g _ ∈ˢ value (graph J _) _ at h
    rw [value_graph_on J _ (function_value_mem hi.1 hiI), bijection_value_inverse he hiI] at h
    exact h
  apply equinumerous_of_inverse T S hT hS
  · intro f hf
    have hF := indexedProduct_function hf
    have hST := indexedProduct_function (hS _ (hT _ hf))
    apply function_ext hST.1 hF.1 (hST.2.1.trans hF.2.1.symm)
    intro i hiD
    have hiI := hST.2.1 ▸ hiD
    change value (graph I _) i = _
    rw [value_graph_on I _ hiI]
    change value (graph J _) _ = _
    rw [value_graph_on J _ (function_value_mem hi.1 hiI), bijection_value_inverse he hiI]
  · intro g hg
    have hG := indexedProduct_function hg
    have hTS := indexedProduct_function (hT _ (hS _ hg))
    apply function_ext hTS.1 hG.1 (hTS.2.1.trans hG.2.1.symm)
    intro j hjD
    have hjJ := hTS.2.1 ▸ hjD
    change value (graph J _) j = _
    rw [value_graph_on J _ hjJ]
    change value (graph I _) _ = _
    rw [value_graph_on I _ (function_value_mem he.1 hjJ), bijection_inverse_value he hjJ]

/-- **Source:** Jech, Chapter 5, subproducts used in Exercises 5.13 and 5.16, p.60.
**Statement:** A product on injectively selected coordinates injects into the whole product when every whole-product fibre is nonempty.
**Proof:** Extend each smaller tuple by a fixed whole-product tuple outside the index injection's range; evaluation on selected coordinates recovers it.
**Formalization:** The inverse index graph is used only on its exact range, and AC supplies one default tuple. -/
theorem indexedProduct_pullback_le (hAC : AxiomOfChoice V) {I J F e : V}
    (he : IsInjectionFrom e J I) (hne : ∀ i, i ∈ˢ I → value F i ≠ empty) :
    CardinalLE (indexedProduct J (graph J (fun j => value F (value e j))))
      (indexedProduct I F) := by
  classical
  let G := graph J (fun j => value F (value e j))
  obtain ⟨d, hd⟩ := indexedProduct_nonempty hAC hne
  have hi := inverse_isBijectionFrom he.toRange
  let T := fun g => graph I (fun i => if i ∈ˢ ran e then
    value g (value (Jech.Chapter01.inverse e) i) else value d i)
  refine ⟨graph (indexedProduct J G) T, graph_isInjectionFrom ?_ ?_⟩
  · intro g hg
    apply graph_mem_indexedProduct
    intro i hiI
    by_cases hir : i ∈ˢ ran e
    · rw [ite_eq_left hir]
      have h := (mem_indexedProduct.mp hg).2.2 _ (function_value_mem hi.1 hir)
      change value g _ ∈ˢ value (graph J _) _ at h
      rw [value_graph_on J _ (function_value_mem hi.1 hir),
        bijection_value_inverse he.toRange hir] at h
      exact h
    · rw [ite_eq_right hir]
      exact (mem_indexedProduct.mp hd).2.2 i hiI
  · intro f g hf hg hfg
    have hF := indexedProduct_function hf
    have hG := indexedProduct_function hg
    apply function_ext hF.1 hG.1 (hF.2.1.trans hG.2.1.symm)
    intro j hjD
    have hjJ := hF.2.1 ▸ hjD
    have hv := congrArg (fun t => value t (value e j)) hfg
    change value (graph I _) (value e j) = value (graph I _) (value e j) at hv
    rw [value_graph_on I _ (function_value_mem he.1 hjJ),
      value_graph_on I _ (function_value_mem he.1 hjJ),
      ite_eq_left (function_value_mem he.toRange.1 hjJ),
      ite_eq_left (function_value_mem he.toRange.1 hjJ),
      bijection_inverse_value he.toRange hjJ] at hv
    exact hv

end Jech.Chapter05
