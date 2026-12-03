import Jech.Chapter05.IndexedCardinals

/-!
# Rearranging indexed cardinal operations

## A function on a disjoint sum is a family of functions

To specify a function on the tagged sum of sets $X_i$, specify its
restriction to each tagged fibre. Conversely, the separate functions
combine into one function on the tagged sum, because every input
already records its index. This proves

$$\kappa^{\sum_i\lambda_i}=\prod_i\kappa^{\lambda_i}.$$

There is a related interchange of two independent sets of coordinates:

$$\left(\prod_i\kappa_i\right)^\lambda
=\prod_i\kappa_i^\lambda.$$

On either side an element specifies a fibre value at every pair
$(i,a)$ of an index and an exponent coordinate. The two descriptions
merely group those coordinates in different orders.

<details class="proof" markdown="1">
<summary>The internal currying bijections</summary>

For a function $f$ on a tagged sum, its $i$th component is the graph
$x\mapsto f(i,x)$. Recombine a family $g$ of such components by
$(i,x)\mapsto g(i)(x)$. Evaluating at every actual domain member
proves the inverse equations by graph extensionality.

For the second law, interchange the two function arguments:
$f(a)(i)$ becomes $g(i)(a)$. Every row and the outer family are
actual internal graphs. These carrier bijections themselves need no
Choice. Choice enters when arbitrary carrier sizes are replaced
simultaneously by their canonical cardinal representatives.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, exponentiation over indexed sums, p.53.
**Statement:** Functions on a tagged indexed sum are equinumerous with families of functions on the individual fibres.
**Proof:** Restrict to each tagged fibre and recombine by pair evaluation.
**Formalization:** Both the component functions and the outer transported families are actual internal graphs. -/
theorem power_indexedSum_equinumerous (A I F : V) :
    EquinumerousSets (functionSet (indexedSum I F) A)
      (indexedProduct I (graph I (fun i => functionSet (value F i) A))) := by
  let P := graph I (fun i => functionSet (value F i) A)
  let T := fun f => graph I (fun i => graph (value F i) (fun x => value f (kpair i x)))
  let S := fun g => graph (indexedSum I F) (fun p => value (value g (pairFirst p)) (pairSecond p))
  have hT : ∀ f, f ∈ˢ functionSet (indexedSum I F) A → T f ∈ˢ indexedProduct I P := by
    intro f hf
    apply graph_mem_indexedProduct
    intro i hi
    change graph (value F i) _ ∈ˢ value (graph I _) i
    rw [value_graph_on I _ hi]
    exact mem_functionSet.mpr (graph_isFunctionFrom
      (fun x hx => function_value_mem (mem_functionSet.mp hf) (kpair_mem_indexedSum.mpr ⟨hi, hx⟩)))
  have hS : ∀ g, g ∈ˢ indexedProduct I P → S g ∈ˢ functionSet (indexedSum I F) A := by
    intro g hg
    apply mem_functionSet.mpr
    apply graph_isFunctionFrom
    intro p hp
    obtain ⟨i, hi, x, hx, rfl⟩ := mem_indexedSum.mp hp
    simp only [pairFirst_kpair, pairSecond_kpair]
    have hgi := (mem_indexedProduct.mp hg).2.2 i hi
    change value g i ∈ˢ value (graph I _) i at hgi
    rw [value_graph_on I _ hi] at hgi
    exact function_value_mem (mem_functionSet.mp hgi) hx
  apply equinumerous_of_inverse T S hT hS
  · intro f hf
    have hF := mem_functionSet.mp hf
    have hST := mem_functionSet.mp (hS _ (hT _ hf))
    apply function_ext hST.1 hF.1 (hST.2.1.trans hF.2.1.symm)
    intro p hp
    obtain ⟨i, hi, x, hx, rfl⟩ := mem_indexedSum.mp (hST.2.1 ▸ hp)
    change value (graph (indexedSum I F) _) (kpair i x) = _
    rw [value_graph_on _ _ (kpair_mem_indexedSum.mpr ⟨hi, hx⟩), pairFirst_kpair, pairSecond_kpair]
    change value (value (graph I _) i) x = _
    rw [value_graph_on I _ hi, value_graph_on (value F i) _ hx]
  · intro g hg
    have hG := indexedProduct_function hg
    have hTS := indexedProduct_function (hT _ (hS _ hg))
    apply function_ext hTS.1 hG.1 (hTS.2.1.trans hG.2.1.symm)
    intro i hi
    have hiI := hTS.2.1 ▸ hi
    have hgi := (mem_indexedProduct.mp hg).2.2 i hiI
    change value g i ∈ˢ value (graph I _) i at hgi
    rw [value_graph_on I _ hiI] at hgi
    have hgiF := mem_functionSet.mp hgi
    change value (graph I _) i = value g i
    rw [value_graph_on I _ hiI]
    apply function_ext (graph_isFunction _ _) hgiF.1 ((dom_graph _ _).trans hgiF.2.1.symm)
    intro x hx
    have hxF : x ∈ˢ value F i := by simpa only [dom_graph] using hx
    rw [value_graph_on _ _ hxF]
    change value (graph (indexedSum I F) _) (kpair i x) = _
    rw [value_graph_on _ _ (kpair_mem_indexedSum.mpr ⟨hiI, hxF⟩), pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 5, common-exponent product law, p.53.
**Statement:** A function into an indexed product is equinumerous with an indexed family of functions into the fibres.
**Proof:** Interchange the exponent coordinate and the family index in both directions.
**Formalization:** The internal coordinate graphs are built on their exact domains. -/
theorem power_indexedProduct_equinumerous (A I F : V) :
    EquinumerousSets (functionSet A (indexedProduct I F))
      (indexedProduct I (graph I (fun i => functionSet A (value F i)))) := by
  let P := graph I (fun i => functionSet A (value F i))
  let T := fun f => graph I (fun i => graph A (fun a => value (value f a) i))
  let S := fun g => graph A (fun a => graph I (fun i => value (value g i) a))
  have hT : ∀ f, f ∈ˢ functionSet A (indexedProduct I F) → T f ∈ˢ indexedProduct I P := by
    intro f hf
    apply graph_mem_indexedProduct
    intro i hi
    change graph A _ ∈ˢ value (graph I _) i
    rw [value_graph_on I _ hi]
    apply mem_functionSet.mpr
    apply graph_isFunctionFrom
    intro a ha
    exact (mem_indexedProduct.mp (function_value_mem (mem_functionSet.mp hf) ha)).2.2 i hi
  have hS : ∀ g, g ∈ˢ indexedProduct I P → S g ∈ˢ functionSet A (indexedProduct I F) := by
    intro g hg
    apply mem_functionSet.mpr
    apply graph_isFunctionFrom
    intro a ha
    apply graph_mem_indexedProduct
    intro i hi
    have hgi := (mem_indexedProduct.mp hg).2.2 i hi
    change value g i ∈ˢ value (graph I _) i at hgi
    rw [value_graph_on I _ hi] at hgi
    exact function_value_mem (mem_functionSet.mp hgi) ha
  apply equinumerous_of_inverse T S hT hS
  · intro f hf
    have hF := mem_functionSet.mp hf
    have hST := mem_functionSet.mp (hS _ (hT _ hf))
    apply function_ext hST.1 hF.1 (hST.2.1.trans hF.2.1.symm)
    intro a ha
    have haA := hST.2.1 ▸ ha
    have hfa := indexedProduct_function (function_value_mem hF haA)
    change value (graph A _) a = value f a
    rw [value_graph_on A _ haA]
    apply function_ext (graph_isFunction _ _) hfa.1 ((dom_graph _ _).trans hfa.2.1.symm)
    intro i hi
    have hiI : i ∈ˢ I := by simpa only [dom_graph] using hi
    rw [value_graph_on I _ hiI]
    change value (value (graph I _) i) a = _
    rw [value_graph_on I _ hiI, value_graph_on A _ haA]
  · intro g hg
    have hG := indexedProduct_function hg
    have hTS := indexedProduct_function (hT _ (hS _ hg))
    apply function_ext hTS.1 hG.1 (hTS.2.1.trans hG.2.1.symm)
    intro i hi
    have hiI := hTS.2.1 ▸ hi
    have hgi := (mem_indexedProduct.mp hg).2.2 i hiI
    change value g i ∈ˢ value (graph I _) i at hgi
    rw [value_graph_on I _ hiI] at hgi
    have hgiF := mem_functionSet.mp hgi
    change value (graph I _) i = value g i
    rw [value_graph_on I _ hiI]
    apply function_ext (graph_isFunction _ _) hgiF.1 ((dom_graph _ _).trans hgiF.2.1.symm)
    intro a ha
    have haA : a ∈ˢ A := by simpa only [dom_graph] using ha
    rw [value_graph_on A _ haA]
    change value (value (graph A _) a) i = _
    rw [value_graph_on A _ haA, value_graph_on I _ hiI]

/-- **Source:** Jech, Chapter 5, exponentiation over an indexed cardinal sum, p.53.
**Statement:** A power whose exponent is an indexed cardinal sum equals the indexed product of the fibre powers.
**Proof:** Use the carrier currying bijection and replace each function-space fibre by its cardinal representative.
**Formalization:** The simultaneous replacement uses the explicit AC premise through the proved invariance theorem. -/
theorem cardinalPow_indexedSum (hAC : AxiomOfChoice V) (A I F : V) :
    cardinalPow hAC A (indexedCardinalSum hAC I F) =
      indexedCardinalProduct hAC I (graph I (fun i => cardinalPow hAC A (value F i))) := by
  change cardinalPow hAC A (cardinality hAC (indexedSum I F)) = _
  rw [cardinalPow_cardinality_exponent]
  apply cardinality_congr hAC
  apply (power_indexedSum_equinumerous A I F).trans
  apply indexedProduct_congr hAC
  intro i hi
  rw [value_graph_on I _ hi, value_graph_on I _ hi]
  exact cardinality_equinumerous hAC _

/-- **Source:** Jech, Chapter 5, product of common powers, p.53.
**Statement:** An indexed cardinal product raised to an exponent equals the product of all fibre powers with that exponent.
**Proof:** Interchange the coordinates, then normalize the individual fibre function sets.
**Formalization:** The cardinal representative of the whole product is transported explicitly before currying. -/
theorem cardinalPow_indexedProduct (hAC : AxiomOfChoice V) (A I F : V) :
    cardinalPow hAC (indexedCardinalProduct hAC I F) A =
      indexedCardinalProduct hAC I (graph I (fun i => cardinalPow hAC (value F i) A)) := by
  change cardinalPow hAC (cardinality hAC (indexedProduct I F)) A = _
  rw [cardinalPow_cardinality_base]
  apply cardinality_congr hAC
  apply (power_indexedProduct_equinumerous A I F).trans
  apply indexedProduct_congr hAC
  intro i hi
  rw [value_graph_on I _ hi, value_graph_on I _ hi]
  exact cardinality_equinumerous hAC _

/-!
## Equation (5.16): regrouping a product along a partition

Suppose the index set is a disjoint union $I=\bigcup_{j\in J}A_j$.
A tuple on $I$ can be restricted to every block $A_j$. Conversely,
these block tuples combine into one tuple because each index belongs
to exactly one block. Therefore

$$\prod_{i\in I}\kappa_i
=\prod_{j\in J}\left(\prod_{i\in A_j}\kappa_i\right).$$

Empty blocks cause no difficulty: their tuples are the unique empty
function. The construction does not need to choose a block for each
index arbitrarily. The set of blocks containing an index has exactly
one index member, and its union gives that unique member canonically.

<details class="proof" markdown="1">
<summary>Regrouping and recombination</summary>

For each $i\in I$, separate the block indices $j$ satisfying
$i\in A_j$. Covering makes this set nonempty, while disjointness
makes it a singleton. Its union is the unique block index.
The forward map records the graph of the old values on each block;
the reverse map evaluates the tuple for the unique block containing
the input. Pointwise graph evaluation proves both inverse identities.

</details>
-/

/-- **Source:** Jech, Chapter 5, regrouping products in equation (5.16), p.53.
**Statement:** A product over a disjoint union of index blocks is equinumerous with the iterated product over those blocks.
**Proof:** Restrict to blocks and recombine using the unique containing block for each index.
**Formalization:** The block locator is bounded singleton-union selection, so this carrier bijection uses no additional AC. -/
theorem indexedProduct_regroup {I J P F : V} (hcover : indexedUnion J P = I)
    (hdisj : ∀ j, j ∈ˢ J → ∀ k, k ∈ˢ J → j ≠ k → DisjointSets (value P j) (value P k)) :
    EquinumerousSets (indexedProduct I F)
      (indexedProduct J (graph J (fun j => indexedProduct (value P j) F))) := by
  let owner := fun i => sUnion (sep J (fun j => i ∈ˢ value P j))
  have howner : ∀ j, j ∈ˢ J → ∀ i, i ∈ˢ value P j → owner i = j := by
    intro j hj i hij
    have he : sep J (fun k => i ∈ˢ value P k) = sing j := by
      apply ext
      intro k
      constructor
      · intro hk
        obtain ⟨hk, hik⟩ := mem_sep.mp hk
        apply mem_sing.mpr
        apply Classical.byContradiction
        intro hne
        exact hdisj k hk j hj hne i hik hij
      · intro hk
        have he := mem_sing.mp hk
        subst k
        exact mem_sep.mpr ⟨hj, hij⟩
    exact (congrArg sUnion he).trans (sUnion_sing j)
  have hpart : ∀ j, j ∈ˢ J → value P j ⊆ˢ I := by
    intro j hj i hi
    rw [← hcover]
    exact mem_indexedUnion.mpr ⟨j, hj, hi⟩
  have hloc : ∀ i, i ∈ˢ I → owner i ∈ˢ J ∧ i ∈ˢ value P (owner i) := by
    intro i hi
    rw [← hcover] at hi
    obtain ⟨j, hj, hij⟩ := mem_indexedUnion.mp hi
    rw [howner j hj i hij]
    exact ⟨hj, hij⟩
  let Q := graph J (fun j => indexedProduct (value P j) F)
  let T := fun f => graph J (fun j => graph (value P j) (value f))
  let S := fun g => graph I (fun i => value (value g (owner i)) i)
  have hT : ∀ f, f ∈ˢ indexedProduct I F → T f ∈ˢ indexedProduct J Q := by
    intro f hf
    apply graph_mem_indexedProduct
    intro j hj
    change graph (value P j) _ ∈ˢ value (graph J _) j
    rw [value_graph_on J _ hj]
    exact graph_mem_indexedProduct
      (fun i hi => (mem_indexedProduct.mp hf).2.2 i (hpart j hj i hi))
  have hS : ∀ g, g ∈ˢ indexedProduct J Q → S g ∈ˢ indexedProduct I F := by
    intro g hg
    apply graph_mem_indexedProduct
    intro i hi
    have hji := hloc i hi
    have hgj := (mem_indexedProduct.mp hg).2.2 (owner i) hji.1
    change value g (owner i) ∈ˢ value (graph J _) (owner i) at hgj
    rw [value_graph_on J _ hji.1] at hgj
    exact (mem_indexedProduct.mp hgj).2.2 i hji.2
  apply equinumerous_of_inverse T S hT hS
  · intro f hf
    have hF := indexedProduct_function hf
    have hST := indexedProduct_function (hS _ (hT _ hf))
    apply function_ext hST.1 hF.1 (hST.2.1.trans hF.2.1.symm)
    intro i hi
    have hiI := hST.2.1 ▸ hi
    have hji := hloc i hiI
    change value (graph I _) i = _
    rw [value_graph_on I _ hiI]
    change value (value (graph J _) (owner i)) i = _
    rw [value_graph_on J _ hji.1, value_graph_on _ _ hji.2]
  · intro g hg
    have hG := indexedProduct_function hg
    have hTS := indexedProduct_function (hT _ (hS _ hg))
    apply function_ext hTS.1 hG.1 (hTS.2.1.trans hG.2.1.symm)
    intro j hj
    have hjJ := hTS.2.1 ▸ hj
    have hgj := (mem_indexedProduct.mp hg).2.2 j hjJ
    change value g j ∈ˢ value (graph J _) j at hgj
    rw [value_graph_on J _ hjJ] at hgj
    have hgF := indexedProduct_function hgj
    change value (graph J _) j = value g j
    rw [value_graph_on J _ hjJ]
    apply function_ext (graph_isFunction _ _) hgF.1 ((dom_graph _ _).trans hgF.2.1.symm)
    intro i hi
    have hij : i ∈ˢ value P j := by simpa only [dom_graph] using hi
    rw [value_graph_on _ _ hij]
    change value (graph I _) i = _
    rw [value_graph_on I _ (hpart j hjJ i hij), howner j hjJ i hij]

/-- **Source:** Jech, Chapter 5, equation (5.16), p.53.
**Statement:** Regrouping an indexed cardinal product along disjoint index blocks preserves its cardinal value.
**Proof:** Apply the block-tuple bijection and normalize each inner product fibre simultaneously.
**Formalization:** Covers empty index sets and empty blocks under the established product convention. -/
theorem indexedCardinalProduct_regroup (hAC : AxiomOfChoice V) {I J P F : V}
    (hcover : indexedUnion J P = I)
    (hdisj : ∀ j, j ∈ˢ J → ∀ k, k ∈ˢ J → j ≠ k → DisjointSets (value P j) (value P k)) :
    indexedCardinalProduct hAC I F =
      indexedCardinalProduct hAC J (graph J (fun j => indexedCardinalProduct hAC (value P j) F)) := by
  apply cardinality_congr hAC
  apply (indexedProduct_regroup hcover hdisj).trans
  apply indexedProduct_congr hAC
  intro j hj
  rw [value_graph_on J _ hj, value_graph_on J _ hj]
  exact cardinality_equinumerous hAC _

end Jech.Chapter05
