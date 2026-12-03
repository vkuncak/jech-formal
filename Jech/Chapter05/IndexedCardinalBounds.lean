import Jech.Chapter05.IndexedCardinalLaws

/-!
# Evaluating infinite sums and increasing products

## Coordinatewise bounds

An injection in every fibre induces an injection of sums and products,
provided the fibre injections are selected together. As for bijections,
all candidate graphs fit in one bounded power set, and the explicit
Choice premise supplies the internal selecting family.

Every summand injects into its sum by retaining its tag. A factor
injects into a nonempty product by varying that coordinate and keeping
the others at one fixed product tuple. These elementary comparisons
will bound the supremum of the factors by the size of the whole
construction.

<details class="proof" markdown="1">
<summary>Simultaneous injections and one-coordinate variation</summary>

Select fibre injections inside the power set of the product of the
two family unions. Apply each injection at its own coordinate.
Equality of transported tuples implies equality at every original
coordinate, and hence equality of the internal function graphs.
For a single-factor injection, first obtain one product tuple from
nonempty fibres, then overwrite the selected coordinate. Evaluation
at that coordinate recovers the varying input.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, coordinatewise cardinal-product bounds, pp.53–54.
**Statement:** Fibrewise injections admit one internal family of injection graphs under AC.
**Proof:** Bound all candidate graphs in a common product power set and apply simultaneous selection.
**Formalization:** Every selected value is an actual injection with the stated exact source.
**Axiom note:** The simultaneous selection uses the explicit AC premise. -/
theorem choose_fibre_injections (hAC : AxiomOfChoice V) {I F G : V}
    (h : ∀ i, i ∈ˢ I → CardinalLE (value F i) (value G i)) :
    ∃ B, IsFunctionFrom B I (power (prod (indexedUnion I F) (indexedUnion I G))) ∧
      ∀ i, i ∈ˢ I → IsInjectionFrom (value B i) (value F i) (value G i) := by
  apply hAC.select I (power (prod (indexedUnion I F) (indexedUnion I G)))
    (fun i b => IsInjectionFrom b (value F i) (value G i))
  intro i hi
  obtain ⟨b, hb⟩ := h i hi
  refine ⟨b, mem_power.mpr ?_, hb⟩
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp (function_subset_prod hb.1 p hp)
  exact kpair_mem_prod.mpr ⟨mem_indexedUnion.mpr ⟨i, hi, hx⟩,
    mem_indexedUnion.mpr ⟨i, hi, hy⟩⟩

/-- **Source:** Jech, Chapter 5, monotonicity of indexed products, pp.53–54.
**Statement:** Pointwise cardinal comparison of fibres gives cardinal comparison of their products under AC.
**Proof:** Select fibre injections and apply them coordinatewise; evaluation and fibre injectivity recover the old tuple.
**Formalization:** The induced injection is an actual graph of actual tuple graphs. -/
theorem indexedProduct_cardinalLE (hAC : AxiomOfChoice V) {I F G : V}
    (h : ∀ i, i ∈ˢ I → CardinalLE (value F i) (value G i)) :
    CardinalLE (indexedProduct I F) (indexedProduct I G) := by
  obtain ⟨B, _, hB⟩ := choose_fibre_injections hAC h
  let T := fun f => graph I (fun i => value (value B i) (value f i))
  refine ⟨graph (indexedProduct I F) T, graph_isInjectionFrom ?_ ?_⟩
  · intro f hf
    exact graph_mem_indexedProduct (fun i hi => function_value_mem (hB i hi).1
      ((mem_indexedProduct.mp hf).2.2 i hi))
  · intro f g hf hg he
    have hF := indexedProduct_function hf
    have hG := indexedProduct_function hg
    apply function_ext hF.1 hG.1 (hF.2.1.trans hG.2.1.symm)
    intro i hi
    have hiI := hF.2.1 ▸ hi
    have hv := congrArg (fun t => value t i) he
    change value (graph I _) i = value (graph I _) i at hv
    rw [value_graph_on I _ hiI, value_graph_on I _ hiI] at hv
    exact (hB i hiI).value_injective ((mem_indexedProduct.mp hf).2.2 i hiI)
      ((mem_indexedProduct.mp hg).2.2 i hiI) hv

/-- **Source:** Jech, Chapter 5, monotonicity of indexed sums, pp.52–54.
**Statement:** Pointwise cardinal comparison of fibres gives cardinal comparison of their tagged sums under AC.
**Proof:** Select the injections, retain the tag, and apply the corresponding fibre map.
**Formalization:** The pair tag prevents collisions between different indices. -/
theorem indexedSum_cardinalLE (hAC : AxiomOfChoice V) {I F G : V}
    (h : ∀ i, i ∈ˢ I → CardinalLE (value F i) (value G i)) :
    CardinalLE (indexedSum I F) (indexedSum I G) := by
  obtain ⟨B, _, hB⟩ := choose_fibre_injections hAC h
  let T := fun p => kpair (pairFirst p) (value (value B (pairFirst p)) (pairSecond p))
  refine ⟨graph (indexedSum I F) T, graph_isInjectionFrom ?_ ?_⟩
  · intro p hp
    obtain ⟨i, hi, x, hx, rfl⟩ := mem_indexedSum.mp hp
    simp only [T, pairFirst_kpair, pairSecond_kpair]
    exact kpair_mem_indexedSum.mpr ⟨hi, function_value_mem (hB i hi).1 hx⟩
  · intro p q hp hq he
    obtain ⟨i, hi, x, hx, rfl⟩ := mem_indexedSum.mp hp
    obtain ⟨j, hj, y, hy, rfl⟩ := mem_indexedSum.mp hq
    simp only [T, pairFirst_kpair, pairSecond_kpair] at he
    have hp := kpair_inj he
    cases hp.1
    exact congrArg (kpair i) ((hB i hi).value_injective hx hy hp.2)

/-- **Source:** Jech, Chapter 5, each summand bounds the sum from below, p.52.
**Statement:** Every indexed fibre injects into its tagged sum.
**Proof:** Pair every fibre member with its fixed index.
**Formalization:** Requires only the actual index membership and no Choice. -/
theorem indexedSum_factor_le {I F i : V} (hi : i ∈ˢ I) :
    CardinalLE (value F i) (indexedSum I F) :=
  ⟨graph (value F i) (kpair i), graph_isInjectionFrom
    (fun _ hx => kpair_mem_indexedSum.mpr ⟨hi, hx⟩)
    (fun _ _ _ _ he => (kpair_inj he).2)⟩

/-- **Source:** Jech, Chapter 5, a product of nonzero factors bounds each factor, p.54.
**Statement:** Each fibre injects into the product of a nonempty indexed family under AC.
**Proof:** Fix one product tuple and vary only the specified coordinate.
**Formalization:** The varying tuples and the injection between carriers are actual internal graphs. -/
theorem indexedProduct_factor_le (hAC : AxiomOfChoice V) {I F i : V}
    (hne : ∀ j, j ∈ˢ I → value F j ≠ empty) (hi : i ∈ˢ I) :
    CardinalLE (value F i) (indexedProduct I F) := by
  classical
  obtain ⟨d, hd⟩ := indexedProduct_nonempty hAC hne
  let T := fun x => graph I (fun j => if j = i then x else value d j)
  refine ⟨graph (value F i) T, graph_isInjectionFrom ?_ ?_⟩
  · intro x hx
    apply graph_mem_indexedProduct
    intro j hj
    by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl]
      exact hx
    · rw [ite_eq_right hji]
      exact (mem_indexedProduct.mp hd).2.2 j hj
  · intro x y _ _ he
    have h := congrArg (fun f => value f i) he
    change value (graph I _) i = value (graph I _) i at h
    rwa [value_graph_on I _ hi, value_graph_on I _ hi, ite_eq_left rfl, ite_eq_left rfl] at h

/-- **Source:** Jech, Chapter 5, upper bound in Lemma 5.9, p.54.
**Statement:** The indexed product injects into the constant function set over the family union.
**Proof:** Every product tuple already belongs to that bounding function set.
**Formalization:** This injection is literal carrier inclusion and uses no Choice. -/
theorem indexedProduct_le_power_union (I F : V) :
    CardinalLE (indexedProduct I F) (cardinalPowerCarrier (indexedUnion I F) I) :=
  cardinalLE_of_subset sep_subset

/-!
## Lemma 5.8: the sum of nonzero cardinals

**Statement.** If $\lambda$ is an infinite cardinal and every
$\kappa_i$ for $i<\lambda$ is nonzero, then

$$\sum_{i<\lambda}\kappa_i
=\lambda\cdot\sup_{i<\lambda}\kappa_i.$$

The supremum is the union of the cardinal fibres. The sum is bounded
above by the Cartesian product of the index cardinal and that union.
In the opposite direction, every nonzero fibre contains zero, so the
index set injects into the sum. Each fibre also injects into it, hence
its cardinality bounds their supremum. The sum is therefore infinite
and large enough to absorb the product of these two lower bounds.

<details class="proof" markdown="1">
<summary>The two inequalities</summary>

Write $K=\sup_i\kappa_i$ and $s=|\coprod_i\kappa_i|$.
The pair inclusion gives $s\leq|\lambda\times K|$.
The maps $i\mapsto(i,0)$ and $x\mapsto(i,x)$ give
$\lambda\leq s$ and $\kappa_i\leq s$. Since the fibres and
$s$ are cardinal ordinals, their union satisfies $K\leq s$.
The infinite-square theorem then gives
$|\lambda\times K|\leq s\cdot s=s$. Cantor–Bernstein and
cardinal representative uniqueness complete the equality.

</details>
-/

/-- **Source:** Jech, Chapter 5, supremum of the cardinal fibres in Lemma 5.8, p.52.
**Statement:** The indexed union of a family of cardinal ordinals is a cardinal.
**Proof:** It is the union of the Replacement image of those cardinals.
**Formalization:** The supremum is an actual internal union, including an empty family. -/
theorem indexedUnion_isCardinal {I F : V} (hF : ∀ i, i ∈ˢ I → IsCardinal (value F i)) :
    IsCardinal (indexedUnion I F) := by
  apply cardinal_sup
  intro k hk
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
  exact hF i hi

/-- **Source:** Jech, Chapter 5, Lemma 5.8 and equation (5.13), p.52.
**Statement:** A sum of nonzero cardinal fibres indexed by an infinite cardinal equals the index cardinal times the fibre supremum.
**Proof:** Bound the tagged sum by the product, and bound both product factors by the infinite cardinality of the tagged sum.
**Formalization:** Nonzero fibres and infinitude of the index are both explicit. -/
theorem indexedCardinalSum_eq_product_sup (hAC : AxiomOfChoice V) {l F : V}
    (hl : IsCardinal l) (hω : (omega : V) ⊆ˢ l)
    (hF : ∀ i, i ∈ˢ l → IsCardinal (value F i))
    (hne : ∀ i, i ∈ˢ l → value F i ≠ empty) :
    indexedCardinalSum hAC l F = cardinalMul hAC l (indexedUnion l F) := by
  let s := indexedCardinalSum hAC l F
  have hs : IsCardinal s := cardinality_isCardinal hAC _
  have he : EquinumerousSets (indexedSum l F) s := cardinality_equinumerous hAC _
  have hls : l ⊆ˢ s := by
    apply (cardinalLE_iff_subset_of_cardinals hl hs).mp
    apply CardinalLE.trans (B := indexedSum l F) _ he.cardinalLE
    refine ⟨graph l (fun i => kpair i empty), graph_isInjectionFrom ?_ ?_⟩
    · intro i hi
      exact kpair_mem_indexedSum.mpr ⟨hi, (hF i hi).ordinal.zero_mem_iff.mpr (hne i hi)⟩
    · intro i j _ _ hij
      exact (kpair_inj hij).1
  have hKs : indexedUnion l F ⊆ˢ s := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := mem_indexedUnion.mp hx
    have hFi : value F i ⊆ˢ s := (cardinalLE_iff_subset_of_cardinals (hF i hi) hs).mp
      ((indexedSum_factor_le hi).trans he.cardinalLE)
    exact hFi x hx
  have hupper : CardinalLE (indexedSum l F) (prod l (indexedUnion l F)) := by
    apply cardinalLE_of_subset
    intro p hp
    obtain ⟨i, hi, x, hx, rfl⟩ := mem_indexedSum.mp hp
    exact kpair_mem_prod.mpr ⟨hi, mem_indexedUnion.mpr ⟨i, hi, hx⟩⟩
  have hlower : CardinalLE (prod l (indexedUnion l F)) (indexedSum l F) :=
    (cardinalProduct_le_infinite_cardinal hs (Subset.trans hω hls)
      (cardinalLE_of_subset hls) (cardinalLE_of_subset hKs)).trans he.symm.cardinalLE
  exact cardinality_congr hAC (cantor_bernstein hupper hlower)

/-- **Source:** Jech, Chapter 5, simplification following Lemma 5.8, p.53.
**Statement:** If the fibre supremum also bounds the infinite index cardinal, the cardinal sum equals that supremum.
**Proof:** Apply Lemma 5.8 and collapse the product of two infinite cardinals to the larger one.
**Formalization:** The comparison with the supremum is an explicit inclusion. -/
theorem indexedCardinalSum_eq_sup (hAC : AxiomOfChoice V) {l F : V}
    (hl : IsCardinal l) (hω : (omega : V) ⊆ˢ l)
    (hF : ∀ i, i ∈ˢ l → IsCardinal (value F i))
    (hne : ∀ i, i ∈ˢ l → value F i ≠ empty) (hle : l ⊆ˢ indexedUnion l F) :
    indexedCardinalSum hAC l F = indexedUnion l F := by
  rw [indexedCardinalSum_eq_product_sup hAC hl hω hF hne]
  have h := (infinite_cardinalAdd_cardinalMul hAC hl (indexedUnion_isCardinal hF)
    hω (Subset.trans hω hle)).2
  rwa [ordinalMax_eq_right hle] at h

/-!
## Equation (5.18): many cofinal blocks

An infinite cardinal $\lambda$ can be partitioned into $\lambda$
disjoint blocks, each of size $\lambda$. Use the canonical pairing
map from Chapter 3 and set

$$A_j=\{\Gamma(i,j):i<\lambda\}\qquad(j<\lambda).$$

The pairing map is a bijection from $\lambda\times\lambda$
onto $\lambda$. Its columns are disjoint, cover the target, and
each column is equinumerous with $\lambda$. Such a column is
unbounded in $\lambda$: a bounded column of that size would inject
the cardinal into a smaller ordinal, contradicting initiality.

<details class="proof" markdown="1">
<summary>The canonical partition and cofinality of its blocks</summary>

Restrict the canonical pairing graph to one column. Injectivity of
the pairing identifies equal first coordinates, while the image
definition gives surjectivity onto the column. Different columns
cannot meet because pairing injectivity also identifies their second
coordinates. Surjectivity of the full pairing proves that the union
of the columns is $\lambda$.

If a column contained no point at or above a given $i<\lambda$,
it would be a subset of $i$. Its bijection with $\lambda$ would
then give the prohibited injection $\lambda\to i$.

</details>
-/

/-- **Source:** Jech, Chapter 5, canonical partition in equation (5.18), p.54.
**Definition:** A partition block is one column of the actual canonical pairing assignment on an infinite cardinal square.
**Rationale:** Each column will have the full cardinal size while remaining disjoint from the other columns.
**Formalization:** Replacement over the internal cardinal forms every column set. -/
noncomputable def cardinalPartitionColumn (l j : V) : V :=
  image (fun i => canonicalGamma (kpair i j)) l

/-- **Source:** Jech, Chapter 5, the blocks in equation (5.18), p.54.
**Statement:** Each canonical column at an index below an infinite cardinal is a subset of that cardinal.
**Proof:** The canonical square type of an infinite cardinal equals the cardinal itself.
**Formalization:** Uses the actual Gamma assignment proved in Chapter 3. -/
theorem cardinalPartitionColumn_subset {l j : V} (hl : IsCardinal l)
    (hω : (omega : V) ⊆ˢ l) (hj : j ∈ˢ l) : cardinalPartitionColumn l j ⊆ˢ l := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  have h := canonicalGamma_mem_squareType hl.ordinal (kpair_mem_prod.mpr ⟨hi, hj⟩)
  rwa [canonicalSquareType_infinite_cardinal hl hω] at h

/-- **Source:** Jech, Chapter 5, sizes of the blocks in equation (5.18), p.54.
**Statement:** Each canonical column is equinumerous with its infinite index cardinal.
**Proof:** The restricted column pairing is an injective graph onto the defining image.
**Formalization:** Supplies an actual internal bijection, rather than an ambient type equivalence. -/
theorem cardinalPartitionColumn_equinumerous {l j : V} (hl : IsCardinal l) (hj : j ∈ˢ l) :
    EquinumerousSets l (cardinalPartitionColumn l j) := by
  refine ⟨graph l (fun i => canonicalGamma (kpair i j)), graph_isBijectionFrom
    (fun i hi => mem_image.mpr ⟨i, hi, rfl⟩) ?_ ?_⟩
  · intro i k hi hk he
    exact (kpair_inj (canonicalGamma_injective
      (isOrdinalPair_kpair (hl.ordinal.mem hi) (hl.ordinal.mem hj))
      (isOrdinalPair_kpair (hl.ordinal.mem hk) (hl.ordinal.mem hj)) he)).1
  · intro x hx
    obtain ⟨i, hi, he⟩ := mem_image.mp hx
    exact ⟨i, hi, he.symm⟩

/-- **Source:** Jech, Chapter 5, disjointness in equation (5.18), p.54.
**Statement:** Different canonical columns below a cardinal are disjoint.
**Proof:** A common pairing value would identify both second coordinates.
**Formalization:** Disjointness refers to actual members of the column sets. -/
theorem cardinalPartitionColumn_disjoint {l j k : V} (hl : IsCardinal l)
    (hj : j ∈ˢ l) (hk : k ∈ˢ l) (hne : j ≠ k) :
    DisjointSets (cardinalPartitionColumn l j) (cardinalPartitionColumn l k) := by
  intro x hxj hxk
  obtain ⟨i, hi, hej⟩ := mem_image.mp hxj
  obtain ⟨a, ha, hek⟩ := mem_image.mp hxk
  apply hne
  exact (kpair_inj (canonicalGamma_injective
    (isOrdinalPair_kpair (hl.ordinal.mem hi) (hl.ordinal.mem hj))
    (isOrdinalPair_kpair (hl.ordinal.mem ha) (hl.ordinal.mem hk)) (hej.symm.trans hek))).2

/-- **Source:** Jech, Chapter 5, covering equality in equation (5.18), p.54.
**Statement:** The actual indexed family of canonical columns has union equal to the infinite cardinal.
**Proof:** Full pairing surjectivity places every target in its corresponding column.
**Formalization:** The family itself is an internal graph with exact cardinal domain. -/
theorem cardinalPartitionColumn_cover {l : V} (hl : IsCardinal l) (hω : (omega : V) ⊆ˢ l) :
    indexedUnion l (graph l (cardinalPartitionColumn l)) = l := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨j, hj, hx⟩ := mem_indexedUnion.mp hx
    rw [value_graph_on l _ hj] at hx
    exact cardinalPartitionColumn_subset hl hω hj x hx
  · intro x hx
    have hb := (canonicalGammaMap_isomorphism hl.ordinal).1
    rw [canonicalSquareType_infinite_cardinal hl hω] at hb
    obtain ⟨p, hp, he⟩ := surjection_value_surjective ⟨hb.1, hb.2.2⟩ hx
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_prod.mp hp
    change value (graph (prod l l) canonicalGamma) (kpair i j) = x at he
    rw [value_graph_on _ _ (kpair_mem_prod.mpr ⟨hi, hj⟩)] at he
    apply mem_indexedUnion.mpr
    refine ⟨j, hj, ?_⟩
    rw [value_graph_on l _ hj]
    exact mem_image.mpr ⟨i, hi, he.symm⟩

/-- **Source:** Jech, Chapter 5, unbounded blocks in the proof of Lemma 5.9, p.54.
**Statement:** A subset equinumerous with its containing cardinal has a member at least as large as every given smaller ordinal.
**Proof:** Otherwise it would lie in that smaller ordinal, contradicting initiality.
**Formalization:** The result states the exact ordinal bound needed for a nondecreasing family. -/
theorem cardinal_size_subset_unbounded {l C i : V} (hl : IsCardinal l)
    (hC : C ⊆ˢ l) (he : EquinumerousSets l C) (hi : i ∈ˢ l) :
    ∃ j, j ∈ˢ C ∧ i ⊆ˢ j := by
  apply Classical.byContradiction
  intro hnot
  have hCi : C ⊆ˢ i := by
    intro j hj
    rcases (hl.ordinal.mem hi).trichotomy (hl.ordinal.mem (hC j hj)) with h | h | h
    · exact (hnot ⟨j, hj, (hl.ordinal.mem (hC j hj)).subset_of_mem h⟩).elim
    · exact (hnot ⟨j, hj, h ▸ Subset.refl i⟩).elim
    · exact h
  exact hl.not_cardinalLE_smaller hi (he.cardinalLE.trans (cardinalLE_of_subset hCi))

/-!
## Lemma 5.9: a nondecreasing product

**Statement.** If $\lambda$ is an infinite cardinal and
$\langle\kappa_i:i<\lambda\rangle$ is a nondecreasing sequence
of nonzero cardinals, then

$$\prod_{i<\lambda}\kappa_i
=\left(\sup_{i<\lambda}\kappa_i\right)^\lambda.$$

The upper bound is immediate: each coordinate is drawn from the
supremum. For the lower bound, use the canonical partition into
$\lambda$ blocks of size $\lambda$. Each block is unbounded,
so monotonicity makes the supremum of the factors on that block
the full supremum. The product on the block bounds each of its
factors, and therefore bounds that supremum. Regrouping into the
$\lambda$ blocks now gives the required constant-product lower bound.

<details class="proof" markdown="1">
<summary>Why monotonicity is sufficient</summary>

Let $K=\sup_i\kappa_i$. Given a factor index $i$ and any block,
choose a block index $j\geq i$. The original factor embeds into
$\kappa_j$, which embeds into the product on that block because
all its factors are nonzero. Hence the cardinality of each block
product bounds every $\kappa_i$ and therefore $K$.

AC selects the resulting fibre injections from $K$ into the block
products. Their coordinatewise product gives an injection of
$K^\lambda$ into the regrouped product. Combine it with the
opposite inclusion bound and apply Cantor–Bernstein. All partition
blocks, tuples, and selected injection families are internal sets.

</details>
-/

/-- **Source:** Jech, Chapter 5, Lemma 5.9, p.54.
**Statement:** The product of a nondecreasing nonzero cardinal family on an infinite cardinal is equinumerous with the constant power of its supremum.
**Proof:** Partition canonically into full-sized unbounded columns, bound each block product below by the supremum, and regroup.
**Formalization:** Every index block and tuple transport is actual and all simultaneous fibre injections use explicit AC. -/
theorem indexedProduct_nondecreasing_equinumerous (hAC : AxiomOfChoice V) {l F : V}
    (hl : IsCardinal l) (hω : (omega : V) ⊆ˢ l)
    (hF : ∀ i, i ∈ˢ l → IsCardinal (value F i))
    (hne : ∀ i, i ∈ˢ l → value F i ≠ empty)
    (hmono : ∀ i, i ∈ˢ l → ∀ j, j ∈ˢ l → i ∈ˢ j → value F i ⊆ˢ value F j) :
    EquinumerousSets (indexedProduct l F) (cardinalPowerCarrier (indexedUnion l F) l) := by
  let K := indexedUnion l F
  let P := graph l (cardinalPartitionColumn l)
  let Q := graph l (fun j => indexedProduct (cardinalPartitionColumn l j) F)
  have hcover : indexedUnion l P = l := cardinalPartitionColumn_cover hl hω
  have hdisj : ∀ j, j ∈ˢ l → ∀ k, k ∈ˢ l → j ≠ k → DisjointSets (value P j) (value P k) := by
    intro j hj k hk hne
    change DisjointSets (value (graph l _) j) (value (graph l _) k)
    rw [value_graph_on l _ hj, value_graph_on l _ hk]
    exact cardinalPartitionColumn_disjoint hl hj hk hne
  have hreg : EquinumerousSets (indexedProduct l F) (indexedProduct l Q) := by
    apply (indexedProduct_regroup hcover hdisj).trans
    apply indexedProduct_congr hAC
    intro j hj
    rw [value_graph_on l _ hj, value_graph_on l _ hj]
    change EquinumerousSets (indexedProduct (cardinalPartitionColumn l j) F)
      (value (graph l (fun j => indexedProduct (cardinalPartitionColumn l j) F)) j)
    rw [value_graph_on l _ hj]
    exact EquinumerousSets.refl _
  have hblock : ∀ j, j ∈ˢ l → CardinalLE K (indexedProduct (cardinalPartitionColumn l j) F) := by
    intro j hj
    let C := cardinalPartitionColumn l j
    let s := cardinality hAC (indexedProduct C F)
    have hs : IsCardinal s := cardinality_isCardinal hAC _
    have heS := cardinality_equinumerous hAC (indexedProduct C F)
    have hCs : K ⊆ˢ s := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_indexedUnion.mp hx
      obtain ⟨a, ha, hia⟩ := cardinal_size_subset_unbounded hl
        (cardinalPartitionColumn_subset hl hω hj) (cardinalPartitionColumn_equinumerous hl hj) hi
      have hal := cardinalPartitionColumn_subset hl hω hj a ha
      have hiaF : value F i ⊆ˢ value F a := by
        rcases ((hl.ordinal.mem hi).subset_iff (hl.ordinal.mem hal)).mp hia with he | hmem
        · exact he ▸ Subset.refl (value F i)
        · exact hmono i hi a hal hmem
      have hfactor := indexedProduct_factor_le hAC
        (fun a ha => hne a (cardinalPartitionColumn_subset hl hω hj a ha)) ha
      have hFs : value F a ⊆ˢ s := (cardinalLE_iff_subset_of_cardinals (hF a hal) hs).mp
        (hfactor.trans heS.cardinalLE)
      exact hFs x (hiaF x hxi)
    exact (cardinalLE_of_subset hCs).trans heS.symm.cardinalLE
  have hback : CardinalLE (cardinalPowerCarrier K l) (indexedProduct l Q) := by
    have h := indexedProduct_cardinalLE hAC (I := l)
      (F := graph l (fun _ => K)) (G := Q) (by
        intro j hj
        change CardinalLE (value (graph l _) j) (value (graph l _) j)
        rw [value_graph_on l _ hj, value_graph_on l _ hj]
        exact hblock j hj)
    rwa [indexedProduct_constant] at h
  exact cantor_bernstein (indexedProduct_le_power_union l F) (hback.trans hreg.symm.cardinalLE)

/-- **Source:** Jech, Chapter 5, cardinal equation in Lemma 5.9, p.54.
**Statement:** A nondecreasing product of nonzero cardinals equals its supremum raised to the infinite index cardinal.
**Proof:** Take canonical cardinalities of the explicit carrier bijection.
**Formalization:** All source hypotheses are retained, including nonzero factors and monotonicity. -/
theorem indexedCardinalProduct_nondecreasing (hAC : AxiomOfChoice V) {l F : V}
    (hl : IsCardinal l) (hω : (omega : V) ⊆ˢ l)
    (hF : ∀ i, i ∈ˢ l → IsCardinal (value F i))
    (hne : ∀ i, i ∈ˢ l → value F i ≠ empty)
    (hmono : ∀ i, i ∈ˢ l → ∀ j, j ∈ˢ l → i ∈ˢ j → value F i ⊆ˢ value F j) :
    indexedCardinalProduct hAC l F = cardinalPow hAC (indexedUnion l F) l :=
  cardinality_congr hAC (indexedProduct_nondecreasing_equinumerous hAC hl hω hF hne hmono)

end Jech.Chapter05
