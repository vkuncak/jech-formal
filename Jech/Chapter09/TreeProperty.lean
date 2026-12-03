import Jech.Chapter09.TreeBranches
import Jech.Chapter05.StrongLimits

/-!
# The tree property and cardinal-sized branches

## The tree property

A regular uncountable cardinal $\kappa$ has the **tree property**
if every tree of height $\kappa$ whose levels have size below
$\kappa$ has a branch of size $\kappa$. A branch means a maximal
chain, as in the earlier tree definitions.

The distinction between height, carrier size, and branch size
matters. A tree of height $\kappa$ has a node at every level below
$\kappa$. When its levels each have size at most the infinite
cardinal $\kappa$, their union has size at most $\kappa$, while
the height map gives the reverse comparison. Thus the entire
node carrier has size exactly $\kappa$. The comparison uses
actual injection and bijection graphs.

A chain cofinal in the levels is already large enough at a
regular cardinal. Its node-height map is injective, and its
height image is a cofinal subset of $\kappa$, hence has size
$\kappa$. Extend the chain to a maximal one. The extension
retains the lower size bound and cannot exceed $\kappa$, since
its height map still injects into the tree height. Its branch
length is therefore exactly the initial ordinal $\kappa$.

<details class="proof" markdown="1">
<summary>Cardinal estimates and maximality</summary>

The actual family of levels is the Replacement image of the
height ordinal under the level assignment. Its union is the
tree carrier. The infinite-cardinal union bound gives the
upper size estimate. The height assignment is onto the height,
so its image has no larger cardinality than the node carrier;
this supplies the lower estimate under the explicit Choice
premise.

On a chain, comparable distinct nodes have strictly different
heights, proving injectivity of the height graph without
Choice. A cofinal height image at a regular cardinal has full
cardinality by the previously proved cofinality theorem.
Bounded Zorn extends the chain within the actual power set
of the tree. Finally, the canonical order-type graph of a
maximal branch gives a bijection with its length. That length
is at most the tree height; initiality of $\kappa$ rules out
a smaller length for a branch of cardinality $\kappa$.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private theorem property_le_lt {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive _ _ hbc hm

/-- **Source:** Jech, Chapter 9, the tree property preceding Lemma 9.26, p.120.
**Definition:** A regular uncountable cardinal has the tree property when every actual tree of that height with smaller levels has a maximal branch of full cardinal size.
**Rationale:** This generalizes the failure of an Aronszajn tree at the cardinal while retaining the source's regularity and uncountability context.
**Formalization:** All carriers, levels, branches, and cardinal witnesses are internal sets; the earlier relation-graph bridge realizes every carrier-facing tree relation as an internal relation. -/
structure HasTreeProperty (k : V) : Prop where
  regular : IsRegularCardinal k
  uncountable : (omega : V) ∈ˢ k
  branch : ∀ (r : V → V → Prop) (T : V), IsTreeOn r T → treeHeight r T = k →
    (∀ a, a ∈ˢ k → CardinalLT (treeLevel r T a) k) →
    ∃ B, IsBranchOn r T B ∧ EquinumerousSets B k

/-- **Source:** Jech, Chapter 9, the level union used in Lemma 9.26, p.120.
**Statement:** The node carrier is exactly the union of its levels indexed by the tree height.
**Proof:** Every node lies on its own height level, and every level is a subset of the carrier.
**Formalization:** The indexed family is a bounded internal Replacement image, including the empty-carrier boundary. -/
theorem tree_eq_union_levels (r : V → V → Prop) (T : V) :
    T = sUnion (image (treeLevel r T) (treeHeight r T)) := by
  apply ext
  intro x
  constructor
  · intro hx
    exact mem_sUnion.mpr ⟨treeLevel r T (nodeHeight r T x),
      mem_image.mpr ⟨nodeHeight r T x, nodeHeight_mem_treeHeight hx, rfl⟩,
      mem_treeLevel.mpr ⟨hx, rfl⟩⟩
  · intro hx
    obtain ⟨L, hL, hxL⟩ := mem_sUnion.mp hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hL
    exact (mem_treeLevel.mp hxL).1

/-- **Source:** Jech, Chapter 9, the node-carrier bound in Lemma 9.26(i), p.120.
**Statement:** A carrier of height an infinite cardinal has at most that many nodes if each level injects into the cardinal.
**Proof:** The level family is no larger than the index cardinal, and all its members satisfy the uniform infinite-cardinal union bound.
**Formalization:** Regularity and strict smallness of the levels are unnecessary for this stronger upper bound; the simultaneous union comparison uses explicit AC. -/
theorem tree_cardinalLE_of_levels (hAC : AxiomOfChoice V) {r : V → V → Prop} {T k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) (hheight : treeHeight r T = k)
    (hlevels : ∀ a, a ∈ˢ k → CardinalLE (treeLevel r T a) k) : CardinalLE T k := by
  have hfamily : CardinalLE (image (treeLevel r T) k) k :=
    (cardinality_le_iff hAC).mp (cardinality_image_le hAC k (treeLevel r T))
  have hbound : ∀ L, L ∈ˢ image (treeLevel r T) k → CardinalLE L k := by
    intro L hL
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hL
    exact hlevels a ha
  rw [tree_eq_union_levels r T, hheight]
  exact union_cardinalLE_infinite hAC hk hω hfamily hbound

/-- **Source:** Jech, Chapter 9, the equality of node-carrier size and height in Lemma 9.26(i), p.120.
**Statement:** A tree of infinite cardinal height with levels no larger than that cardinal has exactly the height's cardinality.
**Proof:** The preceding level-union estimate bounds the carrier above; the surjective node-height image bounds the height below; Cantor–Bernstein gives a bijection.
**Formalization:** Returns an actual internal equinumerosity and does not assume that the tree carrier was initially the cardinal ordinal. -/
theorem tree_cardinality_eq_height (hAC : AxiomOfChoice V) {r : V → V → Prop} {T k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) (hT : IsTreeOn r T)
    (hheight : treeHeight r T = k)
    (hlevels : ∀ a, a ∈ˢ k → CardinalLE (treeLevel r T a) k) : EquinumerousSets T k := by
  apply cantor_bernstein (tree_cardinalLE_of_levels hAC hk hω hheight hlevels)
  rw [← hheight, treeHeight_eq_image hT]
  exact (cardinality_le_iff hAC).mp (cardinality_image_le hAC T (nodeHeight r T))

/-- **Source:** Jech, Chapter 9, the small-level trees in the tree-property definition and Lemma 9.26.
**Statement:** A tree of regular cardinal height with strictly smaller levels has an actual bijection of its node carrier with that cardinal.
**Proof:** Forget strictness in the level bounds and use the general infinite-height carrier calculation.
**Formalization:** This is the exact source-facing specialization used when transporting structures to the node carrier. -/
theorem small_levels_tree_equinumerous (hAC : AxiomOfChoice V)
    {r : V → V → Prop} {T k : V} (hk : IsRegularCardinal k) (hT : IsTreeOn r T)
    (hheight : treeHeight r T = k)
    (hlevels : ∀ a, a ∈ˢ k → CardinalLT (treeLevel r T a) k) : EquinumerousSets T k :=
  tree_cardinality_eq_height hAC hk.1 hk.2.1 hT hheight (fun a ha => (hlevels a ha).1)

/-- **Source:** Jech, Chapter 9, height comparisons for the large trees in Lemma 9.26.
**Statement:** A tree of height below a regular cardinal, all of whose levels are smaller than that cardinal, has a smaller node carrier.
**Proof:** The family of levels has size bounded by the smaller height ordinal; regular small-union closure bounds its union.
**Formalization:** Uses the exact internal level-family union and the explicit Choice-based cardinal normalization. -/
theorem small_height_small_levels_small (hAC : AxiomOfChoice V)
    {r : V → V → Prop} {T k : V} (hk : IsRegularCardinal k)
    (hheight : treeHeight r T ∈ˢ k)
    (hlevels : ∀ a, a ∈ˢ treeHeight r T → CardinalLT (treeLevel r T a) k) :
    CardinalLT T k := by
  apply (cardinality_lt_iff hAC).mp
  rw [cardinality_of_cardinal hAC hk.1, tree_eq_union_levels r T]
  apply regular_smallUnion_closed hAC hk
  · exact property_le_lt (cardinality_isCardinal hAC _).ordinal
      (cardinality_isCardinal hAC _).ordinal hk.1.ordinal
      (cardinality_image_le hAC (treeHeight r T) (treeLevel r T))
      (cardinality_ordinal_lt hAC hk.1.ordinal hheight)
  · intro L hL
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hL
    have h := (cardinality_lt_iff hAC).mpr (hlevels a ha)
    rwa [cardinality_of_cardinal hAC hk.1] at h

/-- **Source:** Jech, Chapter 9, height of the coloring-generated tree in Lemma 9.26(ii), p.120.
**Statement:** A tree with full regular cardinal size, node heights below that cardinal, and smaller levels has exactly that height.
**Proof:** The node-height image bounds the height above; a smaller height would make the entire carrier smaller by the previous level-union estimate.
**Formalization:** Cardinal size alone is not substituted for height; the node and level bounds are explicit hypotheses. -/
theorem tree_height_eq_of_size_and_small_levels (hAC : AxiomOfChoice V)
    {r : V → V → Prop} {T k : V} (hk : IsRegularCardinal k) (hT : IsTreeOn r T)
    (hsize : EquinumerousSets T k) (hnodes : ∀ x, x ∈ˢ T → nodeHeight r T x ∈ˢ k)
    (hlevels : ∀ a, a ∈ˢ k → CardinalLT (treeLevel r T a) k) :
    treeHeight r T = k := by
  have hle : treeHeight r T ⊆ˢ k := by
    rw [treeHeight_eq_image hT]
    intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact hnodes x hx
  rcases ((treeHeight_ordinal hT).subset_iff hk.1.ordinal).mp hle with he | hlt
  · exact he
  · exact ((small_height_small_levels_small hAC hk hlt
      (fun a ha => hlevels a (hle a ha))).2 hsize).elim

/-- **Source:** Jech, Chapter 9, chain and branch heights in the tree-property argument.
**Statement:** The full tree-height assignment is injective on every chain.
**Proof:** Distinct comparable nodes have strictly different ordinal heights.
**Formalization:** The injectivity concerns the actual height values and requires no Choice. -/
theorem chain_nodeHeight_injective {r : V → V → Prop} {T C x y : V}
    (hT : IsTreeOn r T) (hC : IsChainOn r T C) (hx : x ∈ˢ C) (hy : y ∈ˢ C)
    (he : nodeHeight r T x = nodeHeight r T y) : x = y := by
  rcases hC.2.trichotomy hx hy with hxy | hxy | hyx
  · have h := nodeHeight_lt hT (hC.1 x hx) (hC.1 y hy) hxy
    rw [he] at h
    exact ((nodeHeight_ordinal hT (hC.1 y hy)).not_mem_self h).elim
  · exact hxy
  · have h := nodeHeight_lt hT (hC.1 y hy) (hC.1 x hx) hyx
    rw [he] at h
    exact ((nodeHeight_ordinal hT (hC.1 y hy)).not_mem_self h).elim

/-- **Source:** Jech, Chapter 9, the size bound on chains used with the tree property.
**Statement:** Every chain injects into the full tree height through its node-height graph.
**Proof:** The height values lie in the height ordinal and are injective on the chain.
**Formalization:** Constructs the actual internal injection without an additional Choice hypothesis. -/
theorem chain_cardinalLE_treeHeight {r : V → V → Prop} {T C : V}
    (hT : IsTreeOn r T) (hC : IsChainOn r T C) : CardinalLE C (treeHeight r T) :=
  ⟨graph C (nodeHeight r T), graph_isInjectionFrom
    (fun x hx => nodeHeight_mem_treeHeight (hC.1 x hx))
    (fun _ _ hx hy he => chain_nodeHeight_injective hT hC hx hy he)⟩

/-- **Source:** Jech, Chapter 9, cofinal chains in the proof of Lemma 9.26(i), p.120.
**Statement:** At a regular cardinal, a chain with a cofinal height image has full cardinal size.
**Proof:** The chain is bijective with its injective height image, and a cofinal subset of a regular cardinal has the cardinal's size.
**Formalization:** Both equinumerosities are internal, and this implication needs no additional Choice. -/
theorem cofinal_chain_equinumerous {r : V → V → Prop} {T C k : V}
    (hk : IsRegularCardinal k) (hT : IsTreeOn r T) (hC : IsChainOn r T C)
    (hcof : IsCofinalSubset (image (nodeHeight r T) C) k) : EquinumerousSets C k := by
  have he : EquinumerousSets C (image (nodeHeight r T) C) :=
    hasSize_image_injective (EquinumerousSets.refl C)
      (fun _ hx _ hy h => chain_nodeHeight_injective hT hC hx hy h)
  exact he.trans (regular_unbounded_equinumerous hk hcof)

/-- **Source:** Jech, Chapter 9, cardinal-sized branches and their exact lengths, pp.114,120.
**Statement:** A full-sized branch in a tree of cardinal height has exactly that ordinal length.
**Proof:** Its canonical order type is at most the tree height; a smaller ordinal equinumerous with the cardinal contradicts initiality.
**Formalization:** The actual branch order-type graph supplies the comparison, rather than identifying cardinal size with ordinal length by convention. -/
theorem branchLength_eq_of_full_size {r : V → V → Prop} {T B k : V}
    (hk : IsCardinal k) (hT : IsTreeOn r T) (hheight : treeHeight r T = k)
    (hB : IsBranchOn r T B) (hsize : EquinumerousSets B k) : branchLength r B = k := by
  have hd := branchLength_ordinal hT hB
  have hle : branchLength r B ⊆ˢ k := hheight ▸ branchLength_le_treeHeight hT hB
  rcases (hd.subset_iff hk.ordinal).mp hle with he | hlt
  · exact he
  · have hm := orderTypeMap_isomorphism (hT.chain_wellOrder hB.1)
    exact (hk.not_cardinalLE_smaller hlt
      ((hsize.symm.trans ⟨orderTypeMap r B, hm.1⟩).cardinalLE)).elim

/-- **Source:** Jech, Chapter 9, the cofinal-chain conclusion in Lemma 9.26(i), p.120.
**Statement:** A cofinal chain in a tree of regular cardinal height extends to an actual maximal branch of that full size and exact length.
**Proof:** First calculate the chain's cardinality, then use bounded Zorn to extend it; height injectivity bounds the branch above, and initiality determines its length.
**Formalization:** Returns the containing internal branch, its equinumerosity graph, and its exact ordinal length; maximal extension uses explicit AC. -/
theorem cofinal_chain_extends_full_branch (hAC : AxiomOfChoice V)
    {r : V → V → Prop} {T C k : V} (hk : IsRegularCardinal k)
    (hT : IsTreeOn r T) (hheight : treeHeight r T = k) (hC : IsChainOn r T C)
    (hcof : IsCofinalSubset (image (nodeHeight r T) C) k) :
    ∃ B, IsBranchOn r T B ∧ C ⊆ˢ B ∧ EquinumerousSets B k ∧ branchLength r B = k := by
  have hCsize := cofinal_chain_equinumerous hk hT hC hcof
  obtain ⟨B, hB, hCB⟩ := chain_extension hAC hT.toIsStrictOrderOn hC
  have hBK : CardinalLE B k := hheight ▸ chain_cardinalLE_treeHeight hT hB.1
  have hsize := cantor_bernstein hBK (hCsize.symm.cardinalLE.trans (cardinalLE_of_subset hCB))
  exact ⟨B, hB, hCB, hsize, branchLength_eq_of_full_size hk.1 hT hheight hB hsize⟩

end Jech.Chapter09

