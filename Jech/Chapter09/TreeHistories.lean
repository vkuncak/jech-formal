import Jech.Chapter09.SpecialTrees

/-!
# Ancestors and transport of tree structure

## Reading a history at an ordinal position

The predecessor set of a node $t$ is well-ordered. Its canonical
order-type map therefore already gives an actual way to read the
ancestor at any height below $o(t)$. We extend that reading to height
$o(t)$ itself by returning $t$. Thus, for $\beta\leq o(t)$, there is
exactly one node on the history ending at $t$ whose height is $\beta$.

These readings agree along a shared history: if $s\leq t$, then the
ancestor at height $\beta\leq o(s)$ is the same whether read below
$s$ or below $t$. This coherence will make restriction of a sequence
represent exactly passage to an earlier node.

The reading operation uses the inverse of an existing internal
order-type graph. It makes no independent choice of an ancestor.
Its values outside the stated ordinal bounds are immaterial; all
subsequent specifications retain those bounds.

<details class="proof" markdown="1">
<summary>Uniqueness and coherence of ancestor readings</summary>

Two nodes on the same history are comparable. If their heights agree,
strict comparison is impossible, so the nodes coincide. For an ancestor
strictly below $t$, the inverse order-type graph has exactly the desired
height. At the final height the node $t$ itself has that height. This
proves existence and uniqueness on the closed history.

If $s\leq t$, every node on the history ending at $s$ also lies on the
history ending at $t$. The two readings at the same ordinal height
therefore coincide by the uniqueness just proved.

</details>

## Moving a tree through an actual isomorphism

An internal order isomorphism carries predecessor sets to predecessor
sets. Restrict its graph below a point and transfer the corresponding
well-order. Consequently tree structure, each node height, and the
whole tree height are preserved. These transport facts apply to an
arbitrary tree; normality is not needed.

<details class="proof" markdown="1">
<summary>Transport proof</summary>

The inverse graph transfers irreflexivity and transitivity to the
target carrier. The restriction of the isomorphism below a source
node is a bijective order isomorphism onto the history of its image.
That target history is therefore well-ordered and has the same order
type. The exact image descriptions of the two tree heights then
identify the heights themselves.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

open scoped Classical

/-- **Source:** Jech, Chapter 9, predecessor histories and Exercise 9.6, pp.114,122.
**Statement:** Equal-height nodes on the same closed history coincide.
**Proof:** Strict comparisons increase height; for two strict predecessors the canonical history map is injective.
**Formalization:** Both histories include their final node explicitly. -/
theorem tree_history_height_injective {r : V → V → Prop} {T t x y : V}
    (hT : IsTreeOn r T) (ht : t ∈ˢ T) (hx : x ∈ˢ T) (hy : y ∈ˢ T)
    (hxt : x = t ∨ r x t) (hyt : y = t ∨ r y t)
    (he : nodeHeight r T x = nodeHeight r T y) : x = y := by
  rcases hxt with rfl | hxt
  · rcases hyt with rfl | hyt
    · rfl
    · have hlt := nodeHeight_lt hT hy ht hyt
      rw [he] at hlt
      exact ((nodeHeight_ordinal hT hy).not_mem_self hlt).elim
  · rcases hyt with rfl | hyt
    · have hlt := nodeHeight_lt hT hx ht hxt
      rw [he] at hlt
      exact ((nodeHeight_ordinal hT ht).not_mem_self hlt).elim
    · have hxseg := mem_initialSegment.mpr ⟨hx, hxt⟩
      have hyseg := mem_initialSegment.mpr ⟨hy, hyt⟩
      apply bijection_value_injective (orderTypeMap_isomorphism (hT.predecessors t ht)).1 hxseg hyseg
      rw [nodeHeight_predecessor_value hT ht hxseg, nodeHeight_predecessor_value hT ht hyseg]
      exact he

/-- **Source:** Jech, Chapter 9, closed-history comparison used in Exercise 9.6, p.122.
**Statement:** A node on the closed history of another has no larger ordinal height.
**Proof:** Equality preserves heights and a strict predecessor has strictly smaller height.
**Formalization:** Ordinal weak comparison is internal inclusion. -/
theorem tree_history_height_mono {r : V → V → Prop} {T s t : V}
    (hT : IsTreeOn r T) (hs : s ∈ˢ T) (ht : t ∈ˢ T) (hst : s = t ∨ r s t) :
    nodeHeight r T s ⊆ˢ nodeHeight r T t := by
  rcases hst with rfl | hst
  · exact Subset.refl _
  · exact (nodeHeight_ordinal hT ht).subset_of_mem (nodeHeight_lt hT hs ht hst)

/-- **Source:** Jech, Chapter 9, canonical sequence representation in Exercise 9.6, p.122.
**Definition:** The ancestor at the final height is the node itself; below it, read the inverse of the canonical predecessor order-type graph.
**Rationale:** This gives a coherent, choice-free reading of the closed history.
**Formalization:** Every value is an internal set, with the inverse graph already constructed in Chapter 2. -/
noncomputable def treeAncestor (r : V → V → Prop) (T t a : V) : V :=
  if a = nodeHeight r T t then t
  else value (inverse (orderTypeMap r (initialSegment r T t))) a

/-- **Source:** Jech, Chapter 9, endpoint convention for Exercise 9.6, p.122.
**Statement:** Reading a node's closed history at its own height returns that node.
**Proof:** Evaluate the equal-height branch of the definition.
**Formalization:** This endpoint law holds without tree assumptions. -/
theorem treeAncestor_self (r : V → V → Prop) (T t : V) :
    treeAncestor r T t (nodeHeight r T t) = t := by
  unfold treeAncestor
  rw [ite_eq_left rfl]

/-- **Source:** Jech, Chapter 9, predecessor readings in Exercise 9.6, p.122.
**Statement:** At every ordinal height at most the node height, the canonical ancestor belongs to the tree, has that height, and lies on the node's closed history.
**Proof:** Use the final node at equality; otherwise the inverse predecessor order-type graph supplies the strict ancestor and its exact height.
**Formalization:** All ordinal and domain bounds are explicit. -/
theorem treeAncestor_spec {r : V → V → Prop} {T t a : V}
    (hT : IsTreeOn r T) (ht : t ∈ˢ T) (ha : IsOrdinal a)
    (hle : a ⊆ˢ nodeHeight r T t) :
    treeAncestor r T t a ∈ˢ T ∧ nodeHeight r T (treeAncestor r T t a) = a ∧
      (treeAncestor r T t a = t ∨ r (treeAncestor r T t a) t) := by
  by_cases he : a = nodeHeight r T t
  · rw [treeAncestor, ite_eq_left he]
    exact ⟨ht, he.symm, Or.inl rfl⟩
  · have hm : a ∈ˢ nodeHeight r T t :=
      ((ha.subset_iff (nodeHeight_ordinal hT ht)).mp hle).resolve_left he
    let f := orderTypeMap r (initialSegment r T t)
    have hf := (orderTypeMap_isomorphism (hT.predecessors t ht)).1
    have hs : value (inverse f) a ∈ˢ initialSegment r T t :=
      function_value_mem (inverse_isBijectionFrom hf).1 hm
    have hheight := bijection_value_inverse hf hm
    rw [nodeHeight_predecessor_value hT ht hs] at hheight
    rw [treeAncestor, ite_eq_right he]
    exact ⟨(mem_initialSegment.mp hs).1, hheight, Or.inr (mem_initialSegment.mp hs).2⟩

/-- **Source:** Jech, Chapter 9, uniqueness of ancestor readings in Exercise 9.6, p.122.
**Statement:** Any node on the closed history with the requested height is the canonical ancestor.
**Proof:** Compare it with the specified canonical ancestor by closed-history height injectivity.
**Formalization:** This proves uniqueness of actual internal node values. -/
theorem treeAncestor_unique {r : V → V → Prop} {T t a s : V}
    (hT : IsTreeOn r T) (ht : t ∈ˢ T) (ha : IsOrdinal a)
    (hle : a ⊆ˢ nodeHeight r T t) (hs : s ∈ˢ T) (hst : s = t ∨ r s t)
    (hheight : nodeHeight r T s = a) : s = treeAncestor r T t a := by
  have hspec := treeAncestor_spec hT ht ha hle
  exact tree_history_height_injective hT ht hs hspec.1 hst hspec.2.2
    (hheight.trans hspec.2.1.symm)

/-- **Source:** Jech, Chapter 9, restriction coherence in Exercise 9.6, p.122.
**Statement:** Along a shared closed history, both ancestor-reading operations agree at every height below the earlier node.
**Proof:** The earlier ancestor also lies on the later node's history and has the same requested height, so uniqueness applies.
**Formalization:** No new selection is made when the history endpoint changes. -/
theorem treeAncestor_coherence {r : V → V → Prop} {T s t a : V}
    (hT : IsTreeOn r T) (hs : s ∈ˢ T) (ht : t ∈ˢ T) (hst : s = t ∨ r s t)
    (ha : IsOrdinal a) (hle : a ⊆ˢ nodeHeight r T s) :
    treeAncestor r T s a = treeAncestor r T t a := by
  have hspec := treeAncestor_spec hT hs ha hle
  apply treeAncestor_unique hT ht ha (Subset.trans hle (tree_history_height_mono hT hs ht hst))
    hspec.1 ?_ hspec.2.1
  rcases hspec.2.2 with he | has
  · exact he.symm ▸ hst
  · rcases hst with rfl | hst
    · exact Or.inr has
    · exact Or.inr (hT.trans hspec.1 hs ht has hst)

/-- **Source:** Jech, Chapter 9, proper predecessor readings in Exercise 9.6, p.122.
**Statement:** Reading at a height strictly below a node gives a strict predecessor of that node.
**Proof:** The specified ancestor cannot equal the endpoint because their heights differ.
**Formalization:** The strict-height premise supplies both the ordinal and inclusion bounds. -/
theorem treeAncestor_below {r : V → V → Prop} {T t a : V}
    (hT : IsTreeOn r T) (ht : t ∈ˢ T) (ha : a ∈ˢ nodeHeight r T t) :
    treeAncestor r T t a ∈ˢ initialSegment r T t := by
  have ho := nodeHeight_ordinal hT ht
  have hs := treeAncestor_spec hT ht (ho.mem ha) (ho.subset_of_mem ha)
  refine mem_initialSegment.mpr ⟨hs.1, ?_⟩
  rcases hs.2.2 with he | hlt
  · have hheight := hs.2.1
    rw [he] at hheight
    exact (ho.not_mem_self (hheight.symm ▸ ha)).elim
  · exact hlt

/-- **Source:** Jech, Chapter 9, tree representation in Exercise 9.6, p.122.
**Statement:** The target of an actual order isomorphism from a tree is a tree.
**Proof:** Transfer strict-order laws through the inverse graph, and transfer each predecessor well-order through the restricted isomorphism.
**Formalization:** The result concerns the supplied internal source and target carriers. -/
theorem tree_isomorphism_target {r s : V → V → Prop} {T S f : V}
    (hf : IsOrderIsomorphism r s T S f) (hT : IsTreeOn r T) : IsTreeOn s S := by
  have hi := hf.inverse
  refine { irrefl := ?_, trans := ?_, predecessors := ?_ }
  · intro x hx hxx
    exact hT.irrefl (function_value_mem hi.1.1 hx) ((hi.2 x hx x hx).mp hxx)
  · intro x y z hx hy hz hxy hyz
    apply (hi.2 x hx z hz).mpr
    exact hT.trans (function_value_mem hi.1.1 hx) (function_value_mem hi.1.1 hy)
      (function_value_mem hi.1.1 hz) ((hi.2 x hx y hy).mp hxy) ((hi.2 y hy z hz).mp hyz)
  · intro y hy
    have hx := function_value_mem hi.1.1 hy
    have hseg := hf.restrict_initialSegment hx
    rw [bijection_value_inverse hf.1 hy] at hseg
    exact hseg.wellOrder_target (hT.predecessors _ hx)

/-- **Source:** Jech, Chapter 9, exact level preservation in Exercise 9.6, p.122.
**Statement:** An internal tree isomorphism preserves every node height.
**Proof:** The restricted isomorphism identifies the source and target predecessor well-orders, hence their order types.
**Formalization:** This is exact ordinal equality, not merely equinumerosity of histories. -/
theorem tree_isomorphism_nodeHeight {r s : V → V → Prop} {T S f x : V}
    (hf : IsOrderIsomorphism r s T S f) (hT : IsTreeOn r T) (hx : x ∈ˢ T) :
    nodeHeight s S (value f x) = nodeHeight r T x := by
  have hseg := hf.restrict_initialSegment hx
  exact ((orderType_eq_iff_isomorphic (hT.predecessors x hx)
    ((tree_isomorphism_target hf hT).predecessors _ (function_value_mem hf.1.1 hx))).mpr
      ⟨_, hseg⟩).symm

/-- **Source:** Jech, Chapter 9, preservation of tree height in Exercise 9.6, p.122.
**Statement:** Internally isomorphic trees have equal heights.
**Proof:** Their node-height assignments have the same actual image, by node-height preservation and surjectivity.
**Formalization:** Uses the exact image characterization of tree height. -/
theorem tree_isomorphism_height {r s : V → V → Prop} {T S f : V}
    (hf : IsOrderIsomorphism r s T S f) (hT : IsTreeOn r T) :
    treeHeight s S = treeHeight r T := by
  rw [treeHeight_eq_image (tree_isomorphism_target hf hT), treeHeight_eq_image hT]
  apply ext
  intro a
  constructor
  · intro ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
    let x := value (inverse f) y
    have hx : x ∈ˢ T := function_value_mem hf.inverse.1.1 hy
    have hvalue : value f x = y := bijection_value_inverse hf.1 hy
    exact mem_image.mpr ⟨x, hx, hvalue ▸ tree_isomorphism_nodeHeight hf hT hx⟩
  · intro ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨value f x, function_value_mem hf.1.1 hx, (tree_isomorphism_nodeHeight hf hT hx).symm⟩

end Jech.Chapter09
