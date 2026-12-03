import Jech.Chapter09.OrderRamsey
import Jech.Chapter02.WellFounded

/-!
# Trees and their levels

## Definition 9.10: well-ordered predecessor sets

A **tree** is a strict partial order $(T,<)$ such that, for each node
$t\in T$, its predecessors

$$T_{<t}=\{s\in T:s<t\}$$

are well-ordered by the inherited relation. A node can have many
incomparable extensions, but all the steps leading to that one node
form a single well-ordered history. No root, splitting condition, or
fixed height is included in this definition.

The **height of a node** is the order type of its predecessor history.
The **level** at an ordinal $\alpha$ consists of the nodes with that
height. The **height of the tree** is the supremum of the successor node
heights:

$$o(t)=\operatorname{otp}(T_{<t},<),\qquad
  T_\alpha=\{t\in T:o(t)=\alpha\},\qquad
  \operatorname{height}(T)=\sup_{t\in T}(o(t)+1).
  \tag{9.8}$$

We will prove that this is also the first empty level. In particular,
the levels below the height have no gaps, even for trees with many
components or terminal nodes.

<details class="proof" markdown="1">
<summary>Predecessor positions and strict height increase</summary>

If $s<t$, the predecessors of $s$ are exactly the initial segment below
$s$ inside the well-order $T_{<t}$. Its order type is therefore the
position of $s$ in that well-order, and is strictly below $o(t)$.
Conversely, each ordinal $\alpha<o(t)$ is the position of exactly one
predecessor of $t$. These facts follow from the canonical internal
order-type isomorphism of $T_{<t}$.

Two different nodes on the same level cannot compare: comparison would
strictly increase their equal heights. Every level is consequently an
antichain. The same predecessor-position fact fills every level below
an attained node height, proving the no-gap assertion.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, Definition 9.10, p.114.
**Definition:** A tree is a strict partial order on a set whose predecessor set at each node is well-ordered.
**Rationale:** Branching occurs above a node; the history below any single node is linearly ordered and well-founded.
**Formalization:** Every predecessor carrier is the existing bounded internal initialSegment, and all order laws are carrier-restricted. -/
structure IsTreeOn (r : V → V → Prop) (T : V) : Prop extends IsStrictOrderOn r T where
  /-- The actual set of predecessors of each carrier node is well-ordered. -/
  predecessors : ∀ t, t ∈ˢ T → IsWellOrderOn r (initialSegment r T t)

/-- **Source:** Jech, Chapter 9, equation (9.8), p.114.
**Definition:** The height of a node is the order type of its actual predecessor set.
**Rationale:** It records the node's unique ordinal position along its predecessor history.
**Formalization:** Ordinalhood is proved under the tree and node-membership hypotheses. -/
noncomputable def nodeHeight (r : V → V → Prop) (T t : V) : V :=
  orderType r (initialSegment r T t)

/-- **Source:** Jech, Chapter 9, equation (9.8), p.114.
**Definition:** The level at a is the set of carrier nodes with height exactly a.
**Rationale:** Levels group nodes by the length of their predecessor histories.
**Formalization:** Separation is bounded by the actual tree carrier. -/
noncomputable def treeLevel (r : V → V → Prop) (T a : V) : V :=
  sep T (fun t => nodeHeight r T t = a)

/-- **Source:** Jech, Chapter 9, level membership in (9.8), p.114.
**Statement:** A level member is a tree node with the stated exact height.
**Proof:** Expand Separation.
**Formalization:** The identity holds before any ordinal or tree hypotheses. -/
theorem mem_treeLevel {r : V → V → Prop} {T a t : V} :
    t ∈ˢ treeLevel r T a ↔ t ∈ˢ T ∧ nodeHeight r T t = a := mem_sep

/-- **Source:** Jech, Chapter 9, equation (9.8), p.114.
**Definition:** The tree height is the union of the successor heights of its nodes.
**Rationale:** The successor makes every attained node height strictly below the tree height.
**Formalization:** Both the successor family and its union are actual internal sets. -/
noncomputable def treeHeight (r : V → V → Prop) (T : V) : V :=
  sUnion (image (fun t => vsucc (nodeHeight r T t)) T)

/-- **Source:** Jech, Chapter 9, subtrees used throughout pp.114–121.
**Statement:** Restricting a tree to an arbitrary subset gives a tree with the inherited relation.
**Proof:** Restrict the strict order and each predecessor well-order to the smaller predecessor carrier.
**Formalization:** Node heights may change under arbitrary restriction; no height-preservation assertion is included. -/
theorem IsTreeOn.mono {r : V → V → Prop} {T S : V} (hT : IsTreeOn r T)
    (hS : S ⊆ˢ T) : IsTreeOn r S where
  toIsStrictOrderOn := hT.toIsStrictOrderOn.mono hS
  predecessors t ht := (hT.predecessors t (hS t ht)).mono (by
    intro x hx
    exact mem_initialSegment.mpr ⟨hS x (mem_initialSegment.mp hx).1, (mem_initialSegment.mp hx).2⟩)

/-- **Source:** Jech, Chapter 9, predecessor histories in Definition 9.10, p.114.
**Statement:** Inside the history of a node, the initial segment below one predecessor is its full tree history.
**Proof:** One inclusion forgets the upper-history condition; transitivity supplies that condition in the other direction.
**Formalization:** This is equality of the actual bounded predecessor sets. -/
theorem treePredecessor_initialSegment {r : V → V → Prop} {T t s : V}
    (hT : IsTreeOn r T) (ht : t ∈ˢ T) (hs : s ∈ˢ initialSegment r T t) :
    initialSegment r (initialSegment r T t) s = initialSegment r T s := by
  apply ext
  intro x
  constructor
  · intro hx
    exact mem_initialSegment.mpr ⟨(mem_initialSegment.mp (mem_initialSegment.mp hx).1).1,
      (mem_initialSegment.mp hx).2⟩
  · intro hx
    have hx' := mem_initialSegment.mp hx
    have hs' := mem_initialSegment.mp hs
    exact mem_initialSegment.mpr ⟨mem_initialSegment.mpr
      ⟨hx'.1, hT.trans hx'.1 hs'.1 ht hx'.2 hs'.2⟩, hx'.2⟩

/-- **Source:** Jech, Chapter 9, ordinal node heights in (9.8), p.114.
**Statement:** Every tree node has an ordinal height.
**Proof:** Its predecessor relation is a well-order and therefore has an ordinal order type.
**Formalization:** The actual node-membership hypothesis excludes irrelevant totalized order types. -/
theorem nodeHeight_ordinal {r : V → V → Prop} {T t : V}
    (hT : IsTreeOn r T) (ht : t ∈ˢ T) : IsOrdinal (nodeHeight r T t) :=
  orderType_isOrdinal (hT.predecessors t ht)

/-- **Source:** Jech, Chapter 9, predecessor positions in (9.8), p.114.
**Statement:** The canonical order-type map on a node's predecessor set sends each predecessor to its tree height.
**Proof:** Its value is the type of the corresponding initial segment, which equals the predecessor's full history.
**Formalization:** This identifies the actual internal graph evaluation, not merely an abstract ordinal correspondence. -/
theorem nodeHeight_predecessor_value {r : V → V → Prop} {T t s : V}
    (hT : IsTreeOn r T) (ht : t ∈ˢ T) (hs : s ∈ˢ initialSegment r T t) :
    value (orderTypeMap r (initialSegment r T t)) s = nodeHeight r T s := by
  rw [value_orderTypeMap hs, treePredecessor_initialSegment hT ht hs]
  rfl

/-- **Source:** Jech, Chapter 9, strict level increase along a tree, p.114.
**Statement:** A strict predecessor has strictly smaller node height.
**Proof:** Its height is its position in the canonical well-order of the later node's history.
**Formalization:** Strict ordinal comparison is internal membership. -/
theorem nodeHeight_lt {r : V → V → Prop} {T s t : V}
    (hT : IsTreeOn r T) (hs : s ∈ˢ T) (ht : t ∈ˢ T) (hst : r s t) :
    nodeHeight r T s ∈ˢ nodeHeight r T t := by
  have hp := mem_initialSegment.mpr ⟨hs, hst⟩
  have h := function_value_mem (orderTypeMap_isomorphism (hT.predecessors t ht)).1.1 hp
  rwa [nodeHeight_predecessor_value hT ht hp] at h

/-- **Source:** Jech, Chapter 9, exact predecessor levels in (9.8), p.114.
**Statement:** Below a node t, every ordinal a below its height is the height of exactly one predecessor.
**Proof:** Apply the inverse of the actual order-type bijection at a; injectivity gives uniqueness.
**Formalization:** The witness belongs to the internal predecessor set, and its node height is an exact equality. -/
theorem tree_predecessor_at_height {r : V → V → Prop} {T t a : V}
    (hT : IsTreeOn r T) (ht : t ∈ˢ T) (ha : a ∈ˢ nodeHeight r T t) :
    ∃ s, (s ∈ˢ initialSegment r T t ∧ nodeHeight r T s = a) ∧
      ∀ z, z ∈ˢ initialSegment r T t ∧ nodeHeight r T z = a → z = s := by
  let f := orderTypeMap r (initialSegment r T t)
  have hf := (orderTypeMap_isomorphism (hT.predecessors t ht)).1
  let s := value (inverse f) a
  have hs : s ∈ˢ initialSegment r T t := function_value_mem (inverse_isBijectionFrom hf).1 ha
  have hsa : nodeHeight r T s = a :=
    (nodeHeight_predecessor_value hT ht hs).symm.trans (bijection_value_inverse hf ha)
  refine ⟨s, ⟨hs, hsa⟩, ?_⟩
  intro z hz
  apply bijection_value_injective hf hz.1 hs
  rw [nodeHeight_predecessor_value hT ht hz.1, nodeHeight_predecessor_value hT ht hs, hz.2, hsa]

/-- **Source:** Jech, Chapter 9, level antichains after Definition 9.10, p.114.
**Statement:** Every level of a tree is an antichain.
**Proof:** A comparison would put the common node height into itself.
**Formalization:** Uses the previously defined carrier-restricted antichain predicate. -/
theorem treeLevel_antichain {r : V → V → Prop} {T a : V} (hT : IsTreeOn r T) :
    IsAntichainOn r T (treeLevel r T a) := by
  refine ⟨sep_subset, ?_⟩
  intro x hx y hy _ hxy
  have hx' := mem_treeLevel.mp hx
  have hy' := mem_treeLevel.mp hy
  have hlt := nodeHeight_lt hT hx'.1 hy'.1 hxy
  have hOrd := nodeHeight_ordinal hT hx'.1
  rw [hx'.2, hy'.2] at hlt
  exact (hx'.2 ▸ hOrd).not_mem_self hlt

/-- **Source:** Jech, Chapter 9, ordinal tree height in (9.8), p.114.
**Statement:** The successor-supremum tree height is an ordinal.
**Proof:** Every image member is the successor of an ordinal node height, and unions of ordinals are ordinals.
**Formalization:** Includes the empty tree, whose image and union are empty. -/
theorem treeHeight_ordinal {r : V → V → Prop} {T : V} (hT : IsTreeOn r T) :
    IsOrdinal (treeHeight r T) := by
  apply ordinal_union
  intro b hb
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
  exact (nodeHeight_ordinal hT ht).succ

/-- **Source:** Jech, Chapter 9, heights attained below the tree height, p.114.
**Statement:** Every node height is strictly below the tree height.
**Proof:** It belongs to its own successor, one of the sets in the defining union.
**Formalization:** The proof uses the actual Replacement-image witness. -/
theorem nodeHeight_mem_treeHeight {r : V → V → Prop} {T t : V} (ht : t ∈ˢ T) :
    nodeHeight r T t ∈ˢ treeHeight r T :=
  mem_sUnion.mpr ⟨vsucc (nodeHeight r T t), mem_image.mpr ⟨t, ht, rfl⟩,
    self_mem_vsucc _⟩

/-- **Source:** Jech, Chapter 9, no gaps between tree levels, p.114.
**Statement:** An object belongs to the tree height exactly when it is the height of some tree node.
**Proof:** In a successor height it is either that node's height or the height of its unique predecessor at the smaller ordinal position.
**Formalization:** This proves the attained-rank assertion from the tree definition rather than assuming it. -/
theorem mem_treeHeight_iff {r : V → V → Prop} {T a : V} (hT : IsTreeOn r T) :
    a ∈ˢ treeHeight r T ↔ ∃ t, t ∈ˢ T ∧ nodeHeight r T t = a := by
  constructor
  · intro ha
    obtain ⟨b, hb, hab⟩ := mem_sUnion.mp ha
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
    rcases mem_vsucc.mp hab with hat | he
    · obtain ⟨s, hs, _⟩ := tree_predecessor_at_height hT ht hat
      exact ⟨s, (mem_initialSegment.mp hs.1).1, hs.2⟩
    · exact ⟨t, ht, he.symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact nodeHeight_mem_treeHeight ht

/-- **Source:** Jech, Chapter 9, equivalent range form of (9.8), p.114.
**Statement:** The tree height is exactly the internal image of the node-height assignment.
**Proof:** Translate the no-gap membership equivalence into equality of sets.
**Formalization:** Replacement forms the image; no set of all ordinals is used. -/
theorem treeHeight_eq_image {r : V → V → Prop} {T : V} (hT : IsTreeOn r T) :
    treeHeight r T = image (nodeHeight r T) T := by
  apply ext
  intro a
  rw [mem_treeHeight_iff hT, mem_image]
  exact ⟨fun ⟨t, ht, he⟩ => ⟨t, ht, he.symm⟩, fun ⟨t, ht, he⟩ => ⟨t, ht, he.symm⟩⟩

/-- **Source:** Jech, Chapter 9, the first-empty-level description in Definition 9.10, p.114.
**Statement:** A level is nonempty exactly when its index is below the tree height.
**Proof:** Repackage the attained-height characterization using the definition of a level.
**Formalization:** Invalid nonordinal indices are automatically excluded by the equivalent height membership. -/
theorem treeLevel_nonempty_iff {r : V → V → Prop} {T a : V} (hT : IsTreeOn r T) :
    (∃ t, t ∈ˢ treeLevel r T a) ↔ a ∈ˢ treeHeight r T := by
  rw [mem_treeHeight_iff hT]
  exact ⟨fun ⟨t, ht⟩ => ⟨t, (mem_treeLevel.mp ht).1, (mem_treeLevel.mp ht).2⟩,
    fun ⟨t, ht, he⟩ => ⟨t, mem_treeLevel.mpr ⟨ht, he⟩⟩⟩

/-- **Source:** Jech, Chapter 9, the first-empty-level description in Definition 9.10, p.114.
**Statement:** The level indexed by the tree height is empty, and every earlier level is nonempty.
**Proof:** A node at the height would make that ordinal a member of itself; all smaller indices are attained by the no-gap theorem.
**Formalization:** This proves the equality of the two source descriptions of height, including the empty tree. -/
theorem treeHeight_first_empty_level {r : V → V → Prop} {T : V} (hT : IsTreeOn r T) :
    treeLevel r T (treeHeight r T) = empty ∧
      ∀ a, a ∈ˢ treeHeight r T → treeLevel r T a ≠ empty := by
  constructor
  · apply eq_empty
    intro t ht
    exact (treeHeight_ordinal hT).not_mem_self ((treeLevel_nonempty_iff hT).mp ⟨t, ht⟩)
  · intro a ha
    exact nonempty_iff_ne_empty.mp ((treeLevel_nonempty_iff hT).mpr ha)

/-- **Source:** Jech, Chapter 9, leastness of tree height, p.114.
**Statement:** Every ordinal indexing an empty level is at least the tree height.
**Proof:** If it were smaller, the no-gap theorem would give a node on that level; ordinal trichotomy handles the other cases.
**Formalization:** The comparison is ordinal inclusion, not only cardinal comparison. -/
theorem treeHeight_le_of_empty_level {r : V → V → Prop} {T a : V}
    (hT : IsTreeOn r T) (ha : IsOrdinal a) (hempty : treeLevel r T a = empty) :
    treeHeight r T ⊆ˢ a := by
  rcases (treeHeight_ordinal hT).trichotomy ha with h | he | h
  · exact ha.subset_of_mem h
  · exact he ▸ Subset.refl _
  · exact ((treeHeight_first_empty_level hT).2 a h hempty).elim

/-!
## Well-foundedness and branches

A branch is a **maximal chain**, not merely a cofinal sequence of nodes.
Its length is its order type. To justify that phrase, we prove that
every chain in a tree is well-ordered. We also connect the node-height
assignment to the earlier general rank construction for well-founded
relations.

<details class="proof" markdown="1">
<summary>Why tree order and chain order are well-founded</summary>

Take a nonempty subset $X$ of the tree and one point $t\in X$. If no
point of $X$ lies below $t$, then $t$ is minimal. Otherwise take the
least member of $X\cap T_{<t}$ in the well-ordered history of $t$.
Any smaller point of $X$ would also belong to that history by
transitivity, contradicting leastness. Thus every nonempty subset has
a minimal point, without using the universe's Regularity axiom.

On a chain, minimality and linearity give a least point, so the inherited
order is a well-order. A branch therefore has a genuine ordinal order
type.

For a node $t$, the predecessor-position theorem shows that its height
is the supremum of the successor heights of its predecessors. Hence
the actual graph $t\mapsto o(t)$ satisfies the earlier rank-function
specification. Uniqueness of well-founded rank identifies the two
graphs, and identifies the tree height with the earlier relation height.

</details>
-/

/-- **Source:** Jech, Chapter 9, well-founded relation interpretation of (9.8), p.114.
**Statement:** The strict relation of every tree is well-founded on its actual carrier.
**Proof:** Within a nonempty subset choose a point, then either that point is minimal or its well-ordered history supplies a minimal predecessor.
**Formalization:** Proves internal subset minimality directly; it does not appeal to global Regularity or only assert a Lean accessibility wrapper. -/
theorem IsTreeOn.isWellFoundedOn {r : V → V → Prop} {T : V} (hT : IsTreeOn r T) :
    IsWellFoundedOn r T := by
  classical
  intro X hX hne
  obtain ⟨t, ht⟩ := hne
  let B := sep X (fun x => r x t)
  by_cases hex : ∃ x, x ∈ˢ B
  · have hB : B ⊆ˢ initialSegment r T t := fun x hx =>
      mem_initialSegment.mpr ⟨hX x (mem_sep.mp hx).1, (mem_sep.mp hx).2⟩
    obtain ⟨m, hm, hmin⟩ := (hT.predecessors t (hX t ht)).least B hB hex
    have hmX := (mem_sep.mp hm).1
    refine ⟨m, hmX, ?_⟩
    intro x hx hxm
    have hxB : x ∈ˢ B := mem_sep.mpr
      ⟨hx, hT.trans (hX x hx) (hX m hmX) (hX t ht) hxm (mem_sep.mp hm).2⟩
    rcases hmin x hxB with he | hmx
    · exact hT.irrefl (hX m hmX) (he ▸ hxm)
    · exact hT.toIsStrictOrderOn.asymm (hX m hmX) (hX x hx) hmx hxm
  · exact ⟨t, ht, fun x hx hxt => hex ⟨x, mem_sep.mpr ⟨hx, hxt⟩⟩⟩

/-- **Source:** Jech, Chapter 9, branch lengths after Definition 9.10, p.114.
**Statement:** Every chain in a tree is well-ordered by the inherited relation.
**Proof:** Tree well-foundedness gives a minimal member of every nonempty subfamily, and chain linearity makes it least.
**Formalization:** Both the chain and each tested subfamily are actual internal subsets. -/
theorem IsTreeOn.chain_wellOrder {r : V → V → Prop} {T C : V}
    (hT : IsTreeOn r T) (hC : IsChainOn r T C) : IsWellOrderOn r C where
  toLinearOrderOn := hC.2
  least X hX hne := by
    obtain ⟨m, hm, hmin⟩ := hT.isWellFoundedOn X (Subset.trans hX hC.1) hne
    refine ⟨m, hm, ?_⟩
    intro x hx
    rcases hC.2.trichotomy (hX m hm) (hX x hx) with hmx | he | hxm
    · exact Or.inr hmx
    · exact Or.inl he.symm
    · exact (hmin x hx hxm).elim

/-- **Source:** Jech, Chapter 9, branch definition following (9.8), p.114.
**Definition:** A branch is a chain maximal among all chains in the tree carrier.
**Rationale:** Maximality distinguishes a complete branch from a shorter chain or merely a cofinal map.
**Formalization:** Extension quantifies over the actual subsets satisfying IsChainOn; equality is equality of internal sets. -/
def IsBranchOn (r : V → V → Prop) (T B : V) : Prop :=
  IsChainOn r T B ∧ ∀ C, IsChainOn r T C → B ⊆ˢ C → C = B

/-- **Source:** Jech, Chapter 9, branch length following (9.8), p.114.
**Definition:** The length of a branch is its inherited order type.
**Rationale:** A tree chain is well-ordered, so this length is an ordinal under the branch hypotheses.
**Formalization:** The definition is totalized by the existing orderType operation; the relevant ordinalhood theorem follows. -/
noncomputable def branchLength (r : V → V → Prop) (B : V) : V := orderType r B

/-- **Source:** Jech, Chapter 9, alpha-branches after (9.8), p.114.
**Definition:** An a-branch is a maximal chain whose order type is exactly a.
**Rationale:** This records ordinal length, rather than only the cardinality of the branch.
**Formalization:** The branch is still an actual subset of the original tree carrier. -/
def IsBranchOfLength (r : V → V → Prop) (T a B : V) : Prop :=
  IsBranchOn r T B ∧ branchLength r B = a

/-- **Source:** Jech, Chapter 9, ordinal branch lengths, p.114.
**Statement:** The length of every branch in a tree is an ordinal.
**Proof:** The branch is a chain, hence a well-order, and its order type is ordinal.
**Formalization:** No assumption that the branch is cofinal in the tree is made. -/
theorem branchLength_ordinal {r : V → V → Prop} {T B : V}
    (hT : IsTreeOn r T) (hB : IsBranchOn r T B) : IsOrdinal (branchLength r B) :=
  orderType_isOrdinal (hT.chain_wellOrder hB.1)

/-- **Source:** Jech, Chapter 9, agreement with well-founded rank in (9.8), p.114.
**Statement:** A node's history order type is the supremum of the successor heights of its predecessors.
**Proof:** Every smaller height occurs at a predecessor, and every predecessor successor height is bounded by the node height.
**Formalization:** The equation is expressed with the actual predecessor set, Replacement image, and union. -/
theorem nodeHeight_equation {r : V → V → Prop} {T t : V}
    (hT : IsTreeOn r T) (ht : t ∈ˢ T) :
    nodeHeight r T t = sUnion (image (fun s => vsucc (nodeHeight r T s)) (initialSegment r T t)) := by
  apply ext
  intro a
  constructor
  · intro ha
    obtain ⟨s, hs, _⟩ := tree_predecessor_at_height hT ht ha
    refine mem_sUnion.mpr ⟨vsucc (nodeHeight r T s), mem_image.mpr ⟨s, hs.1, rfl⟩, ?_⟩
    rw [hs.2]
    exact self_mem_vsucc a
  · intro ha
    obtain ⟨b, hb, hab⟩ := mem_sUnion.mp ha
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hb
    have hs' := mem_initialSegment.mp hs
    exact (nodeHeight_ordinal hT ht).succ_subset_iff.mpr
      (nodeHeight_lt hT hs'.1 ht hs'.2) a hab

/-- **Source:** Jech, Chapter 9, relation-rank interpretation of (9.8), p.114.
**Statement:** The actual node-height graph satisfies the full earlier rank-function specification.
**Proof:** Its exact domain is the tree carrier, its values are ordinal, and the predecessor successor-supremum equation has just been proved.
**Formalization:** The existing orderTypeMap graph realizes the assignment even when the whole tree is not linearly ordered. -/
theorem IsTreeOn.rankFunction {r : V → V → Prop} {T : V} (hT : IsTreeOn r T) :
    IsRankFunction r T (orderTypeMap r T) := by
  refine ⟨graph_isFunction _ _, dom_graph _ _, ?_, ?_⟩
  · intro t ht
    rw [value_orderTypeMap ht]
    exact nodeHeight_ordinal hT ht
  · intro t ht
    rw [value_orderTypeMap ht]
    change nodeHeight r T t = _
    rw [nodeHeight_equation hT ht]
    apply congrArg sUnion
    apply image_congr
    intro s hs
    rw [value_orderTypeMap (mem_initialSegment.mp hs).1]
    rfl

/-- **Source:** Jech, Chapter 9, precise connection between (9.8) and Chapter 2 ranks, p.114.
**Statement:** The node-height graph is exactly the previously constructed well-founded rank graph of the tree relation.
**Proof:** Both actual graphs satisfy the same rank-function specification; uniqueness identifies them.
**Formalization:** This is an equality of internal graphs, not only an informal comparison of formulas. -/
theorem treeRank_eq_wellFoundedRank {r : V → V → Prop} {T : V} (hT : IsTreeOn r T) :
    orderTypeMap r T = wellFoundedRank r hT.isWellFoundedOn :=
  rank_function_unique hT.isWellFoundedOn hT.rankFunction (wellFoundedRank_isRankFunction r _)

/-- **Source:** Jech, Chapter 9, the height of the well-founded relation in (9.8), p.114.
**Statement:** The tree's successor-supremum height equals the earlier well-founded relation height.
**Proof:** The no-gap theorem identifies the tree height with its node-height image, which is the range of the equal rank graph.
**Formalization:** Both source height constructions are explicitly linked, including the first-empty-level formulation already proved. -/
theorem treeHeight_eq_wellFoundedHeight {r : V → V → Prop} {T : V} (hT : IsTreeOn r T) :
    treeHeight r T = wellFoundedHeight r hT.isWellFoundedOn := by
  rw [wellFoundedHeight, ← treeRank_eq_wellFoundedRank hT, orderTypeMap, ran_graph_eq_image]
  exact treeHeight_eq_image hT

/-!
## The relation itself is a set

The carrier-facing predicate notation does not replace the set-theoretic
tree relation. Separation from $T\times T$ forms its exact ordered-pair
graph. On the carrier, this graph gives the same comparisons and the
same predecessor sets, so it satisfies the same tree definition.

<details class="proof" markdown="1">
<summary>Proof of the representation bridge</summary>

Carrierwise equivalent relations have equal predecessor carriers and
equivalent comparisons on them. Transfer the strict order laws and each
predecessor well-order along those equivalences. Apply this observation
to the exact membership law for the bounded relation graph. Conversely,
remove the redundant carrier membership conditions from that law.

</details>
-/

private theorem tree_wellOrder_congr {r s : V → V → Prop} {A : V}
    (h : IsWellOrderOn r A) (he : ∀ x, x ∈ˢ A → ∀ y, y ∈ˢ A → (r x y ↔ s x y)) :
    IsWellOrderOn s A where
  irrefl hx hxx := h.irrefl hx ((he _ hx _ hx).mpr hxx)
  trans hx hy hz hxy hyz := (he _ hx _ hz).mp
    (h.trans hx hy hz ((he _ hx _ hy).mpr hxy) ((he _ hy _ hz).mpr hyz))
  trichotomy hx hy := by
    rcases h.trichotomy hx hy with hxy | hxy | hyx
    · exact Or.inl ((he _ hx _ hy).mp hxy)
    · exact Or.inr (Or.inl hxy)
    · exact Or.inr (Or.inr ((he _ hy _ hx).mp hyx))
  least B hB hne := by
    obtain ⟨m, hm, hleast⟩ := h.least B hB hne
    exact ⟨m, hm, fun x hx => (hleast x hx).imp id ((he _ (hB m hm) _ (hB x hx)).mp)⟩

/-- **Source:** Jech, Chapter 9, representations of the tree relation in Definition 9.10, p.114.
**Statement:** Replacing a relation by a carrierwise equivalent one preserves the tree property.
**Proof:** The predecessor sets are equal, and every order law transfers along the same comparison equivalence.
**Formalization:** Only agreement on the actual carrier is required; irrelevant totalized comparisons outside it are unrestricted. -/
theorem IsTreeOn.congr {r s : V → V → Prop} {T : V} (hT : IsTreeOn r T)
    (he : ∀ x, x ∈ˢ T → ∀ y, y ∈ˢ T → (r x y ↔ s x y)) : IsTreeOn s T where
  irrefl hx hxx := hT.irrefl hx ((he _ hx _ hx).mpr hxx)
  trans hx hy hz hxy hyz := (he _ hx _ hz).mp
    (hT.trans hx hy hz ((he _ hx _ hy).mpr hxy) ((he _ hy _ hz).mpr hyz))
  predecessors t ht := by
    have hsets : initialSegment s T t = initialSegment r T t := by
      apply ext
      intro x
      constructor
      · intro hx
        have hx' := mem_initialSegment.mp hx
        exact mem_initialSegment.mpr ⟨hx'.1, (he x hx'.1 t ht).mpr hx'.2⟩
      · intro hx
        have hx' := mem_initialSegment.mp hx
        exact mem_initialSegment.mpr ⟨hx'.1, (he x hx'.1 t ht).mp hx'.2⟩
    rw [hsets]
    exact tree_wellOrder_congr (hT.predecessors t ht)
      (fun x hx y hy => he x (mem_initialSegment.mp hx).1 y (mem_initialSegment.mp hy).1)

/-- **Source:** Jech, Chapter 9, set-relation form of Definition 9.10, p.114.
**Definition:** A set-coded tree is a relation on its carrier whose pair-membership comparison is a tree order.
**Rationale:** Both the node carrier and the order relation are members of the original set universe.
**Formalization:** Uses the same internal relation encoding as the preceding chapters. -/
def IsSetTreeOn (R T : V) : Prop := IsRelationOn R T ∧ IsTreeOn (RelationHolds R) T

/-- **Source:** Jech, Chapter 9, predicate-to-set bridge for Definition 9.10, p.114.
**Statement:** Every tree predicate on an internal carrier has its actual bounded relation graph as a set-coded tree.
**Proof:** The graph is a carrier relation and its comparison agrees with the original relation at every pair of carrier points.
**Formalization:** Separation from the existing Cartesian product supplies the relation set. -/
theorem IsTreeOn.relationGraph {r : V → V → Prop} {T : V} (hT : IsTreeOn r T) :
    IsSetTreeOn (relationGraph r T) T := by
  refine ⟨relationGraph_isRelationOn r T, hT.congr ?_⟩
  intro x hx y hy
  exact ⟨fun hxy => relationHolds_graph.mpr ⟨hx, hy, hxy⟩,
    fun hxy => (relationHolds_graph.mp hxy).2.2⟩

/-- **Source:** Jech, Chapter 9, equivalence of relation representations in Definition 9.10, p.114.
**Statement:** The bounded relation graph is a set-coded tree exactly when the original comparison predicate is a tree on that carrier.
**Proof:** Encoding gives one direction; carrierwise equivalence of comparisons gives the converse.
**Formalization:** This verifies both directions of the actual internal relation bridge. -/
theorem isSetTree_graph_iff {r : V → V → Prop} {T : V} :
    IsSetTreeOn (relationGraph r T) T ↔ IsTreeOn r T := by
  constructor
  · intro h
    apply h.2.congr
    intro x hx y hy
    exact ⟨fun hxy => (relationHolds_graph.mp hxy).2.2,
      fun hxy => relationHolds_graph.mpr ⟨hx, hy, hxy⟩⟩
  · exact IsTreeOn.relationGraph

end Jech.Chapter09
