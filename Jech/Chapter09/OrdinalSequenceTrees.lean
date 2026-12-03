import Jech.Chapter09.OrdinalPrefixTrees
import Jech.Chapter09.TreeProperty

/-!
# Prefix-closed trees of ordinal sequences

The tree in Lemma 9.26(ii) will be assembled one node at a time.
Its nodes are functions of ordinal length below $\kappa$, with
values in the color set $I$, and every shorter prefix of a node
is another node. These two properties already determine its
tree structure under proper graph inclusion.

The predecessors of a node $t$ are exactly its restrictions
$t\mathbin{\upharpoonright}\alpha$ for $\alpha<\operatorname{dom}t$.
Thus the actual graph of the restriction assignment is an order
isomorphism from the domain ordinal onto the predecessor set.
In particular, the height of $t$ is exactly its domain and the
level at $\alpha$ consists of functions on $\alpha$.

On a maximal branch of full length $\kappa$, every node has a
next node whenever $\kappa$ is a limit ordinal. This next node
appends one color. If $t^\frown i$ belongs to the branch, every
strictly longer branch node has value $i$ at the position
$\operatorname{dom}t$. This is the sequence fact behind the
branch-color subsets in equation (9.13).

<details class="proof" markdown="1">
<summary>Why prefixes determine the order and the next value</summary>

For two functions with ordinal domains, proper graph inclusion
means that the first domain is a member of the second and the
smaller graph is exactly the corresponding restriction. The
restriction assignment therefore supplies both all predecessors
and their exact ordinal order.

Two nodes on one branch are comparable. If the first domain is
contained in the second, comparison in the opposite direction
would force the larger domain to be a member of itself.
Consequently the smaller-domain node is a prefix of the other.

A full branch meets the level immediately after a given node's
domain. The node there extends the original graph by exactly one
ordered pair, hence equals its one-term append. Comparing this
append with any longer branch node proves equality of the next
value. All prefixes and append operations are the already
constructed internal graph operations.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, the sequence tree in Lemma 9.26(ii), p.120.
**Definition:** An ordinal sequence tree is a set of functions with ordinal domains below a fixed ordinal and values in a fixed carrier, closed under all shorter prefixes.
**Rationale:** These data imply the strict tree axioms and identify levels with exact domains.
**Formalization:** The node family and every graph and restriction are internal sets; the bound and prefix membership are explicit. -/
structure IsOrdinalSequenceTree (T k I : V) : Prop where
  ordinal : IsOrdinal k
  functions : ∀ s, s ∈ˢ T → dom s ∈ˢ k ∧ IsFunctionFrom s (dom s) I
  prefixes : ∀ s, s ∈ˢ T → ∀ a, a ∈ˢ dom s → restrict s a ∈ˢ T

/-- **Source:** Jech, Chapter 9, predecessor histories of the tree in Lemma 9.26(ii).
**Statement:** The restriction graph is an order isomorphism from a node's ordinal domain onto its full predecessor set.
**Proof:** Prefix closure supplies every restriction; proper-inclusion characterization supplies all predecessors and reflects the domain order.
**Formalization:** The isomorphism is the actual graph of the internal restriction assignment. -/
theorem IsOrdinalSequenceTree.predecessor_isomorphism {T k I s : V}
    (hT : IsOrdinalSequenceTree T k I) (hs : s ∈ˢ T) :
    IsOrderIsomorphism Mem TreeSequenceLT (dom s) (initialSegment TreeSequenceLT T s)
      (graph (dom s) (restrict s)) := by
  have hsf := hT.functions s hs
  have hds := hT.ordinal.mem hsf.1
  have hdom : ∀ a, a ∈ˢ dom s → dom (restrict s a) = a :=
    fun a ha => dom_restrict_eq_of_subset (hds.subset_of_mem ha)
  refine ⟨graph_isBijectionFrom ?_ ?_ ?_, ?_⟩
  · intro a ha
    refine mem_initialSegment.mpr ⟨hT.prefixes s hs a ha, restrict_subset s a, ?_⟩
    intro he
    have hd : a = dom s := (hdom a ha).symm.trans (congrArg dom he)
    exact hds.not_mem_self (hd ▸ ha)
  · intro a b ha hb he
    have hd := congrArg dom he
    rwa [hdom a ha, hdom b hb] at hd
  · intro t ht
    have ht' := mem_initialSegment.mp ht
    have htf := hT.functions t ht'.1
    have h := (ordinal_function_proper_subset_iff htf.2.1 hsf.2.1
      (hT.ordinal.mem htf.1) hds).mp ht'.2
    exact ⟨dom t, h.1, h.2.symm⟩
  · intro a ha b hb
    rw [value_graph_on _ _ ha, value_graph_on _ _ hb]
    exact (restrict_treeSequenceLT_iff hsf.2.1 (hds.mem ha) (hds.mem hb)
      (hds.subset_of_mem ha) (hds.subset_of_mem hb)).symm

/-- **Source:** Jech, Chapter 9, the tree claim in Lemma 9.26(ii), p.120.
**Statement:** A prefix-closed family of bounded ordinal-domain functions is a tree under proper graph inclusion.
**Proof:** Proper inclusion is a strict order, and every predecessor set has the domain-ordinal well-order by the preceding isomorphism.
**Formalization:** This verifies the tree axioms for the actual node carrier rather than postulating a tree from its intended shape. -/
theorem IsOrdinalSequenceTree.isTree {T k I : V} (hT : IsOrdinalSequenceTree T k I) :
    IsTreeOn TreeSequenceLT T := by
  refine ⟨treeSequence_strictOrder T, ?_⟩
  intro s hs
  exact (hT.predecessor_isomorphism hs).wellOrder_target
    (hT.ordinal.mem (hT.functions s hs).1).wellOrder

/-- **Source:** Jech, Chapter 9, levels of the sequence tree in Lemma 9.26(ii).
**Statement:** A sequence-tree node has height exactly its domain.
**Proof:** Its predecessor set is order isomorphic to that domain ordinal.
**Formalization:** The equality is of internal ordinal sets and retains the established node-height definition. -/
theorem IsOrdinalSequenceTree.nodeHeight {T k I s : V}
    (hT : IsOrdinalSequenceTree T k I) (hs : s ∈ˢ T) :
    nodeHeight TreeSequenceLT T s = dom s :=
  orderType_eq_of_isomorphic (hT.ordinal.mem (hT.functions s hs).1)
    ⟨inverse (graph (dom s) (restrict s)), (hT.predecessor_isomorphism hs).inverse⟩

/-- **Source:** Jech, Chapter 9, the bound on levels in Lemma 9.26(ii), p.120.
**Statement:** Every node on the alpha level is an actual function from alpha into the value carrier.
**Proof:** Its height equals its domain, and level membership identifies that height with alpha.
**Formalization:** This gives inclusion in the exact internal function-space set, including empty levels. -/
theorem IsOrdinalSequenceTree.level_subset_functionSet {T k I a : V}
    (hT : IsOrdinalSequenceTree T k I) : treeLevel TreeSequenceLT T a ⊆ˢ functionSet a I := by
  intro s hs
  have hsT := (mem_treeLevel.mp hs).1
  have hd : dom s = a := (hT.nodeHeight hsT).symm.trans (mem_treeLevel.mp hs).2
  exact mem_functionSet.mpr (hd ▸ (hT.functions s hsT).2)

/-- **Source:** Jech, Chapter 9, compatibility of branch prefixes in Lemma 9.26(ii).
**Statement:** On a branch of an ordinal sequence tree, domain inclusion forces graph inclusion in the same direction.
**Proof:** Branch comparability leaves only the forward or equal case; reverse proper extension contradicts the ordinal domain inclusion.
**Formalization:** The conclusion is literal inclusion of the actual function graphs. -/
theorem IsOrdinalSequenceTree.branch_prefix {T k I B s t : V}
    (hT : IsOrdinalSequenceTree T k I) (hB : IsBranchOn TreeSequenceLT T B)
    (hs : s ∈ˢ B) (ht : t ∈ˢ B) (hd : dom s ⊆ˢ dom t) : s ⊆ˢ t := by
  rcases hB.1.2.trichotomy hs ht with hst | he | hts
  · exact hst.1
  · exact he ▸ Subset.refl s
  · have hsF := hT.functions s (hB.1.1 s hs)
    have htF := hT.functions t (hB.1.1 t ht)
    have hdom := (ordinal_function_proper_subset_iff htF.2.1 hsF.2.1
      (hT.ordinal.mem htF.1) (hT.ordinal.mem hsF.1)).mp hts
    exact ((hT.ordinal.mem htF.1).not_mem_self (hd _ hdom.1)).elim

/-- **Source:** Jech, Chapter 9, one-color append at a successor level in Lemma 9.26(ii).
**Statement:** An extension of an ordinal sequence whose domain is exactly one step longer is its append by the extension's last value.
**Proof:** Compare the two function domains and all values, separating old positions from the one new position.
**Formalization:** Equality identifies the literal internal append graph, not an external concatenation. -/
theorem sequence_extension_eq_append {s t a : V} (hs : IsSequence s a)
    (ht : IsSequence t (vsucc a)) (hst : s ⊆ˢ t) :
    t = sequenceAppend s a (value t a) := by
  apply function_ext ht.2.1 (hs.append (value t a)).2.1
    (ht.2.2.trans (hs.append (value t a)).2.2.symm)
  intro x hx
  have hxa : x ∈ˢ vsucc a := ht.2.2 ▸ hx
  rcases mem_vsucc.mp hxa with hxa | he
  · rw [value_sequenceAppend_of_mem hs _ hxa]
    exact ((function_subset_iff hs.2.1 ht.2.1).mp hst).2 x (hs.2.2.symm ▸ hxa) |>.symm
  · subst x
    exact (value_sequenceAppend_last hs _).symm

/-- **Source:** Jech, Chapter 9, successor nodes on the branch used in equation (9.13), pp.120–121.
**Statement:** Every node on a branch of full limit length has a one-color append that also belongs to the branch.
**Proof:** Take the branch node at the successor of its domain, compare the two prefixes, and identify that successor-domain extension with an append.
**Formalization:** Returns an actual color in the value carrier and literal membership of the append graph in the maximal branch. -/
theorem IsOrdinalSequenceTree.branch_next {T k I B s : V}
    (hT : IsOrdinalSequenceTree T k I) (hk : IsLimitOrdinal k)
    (hB : IsBranchOn TreeSequenceLT T B) (hfull : branchLength TreeSequenceLT B = k)
    (hs : s ∈ˢ B) :
    ∃ i, i ∈ˢ I ∧ sequenceAppend s (dom s) i ∈ˢ B := by
  have hsF := hT.functions s (hB.1.1 s hs)
  have hsO := hT.ordinal.mem hsF.1
  obtain ⟨t, ht, _⟩ := branch_at_height hT.isTree hB
    (hfull.symm ▸ hk.succ_mem hsF.1)
  have htB := (mem_inter.mp ht).1
  have htLevel := (mem_inter.mp ht).2
  have htT := hB.1.1 t htB
  have htF := (hT.functions t htT).2
  have htDom : dom t = vsucc (dom s) :=
    (hT.nodeHeight htT).symm.trans (mem_treeLevel.mp htLevel).2
  have hst : s ⊆ˢ t := hT.branch_prefix hB hs htB
    (htDom.symm ▸ (show dom s ⊆ˢ vsucc (dom s) from fun _ hx => mem_vsucc.mpr (Or.inl hx)))
  have hmem : dom s ∈ˢ dom t := htDom.symm ▸ self_mem_vsucc (dom s)
  have he := sequence_extension_eq_append (show IsSequence s (dom s) from ⟨hsO, hsF.2.1, rfl⟩)
    (show IsSequence t (vsucc (dom s)) from ⟨hsO.succ, htF.1, htDom⟩) hst
  exact ⟨value t (dom s), function_value_mem htF hmem, he ▸ htB⟩

/-- **Source:** Jech, Chapter 9, homogeneity of the branch-color classes in equation (9.13), p.121.
**Statement:** If the append of s by color i lies on a branch, every strictly longer branch node has value i at the length of s.
**Proof:** The append's successor domain is contained in the longer domain; branch comparison makes it a prefix, so its new value is retained.
**Formalization:** Evaluations are justified by the actual graph extension and the proved exact append domain. -/
theorem IsOrdinalSequenceTree.branch_next_value {T k I B s t i : V}
    (hT : IsOrdinalSequenceTree T k I) (hB : IsBranchOn TreeSequenceLT T B)
    (hs : s ∈ˢ B) (ht : t ∈ˢ B) (hst : TreeSequenceLT s t)
    (hnext : sequenceAppend s (dom s) i ∈ˢ B) : value t (dom s) = i := by
  have hsF := hT.functions s (hB.1.1 s hs)
  have htF := hT.functions t (hB.1.1 t ht)
  have hsO := hT.ordinal.mem hsF.1
  have htO := hT.ordinal.mem htF.1
  have hdom := (ordinal_function_proper_subset_iff hsF.2.1 htF.2.1 hsO htO).mp hst
  have hseq : IsSequence s (dom s) := ⟨hsO, hsF.2.1, rfl⟩
  have hdomNext : dom (sequenceAppend s (dom s) i) = vsucc (dom s) := (hseq.append i).2.2
  have hsub : sequenceAppend s (dom s) i ⊆ˢ t := hT.branch_prefix hB hnext ht
    (hdomNext.symm ▸ htO.succ_subset_iff.mpr hdom.1)
  have hv := ((function_subset_iff (hseq.append i).2.1 htF.2.1).mp hsub).2
    (dom s) (hdomNext.symm ▸ self_mem_vsucc (dom s))
  exact hv.symm.trans (value_sequenceAppend_last hseq i)

end Jech.Chapter09

