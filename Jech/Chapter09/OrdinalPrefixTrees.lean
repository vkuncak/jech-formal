import Jech.Chapter09.NormalTreeRepresentation
import Jech.Chapter09.BinaryPrefixFamilies

/-!
# Trees of ordinal-length prefixes

The converse construction in Lemma 9.25 starts with long functions
and takes all their shorter initial segments. Before specializing
to subset traces, we verify this construction for an arbitrary
actual family of functions with common ordinal domain $\kappa$.

For such a family $F$, put

$$T(F)=\{f\restriction\alpha:f\in F,\ \alpha<\kappa\},$$

ordered by proper graph inclusion. Each node is a function on
an ordinal, so a subfunction with an ordinal domain is precisely
an initial segment. The predecessors of a node $s$ are exactly
$s\restriction\alpha$ for $\alpha<\operatorname{dom}(s)$.
The restriction map is an actual order isomorphism from that
domain ordinal onto the predecessor set. Consequently $T(F)$
is a tree and the height of $s$ is its domain.

If $F$ is nonempty, the tree has height exactly $\kappa$.
Its level at $\alpha<\kappa$ is the actual image of $F$
under restriction to $\alpha$. Thus bounds on the possible
restrictions are exactly bounds on the levels, which is the
connection needed in the Kurepa criterion.

<details class="proof" markdown="1">
<summary>Why the predecessor order is the domain ordinal</summary>

Restriction to a subset of a function's domain has exactly that
domain. Distinct ordinal restriction lengths therefore give
different graphs. For two such lengths, proper inclusion of
the restriction graphs is equivalent to membership of the
smaller ordinal in the larger one.

Conversely, let $t$ be a proper predecessor of $s$ in the prefix
tree. Graph inclusion puts the ordinal domain of $t$ inside
that of $s$. Equal domains would force equal graphs, so the
inclusion is strict. The common values identify $t$ with the
restriction of $s$ to its own domain. These facts give both
surjectivity and exact order reflection for the predecessor map.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, sequence-tree construction in Lemma 9.25, p.119.
**Statement:** Proper graph inclusion is a strict partial order on any carrier of internal sets.
**Proof:** Strict inclusion is irreflexive and transitive by subset antisymmetry.
**Formalization:** Function and ordinal-domain assumptions are unnecessary for this elementary order fact. -/
theorem treeSequence_strictOrder (T : V) : IsStrictOrderOn TreeSequenceLT T := by
  refine ⟨fun _ h => h.2 rfl, ?_⟩
  intro s t v _ _ _ hst htv
  refine ⟨Subset.trans hst.1 htv.1, ?_⟩
  intro he
  exact hst.2 (Subset.antisymm hst.1 (he.symm ▸ htv.1))

/-- **Source:** Jech, Chapter 9, initial-segment graphs in Lemma 9.25, p.119.
**Statement:** A function included in another equals the latter restricted to the smaller function's exact domain.
**Proof:** Both graphs have that domain and their values agree by the function-extension criterion.
**Formalization:** Gives exact equality of internal graphs without any ordinal assumption. -/
theorem function_eq_restrict_of_subset {s t : V} (hs : IsFunction s) (ht : IsFunction t)
    (hst : s ⊆ˢ t) : s = restrict t (dom s) := by
  have h := (function_subset_iff hs ht).mp hst
  apply function_ext hs (restrict_isFunction ht (dom s))
    (dom_restrict_eq_of_subset h.1).symm
  intro x hx
  exact (h.2 x hx).trans (value_restrict ht (h.1 x hx) hx).symm

/-- **Source:** Jech, Chapter 9, strict sequence extension in Lemma 9.25, p.119.
**Statement:** For functions on ordinal domains, proper extension is exactly a strict increase of domain together with equality to the corresponding restriction.
**Proof:** Equal domains would force equal functions; ordinal inclusion then becomes membership. Conversely the restriction has smaller domain and cannot be the full graph.
**Formalization:** Both directions retain the exact internal graph identity. -/
theorem ordinal_function_proper_subset_iff {s t : V} (hs : IsFunction s) (ht : IsFunction t)
    (hds : IsOrdinal (dom s)) (hdt : IsOrdinal (dom t)) :
    TreeSequenceLT s t ↔ dom s ∈ˢ dom t ∧ s = restrict t (dom s) := by
  constructor
  · intro hst
    have hd := dom_mono hst.1
    have hne : dom s ≠ dom t := by
      intro he
      apply hst.2
      exact function_ext hs ht he ((function_subset_iff hs ht).mp hst.1).2
    exact ⟨hds.mem_of_subset_of_ne hdt hd hne, function_eq_restrict_of_subset hs ht hst.1⟩
  · rintro ⟨hd, he⟩
    refine ⟨he ▸ restrict_subset t (dom s), ?_⟩
    intro hst
    exact hdt.not_mem_self ((congrArg dom hst) ▸ hd)

/-- **Source:** Jech, Chapter 9, comparison of prefixes in Lemma 9.25, p.119.
**Statement:** Proper inclusion of two ordinal-domain restrictions of one function is equivalent to strict comparison of their lengths.
**Proof:** Restriction domains recover the lengths, while restricting a later prefix again gives the earlier prefix.
**Formalization:** Only the two ordinal length bounds inside the original domain are required. -/
theorem restrict_treeSequenceLT_iff {f a b : V} (hf : IsFunction f)
    (ha : IsOrdinal a) (hb : IsOrdinal b) (haf : a ⊆ˢ dom f) (hbf : b ⊆ˢ dom f) :
    TreeSequenceLT (restrict f a) (restrict f b) ↔ a ∈ˢ b := by
  have hda := dom_restrict_eq_of_subset haf
  have hdb := dom_restrict_eq_of_subset hbf
  rw [ordinal_function_proper_subset_iff (restrict_isFunction hf a) (restrict_isFunction hf b)
    (hda.symm ▸ ha) (hdb.symm ▸ hb), hda, hdb]
  exact ⟨fun h => h.1, fun h => ⟨h, (restrict_restrict_subset f (hb.subset_of_mem h)).symm⟩⟩

/-- **Source:** Jech, Chapter 9, the union of prefix levels in Lemma 9.25, p.119.
**Definition:** The prefix tree contains the restrictions of every family member to all ordinal lengths below the given bound.
**Rationale:** Replacement and Union collect the proposed nodes before the tree laws are proved.
**Formalization:** This is an actual bounded internal carrier, built from the existing prefix-set construction. -/
noncomputable def ordinalPrefixTree (k F : V) : V := sUnion (image (prefixSet k) F)

/-- **Source:** Jech, Chapter 9, membership in the sequence tree of Lemma 9.25, p.119.
**Statement:** A prefix-tree node is exactly a restriction of one family member to one length in the bound.
**Proof:** Expand Union and the two Replacement images.
**Formalization:** The characterization does not yet require functionality. -/
theorem mem_ordinalPrefixTree {k F s : V} :
    s ∈ˢ ordinalPrefixTree k F ↔ ∃ f, f ∈ˢ F ∧ ∃ a, a ∈ˢ k ∧ s = restrict f a := by
  constructor
  · intro hs
    obtain ⟨P, hP, hsP⟩ := mem_sUnion.mp hs
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hP
    obtain ⟨a, ha, he⟩ := mem_image.mp hsP
    exact ⟨f, hf, a, ha, he⟩
  · rintro ⟨f, hf, a, ha, he⟩
    exact mem_sUnion.mpr ⟨prefixSet k f, mem_image.mpr ⟨f, hf, rfl⟩,
      mem_image.mpr ⟨a, ha, he⟩⟩

/-- **Source:** Jech, Chapter 9, ordinal-domain nodes in Lemma 9.25, p.119.
**Statement:** Every node of a common-domain prefix tree is a function whose exact ordinal domain belongs to the common length bound.
**Proof:** A restriction length is a subset of the original ordinal domain, so the exact restriction-domain law applies.
**Formalization:** The original value carrier remains a common range bound for all nodes. -/
theorem ordinalPrefixTree_function {k F A s : V} (hk : IsOrdinal k)
    (hF : F ⊆ˢ functionSet k A) (hs : s ∈ˢ ordinalPrefixTree k F) :
    dom s ∈ˢ k ∧ IsFunctionFrom s (dom s) A := by
  obtain ⟨f, hf, a, ha, rfl⟩ := mem_ordinalPrefixTree.mp hs
  have hfun := mem_functionSet.mp (hF f hf)
  have had : a ⊆ˢ dom f := hfun.2.1.symm ▸ hk.subset_of_mem ha
  refine ⟨(dom_restrict_eq_of_subset had).symm ▸ ha,
    restrict_isFunction hfun.1 a, rfl, ?_⟩
  exact Subset.trans (ran_mono (restrict_subset f a)) hfun.2.2

/-- **Source:** Jech, Chapter 9, closure under earlier prefixes in Lemma 9.25, p.119.
**Statement:** Restricting a prefix-tree node to a smaller ordinal length gives another node of the same tree.
**Proof:** A second restriction reduces to the smaller original restriction, and transitivity keeps that length below the common bound.
**Formalization:** The exact internal restriction graph is retained. -/
theorem ordinalPrefixTree_restrict {k F A s a : V} (hk : IsOrdinal k)
    (hF : F ⊆ˢ functionSet k A) (hs : s ∈ˢ ordinalPrefixTree k F) (ha : a ∈ˢ dom s) :
    restrict s a ∈ˢ ordinalPrefixTree k F := by
  obtain ⟨f, hf, b, hb, rfl⟩ := mem_ordinalPrefixTree.mp hs
  have hfun := mem_functionSet.mp (hF f hf)
  have hbd : b ⊆ˢ dom f := hfun.2.1.symm ▸ hk.subset_of_mem hb
  rw [dom_restrict_eq_of_subset hbd] at ha
  exact mem_ordinalPrefixTree.mpr ⟨f, hf, a, hk.transitive b a hb ha,
    restrict_restrict_subset f ((hk.mem hb).subset_of_mem ha)⟩

/-- **Source:** Jech, Chapter 9, predecessor histories in the sequence tree of Lemma 9.25, p.119.
**Statement:** Restricting a node to earlier domain ordinals is an internal order isomorphism from its domain onto its predecessor set.
**Proof:** Restriction lengths recover domains and hence injectivity; every proper subfunction is the corresponding restriction, giving surjectivity and exact order reflection.
**Formalization:** The isomorphism witness is the actual graph of the restriction assignment on the node's domain. -/
theorem ordinalPrefixTree_predecessor_isomorphism {k F A s : V} (hk : IsOrdinal k)
    (hF : F ⊆ˢ functionSet k A) (hs : s ∈ˢ ordinalPrefixTree k F) :
    IsOrderIsomorphism (fun x y : V => x ∈ˢ y) TreeSequenceLT (dom s)
      (initialSegment TreeSequenceLT (ordinalPrefixTree k F) s)
      (graph (dom s) (restrict s)) := by
  have hsf := ordinalPrefixTree_function hk hF hs
  have hds := hk.mem hsf.1
  have hdom : ∀ a, a ∈ˢ dom s → dom (restrict s a) = a :=
    fun a ha => dom_restrict_eq_of_subset (hds.subset_of_mem ha)
  refine ⟨graph_isBijectionFrom ?_ ?_ ?_, ?_⟩
  · intro a ha
    refine mem_initialSegment.mpr ⟨ordinalPrefixTree_restrict hk hF hs ha,
      restrict_subset s a, ?_⟩
    intro he
    have hd : a = dom s := (hdom a ha).symm.trans (congrArg dom he)
    exact hds.not_mem_self (hd ▸ ha)
  · intro a b ha hb he
    have hd := congrArg dom he
    rwa [hdom a ha, hdom b hb] at hd
  · intro t ht
    have ht' := mem_initialSegment.mp ht
    have htf := ordinalPrefixTree_function hk hF ht'.1
    have h := (ordinal_function_proper_subset_iff htf.2.1 hsf.2.1
      (hk.mem htf.1) hds).mp ht'.2
    exact ⟨dom t, h.1, h.2.symm⟩
  · intro a ha b hb
    rw [value_graph_on _ _ ha, value_graph_on _ _ hb]
    exact (restrict_treeSequenceLT_iff hsf.2.1 (hds.mem ha) (hds.mem hb)
      (hds.subset_of_mem ha) (hds.subset_of_mem hb)).symm

/-- **Source:** Jech, Chapter 9, the tree asserted in the converse of Lemma 9.25, p.119.
**Statement:** All proper prefixes of a family of functions on one ordinal form a tree under proper graph inclusion.
**Proof:** Proper inclusion is a strict partial order, and each predecessor set is isomorphic to the node's domain ordinal.
**Formalization:** The tree carrier, predecessor sets, and their isomorphism graphs are actual internal sets. -/
theorem ordinalPrefixTree_isTree {k F A : V} (hk : IsOrdinal k)
    (hF : F ⊆ˢ functionSet k A) : IsTreeOn TreeSequenceLT (ordinalPrefixTree k F) := by
  refine ⟨treeSequence_strictOrder _, ?_⟩
  intro s hs
  exact (ordinalPrefixTree_predecessor_isomorphism hk hF hs).wellOrder_target
    (hk.mem (ordinalPrefixTree_function hk hF hs).1).wellOrder

/-- **Source:** Jech, Chapter 9, levels of the sequence tree in Lemma 9.25, p.119.
**Statement:** The height of a prefix-tree node is exactly its domain ordinal.
**Proof:** The inverse predecessor isomorphism identifies its order type with that ordinal.
**Formalization:** This is equality of actual ordinal sets, not merely equality of cardinalities. -/
theorem ordinalPrefixTree_nodeHeight {k F A s : V} (hk : IsOrdinal k)
    (hF : F ⊆ˢ functionSet k A) (hs : s ∈ˢ ordinalPrefixTree k F) :
    nodeHeight TreeSequenceLT (ordinalPrefixTree k F) s = dom s := by
  exact orderType_eq_of_isomorphic (hk.mem (ordinalPrefixTree_function hk hF hs).1)
    ⟨inverse (graph (dom s) (restrict s)),
      (ordinalPrefixTree_predecessor_isomorphism hk hF hs).inverse⟩

/-- **Source:** Jech, Chapter 9, the families U-alpha in Lemma 9.25, p.119.
**Statement:** Below the common length bound, each prefix-tree level is exactly the family of restrictions to that ordinal.
**Proof:** Node height equals domain; exact restriction domains identify its prefix length with the level index.
**Formalization:** Gives an exact equality between the tree-level set and a Replacement image of the original function family. -/
theorem ordinalPrefixTree_level {k F A a : V} (hk : IsOrdinal k)
    (hF : F ⊆ˢ functionSet k A) (ha : a ∈ˢ k) :
    treeLevel TreeSequenceLT (ordinalPrefixTree k F) a = image (fun f => restrict f a) F := by
  apply ext
  intro s
  constructor
  · intro hs
    have hs' := mem_treeLevel.mp hs
    have hda : dom s = a := (ordinalPrefixTree_nodeHeight hk hF hs'.1).symm.trans hs'.2
    obtain ⟨f, hf, b, hb, he⟩ := mem_ordinalPrefixTree.mp hs'.1
    have hfun := mem_functionSet.mp (hF f hf)
    have hdb : dom (restrict f b) = b := dom_restrict_eq_of_subset
      (hfun.2.1.symm ▸ hk.subset_of_mem hb)
    have hba : b = a := hdb.symm.trans ((congrArg dom he).symm.trans hda)
    exact mem_image.mpr ⟨f, hf, hba ▸ he⟩
  · intro hs
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hs
    have hnode : restrict f a ∈ˢ ordinalPrefixTree k F :=
      mem_ordinalPrefixTree.mpr ⟨f, hf, a, ha, rfl⟩
    have hfun := mem_functionSet.mp (hF f hf)
    exact mem_treeLevel.mpr ⟨hnode, (ordinalPrefixTree_nodeHeight hk hF hnode).trans
      (dom_restrict_eq_of_subset (hfun.2.1.symm ▸ hk.subset_of_mem ha))⟩

/-- **Source:** Jech, Chapter 9, height of the sequence tree in Lemma 9.25, p.119.
**Statement:** If the original function family is nonempty, its proper-prefix tree has exactly the common ordinal height.
**Proof:** Every node domain is below that bound, and every smaller ordinal occurs as the domain of a prefix of one fixed family member.
**Formalization:** The zero-height boundary is included; no nonzero or limit assumption is needed for this height identity. -/
theorem ordinalPrefixTree_height {k F A : V} (hk : IsOrdinal k)
    (hF : F ⊆ˢ functionSet k A) (hne : ∃ f, f ∈ˢ F) :
    treeHeight TreeSequenceLT (ordinalPrefixTree k F) = k := by
  have hT := ordinalPrefixTree_isTree hk hF
  apply ext
  intro a
  rw [mem_treeHeight_iff hT]
  constructor
  · rintro ⟨s, hs, he⟩
    have hd := (ordinalPrefixTree_function hk hF hs).1
    exact (he.symm.trans (ordinalPrefixTree_nodeHeight hk hF hs)).symm ▸ hd
  · intro ha
    obtain ⟨f, hf⟩ := hne
    have hs : restrict f a ∈ˢ ordinalPrefixTree k F :=
      mem_ordinalPrefixTree.mpr ⟨f, hf, a, ha, rfl⟩
    have hfun := mem_functionSet.mp (hF f hf)
    exact ⟨restrict f a, hs, (ordinalPrefixTree_nodeHeight hk hF hs).trans
      (dom_restrict_eq_of_subset (hfun.2.1.symm ▸ hk.subset_of_mem ha))⟩

/-!
## The original functions determine long branches

Fix $f\in F$. Its prefixes form a chain with one node at
each level below $\kappa$. This chain is maximal: any node
comparable with every prefix must agree with the prefix of its
own length. Thus the prefixes form a branch of length exactly
$\kappa$.

At a limit length, distinct original functions give different
branches. For any coordinate $\xi<\kappa$, the prefix of
length $\xi+1$ is still in the branch and records the value
at $\xi$. Equality of the two prefix branches therefore
recovers equality at every coordinate. The limit hypothesis is
essential for this injectivity assertion: at a successor length,
proper prefixes need not record the last function value.

<details class="proof" markdown="1">
<summary>Proof of maximality and length</summary>

The restriction assignment is an internal order isomorphism
from $\kappa$ onto the prefixes of $f$, so they form a
well-ordered chain of that exact length. If a larger chain
contained a node $s$, compare $s$ with $f$ restricted to
$\operatorname{dom}(s)$. Their heights agree. Either strict
comparison would make that ordinal a member of itself, so the
nodes are equal and $s$ already belongs to the prefix chain.
This proves maximality directly, without Zorn or Choice.

</details>
-/

/-- **Source:** Jech, Chapter 9, branches corresponding to full functions in Lemma 9.25, p.119.
**Statement:** The restriction assignment is an order isomorphism from an ordinal domain onto the proper prefixes of a function on that domain.
**Proof:** Exact domains give injectivity, the image definition gives surjectivity, and prefix extension compares the domain lengths exactly.
**Formalization:** The witness is an actual graph with the ordinal as its exact domain. -/
theorem prefixSet_orderIsomorphism {k f A : V} (hk : IsOrdinal k)
    (hf : IsFunctionFrom f k A) :
    IsOrderIsomorphism (fun x y : V => x ∈ˢ y) TreeSequenceLT k (prefixSet k f)
      (graph k (restrict f)) := by
  have hdom : ∀ a, a ∈ˢ k → dom (restrict f a) = a :=
    fun a ha => dom_restrict_eq_of_subset (hf.2.1.symm ▸ hk.subset_of_mem ha)
  refine ⟨graph_isBijectionFrom (fun a ha => mem_image.mpr ⟨a, ha, rfl⟩) ?_ ?_, ?_⟩
  · intro a b ha hb he
    have hd := congrArg dom he
    rwa [hdom a ha, hdom b hb] at hd
  · intro s hs
    obtain ⟨a, ha, he⟩ := mem_image.mp hs
    exact ⟨a, ha, he.symm⟩
  · intro a ha b hb
    rw [value_graph_on _ _ ha, value_graph_on _ _ hb]
    exact (restrict_treeSequenceLT_iff hf.1 (hk.mem ha) (hk.mem hb)
      (hf.2.1.symm ▸ hk.subset_of_mem ha) (hf.2.1.symm ▸ hk.subset_of_mem hb)).symm

/-- **Source:** Jech, Chapter 9, actual branches in the sequence-tree construction of Lemma 9.25, p.119.
**Statement:** The prefixes of any original family member form a maximal branch in the prefix tree.
**Proof:** Prefixes are a well-ordered chain, and any node of a larger chain equals the prefix at its own level because strict comparison cannot preserve height.
**Formalization:** Maximality is proved directly for the actual prefix set, without an appeal to Zorn or Choice. -/
theorem ordinalPrefixTree_branch {k F A f : V} (hk : IsOrdinal k)
    (hF : F ⊆ˢ functionSet k A) (hf : f ∈ˢ F) :
    IsBranchOn TreeSequenceLT (ordinalPrefixTree k F) (prefixSet k f) := by
  have hfun := mem_functionSet.mp (hF f hf)
  have hT := ordinalPrefixTree_isTree hk hF
  have hsub : prefixSet k f ⊆ˢ ordinalPrefixTree k F := by
    intro s hs
    obtain ⟨a, ha, he⟩ := mem_image.mp hs
    exact mem_ordinalPrefixTree.mpr ⟨f, hf, a, ha, he⟩
  have hchain : IsChainOn TreeSequenceLT (ordinalPrefixTree k F) (prefixSet k f) :=
    ⟨hsub, (prefixSet_orderIsomorphism hk hfun).linearOrder_target hk.wellOrder.toLinearOrderOn⟩
  refine ⟨hchain, ?_⟩
  intro C hC hPC
  apply Subset.antisymm ?_ hPC
  intro s hs
  have hsT := hC.1 s hs
  have hsf := ordinalPrefixTree_function hk hF hsT
  have hp : restrict f (dom s) ∈ˢ prefixSet k f := mem_image.mpr ⟨dom s, hsf.1, rfl⟩
  have hpT := hsub _ hp
  have hpheight : nodeHeight TreeSequenceLT (ordinalPrefixTree k F) (restrict f (dom s)) = dom s :=
    (ordinalPrefixTree_nodeHeight hk hF hpT).trans
      (dom_restrict_eq_of_subset (hfun.2.1.symm ▸ hk.subset_of_mem hsf.1))
  rcases hC.2.trichotomy hs (hPC _ hp) with hlt | he | hgt
  · have h := nodeHeight_lt hT hsT hpT hlt
    rw [ordinalPrefixTree_nodeHeight hk hF hsT, hpheight] at h
    exact ((hk.mem hsf.1).not_mem_self h).elim
  · exact he.symm ▸ hp
  · have h := nodeHeight_lt hT hpT hsT hgt
    rw [ordinalPrefixTree_nodeHeight hk hF hsT, hpheight] at h
    exact ((hk.mem hsf.1).not_mem_self h).elim

/-- **Source:** Jech, Chapter 9, full-length branches in Lemma 9.25, p.119.
**Statement:** The branch of prefixes of a function on k has order type exactly k.
**Proof:** Invert the canonical restriction isomorphism and use uniqueness of the ordinal order type.
**Formalization:** This exact length statement includes empty and successor domains. -/
theorem prefixSet_branchLength {k f A : V} (hk : IsOrdinal k) (hf : IsFunctionFrom f k A) :
    branchLength TreeSequenceLT (prefixSet k f) = k :=
  orderType_eq_of_isomorphic hk
    ⟨inverse (graph k (restrict f)), (prefixSet_orderIsomorphism hk hf).inverse⟩

/-- **Source:** Jech, Chapter 9, distinct function branches in Lemma 9.25, p.119.
**Statement:** At a limit common domain, the family of prefix branches is equinumerous with the original function family.
**Proof:** Equality of prefix sets recovers each function value at a successor-length prefix, so the prefix assignment is injective and is onto its image.
**Formalization:** The equinumerosity is witnessed by the actual graph on the original family; the necessary limit-domain hypothesis is explicit. -/
theorem prefixBranchFamily_equinumerous {k F A : V} (hk : IsLimitOrdinal k)
    (hF : F ⊆ˢ functionSet k A) : EquinumerousSets (image (prefixSet k) F) F := by
  apply EquinumerousSets.symm
  refine ⟨graph F (prefixSet k), graph_isBijectionFrom
    (fun f hf => mem_image.mpr ⟨f, hf, rfl⟩) ?_ ?_⟩
  · intro f g hf hg he
    exact prefixSet_injective hk (mem_functionSet.mp (hF f hf))
      (mem_functionSet.mp (hF g hg)) he
  · intro B hB
    obtain ⟨f, hf, he⟩ := mem_image.mp hB
    exact ⟨f, hf, he.symm⟩

end Jech.Chapter09
