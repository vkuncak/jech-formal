import Jech.Chapter09.Trees
import Jech.Chapter05.Zorn

/-!
# Maximal branches and their predecessor histories

## Extending a chain to a branch

The word *maximal* in the definition of a branch has consequences. Under
AC every chain extends to a branch. Inside a tree, a maximal chain also
contains every predecessor of every one of its nodes. Consequently its
own order positions agree with the nodes' heights in the whole tree.

**Proposition.** Every internal chain in a partial order extends to an
internal maximal chain, assuming AC. Every branch of a tree is closed
under predecessors, its length is at most the tree height, and it has
exactly one node on each level below its length.

<details class="proof" markdown="1">
<summary>Existence of maximal extensions</summary>

Take the actual family of all chains containing the given chain; it is
a separated subset of the power set of the carrier. Order this family
by strict inclusion. The union of an inclusion-chain of such chains
is again a chain containing the original one. Zorn's lemma therefore
gives a maximal member. Its maximality in this family is exactly
maximality among all carrier chains extending it.

</details>

<details class="proof" markdown="1">
<summary>Predecessor closure and exact branch levels</summary>

Let $t$ lie on a branch and let $s<t$. Every node $x$ on the branch is
comparable with $s$. If $x<t$, both $x$ and $s$ lie in the well-ordered
history of $t$. If $x=t$ or $t<x$, then $s<x$. Thus adjoining $s$ would
still give a chain; maximality puts $s$ on the branch already.

The predecessor set of a branch node is therefore unchanged when we
restrict the carrier from the tree to the branch. The canonical
order-type map on the branch sends each node to its full tree height.
It is a bijection onto the branch length. This proves that the branch
meets each earlier level exactly once and no later level. Since every
such height is below the tree height, the branch length is at most that
height.

Only the maximal-extension theorem consumes AC. The structural facts
about a given maximal branch follow directly from the tree axioms.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, branch maximality after Definition 9.10, p.114.
**Statement:** The union of an inclusion-linearly-ordered family of chains is a chain.
**Proof:** Any two points occur in two family members, one of which contains the other; compare the points there.
**Formalization:** The family and its union are actual internal sets, with all member carriers explicitly bounded. -/
theorem chain_union {r : V → V → Prop} {T F : V} (hT : IsStrictOrderOn r T)
    (hF : ∀ C, C ∈ˢ F → IsChainOn r T C)
    (hcomp : ∀ C, C ∈ˢ F → ∀ B, B ∈ˢ F → C ⊆ˢ B ∨ B ⊆ˢ C) :
    IsChainOn r T (sUnion F) := by
  have hsub : sUnion F ⊆ˢ T := by
    intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hx
    exact (hF C hC).1 x hxC
  refine ⟨hsub, ⟨hT.mono hsub, ?_⟩⟩
  intro x y hx hy
  obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hx
  obtain ⟨B, hB, hyB⟩ := mem_sUnion.mp hy
  rcases hcomp C hC B hB with hCB | hBC
  · exact (hF B hB).2.trichotomy (hCB x hxC) hyB
  · exact (hF C hC).2.trichotomy hxC (hBC y hyB)

/-- **Source:** Jech, Chapter 9, existence of maximal chains underlying branch arguments, p.114; Chapter 5, Zorn's Lemma.
**Statement:** Every chain in an internal partial order extends to an actual maximal chain under AC.
**Proof:** Apply Zorn to the separated family of chain extensions ordered by strict inclusion; unions supply the chain upper bounds.
**Formalization:** The family is bounded by the carrier's power set, and the output is an internal subset, not an external maximal collection.
**Axiom note:** The explicit Choice parameter is passed to the already proved Zorn theorem. -/
theorem chain_extension (hAC : AxiomOfChoice V) {r : V → V → Prop} {T C : V}
    (hT : IsStrictOrderOn r T) (hC : IsChainOn r T C) :
    ∃ B, IsBranchOn r T B ∧ C ⊆ˢ B := by
  classical
  let F := sep (power T) (fun B => IsChainOn r T B ∧ C ⊆ˢ B)
  let q : V → V → Prop := fun A B => A ⊆ˢ B ∧ A ≠ B
  have hmem (B : V) (hB : B ∈ˢ F) : IsChainOn r T B ∧ C ⊆ˢ B := (mem_sep.mp hB).2
  have hq : IsStrictOrderOn q F := by
    refine ⟨fun _ h => h.2 rfl, ?_⟩
    intro A B E _ _ _ hAB hBE
    refine ⟨Subset.trans hAB.1 hBE.1, ?_⟩
    intro he
    exact hAB.2 (Subset.antisymm hAB.1 (he.symm ▸ hBE.1))
  have hne : ∃ B, B ∈ˢ F :=
    ⟨C, mem_sep.mpr ⟨mem_power.mpr hC.1, hC, Subset.refl C⟩⟩
  have hchains : HasChainUpperBounds q F := by
    intro K hK
    have hKchains : ∀ B, B ∈ˢ K → IsChainOn r T B :=
      fun B hB => (hmem B (hK.1 B hB)).1
    have hKcomp : ∀ A, A ∈ˢ K → ∀ B, B ∈ˢ K → A ⊆ˢ B ∨ B ⊆ˢ A := by
      intro A hA B hB
      rcases hK.2.2.trichotomy hA hB with hAB | he | hBA
      · exact Or.inl hAB.1
      · exact Or.inl (he ▸ Subset.refl A)
      · exact Or.inr hBA.1
    have hUnion := chain_union hT hKchains hKcomp
    have hCunion : C ⊆ˢ sUnion K := by
      obtain ⟨B, hB⟩ := hK.2.1
      exact Subset.trans (hmem B (hK.1 B hB)).2 (subset_union_of_mem hB)
    refine ⟨sUnion K, mem_sep.mpr ⟨mem_power.mpr hUnion.1, hUnion, hCunion⟩, ?_⟩
    intro B hB
    by_cases he : B = sUnion K
    · exact Or.inl he
    · exact Or.inr ⟨subset_union_of_mem hB, he⟩
  obtain ⟨B, hB, hmax⟩ := zorn hAC hq hne hchains
  refine ⟨B, ⟨(hmem B hB).1, ?_⟩, (hmem B hB).2⟩
  intro E hE hBE
  apply Classical.byContradiction
  intro hneEB
  have hEF : E ∈ˢ F := mem_sep.mpr
    ⟨mem_power.mpr hE.1, hE, Subset.trans (hmem B hB).2 hBE⟩
  exact hmax E hEF ⟨hBE, fun he => hneEB he.symm⟩

/-- **Source:** Jech, Chapter 9, closure of branches under predecessors, p.114.
**Definition:** A downward-closed subset contains every carrier predecessor of each of its members.
**Rationale:** Such a subtree preserves the complete history of every retained node.
**Formalization:** Both subset membership and the ambient-carrier bound are explicit. -/
def IsDownwardClosedOn (r : V → V → Prop) (T C : V) : Prop :=
  C ⊆ˢ T ∧ ∀ x, x ∈ˢ C → ∀ y, y ∈ˢ T → r y x → y ∈ˢ C

/-- **Source:** Jech, Chapter 9, predecessor-preserving subtrees, pp.114–115.
**Statement:** Restriction to a downward-closed carrier leaves the predecessor set of each retained node unchanged.
**Proof:** One inclusion uses the carrier inclusion, and the other uses predecessor closure.
**Formalization:** The result is equality of the actual internal initial segments. -/
theorem downwardClosed_initialSegment {r : V → V → Prop} {T C x : V}
    (hC : IsDownwardClosedOn r T C) (hx : x ∈ˢ C) :
    initialSegment r C x = initialSegment r T x := by
  apply ext
  intro y
  constructor
  · intro hy
    exact mem_initialSegment.mpr ⟨hC.1 y (mem_initialSegment.mp hy).1, (mem_initialSegment.mp hy).2⟩
  · intro hy
    have hy' := mem_initialSegment.mp hy
    exact mem_initialSegment.mpr ⟨hC.2 x hx y hy'.1 hy'.2, hy'.2⟩

/-- **Source:** Jech, Chapter 9, heights in predecessor-preserving subtrees, pp.114–115.
**Statement:** A downward-closed restriction preserves every retained node's height.
**Proof:** The node's predecessor carriers are equal, hence have the same order type.
**Formalization:** This distinguishes valid height preservation from unrestricted subtree restriction. -/
theorem downwardClosed_nodeHeight {r : V → V → Prop} {T C x : V}
    (hC : IsDownwardClosedOn r T C) (hx : x ∈ˢ C) :
    nodeHeight r C x = nodeHeight r T x := by
  unfold nodeHeight
  rw [downwardClosed_initialSegment hC hx]

/-- **Source:** Jech, Chapter 9, maximal-chain arguments for branches, p.114.
**Statement:** A carrier point comparable with every member of a chain can be adjoined while preserving the chain property.
**Proof:** The inherited strict laws persist, and the new comparisons handle exactly the pairs involving the adjoined point.
**Formalization:** The extended chain is the actual union with a singleton. -/
theorem IsChainOn.adjoin {r : V → V → Prop} {T C s : V} (hT : IsStrictOrderOn r T)
    (hC : IsChainOn r T C) (hs : s ∈ˢ T)
    (hcomp : ∀ x, x ∈ˢ C → r x s ∨ x = s ∨ r s x) :
    IsChainOn r T (binUnion C (sing s)) := by
  have hsub : binUnion C (sing s) ⊆ˢ T := by
    intro x hx
    exact (mem_binUnion.mp hx).elim (hC.1 x) (fun h => (mem_sing.mp h).symm ▸ hs)
  refine ⟨hsub, ⟨hT.mono hsub, ?_⟩⟩
  intro x y hx hy
  rcases mem_binUnion.mp hx with hx | hx <;> rcases mem_binUnion.mp hy with hy | hy
  · exact hC.2.trichotomy hx hy
  · have he := mem_sing.mp hy
    subst y
    exact hcomp x hx
  · have he := mem_sing.mp hx
    subst x
    rcases hcomp y hy with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inl h
  · exact Or.inr (Or.inl ((mem_sing.mp hx).trans (mem_sing.mp hy).symm))

/-- **Source:** Jech, Chapter 9, branches and predecessor histories after (9.8), p.114.
**Statement:** Every maximal branch of a tree is downward closed.
**Proof:** A predecessor of a branch node is comparable with every branch member, so adjoining it preserves the chain; maximality forces it to be present already.
**Formalization:** Uses the source's maximal-chain definition, without assuming cofinality or an external path presentation. -/
theorem IsBranchOn.downwardClosed {r : V → V → Prop} {T B : V}
    (hB : IsBranchOn r T B) (hT : IsTreeOn r T) : IsDownwardClosedOn r T B := by
  refine ⟨hB.1.1, ?_⟩
  intro t ht s hs hst
  have hcomp : ∀ x, x ∈ˢ B → r x s ∨ x = s ∨ r s x := by
    intro x hx
    rcases hB.1.2.trichotomy hx ht with hxt | he | htx
    · exact (hT.predecessors t (hB.1.1 t ht)).trichotomy
        (mem_initialSegment.mpr ⟨hB.1.1 x hx, hxt⟩) (mem_initialSegment.mpr ⟨hs, hst⟩)
    · exact Or.inr (Or.inr (he.symm ▸ hst))
    · exact Or.inr (Or.inr (hT.trans hs (hB.1.1 t ht) (hB.1.1 x hx) hst htx))
  have hchain := hB.1.adjoin hT.toIsStrictOrderOn hs hcomp
  have he := hB.2 _ hchain (fun x hx => mem_binUnion.mpr (Or.inl hx))
  exact he ▸ mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))

/-- **Source:** Jech, Chapter 9, branch positions and node levels, p.114.
**Statement:** On a maximal branch, the canonical order-type map evaluates to the node's height in the whole tree.
**Proof:** Branch predecessor closure identifies the restricted predecessor set with the full tree history.
**Formalization:** The equality concerns the existing actual order-type graph. -/
theorem branch_orderTypeMap_value {r : V → V → Prop} {T B x : V}
    (hT : IsTreeOn r T) (hB : IsBranchOn r T B) (hx : x ∈ˢ B) :
    value (orderTypeMap r B) x = nodeHeight r T x := by
  rw [value_orderTypeMap hx, downwardClosed_initialSegment (hB.downwardClosed hT) hx]
  rfl

/-- **Source:** Jech, Chapter 9, exact branch-level range, p.114.
**Statement:** The branch length is exactly the internal image of the full tree heights of its nodes.
**Proof:** The canonical branch order-type map is onto its length and evaluates to the full node-height assignment.
**Formalization:** This is an equality of internal ordinals and Replacement images. -/
theorem branchLength_eq_nodeHeights {r : V → V → Prop} {T B : V}
    (hT : IsTreeOn r T) (hB : IsBranchOn r T B) :
    branchLength r B = image (nodeHeight r T) B := by
  have he := (orderTypeMap_isomorphism (hT.chain_wellOrder hB.1)).1.2.2
  rw [orderTypeMap, ran_graph_eq_image] at he
  change image (nodeHeight r B) B = branchLength r B at he
  refine he.symm.trans ?_
  apply image_congr
  intro x hx
  exact downwardClosed_nodeHeight (hB.downwardClosed hT) hx

/-- **Source:** Jech, Chapter 9, comparison of branch length and tree height, p.114.
**Statement:** No branch is longer than its tree's height.
**Proof:** Every height attained on the branch is attained in the whole tree; the exact image descriptions give inclusion.
**Formalization:** The conclusion compares ordinal lengths, not just cardinalities. -/
theorem branchLength_le_treeHeight {r : V → V → Prop} {T B : V}
    (hT : IsTreeOn r T) (hB : IsBranchOn r T B) : branchLength r B ⊆ˢ treeHeight r T := by
  rw [branchLength_eq_nodeHeights hT hB, treeHeight_eq_image hT]
  intro a ha
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  exact mem_image.mpr ⟨x, hB.1.1 x hx, rfl⟩

/-- **Source:** Jech, Chapter 9, one branch node at each earlier level, p.114.
**Statement:** A branch has exactly one node of every height below its length.
**Proof:** The inverse canonical branch order-type map supplies the node; injectivity of the same map proves uniqueness.
**Formalization:** The witness lies in the actual intersection of the branch with the specified tree level. -/
theorem branch_at_height {r : V → V → Prop} {T B a : V}
    (hT : IsTreeOn r T) (hB : IsBranchOn r T B) (ha : a ∈ˢ branchLength r B) :
    ∃ x, x ∈ˢ inter B (treeLevel r T a) ∧
      ∀ y, y ∈ˢ inter B (treeLevel r T a) → y = x := by
  let f := orderTypeMap r B
  have hf := (orderTypeMap_isomorphism (hT.chain_wellOrder hB.1)).1
  let x := value (inverse f) a
  have hx : x ∈ˢ B := function_value_mem (inverse_isBijectionFrom hf).1 ha
  have hxa : nodeHeight r T x = a :=
    (branch_orderTypeMap_value hT hB hx).symm.trans (bijection_value_inverse hf ha)
  refine ⟨x, mem_inter.mpr ⟨hx, mem_treeLevel.mpr ⟨hB.1.1 x hx, hxa⟩⟩, ?_⟩
  intro y hy
  have hy' := mem_inter.mp hy
  apply bijection_value_injective hf hy'.1 hx
  rw [branch_orderTypeMap_value hT hB hy'.1, branch_orderTypeMap_value hT hB hx,
    (mem_treeLevel.mp hy'.2).2, hxa]

end Jech.Chapter09
