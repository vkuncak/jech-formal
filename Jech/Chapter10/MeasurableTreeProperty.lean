import Jech.Chapter10.MeasuredTreeCones
import Jech.Chapter10.MeasurableInaccessible
import Jech.Chapter09.TreePropertyPartition

/-!
# Every measurable cardinal is weakly compact

## Lemma 10.18

**Statement.** Every measurable cardinal is weakly compact.

Lemma 10.4 has already shown that a measurable cardinal
$\kappa$ is inaccessible. By Lemma 9.26, it remains to prove
the tree property. Let $T$ be an arbitrary actual tree of
height $\kappa$ with levels of size less than $\kappa$.
The proved level-union estimate gives $|T|=\kappa$. Transport
a witnessing cardinal measure through a bijection
$e:\kappa\to T$.

This produces a $\kappa$-complete ultrafilter on the original
node carrier, excluding every set smaller than $\kappa$.
The preceding construction now gives the set $B$ of all nodes
with large strict successor cones. It is a chain and meets
every level. We check maximality rather than treating every
cofinal chain as a branch by definition: if $C$ is a chain
containing $B$ and $x\in C$, take the node of $B$ at the
height of $x$. Injectivity of height on the chain $C$ identifies
the two nodes. Thus $C=B$.

The height graph is a bijection between this branch and
$\kappa$, so its cardinal size is exactly $\kappa$; its
ordinal length is exactly $\kappa$ as well. This proves the
tree property with an actual maximal branch. Combining it with
inaccessibility proves the original partition-based weak
compactness predicate from Chapter 9.

<details class="proof" markdown="1">
<summary>Proof of the tree property and Lemma 10.18</summary>

Use the existing cardinality calculation to obtain the bijection
$e$. Pushforward preserves the ultrafilter and completeness laws.
For a small target subset, its inverse image under the injection
$e$ is small, so that target subset cannot belong to the
pushforward. These are exactly the hypotheses of the measured
cone construction.

The cone chain's height image is all of $\kappa$. To prove
it is a branch, compare any member of a containing chain with
the cone-chain member at the same height. The previously proved
height-injectivity theorem makes them equal. The full height
image gives cofinality; the regular-cardinal cofinal-chain
calculation supplies its equinumerosity with $\kappa$, and the
branch-length theorem gives its exact length.

The construction works for every tree in the tree-property
definition. Finally apply the proved inaccessible-plus-tree-property
implication of Lemma 9.26. AC is explicit for the arbitrary
cardinality bijection and the small initial-level union bound.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07 Jech.Chapter09

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, exact branch conclusion in Lemma 10.18, p.134.
**Statement:** The measured-cone set itself is a maximal branch of full cardinal size and exact length.
**Proof:** Its full height image gives cofinality; height injectivity makes every containing chain equal to it, and the existing size and branch-length theorems give both exact comparisons.
**Formalization:** Retains the actual set of nodes with large strict successor cones as the branch witness. -/
theorem measuredTreeCones_full_branch (hAC : AxiomOfChoice V)
    {r : V → V → Prop} {T U k : V} (hk : IsRegularCardinal k)
    (hT : IsTreeOn r T) (hheight : treeHeight r T = k) (hU : IsUltrafilterOn U T)
    (hc : IsKappaCompleteFilterOn U T k)
    (hsmall : ∀ A, A ⊆ˢ T → CardinalLT A k → ¬ A ∈ˢ U)
    (hlevels : ∀ b, b ∈ˢ k → CardinalLT (treeLevel r T b) k) :
    IsBranchOn r T (measuredTreeCones r T U) ∧
      EquinumerousSets (measuredTreeCones r T U) k ∧
      branchLength r (measuredTreeCones r T U) = k := by
  have hchain := measuredTreeCones_chain hT hU
  have himage := measuredTreeCones_height_image hAC hk hT hheight hU hc hsmall hlevels
  have hbranch : IsBranchOn r T (measuredTreeCones r T U) := by
    refine ⟨hchain, ?_⟩
    intro C hC hBC
    apply Subset.antisymm _ hBC
    intro x hx
    have hxk : nodeHeight r T x ∈ˢ k := hheight ▸ nodeHeight_mem_treeHeight (hC.1 x hx)
    have hximage : nodeHeight r T x ∈ˢ image (nodeHeight r T) (measuredTreeCones r T U) :=
      himage.symm ▸ hxk
    obtain ⟨y, hy, he⟩ := mem_image.mp hximage
    have hxy := chain_nodeHeight_injective hT hC hx (hBC y hy) he
    exact hxy.symm ▸ hy
  have hlim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  have hcof : IsCofinalSubset (image (nodeHeight r T) (measuredTreeCones r T U)) k := by
    rw [himage]
    exact ⟨Subset.refl _, (hk.1.ordinal.limit_iff_union_eq).mp hlim⟩
  have hsize := cofinal_chain_equinumerous hk hT hchain hcof
  exact ⟨hbranch, hsize, branchLength_eq_of_full_size hk.1 hT hheight hbranch hsize⟩

/-- **Source:** Jech, Chapter 10, tree-property proof in Lemma 10.18, p.134.
**Statement:** Every measurable cardinal has the tree property for actual small-level trees.
**Proof:** Transport its cardinal measure to the node carrier through a proved cardinality bijection, then use the constructed full measured-cone branch.
**Formalization:** Proves the exact existing tree-property predicate, including branch maximality and full cardinal size.
**Axiom note:** AC is explicit for carrier comparison and the regular small-union estimate. -/
theorem IsMeasurableCardinal.treeProperty (hAC : AxiomOfChoice V) {k : V}
    (hk : IsMeasurableCardinal k) : HasTreeProperty k := by
  obtain ⟨U, hU⟩ := hk.2.2
  refine ⟨hk.regular, hk.2.1, ?_⟩
  intro r T hT hheight hlevels
  obtain ⟨e, he⟩ := (small_levels_tree_equinumerous hAC hk.regular hT hheight hlevels).symm
  let W := pushforwardFilter e U T
  have hW : IsUltrafilterOn W T := exercise_7_5 hU.toIsUltrafilterOn he.1
  have hc : IsKappaCompleteFilterOn W T k :=
    kappaCompleteFilter_pushforward hk.1 hU.toIsKappaCompleteFilterOn he.1
  have hs : ∀ A, A ⊆ˢ T → CardinalLT A k → ¬ A ∈ˢ W := by
    intro A _ hsmall
    exact hU.pushforward_small_not_mem ⟨he.1, he.2.1⟩ hsmall
  have hbranch := measuredTreeCones_full_branch hAC hk.regular hT hheight hW hc hs hlevels
  exact ⟨measuredTreeCones r T W, hbranch.1, hbranch.2.1⟩

/-- **Source:** Jech, Chapter 10, Lemma 10.18, p.134.
**Statement:** Every measurable cardinal is weakly compact.
**Proof:** Combine the already proved inaccessibility theorem with the actual measurable-cardinal tree-property construction and Lemma 9.26(ii).
**Formalization:** Weak compactness is the original binary pair partition predicate, not a new definition by the desired characterization.
**Axiom note:** AC is explicit. -/
theorem lemma_10_18 (hAC : AxiomOfChoice V) {k : V} (hk : IsMeasurableCardinal k) :
    IsWeaklyCompactCardinal k :=
  lemma_9_26_ii hAC (lemma_10_4 hAC hk) (hk.treeProperty hAC)

end Jech.Chapter10
