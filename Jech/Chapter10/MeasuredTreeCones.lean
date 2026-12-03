import Jech.Chapter10.CompleteUltrafilterUnions
import Jech.Chapter09.LargeTreeCones

/-!
# Successor cones of measure one form a cofinal chain

## The branch construction for Lemma 10.18

Let $T$ be a tree of height a regular cardinal $\kappa$, with
every level smaller than $\kappa$. Suppose $U$ is a
$\kappa$-complete ultrafilter on its node carrier and no set
smaller than $\kappa$ belongs to $U$. Define

$$B=\{x\in T:\{t\in T:x<t\}\in U\}.$$

Two nodes of $B$ are comparable. Their strict successor cones
are both large, so their intersection is nonempty. A common
successor has a linearly ordered predecessor set containing both
nodes. Thus $B$ is an actual chain in the original tree order.

To show that $B$ meets level $\alpha$, discard all nodes
at height at most $\alpha$. The discarded set is small by
regularity and the small-level hypotheses, so the remaining
nodes form a large set. Each remaining node has an ancestor on
level $\alpha$. Consequently the union of the successor cones
of the nodes on that level is large. There are fewer than
$\kappa$ such cones, so the complete-ultrafilter union lemma
makes one of them large. Its root belongs to $B$ and has
height exactly $\alpha$.

We therefore obtain the exact identity

$$\{\operatorname{ht}(x):x\in B\}=\kappa.$$

This constructs the cofinal chain required for the tree property.
A chain has at most one node at each height. Any larger chain
would add a node on a level already occupied by this chain, so
the measured-cone chain itself will be a maximal branch. No branch
witness is assumed as part of the ultrafilter hypotheses.

<details class="proof" markdown="1">
<summary>Proof of comparability and exact level coverage</summary>

For comparability, intersect the two large cones and take a point
of that nonempty filter member. Both roots belong to its actual
predecessor set, whose tree axiom supplies trichotomy.

For level coverage, use the earlier actual set of closed initial
levels and its strict cardinal bound. Its complement is large
by the ultrafilter decision law. An undiscarded node has height
strictly above $\alpha$: ordinal trichotomy excludes equality
and every smaller height. The proved predecessor-at-height
theorem supplies a predecessor of height $\alpha$, placing
the original node in one cone from the level-indexed family.
Upward closure makes that union large. The complement-image
argument for a small union then supplies a large cone. The
height image cannot exceed the tree height, completing equality.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07 Jech.Chapter09

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, the branch set in Lemma 10.18, p.134.
**Definition:** Retain precisely the nodes whose actual strict successor cone belongs to the supplied ultrafilter.
**Rationale:** Large cones must overlap, forcing their roots into one branch.
**Formalization:** The node set is an actual Separation subset of the given tree carrier. -/
noncomputable def measuredTreeCones (r : V → V → Prop) (T U : V) : V :=
  sep T (fun x => treeSuccessorsIn r T x ∈ˢ U)

/-- **Source:** Jech, Chapter 10, comparability in Lemma 10.18, p.134.
**Statement:** Nodes with large strict successor cones form a chain for every ultrafilter on a tree carrier.
**Proof:** Intersect two large cones; their common successor has a linearly ordered predecessor set containing both roots.
**Formalization:** Constructs the exact carrier-restricted chain relation from filter properness and the tree axiom. -/
theorem measuredTreeCones_chain {r : V → V → Prop} {T U : V}
    (hT : IsTreeOn r T) (hU : IsUltrafilterOn U T) :
    IsChainOn r T (measuredTreeCones r T U) := by
  refine ⟨sep_subset, ⟨hT.toIsStrictOrderOn.mono sep_subset, ?_⟩⟩
  intro x y hx hy
  have hx' := mem_sep.mp hx
  have hy' := mem_sep.mp hy
  obtain ⟨t, ht⟩ := nonempty_iff_ne_empty.mpr
    (hU.member_ne_empty (hU.inter_mem hx'.2 hy'.2))
  have htx := mem_sep.mp (mem_inter.mp ht).1
  have hty := mem_sep.mp (mem_inter.mp ht).2
  exact (hT.predecessors t htx.1).trichotomy
    (mem_initialSegment.mpr ⟨hx'.1, htx.2⟩) (mem_initialSegment.mpr ⟨hy'.1, hty.2⟩)

/-- **Source:** Jech, Chapter 10, level coverage in Lemma 10.18, p.134.
**Statement:** The large-cone chain meets every level below the regular cardinal when the ultrafilter is kappa-complete and excludes smaller sets.
**Proof:** The complement of the small closed initial levels is large and covered by the smaller family of cones rooted at the level; one of those cones must be large.
**Formalization:** The initial levels, ancestor witnesses, cone image and cardinal bounds are constructed and proved.
**Axiom note:** AC is explicit for the regular small-union bound on the initial levels. -/
theorem measuredTreeCones_meets_level (hAC : AxiomOfChoice V)
    {r : V → V → Prop} {T U k a : V} (hk : IsRegularCardinal k)
    (hT : IsTreeOn r T) (hU : IsUltrafilterOn U T)
    (hc : IsKappaCompleteFilterOn U T k)
    (hsmall : ∀ A, A ⊆ˢ T → CardinalLT A k → ¬ A ∈ˢ U)
    (hlevels : ∀ b, b ∈ˢ k → CardinalLT (treeLevel r T b) k) (ha : a ∈ˢ k) :
    ∃ x, x ∈ˢ measuredTreeCones r T U ∧ nodeHeight r T x = a := by
  let D := diff T (treeInitialLevels r T a)
  have hD : D ∈ˢ U := (hU.not_mem_iff_complement sep_subset).mp
    (hsmall (treeInitialLevels r T a) sep_subset (treeInitialLevels_small hAC hk ha hlevels))
  let H := image (treeSuccessorsIn r T) (treeLevel r T a)
  have hH : H ⊆ˢ power T := by
    intro C hC
    obtain ⟨x, _, rfl⟩ := mem_image.mp hC
    exact mem_power.mpr sep_subset
  have hcover : D ⊆ˢ sUnion H := by
    intro t ht
    have ht' := mem_diff.mp ht
    have hno : ¬ nodeHeight r T t ∈ˢ vsucc a :=
      fun h => ht'.2 (mem_sep.mpr ⟨ht'.1, h⟩)
    have habove : a ∈ˢ nodeHeight r T t := by
      rcases (hk.1.ordinal.mem ha).trichotomy (nodeHeight_ordinal hT ht'.1) with h | he | h
      · exact h
      · exact (hno (mem_vsucc.mpr (Or.inr he.symm))).elim
      · exact (hno (mem_vsucc.mpr (Or.inl h))).elim
    obtain ⟨x, hx, _⟩ := tree_predecessor_at_height hT ht'.1 habove
    have hx' := mem_initialSegment.mp hx.1
    exact mem_sUnion.mpr ⟨treeSuccessorsIn r T x,
      mem_image.mpr ⟨x, mem_treeLevel.mpr ⟨hx'.1, hx.2⟩, rfl⟩,
      mem_sep.mpr ⟨ht'.1, hx'.2⟩⟩
  have hlarge : sUnion H ∈ˢ U := hU.upwards hD (by
    intro t ht
    obtain ⟨C, hC, htC⟩ := mem_sUnion.mp ht
    exact mem_power.mp (hH C hC) t htC) hcover
  obtain ⟨C, hC, hCU⟩ := completeUltrafilter_small_union_member hk.1 hU hc hH
    (cardinalSmall_image hk.1 (hlevels a ha) (treeSuccessorsIn r T)) hlarge
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hC
  exact ⟨x, mem_sep.mpr ⟨(mem_treeLevel.mp hx).1, hCU⟩, (mem_treeLevel.mp hx).2⟩

/-- **Source:** Jech, Chapter 10, full height of the branch constructed in Lemma 10.18, p.134.
**Statement:** In a tree of height kappa, the height image of the measured-cone chain is exactly kappa.
**Proof:** Every node height lies below the tree height, and the preceding level theorem realizes every smaller height.
**Formalization:** Equality of the actual Replacement image with the internal cardinal ordinal. -/
theorem measuredTreeCones_height_image (hAC : AxiomOfChoice V)
    {r : V → V → Prop} {T U k : V} (hk : IsRegularCardinal k)
    (hT : IsTreeOn r T) (hheight : treeHeight r T = k) (hU : IsUltrafilterOn U T)
    (hc : IsKappaCompleteFilterOn U T k)
    (hsmall : ∀ A, A ⊆ˢ T → CardinalLT A k → ¬ A ∈ˢ U)
    (hlevels : ∀ b, b ∈ˢ k → CardinalLT (treeLevel r T b) k) :
    image (nodeHeight r T) (measuredTreeCones r T U) = k := by
  apply ext
  intro a
  constructor
  · intro ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact hheight ▸ nodeHeight_mem_treeHeight (mem_sep.mp hx).1
  · intro ha
    obtain ⟨x, hx, he⟩ := measuredTreeCones_meets_level hAC hk hT hU hc hsmall hlevels ha
    exact mem_image.mpr ⟨x, hx, he.symm⟩

end Jech.Chapter10
