import Jech.Chapter04.PolishBaireImage
import Jech.Chapter04.SequentialTrees

/-!
# Closed subspaces of complete separable metric spaces

## A countable dense set without arbitrary point selections

To prove that a closed subspace is Polish, restricting the complete
metric is straightforward. Separability needs more care: the points
of a countable dense set in the whole space need not lie in the
closed subset. Selecting an arbitrary point from each basic open
set that meets the subset would conceal a countable choice principle.

The constructions already proved for Baire space provide a specified
alternative. A closed Baire set is the path set of its associated
tree. Through each node, extend by the least available successor
at every stage. The resulting canonical branches form a countable
dense subset: every basic neighborhood contains the branch through
its defining node.

A nonempty complete separable metric space is a continuous image of
Baire space. The preimage of a closed subset is closed in Baire
space, so its canonical countable dense branch set maps to a
countable dense subset of the desired closed subspace. This proves
the needed separability without making arbitrary simultaneous
choices from nonempty sets.

<details class="proof" markdown="1">
<summary>Proof of the closed-subspace theorem</summary>

For the Baire-space claim, take an open neighborhood in the closed
subspace and a point of that neighborhood. An ambient prefix
cylinder inside it gives a node in the associated tree. The least-
successor branch through that node remains in the closed set and
belongs to the neighborhood. There are at most countably many nodes,
so the set of all these branches is at most countable.

For a continuous surjection, the inverse image of a nonempty open
set is nonempty and open. It meets a dense source set, so the image
of that source set is dense. Apply this observation to the restriction
of a Baire surjection over the closed subset. Finally, its restricted
metric is complete because a limit of a sequence in a closed subset
stays in that subset. The empty subspace is handled directly.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, Polish examples and the closed-tree construction, pp.43–44.
**Definition:** Take the specified least-successor branch through each node of a closed Baire set's tree.
**Rationale:** Each branch is uniquely prescribed by the natural successor order.
**Formalization:** Replacement forms the actual branch set over the internal node carrier. -/
noncomputable def closedBaireDense (C : V) : V :=
  image (treeBranch (closedTree C)) (closedTree C)

/-- **Source:** Jech, Chapter 4, separability of closed Baire subspaces, pp.43–44.
**Statement:** The canonical branch family of a closed Baire set is at most countable.
**Proof:** Its node set is a subset of the countable set of finite natural sequences.
**Formalization:** Uses the proved internal image-countability theorem. -/
theorem closedBaireDense_countable (C : V) : AtMostCountable (closedBaireDense C) :=
  atMostCountable_image (atMostCountable_subset (Or.inr finiteSequences_omega_countable)
    (closedTree_isTree C).subsets) _

/-- **Source:** Jech, Chapter 4, closed-tree branches, pp.43–44.
**Statement:** Every canonical branch of a closed Baire set belongs to that set.
**Proof:** The tree has no maximal node, and its path set equals the closed set.
**Formalization:** The claim includes the empty node family. -/
theorem closedBaireDense_subset {C : V} (hC : IsClosed baireTopology baireSpace C) :
    closedBaireDense C ⊆ˢ C := by
  intro f hf
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hf
  have h := (treeBranch_spec (closedTree_isTree C) (closedTree_noMaximal hC.1) hs).1
  rwa [treePaths_closedTree hC] at h

/-- **Source:** Jech, Chapter 4, canonical dense branches in a closed Baire set, pp.43–44.
**Statement:** The canonical branch set is dense in the closed set's subspace topology.
**Proof:** A prefix neighborhood determines a node; its specified branch lies in that neighborhood.
**Formalization:** No branch is chosen arbitrarily from a family of path sets. -/
theorem closedBaireDense_dense {C : V} (hC : IsClosed baireTopology baireSpace C) :
    IsTopologicallyDense (subspaceTopology baireTopology C) C (closedBaireDense C) := by
  refine ⟨closedBaireDense_subset hC, ?_⟩
  intro U hU hne
  obtain ⟨f, hfU⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨W, hW, rfl⟩ := mem_subspaceTopology.mp hU
  obtain ⟨hfC, hfW⟩ := mem_inter.mp hfU
  obtain ⟨n, hn, hprefix⟩ := baire_open_prefix hW hfW
  have hs : bairePrefix f n ∈ˢ closedTree C :=
    mem_closedTree.mpr ⟨bairePrefix_mem (hC.1 f hfC) hn, f, hfC, restrict_subset _ _⟩
  have hbranch := treeBranch_spec (closedTree_isTree C) (closedTree_noMaximal hC.1) hs
  have hbC := hbranch.1
  rw [treePaths_closedTree hC] at hbC
  refine ⟨treeBranch (closedTree C) (bairePrefix f n), mem_inter.mpr ⟨hbC, ?_⟩,
    mem_image.mpr ⟨bairePrefix f n, hs, rfl⟩⟩
  exact hprefix _ (mem_baireCylinder.mpr ⟨hC.1 _ hbC, hbranch.2⟩)

/-- **Source:** Jech, Chapter 4, closed Baire subspaces among the Polish examples, pp.43–44.
**Statement:** Every closed subspace of Baire space is separable.
**Proof:** Its canonical branch set is countable and dense.
**Formalization:** This proves a concrete dense-set witness, including for the empty closed set. -/
theorem closedBaire_separable {C : V} (hC : IsClosed baireTopology baireSpace C) :
    IsSeparable (subspaceTopology baireTopology C) C :=
  ⟨closedBaireDense C, closedBaireDense_dense hC, closedBaireDense_countable C⟩

/-- **Source:** Jech, Chapter 4, continuous images and separability, pp.42–44.
**Statement:** A continuous surjection maps a separable source to a separable target.
**Proof:** Image the countable dense set; every nonempty target-open set has a nonempty open preimage.
**Formalization:** The graph's exact range equality supplies each local preimage. -/
theorem IsSeparable.continuous_image {f X T Y S : V} (hX : IsSeparable T X) (hS : IsTopologyOn S Y)
    (hf : IsFunctionOnto f X Y) (hc : IsContinuousFrom f X T Y S) : IsSeparable S Y := by
  obtain ⟨D, hD, hcount⟩ := hX
  refine ⟨image (value f) D, ⟨?_, ?_⟩, atMostCountable_image hcount _⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact function_value_mem hf.1 (hD.1 x hx)
  · intro U hU hne
    have hpre : inverseImage f U ≠ empty := by
      obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hne
      obtain ⟨x, hx, he⟩ := surjection_value_surjective hf (hS.open_subset hU y hy)
      exact fun hempty => not_mem_empty x (hempty ▸ (preimage_mem_iff hf.1).mpr ⟨hx, he.symm ▸ hy⟩)
    obtain ⟨x, hxU, hxD⟩ := hD.2 _ (hc.2 U hU) hpre
    exact ⟨value f x, ((preimage_mem_iff hf.1).mp hxU).2, mem_image.mpr ⟨x, hxD, rfl⟩⟩

/-- **Source:** Jech, Chapter 4, restriction over a target subspace, pp.42–44.
**Definition:** Restrict a function's evaluation assignment to the preimage of a target subset.
**Rationale:** The resulting graph has that preimage as its exact domain.
**Formalization:** This is a graph on an already constructed internal subset. -/
noncomputable def preimageRestrictionMap (f C : V) : V := graph (inverseImage f C) (value f)

/-- **Source:** Jech, Chapter 4, restricted continuous images, pp.42–44.
**Statement:** The preimage-restricted graph is a function into the target subset.
**Proof:** Preimage membership is precisely carrier membership together with the target condition.
**Formalization:** The domain is the exact internal preimage set. -/
theorem preimageRestrictionMap_isFunction {f X Y C : V} (hf : IsFunctionFrom f X Y) :
    IsFunctionFrom (preimageRestrictionMap f C) (inverseImage f C) C :=
  graph_isFunctionFrom (fun _ hx => ((preimage_mem_iff hf).mp hx).2)

/-- **Source:** Jech, Chapter 4, restricted surjections, pp.42–44.
**Statement:** Restricting a surjection over a target subset remains onto that subset.
**Proof:** Every target member has an original preimage, which belongs to the restricted domain.
**Formalization:** Proves exact range equality for the new internal graph. -/
theorem preimageRestrictionMap_onto {f X Y C : V} (hf : IsFunctionOnto f X Y) (hC : C ⊆ˢ Y) :
    IsFunctionOnto (preimageRestrictionMap f C) (inverseImage f C) C := by
  apply graph_isFunctionOnto (fun _ hx => ((preimage_mem_iff hf.1).mp hx).2)
  intro y hy
  obtain ⟨x, hx, he⟩ := surjection_value_surjective hf (hC y hy)
  exact ⟨x, (preimage_mem_iff hf.1).mpr ⟨hx, he.symm ▸ hy⟩, he⟩

/-- **Source:** Jech, Chapter 4, continuous maps of subspaces, pp.42–44.
**Statement:** Restriction over a target subset is continuous between the corresponding subspaces.
**Proof:** The inverse image of an open trace is the trace of the original open preimage.
**Formalization:** Establishes the equality for the actual restricted graph's preimage. -/
theorem IsContinuousFrom.preimageRestriction {f X T Y S C : V}
    (hf : IsContinuousFrom f X T Y S) :
    IsContinuousFrom (preimageRestrictionMap f C) (inverseImage f C)
      (subspaceTopology T (inverseImage f C)) C (subspaceTopology S C) := by
  have hg := preimageRestrictionMap_isFunction (C := C) hf.1
  refine ⟨hg, ?_⟩
  intro U hU
  obtain ⟨W, hW, rfl⟩ := mem_subspaceTopology.mp hU
  have heq : inverseImage (preimageRestrictionMap f C) (inter C W) =
      inter (inverseImage f C) (inverseImage f W) := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨hxB, hxCW⟩ := (preimage_mem_iff hg).mp hx
      rw [show value (preimageRestrictionMap f C) x = value f x from value_graph_on _ _ hxB] at hxCW
      exact mem_inter.mpr ⟨hxB, (preimage_mem_iff hf.1).mpr
        ⟨((preimage_mem_iff hf.1).mp hxB).1, (mem_inter.mp hxCW).2⟩⟩
    · intro hx
      obtain ⟨hxB, hxW⟩ := mem_inter.mp hx
      apply (preimage_mem_iff hg).mpr
      refine ⟨hxB, ?_⟩
      rw [show value (preimageRestrictionMap f C) x = value f x from value_graph_on _ _ hxB]
      exact mem_inter.mpr ⟨((preimage_mem_iff hf.1).mp hxB).2, ((preimage_mem_iff hf.1).mp hxW).2⟩
  rw [heq]
  exact mem_subspaceTopology.mpr ⟨inverseImage f W, hf.2 W hW, rfl⟩

/-- **Source:** Jech, Chapter 4, empty Polish subspaces, p.44.
**Statement:** Every topology on the empty carrier is separable.
**Proof:** The empty set is at most countable and there is no nonempty open set to test for density.
**Formalization:** Keeps empty-space handling independent of any enumeration. -/
theorem emptySpace_separable {T : V} (hT : IsTopologyOn T empty) : IsSeparable T empty := by
  refine ⟨empty, ⟨Subset.refl _, ?_⟩, atMostCountable_subset (Or.inr omega_countable) (empty_subset _)⟩
  intro U hU hne
  exact (hne (Subset.antisymm (hT.open_subset hU) (empty_subset _))).elim

/-- **Source:** Jech, Chapter 4, closed metric subspaces in the Polish examples, p.44.
**Statement:** A closed subset of a complete separable metric space is separable in its subspace topology.
**Proof:** Pull it back under the constructed Baire surjection, use the canonical dense branches
of that closed preimage, and map their countable dense set onto the target subspace.
**Formalization:** The empty case is explicit; the nonempty proof uses no countable set Choice. -/
theorem closed_subspace_separable {d X C : V} (hc : IsCompleteMetric d X)
    (hs : IsSeparable (metricTopology d X) X) (hC : IsClosed (metricTopology d X) X C) :
    IsSeparable (subspaceTopology (metricTopology d X) C) C := by
  classical
  have hT := subspaceTopology_isTopology (metricTopology_isTopology hc.1) hC.1
  by_cases hCe : C = empty
  · subst C
    exact emptySpace_separable hT
  · have hXe : X ≠ empty := by
      intro hXe
      apply hCe
      apply Subset.antisymm _ (empty_subset _)
      exact hXe ▸ hC.1
    obtain ⟨f, hf, hcont⟩ := complete_separable_metric_baire_image hc hs hXe
    have hpreclosed := hcont.closed_preimage hC
    exact (closedBaire_separable hpreclosed).continuous_image hT
      (preimageRestrictionMap_onto hf hC.1) hcont.preimageRestriction

/-- **Source:** Jech, Chapter 4, closed Polish subspace principle used for the examples, p.44.
**Statement:** Every closed subspace of a complete separable metric space is Polish.
**Proof:** Its restricted metric is complete and its subspace topology is separable by the canonical
closed-Baire-preimage argument.
**Formalization:** Uses the exact restricted metric and exact subspace topology on the same carrier. -/
theorem closed_subspace_polish {d X C : V} (hc : IsCompleteMetric d X)
    (hs : IsSeparable (metricTopology d X) X) (hC : IsClosed (metricTopology d X) X C) :
    IsPolishSpace (subspaceTopology (metricTopology d X) C) C := by
  have hsep := closed_subspace_separable hc hs hC
  rw [← restrictedMetric_topology hc.1 hC.1] at hsep ⊢
  exact complete_separable_metric_isPolish (restrictedMetric_complete hc hC) hsep

end Jech.Chapter04
