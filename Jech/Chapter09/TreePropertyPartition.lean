import Jech.Chapter09.ColoringTreeBranches
import Jech.Chapter09.PartitionCardinals

/-!
# From the tree property to pair partitions

## Lemma 9.26(ii)

**Statement.** If $\kappa$ is inaccessible and has the tree property,
then every coloring of $[\kappa]^2$ with fewer than $\kappa$ colors has
a homogeneous subset of size $\kappa$. In particular, $\kappa$ is weakly
compact.

The statement is stronger than the two-color conclusion in the
definition of weak compactness. The proof works with any actual color
carrier of smaller cardinality; it does not require that the colors
already be cardinal ordinals. A coloring exists only when this carrier
contains a color, since the uncountable source has a two-element subset.
That observation provides the harmless default used in the recursive
construction, including all empty-color boundary cases.

<details class="proof" markdown="1">
<summary>Proof from the constructed coloring tree</summary>

Construct the nodes and tree from the preceding modules. The tree has
height exactly $\kappa$, and each level has size below $\kappa$ because
it is contained in a smaller function space. The tree property gives a
maximal branch of cardinality $\kappa$.

Its ordinal length is at most the tree height. Since $\kappa$ is an
initial ordinal, a branch equinumerous with $\kappa$ cannot have a
smaller length. It therefore has full length, so every one of its nodes
has a one-color append on the branch. The exact classes $H_i$ of
(9.13) partition its ordinal labels. Regularity gives one such class of
full size, and the recursion's next-value equation proves that class
monochromatic in color $i$.

For weak compactness, specialize the color carrier to the two-element
ordinal. Inaccessibility already supplies cardinalhood and
uncountability, and two is smaller than every infinite cardinal.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, Lemma 9.26(ii), pp.120–121.
**Statement:** An inaccessible cardinal with the tree property satisfies its full-sized pair partition relation for every smaller internal color carrier.
**Proof:** Apply the tree property to the actual recursively constructed coloring tree, prove the branch has exact full length, and take a full-sized monochromatic class from equation (9.13).
**Formalization:** All tree nodes, branches, classes, and cardinal witnesses are internal sets; AC appears explicitly in the inaccessible cardinal and regular size estimates. -/
theorem treeProperty_pair_partition (hAC : AxiomOfChoice V) {k I : V}
    (hk : IsInaccessibleCardinal hAC k) (htree : HasTreeProperty k)
    (hI : CardinalLT I k) : PartitionRelation k k (vsucc (vsucc empty)) I := by
  intro f hf
  let z := value f (upair empty (vsucc empty))
  have hz : z ∈ˢ I := function_value_mem hf
    (mem_subsetsOfSize_two.mpr ⟨empty, hk.1.2.1 _ empty_mem_omega,
      vsucc empty, hk.1.2.1 _ (vsucc_mem_omega empty_mem_omega),
      natural_ne_vsucc empty_mem_omega, rfl⟩)
  have hT := coloringTreeCarrier_sequenceTree hk.1.1.ordinal hf hz
  have hh := coloringTreeCarrier_height hAC hk hf hz hI
  obtain ⟨B, hB, hsize⟩ := htree.branch TreeSequenceLT (coloringTreeCarrier k f z)
    hT.isTree hh.1 hh.2
  have hfull := branchLength_eq_of_full_size hk.1.1 hT.isTree hh.1 hB hsize
  obtain ⟨i, _, hclass⟩ := coloringBranchClass_full hAC hk.1 hf hz hI hB hsize hfull
  exact ⟨coloringBranchClass k f z B i, sep_subset, hclass,
    (coloringBranchClass_monochromatic hk.1.1.ordinal hf hz hB).homogeneous⟩

/-- **Source:** Jech, Chapter 9, Lemma 9.26(ii), pp.120–121.
**Statement:** Every inaccessible cardinal with the tree property is weakly compact.
**Proof:** Apply the proved smaller-color pair relation to the two-element cardinal and retain inaccessibility's uncountability.
**Formalization:** This proves the source's existing partition definition of weak compactness, rather than replacing that predicate by the tree-property characterization. -/
theorem lemma_9_26_ii (hAC : AxiomOfChoice V) {k : V}
    (hk : IsInaccessibleCardinal hAC k) (htree : HasTreeProperty k) :
    IsWeaklyCompactCardinal k := by
  refine ⟨hk.1.1, hk.2.1, treeProperty_pair_partition hAC hk htree ?_⟩
  exact (cardinalLT_iff_mem_of_cardinals (natural_isCardinal (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega))) hk.1.1).mpr
    (hk.1.2.1 _ (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega)))

end Jech.Chapter09

