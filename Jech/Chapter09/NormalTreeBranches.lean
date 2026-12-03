import Jech.Chapter09.SpecialTrees

/-!
# Branches force antichains in a normal tree

## Exercise 9.7

**Statement.** If a normal $\omega_1$-tree has an uncountable branch,
then it has an uncountable antichain.

At each node $x$ on the branch, choose an immediate successor $z_x$
which leaves the branch. There is always such a successor. Normality
gives infinitely many immediate successors, whereas a chain meets the
next level in at most one point. The set of chosen successors is the
required antichain.

Two details explain why the construction preserves cardinality and
incomparability. An immediate successor has a greatest predecessor,
namely its parent. Thus the same successor cannot be chosen for two
different parents. Moreover, if $z_x<z_y$, then $z_x$ is at most the
greatest predecessor $y$ of $z_y$. Since $y$ belongs to the branch and
the branch is closed under predecessors, $z_x$ would belong to the
branch too, contradicting its choice.

<details class="proof" markdown="1">
<summary>Solution with the actual selection graph</summary>

First compare any predecessor $u$ of an immediate successor $z$ of
$y$ with $y$ inside the well-ordered history of $z$. The alternative
$y<u$ is impossible: it would place the height of $u$ strictly between
the height of $y$ and its successor. Hence $u\leq y$, proving the
greatest-predecessor assertion.

The eligible successors for every branch node form nonempty subsets
of the fixed node carrier. Apply the bounded relational form of AC
once to obtain an internal graph $f$ selecting one for each branch
node. Greatest-predecessor uniqueness makes $f$ injective. Its actual
range is an antichain by predecessor closure of the branch. Thus the
range is in bijection with the branch, and uncountability transfers.

The argument proves more: in any normal tree of limit height, every
branch is equinumerous with an antichain. For a normal
$\omega_1$-tree it follows that the Suslin condition on branches is
automatic once all antichains are at most countable. The simultaneous
off-branch selections retain their explicit AC hypothesis.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, immediate-successor reasoning in Exercise 9.7, p.122.
**Statement:** The parent of an immediate successor is the greatest member of that successor's predecessor set.
**Proof:** Every predecessor is comparable with the parent, and strict increase of heights excludes a node strictly between the parent and the next level.
**Formalization:** The conclusion is about the actual bounded predecessor carrier. -/
theorem treeImmediateSuccessor_greatest_predecessor {r : V → V → Prop} {T t s : V}
    (hT : IsTreeOn r T) (ht : t ∈ˢ T) (hs : s ∈ˢ treeImmediateSuccessors r T t) :
    IsGreatestIn r (initialSegment r T s) t := by
  have hs' := mem_sep.mp hs
  have hslevel := mem_treeLevel.mp hs'.1
  have htseg : t ∈ˢ initialSegment r T s := mem_initialSegment.mpr ⟨ht, hs'.2⟩
  refine ⟨htseg, ?_⟩
  intro x hx
  rcases (hT.predecessors s hslevel.1).trichotomy hx htseg with hxt | he | htx
  · exact Or.inr hxt
  · exact Or.inl he
  · have hheight := nodeHeight_lt hT ht (mem_initialSegment.mp hx).1 htx
    have hxheight := nodeHeight_lt hT (mem_initialSegment.mp hx).1 hslevel.1
      (mem_initialSegment.mp hx).2
    rw [hslevel.2] at hxheight
    rcases mem_vsucc.mp hxheight with hxlt | hxeq
    · exact ((nodeHeight_ordinal hT ht).mem_asymm hxlt hheight).elim
    · exact ((nodeHeight_ordinal hT ht).not_mem_self (hxeq ▸ hheight)).elim

/-- **Source:** Jech, Chapter 9, level comparisons used in Exercise 9.7, p.122.
**Statement:** Two members of a chain with the same tree height coincide.
**Proof:** A strict comparison in either direction would make the common ordinal height a member of itself.
**Formalization:** The chain may be nonmaximal; only its inherited linearity is used. -/
theorem chain_same_height_eq {r : V → V → Prop} {T C x y : V}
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

/-- **Source:** Jech, Chapter 9, chains and levels underlying Exercise 9.7, p.122.
**Statement:** The intersection of a chain with any level is finite, indeed empty or a singleton.
**Proof:** If a point exists in the intersection, equal-height comparison puts every other point in its singleton.
**Formalization:** The finite intersection is an actual internal set. -/
theorem chain_inter_level_finite {r : V → V → Prop} {T C a : V}
    (hT : IsTreeOn r T) (hC : IsChainOn r T C) : FiniteSet (inter C (treeLevel r T a)) := by
  classical
  by_cases hne : ∃ x, x ∈ˢ inter C (treeLevel r T a)
  · obtain ⟨x, hx⟩ := hne
    apply finiteSet_subset (finiteSet_singleton x)
    intro y hy
    exact mem_sing.mpr (chain_same_height_eq hT hC (mem_inter.mp hy).1 (mem_inter.mp hx).1
      ((mem_treeLevel.mp (mem_inter.mp hy).2).2.trans (mem_treeLevel.mp (mem_inter.mp hx).2).2.symm))
  · have he : inter C (treeLevel r T a) = empty := by
      apply ext
      intro x
      exact ⟨fun hx => (hne ⟨x, hx⟩).elim, fun hx => (not_mem_empty x hx).elim⟩
    exact he.symm ▸ empty_finiteSet

/-- **Source:** Jech, Chapter 9, off-branch selection in Exercise 9.7, p.122.
**Statement:** If a node has infinitely many immediate successors, some immediate successor lies outside any given chain.
**Proof:** Otherwise the infinite successor set would be contained in the finite intersection of the chain with the next level.
**Formalization:** This one-node existence argument requires no simultaneous choice. -/
theorem tree_immediate_successor_outside_chain {r : V → V → Prop} {T C t : V}
    (hT : IsTreeOn r T) (hC : IsChainOn r T C)
    (hinf : InfiniteSet (treeImmediateSuccessors r T t)) :
    ∃ s, s ∈ˢ treeImmediateSuccessors r T t ∧ ¬ s ∈ˢ C := by
  classical
  apply Classical.byContradiction
  intro hn
  apply hinf
  apply finiteSet_subset (chain_inter_level_finite (a := vsucc (nodeHeight r T t)) hT hC)
  intro s hs
  refine mem_inter.mpr ⟨?_, (mem_sep.mp hs).1⟩
  apply Classical.byContradiction
  intro hnot
  exact hn ⟨s, hs, hnot⟩

/-- **Source:** Jech, Chapter 9, Exercise 9.7, p.122, stronger bijective form.
**Statement:** Under explicit AC, every branch of a normal tree of limit height is equinumerous with an antichain of that tree.
**Proof:** Select an immediate successor outside the branch at each node; greatest-predecessor uniqueness gives injectivity, and branch predecessor closure makes the range an antichain.
**Formalization:** The selector is one actual bounded graph and the antichain is its actual range.
**Axiom note:** The simultaneous off-branch selections use the explicit AC parameter once. -/
theorem normal_branch_antichain (hAC : AxiomOfChoice V) {r : V → V → Prop} {T a B : V}
    (hT : IsNormalTreeOn r T a) (ha : IsLimitOrdinal a) (hB : IsBranchOn r T B) :
    ∃ A, IsAntichainOn r T A ∧ EquinumerousSets B A := by
  have hchoice : ∀ x, x ∈ˢ B → ∃ s, s ∈ˢ T ∧
      (s ∈ˢ treeImmediateSuccessors r T x ∧ ¬ s ∈ˢ B) := by
    intro x hx
    obtain ⟨s, hs, hnot⟩ := tree_immediate_successor_outside_chain hT.toIsTreeOn hB.1
      (hT.successors_infinite ha (hB.1.1 x hx))
    exact ⟨s, (mem_treeLevel.mp (mem_sep.mp hs).1).1, hs, hnot⟩
  obtain ⟨f, hf, hselect⟩ := hAC.select B T
    (fun x s => s ∈ˢ treeImmediateSuccessors r T x ∧ ¬ s ∈ˢ B) hchoice
  have hinj : IsInjectionFrom f B T := by
    refine ⟨hf, ?_⟩
    intro x y s hx hy
    have hxB : x ∈ˢ B := hf.2.1 ▸ mem_dom.mpr ⟨s, hx⟩
    have hyB : y ∈ˢ B := hf.2.1 ▸ mem_dom.mpr ⟨s, hy⟩
    have hxs : s ∈ˢ treeImmediateSuccessors r T x := (value_eq_of_pair hf.1 hx) ▸ (hselect x hxB).1
    have hys : s ∈ˢ treeImmediateSuccessors r T y := (value_eq_of_pair hf.1 hy) ▸ (hselect y hyB).1
    exact hT.toIsStrictOrderOn.greatest_unique (initialSegment_subset r T s)
      (treeImmediateSuccessor_greatest_predecessor hT.toIsTreeOn (hB.1.1 x hxB) hxs)
      (treeImmediateSuccessor_greatest_predecessor hT.toIsTreeOn (hB.1.1 y hyB) hys)
  refine ⟨ran f, ⟨hf.2.2, ?_⟩, ⟨f, hinj.toRange⟩⟩
  intro s hs t ht _ hst
  obtain ⟨x, hx⟩ := mem_ran.mp hs
  obtain ⟨y, hy⟩ := mem_ran.mp ht
  have hxB : x ∈ˢ B := hf.2.1 ▸ mem_dom.mpr ⟨s, hx⟩
  have hyB : y ∈ˢ B := hf.2.1 ▸ mem_dom.mpr ⟨t, hy⟩
  have hyt : t ∈ˢ treeImmediateSuccessors r T y := (value_eq_of_pair hf.1 hy) ▸ (hselect y hyB).1
  have hgreatest := treeImmediateSuccessor_greatest_predecessor hT.toIsTreeOn (hB.1.1 y hyB) hyt
  have hsB : s ∈ˢ B := by
    rcases hgreatest.2 s (mem_initialSegment.mpr ⟨hf.2.2 s hs, hst⟩) with he | hsy
    · exact he.symm ▸ hyB
    · exact (hB.downwardClosed hT.toIsTreeOn).2 y hyB s (hf.2.2 s hs) hsy
  exact (hselect x hxB).2 ((value_eq_of_pair hf.1 hx).symm ▸ hsB)

private theorem omegaOne_limit : IsLimitOrdinal (hartogs (omega : V)) := by
  apply infinite_cardinal_isLimit (hartogs_cardinal omega)
  intro hf
  exact omega_infiniteSet (finiteSet_subset hf
    ((hartogs_ordinal omega).subset_of_mem (ordinal_mem_hartogs ordinal_omega)))

/-- **Source:** Jech, Chapter 9, Exercise 9.7, p.122.
**Statement:** A normal omega-one tree with an uncountable branch has an uncountable antichain, under explicit AC.
**Proof:** The off-branch-successor construction gives an antichain equinumerous with the branch, so at most countability of that antichain would contradict the branch's uncountability.
**Formalization:** The witness is an actual subset of the tree carrier, not merely an external list of choices. -/
theorem exercise_9_7 (hAC : AxiomOfChoice V) {r : V → V → Prop} {T B : V}
    (hT : IsNormalTreeOn r T (hartogs omega)) (hB : IsBranchOn r T B)
    (hu : UncountableSet B) : ∃ A, IsAntichainOn r T A ∧ UncountableSet A := by
  obtain ⟨A, hA, he⟩ := normal_branch_antichain hAC hT omegaOne_limit hB
  refine ⟨A, hA, uncountable_iff_not_atMostCountable.mpr ?_⟩
  intro hc
  exact (uncountable_iff_not_atMostCountable.mp hu)
    (atMostCountable_iff_cardinalLE_omega.mpr (he.cardinalLE.trans hc.cardinalLE))

/-- **Source:** Jech, Chapter 9, the role of normality in Suslin trees, pp.114–115; Exercise 9.7, p.122.
**Statement:** A normal omega-one tree whose antichains are all at most countable is a Suslin tree, under explicit AC.
**Proof:** Each branch is equinumerous with an antichain, so the assumed antichain bound also bounds every branch.
**Formalization:** Height and tree structure are inherited from the same normal tree. -/
theorem normal_suslin_of_antichains (hAC : AxiomOfChoice V) {r : V → V → Prop} {T : V}
    (hT : IsNormalTreeOn r T (hartogs omega))
    (hanti : ∀ A, IsAntichainOn r T A → AtMostCountable A) : IsSuslinTreeOn r T := by
  refine ⟨hT.toIsTreeOn, hT.height, ?_, hanti⟩
  intro B hB
  obtain ⟨A, hA, he⟩ := normal_branch_antichain hAC hT omegaOne_limit hB
  exact atMostCountable_iff_cardinalLE_omega.mpr (he.cardinalLE.trans (hanti A hA).cardinalLE)

end Jech.Chapter09
