import Jech.Chapter09.TreeBranches
import Jech.Chapter05.DependentChoice

/-!
# Finite levels and an infinite branch

## Exercise 9.5 — König's lemma

**Statement.** Let $T$ be a tree of height $\omega$, and suppose that
each level of $T$ is finite. Prove that $T$ has a branch of length
$\omega$.

The finite-level assumption does more than say that there are only
countably many nodes. It prevents an infinite collection of extensions
from being dispersed among infinitely many unrelated choices at one
stage. Above a node $t$, call the set consisting of $t$ and all its
successors its **upper cone**. If this cone is infinite, one of the
immediate successor cones must still be infinite: otherwise a finite
union of finite sets would contain the entire original cone.

There is also an infinite cone at the bottom. Every node has a unique
ancestor on level zero, and level zero is finite. If every root cone
were finite, the entire tree would be finite. A finite tree cannot
have height $\omega$, because the image of its node-height assignment
would then make $\omega$ finite.

<details class="proof" markdown="1">
<summary>Solution: retain an infinite cone at every step</summary>

Keep precisely the nodes with infinite upper cones. The preceding
finite-union argument makes the resulting carrier nonempty and ensures
that every retained node has a retained immediate successor. Dependent
Choice supplies an actual sequence $t_0<t_1<t_2<\cdots$ in that carrier.
Transitivity makes its range a chain, and strictness makes the sequence
injective, so its range is infinite.

Extend this chain to a maximal branch $B$. The branch length is at most
the height $\omega$. If its length were below $\omega$, the canonical
order-type bijection would make $B$ finite, contradicting the injected
sequence. Its length is therefore exactly $\omega$.

All cones, immediate-successor families, retained nodes, sequences, and
branches below are internal sets. The finite-union arguments need no
Choice. We pass AC explicitly to the already proved implications
AC-to-DC and Zorn's maximal-chain theorem; no sequence is obtained by
an undeclared succession of arbitrary selections.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, Exercise 9.5, p.122, upper-cone argument.
**Definition:** The upper cone of a node consists of that node and all its strict successors in the tree carrier.
**Rationale:** Infinitely many remaining nodes are preserved by moving into a suitable successor cone.
**Formalization:** Separation bounds the cone by the actual carrier. -/
noncomputable def treeCone (r : V → V → Prop) (T t : V) : V :=
  sep T (fun x => x = t ∨ r t x)

/-- **Source:** Jech, Chapter 9, Exercise 9.5, p.122.
**Statement:** Cone membership is carrier membership together with equality to or strict extension of the root.
**Proof:** Expand Separation.
**Formalization:** The membership law is valid without tree assumptions. -/
theorem mem_treeCone {r : V → V → Prop} {T t x : V} :
    x ∈ˢ treeCone r T t ↔ x ∈ˢ T ∧ (x = t ∨ r t x) := mem_sep

/-- **Source:** Jech, Chapter 9, Exercise 9.5 and normal-tree successor levels, pp.115,122.
**Definition:** The immediate successors of a node are its strict extensions on the next level.
**Rationale:** In a tree, no intermediate height exists between these two levels.
**Formalization:** This is a separated subset of the actual successor level. -/
noncomputable def treeImmediateSuccessors (r : V → V → Prop) (T t : V) : V :=
  sep (treeLevel r T (vsucc (nodeHeight r T t))) (fun s => r t s)

/-- **Source:** Jech, Chapter 9, predecessor comparisons underlying Exercise 9.5, p.122.
**Statement:** Inside one node's history, tree order agrees exactly with comparison of node heights.
**Proof:** The canonical order-type isomorphism of that history evaluates to the full node heights.
**Formalization:** The common upper-node hypothesis is essential; height comparison alone need not compare arbitrary nodes. -/
theorem tree_predecessor_comparison {r : V → V → Prop} {T t x y : V}
    (hT : IsTreeOn r T) (ht : t ∈ˢ T)
    (hx : x ∈ˢ initialSegment r T t) (hy : y ∈ˢ initialSegment r T t) :
    r x y ↔ nodeHeight r T x ∈ˢ nodeHeight r T y := by
  have h := (orderTypeMap_isomorphism (hT.predecessors t ht)).2 x hx y hy
  rwa [nodeHeight_predecessor_value hT ht hx, nodeHeight_predecessor_value hT ht hy] at h

/-- **Source:** Jech, Chapter 9, Exercise 9.5, p.122, immediate-successor decomposition.
**Statement:** A node's upper cone is its singleton together with the union of the cones of its immediate successors.
**Proof:** Below any strict extension, take the unique predecessor at the next height; predecessor comparison places it above the original node.
**Formalization:** Both the successor family and the cone union are actual bounded sets. -/
theorem treeCone_decomposition {r : V → V → Prop} {T t : V}
    (hT : IsTreeOn r T) (ht : t ∈ˢ T) :
    treeCone r T t = binUnion (sing t)
      (sUnion (image (treeCone r T) (treeImmediateSuccessors r T t))) := by
  apply ext
  intro x
  constructor
  · intro hx
    have hx' := mem_treeCone.mp hx
    rcases hx'.2 with he | htx
    · exact mem_binUnion.mpr (Or.inl (mem_sing.mpr he))
    · have hht := nodeHeight_ordinal hT ht
      have hhx := nodeHeight_ordinal hT hx'.1
      have hlt := nodeHeight_lt hT ht hx'.1 htx
      have hle := hhx.succ_subset_iff.mpr hlt
      rcases (hht.succ.subset_iff hhx).mp hle with he | hmem
      · have hchild : x ∈ˢ treeImmediateSuccessors r T t :=
          mem_sep.mpr ⟨mem_treeLevel.mpr ⟨hx'.1, he.symm⟩, htx⟩
        exact mem_binUnion.mpr (Or.inr (mem_sUnion.mpr
          ⟨treeCone r T x, mem_image.mpr ⟨x, hchild, rfl⟩,
            mem_treeCone.mpr ⟨hx'.1, Or.inl rfl⟩⟩))
      · obtain ⟨s, ⟨hs, hheight⟩, _⟩ := tree_predecessor_at_height hT hx'.1 hmem
        have hts : r t s := (tree_predecessor_comparison hT hx'.1
          (mem_initialSegment.mpr ⟨ht, htx⟩) hs).mpr (hheight.symm ▸ self_mem_vsucc _)
        have hchild : s ∈ˢ treeImmediateSuccessors r T t :=
          mem_sep.mpr ⟨mem_treeLevel.mpr ⟨(mem_initialSegment.mp hs).1, hheight⟩, hts⟩
        exact mem_binUnion.mpr (Or.inr (mem_sUnion.mpr
          ⟨treeCone r T s, mem_image.mpr ⟨s, hchild, rfl⟩,
            mem_treeCone.mpr ⟨hx'.1, Or.inr (mem_initialSegment.mp hs).2⟩⟩))
  · intro hx
    rcases mem_binUnion.mp hx with hx | hx
    · have he := mem_sing.mp hx
      exact mem_treeCone.mpr ⟨he.symm ▸ ht, Or.inl he⟩
    · obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hx
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hC
      have hs' := mem_sep.mp hs
      have hx' := mem_treeCone.mp hxC
      refine mem_treeCone.mpr ⟨hx'.1, Or.inr ?_⟩
      rcases hx'.2 with he | hsx
      · exact he.symm ▸ hs'.2
      · exact hT.trans ht (mem_treeLevel.mp hs'.1).1 hx'.1 hs'.2 hsx

/-- **Source:** Jech, Chapter 9, Exercise 9.5, p.122, root-level reduction.
**Statement:** A tree is the union of the upper cones rooted on level zero.
**Proof:** A node already on level zero is its own root; otherwise its history has a unique member at height zero.
**Formalization:** The assertion allows multiple roots and an empty carrier. -/
theorem tree_eq_root_cones {r : V → V → Prop} {T : V} (hT : IsTreeOn r T) :
    T = sUnion (image (treeCone r T) (treeLevel r T empty)) := by
  classical
  apply ext
  intro x
  constructor
  · intro hx
    by_cases hz : nodeHeight r T x = empty
    · exact mem_sUnion.mpr ⟨treeCone r T x,
        mem_image.mpr ⟨x, mem_treeLevel.mpr ⟨hx, hz⟩, rfl⟩,
        mem_treeCone.mpr ⟨hx, Or.inl rfl⟩⟩
    · have hzero : (empty : V) ∈ˢ nodeHeight r T x :=
        (nodeHeight_ordinal hT hx).zero_mem_iff.mpr hz
      obtain ⟨s, ⟨hs, hheight⟩, _⟩ := tree_predecessor_at_height hT hx hzero
      exact mem_sUnion.mpr ⟨treeCone r T s,
        mem_image.mpr ⟨s, mem_treeLevel.mpr ⟨(mem_initialSegment.mp hs).1, hheight⟩, rfl⟩,
        mem_treeCone.mpr ⟨hx, Or.inr (mem_initialSegment.mp hs).2⟩⟩
  · intro hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hx
    obtain ⟨s, _, rfl⟩ := mem_image.mp hC
    exact (mem_treeCone.mp hxC).1

/-- **Source:** Jech, Chapter 9, Exercise 9.5, p.122, finite-level pruning.
**Statement:** An infinite tree with a finite root level has a root with an infinite upper cone.
**Proof:** Otherwise its root-cone decomposition would be a finite union of finite sets.
**Formalization:** No selection principle is used in this finite pigeonhole argument. -/
theorem tree_infinite_root_cone {r : V → V → Prop} {T : V}
    (hT : IsTreeOn r T) (hinf : InfiniteSet T) (hzero : FiniteSet (treeLevel r T empty)) :
    ∃ t, t ∈ˢ treeLevel r T empty ∧ InfiniteSet (treeCone r T t) := by
  classical
  apply Classical.byContradiction
  intro hn
  apply hinf
  rw [tree_eq_root_cones hT]
  refine finiteSet_sUnion (finiteSet_image hzero _) ?_
  intro C hC
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hC
  apply Classical.byContradiction
  intro hnotfin
  exact hn ⟨t, ht, hnotfin⟩

/-- **Source:** Jech, Chapter 9, Exercise 9.5, p.122, recursive pruning step.
**Statement:** If the next level is finite and a node's cone is infinite, some immediate successor also has an infinite cone.
**Proof:** If all successor cones were finite, their finite union together with the root singleton would make the original cone finite.
**Formalization:** Only one existential successor is proved here; simultaneous iteration is handled separately by explicit DC. -/
theorem tree_infinite_successor_cone {r : V → V → Prop} {T t : V}
    (hT : IsTreeOn r T) (ht : t ∈ˢ T)
    (hlevel : FiniteSet (treeLevel r T (vsucc (nodeHeight r T t))))
    (hinf : InfiniteSet (treeCone r T t)) :
    ∃ s, s ∈ˢ treeImmediateSuccessors r T t ∧ InfiniteSet (treeCone r T s) := by
  classical
  apply Classical.byContradiction
  intro hn
  apply hinf
  rw [treeCone_decomposition hT ht]
  refine finiteSet_binUnion (finiteSet_singleton t)
    (finiteSet_sUnion (finiteSet_image (finiteSet_subset hlevel sep_subset) _) ?_)
  intro C hC
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hC
  apply Classical.byContradiction
  intro hnotfin
  exact hn ⟨s, hs, hnotfin⟩

/-- **Source:** Jech, Chapter 9, Exercise 9.5, p.122, increasing-chain construction.
**Statement:** A sequence whose successive values strictly increase in a partial order is injective and has a chain as its range.
**Proof:** Natural induction extends the successive comparisons to all pairs of indices; index trichotomy gives injectivity and range comparison.
**Formalization:** The given sequence graph and its actual range are retained throughout. -/
theorem increasing_sequence_chain {r : V → V → Prop} {T f : V}
    (hT : IsStrictOrderOn r T) (hf : IsFunctionFrom f omega T)
    (hstep : ∀ n, n ∈ˢ (omega : V) → r (value f n) (value f (vsucc n))) :
    IsInjectionFrom f omega T ∧ IsChainOn r T (ran f) := by
  have hlt : ∀ j, j ∈ˢ (omega : V) → ∀ i, i ∈ˢ (omega : V) → i ∈ˢ j →
      r (value f i) (value f j) := by
    intro j hj
    apply natural_induction
      (fun j => ∀ i, i ∈ˢ (omega : V) → i ∈ˢ j → r (value f i) (value f j)) ?_ ?_ hj
    · intro i _ hi
      exact (not_mem_empty i hi).elim
    · intro n hn ih i hi hin
      rcases mem_vsucc.mp hin with hin | he
      · exact hT.trans (function_value_mem hf hi) (function_value_mem hf hn)
          (function_value_mem hf (vsucc_mem_omega hn)) (ih i hi hin) (hstep n hn)
      · exact he.symm ▸ hstep n hn
  have hinj : ∀ i j, i ∈ˢ (omega : V) → j ∈ˢ (omega : V) → value f i = value f j → i = j := by
    intro i j hi hj he
    rcases (ordinal_natural hi).trichotomy (ordinal_natural hj) with hij | hij | hji
    · have h := hlt j hj i hi hij
      rw [he] at h
      exact (hT.irrefl (function_value_mem hf hj) h).elim
    · exact hij
    · have h := hlt i hi j hj hji
      rw [he] at h
      exact (hT.irrefl (function_value_mem hf hj) h).elim
  have hfi : IsInjectionFrom f omega T := by
    refine ⟨hf, ?_⟩
    intro i j y hi hy
    exact hinj i j (hf.2.1 ▸ mem_dom.mpr ⟨y, hi⟩) (hf.2.1 ▸ mem_dom.mpr ⟨y, hy⟩)
      ((value_eq_of_pair hf.1 hi).trans (value_eq_of_pair hf.1 hy).symm)
  refine ⟨hfi, hf.2.2, ⟨hT.mono hf.2.2, ?_⟩⟩
  intro x y hx hy
  obtain ⟨i, hi⟩ := mem_ran.mp hx
  obtain ⟨j, hj⟩ := mem_ran.mp hy
  have hiω : i ∈ˢ (omega : V) := hf.2.1 ▸ mem_dom.mpr ⟨x, hi⟩
  have hjω : j ∈ˢ (omega : V) := hf.2.1 ▸ mem_dom.mpr ⟨y, hj⟩
  have hxi := (value_eq_of_pair hf.1 hi).symm
  have hyj := (value_eq_of_pair hf.1 hj).symm
  rw [hxi, hyj]
  rcases (ordinal_natural hiω).trichotomy (ordinal_natural hjω) with hij | he | hji
  · exact Or.inl (hlt j hjω i hiω hij)
  · exact Or.inr (Or.inl (congrArg (value f) he))
  · exact Or.inr (Or.inr (hlt i hiω j hjω hji))

/-- **Source:** Jech, Chapter 9, Exercise 9.5, p.122, infinitude of the given tree.
**Statement:** A tree of height omega has infinitely many nodes.
**Proof:** Its node-height image is omega, whereas an image of a finite carrier is finite.
**Formalization:** Uses the exact internal image description of tree height. -/
theorem tree_height_omega_infinite {r : V → V → Prop} {T : V}
    (hT : IsTreeOn r T) (hheight : treeHeight r T = omega) : InfiniteSet T := by
  intro hfin
  apply omega_infiniteSet (V := V)
  rw [← hheight, treeHeight_eq_image hT]
  exact finiteSet_image hfin _

/-- **Source:** Jech, Chapter 9, Exercise 9.5 (König's lemma), p.122.
**Statement:** Under explicit AC, a height-omega tree with finite levels has an actual maximal branch of length omega.
**Proof:** Finite-cone pruning gives a nonempty serial subtree; DC supplies an increasing omega-sequence, and a maximal extension of its range cannot have finite length.
**Formalization:** The branch is a maximal internal chain, and its length is the actual ordinal order type.
**Axiom note:** AC is used only through the already proved DC and maximal-chain extension principles. -/
theorem exercise_9_5 (hAC : AxiomOfChoice V) {r : V → V → Prop} {T : V}
    (hT : IsTreeOn r T) (hheight : treeHeight r T = omega)
    (hlevels : ∀ n, n ∈ˢ (omega : V) → FiniteSet (treeLevel r T n)) :
    ∃ B, IsBranchOfLength r T omega B := by
  let G := sep T (fun t => InfiniteSet (treeCone r T t))
  have hG : G ⊆ˢ T := sep_subset
  have hne : ∃ t, t ∈ˢ G := by
    obtain ⟨t, ht, hinf⟩ := tree_infinite_root_cone hT
      (tree_height_omega_infinite hT hheight) (hlevels empty empty_mem_omega)
    exact ⟨t, mem_sep.mpr ⟨(mem_treeLevel.mp ht).1, hinf⟩⟩
  have hserial : ∀ t, t ∈ˢ G → ∃ s, s ∈ˢ G ∧ r t s := by
    intro t ht
    have ht' := mem_sep.mp ht
    have hn : nodeHeight r T t ∈ˢ (omega : V) := hheight ▸ nodeHeight_mem_treeHeight ht'.1
    obtain ⟨s, hs, hsinf⟩ := tree_infinite_successor_cone hT ht'.1
      (hlevels _ (vsucc_mem_omega hn)) ht'.2
    exact ⟨s, mem_sep.mpr ⟨(mem_treeLevel.mp (mem_sep.mp hs).1).1, hsinf⟩,
      (mem_sep.mp hs).2⟩
  obtain ⟨f, hf, hnext⟩ := hAC.dependentChoice.for_relation (fun s t => r t s) G hne hserial
  have hfT : IsFunctionFrom f omega T := ⟨hf.1, hf.2.1, Subset.trans hf.2.2 hG⟩
  have hchain := increasing_sequence_chain hT.toIsStrictOrderOn hfT hnext
  obtain ⟨B, hB, hrange⟩ := chain_extension hAC hT.toIsStrictOrderOn hchain.2
  have hinf : InfiniteSet B := by
    have hcount : CountableSet (ran f) := EquinumerousSets.symm ⟨f, hchain.1.toRange⟩
    exact fun hfin => hcount.infinite (finiteSet_subset hfin hrange)
  refine ⟨B, hB, ?_⟩
  rcases ((branchLength_ordinal hT hB).subset_iff ordinal_omega).mp
      (hheight ▸ branchLength_le_treeHeight hT hB) with he | hmem
  · exact he
  · exact (hinf ⟨branchLength r B, hmem, inverse (orderTypeMap r B),
      inverse_isBijectionFrom (orderTypeMap_isomorphism (hT.chain_wellOrder hB.1)).1⟩).elim

end Jech.Chapter09
