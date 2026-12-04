import Jech.Chapter09.StationaryAlmostDisjoint
import Jech.Chapter09.SpecialTrees

/-!
# Coding long branches by countable levels

## Branches separate permanently

Two distinct maximal branches cannot meet again after they have
separated. If a node $x$ lies on one branch but not the other,
every later node of the first branch has $x$ in its history.
A common later node would therefore put $x$ on both branches,
because maximal branches contain all predecessors of their nodes.

For a branch of length $\kappa$, its node at level $\alpha$
is read from the inverse of its canonical order-type graph. Thus
the branch-node assignment is an actual, uniquely determined
internal function; no simultaneous selection of branch points is
needed. The following lemmas record that precise construction.

<details class="proof" markdown="1">
<summary>Proof of permanent separation</summary>

If one maximal branch were contained in another, maximality would
make them equal. For distinct branches choose a node $x$ of the
first which is absent from the second. Let $\alpha$ be its
height. At every level $\beta\ge\alpha$, the first branch's
node is either $x$ or lies strictly above $x$: the reverse
comparison would make $\beta<\alpha$, contrary to the height
bound. If the second branch had the same node at level $\beta$,
predecessor closure would put $x$ on it, a contradiction.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05 Jech.Chapter08

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, coding uncountable Kurepa branches by levels, p.119.
**Definition:** The node at a branch position is the value of the inverse canonical order-type graph at that ordinal.
**Rationale:** A well-ordered branch has exactly one node at every position below its length.
**Formalization:** Uses an existing actual inverse graph rather than choosing nodes independently. -/
noncomputable def branchNode (r : V → V → Prop) (B a : V) : V :=
  value (inverse (orderTypeMap r B)) a

/-- **Source:** Jech, Chapter 9, the branch-level coding after Definition 9.24, p.119.
**Statement:** Below a branch's length, its selected node belongs to that branch and has the prescribed full-tree height.
**Proof:** Apply the inverse order-type bijection and the equality between branch positions and full-tree heights.
**Formalization:** The output is an actual member of the intersection of the branch and the stated level. -/
theorem branchNode_spec {r : V → V → Prop} {T B a : V} (hT : IsTreeOn r T)
    (hB : IsBranchOn r T B) (ha : a ∈ˢ branchLength r B) :
    branchNode r B a ∈ˢ B ∧ nodeHeight r T (branchNode r B a) = a := by
  have hf := (orderTypeMap_isomorphism (hT.chain_wellOrder hB.1)).1
  have hx : branchNode r B a ∈ˢ B := function_value_mem (inverse_isBijectionFrom hf).1 ha
  exact ⟨hx, (branch_orderTypeMap_value hT hB hx).symm.trans (bijection_value_inverse hf ha)⟩

/-- **Source:** Jech, Chapter 9, exact branch-coordinate recovery, pp.114,119.
**Statement:** Reading a branch at the full-tree height of one of its nodes recovers that very node.
**Proof:** The branch order-type value is its tree height, and inverse evaluation cancels a bijection.
**Formalization:** This identity is about the actual canonical graph and needs no Choice. -/
theorem branchNode_height {r : V → V → Prop} {T B x : V} (hT : IsTreeOn r T)
    (hB : IsBranchOn r T B) (hx : x ∈ˢ B) :
    branchNode r B (nodeHeight r T x) = x := by
  unfold branchNode
  rw [← branch_orderTypeMap_value hT hB hx]
  exact bijection_inverse_value (orderTypeMap_isomorphism (hT.chain_wellOrder hB.1)).1 hx

/-- **Source:** Jech, Chapter 9, permanent separation of branches used in Kurepa coding, p.119.
**Statement:** A branch node at a later or equal level lies on or strictly above each earlier specified node of that branch.
**Proof:** Branch linearity gives three alternatives; the reverse strict comparison contradicts the ordinal height bound.
**Formalization:** Both equality and strict predecessor cases are retained for the threshold level. -/
theorem branchNode_after {r : V → V → Prop} {T B x a : V} (hT : IsTreeOn r T)
    (hB : IsBranchOn r T B) (hx : x ∈ˢ B) (ha : a ∈ˢ branchLength r B)
    (hxa : nodeHeight r T x ⊆ˢ a) : x = branchNode r B a ∨ r x (branchNode r B a) := by
  have hs := branchNode_spec hT hB ha
  rcases hB.1.2.trichotomy hx hs.1 with hlt | he | hgt
  · exact Or.inr hlt
  · exact Or.inl he
  · have hm := nodeHeight_lt hT (hB.1.1 _ hs.1) (hB.1.1 x hx) hgt
    rw [hs.2] at hm
    exact ((branchLength_ordinal hT hB).mem ha).not_mem_self (hxa a hm) |>.elim

/-- **Source:** Jech, Chapter 9, almost disjointness of long Kurepa branches, p.119.
**Statement:** Distinct branches of the same length have different nodes at all levels beyond some ordinal threshold.
**Proof:** A node of the first branch missing from the second remains in the history of every later first-branch node, and predecessor closure forbids any such later coincidence.
**Formalization:** The threshold is the actual tree height of a separating node; no regularity or Choice is required. -/
theorem long_branches_eventually_separate {r : V → V → Prop} {T B C k : V}
    (hT : IsTreeOn r T) (hB : IsBranchOn r T B) (hC : IsBranchOn r T C)
    (hBk : branchLength r B = k) (hCk : branchLength r C = k) (hne : B ≠ C) :
    ∃ a, a ∈ˢ k ∧ ∀ b, b ∈ˢ k → a ⊆ˢ b → branchNode r B b ≠ branchNode r C b := by
  classical
  have hex : ∃ x, x ∈ˢ B ∧ ¬ x ∈ˢ C := by
    apply Classical.byContradiction
    intro hn
    have hBC : B ⊆ˢ C := by
      intro x hx
      apply Classical.byContradiction
      intro hnot
      exact hn ⟨x, hx, hnot⟩
    exact hne (hB.2 C hC.1 hBC).symm
  obtain ⟨x, hx, hxC⟩ := hex
  have hheight : nodeHeight r T x ∈ˢ k := by
    rw [← hBk, branchLength_eq_nodeHeights hT hB]
    exact mem_image.mpr ⟨x, hx, rfl⟩
  refine ⟨nodeHeight r T x, hheight, ?_⟩
  intro b hb hbound he
  have hCnode := (branchNode_spec hT hC (hCk.symm ▸ hb)).1
  rcases branchNode_after hT hB hx (hBk.symm ▸ hb) hbound with hxeq | hxlt
  · exact hxC (hxeq.symm ▸ he.symm ▸ hCnode)
  · exact hxC ((hC.downwardClosed hT).2 _ hCnode x (hB.1.1 x hx) (he ▸ hxlt))

/-!
## Countable labels on all levels

Choose an injection of each countable level into $\omega$.
This is a genuine simultaneous selection: countability of each
level separately does not itself specify the collection of
labellings. We use the explicit Axiom of Choice once, with every
candidate injection graph bounded by
$\mathcal P(T\times\omega)$.

For a branch $B$ of length $\omega_1$, its code at $\alpha$
is the natural label of its unique node on level $\alpha$.
The code is an actual function $\omega_1\to\omega$.
Permanent separation of distinct branches, together with
injectivity of each level's labels, makes these functions
eventually different. Hence their agreement sets are countable.

<details class="proof" markdown="1">
<summary>Proof of the branch-to-function construction</summary>

The graph of every level injection lies inside
$T\times\omega$, so bounded relational AC supplies one graph
at each ordinal level. For a given branch, evaluate the chosen
level graph at the branch node read from its inverse order-type
map. This value lies in $\omega$.

At every sufficiently late level, two distinct branches have
distinct nodes. Injectivity of that level's labelling gives
different natural values there. The resulting code assignment
is therefore injective on any family of full-length branches.
A Kurepa tree supplies an internal injection of $\aleph_2$
into its long-branch carrier; retain its range, then apply the
code map. The resulting family has exactly size $\aleph_2$.

</details>
-/

/-- **Source:** Jech, Chapter 9, countable-level identifications after Definition 9.24, p.119.
**Statement:** Countable tree levels admit a simultaneously selected family of internal injections into omega.
**Proof:** Each level has an injection by countability, and every candidate graph lies in the fixed tree-times-omega product; apply bounded relational AC.
**Formalization:** The output is an actual function into the power set of that product, with the exact level domains certified.
**Axiom note:** This is the explicit simultaneous choice needed by the branch coding. -/
theorem countable_tree_level_injections (hAC : AxiomOfChoice V) {r : V → V → Prop} {T k : V}
    (hlevels : ∀ a, a ∈ˢ k → AtMostCountable (treeLevel r T a)) :
    ∃ E, IsFunctionFrom E k (power (prod T omega)) ∧
      ∀ a, a ∈ˢ k → IsInjectionFrom (value E a) (treeLevel r T a) omega := by
  apply hAC.select k (power (prod T omega))
    (fun a e => IsInjectionFrom e (treeLevel r T a) omega)
  intro a ha
  obtain ⟨e, he⟩ := (hlevels a ha).cardinalLE
  refine ⟨e, mem_power.mpr ?_, he⟩
  intro p hp
  obtain ⟨x, y, rfl⟩ := he.1.1.1 p hp
  have hx : x ∈ˢ treeLevel r T a := he.1.2.1 ▸ mem_dom.mpr ⟨y, hp⟩
  have hy : y ∈ˢ (omega : V) := he.1.2.2 y (mem_ran.mpr ⟨x, hp⟩)
  exact kpair_mem_prod.mpr ⟨(mem_treeLevel.mp hx).1, hy⟩

/-- **Source:** Jech, Chapter 9, functions coding uncountable Kurepa branches, p.119.
**Definition:** At each ordinal below k, read the selected level label of the canonical branch node.
**Rationale:** Countable level labels turn a long branch into a natural-valued function on its length.
**Formalization:** The code is an actual graph with exact domain k. -/
noncomputable def branchFunction (r : V → V → Prop) (k E B : V) : V :=
  graph k (fun a => value (value E a) (branchNode r B a))

/-- **Source:** Jech, Chapter 9, typing of Kurepa branch codes, p.119.
**Statement:** A full-length branch and injections of its levels into omega determine an internal function from that length to omega.
**Proof:** The branch-node specification puts each input to the selected injection on its exact level.
**Formalization:** Both the branch-coordinate map and all level maps are evaluated as internal graphs. -/
theorem branchFunction_function {r : V → V → Prop} {T k E B : V}
    (hT : IsTreeOn r T) (hB : IsBranchOn r T B) (hlen : branchLength r B = k)
    (hE : ∀ a, a ∈ˢ k → IsInjectionFrom (value E a) (treeLevel r T a) omega) :
    IsFunctionFrom (branchFunction r k E B) k omega := by
  apply graph_isFunctionFrom
  intro a ha
  have hs := branchNode_spec hT hB (hlen.symm ▸ ha)
  exact function_value_mem (hE a ha).1 (mem_treeLevel.mpr ⟨hB.1.1 _ hs.1, hs.2⟩)

/-- **Source:** Jech, Chapter 9, almost disjoint functions obtained from Kurepa branches, p.119.
**Statement:** Codes of two distinct branches of the same length are eventually different.
**Proof:** Beyond their separation threshold the branch nodes differ, and the selected level injection cannot give those nodes the same value.
**Formalization:** Uses the exact Chapter 8 eventual-disagreement predicate on the actual graph codes. -/
theorem branchFunction_eventuallyDifferent {r : V → V → Prop} {T k E B C : V}
    (hT : IsTreeOn r T) (hB : IsBranchOn r T B) (hC : IsBranchOn r T C)
    (hBk : branchLength r B = k) (hCk : branchLength r C = k)
    (hE : ∀ a, a ∈ˢ k → IsInjectionFrom (value E a) (treeLevel r T a) omega)
    (hne : B ≠ C) :
    IsEventuallyDifferentOn k (branchFunction r k E B) (branchFunction r k E C) := by
  obtain ⟨a, ha, hsep⟩ := long_branches_eventually_separate hT hB hC hBk hCk hne
  refine ⟨a, ha, ?_⟩
  intro b hb hab he
  have hBn := branchNode_spec hT hB (hBk.symm ▸ hb)
  have hCn := branchNode_spec hT hC (hCk.symm ▸ hb)
  apply hsep b hb hab
  apply (hE b hb).value_injective
    (mem_treeLevel.mpr ⟨hB.1.1 _ hBn.1, hBn.2⟩)
    (mem_treeLevel.mpr ⟨hC.1.1 _ hCn.1, hCn.2⟩)
  simpa only [branchFunction, value_graph_on _ _ hb] using he

/-- **Source:** Jech, Chapter 9, preservation of the number of Kurepa branches under coding, p.119.
**Statement:** Equal full-length branch codes come from equal branches.
**Proof:** Distinct branches would have eventually different codes, contradicted by equality at their separation threshold.
**Formalization:** Proves injectivity for the actual graph assignment, with no extra choice of coordinates. -/
theorem branchFunction_injective {r : V → V → Prop} {T k E B C : V}
    (hT : IsTreeOn r T) (hB : IsBranchOn r T B) (hC : IsBranchOn r T C)
    (hBk : branchLength r B = k) (hCk : branchLength r C = k)
    (hE : ∀ a, a ∈ˢ k → IsInjectionFrom (value E a) (treeLevel r T a) omega)
    (he : branchFunction r k E B = branchFunction r k E C) : B = C := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨a, ha, hdiff⟩ := branchFunction_eventuallyDifferent hT hB hC hBk hCk hE hne
  exact hdiff a ha (Subset.refl a) (congrArg (fun f => value f a) he)

/-- **Source:** Jech, Chapter 9, the stated almost disjoint function consequence of Kurepa trees, p.119.
**Statement:** Under explicit AC, a Kurepa tree yields exactly aleph two pairwise almost disjoint functions from omega one to omega.
**Proof:** Select injections on all countable levels, retain the aleph-two-sized range of the branch-count injection, and map each long branch to its eventually different level code.
**Formalization:** The retained branch family and final function family are actual images, with explicit internal bijections proving the exact cardinality.
**Axiom note:** The selected level labellings use bounded AC once; all branch-node readings are canonical. -/
theorem kurepa_almostDisjoint_function_family (hAC : AxiomOfChoice V)
    {r : V → V → Prop} {T : V} (hT : IsKurepaTreeOn r T) :
    ∃ F, F ⊆ˢ functionSet (hartogs omega) omega ∧
      IsAlmostDisjointFunctionFamily (hartogs omega) F ∧
      cardinality hAC F = aleph (vsucc (vsucc empty)) := by
  obtain ⟨E, _, hE⟩ := countable_tree_level_injections hAC (fun a _ => hT.levels a)
  obtain ⟨e, he⟩ := hT.many_branches
  let G := ran e
  have hG : ∀ B, B ∈ˢ G → IsBranchOn r T B ∧ branchLength r B = hartogs omega := by
    intro B hB
    have hb := mem_uncountableTreeBranches.mp (he.1.2.2 B hB)
    exact ⟨hb.1, (branch_uncountable_iff_length_omegaOne hT.toIsTreeOn hT.height hb.1).mp hb.2⟩
  let C := branchFunction r (hartogs omega) E
  have hfun : ∀ B, B ∈ˢ G → IsFunctionFrom (C B) (hartogs omega) omega := by
    intro B hB
    exact branchFunction_function hT.toIsTreeOn (hG B hB).1 (hG B hB).2 hE
  have hmap : EquinumerousSets G (image C G) := by
    refine ⟨graph G C, graph_isBijectionFrom
      (fun B hB => mem_image.mpr ⟨B, hB, rfl⟩) ?_ ?_⟩
    · intro B D hB hD hcode
      exact branchFunction_injective hT.toIsTreeOn (hG B hB).1 (hG D hD).1
        (hG B hB).2 (hG D hD).2 hE hcode
    · intro f hf
      obtain ⟨B, hB, hcode⟩ := mem_image.mp hf
      exact ⟨B, hB, hcode.symm⟩
  have hsize : EquinumerousSets (image C G) (aleph (vsucc (vsucc empty))) :=
    hmap.symm.trans (EquinumerousSets.symm ⟨e, he.toRange⟩)
  refine ⟨image C G, ?_, ⟨?_, ?_⟩,
    cardinality_eq_of_cardinal hAC (aleph_cardinal (ordinal_natural (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega)))) hsize⟩
  · intro f hf
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hf
    exact mem_functionSet.mpr (hfun B hB)
  · intro f hf
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hf
    exact ⟨(hfun B hB).1, (hfun B hB).2.1⟩
  · intro f hf g hg hne
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hf
    obtain ⟨D, hD, rfl⟩ := mem_image.mp hg
    apply eventuallyDifferent_small_agreement (hartogs_cardinal omega)
    exact branchFunction_eventuallyDifferent hT.toIsTreeOn (hG B hB).1 (hG D hD).1
      (hG B hB).2 (hG D hD).2 hE (fun hBD => hne (congrArg C hBD))

/-!
Combining the branch coding with the preceding exercise gives a
further conditional consequence: a Kurepa tree yields
$\aleph_2$ pairwise almost disjoint stationary subsets of
$\omega_1$. This is a consequence of a given Kurepa tree,
not a proof that a Kurepa tree exists.
-/

/-- **Source:** Jech, Chapter 9, Kurepa's function consequence and Exercise 9.12, pp.119,123.
**Statement:** Under AC a given Kurepa tree yields aleph-two many stationary subsets of omega one with pairwise at most countable intersections.
**Proof:** Apply the branch-code construction and then the corrected stationary-set exercise, identifying the second aleph with the successor of the Hartogs ordinal of omega.
**Formalization:** The theorem is conditional on the actual Kurepa-tree certificate and makes no existence assertion about such trees. -/
theorem kurepa_stationary_almostDisjoint_family (hAC : AxiomOfChoice V)
    {r : V → V → Prop} {T : V} (hT : IsKurepaTreeOn r T) :
    ∃ S, cardinality hAC S = aleph (vsucc (vsucc empty)) ∧
      (∀ A, A ∈ˢ S → IsStationary (hartogs omega) A) ∧
      ∀ A, A ∈ˢ S → ∀ B, B ∈ˢ S → A ≠ B → AtMostCountable (inter A B) := by
  have htwo : aleph (vsucc (vsucc empty) : V) = cardinalSuccessor (hartogs omega) := by
    change aleph (vsucc (vsucc (empty : V))) = cardinalSuccessor (hartogs omega)
    rw [aleph_succ ordinal_empty.succ, aleph_succ ordinal_empty, aleph_zero]
    rfl
  obtain ⟨F, hF, hAD, hsize⟩ := kurepa_almostDisjoint_function_family hAC hT
  obtain ⟨S, hS, hstat, hsmall⟩ := exercise_9_12 hAC hF hAD (hsize.trans htwo)
  exact ⟨S, hS.trans htwo.symm, hstat, hsmall⟩

end Jech.Chapter09
