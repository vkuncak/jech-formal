import Jech.Chapter09.KurepaTraceTrees
import Jech.Chapter09.KurepaFunctions

/-!
# The Kurepa trace characterization

## Reading branches through bounded windows

To obtain subsets of $\omega_1$ from a Kurepa tree, first
inject its node carrier into $\omega_1$. Such an injection
exists because the tree is the union of $\aleph_1$ countable
levels. Apply it to each uncountable branch. Injectivity
preserves distinct branches and their cardinal lower bound.

Why are there only countably many possible traces below a fixed
$\alpha<\omega_1$? The nodes whose codes lie below $\alpha$
form an at most countable set. Their heights are at most countable
as well and, by regularity of $\omega_1$, are bounded by one
$\beta<\omega_1$. A long branch's node at level $\beta$
then determines which of those earlier coded nodes are on the
branch. There are only countably many nodes on that level, so
there are only countably many traces below $\alpha$.

This argument permits any proved injection of the tree into
$\omega_1$. It does not silently assume that the numeric labels
increase along the tree relation: the separate bounded-height
argument supplies exactly the information needed from the labels.

<details class="proof" markdown="1">
<summary>Carrier size and bounded-height preparation</summary>

Collect the levels as an actual image of $\omega_1$. That
family has size at most $\aleph_1$, and each member injects
into $\omega$, hence into $\omega_1$. The internal union
bound gives an injection of the tree into $\omega_1$.

For an initial code interval $\alpha$, restrict this injection
to the nodes with labels in $\alpha$. Their set injects into
the countable ordinal $\alpha$. Its height image is at most
countable, so its supremum is below the regular cardinal
$\omega_1$. Each of those node heights is at most the supremum.
The closed history of the branch node at that supremum therefore
determines the entire requested trace, including a possible node
at the bounding level itself.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05 Jech.Chapter08

universe u
variable {V : Type u} [SetTheory V]

private theorem omegaOne_limit : IsLimitOrdinal (hartogs (omega : V)) := by
  apply infinite_cardinal_isLimit (hartogs_cardinal omega)
  exact (ordinal_infinite_iff_omega_subset (hartogs_ordinal omega)).mpr
    ((hartogs_ordinal omega).subset_of_mem (cardinalSuccessor_gt ordinal_omega))

/-- **Source:** Jech, Chapter 9, the carrier-size reduction in Lemma 9.25, p.119.
**Statement:** Under AC a height-omega-one tree with countable levels has an internal injection of its node carrier into omega one.
**Proof:** Its carrier lies in the union of the level family, which is an omega-one-sized image with all members at most countable; apply the internal union bound.
**Formalization:** Produces the required actual graph witness without assuming an order-preserving relabelling.
**Axiom note:** The simultaneous level injections in the union estimate use the explicit AC premise. -/
theorem countable_levels_cardinalLE_omegaOne (hAC : AxiomOfChoice V)
    {r : V → V → Prop} {T : V} (hheight : treeHeight r T = hartogs omega)
    (hlevels : ∀ a, AtMostCountable (treeLevel r T a)) : CardinalLE T (hartogs omega) := by
  let k : V := hartogs omega
  let H := image (treeLevel r T) k
  have hω : (omega : V) ⊆ˢ k :=
    (hartogs_ordinal omega).subset_of_mem (cardinalSuccessor_gt ordinal_omega)
  have hH : CardinalLE H k :=
    (cardinality_le_iff hAC).mp (cardinality_image_le hAC k (treeLevel r T))
  have hbound : ∀ X, X ∈ˢ H → CardinalLE X k := by
    intro X hX
    obtain ⟨a, _, rfl⟩ := mem_image.mp hX
    exact (hlevels a).cardinalLE.trans (cardinalLE_of_subset hω)
  have hcover : T ⊆ˢ sUnion H := by
    intro x hx
    have hh : nodeHeight r T x ∈ˢ k := by
      change nodeHeight r T x ∈ˢ hartogs omega
      exact hheight ▸ nodeHeight_mem_treeHeight hx
    exact mem_sUnion.mpr ⟨treeLevel r T (nodeHeight r T x),
      mem_image.mpr ⟨nodeHeight r T x, hh, rfl⟩, mem_treeLevel.mpr ⟨hx, rfl⟩⟩
  exact (cardinalLE_of_subset hcover).trans
    (union_cardinalLE_infinite hAC (hartogs_cardinal omega) hω hH hbound)

/-- **Source:** Jech, Chapter 9, bounded branch traces in the forward direction of Lemma 9.25, p.119.
**Statement:** For an injection of a height-omega-one tree into omega one, nodes in any initial code interval have heights bounded by one ordinal below omega one.
**Proof:** Those nodes inject into the initial interval, hence are at most countable; their height image is small and therefore bounded by regularity of omega one.
**Formalization:** The bound is the actual union of the Replacement height image of a separated node set.
**Axiom note:** The explicit AC premise is used for successor-cardinal regularity. -/
theorem tree_code_bounded_heights (hAC : AxiomOfChoice V)
    {r : V → V → Prop} {T e a : V}
    (hheight : treeHeight r T = hartogs omega)
    (he : IsInjectionFrom e T (hartogs omega)) (ha : a ∈ˢ hartogs omega) :
    ∃ b, b ∈ˢ hartogs omega ∧
      ∀ x, x ∈ˢ T → value e x ∈ˢ a → nodeHeight r T x ⊆ˢ b := by
  let k : V := hartogs omega
  let K := sep T (fun x => value e x ∈ˢ a)
  have hKa : CardinalLE K a := by
    refine ⟨graph K (value e), graph_isInjectionFrom
      (fun x hx => (mem_sep.mp hx).2) ?_⟩
    intro x y hx hy hxy
    exact he.value_injective (mem_sep.mp hx).1 (mem_sep.mp hy).1 hxy
  have hK : AtMostCountable K := atMostCountable_iff_cardinalLE_omega.mpr
    (hKa.trans (mem_hartogs_iff.mp ha).2)
  let H := image (nodeHeight r T) K
  have hHsmall := atMostCountable_image hK (nodeHeight r T)
  have hHsub : H ⊆ˢ k := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    change nodeHeight r T x ∈ˢ hartogs omega
    exact hheight ▸ nodeHeight_mem_treeHeight (mem_sep.mp hx).1
  have hreg : IsRegularCardinal k :=
    cardinalSuccessor_regular hAC omega_isCardinal (Subset.refl omega)
  have hlt : CardinalLT H (cofinality k) := by
    rw [hreg.2.2]
    exact cardinalLT_of_ordinal_bound (hartogs_cardinal omega)
      (cardinalSuccessor_gt ordinal_omega) hHsmall.cardinalLE
  have hbound := small_subset_bounded omegaOne_limit
    (ne_empty_of_mem (cardinalSuccessor_gt (V := V) ordinal_omega)) hHsub hlt
  refine ⟨sUnion H, hbound.2, ?_⟩
  intro x hx hxa
  exact subset_union_of_mem (mem_image.mpr ⟨x, mem_sep.mpr ⟨hx, hxa⟩, rfl⟩)

/-- **Source:** Jech, Chapter 9, reading branch traces from one level in Lemma 9.25, p.119.
**Definition:** The trace read from a node is the image of coded nodes below the code bound that belong to its closed predecessor history.
**Rationale:** Including the endpoint handles nodes whose heights equal the chosen height bound.
**Formalization:** Separation in the actual tree carrier, followed by Replacement, constructs the exact bounded trace set. -/
noncomputable def levelNodeTrace (r : V → V → Prop) (T e a t : V) : V :=
  image (value e) (sep T (fun x => value e x ∈ˢ a ∧ (x = t ∨ r x t)))

/-- **Source:** Jech, Chapter 9, bounded trace determination in Lemma 9.25, p.119.
**Statement:** The initial coded trace of a long branch is exactly the trace read from its node at any level bounding the heights of the relevant coded nodes.
**Proof:** A branch member at an earlier or equal height belongs to that node's closed history; conversely branch predecessor closure recovers every coded history node.
**Formalization:** This is exact equality of internal subsets of the code ordinal, and does not require the code labels to preserve tree order. -/
theorem branch_image_initial_trace {r : V → V → Prop} {T B e a b k : V}
    (hT : IsTreeOn r T) (hB : IsBranchOn r T B) (hlen : branchLength r B = k)
    (hb : b ∈ˢ k)
    (hbound : ∀ x, x ∈ˢ T → value e x ∈ˢ a → nodeHeight r T x ⊆ˢ b) :
    inter (image (value e) B) a = levelNodeTrace r T e a (branchNode r B b) := by
  have hn := branchNode_spec hT hB (hlen.symm ▸ hb)
  apply ext
  intro z
  constructor
  · intro hz
    have hz' := mem_inter.mp hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz'.1
    exact mem_image.mpr ⟨x, mem_sep.mpr ⟨hB.1.1 x hx, hz'.2,
      branchNode_after hT hB hx (hlen.symm ▸ hb) (hbound x (hB.1.1 x hx) hz'.2)⟩, rfl⟩
  · intro hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    have hx' := mem_sep.mp hx
    have hxB : x ∈ˢ B := by
      rcases hx'.2.2 with heq | hlt
      · exact heq.symm ▸ hn.1
      · exact (hB.downwardClosed hT).2 _ hn.1 x hx'.1 hlt
    exact mem_inter.mpr ⟨mem_image.mpr ⟨x, hxB, rfl⟩, hx'.2.1⟩

/-!
## Lemma 9.25

**Statement.** A Kurepa tree exists if and only if there is a
family $F$ of subsets of $\omega_1$ satisfying equation (9.12):
at least $\aleph_2$ distinct members, but at most countably
many initial traces at every $\alpha<\omega_1$.

The two directions describe the same tension in different forms.
A tree has many long branches despite having small individual
levels. A trace family has many global subsets despite having
small families of bounded observations.

<details class="proof" markdown="1">
<summary>Proof of the equivalence</summary>

Starting with a Kurepa tree, choose an injection of its nodes
into $\omega_1$ by the countable-level union bound and take
the image of every uncountable branch. Direct image under an
injection preserves distinct subsets, so the resulting family
still has at least $\aleph_2$ members. At a fixed initial code
interval, the bounded-height theorem supplies one level that
determines every branch trace. The traces form a subset of an
image of that countable level, so they are at most countable.

Conversely, replace each set $X$ in a family satisfying (9.12)
by the function recording $X\cap\alpha$ at every ordinal
$\alpha<\omega_1$. The preceding module constructs the
actual tree of all its proper prefixes. Its levels are
countable images of the corresponding trace families, its
height is exactly $\omega_1$, and distinct original sets give
distinct uncountable maximal branches. The internal lower-bound
injection yields the required $\aleph_2$ branches.

This is an equivalence of existence statements. It does not
assert either existence statement outright. The source's later
independence and equiconsistency discussion is a forward
reference, not a consequence proved by this equivalence alone.

</details>
-/

/-- **Source:** Jech, Chapter 9, forward direction of Lemma 9.25, p.119.
**Statement:** Under AC a Kurepa tree gives an actual family of subsets of omega one with at least aleph-two members and countably many initial traces at each ordinal.
**Proof:** Inject the node carrier into omega one and image all uncountable branches; bounded code intervals have bounded heights, so each trace is determined by a node on one countable level.
**Formalization:** The family is an actual Replacement image and both its cardinal lower bound and trace-countability bounds are witnessed by internal graph constructions.
**Axiom note:** The carrier injection and regularity of omega one use exactly the explicit AC premise. -/
theorem kurepa_trace_family (hAC : AxiomOfChoice V) {r : V → V → Prop} {T : V}
    (hT : IsKurepaTreeOn r T) : ∃ F : V, IsKurepaTraceFamily F := by
  obtain ⟨e, he⟩ := countable_levels_cardinalLE_omegaOne hAC hT.height hT.levels
  let B := uncountableTreeBranches r T
  let F := image (fun C => image (value e) C) B
  have hBpow : B ⊆ˢ power T := sep_subset
  have himage := subsetFamily_image_equinumerous he hBpow
  refine ⟨F, ⟨?_, hT.many_branches.trans himage.cardinalLE, ?_⟩⟩
  · intro X hX
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hX
    apply mem_power.mpr
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact function_value_mem he.1 (mem_power.mp (hBpow C hC) x hx)
  · intro a ha
    obtain ⟨b, hb, hbound⟩ := tree_code_bounded_heights hAC hT.height he ha
    apply atMostCountable_subset (atMostCountable_image (hT.levels b) (levelNodeTrace r T e a))
    intro X hX
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp hX
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hY
    have hc := mem_uncountableTreeBranches.mp hC
    have hlen := (branch_uncountable_iff_length_omegaOne hT.toIsTreeOn hT.height hc.1).mp hc.2
    have hn := branchNode_spec hT.toIsTreeOn hc.1 (hlen.symm ▸ hb)
    exact mem_image.mpr ⟨branchNode r C b, mem_treeLevel.mpr ⟨hc.1.1.1 _ hn.1, hn.2⟩,
      branch_image_initial_trace hT.toIsTreeOn hc.1 hlen hb hbound⟩

/-- **Source:** Jech, Chapter 9, Lemma 9.25 and equation (9.12), p.119.
**Statement:** Under AC, existence of a Kurepa tree is equivalent to existence of a Kurepa trace family.
**Proof:** Apply the actual branch-image construction in one direction and the actual trace-prefix-tree construction in the other.
**Formalization:** Both sides quantify over internal carriers and witness-bearing cardinal bounds; relations are carrier-restricted as in the established tree definition and its set-relation encoding bridge.
**Axiom note:** AC is explicit in the forward direction; the converse construction itself is Choice-free. -/
theorem lemma_9_25 (hAC : AxiomOfChoice V) :
    (∃ T, ∃ r : V → V → Prop, IsKurepaTreeOn r T) ↔ ∃ F : V, IsKurepaTraceFamily F := by
  constructor
  · rintro ⟨T, r, hT⟩
    exact kurepa_trace_family hAC hT
  · rintro ⟨F, hF⟩
    exact ⟨ordinalPrefixTree (hartogs omega) (subsetTraceFunctions (hartogs omega) F),
      TreeSequenceLT, kurepaTree_of_traceFamily hF⟩

end Jech.Chapter09
