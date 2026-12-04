import Jech.Chapter09.OrdinalPrefixTrees

/-!
# Constructing a Kurepa tree from small initial traces

## The family condition in equation (9.12)

The proposed family $F$ consists of subsets of $\omega_1$,
has at least $\aleph_2$ members, and has only countably many
possible traces at each earlier ordinal:

$$|F|\ge\aleph_2,\qquad
  |\{X\cap\alpha:X\in F\}|\le\aleph_0
  \quad(\alpha<\omega_1).\tag{9.12}$$

The members of $F$ can be quite different globally even though
each bounded window reveals only countably many possibilities.
Record all successive windows of a set $X$ in one function,

$$f_X(\alpha)=X\cap\alpha\qquad(\alpha<\omega_1).$$

Take all proper prefixes of these functions and order them by
proper inclusion. The preceding prefix-tree results already
prove that this is a tree, identify its levels, and give one
long maximal branch for each $f_X$. What remains is to connect
small traces with countable levels and to verify that different
sets give different functions and branches.

<details class="proof" markdown="1">
<summary>The construction and its cardinal bounds</summary>

The prefix $f_X\restriction\alpha$ is determined by the one
set $X\cap\alpha$. Indeed, its value at any earlier
$\beta<\alpha$ is the further restriction of that set to
$\beta$. Thus the level at $\alpha$ is an image of the
countable trace family, and is at most countable.

If $X\ne Y$, a point $\xi$ in their symmetric difference
is visible in the trace at $\xi+1<\omega_1$. Therefore
$f_X\ne f_Y$. The limit-domain prefix theorem then gives
different maximal branches. Each such branch has length
$\omega_1$ and is uncountable. The given injection of
$\aleph_2$ into $F$ composes with these two actual graph
embeddings to give at least $\aleph_2$ uncountable branches.

No new Choice is used in this direction. The family condition
already includes the internal size witness, and every function,
prefix, trace, and branch is defined canonically from it.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, equation (9.12)(ii), p.119.
**Definition:** The initial trace family at a consists of intersections with a of all members of the given family.
**Rationale:** These are precisely the possibilities visible below one ordinal bound.
**Formalization:** Replacement constructs an actual set of trace subsets. -/
noncomputable def setInitialTraces (F a : V) : V := image (fun X => inter X a) F

/-- **Source:** Jech, Chapter 9, equation (9.12)(i)–(ii) and Lemma 9.25, p.119.
**Definition:** A Kurepa trace family consists of subsets of omega one, admits an injection from aleph two, and has at most countably many initial traces at each smaller ordinal.
**Rationale:** Packages the exact proposed characterization without assuming a Kurepa tree exists.
**Formalization:** The family, every trace carrier, and the cardinal lower-bound witness are actual internal sets or graphs. -/
def IsKurepaTraceFamily (F : V) : Prop :=
  F ⊆ˢ power (hartogs omega) ∧ CardinalLE (aleph (vsucc (vsucc empty))) F ∧
    ∀ a, a ∈ˢ hartogs omega → AtMostCountable (setInitialTraces F a)

/-- **Source:** Jech, Chapter 9, the functions f-X in the proof of Lemma 9.25, p.119.
**Definition:** The trace function records the intersection of X with each ordinal below k.
**Rationale:** A single graph stores all bounded observations of X.
**Formalization:** It is an actual graph on k with the specified intersection assignment. -/
noncomputable def subsetTraceFunction (k X : V) : V := graph k (fun a => inter X a)

/-- **Source:** Jech, Chapter 9, typing of the functions in Lemma 9.25, p.119.
**Statement:** A trace function on an ordinal is an internal function into that ordinal's power set.
**Proof:** Each trace is contained in its index, and every earlier ordinal is contained in the domain bound.
**Formalization:** Even for an arbitrary X, the power-set codomain is a fixed actual set. -/
theorem subsetTraceFunction_function {k : V} (hk : IsOrdinal k) (X : V) :
    IsFunctionFrom (subsetTraceFunction k X) k (power k) := by
  apply graph_isFunctionFrom
  intro a ha
  exact mem_power.mpr (Subset.trans (inter_subset_right X a) (hk.subset_of_mem ha))

/-- **Source:** Jech, Chapter 9, distinctness of the trace functions in Lemma 9.25, p.119.
**Statement:** On a limit ordinal, equal trace functions of two carrier subsets imply equality of the subsets.
**Proof:** Membership of a point is visible in its successor-index trace, which is still inside the limit domain.
**Formalization:** Both subset bounds and the necessary limit-domain hypothesis are explicit. -/
theorem subsetTraceFunction_injective {k X Y : V} (hk : IsLimitOrdinal k)
    (hX : X ⊆ˢ k) (hY : Y ⊆ˢ k)
    (he : subsetTraceFunction k X = subsetTraceFunction k Y) : X = Y := by
  apply ext
  intro x
  have htrace : ∀ a, a ∈ˢ k → inter X a = inter Y a := by
    intro a ha
    have h := congrArg (fun f => value f a) he
    simpa only [subsetTraceFunction, value_graph_on _ _ ha] using h
  constructor
  · intro hx
    have h := mem_inter.mpr ⟨hx, self_mem_vsucc x⟩
    exact (mem_inter.mp (htrace (vsucc x) (hk.succ_mem (hX x hx)) ▸ h)).1
  · intro hy
    have h := mem_inter.mpr ⟨hy, self_mem_vsucc x⟩
    exact (mem_inter.mp ((htrace (vsucc x) (hk.succ_mem (hY x hy))).symm ▸ h)).1

/-- **Source:** Jech, Chapter 9, countability of the families U-alpha in Lemma 9.25, p.119.
**Statement:** Restricting a trace function to an earlier ordinal is the trace function of its single intersection at that ordinal.
**Proof:** At every earlier index, intersecting once more discards nothing beyond the earlier intersection.
**Formalization:** This is exact equality of the two actual internal graphs. -/
theorem subsetTraceFunction_restrict {k a X : V} (ha : IsOrdinal a) (hak : a ⊆ˢ k) :
    restrict (subsetTraceFunction k X) a = subsetTraceFunction a (inter X a) := by
  unfold subsetTraceFunction
  rw [restrict_graph_subset hak]
  apply graph_congr_on
  intro b hb
  apply ext
  intro x
  constructor
  · intro hx
    have h := mem_inter.mp hx
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨h.1, ha.transitive b x hb h.2⟩, h.2⟩
  · intro hx
    have h := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_inter.mp h.1).1, h.2⟩

/-- **Source:** Jech, Chapter 9, the actual function family in Lemma 9.25, p.119.
**Definition:** The trace-function family is the image of the subset family under its canonical trace assignment.
**Rationale:** This supplies the function carrier used by the already checked prefix-tree construction.
**Formalization:** Replacement produces a single actual family of graph sets. -/
noncomputable def subsetTraceFunctions (k F : V) : V := image (subsetTraceFunction k) F

/-- **Source:** Jech, Chapter 9, the common graph bound in Lemma 9.25, p.119.
**Statement:** Every member of the trace-function family is a function on the common ordinal with values in its power set.
**Proof:** Apply the trace-function typing theorem to each image witness.
**Formalization:** Gives the exact function-space inclusion needed by the prefix-tree API. -/
theorem subsetTraceFunctions_subset {k : V} (hk : IsOrdinal k) (F : V) :
    subsetTraceFunctions k F ⊆ˢ functionSet k (power k) := by
  intro f hf
  obtain ⟨X, _, rfl⟩ := mem_image.mp hf
  exact mem_functionSet.mpr (subsetTraceFunction_function hk X)

/-- **Source:** Jech, Chapter 9, preservation of the family size in Lemma 9.25, p.119.
**Statement:** On a limit ordinal, the trace-function family is equinumerous with the original family of subsets of that ordinal.
**Proof:** The trace assignment is injective by successor-coordinate recovery and is onto its actual image.
**Formalization:** An explicit internal assignment graph witnesses the bijection. -/
theorem subsetTraceFunctions_equinumerous {k F : V} (hk : IsLimitOrdinal k)
    (hF : F ⊆ˢ power k) : EquinumerousSets F (subsetTraceFunctions k F) := by
  refine ⟨graph F (subsetTraceFunction k), graph_isBijectionFrom
    (fun X hX => mem_image.mpr ⟨X, hX, rfl⟩) ?_ ?_⟩
  · intro X Y hX hY he
    exact subsetTraceFunction_injective hk (mem_power.mp (hF X hX)) (mem_power.mp (hF Y hY)) he
  · intro f hf
    obtain ⟨X, hX, he⟩ := mem_image.mp hf
    exact ⟨X, hX, he.symm⟩

/-- **Source:** Jech, Chapter 9, the level bound in Lemma 9.25, p.119.
**Statement:** Restrictions of the trace-function family to a are exactly the trace-function image of the initial trace family at a.
**Proof:** Use the exact trace-function restriction identity for each original subset.
**Formalization:** This is equality of actual families, making countability transfer through Replacement explicit. -/
theorem subsetTraceFunctions_restrictions {k F a : V} (ha : IsOrdinal a) (hak : a ⊆ˢ k) :
    image (fun f => restrict f a) (subsetTraceFunctions k F) =
      image (subsetTraceFunction a) (setInitialTraces F a) := by
  apply ext
  intro s
  constructor
  · intro hs
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hs
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hf
    exact mem_image.mpr ⟨inter X a, mem_image.mpr ⟨X, hX, rfl⟩,
      subsetTraceFunction_restrict ha hak⟩
  · intro hs
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp hs
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hY
    exact mem_image.mpr ⟨subsetTraceFunction k X, mem_image.mpr ⟨X, hX, rfl⟩,
      (subsetTraceFunction_restrict ha hak).symm⟩

private theorem omegaOne_limit : IsLimitOrdinal (hartogs (omega : V)) := by
  apply infinite_cardinal_isLimit (hartogs_cardinal omega)
  exact (ordinal_infinite_iff_omega_subset (hartogs_ordinal omega)).mpr
    ((hartogs_ordinal omega).subset_of_mem (cardinalSuccessor_gt ordinal_omega))

/-- **Source:** Jech, Chapter 9, converse construction in Lemma 9.25, p.119.
**Statement:** Every Kurepa trace family canonically determines a Kurepa tree of prefixes of its trace functions.
**Proof:** The generic prefix-tree theorems give height omega one and exact levels; each level is an image of the corresponding countable trace family, and the family-size embeddings give aleph-two many distinct full-length branches.
**Formalization:** The theorem certifies the specified actual tree carrier and relation, including all levels, maximal branches, and the internal branch-count injection.
**Axiom note:** This direction requires no new Choice: the assumed trace-family condition already contains its size witness. -/
theorem kurepaTree_of_traceFamily {F : V} (hF : IsKurepaTraceFamily F) :
    IsKurepaTreeOn TreeSequenceLT
      (ordinalPrefixTree (hartogs omega) (subsetTraceFunctions (hartogs omega) F)) := by
  let k : V := hartogs omega
  let G := subsetTraceFunctions k F
  let T := ordinalPrefixTree k G
  have hk : IsLimitOrdinal k := omegaOne_limit
  have hG : G ⊆ˢ functionSet k (power k) := subsetTraceFunctions_subset hk.1 F
  have hFG : EquinumerousSets F G := subsetTraceFunctions_equinumerous hk hF.1
  have hFne : ∃ X, X ∈ˢ F := by
    obtain ⟨e, he⟩ := hF.2.1
    exact ⟨value e empty, function_value_mem he.1
      (omega_subset_aleph (ordinal_natural (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega))) empty empty_mem_omega)⟩
  have hGne : ∃ f, f ∈ˢ G := by
    obtain ⟨X, hX⟩ := hFne
    exact ⟨subsetTraceFunction k X, mem_image.mpr ⟨X, hX, rfl⟩⟩
  have hT : IsTreeOn TreeSequenceLT T := ordinalPrefixTree_isTree hk.1 hG
  have hheight : treeHeight TreeSequenceLT T = k := ordinalPrefixTree_height hk.1 hG hGne
  have hbranches : image (prefixSet k) G ⊆ˢ uncountableTreeBranches TreeSequenceLT T := by
    intro B hB
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hB
    have hb := ordinalPrefixTree_branch hk.1 hG hf
    have hlen := prefixSet_branchLength hk.1 (mem_functionSet.mp (hG f hf))
    exact mem_uncountableTreeBranches.mpr ⟨hb,
      (branch_uncountable_iff_length_omegaOne hT hheight hb).mpr hlen⟩
  refine ⟨hT, hheight, ?_, hF.2.1.trans (hFG.cardinalLE.trans
    ((prefixBranchFamily_equinumerous hk hG).symm.cardinalLE.trans
      (cardinalLE_of_subset hbranches)))⟩
  intro a
  by_cases ha : a ∈ˢ k
  · rw [ordinalPrefixTree_level hk.1 hG ha,
      subsetTraceFunctions_restrictions (hk.1.mem ha) (hk.1.subset_of_mem ha)]
    exact atMostCountable_image (hF.2.2 a ha) (subsetTraceFunction a)
  · have he : treeLevel TreeSequenceLT T a = empty := by
      apply eq_empty
      intro s hs
      have hs' := mem_treeLevel.mp hs
      have hd := (ordinalPrefixTree_function hk.1 hG hs'.1).1
      have hda := (ordinalPrefixTree_nodeHeight hk.1 hG hs'.1).symm.trans hs'.2
      exact ha (hda ▸ hd)
    rw [he]
    exact Or.inl empty_finiteSet

end Jech.Chapter09
