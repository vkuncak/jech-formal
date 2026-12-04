import Jech.Chapter09.ColoringTreeBranches
import Jech.Chapter09.LocalTreeBounds

/-!
# Pair colorings with a small range after each point

For the finite-arity strengthening after Lemma 9.26, a color can be an
entire profile of earlier finite configurations. The collection of all
profiles may be large. What matters is that, after a fixed earlier
label $\beta$, fewer than $\kappa$ profiles can occur.

For a pair coloring $f$, collect its later colors at $\beta$:

$$C_\beta=\{f(\{\beta,\alpha\}):\beta<\alpha<\kappa\}.$$

Suppose each $C_\beta$ has size below the inaccessible cardinal
$\kappa$. The same exact first-new-prefix construction still produces
a tree of height $\kappa$ with small levels. At a prefix node $t_\beta$,
every next entry belongs to $C_\beta$, so the local-value level theorem
applies even when the full color carrier is large.

A full branch gives a set of $\kappa$ labels on which the color of
$\{\beta,\alpha\}$ depends only on the earlier label $\beta$.
We call this the **end-homogeneous pair property**. Its purpose is to
make all sufficiently late endpoints agree on earlier configuration
profiles. The next stage of the finite-arity proof will turn that
agreement into an ordinary homogeneous set by induction.

<details class="proof" markdown="1">
<summary>Local bounds and branch agreement</summary>

The stage graph is bijective with the actual coloring-tree carrier.
Its inverse gives each prefix node its unique ordinal construction
label. Assign to that node the corresponding set $C_\beta$.

For an entry of a later node, prefix closure identifies its preceding
prefix with an earlier constructed node. The proved color identity
places the entry in that earlier label's later-color set. Local
smallness therefore yields small levels. Full carrier cardinality
and regularity again give exact height $\kappa$.

The tree property supplies a full branch of full length. Its label
set has the same cardinality. For a fixed label $\beta$ on this branch,
its next branch value is fixed. Every later label on the branch gives
the same value at the length of $t_\beta$, and the recursion identifies
that value with its pair color. This proves the stated end-homogeneity.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, local profile ranges for the finite-arity strengthening after Lemma 9.26, p.121.
**Definition:** Collect the pair colors obtained by keeping the earlier label fixed and allowing every later label below the bound.
**Rationale:** These are the values available immediately above the corresponding constructed node.
**Formalization:** The color collection is an actual Replacement image of a separated final segment. -/
noncomputable def pairLaterColors (k f b : V) : V :=
  image (fun a => value f (upair b a)) (sep k (fun a => b ∈ˢ a))

/-- **Source:** Jech, Chapter 9, the local profile bounds used after Lemma 9.26.
**Statement:** A later-color value has an actual larger witnessing label below the ordinal bound.
**Proof:** Expand the internal image and separation definitions.
**Formalization:** No coloring assumptions are needed for this membership characterization. -/
theorem mem_pairLaterColors {k f b c : V} :
    c ∈ˢ pairLaterColors k f b ↔ ∃ a, a ∈ˢ k ∧ b ∈ˢ a ∧ c = value f (upair b a) := by
  constructor
  · intro hc
    obtain ⟨a, ha, he⟩ := mem_image.mp hc
    exact ⟨a, (mem_sep.mp ha).1, (mem_sep.mp ha).2, he⟩
  · rintro ⟨a, ha, hba, he⟩
    exact mem_image.mpr ⟨a, mem_sep.mpr ⟨ha, hba⟩, he⟩

/-- **Source:** Jech, Chapter 9, end-homogeneous profiles in the finite-arity consequence after Lemma 9.26, p.121.
**Definition:** On the given label set, fixing the earlier endpoint makes the pair color independent of the later endpoint.
**Rationale:** This records the agreement produced directly by one full branch before the final finite-arity induction.
**Formalization:** All labels and color values are actual internal sets; carrier and typing hypotheses enter the existence theorem. -/
def IsEndHomogeneousPairOn (f H : V) : Prop :=
  ∀ b, b ∈ˢ H → ∀ a, a ∈ˢ H → ∀ c, c ∈ˢ H →
    b ∈ˢ a → b ∈ˢ c → value f (upair b a) = value f (upair b c)

/-- **Source:** Jech, Chapter 9, label order along a coloring-tree branch in Lemma 9.26 and its finite-arity extension.
**Statement:** Increasing labels on a coloring-tree branch give properly increasing node prefixes.
**Proof:** Branch comparison leaves three cases; equality contradicts injectivity and reverse extension contradicts the proved strict order of construction labels.
**Formalization:** This uses the exact recursive nodes and retains the supplied branch rather than imposing an unrelated order on its labels. -/
theorem coloringBranchLabels_prefix {k J f z B a b : V} (hk : IsOrdinal k)
    (hf : IsColoring f k (vsucc (vsucc empty)) J) (hz : z ∈ˢ J)
    (hB : IsBranchOn TreeSequenceLT (coloringTreeCarrier k f z) B)
    (ha : a ∈ˢ coloringBranchLabels k f z B) (hb : b ∈ˢ coloringBranchLabels k f z B)
    (hab : a ∈ˢ b) : TreeSequenceLT (coloringTreeValue f z a) (coloringTreeValue f z b) := by
  have ha' := mem_sep.mp ha
  have hb' := mem_sep.mp hb
  rcases hB.1.2.trichotomy ha'.2 hb'.2 with hp | he | hp
  · exact hp
  · have heq := coloringTreeValue_injective hk hf hz ha'.1 hb'.1 he
    exact ((hk.mem hb'.1).not_mem_self (heq ▸ hab)).elim
  · have hba := (coloringTreeValue_prefix_color hk hf hz ha'.1 hb'.1 hp).1
    exact ((hk.mem hb'.1).mem_asymm hab hba).elim

/-- **Source:** Jech, Chapter 9, the branch-profile agreement underlying the finite-arity consequence after Lemma 9.26.
**Statement:** The labels of a full branch in a limit-height coloring tree are end-homogeneous for the original pair coloring.
**Proof:** Each fixed earlier node has a next value on the branch; every longer branch node retains that value, which the recursive equation identifies with its pair color.
**Formalization:** Works for arbitrary actual color carriers, without assuming they are smaller than the height. -/
theorem coloringBranchLabels_endHomogeneous {k J f z B : V} (hk : IsLimitOrdinal k)
    (hf : IsColoring f k (vsucc (vsucc empty)) J) (hz : z ∈ˢ J)
    (hB : IsBranchOn TreeSequenceLT (coloringTreeCarrier k f z) B)
    (hfull : branchLength TreeSequenceLT B = k) :
    IsEndHomogeneousPairOn f (coloringBranchLabels k f z B) := by
  have hT := coloringTreeCarrier_sequenceTree hk.1 hf hz
  intro b hb a ha c hc hba hbc
  have hpA := coloringBranchLabels_prefix hk.1 hf hz hB hb ha hba
  have hpC := coloringBranchLabels_prefix hk.1 hf hz hB hb hc hbc
  obtain ⟨i, _, hnext⟩ := hT.branch_next hk hB hfull (mem_sep.mp hb).2
  have hcolorA := (coloringTreeValue_prefix_color hk.1 hf hz
    (mem_sep.mp ha).1 (mem_sep.mp hb).1 hpA).2
  have hcolorC := (coloringTreeValue_prefix_color hk.1 hf hz
    (mem_sep.mp hc).1 (mem_sep.mp hb).1 hpC).2
  have hA := hT.branch_next_value hB (mem_sep.mp hb).2 (mem_sep.mp ha).2 hpA hnext
  have hC := hT.branch_next_value hB (mem_sep.mp hb).2 (mem_sep.mp hc).2 hpC hnext
  exact (hcolorA.symm.trans hA).trans (hcolorC.symm.trans hC).symm

/-- **Source:** Jech, Chapter 9, locally bounded coloring trees for the finite-arity strengthening after Lemma 9.26, p.121.
**Statement:** If every fixed-label later-color set is smaller than an inaccessible cardinal, the exact coloring tree has small levels and height equal to that cardinal.
**Proof:** Decode each prefix's unique stage through the inverse stage graph, bound its next entries by that label's later-color set, apply the local-value level theorem, and use full carrier cardinality to establish height.
**Formalization:** The large common color carrier remains an actual set; both stage coding and decoding are actual internal bijections. -/
theorem coloringTreeCarrier_local_height (hAC : AxiomOfChoice V) {k J f z : V}
    (hk : IsInaccessibleCardinal hAC k) (hf : IsColoring f k (vsucc (vsucc empty)) J) (hz : z ∈ˢ J)
    (hlocal : ∀ b, b ∈ˢ k → CardinalLT (pairLaterColors k f b) k) :
    treeHeight TreeSequenceLT (coloringTreeCarrier k f z) = k ∧
      ∀ a, a ∈ˢ k → CardinalLT (treeLevel TreeSequenceLT (coloringTreeCarrier k f z) a) k := by
  let F := coloringTreeValue f z
  let T := coloringTreeCarrier k f z
  let e := graph k F
  have he : IsBijectionFrom e k T := by
    apply graph_isBijectionFrom
    · exact fun a ha => mem_image.mpr ⟨a, ha, rfl⟩
    · exact fun a b ha hb heq => coloringTreeValue_injective hk.1.1.ordinal hf hz ha hb heq
    · intro t ht
      obtain ⟨a, ha, heq⟩ := mem_image.mp ht
      exact ⟨a, ha, heq.symm⟩
  let L := fun s => pairLaterColors k f (value (inverse e) s)
  have hT := coloringTreeCarrier_sequenceTree hk.1.1.ordinal hf hz
  have hL : ∀ s, s ∈ˢ T → CardinalLT (L s) k :=
    fun s hs => hlocal _ (function_value_mem (inverse_isBijectionFrom he).1 hs)
  have hvalues : ∀ t, t ∈ˢ T → ∀ i, i ∈ˢ dom t → value t i ∈ˢ L (restrict t i) := by
    intro t ht i hi
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
    have hspec := coloringTreeValue_spec hk.1.1.ordinal hf hz a ha
    obtain ⟨b, hb, hprefix⟩ := hspec.2.2.2.2.1 i hi
    have hbk := hk.1.1.ordinal.transitive _ _ ha hb
    have hd : dom (F b) = i := (congrArg dom hprefix).trans
      (dom_restrict_eq_of_subset (hspec.1.subset_of_mem hi))
    have hp : TreeSequenceLT (F b) (F a) := by
      refine ⟨?_, ?_⟩
      · change coloringTreeValue f z b ⊆ˢ coloringTreeValue f z a
        rw [hprefix]
        exact restrict_subset _ _
      intro heq
      have hdi : i = dom (F a) := hd.symm.trans (congrArg dom heq)
      exact hspec.1.not_mem_self (hdi ▸ hi)
    have hcolor := (coloringTreeValue_prefix_color hk.1.1.ordinal hf hz ha hbk hp).2
    rw [hd] at hcolor
    have hlabel : value (inverse e) (restrict (F a) i) = b := by
      rw [← hprefix]
      have h := bijection_inverse_value he hbk
      rw [value_graph_on _ _ hbk] at h
      exact h
    change value (F a) i ∈ˢ pairLaterColors k f (value (inverse e) (restrict (F a) i))
    rw [hlabel]
    exact mem_pairLaterColors.mpr ⟨a, ha, hb, hcolor⟩
  have hlevels := hT.small_levels_of_local_values hAC hk L hL hvalues
  refine ⟨tree_height_eq_of_size_and_small_levels hAC hk.1 hT.isTree
    (coloringTreeCarrier_equinumerous hk.1.1.ordinal hf hz) ?_ hlevels, hlevels⟩
  intro x hx
  rw [hT.nodeHeight hx]
  exact (hT.functions x hx).1

/-- **Source:** Jech, Chapter 9, end-homogeneous profile construction for the finite-arity consequence after Lemma 9.26, p.121.
**Statement:** At an inaccessible cardinal with the tree property, every pair coloring with smaller fixed-label later-color sets has a full-sized end-homogeneous label subset.
**Proof:** The exact coloring tree has small levels by local range bounds; a full branch has full length and its label set has the asserted size and endpoint agreement.
**Formalization:** The color carrier itself may be large. The theorem constructs an actual internal subset and cardinality witness; all cardinal estimates use explicit AC. -/
theorem treeProperty_locally_small_pair_coloring (hAC : AxiomOfChoice V) {k J f : V}
    (hk : IsInaccessibleCardinal hAC k) (htree : HasTreeProperty k)
    (hf : IsColoring f k (vsucc (vsucc empty)) J)
    (hlocal : ∀ b, b ∈ˢ k → CardinalLT (pairLaterColors k f b) k) :
    ∃ H, H ⊆ˢ k ∧ EquinumerousSets H k ∧ IsEndHomogeneousPairOn f H := by
  let z := value f (upair empty (vsucc empty))
  have hz : z ∈ˢ J := function_value_mem hf
    (mem_subsetsOfSize_two.mpr ⟨empty, hk.1.2.1 _ empty_mem_omega,
      vsucc empty, hk.1.2.1 _ (vsucc_mem_omega empty_mem_omega),
      natural_ne_vsucc empty_mem_omega, rfl⟩)
  have hT := coloringTreeCarrier_sequenceTree hk.1.1.ordinal hf hz
  have hh := coloringTreeCarrier_local_height hAC hk hf hz hlocal
  obtain ⟨B, hB, hsize⟩ := htree.branch TreeSequenceLT (coloringTreeCarrier k f z) hT.isTree hh.1 hh.2
  have hfull := branchLength_eq_of_full_size hk.1.1 hT.isTree hh.1 hB hsize
  have hlim := infinite_cardinal_isLimit hk.1.1
    ((ordinal_infinite_iff_omega_subset hk.1.1.ordinal).mpr hk.1.2.1)
  exact ⟨coloringBranchLabels k f z B, sep_subset,
    (coloringBranchLabels_equinumerous hk.1.1.ordinal hf hz hB.1.1).trans hsize,
    coloringBranchLabels_endHomogeneous hlim hf hz hB hfull⟩

end Jech.Chapter09

