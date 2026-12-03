import Jech.Chapter04.SequentialTrees

/-!
# Transfinite pruning of sequential trees

## Equation (4.8) — iterating the splitting derivative

Starting with a sequential tree $T$, repeatedly discard nodes that do
not split. At a nonzero limit stage retain exactly the nodes surviving
every earlier stage:

$$T_0=T,\qquad T_{\alpha+1}=T_\alpha',\qquad
T_\lambda=\bigcap_{\beta<\lambda}T_\beta
\quad(\lambda\text{ a nonzero limit}).$$

Every stage is a sequential tree, and the trees decrease as their
ordinal indices increase. Because the original node carrier is
countable, some countable ordinal $\theta$ satisfies
$T_\theta=T_{\theta+1}$. Thereafter the tree never changes. The
stable tree is either empty or perfect.

<details class="proof" markdown="1">
<summary>Proof of stabilization</summary>

Transfinite recursion on actual ordinal graphs constructs the stages.
The successor operation is contracting, and the relative intersection
at a limit stays inside the finite-sequence carrier. Downward closure
is preserved both by the derivative and by intersections.

If every stage below the first uncountable ordinal strictly decreased,
label each stage by the least natural code of a node removed there.
Different stages remove disjoint nodes, so these labels would inject
that ordinal into omega. This contradicts the defining property of
Hartogs of omega. Equality at one successor step persists by
transfinite induction, yielding a constant tail. The generic
contracting-set construction already proves this argument; the present
module supplies its exact tree hypotheses and consequences.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, contraction in equation (4.8), p.43.
**Statement:** Splitting differentiation is a contracting operation on
subsets of the finite-natural-sequence carrier.
**Proof:** The derivative is a separated subset of its input.
**Formalization:** Supplies the exact hypothesis of the generic descending-set iteration. -/
theorem treeDerivative_contracting :
    IsContractingOn (treeDerivative (V := V)) (finiteSequences omega) :=
  fun T _ => treeDerivative_subset T

/-- **Source:** Jech, Chapter 4, equation (4.8), p.43.
**Definition:** The alpha-th tree derivative is the transfinite contracting
iteration of splitting differentiation inside the finite-sequence carrier.
**Rationale:** Successor pruning and limit intersection form one coherent process.
**Formalization:** The underlying recursion and every stage are internal sets. -/
noncomputable def treeDerivativeStage (T a : V) : V :=
  descendingIterate (finiteSequences omega) T treeDerivative a

/-- **Source:** Jech, Chapter 4, initial clause of (4.8), p.43.
**Statement:** The zero-th tree stage is the original tree.
**Proof:** Apply the initial equation of descending iteration.
**Formalization:** Zero is the internal empty ordinal. -/
theorem treeDerivativeStage_zero (T : V) : treeDerivativeStage T empty = T :=
  descendingIterate_zero _ _ _

/-- **Source:** Jech, Chapter 4, successor clause of (4.8), p.43.
**Statement:** The next stage is the splitting derivative of the current stage.
**Proof:** Apply the successor equation of descending iteration.
**Formalization:** The predecessor is required to be an internal ordinal. -/
theorem treeDerivativeStage_succ (T : V) {a : V} (ha : IsOrdinal a) :
    treeDerivativeStage T (vsucc a) = treeDerivative (treeDerivativeStage T a) :=
  descendingIterate_succ _ _ _ ha

/-- **Source:** Jech, Chapter 4, limit clause of (4.8), p.43.
**Statement:** A nonzero limit stage is the intersection of all earlier stages.
**Proof:** Apply the limit equation of descending iteration.
**Formalization:** The bounded family is formed by Replacement on the limit ordinal. -/
theorem treeDerivativeStage_limit (T : V) {a : V}
    (ha : IsLimitOrdinal a) (hne : a ≠ empty) :
    treeDerivativeStage T a =
      familyInter (finiteSequences omega) (image (treeDerivativeStage T) a) :=
  descendingIterate_limit _ _ _ ha hne

/-- **Source:** Jech, Chapter 4, preservation of trees in (4.8), p.43.
**Statement:** Every ordinal stage of a sequential tree is a sequential tree.
**Proof:** Transfinite induction uses the derivative-subtree theorem and
preservation of downward closure by intersections.
**Formalization:** Empty stages and nonzero limit stages are both included. -/
theorem treeDerivativeStage_isTree {T : V} (hT : IsSequentialTree T)
    {a : V} (ha : IsOrdinal a) : IsSequentialTree (treeDerivativeStage T a) := by
  apply transfinite_induction (fun a => IsSequentialTree (treeDerivativeStage T a)) _ _ _ a ha
  · rwa [treeDerivativeStage_zero]
  · intro b hb ih
    rw [treeDerivativeStage_succ _ hb]
    exact treeDerivative_isTree ih
  · intro b hb hne ih
    rw [treeDerivativeStage_limit _ hb hne]
    refine ⟨familyInter_subset _ _, ?_⟩
    intro s t hs ht hst
    refine mem_familyInter.mpr ⟨hs, ?_⟩
    intro C hC
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hC
    exact (ih c hc).downward hs
      ((mem_familyInter.mp ht).2 _ (mem_image.mpr ⟨c, hc, rfl⟩)) hst

/-- **Source:** Jech, Chapter 4, decreasing stages in (4.8), pp.43–44.
**Statement:** Increasing the ordinal index shrinks the tree.
**Proof:** Apply the general antitonicity theorem for contracting iteration.
**Formalization:** Non-strict ordinal comparison is internal set inclusion. -/
theorem treeDerivativeStage_antitone {T a b : V} (hT : IsSequentialTree T)
    (ha : IsOrdinal a) (hb : IsOrdinal b) (hab : a ⊆ˢ b) :
    treeDerivativeStage T b ⊆ˢ treeDerivativeStage T a :=
  descendingIterate_antitone hT.subsets treeDerivative_contracting ha hb hab

/-- **Source:** Jech, Chapter 4, decreasing stages in (4.8), pp.43–44.
**Statement:** Every derivative stage is contained in the original tree.
**Proof:** Compare it with the initial stage.
**Formalization:** This also bounds every stage path set by the original paths. -/
theorem treeDerivativeStage_subset {T a : V} (hT : IsSequentialTree T)
    (ha : IsOrdinal a) : treeDerivativeStage T a ⊆ˢ T :=
  descendingIterate_subset_initial hT.subsets treeDerivative_contracting ha

/-- **Source:** Jech, Chapter 4, stabilization below omega-one, p.43.
**Statement:** The tree derivative reaches equal consecutive stages below
Hartogs of omega. **Proof:** The node carrier is countable and the operation contracts.
**Formalization:** Hartogs of omega is the previously constructed first uncountable ordinal. -/
theorem treeDerivative_stabilizes {T : V} (hT : IsSequentialTree T) :
    ∃ a, a ∈ˢ hartogs (omega : V) ∧
      treeDerivativeStage T a = treeDerivativeStage T (vsucc a) :=
  descendingIterate_countable_stabilizes hT.subsets treeDerivative_contracting
    (Or.inr finiteSequences_omega_countable)

/-- **Source:** Jech, Chapter 4, permanent countable stabilization, pp.43–44.
**Statement:** A countable ordinal begins a constant tail of the tree derivative.
**Proof:** Combine the countable-carrier stabilization theorem with permanence
of equality after a successor step.
**Formalization:** Includes exact ordinalhood, countability, and every later equality. -/
theorem treeDerivative_stable_tail {T : V} (hT : IsSequentialTree T) :
    ∃ a, IsOrdinal a ∧ AtMostCountable a ∧
      treeDerivativeStage T a = treeDerivativeStage T (vsucc a) ∧
      ∀ b, IsOrdinal b → a ⊆ˢ b → treeDerivativeStage T b = treeDerivativeStage T a :=
  descendingIterate_countable_stable_tail hT.subsets treeDerivative_contracting
    (Or.inr finiteSequences_omega_countable)

/-!
## Equation (4.9) — accounting for every discarded path

Taking paths commutes with intersections of node sets. Consequently a
path cannot first disappear at a limit stage: its failure there already
occurs at an earlier stage. Thus, at any ordinal $\theta$,

$$[T]\setminus[T_\theta]
 =\bigcup_{\alpha<\theta}
   \bigl([T_\alpha]\setminus[T_{\alpha+1}]\bigr).$$

The source applies this identity at a countable stabilizing stage.
There is also a useful uniform way to prove the countability conclusion.
Label each discarded path by its exit node at its unique removal step.
The same node cannot be removed at two different stages. Within one
stage the earlier exit-node theorem distinguishes different paths.
Hence all discarded paths inject into the single countable node carrier.

<details class="proof" markdown="1">
<summary>Proof of the union identity and the uniform counting map</summary>

Membership in a path set means that all finite prefixes belong to the
node set. Reordering the two universal quantifiers proves that paths
commute with intersections. Transfinite induction now locates a
successor removal step for every path absent at a later stage: at a
successor it was either just removed or already absent; at a limit
some earlier intersection condition already failed.

Use the least eligible ordinal below the final stage as the removal
index, and then the least failed natural prefix as the exit node.
If two paths receive the same node, that node's removal indices agree
because the node sets decrease. The one-step label injectivity then
identifies the paths. A single internal graph witnesses the resulting
countability bound. No separate choice of counting maps for a family
of countable sets occurs.

</details>
-/

/-- **Source:** Jech, Chapter 4, intersections before equation (4.9), p.44.
**Statement:** Paths through an intersection of node sets are the intersection
of their path sets. **Proof:** Commute the prefix and family membership quantifiers.
**Formalization:** Both intersections are relative to their actual internal carriers. -/
theorem treePaths_intersection (I : V) (F : V → V) :
    treePaths (familyInter (finiteSequences omega) (image F I)) =
      familyInter baireSpace (image (fun i => treePaths (F i)) I) := by
  apply ext
  intro f
  constructor
  · intro hf
    have hp := mem_treePaths.mp hf
    refine mem_familyInter.mpr ⟨hp.1, ?_⟩
    intro C hC
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hC
    refine mem_treePaths.mpr ⟨hp.1, ?_⟩
    intro n hn
    exact (mem_familyInter.mp (hp.2 n hn)).2 _ (mem_image.mpr ⟨i, hi, rfl⟩)
  · intro hf
    have hp := mem_familyInter.mp hf
    refine mem_treePaths.mpr ⟨hp.1, ?_⟩
    intro n hn
    refine mem_familyInter.mpr ⟨bairePrefix_mem hp.1 hn, ?_⟩
    intro C hC
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hC
    exact (mem_treePaths.mp (hp.2 _ (mem_image.mpr ⟨i, hi, rfl⟩))).2 n hn

/-- **Source:** Jech, Chapter 4, limit path identity before (4.9), p.44.
**Statement:** The paths at a nonzero limit stage are exactly the paths
present at every earlier stage.
**Proof:** Combine the limit tree equation with the intersection identity.
**Formalization:** Includes all earlier ordinal stages, not merely a chosen cofinal sequence. -/
theorem treePaths_stage_limit (T : V) {a : V} (ha : IsLimitOrdinal a) (hne : a ≠ empty) :
    treePaths (treeDerivativeStage T a) =
      familyInter baireSpace (image (fun b => treePaths (treeDerivativeStage T b)) a) := by
  rw [treeDerivativeStage_limit T ha hne, treePaths_intersection]

/-- **Source:** Jech, Chapter 4, removal stages underlying (4.9), p.44.
**Statement:** Every original path absent at an ordinal stage disappears
at some earlier successor step.
**Proof:** Transfinite induction uses the intersection characterization at limits.
**Formalization:** The witnessing ordinal lies in the prescribed final stage. -/
theorem treePaths_removed_at (T : V) {b : V} (hb : IsOrdinal b) :
    ∀ f, f ∈ˢ treePaths T → ¬ f ∈ˢ treePaths (treeDerivativeStage T b) →
      ∃ a, a ∈ˢ b ∧ f ∈ˢ treePaths (treeDerivativeStage T a) ∧
        ¬ f ∈ˢ treePaths (treeDerivativeStage T (vsucc a)) := by
  classical
  apply transfinite_induction (fun b =>
    ∀ f, f ∈ˢ treePaths T → ¬ f ∈ˢ treePaths (treeDerivativeStage T b) →
      ∃ a, a ∈ˢ b ∧ f ∈ˢ treePaths (treeDerivativeStage T a) ∧
        ¬ f ∈ˢ treePaths (treeDerivativeStage T (vsucc a))) _ _ _ b hb
  · intro f hf hnot
    exact (hnot ((treeDerivativeStage_zero T).symm ▸ hf)).elim
  · intro c _ ih f hf hnot
    by_cases hfc : f ∈ˢ treePaths (treeDerivativeStage T c)
    · exact ⟨c, self_mem_vsucc c, hfc, hnot⟩
    · obtain ⟨a, ha, hfa, hna⟩ := ih f hf hfc
      exact ⟨a, mem_vsucc.mpr (Or.inl ha), hfa, hna⟩
  · intro c hc hne ih f hf hnot
    have hex : ∃ d, d ∈ˢ c ∧ ¬ f ∈ˢ treePaths (treeDerivativeStage T d) := by
      apply Classical.byContradiction
      intro hnone
      apply hnot
      rw [treePaths_stage_limit T hc hne]
      refine mem_familyInter.mpr ⟨(mem_treePaths.mp hf).1, ?_⟩
      intro C hC
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hC
      exact Classical.byContradiction (fun h => hnone ⟨d, hd, h⟩)
    obtain ⟨d, hd, hnd⟩ := hex
    obtain ⟨a, ha, hfa, hna⟩ := ih d hd f hf hnd
    exact ⟨a, hc.1.transitive _ _ hd ha, hfa, hna⟩

/-- **Source:** Jech, Chapter 4, equation (4.9), p.44.
**Statement:** Paths lost before an ordinal stage are the union of the
paths removed at its earlier successor steps.
**Proof:** Locate a removal step for the forward inclusion and use
decreasingness for the reverse inclusion.
**Formalization:** Replacement and Union produce the displayed internal union family. -/
theorem treePaths_removed_union {T b : V} (hT : IsSequentialTree T) (hb : IsOrdinal b) :
    diff (treePaths T) (treePaths (treeDerivativeStage T b)) =
      sUnion (image (fun a => diff (treePaths (treeDerivativeStage T a))
        (treePaths (treeDerivative (treeDerivativeStage T a)))) b) := by
  apply ext
  intro f
  constructor
  · intro hf
    obtain ⟨a, ha, hfa, hna⟩ := treePaths_removed_at T hb f (mem_diff.mp hf).1 (mem_diff.mp hf).2
    rw [treeDerivativeStage_succ T (hb.mem ha)] at hna
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨a, ha, rfl⟩, mem_diff.mpr ⟨hfa, hna⟩⟩
  · intro hf
    obtain ⟨C, hC, hf⟩ := mem_sUnion.mp hf
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hC
    have hfa := (mem_diff.mp hf).1
    have hnot := (mem_diff.mp hf).2
    refine mem_diff.mpr ⟨treePaths_mono (treeDerivativeStage_subset hT (hb.mem ha)) f hfa, ?_⟩
    intro hfb
    apply hnot
    have hsub := treeDerivativeStage_antitone hT (hb.mem ha).succ hb (hb.succ_subset_iff.mpr ha)
    rw [treeDerivativeStage_succ T (hb.mem ha)] at hsub
    exact treePaths_mono hsub f hfb

/-- **Source:** Jech, Chapter 4, uniform removal labels for (4.9), p.44.
**Definition:** Select the least successor-removal index of a path below
the specified final stage.
**Rationale:** Ordinal leastness makes the indexing assignment canonical.
**Formalization:** Totalized values outside the removed-path domain carry no claim. -/
noncomputable def treePathRemovalStage (T b f : V) : V :=
  ordinalLeast b (fun a => f ∈ˢ treePaths (treeDerivativeStage T a) ∧
    ¬ f ∈ˢ treePaths (treeDerivativeStage T (vsucc a)))

/-- **Source:** Jech, Chapter 4, removal indices in (4.9), p.44.
**Statement:** A discarded path has its selected removal index below
the final ordinal stage and disappears at that successor step.
**Proof:** Apply ordinal leastness to the removal-step existence theorem.
**Formalization:** The index and its two path-membership assertions are explicit. -/
theorem treePathRemovalStage_spec {T b f : V} (hb : IsOrdinal b)
    (hf : f ∈ˢ diff (treePaths T) (treePaths (treeDerivativeStage T b))) :
    treePathRemovalStage T b f ∈ˢ b ∧
      f ∈ˢ treePaths (treeDerivativeStage T (treePathRemovalStage T b f)) ∧
      ¬ f ∈ˢ treePaths (treeDerivativeStage T (vsucc (treePathRemovalStage T b f))) := by
  have h := ordinalLeast_spec hb _
    (treePaths_removed_at T hb f (mem_diff.mp hf).1 (mem_diff.mp hf).2)
  exact ⟨h.1, h.2.1⟩

/-- **Source:** Jech, Chapter 4, countability conclusion of (4.9), p.44.
**Definition:** Label a discarded path by its exit node at its removal stage.
**Rationale:** Nodes removed at distinct stages cannot repeat.
**Formalization:** Composes two specified least-index assignments into one internal graph rule. -/
noncomputable def treeRemovalLabel (T b f : V) : V :=
  treeExitNode (treeDerivativeStage T (treePathRemovalStage T b f)) f

/-- **Source:** Jech, Chapter 4, uniform discarded-path counting, p.44.
**Statement:** Each discarded-path label is a finite natural node removed
at that path's selected stage.
**Proof:** Apply the one-step exit-node specification at the selected ordinal.
**Formalization:** The two consecutive node-membership assertions support cross-stage injectivity. -/
theorem treeRemovalLabel_spec {T b f : V} (hb : IsOrdinal b)
    (hf : f ∈ˢ diff (treePaths T) (treePaths (treeDerivativeStage T b))) :
    treeRemovalLabel T b f ∈ˢ finiteSequences (omega : V) ∧
      treeRemovalLabel T b f ∈ˢ treeDerivativeStage T (treePathRemovalStage T b f) ∧
      ¬ treeRemovalLabel T b f ∈ˢ treeDerivativeStage T (vsucc (treePathRemovalStage T b f)) := by
  have h := treePathRemovalStage_spec hb hf
  rw [treeDerivativeStage_succ T (hb.mem h.1)] at h
  have hs := treeExitNode_spec (mem_diff.mpr h.2)
  refine ⟨hs.1, hs.2.2.1, ?_⟩
  rw [treeDerivativeStage_succ T (hb.mem h.1)]
  exact hs.2.2.2

/-- **Source:** Jech, Chapter 4, uniform discarded-path counting, p.44.
**Statement:** The removal-label assignment is injective on all paths
discarded before an ordinal stage.
**Proof:** Equal nodes have equal removal stages by decreasingness;
one-step exit-node injectivity then identifies the paths.
**Formalization:** Supplies one counting map without selecting a family of counting maps. -/
theorem treeRemovalLabel_injective {T b f g : V} (hT : IsSequentialTree T)
    (hb : IsOrdinal b)
    (hf : f ∈ˢ diff (treePaths T) (treePaths (treeDerivativeStage T b)))
    (hg : g ∈ˢ diff (treePaths T) (treePaths (treeDerivativeStage T b)))
    (he : treeRemovalLabel T b f = treeRemovalLabel T b g) : f = g := by
  have hsf := treePathRemovalStage_spec hb hf
  have hsg := treePathRemovalStage_spec hb hg
  have hlf := treeRemovalLabel_spec hb hf
  have hlg := treeRemovalLabel_spec hb hg
  have hstage : treePathRemovalStage T b f = treePathRemovalStage T b g :=
    descendingIterate_removal_unique hT.subsets treeDerivative_contracting
      (hb.mem hsf.1) (hb.mem hsg.1) hlf.2.1 hlf.2.2 (he.symm ▸ hlg.2.1) (he.symm ▸ hlg.2.2)
  rw [treeDerivativeStage_succ T (hb.mem hsf.1)] at hsf
  rw [treeDerivativeStage_succ T (hb.mem hsg.1), ← hstage] at hsg
  change treeExitNode (treeDerivativeStage T (treePathRemovalStage T b f)) f =
    treeExitNode (treeDerivativeStage T (treePathRemovalStage T b g)) g at he
  rw [← hstage] at he
  exact treeExitNode_injective (mem_diff.mpr hsf.2) (mem_diff.mpr hsg.2) he

/-- **Source:** Jech, Chapter 4, countability after equation (4.9), p.44.
**Statement:** The paths discarded before any ordinal stage are at most countable.
**Proof:** Their removal-label graph injects them into the countable finite-sequence carrier.
**Formalization:** The uniform node coding proves a slightly stronger bound
than the source's countable-stage union argument, without countable Choice. -/
theorem tree_removed_atMostCountable {T b : V} (hT : IsSequentialTree T) (hb : IsOrdinal b) :
    AtMostCountable (diff (treePaths T) (treePaths (treeDerivativeStage T b))) := by
  apply atMostCountable_iff_cardinalLE_omega.mpr
  have h : CardinalLE (diff (treePaths T) (treePaths (treeDerivativeStage T b)))
      (finiteSequences (omega : V)) :=
    ⟨graph _ (treeRemovalLabel T b), graph_isInjectionFrom
      (fun _ hf => (treeRemovalLabel_spec hb hf).1)
      (fun _ _ hf hg he => treeRemovalLabel_injective hT hb hf hg he)⟩
  exact h.trans finiteSequences_omega_countable.cardinalLE

/-!
## The stable perfect part of a closed Baire set

Choose the least stabilizing ordinal below Hartogs of omega and call it
the **splitting rank** of the tree. Its stable node set is empty or
perfect, so its path set is empty or perfect. All other original paths
form the at most countable discarded part.

Applied to the associated tree of a closed Baire set $F$, this gives
the Cantor–Bendixson decomposition described in the source. For an
uncountable $F$, the perfect part cannot be empty: otherwise the whole
of $F$ would be the at most countable discarded part. The two pieces
are disjoint because the discarded part is defined by relative difference.

<details class="proof" markdown="1">
<summary>Proof of the decomposition</summary>

Stabilization supplies a nonempty set of eligible ordinals below
Hartogs of omega; its least member defines the rank. The successor
equation says that its tree is fixed by splitting differentiation.
The fixed-tree characterization then yields emptiness or perfectness.
The path set of a perfect tree is perfect by Lemma 4.11's construction.

Every stable node belongs to the original tree, hence every stable
path belongs to the original closed set. The uniform removal-label
injection proves that the complementary paths are at most countable.
If the original closed set is uncountable, emptiness of the stable
path set contradicts that bound. No metric or representation of real
numbers is needed for this tree form of the theorem.

</details>
-/

/-- **Source:** Jech, Chapter 4, countable stabilizing ordinal, pp.43–44.
**Definition:** The splitting rank is the least stabilizing stage below
Hartogs of omega. **Rationale:** Leastness makes the rank canonical.
**Formalization:** The ordinal selection is totalized; its specification assumes a sequential tree. -/
noncomputable def treeSplittingRank (T : V) : V :=
  ordinalLeast (hartogs omega) (fun a =>
    treeDerivativeStage T a = treeDerivativeStage T (vsucc a))

/-- **Source:** Jech, Chapter 4, stabilization rank, pp.43–44.
**Statement:** The splitting rank is a countable ordinal, stabilizes the
tree, and is at most every eligible stage below Hartogs of omega.
**Proof:** Apply ordinal leastness to the proved stabilization witness.
**Formalization:** Countability follows from Hartogs membership, not from an external ordinal bound. -/
theorem treeSplittingRank_spec {T : V} (hT : IsSequentialTree T) :
    treeSplittingRank T ∈ˢ hartogs (omega : V) ∧
      treeDerivativeStage T (treeSplittingRank T) =
        treeDerivativeStage T (vsucc (treeSplittingRank T)) ∧
      ∀ a, a ∈ˢ hartogs (omega : V) →
        treeDerivativeStage T a = treeDerivativeStage T (vsucc a) →
          a = treeSplittingRank T ∨ treeSplittingRank T ∈ˢ a :=
  ordinalLeast_spec (hartogs_ordinal omega) _ (treeDerivative_stabilizes hT)

/-- **Source:** Jech, Chapter 4, countable splitting rank, p.43.
**Statement:** The selected rank is an at most countable internal ordinal.
**Proof:** Unpack its membership in Hartogs of omega.
**Formalization:** This includes rank zero for an already fixed tree. -/
theorem treeSplittingRank_countable {T : V} (hT : IsSequentialTree T) :
    IsOrdinal (treeSplittingRank T) ∧ AtMostCountable (treeSplittingRank T) := by
  have h := mem_hartogs_iff.mp (treeSplittingRank_spec hT).1
  exact ⟨h.1, atMostCountable_iff_cardinalLE_omega.mpr h.2⟩

/-- **Source:** Jech, Chapter 4, stable tree T theta, pp.43–44.
**Definition:** The tree kernel is the derivative stage at the selected splitting rank.
**Rationale:** It is the surviving finite information after all nonsplitting parts disappear.
**Formalization:** This is an actual internal node set at a countable ordinal stage. -/
noncomputable def treeKernel (T : V) : V := treeDerivativeStage T (treeSplittingRank T)

/-- **Source:** Jech, Chapter 4, stable tree, pp.43–44.
**Statement:** The kernel is a sequential subtree of the original tree
and is fixed by the splitting derivative.
**Proof:** Use the stage invariant, decreasingness, and the successor equation at the rank.
**Formalization:** Records the precise properties needed for path perfectness. -/
theorem treeKernel_spec {T : V} (hT : IsSequentialTree T) :
    IsSequentialTree (treeKernel T) ∧ treeKernel T ⊆ˢ T ∧
      treeDerivative (treeKernel T) = treeKernel T := by
  have hr := (treeSplittingRank_countable hT).1
  have hfix := (treeSplittingRank_spec hT).2.1
  rw [treeDerivativeStage_succ T hr] at hfix
  exact ⟨treeDerivativeStage_isTree hT hr, treeDerivativeStage_subset hT hr, hfix.symm⟩

/-- **Source:** Jech, Chapter 4, stable perfect tree, p.43.
**Statement:** The stable tree is empty or perfect.
**Proof:** A nonempty fixed sequential tree is perfect.
**Formalization:** Retains the empty alternative required for countable original path sets. -/
theorem treeKernel_empty_or_perfect {T : V} (hT : IsSequentialTree T) :
    treeKernel T = empty ∨ IsPerfectTree (treeKernel T) := by
  classical
  by_cases he : treeKernel T = empty
  · exact Or.inl he
  · exact Or.inr ((perfectTree_iff_fixed (treeKernel_spec hT).1).mpr
      ⟨he, (treeKernel_spec hT).2.2⟩)

/-- **Source:** Jech, Chapter 4, empty stable tree, pp.43–44.
**Statement:** The empty tree has no infinite paths.
**Proof:** A path would have its zero-length prefix in the empty node set.
**Formalization:** No nonempty-tree convention is built into the path definition. -/
theorem treePaths_empty : treePaths (empty : V) = empty := by
  apply ext
  intro f
  constructor
  · intro hf
    exact (not_mem_empty _ ((mem_treePaths.mp hf).2 empty empty_mem_omega)).elim
  · intro hf
    exact (not_mem_empty f hf).elim

/-- **Source:** Jech, Chapter 4, perfect/countable decomposition in Baire space,
p.44. **Definition:** The canonical perfect part of a closed set is the
path set of its associated tree's stable kernel.
**Rationale:** It retains precisely the paths surviving transfinite splitting pruning.
**Formalization:** The assignment is defined on internal sets and specified for closed Baire subsets. -/
noncomputable def bairePerfectKernel (F : V) : V := treePaths (treeKernel (closedTree F))

/-- **Source:** Jech, Chapter 4, Baire-space Cantor–Bendixson decomposition,
p.44. **Statement:** A closed Baire set has a canonical subset that is
empty or perfect, with at most countable complement inside the original set.
**Proof:** Apply the stable-tree dichotomy and uniform removed-path counting
to its associated tree, then use the closed-set representation equality.
**Formalization:** The stable part is the specified internal kernel, not an existentially chosen subset. -/
theorem bairePerfectKernel_spec {F : V} (hF : IsClosed baireTopology baireSpace F) :
    bairePerfectKernel F ⊆ˢ F ∧
      (bairePerfectKernel F = empty ∨ IsPerfectSet baireTopology baireSpace (bairePerfectKernel F)) ∧
      AtMostCountable (diff F (bairePerfectKernel F)) := by
  have hT := closedTree_isTree F
  have hsub := treePaths_mono (treeKernel_spec hT).2.1
  rw [treePaths_closedTree hF] at hsub
  refine ⟨hsub, ?_, ?_⟩
  · rcases treeKernel_empty_or_perfect hT with he | hp
    · left
      change treePaths (treeKernel (closedTree F)) = empty
      rw [he, treePaths_empty]
    · exact Or.inr (perfectTree_paths hp)
  · have h := tree_removed_atMostCountable hT (treeSplittingRank_countable hT).1
    rw [treePaths_closedTree hF] at h
    exact h

/-- **Source:** Jech, Chapter 4, Baire-space Cantor–Bendixson conclusion,
p.44. **Statement:** An uncountable closed Baire set has a nonempty
perfect kernel and an at most countable discarded part.
**Proof:** If the stable path set were empty, the whole original set would
be at most countable, contradicting uncountability.
**Formalization:** Nonemptiness is part of the proved perfect-set predicate. -/
theorem baire_uncountable_kernel_perfect {F : V}
    (hF : IsClosed baireTopology baireSpace F) (hunc : UncountableSet F) :
    IsPerfectSet baireTopology baireSpace (bairePerfectKernel F) := by
  have hs := bairePerfectKernel_spec hF
  rcases hs.2.1 with he | hp
  · have hc := hs.2.2
    rw [he, relativeComplement_empty] at hc
    exact ((uncountable_iff_not_atMostCountable.mp hunc) hc).elim
  · exact hp

/-- **Source:** Jech, Chapter 4, Baire-space Cantor–Bendixson decomposition,
p.44. **Statement:** Every uncountable closed Baire set is a disjoint union
of a nonempty perfect set and an at most countable set.
**Proof:** Use the canonical kernel and its relative complement; their
union and disjointness follow by elementary membership cases.
**Formalization:** The two components are actual internal subsets with exact equality to the original set. -/
theorem baire_cantor_bendixson {F : V} (hF : IsClosed baireTopology baireSpace F)
    (hunc : UncountableSet F) :
    ∃ P S, IsPerfectSet baireTopology baireSpace P ∧ AtMostCountable S ∧
      inter P S = empty ∧ F = binUnion P S := by
  classical
  have hs := bairePerfectKernel_spec hF
  refine ⟨bairePerfectKernel F, diff F (bairePerfectKernel F),
    baire_uncountable_kernel_perfect hF hunc, hs.2.2, ?_, ?_⟩
  · apply ext
    intro x
    constructor
    · intro hx
      exact ((mem_diff.mp (mem_inter.mp hx).2).2 (mem_inter.mp hx).1).elim
    · intro hx
      exact (not_mem_empty x hx).elim
  · apply ext
    intro x
    constructor
    · intro hx
      by_cases hxp : x ∈ˢ bairePerfectKernel F
      · exact mem_binUnion.mpr (Or.inl hxp)
      · exact mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨hx, hxp⟩))
    · intro hx
      rcases mem_binUnion.mp hx with hx | hx
      · exact hs.1 x hx
      · exact (mem_diff.mp hx).1

end Jech.Chapter04
