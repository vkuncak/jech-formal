import Jech.Chapter11.AnalyticSets
import Jech.Chapter04.TreeDerivatives
import Jech.Chapter05.CountableChoiceConsequences

/-!
# The image-sensitive derivative of a sequential tree

For a map $f$ on Baire space, remove each node whose extending
paths have at most countably many distinct $f$-values. Restricting to
the surviving nodes gives another tree. The transfinite iteration
stabilizes at a countable ordinal because its nodes form a countable set.
A path lost in the iteration first fails at a successor step. Some
prefix of that path was removed there, so its image belongs to the
at most countable image associated to that removed node.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, the image-sensitive tree derivative in Theorem 11.18(iii), p. 151.
**Definition:** Take the image under the Baire map of paths through the given tree that extend a node.
**Rationale:** Large node images, rather than large preimages, determine survival.
**Formalization:** The paths are the intersection with the actual prefix cylinder. -/
noncomputable def analyticNodeImage (f T s : V) : V :=
  image (value f) (inter (treePaths T) (baireCylinder s))

/-- **Source:** Jech, the image-sensitive tree derivative in Theorem 11.18(iii), p. 151.
**Definition:** Retain exactly the nodes of a tree with uncountable node image.
**Rationale:** Removing a node accounts for only countably many distinct values.
**Formalization:** The derivative is a Separation subset of the actual node set. -/
noncomputable def analyticTreeDerivative (f T : V) : V :=
  sep T (fun s => UncountableSet (analyticNodeImage f T s))

private theorem analyticTreeDerivative_contracting (f : V) :
    IsContractingOn (analyticTreeDerivative f) (finiteSequences omega) :=
  fun _ _ => sep_subset

private theorem analyticTreeDerivative_isTree {f T : V} (hT : IsSequentialTree T) :
    IsSequentialTree (analyticTreeDerivative f T) := by
  refine ⟨Subset.trans sep_subset hT.subsets, ?_⟩
  intro s t hs ht hst
  obtain ⟨ht', hunc⟩ := mem_sep.mp ht
  refine mem_sep.mpr ⟨hT.downward hs ht' hst, uncountable_of_subset hunc ?_⟩
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  have hTa := (mem_inter.mp ha).1
  obtain ⟨ha', hta⟩ := mem_baireCylinder.mp (mem_inter.mp ha).2
  exact mem_image.mpr ⟨a, mem_inter.mpr ⟨hTa, mem_baireCylinder.mpr ⟨ha', Subset.trans hst hta⟩⟩, rfl⟩

/-- **Source:** Jech, the transfinite stages in Theorem 11.18(iii), p. 151.
**Definition:** Iterate the image-sensitive derivative from the full finite-natural-sequence tree.
**Rationale:** At successor stages discard the small node images and at positive limits intersect the earlier stages.
**Formalization:** The construction uses the common internal descending iteration. -/
noncomputable def analyticTreeStage (f a : V) : V :=
  descendingIterate (finiteSequences omega) (finiteSequences omega) (analyticTreeDerivative f) a

private theorem analyticTreeStage_zero (f : V) : analyticTreeStage f empty = finiteSequences omega :=
  descendingIterate_zero _ _ _

private theorem analyticTreeStage_succ (f : V) {a : V} (ha : IsOrdinal a) :
    analyticTreeStage f (vsucc a) = analyticTreeDerivative f (analyticTreeStage f a) :=
  descendingIterate_succ _ _ _ ha

private theorem analyticTreeStage_limit (f : V) {a : V} (ha : IsLimitOrdinal a) (hne : a ≠ empty) :
    analyticTreeStage f a = familyInter (finiteSequences omega) (image (analyticTreeStage f) a) :=
  descendingIterate_limit _ _ _ ha hne

/-- **Source:** Jech, the transfinite stages in Theorem 11.18(iii), p. 151.
**Statement:** Every ordinal stage of image-sensitive pruning is a sequential tree.
**Proof:** The derivative preserves prefix closure and intersections of earlier trees preserve it at a limit.
**Formalization:** Only finite natural graphs are admitted as nodes. -/
theorem analyticTreeStage_isTree (f : V) {a : V} (ha : IsOrdinal a) :
    IsSequentialTree (analyticTreeStage f a) := by
  apply transfinite_induction (fun a => IsSequentialTree (analyticTreeStage f a)) _ _ _ a ha
  · rw [analyticTreeStage_zero]
    exact ⟨Subset.refl _, fun h _ _ => h⟩
  · intro b hb ih
    rw [analyticTreeStage_succ f hb]
    exact analyticTreeDerivative_isTree ih
  · intro b hb hne ih
    rw [analyticTreeStage_limit f hb hne]
    refine ⟨familyInter_subset _ _, ?_⟩
    intro s t hs ht hst
    refine mem_familyInter.mpr ⟨hs, ?_⟩
    intro C hC
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hC
    exact (ih c hc).downward hs ((mem_familyInter.mp ht).2 _ hC) hst

/-- **Source:** Jech, the countable fixed stage in Theorem 11.18(iii), pp. 151–152.
**Statement:** The image-sensitive derivative stabilizes at a countable ordinal.
**Proof:** At every strict stage at least one node is removed; distinct steps have distinct removed nodes in the countable node carrier.
**Formalization:** The stabilization bound is membership in Hartogs of omega. -/
theorem analyticTreeStage_stabilizes (f : V) :
    ∃ a, a ∈ˢ hartogs (omega : V) ∧ analyticTreeStage f a = analyticTreeStage f (vsucc a) :=
  descendingIterate_countable_stabilizes (Subset.refl _) (analyticTreeDerivative_contracting f)
    (Or.inr finiteSequences_omega_countable)

private theorem analyticPath_removed_at (f : V) {b : V} (hb : IsOrdinal b) :
    ∀ g, g ∈ˢ (baireSpace : V) → ¬ g ∈ˢ treePaths (analyticTreeStage f b) →
      ∃ a, a ∈ˢ b ∧ g ∈ˢ treePaths (analyticTreeStage f a) ∧
        ¬ g ∈ˢ treePaths (analyticTreeStage f (vsucc a)) := by
  classical
  apply transfinite_induction (fun b =>
    ∀ g, g ∈ˢ (baireSpace : V) → ¬ g ∈ˢ treePaths (analyticTreeStage f b) →
      ∃ a, a ∈ˢ b ∧ g ∈ˢ treePaths (analyticTreeStage f a) ∧
        ¬ g ∈ˢ treePaths (analyticTreeStage f (vsucc a))) _ _ _ b hb
  · intro g hg hnot
    rw [analyticTreeStage_zero] at hnot
    exact (hnot (mem_treePaths.mpr ⟨hg, fun _ => bairePrefix_mem hg⟩)).elim
  · intro c _ ih g hg hnot
    by_cases hgc : g ∈ˢ treePaths (analyticTreeStage f c)
    · exact ⟨c, self_mem_vsucc c, hgc, hnot⟩
    · obtain ⟨a, ha, hga, hna⟩ := ih g hg hgc
      exact ⟨a, mem_vsucc.mpr (Or.inl ha), hga, hna⟩
  · intro c hc hne ih g hg hnot
    have hex : ∃ d, d ∈ˢ c ∧ ¬ g ∈ˢ treePaths (analyticTreeStage f d) := by
      apply Classical.byContradiction
      intro hnone
      apply hnot
      rw [analyticTreeStage_limit f hc hne, treePaths_intersection]
      refine mem_familyInter.mpr ⟨hg, ?_⟩
      intro C hC
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hC
      exact Classical.byContradiction (fun h => hnone ⟨d, hd, h⟩)
    obtain ⟨d, hd, hnd⟩ := hex
    obtain ⟨a, ha, hga, hna⟩ := ih d hd g hg hnd
    exact ⟨a, hc.1.transitive _ _ hd ha, hga, hna⟩

private noncomputable def discardedAnalyticImages (f a : V) : V :=
  image (fun p => analyticNodeImage f (analyticTreeStage f (pairFirst p)) (pairSecond p))
    (sep (prod a (finiteSequences omega)) (fun p =>
      pairSecond p ∈ˢ analyticTreeStage f (pairFirst p) ∧
      ¬ pairSecond p ∈ˢ analyticTreeDerivative f (analyticTreeStage f (pairFirst p))))

private theorem discardedAnalyticImages_countable (hCC : CountableChoice V) (f : V) {a : V}
    (ha : AtMostCountable a) : AtMostCountable (sUnion (discardedAnalyticImages f a)) := by
  apply countableChoice_union hCC
    (atMostCountable_image
      (atMostCountable_subset (atMostCountable_prod ha (Or.inr finiteSequences_omega_countable)) sep_subset) _)
  intro A hA
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hA
  have hs := (mem_sep.mp hp).2
  apply Classical.byContradiction
  intro hn
  exact hs.2 (mem_sep.mpr ⟨hs.1, uncountable_iff_not_atMostCountable.mpr hn⟩)

private theorem analyticPath_value_in_discarded {f a g : V} (ha : IsOrdinal a) (hg : g ∈ˢ (baireSpace : V))
    (hn : ¬ g ∈ˢ treePaths (analyticTreeStage f a)) :
    value f g ∈ˢ sUnion (discardedAnalyticImages f a) := by
  obtain ⟨b, hb, hgb, hnb⟩ := analyticPath_removed_at f ha g hg hn
  have hex : ∃ n, n ∈ˢ (omega : V) ∧
      ¬ bairePrefix g n ∈ˢ analyticTreeDerivative f (analyticTreeStage f b) := by
    apply Classical.byContradiction
    intro hn'
    apply hnb
    rw [analyticTreeStage_succ f (ha.mem hb)]
    exact mem_treePaths.mpr ⟨hg, fun n hn => Classical.byContradiction (fun h => hn' ⟨n, hn, h⟩)⟩
  obtain ⟨n, hn, hbad⟩ := hex
  let s := bairePrefix g n
  have hs : s ∈ˢ analyticTreeStage f b := (mem_treePaths.mp hgb).2 n hn
  have hs' : s ∈ˢ finiteSequences (omega : V) := bairePrefix_mem hg hn
  have hp : kpair b s ∈ˢ sep (prod a (finiteSequences omega)) (fun p =>
      pairSecond p ∈ˢ analyticTreeStage f (pairFirst p) ∧
      ¬ pairSecond p ∈ˢ analyticTreeDerivative f (analyticTreeStage f (pairFirst p))) := by
    refine mem_sep.mpr ⟨kpair_mem_prod.mpr ⟨hb, hs'⟩, ?_⟩
    rw [pairFirst_kpair, pairSecond_kpair]
    exact ⟨hs, hbad⟩
  refine mem_sUnion.mpr ⟨analyticNodeImage f (analyticTreeStage f b) s, ?_, ?_⟩
  · exact mem_image.mpr ⟨kpair b s, hp, by rw [pairFirst_kpair, pairSecond_kpair]⟩
  · exact mem_image.mpr ⟨g, mem_inter.mpr ⟨hgb,
      mem_baireCylinder.mpr ⟨hg, restrict_subset g n⟩⟩, rfl⟩

/-- **Source:** Jech, survival of the fixed tree in Theorem 11.18(iii), pp. 151–152.
**Statement:** A Baire map with uncountable range has a nonempty stable tree whose every node has uncountable image.
**Proof:** At a countable stabilization stage the discarded node images form a countable union of countable sets.
If the tree had no paths left, that union would contain the entire range.
**Formalization:** Countable Choice is used for the countable union of removed image pieces. -/
theorem analyticTree_exists_survivor (hCC : CountableChoice V) {f X : V}
    (hf : IsFunctionFrom f baireSpace X) (hunc : UncountableSet (ran f)) :
    ∃ T, IsSequentialTree T ∧ (∃ g, g ∈ˢ treePaths T) ∧
      ∀ s, s ∈ˢ T → UncountableSet (analyticNodeImage f T s) := by
  obtain ⟨a, ha, hfix⟩ := analyticTreeStage_stabilizes f
  have ha' := mem_hartogs_iff.mp ha
  refine ⟨analyticTreeStage f a, analyticTreeStage_isTree f ha'.1, ?_, ?_⟩
  · apply Classical.byContradiction
    intro hnone
    apply (uncountable_iff_not_atMostCountable.mp hunc)
    apply atMostCountable_subset (discardedAnalyticImages_countable hCC f
      (atMostCountable_iff_cardinalLE_omega.mpr ha'.2))
    intro y hy
    obtain ⟨g, hg⟩ := mem_ran.mp hy
    have hgB : g ∈ˢ (baireSpace : V) := hf.2.1 ▸ mem_dom.mpr ⟨y, hg⟩
    rw [← value_eq_of_pair hf.1 hg]
    exact analyticPath_value_in_discarded ha'.1 hgB (fun h => hnone ⟨g, h⟩)
  · intro s hs
    have hs' : s ∈ˢ analyticTreeDerivative f (analyticTreeStage f a) := by
      rw [← analyticTreeStage_succ f ha'.1, ← hfix]
      exact hs
    exact (mem_sep.mp hs').2

end Jech.Chapter11
