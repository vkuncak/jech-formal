import Jech.Chapter11.AnalyticBinarySplit
import Jech.Chapter04.CantorSpace

/-!
# A binary family of paths through the surviving tree

Fix two splitting extensions at every node. Along a binary sequence,
successively follow the chosen extensions. The resulting finite graphs
are nested and have unbounded lengths. Their prefixes form a tree
without maximal nodes, and its branch contains every selected finite
graph. The branch depends continuously on the binary sequence because
each finite selection is determined by a finite initial segment.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def childByBit (g s b : V) : V := by
  classical
  exact if b = empty then pairFirst (value g s) else pairSecond (value g s)

private noncomputable def stateStep (g b z : V) : V :=
  kpair (vsucc (pairFirst z)) (childByBit g (pairSecond z) (value b (pairFirst z)))

private noncomputable def branchState (g s b n : V) : V :=
  value (omegaIteration (stateStep g b) (kpair empty s)) n

private theorem branchState_index (g s b : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    pairFirst (branchState g s b n) = n := by
  apply natural_induction (fun n => pairFirst (branchState g s b n) = n) _ _ hn
  · rw [branchState, omegaIteration_zero, pairFirst_kpair]
  · intro m hm ih
    have he : branchState g s b (vsucc m) = stateStep g b (branchState g s b m) :=
      omegaIteration_succ _ _ hm
    rw [he, stateStep, pairFirst_kpair, ih]

/-- **Source:** Jech, the binary family in Theorem 11.18(iii), p. 152.
**Definition:** Follow the first (n) bits through the selected pairs of extensions, starting at the root node.
**Rationale:** The successive nodes carry longer finite information about a path in the original tree.
**Formalization:** The recursion state records its internal finite ordinal index and current node. -/
noncomputable def analyticBinaryStage (g s b n : V) : V := pairSecond (branchState g s b n)

private theorem stage_zero (g s b : V) : analyticBinaryStage g s b empty = s := by
  rw [analyticBinaryStage, branchState, omegaIteration_zero, pairSecond_kpair]

private theorem stage_succ (g s b : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    analyticBinaryStage g s b (vsucc n) = childByBit g (analyticBinaryStage g s b n) (value b n) := by
  have he : branchState g s b (vsucc n) = stateStep g b (branchState g s b n) :=
    omegaIteration_succ _ _ hn
  rw [analyticBinaryStage, he, stateStep, pairSecond_kpair, branchState_index g s b hn]
  rfl

/-- **Source:** Jech, the split pairs for Theorem 11.18(iii), p. 152.
**Definition:** A split graph assigns to every retained node two proper extensions with disjoint node images.
**Rationale:** Reading one of the two entries lets each binary bit specify the next node.
**Formalization:** The graph has the finite-sequence carrier as domain and a product of that carrier as codomain. -/
def IsAnalyticSplitGraph (f T g : V) : Prop :=
  IsFunctionFrom g (finiteSequences omega) (prod (finiteSequences omega) (finiteSequences omega)) ∧
    ∀ s, s ∈ˢ T →
      let t := pairFirst (value g s)
      let u := pairSecond (value g s)
      t ∈ˢ T ∧ u ∈ˢ T ∧ s ⊆ˢ t ∧ s ⊆ˢ u ∧ s ≠ t ∧ s ≠ u ∧
        DisjointSets (analyticNodeImage f T t) (analyticNodeImage f T u)

/-- **Source:** Jech, the split choices for Theorem 11.18(iii), p. 152.
**Statement:** On a tree with uncountable node images, a split graph exists for the continuous Baire map.
**Proof:** Each retained node has two disjoint-image extensions. Select their ordered pair on the countable node carrier.
**Formalization:** Countable Choice constructs the actual selection graph. -/
theorem exists_analyticSplitGraph (hCC : CountableChoice V) {f T TY X : V}
    (hT : IsSequentialTree T) (hH : IsHausdorffSpace TY X)
    (hf : IsContinuousFrom f baireSpace baireTopology X TY)
    (hlarge : ∀ s, s ∈ˢ T → UncountableSet (analyticNodeImage f T s)) :
    ∃ g, IsAnalyticSplitGraph f T g := by
  let R := fun s p =>
    s ∈ˢ T → pairFirst p ∈ˢ T ∧ pairSecond p ∈ˢ T ∧ s ⊆ˢ pairFirst p ∧ s ⊆ˢ pairSecond p ∧
      s ≠ pairFirst p ∧ s ≠ pairSecond p ∧
      DisjointSets (analyticNodeImage f T (pairFirst p)) (analyticNodeImage f T (pairSecond p))
  have hex : ∀ s, s ∈ˢ finiteSequences (omega : V) →
      ∃ p, p ∈ˢ prod (finiteSequences omega) (finiteSequences omega) ∧ R s p := by
    classical
    intro s _
    by_cases hs : s ∈ˢ T
    · obtain ⟨t, u, ht, hu, hst, hsu, hnt, hnu, hd⟩ :=
        analyticNode_exists_disjoint_extensions hT hH hf hs (hlarge s hs)
      refine ⟨kpair t u, kpair_mem_prod.mpr ⟨hT.subsets _ ht, hT.subsets _ hu⟩, ?_⟩
      intro _
      simpa only [pairFirst_kpair, pairSecond_kpair] using And.intro ht (And.intro hu
        (And.intro hst (And.intro hsu (And.intro hnt (And.intro hnu hd)))))
    · exact ⟨kpair empty empty,
        kpair_mem_prod.mpr ⟨empty_mem_finiteSequences_omega, empty_mem_finiteSequences_omega⟩,
        fun h => (hs h).elim⟩
  obtain ⟨g, hg, hsel⟩ := countableChoice_select_countable hCC finiteSequences_omega_countable _ R hex
  exact ⟨g, hg, fun s hs => hsel s (hT.subsets s hs) hs⟩

private theorem child_spec {f T g s b : V} (hg : IsAnalyticSplitGraph f T g) (hs : s ∈ˢ T) :
    childByBit g s b ∈ˢ T ∧ s ⊆ˢ childByBit g s b ∧ s ≠ childByBit g s b := by
  classical
  have h := hg.2 s hs
  by_cases hb : b = empty
  · rw [childByBit, ite_eq_left hb]
    exact ⟨h.1, h.2.2.1, h.2.2.2.2.1⟩
  · rw [childByBit, ite_eq_right hb]
    exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩

private theorem stage_mem {f T g s b n : V} (hg : IsAnalyticSplitGraph f T g) (hs : s ∈ˢ T)
    (hn : n ∈ˢ (omega : V)) : analyticBinaryStage g s b n ∈ˢ T := by
  apply natural_induction (fun n => analyticBinaryStage g s b n ∈ˢ T) _ _ hn
  · rwa [stage_zero]
  · intro n hn ih
    rw [stage_succ g s b hn]
    exact (child_spec (b := value b n) hg ih).1

private theorem stage_mono {f T g s b : V} (hg : IsAnalyticSplitGraph f T g) (hs : s ∈ˢ T)
    {n : V} (hn : n ∈ˢ (omega : V)) :
    ∀ m, m ∈ˢ (omega : V) → m ⊆ˢ n → analyticBinaryStage g s b m ⊆ˢ analyticBinaryStage g s b n := by
  apply natural_induction
    (fun n => ∀ m, m ∈ˢ (omega : V) → m ⊆ˢ n → analyticBinaryStage g s b m ⊆ˢ analyticBinaryStage g s b n)
    _ _ hn
  · intro m _ h
    rw [Subset.antisymm h (empty_subset m)]
    exact Subset.refl _
  · intro n hn ih m hm h
    by_cases he : m = vsucc n
    · rw [he]
      exact Subset.refl _
    · have hlt := (ordinal_natural hm).mem_of_subset_of_ne (ordinal_natural hn).succ h he
      have hsub : m ⊆ˢ n := by
        rcases mem_vsucc.mp hlt with h' | h'
        · exact (ordinal_natural hn).subset_of_mem h'
        · exact h' ▸ Subset.refl n
      refine Subset.trans (ih m hm hsub) ?_
      rw [stage_succ g s b hn]
      exact (child_spec (b := value b n) hg (stage_mem hg hs hn)).2.1

private theorem stage_domain_nat {f T g s b n : V} (hT : IsSequentialTree T)
    (hg : IsAnalyticSplitGraph f T g) (hs : s ∈ˢ T) (hn : n ∈ˢ (omega : V)) :
    dom (analyticBinaryStage g s b n) ∈ˢ (omega : V) := by
  obtain ⟨m, hm, hmf⟩ := mem_finiteSequences.mp (hT.subsets _ (stage_mem hg hs hn))
  exact hmf.2.1.symm ▸ hm

private theorem stage_long {f T g s b n : V} (hT : IsSequentialTree T)
    (hg : IsAnalyticSplitGraph f T g) (hs : s ∈ˢ T) (hn : n ∈ˢ (omega : V)) :
    n ⊆ˢ dom (analyticBinaryStage g s b n) := by
  apply natural_induction (fun n => n ⊆ˢ dom (analyticBinaryStage g s b n)) _ _ hn
  · exact empty_subset _
  · intro n hn ih
    have hdom : dom (analyticBinaryStage g s b n) ⊆ˢ dom (analyticBinaryStage g s b (vsucc n)) := by
      rw [stage_succ g s b hn]
      exact dom_mono (child_spec (b := value b n) hg (stage_mem hg hs hn)).2.1
    have hne : dom (analyticBinaryStage g s b n) ≠ dom (analyticBinaryStage g s b (vsucc n)) := by
      intro he
      have ht := (mem_finiteSequences.mp (hT.subsets _ (stage_mem (b := b) hg hs hn)))
      have hu := (mem_finiteSequences.mp (hT.subsets _ (stage_mem (b := b) hg hs (vsucc_mem_omega hn))))
      obtain ⟨_, _, ht'⟩ := ht
      obtain ⟨_, _, hu'⟩ := hu
      have hsub := stage_mono (b := b) hg hs (vsucc_mem_omega hn) n hn
        (fun i hi => mem_vsucc.mpr (Or.inl hi))
      have hEq := function_ext ht'.1 hu'.1 he ((function_subset_iff ht'.1 hu'.1).mp hsub).2
      rw [stage_succ g s b hn] at hEq
      exact (child_spec (b := value b n) hg (stage_mem hg hs hn)).2.2 hEq
    have hold := ordinal_natural (stage_domain_nat (b := b) hT hg hs hn)
    have hnew := ordinal_natural (stage_domain_nat (b := b) hT hg hs (vsucc_mem_omega hn))
    have hlt := hold.mem_of_subset_of_ne hnew hdom hne
    apply hnew.succ_subset_iff.mpr
    rcases ((ordinal_natural hn).subset_iff hold).mp ih with he | hlt'
    · exact (congrArg (fun i => i ∈ˢ dom (analyticBinaryStage g s b (vsucc n))) he.symm).mp hlt
    · exact hnew.transitive _ _ hlt hlt'

private noncomputable def chosenPathTree (T g s b : V) : V :=
  sep T (fun t => ∃ n, n ∈ˢ (omega : V) ∧ t ⊆ˢ analyticBinaryStage g s b n)

private theorem chosenPathTree_isTree {T g s b : V} (hT : IsSequentialTree T) :
    IsSequentialTree (chosenPathTree T g s b) := by
  refine ⟨Subset.trans sep_subset hT.subsets, ?_⟩
  intro u t hu ht hut
  obtain ⟨ht', n, hn, htn⟩ := mem_sep.mp ht
  exact mem_sep.mpr ⟨hT.downward hu ht' hut, n, hn, Subset.trans hut htn⟩

private theorem chosenPathTree_noMaximal {f T g s b : V}
    (hg : IsAnalyticSplitGraph f T g) (hs : s ∈ˢ T) : HasNoMaximalNodes (chosenPathTree T g s b) := by
  intro t ht
  obtain ⟨_, n, hn, htn⟩ := mem_sep.mp ht
  have hsN := stage_mem (b := b) hg hs hn
  have hnext : analyticBinaryStage g s b n ⊆ˢ analyticBinaryStage g s b (vsucc n) ∧
      analyticBinaryStage g s b n ≠ analyticBinaryStage g s b (vsucc n) := by
    rw [stage_succ g s b hn]
    exact (child_spec (b := value b n) hg hsN).2
  refine ⟨_, mem_sep.mpr ⟨stage_mem (b := b) hg hs (vsucc_mem_omega hn), vsucc n,
      vsucc_mem_omega hn, Subset.refl _⟩, Subset.trans htn hnext.1, ?_⟩
  intro he
  apply hnext.2
  exact Subset.antisymm hnext.1 (he ▸ htn)

/-- **Source:** Jech, paths through the binary construction in Theorem 11.18(iii), p. 152.
**Definition:** Take the canonical path in the prefix tree generated by the selected stages of a binary branch.
**Rationale:** An infinite binary input determines one path in the retained tree.
**Formalization:** The prefix tree and its least-successor path are actual sets. -/
noncomputable def analyticBinaryPath (T g s b : V) : V := treeBranch (chosenPathTree T g s b) s

private theorem binaryPath_spec {f T g s b : V} (hT : IsSequentialTree T)
    (hg : IsAnalyticSplitGraph f T g) (hs : s ∈ˢ T) :
    analyticBinaryPath T g s b ∈ˢ treePaths (chosenPathTree T g s b) :=
  (treeBranch_spec (chosenPathTree_isTree hT) (chosenPathTree_noMaximal hg hs)
    (mem_sep.mpr ⟨hs, empty, empty_mem_omega, (stage_zero g s b).symm ▸ Subset.refl s⟩)).1

/-- **Source:** Jech, paths through the surviving tree in Theorem 11.18(iii), p. 152.
**Statement:** The path associated with a binary input belongs to the original tree's path space.
**Proof:** The canonical path uses only prefixes in the original tree.
**Formalization:** The inclusion holds for the actual two path sets. -/
theorem analyticBinaryPath_mem {f T g s b : V} (hT : IsSequentialTree T)
    (hg : IsAnalyticSplitGraph f T g) (hs : s ∈ˢ T) :
    analyticBinaryPath T g s b ∈ˢ treePaths T :=
  treePaths_mono sep_subset _ (binaryPath_spec hT hg hs)

/-- **Source:** Jech, the selected nodes along each branch in Theorem 11.18(iii), p. 152.
**Statement:** The path associated with a binary input extends every selected stage.
**Proof:** The prefix of the path of the selected length lies below some stage. Compare it and the selected stage in one common later stage; equal finite domains identify them.
**Formalization:** The comparison uses inclusion of finite graphs and uniqueness of restriction. -/
theorem analyticBinaryPath_extends {f T g s b n : V} (hT : IsSequentialTree T)
    (hg : IsAnalyticSplitGraph f T g) (hs : s ∈ˢ T) (hn : n ∈ˢ (omega : V)) :
    analyticBinaryStage g s b n ⊆ˢ analyticBinaryPath T g s b := by
  let a := analyticBinaryPath T g s b
  let t := analyticBinaryStage g s b n
  have ht := hT.subsets t (stage_mem hg hs hn)
  have hk : dom t ∈ˢ (omega : V) := stage_domain_nat hT hg hs hn
  have ha := mem_treePaths.mp (binaryPath_spec (b := b) hT hg hs)
  have hap := bairePrefix_mem ha.1 hk
  obtain ⟨_, m, hm, hmp⟩ := mem_sep.mp (ha.2 (dom t) hk)
  have hdom := (bairePrefix_function ha.1 hk).2.1
  have he : bairePrefix a (dom t) = t := by
    rcases (ordinal_natural hn).subset_total (ordinal_natural hm) with hnm | hmn
    · have hu := hT.subsets _ (stage_mem (b := b) hg hs hm)
      have ht' := finiteSequence_eq_restrict ht hu (stage_mono hg hs hm n hn hnm)
      have ha' := finiteSequence_eq_restrict hap hu hmp
      rw [hdom] at ha'
      exact ha'.symm.trans ht'
    · have ha' := finiteSequence_eq_restrict hap ht (Subset.trans hmp (stage_mono hg hs hn m hm hmn))
      rw [hdom] at ha'
      exact ha'.symm.trans (finiteSequence_eq_restrict ht ht (Subset.refl _))
  change t ⊆ˢ a
  rw [← he]
  exact restrict_subset _ _

private theorem stage_eq_of_bits (g s b c : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    (∀ i, i ∈ˢ n → value b i = value c i) → analyticBinaryStage g s b n = analyticBinaryStage g s c n := by
  apply natural_induction (fun n => (∀ i, i ∈ˢ n → value b i = value c i) →
    analyticBinaryStage g s b n = analyticBinaryStage g s c n) _ _ hn
  · intro _
    rw [stage_zero, stage_zero]
  · intro n hn ih h
    rw [stage_succ g s b hn, stage_succ g s c hn,
      ih (fun i hi => h i (mem_vsucc.mpr (Or.inl hi))), h n (self_mem_vsucc n)]

/-- **Source:** Jech, the binary family of paths in Theorem 11.18(iii), p. 152.
**Definition:** Map an internal binary sequence to its prescribed path in the surviving tree.
**Rationale:** This graph will parameterize the compact image in the target.
**Formalization:** The domain is the actual Cantor space. -/
noncomputable def analyticBinaryMap (T g s : V) : V :=
  graph cantorSpace (analyticBinaryPath T g s)

/-- **Source:** Jech, the binary family of paths in Theorem 11.18(iii), p. 152.
**Statement:** At a Cantor point the binary map returns the associated path.
**Proof:** Evaluate its defining graph on its actual domain.
**Formalization:** The result is a Baire path given by the split branch construction. -/
theorem analyticBinaryMap_value {T g s b : V} (hb : b ∈ˢ (cantorSpace : V)) :
    value (analyticBinaryMap T g s) b = analyticBinaryPath T g s b :=
  value_graph_on _ _ hb

private theorem stage_eq_of_shared_prefix {g s b c n : V} (hb : b ∈ˢ (cantorSpace : V))
    (hc : c ∈ˢ cantorSpace) (hn : n ∈ˢ (omega : V)) (hbc : bairePrefix b n ⊆ˢ c) :
    analyticBinaryStage g s b n = analyticBinaryStage g s c n := by
  apply stage_eq_of_bits g s b c hn
  intro i hi
  have hp := cantorPrefix_function hb hn
  have h := ((function_subset_iff hp.1 (mem_cantorSpace.mp hc).1).mp hbc).2 i (hp.2.1.symm ▸ hi)
  rwa [bairePrefix_value (cantor_subset_baire b hb) hn hi] at h

/-- **Source:** Jech, compactness of the binary family in Theorem 11.18(iii), p. 152.
**Statement:** The Cantor-to-Baire binary map through the split tree is continuous.
**Proof:** Any required finite prefix of its output lies in a selected stage; this stage depends only on an input prefix.
**Formalization:** Every continuity neighborhood is an actual binary cylinder. -/
theorem analyticBinaryMap_continuous {f T g s : V} (hT : IsSequentialTree T)
    (hg : IsAnalyticSplitGraph f T g) (hs : s ∈ˢ T) :
    IsContinuousFrom (analyticBinaryMap T g s) cantorSpace cantorTopology baireSpace baireTopology := by
  let G := analyticBinaryMap T g s
  have hf : IsFunctionFrom G cantorSpace baireSpace :=
    graph_isFunctionFrom (fun b _ => (mem_treePaths.mp (analyticBinaryPath_mem (b := b) hT hg hs)).1)
  apply (continuous_iff_at cantor_isTopology).mpr
  refine ⟨hf, ?_⟩
  intro b hb
  refine ⟨hf, hb, ?_⟩
  intro U hU hbU
  have haU : analyticBinaryPath T g s b ∈ˢ U := by
    rwa [analyticBinaryMap_value hb] at hbU
  obtain ⟨n, hn, hU'⟩ := baire_open_prefix hU haU
  refine ⟨cantorCylinder (bairePrefix b n), cantorCylinder_open (cantorPrefix_mem hb hn),
    cantorPrefix_self_mem hb, ?_⟩
  intro c hc
  obtain ⟨hc', hbc⟩ := mem_cantorCylinder.mp hc
  apply (preimage_mem_iff hf).mpr
  refine ⟨hc', ?_⟩
  rw [analyticBinaryMap_value hc']
  apply hU'
  have hmem := (mem_treePaths.mp (analyticBinaryPath_mem (b := c) hT hg hs)).1
  refine mem_baireCylinder.mpr ⟨hmem, ?_⟩
  have hst : bairePrefix (analyticBinaryPath T g s b) n ⊆ˢ analyticBinaryStage g s b n := by
    let a := analyticBinaryPath T g s b
    let t := analyticBinaryStage g s b n
    have haB := (mem_treePaths.mp (analyticBinaryPath_mem (b := b) hT hg hs)).1
    have hti := hT.subsets t (stage_mem hg hs hn)
    have ht := (mem_finiteSequences.mp hti)
    obtain ⟨_, _, ht'⟩ := ht
    have hp := bairePrefix_function haB hn
    have hta : t ⊆ˢ a := analyticBinaryPath_extends hT hg hs hn
    have hl : n ⊆ˢ dom t := stage_long hT hg hs hn
    apply (function_subset_iff hp.1 ht'.1).mpr
    refine ⟨hp.2.1.symm ▸ hl, ?_⟩
    intro i hi
    have hin : i ∈ˢ n := hp.2.1 ▸ hi
    rw [bairePrefix_value haB hn hin]
    exact (((function_subset_iff ht'.1 (mem_baireSpace.mp haB).1).mp hta).2 i (hl i hin)).symm
  rw [stage_eq_of_shared_prefix hb hc' hn hbc] at hst
  exact Subset.trans hst (analyticBinaryPath_extends hT hg hs hn)

private theorem binary_bit_cases {b i : V} (hb : b ∈ˢ (cantorSpace : V)) (hi : i ∈ˢ (omega : V)) :
    value b i = empty ∨ value b i = vsucc empty := by
  rcases mem_vsucc.mp (function_value_mem (mem_cantorSpace.mp hb) hi) with h | h
  · rcases mem_vsucc.mp h with h' | h'
    · exact (not_mem_empty _ h').elim
    · exact Or.inl h'
  · exact Or.inr h

/-- **Source:** Jech, injectivity on the binary paths in Theorem 11.18(iii), p. 152.
**Statement:** Two distinct binary inputs have distinct images under the original Baire map after following the selected paths.
**Proof:** At the first differing bit the paths use a pair of extensions with disjoint node images.
**Formalization:** The first disagreement is the least internal natural coordinate. -/
theorem analyticBinaryPath_image_injective {f T g s b c : V} (hT : IsSequentialTree T)
    (hg : IsAnalyticSplitGraph f T g) (hs : s ∈ˢ T)
    (hb : b ∈ˢ (cantorSpace : V)) (hc : c ∈ˢ cantorSpace)
    (he : value f (analyticBinaryPath T g s b) = value f (analyticBinaryPath T g s c)) : b = c := by
  classical
  apply Classical.byContradiction
  intro hne
  have hb' := mem_cantorSpace.mp hb
  have hc' := mem_cantorSpace.mp hc
  have hd : ∃ n, n ∈ˢ (omega : V) ∧ value b n ≠ value c n := by
    apply Classical.byContradiction
    intro hnone
    apply hne
    apply function_ext hb'.1 hc'.1 (hb'.2.1.trans hc'.2.1.symm)
    intro j hj
    exact Classical.byContradiction (fun h => hnone ⟨j, hb'.2.1 ▸ hj, h⟩)
  let n := ordinalLeast omega (fun n => value b n ≠ value c n)
  have h := ordinalLeast_spec ordinal_omega (fun n => value b n ≠ value c n) hd
  have hn : n ∈ˢ (omega : V) := h.1
  have hneBits : value b n ≠ value c n := h.2.1
  have hsame (j : V) (hj : j ∈ˢ n) : value b j = value c j := by
    apply Classical.byContradiction
    intro hdj
    rcases h.2.2 j (ordinal_omega.transitive _ _ hn hj) hdj with heq | hlt
    · have heq' : j = n := heq
      rw [heq'] at hj
      exact (ordinal_natural hn).not_mem_self hj
    · exact (ordinal_natural hn).not_mem_self ((ordinal_natural hn).transitive _ _ hj hlt)
  have hEq := stage_eq_of_bits g s b c hn hsame
  let t := analyticBinaryStage g s b n
  have hsplit := (hg.2 t (stage_mem hg hs hn)).2.2.2.2.2.2
  have hpathB := analyticBinaryPath_mem (b := b) hT hg hs
  have hpathC := analyticBinaryPath_mem (b := c) hT hg hs
  have hbChild := analyticBinaryPath_extends (b := b) hT hg hs (vsucc_mem_omega hn)
  have hcChild := analyticBinaryPath_extends (b := c) hT hg hs (vsucc_mem_omega hn)
  rw [stage_succ g s b hn] at hbChild
  rw [stage_succ g s c hn, ← hEq] at hcChild
  have hinB : value f (analyticBinaryPath T g s b) ∈ˢ
      analyticNodeImage f T (childByBit g t (value b n)) :=
    mem_image.mpr ⟨_, mem_inter.mpr ⟨hpathB, mem_baireCylinder.mpr ⟨(mem_treePaths.mp hpathB).1, hbChild⟩⟩, rfl⟩
  have hinC : value f (analyticBinaryPath T g s c) ∈ˢ
      analyticNodeImage f T (childByBit g t (value c n)) :=
    mem_image.mpr ⟨_, mem_inter.mpr ⟨hpathC, mem_baireCylinder.mpr ⟨(mem_treePaths.mp hpathC).1, hcChild⟩⟩, rfl⟩
  rcases binary_bit_cases hb hn with hb0 | hb1 <;> rcases binary_bit_cases hc hn with hc0 | hc1
  · exact hneBits (hb0.trans hc0.symm)
  · rw [childByBit, ite_eq_left hb0] at hinB
    rw [childByBit, ite_eq_right (fun h => vsucc_ne_empty _ (hc1.symm.trans h))] at hinC
    exact hsplit _ hinB (he.symm ▸ hinC)
  · rw [childByBit, ite_eq_right (fun h => vsucc_ne_empty _ (hb1.symm.trans h))] at hinB
    rw [childByBit, ite_eq_left hc0] at hinC
    exact hsplit _ hinC (he ▸ hinB)
  · exact hneBits (hb1.trans hc1.symm)

end Jech.Chapter11
