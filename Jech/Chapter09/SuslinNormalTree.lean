import Jech.Chapter09.SuslinSampleLevels
import Jech.Chapter09.OrdinalSequenceTrees
import Jech.Chapter09.NormalTreeBranches

/-!
# Lemma 9.13 — Normalization of Suslin trees

**Lemma 9.13.** If a Suslin tree exists, a normal Suslin tree exists.

Use the retained nodes and sampled levels constructed above. A node at
stage $\alpha$ records the ancestors on all sampled levels before
$\alpha$ of some retained node at the current bound. A node is an actual
ordinal sequence, and the new tree order is proper graph inclusion.

<details class="proof" markdown="1">
<summary>Proof of Lemma 9.13</summary>

Earlier prefix lengths are obtained by reading the same history from an
ancestor at the corresponding earlier bound. Each length occurs. The
empty sequence is the root, and a sequence on a limit domain is determined
by its shorter prefixes. Every sequence extends to every higher stage
by first extending its supporting original node to the new bound.

At the sampled level for stage $\alpha$, a supporting node has infinitely
many extensions. Extend each of them to the next bound. Their codes all
extend the present code and have distinct last coordinates, so there are
infinitely many immediate successors.

Select a supporting original node for every member of an antichain of
codes. Comparable supports have comparable codes, and equal supports
have equal codes. The selected supports therefore form an antichain of
the same size in the original tree. The new tree has countable antichains,
and the branch-antichain argument for normal trees then bounds its
branches as well.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def sampledBase (f a : V) : V := suslinHistoryBound (restrict f a)

private noncomputable def sampledHistory (r : V → V → Prop) (T f a x : V) : V :=
  graph a (fun i => treeAncestor r T x (value f i))

/-- **Source:** Jech, Chapter 9, limit history normalization in Lemma 9.13, p.115.
**Definition:** The normalized tree consists of the earlier sampled
histories of retained nodes at the corresponding original bounds.
**Rationale:** Several original nodes may support the same history, but
each history occurs once as an actual function graph.
**Formalization:** The carrier is separated within the space of bounded
ordinal-length sequences. -/
noncomputable def suslinNormalizedCarrier (r : V → V → Prop) (T f : V) : V :=
  sep (sequenceSpace (suslinPrunedTree r T) (hartogs omega)) (fun s =>
    ∃ x, x ∈ˢ suslinPrunedTree r T ∧ nodeHeight r T x = sampledBase f (dom s) ∧
      s = sampledHistory r T f (dom s) x)

private theorem sampledBase_lt {f a b : V}
    (hf : IsFunctionFrom f (hartogs omega) (hartogs omega))
    (hb : b ∈ˢ hartogs omega) (hab : a ∈ˢ b)
    (hstep : sampledBase f a ∈ˢ value f a)
    (hbase : sampledBase f b ∈ˢ hartogs omega) :
    sampledBase f a ∈ˢ sampledBase f b :=
  ((hartogs_ordinal omega).mem hbase).transitive _ _
    (suslin_sample_below_bound hf hb hab) hstep

private theorem sampledHistory_value {r : V → V → Prop} {T f a x i : V}
    (hi : i ∈ˢ a) : value (sampledHistory r T f a x) i = treeAncestor r T x (value f i) :=
  value_graph_on _ _ hi

private theorem sampledHistory_mem {r : V → V → Prop} {T f a x : V}
    (hT : IsTreeOn r T) (hU : IsDownwardClosedOn r T (suslinPrunedTree r T))
    (hf : IsFunctionFrom f (hartogs omega) (hartogs omega))
    (ha : a ∈ˢ hartogs omega) (hx : x ∈ˢ suslinPrunedTree r T)
    (hxa : nodeHeight r T x = sampledBase f a) :
    sampledHistory r T f a x ∈ˢ suslinNormalizedCarrier r T f := by
  have hdom : dom (sampledHistory r T f a x) = a := dom_graph _ _
  refine mem_sep.mpr ⟨mem_sequenceSpace.mpr ⟨a, ha, ?_⟩, x, hx, ?_, ?_⟩
  · refine graph_isFunctionFrom ?_
    intro i hi
    have hlt : value f i ∈ˢ nodeHeight r T x := hxa.symm ▸ suslin_sample_below_bound hf ha hi
    have hp := treeAncestor_below hT (hU.1 _ hx) hlt
    exact hU.2 x hx _ (mem_initialSegment.mp hp).1 (mem_initialSegment.mp hp).2
  · rwa [hdom]
  · rw [hdom]

private theorem sampledHistory_restrict {r : V → V → Prop} {T f a b x y : V}
    (hT : IsTreeOn r T) (hf : IsFunctionFrom f (hartogs omega) (hartogs omega))
    (ha : a ∈ˢ hartogs omega) (hab : a ⊆ˢ b)
    (hx : x ∈ˢ T) (hy : y ∈ˢ T) (hxy : x = y ∨ r x y)
    (hxa : nodeHeight r T x = sampledBase f a) :
    restrict (sampledHistory r T f b y) a = sampledHistory r T f a x := by
  have hdom : dom (sampledHistory r T f b y) = b := dom_graph _ _
  have hsn := graph_isFunction b (fun i => treeAncestor r T y (value f i))
  apply function_ext (restrict_isFunction hsn a) (graph_isFunction _ _)
    ((dom_restrict_eq_of_subset (hdom.symm ▸ hab)).trans (dom_graph _ _).symm)
  intro i hi
  have hia : i ∈ˢ a := (dom_restrict_eq_of_subset (hdom.symm ▸ hab)) ▸ hi
  have hib := hab _ hia
  rw [value_restrict hsn (hdom.symm ▸ hib) hia,
    value_graph_on b _ hib, value_graph_on a _ hia]
  have hlt : value f i ∈ˢ nodeHeight r T x := hxa.symm ▸ suslin_sample_below_bound hf ha hia
  exact (treeAncestor_coherence hT hx hy hxy
    ((hartogs_ordinal omega).mem (function_value_mem hf ((hartogs_ordinal omega).transitive _ _ ha hia)))
    ((nodeHeight_ordinal hT hx).subset_of_mem hlt)).symm

private theorem sampledTree_structure {r : V → V → Prop} {T f : V}
    (hT : IsTreeOn r T) (hU : IsDownwardClosedOn r T (suslinPrunedTree r T))
    (hf : IsFunctionFrom f (hartogs omega) (hartogs omega))
    (hbase : ∀ a, a ∈ˢ hartogs omega → sampledBase f a ∈ˢ hartogs omega)
    (hstep : ∀ a, a ∈ˢ hartogs omega → sampledBase f a ∈ˢ value f a) :
    IsOrdinalSequenceTree (suslinNormalizedCarrier r T f) (hartogs omega) (suslinPrunedTree r T) := by
  have hk := hartogs_ordinal (omega : V)
  have hfun : ∀ s, s ∈ˢ suslinNormalizedCarrier r T f →
      dom s ∈ˢ hartogs omega ∧ IsFunctionFrom s (dom s) (suslinPrunedTree r T) := by
    intro s hs
    obtain ⟨a, ha, hsa⟩ := mem_sequenceSpace.mp (mem_sep.mp hs).1
    exact ⟨hsa.2.1.symm ▸ ha, hsa.2.1.symm ▸ hsa⟩
  refine ⟨hk, hfun, ?_⟩
  intro s hs a ha
  let b := dom s
  have hb : b ∈ˢ hartogs omega := (hfun s hs).1
  have ha' := hk.transitive _ _ hb ha
  obtain ⟨x, hx, hxb, hse⟩ := (mem_sep.mp hs).2
  have hlt : sampledBase f a ∈ˢ nodeHeight r T x :=
    hxb.symm ▸ sampledBase_lt hf hb ha (hstep a ha') (hbase b hb)
  let y := treeAncestor r T x (sampledBase f a)
  have hyP := treeAncestor_below hT (hU.1 _ hx) hlt
  have hy := hU.2 _ hx _ (mem_initialSegment.mp hyP).1 (mem_initialSegment.mp hyP).2
  have hya := (treeAncestor_spec hT (hU.1 _ hx) (hk.mem (hbase a ha'))
    ((nodeHeight_ordinal hT (hU.1 _ hx)).subset_of_mem hlt)).2.1
  have he : restrict s a = sampledHistory r T f a y := by
    rw [hse]
    exact sampledHistory_restrict hT hf ha' ((hk.mem hb).subset_of_mem ha)
      (hU.1 _ hy) (hU.1 _ hx) (Or.inr (mem_initialSegment.mp hyP).2) hya
  exact he.symm ▸ sampledHistory_mem hT hU hf ha' hy hya

private theorem sampledTree_limit_separation {T k I b x y : V}
    (hT : IsOrdinalSequenceTree T k I) (hb : IsLimitOrdinal b)
    (hx : x ∈ˢ treeLevel TreeSequenceLT T b) (hy : y ∈ˢ treeLevel TreeSequenceLT T b)
    (he : initialSegment TreeSequenceLT T x = initialSegment TreeSequenceLT T y) : x = y := by
  have hxT := (mem_treeLevel.mp hx).1
  have hyT := (mem_treeLevel.mp hy).1
  have hxd := (hT.nodeHeight hxT).symm.trans (mem_treeLevel.mp hx).2
  have hyd := (hT.nodeHeight hyT).symm.trans (mem_treeLevel.mp hy).2
  have hxf := (hT.functions x hxT).2.1
  have hyf := (hT.functions y hyT).2.1
  refine function_ext hxf hyf (hxd.trans hyd.symm) ?_
  intro i hi
  have hbi : i ∈ˢ b := hxd ▸ hi
  have hv := hb.succ_mem hbi
  have hvx : vsucc i ∈ˢ dom x := hxd.symm ▸ hv
  have hr := restrict_isFunction hxf (vsucc i)
  have hrd := dom_restrict_eq_of_subset (hxd.symm ▸ hb.1.subset_of_mem hv)
  have hp : restrict x (vsucc i) ∈ˢ initialSegment TreeSequenceLT T x := by
    refine mem_initialSegment.mpr ⟨hT.prefixes _ hxT _ hvx, restrict_subset _ _, ?_⟩
    intro h
    have hd : vsucc i = b := hrd.symm.trans ((congrArg dom h).trans hxd)
    exact hb.1.not_mem_self (hd ▸ hv)
  have hsub := (mem_initialSegment.mp (he ▸ hp)).2.1
  have hi' : i ∈ˢ dom (restrict x (vsucc i)) := hrd.symm ▸ self_mem_vsucc i
  have heq := ((function_subset_iff hr hyf).mp hsub).2 i hi'
  rwa [value_restrict hxf hi (self_mem_vsucc i)] at heq

/-- **Source:** Jech, Chapter 9, Lemma 9.13, p.115.
**Statement:** Under Choice, a Suslin tree yields a normal Suslin tree.
**Proof:** Prune small cones, sample levels with infinite splitting,
and identify nodes with their sampled histories. Pull antichains back
to incomparable original nodes and apply the normal-tree branch bound.
**Formalization:** The new carrier is an internal set of ordinal-domain
function graphs ordered by proper inclusion. -/
theorem suslin_tree_normalization (hAC : AxiomOfChoice V) {r : V → V → Prop} {T : V}
    (hT : IsSuslinTreeOn r T) :
    ∃ S : V, IsNormalTreeOn TreeSequenceLT S (hartogs omega) ∧ IsSuslinTreeOn TreeSequenceLT S := by
  let k : V := hartogs omega
  let U := suslinPrunedTree r T
  have hk : IsOrdinal k := hartogs_ordinal omega
  have hlim : IsLimitOrdinal k := infinite_cardinal_isLimit (hartogs_cardinal omega)
    ((ordinal_infinite_iff_omega_subset hk).mpr
      (hk.subset_of_mem (cardinalSuccessor_gt ordinal_omega)))
  obtain ⟨hU, hlevel, hnext⟩ := suslinPrunedTree_properties hAC hT
  obtain ⟨f, hf, hsample⟩ := suslin_sample_levels hAC hT
  have hbase : ∀ a, a ∈ˢ k → sampledBase f a ∈ˢ k := fun a ha => (hsample a ha).1
  have hstep : ∀ a, a ∈ˢ k → sampledBase f a ∈ˢ value f a := fun a ha => (hsample a ha).2.1
  let S := suslinNormalizedCarrier r T f
  have hS := sampledTree_structure hT.toIsTreeOn hU hf hbase hstep
  have hfun := hS.functions
  have hget : ∀ a, a ∈ˢ k → ∃ s, s ∈ˢ S ∧ dom s = a := by
    intro a ha
    obtain ⟨x, hx, he⟩ := hlevel _ (hbase a ha)
    exact ⟨sampledHistory r T f a x, sampledHistory_mem hT.toIsTreeOn hU hf ha hx he,
      dom_graph _ _⟩
  have hheight : treeHeight TreeSequenceLT S = k := by
    apply ext
    intro a
    rw [mem_treeHeight_iff hS.isTree]
    exact ⟨fun ⟨s, hs, he⟩ => (he.symm.trans (hS.nodeHeight hs)).symm ▸ (hfun s hs).1,
      fun ha => let ⟨s, hs, he⟩ := hget a ha; ⟨s, hs, (hS.nodeHeight hs).trans he⟩⟩
  have hanti : ∀ A, IsAntichainOn TreeSequenceLT S A → AtMostCountable A := by
    intro A hA
    obtain ⟨e, he, hsel⟩ := hAC.select A U (fun s x =>
      nodeHeight r T x = sampledBase f (dom s) ∧ s = sampledHistory r T f (dom s) x)
      (fun s hs => (mem_sep.mp (hA.1 s hs)).2)
    have hcomp : ∀ s, s ∈ˢ A → ∀ t, t ∈ˢ A → r (value e s) (value e t) →
        TreeSequenceLT s t := by
      intro s hs t ht hst
      obtain ⟨hsn, hse⟩ := hsel s hs
      obtain ⟨htn, hte⟩ := hsel t ht
      have hsT := hU.1 _ (function_value_mem he hs)
      have htT := hU.1 _ (function_value_mem he ht)
      have hds := (hfun s (hA.1 _ hs)).1
      have hdt := (hfun t (hA.1 _ ht)).1
      have hlt := nodeHeight_lt hT.toIsTreeOn hsT htT hst
      rw [hsn, htn] at hlt
      have hd : dom s ∈ˢ dom t := by
        rcases (hk.mem hds).trichotomy (hk.mem hdt) with h | h | h
        · exact h
        · rw [h] at hlt
          exact ((hk.mem (hbase _ hdt)).not_mem_self hlt).elim
        · have hrev := sampledBase_lt hf hds h (hstep _ hdt) (hbase _ hds)
          exact ((hk.mem (hbase _ hds)).not_mem_self ((hk.mem (hbase _ hds)).transitive _ _ hrev hlt)).elim
      refine (ordinal_function_proper_subset_iff (hfun s (hA.1 _ hs)).2.1
        (hfun t (hA.1 _ ht)).2.1 (hk.mem hds) (hk.mem hdt)).mpr ⟨hd, ?_⟩
      have h := sampledHistory_restrict hT.toIsTreeOn hf hds ((hk.mem hdt).subset_of_mem hd)
        hsT htT (Or.inr hst) hsn
      rw [← hse, ← hte] at h
      exact h.symm
    have himg : IsAntichainOn r T (image (value e) A) := by
      constructor
      · intro x hx
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
        exact hU.1 _ (function_value_mem he hs)
      · intro x hx y hy hne hxy
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
        exact hA.2 s hs t ht (fun h => hne (congrArg (value e) h)) (hcomp s hs t ht hxy)
    apply atMostCountable_iff_cardinalLE_omega.mpr
    refine CardinalLE.trans ?_ (hT.antichains _ himg).cardinalLE
    refine ⟨graph A (value e), graph_isInjectionFrom (fun x hx => mem_image.mpr ⟨x, hx, rfl⟩) ?_⟩
    intro s t hs ht h
    obtain ⟨hsn, hse⟩ := hsel s hs
    obtain ⟨htn, hte⟩ := hsel t ht
    have hds := (hfun s (hA.1 _ hs)).1
    have hdt := (hfun t (hA.1 _ ht)).1
    have hEq : sampledBase f (dom s) = sampledBase f (dom t) :=
      hsn.symm.trans ((congrArg (nodeHeight r T) h).trans htn)
    have hd : dom s = dom t := by
      rcases (hk.mem hds).trichotomy (hk.mem hdt) with hl | hd | hl
      · have hh := sampledBase_lt hf hdt hl (hstep _ hds) (hbase _ hdt)
        rw [hEq] at hh
        exact ((hk.mem (hbase _ hdt)).not_mem_self hh).elim
      · exact hd
      · have hh := sampledBase_lt hf hds hl (hstep _ hdt) (hbase _ hds)
        rw [← hEq] at hh
        exact ((hk.mem (hbase _ hds)).not_mem_self hh).elim
    exact hse.trans ((congrArg (fun q => sampledHistory r T f q (value e s)) hd |>.trans
      (congrArg (sampledHistory r T f (dom t)) h)).trans hte.symm)
  have hnormal : IsNormalTreeOn TreeSequenceLT S k := by
    refine ⟨hS.isTree, hk, Subset.refl k, hheight, ?_, ?_, ?_, ?_, ?_⟩
    · have hzero : (empty : V) ∈ˢ k :=
        hk.transitive _ _ (cardinalSuccessor_gt ordinal_omega) empty_mem_omega
      obtain ⟨s, hs, hds⟩ := hget _ hzero
      refine ⟨s, hs, ?_⟩
      intro t ht
      have hse : s = empty := by
        apply eq_empty
        intro p hp
        obtain ⟨x, y, rfl⟩ := (hfun s hs).2.1.1 p hp
        exact not_mem_empty x (hds ▸ mem_dom.mpr ⟨y, hp⟩)
      by_cases hst : s = t
      · exact Or.inl hst.symm
      · exact Or.inr ⟨hse.symm ▸ empty_subset t, hst⟩
    · intro a _
      exact hanti _ (treeLevel_antichain hS.isTree)
    · intro s hs _
      obtain ⟨x, hx, hxn, hse⟩ := (mem_sep.mp hs).2
      let a := dom s
      have ha : a ∈ˢ k := (hfun s hs).1
      have hv := hlim.succ_mem ha
      let Y := sep U (fun y => nodeHeight r T y = value f a ∧ r x y)
      have hYi : InfiniteSet Y := (hsample a ha).2.2 x hx hxn
      have hcover : Y ⊆ˢ image (fun t => value t a) (treeImmediateSuccessors TreeSequenceLT S s) := by
        intro y hy
        obtain ⟨hyU, hyn, hxy⟩ := mem_sep.mp hy
        have hlt : nodeHeight r T y ∈ˢ sampledBase f (vsucc a) :=
          hyn.symm ▸ suslin_sample_below_bound hf hv (self_mem_vsucc a)
        obtain ⟨z, hzU, hzn, hyz⟩ := hnext y hyU _ (hbase _ hv) hlt
        let t := sampledHistory r T f (vsucc a) z
        have ht := sampledHistory_mem hT.toIsTreeOn hU hf hv hzU hzn
        have hdt : dom t = vsucc a := dom_graph _ _
        have hrest := sampledHistory_restrict hT.toIsTreeOn hf ha ((hk.mem hv).subset_of_mem (self_mem_vsucc a))
          (hU.1 _ hx) (hU.1 _ hzU)
          (Or.inr (hT.trans (hU.1 _ hx) (hU.1 _ hyU) (hU.1 _ hzU) hxy hyz)) hxn
        rw [← hse] at hrest
        have hst := (ordinal_function_proper_subset_iff (hfun s hs).2.1 (hfun t ht).2.1
          (hk.mem ha) (hk.mem (hfun t ht).1)).mpr
          ⟨hdt.symm ▸ self_mem_vsucc a, hrest.symm⟩
        have hti : t ∈ˢ treeImmediateSuccessors TreeSequenceLT S s := mem_sep.mpr
          ⟨mem_treeLevel.mpr ⟨ht, (hS.nodeHeight ht).trans (hdt.trans
            (congrArg vsucc (hS.nodeHeight hs)).symm)⟩, hst⟩
        refine mem_image.mpr ⟨t, hti, ?_⟩
        rw [sampledHistory_value (self_mem_vsucc a)]
        exact treeAncestor_unique hT.toIsTreeOn (hU.1 _ hzU)
          (hk.mem (function_value_mem hf ha))
          ((nodeHeight_ordinal hT.toIsTreeOn (hU.1 _ hzU)).subset_of_mem (hzn.symm ▸
            suslin_sample_below_bound hf hv (self_mem_vsucc a))) (hU.1 _ hyU) (Or.inr hyz) hyn
      exact fun hfin => hYi (finiteSet_subset (finiteSet_image hfin _) hcover)
    · intro s hs b hb hsb
      obtain ⟨x, hx, hxn, hse⟩ := (mem_sep.mp hs).2
      have ha := (hfun s hs).1
      have hab : dom s ∈ˢ b := hS.nodeHeight hs ▸ hsb
      have hlt : nodeHeight r T x ∈ˢ sampledBase f b :=
        hxn.symm ▸ sampledBase_lt hf hb hab (hstep _ ha) (hbase b hb)
      obtain ⟨y, hy, hyn, hxy⟩ := hnext x hx _ (hbase b hb) hlt
      let t := sampledHistory r T f b y
      have ht := sampledHistory_mem hT.toIsTreeOn hU hf hb hy hyn
      have hdt : dom t = b := dom_graph _ _
      have hrest := sampledHistory_restrict hT.toIsTreeOn hf ha ((hk.mem hb).subset_of_mem hab)
        (hU.1 _ hx) (hU.1 _ hy) (Or.inr hxy) hxn
      rw [← hse] at hrest
      exact ⟨t, mem_treeLevel.mpr ⟨ht, (hS.nodeHeight ht).trans hdt⟩,
        (ordinal_function_proper_subset_iff (hfun s hs).2.1 (hfun t ht).2.1
          (hk.mem ha) (hk.mem (hfun t ht).1)).mpr ⟨hdt.symm ▸ hab, hrest.symm⟩⟩
    · intro b _ hb x hx y hy h
      exact sampledTree_limit_separation hS hb hx hy h
  exact ⟨S, hnormal, normal_suslin_of_antichains hAC hnormal hanti⟩

end Jech.Chapter09
