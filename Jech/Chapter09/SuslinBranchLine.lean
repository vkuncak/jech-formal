import Jech.Chapter09.SuslinTreePruning
import Jech.Chapter09.NormalTreeBranches
import Jech.Chapter09.TreeRationalOrder
import Jech.Chapter04.RationalOrdinalRing
import Jech.Chapter05.CountableChoiceConsequences

/-!
# The order of maximal branches of a normal Suslin tree

The points are actual maximal branches. Give each immediate-successor
set the ordinal rational order by a chosen bijection. Distinct maximal
branches disagree at a common level: agreement throughout the shorter
one would make it a subchain of the longer one. The first disagreement
is a successor level by normality, so the two nodes have a common parent
and the labels in its successor fibre determine their order.
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, the branch order in Lemma 9.14(b), pp. 115–116.
**Definition:** Take the bounded set of actual maximal branches of a tree.
**Rationale:** These branches are the points of the order used for the reverse implication.
**Formalization:** The carrier is separated from the power set of the tree. -/
noncomputable def suslinBranchCarrier (r : V → V → Prop) (T : V) : V :=
  sep (power T) (IsBranchOn r T)

private theorem branch_mem {r : V → V → Prop} {T B : V} :
    B ∈ˢ suslinBranchCarrier r T ↔ IsBranchOn r T B :=
  ⟨fun h => (mem_sep.mp h).2, fun h => mem_sep.mpr ⟨mem_power.mpr h.1.1, h⟩⟩

private theorem height_mem_branchLength {r : V → V → Prop} {T B t : V}
    (hT : IsTreeOn r T) (hB : IsBranchOn r T B) (ht : t ∈ˢ B) : nodeHeight r T t ∈ˢ branchLength r B := by
  rw [branchLength_eq_nodeHeights hT hB]
  exact mem_image.mpr ⟨t, ht, rfl⟩

private theorem branchNode_before {r : V → V → Prop} {T B t i : V}
    (hT : IsTreeOn r T) (hB : IsBranchOn r T B) (ht : t ∈ˢ B) (hi : i ∈ˢ nodeHeight r T t) :
    branchNode r B i ∈ˢ initialSegment r T t := by
  have htT := hB.1.1 _ ht
  have hA := treeAncestor_below hT htT hi
  have ha := mem_initialSegment.mp hA
  have hh := (treeAncestor_spec hT htT ((nodeHeight_ordinal hT htT).mem hi)
    ((nodeHeight_ordinal hT htT).subset_of_mem hi)).2.1
  have he := branchNode_height hT hB ((hB.downwardClosed hT).2 _ ht _ ha.1 ha.2)
  rw [hh] at he
  exact he.symm ▸ hA

private theorem branchNode_agrees_before {r : V → V → Prop} {T B C x i : V}
    (hT : IsTreeOn r T) (hB : IsBranchOn r T B) (hC : IsBranchOn r T C)
    (hxB : x ∈ˢ B) (hxC : x ∈ˢ C) (hi : i ∈ˢ nodeHeight r T x) :
    branchNode r B i = branchNode r C i := by
  have hA := mem_initialSegment.mp (branchNode_before hT hB hxB hi)
  have hnode := (hC.downwardClosed hT).2 _ hxC _ hA.1 hA.2
  have hiB := (branchLength_ordinal hT hB).transitive _ _ (height_mem_branchLength hT hB hxB) hi
  have h := branchNode_height hT hC hnode
  rw [(branchNode_spec hT hB hiB).2] at h
  exact h.symm

private theorem branches_difference {r : V → V → Prop} {T B C : V}
    (hT : IsTreeOn r T) (hB : IsBranchOn r T B) (hC : IsBranchOn r T C) (hne : B ≠ C) :
    ∃ i, i ∈ˢ branchLength r B ∧ i ∈ˢ branchLength r C ∧ branchNode r B i ≠ branchNode r C i := by
  classical
  apply Classical.byContradiction
  intro hnone
  have he : ∀ i, i ∈ˢ branchLength r B → i ∈ˢ branchLength r C → branchNode r B i = branchNode r C i :=
    fun i hi hj => Classical.byContradiction (fun hn => hnone ⟨i, hi, hj, hn⟩)
  rcases (branchLength_ordinal hT hB).subset_total (branchLength_ordinal hT hC) with h | h
  · apply hne
    symm
    apply hB.2 C hC.1
    intro x hx
    have hi := height_mem_branchLength hT hB hx
    have he' := he _ hi (h _ hi)
    rw [branchNode_height hT hB hx] at he'
    exact he'.symm ▸ (branchNode_spec hT hC (h _ hi)).1
  · apply hne
    apply hC.2 B hB.1
    intro x hx
    have hi := height_mem_branchLength hT hC hx
    have he' := he _ (h _ hi) hi
    rw [branchNode_height hT hC hx] at he'
    exact he' ▸ (branchNode_spec hT hB (h _ hi)).1

private theorem first_branch_difference {r : V → V → Prop} {T B C : V}
    (hT : IsTreeOn r T) (hB : IsBranchOn r T B) (hC : IsBranchOn r T C) (hne : B ≠ C) :
    ∃ i, i ∈ˢ branchLength r B ∧ i ∈ˢ branchLength r C ∧ branchNode r B i ≠ branchNode r C i ∧
      ∀ j, j ∈ˢ i → branchNode r B j = branchNode r C j := by
  classical
  let Q := fun i => i ∈ˢ branchLength r C ∧ branchNode r B i ≠ branchNode r C i
  have hx : ∃ i, i ∈ˢ branchLength r B ∧ Q i := branches_difference hT hB hC hne
  let i := ordinalLeast (branchLength r B) Q
  obtain ⟨hiB, ⟨hiC, hne'⟩, hleast⟩ := ordinalLeast_spec (branchLength_ordinal hT hB) Q hx
  refine ⟨i, hiB, hiC, hne', ?_⟩
  intro j hj
  apply Classical.byContradiction
  intro h
  have hjB := (branchLength_ordinal hT hB).transitive _ _ hiB hj
  have hjC := (branchLength_ordinal hT hC).transitive _ _ hiC hj
  have ho := (branchLength_ordinal hT hB).mem hiB
  rcases hleast j hjB ⟨hjC, h⟩ with h | h
  · change j = i at h
    rw [← h] at hj
    exact ((branchLength_ordinal hT hB).mem hjB).not_mem_self hj
  · exact ho.mem_asymm hj h

private theorem branch_history_eq {r : V → V → Prop} {T B C i : V}
    (hT : IsTreeOn r T) (hB : IsBranchOn r T B) (hC : IsBranchOn r T C)
    (hiB : i ∈ˢ branchLength r B) (hiC : i ∈ˢ branchLength r C)
    (hpre : ∀ j, j ∈ˢ i → branchNode r B j = branchNode r C j) :
    initialSegment r T (branchNode r B i) = initialSegment r T (branchNode r C i) := by
  have transfer {D E : V} (hD : IsBranchOn r T D) (hE : IsBranchOn r T E)
      (hiD : i ∈ˢ branchLength r D) (hiE : i ∈ˢ branchLength r E)
      (h : ∀ j, j ∈ˢ i → branchNode r D j = branchNode r E j) :
      initialSegment r T (branchNode r D i) ⊆ˢ initialSegment r T (branchNode r E i) := by
    intro x hx
    have hd := branchNode_spec hT hD hiD
    have he := branchNode_spec hT hE hiE
    have hxT := (mem_initialSegment.mp hx).1
    have hxD := (hD.downwardClosed hT).2 _ hd.1 _ hxT (mem_initialSegment.mp hx).2
    have hj : nodeHeight r T x ∈ˢ i := hd.2 ▸ nodeHeight_lt hT hxT (hD.1.1 _ hd.1) (mem_initialSegment.mp hx).2
    have hh := h _ hj
    rw [branchNode_height hT hD hxD] at hh
    exact hh.symm ▸ branchNode_before hT hE he.1 (he.2.symm ▸ hj)
  exact Subset.antisymm (transfer hB hC hiB hiC hpre) (transfer hC hB hiC hiB (fun j hj => (hpre j hj).symm))

private theorem first_difference_siblings {r : V → V → Prop} {T B C i : V}
    (hT : IsNormalTreeOn r T (hartogs omega)) (hB : IsBranchOn r T B) (hC : IsBranchOn r T C)
    (hiB : i ∈ˢ branchLength r B) (hiC : i ∈ˢ branchLength r C)
    (hne : branchNode r B i ≠ branchNode r C i)
    (hpre : ∀ j, j ∈ˢ i → branchNode r B j = branchNode r C j) :
    ∃ p, p ∈ˢ T ∧ branchNode r B i ∈ˢ treeImmediateSuccessors r T p ∧
      branchNode r C i ∈ˢ treeImmediateSuccessors r T p := by
  classical
  let htree := hT.toIsTreeOn
  have hx := branchNode_spec htree hB hiB
  have hy := branchNode_spec htree hC hiC
  have hxT := hB.1.1 _ hx.1
  have hyT := hC.1.1 _ hy.1
  have hi : i ∈ˢ hartogs omega := hT.height ▸ branchLength_le_treeHeight htree hB _ hiB
  have hxo := mem_treeLevel.mpr ⟨hxT, hx.2⟩
  have hyo := mem_treeLevel.mpr ⟨hyT, hy.2⟩
  have hiO := (hartogs_ordinal omega).mem hi
  by_cases hlim : IsLimitOrdinal i
  · exact (hne (hT.limit_separation i hi hlim _ hxo _ hyo
      (branch_history_eq htree hB hC hiB hiC hpre))).elim
  · rcases hiO.eq_union_or_succ_union with h | h
    · exact (hlim (hiO.limit_iff_union_eq.mpr h.symm)).elim
    · let a := sUnion i
      have hai : a ∈ˢ i := h.symm ▸ self_mem_vsucc a
      have haB := (branchLength_ordinal htree hB).transitive _ _ hiB hai
      have hp := branchNode_spec htree hB haB
      have hab := branchNode_before htree hB hx.1 (hx.2.symm ▸ hai)
      have hac := branchNode_before htree hC hy.1 (hy.2.symm ▸ hai)
      refine ⟨branchNode r B a, hB.1.1 _ hp.1, mem_sep.mpr ⟨?_, (mem_initialSegment.mp hab).2⟩,
        mem_sep.mpr ⟨?_, (hpre a hai).symm ▸ (mem_initialSegment.mp hac).2⟩⟩
      · exact mem_treeLevel.mpr ⟨hxT, hx.2.trans (h.trans (congrArg vsucc hp.2.symm))⟩
      · exact mem_treeLevel.mpr ⟨hyT, hy.2.trans (h.trans (congrArg vsucc hp.2.symm))⟩

private theorem successorParent_unique {r : V → V → Prop} {T p q x : V} (hT : IsTreeOn r T)
    (hp : p ∈ˢ T) (hq : q ∈ˢ T) (hpx : x ∈ˢ treeImmediateSuccessors r T p)
    (hqx : x ∈ˢ treeImmediateSuccessors r T q) : p = q :=
  hT.toIsStrictOrderOn.greatest_unique (initialSegment_subset r T x)
    (treeImmediateSuccessor_greatest_predecessor hT hp hpx)
    (treeImmediateSuccessor_greatest_predecessor hT hq hqx)

/-- **Source:** Jech, lexicographic order in Lemma 9.14(b), p. 116.
**Definition:** Compare two maximal branches at their first different level, by the labels at their common parent's successor fibre.
**Rationale:** The chosen labels order that fibre as the rationals.
**Formalization:** The graph `F` supplies one internal bijection per parent, and the branch nodes are canonical internal evaluations. -/
def SuslinBranchLT (r : V → V → Prop) (T F B C : V) : Prop :=
  ∃ i, i ∈ˢ branchLength r B ∧ i ∈ˢ branchLength r C ∧
    (∀ j, j ∈ˢ i → branchNode r B j = branchNode r C j) ∧
    ∃ p, p ∈ˢ T ∧ branchNode r B i ∈ˢ treeImmediateSuccessors r T p ∧
      branchNode r C i ∈ˢ treeImmediateSuccessors r T p ∧
      RationalOrdinalLT (value (value F p) (branchNode r B i)) (value (value F p) (branchNode r C i))

private theorem suslinBranch_linearOrder {r : V → V → Prop} {T F : V}
    (hT : IsNormalTreeOn r T (hartogs omega))
    (hF : ∀ p, p ∈ˢ T → IsBijectionFrom (value F p) (treeImmediateSuccessors r T p) rationalOrdinalSet) :
    IsLinearOrderOn (SuslinBranchLT r T F) (suslinBranchCarrier r T) where
  irrefl _ := by
    rintro ⟨i, _, _, _, p, hp, hx, _, h⟩
    exact rationalOrdinalLT_linearOrder.irrefl (function_value_mem (hF _ hp).1 hx) h
  trans hB hC hD hBC hCD := by
    obtain ⟨i, hiB, hiC, hi, p, hp, hpB, hpC, hlt⟩ := hBC
    obtain ⟨j, hjC, hjD, hj, q, hq, hqC, hqD, hgt⟩ := hCD
    have htree := hT.toIsTreeOn
    have hio := (branchLength_ordinal htree (branch_mem.mp hC)).mem hiC
    have hjo := (branchLength_ordinal htree (branch_mem.mp hC)).mem hjC
    rcases hio.trichotomy hjo with hij | rfl | hji
    · have hidi := (branchLength_ordinal htree (branch_mem.mp hD)).transitive _ _ hjD hij
      exact ⟨i, hiB, hidi, fun k hk => (hi k hk).trans (hj k (hjo.transitive _ _ hij hk)),
        p, hp, hpB, hj i hij ▸ hpC, hj i hij ▸ hlt⟩
    · have he := successorParent_unique htree hp hq hpC hqC
      subst q
      exact ⟨i, hiB, hjD, fun k hk => (hi k hk).trans (hj k hk), p, hp, hpB, hqD,
        rationalOrdinalLT_linearOrder.trans (function_value_mem (hF _ hp).1 hpB)
          (function_value_mem (hF _ hp).1 hpC) (function_value_mem (hF _ hp).1 hqD) hlt hgt⟩
    · have hjbi := (branchLength_ordinal htree (branch_mem.mp hB)).transitive _ _ hiB hji
      exact ⟨j, hjbi, hjD, fun k hk => (hi k (hio.transitive _ _ hji hk)).trans (hj k hk),
        q, hq, (hi j hji).symm ▸ hqC, hqD, (hi j hji).symm ▸ hgt⟩
  trichotomy {B C} hB hC := by
    classical
    by_cases he : B = C
    · exact Or.inr (Or.inl he)
    have hb := branch_mem.mp hB
    have hc := branch_mem.mp hC
    obtain ⟨i, hiB, hiC, hne, hi⟩ := first_branch_difference hT.toIsTreeOn hb hc he
    obtain ⟨p, hp, hpB, hpC⟩ := first_difference_siblings hT hb hc hiB hiC hne hi
    have hq := hF p hp
    rcases rationalOrdinalLT_linearOrder.trichotomy (function_value_mem hq.1 hpB) (function_value_mem hq.1 hpC)
      with h | h | h
    · exact Or.inl ⟨i, hiB, hiC, hi, p, hp, hpB, hpC, h⟩
    · exact (hne (bijection_value_injective hq hpB hpC h)).elim
    · exact Or.inr (Or.inr ⟨i, hiC, hiB, fun j hj => (hi j hj).symm, p, hp, hpC, hpB, h⟩)

private theorem branch_through (hAC : AxiomOfChoice V) {r : V → V → Prop} {T t : V}
    (hT : IsTreeOn r T) (ht : t ∈ˢ T) : ∃ B, B ∈ˢ suslinBranchCarrier r T ∧ t ∈ˢ B := by
  have hsub : sing t ⊆ˢ T := fun _ h => (mem_sing.mp h).symm ▸ ht
  have hC : IsChainOn r T (sing t) := ⟨hsub, hT.toIsStrictOrderOn.mono hsub,
    fun hx hy => Or.inr (Or.inl ((mem_sing.mp hx).trans (mem_sing.mp hy).symm))⟩
  obtain ⟨B, hB, hsing⟩ := chain_extension hAC hT.toIsStrictOrderOn hC
  exact ⟨B, branch_mem.mpr hB, hsing _ (mem_sing.mpr rfl)⟩

private theorem successor_in_branch {r : V → V → Prop} {T p s B : V} (hT : IsTreeOn r T)
    (hB : IsBranchOn r T B) (hp : p ∈ˢ T) (hs : s ∈ˢ treeImmediateSuccessors r T p) (hsB : s ∈ˢ B) : p ∈ˢ B :=
  (hB.downwardClosed hT).2 _ hsB _ hp (mem_sep.mp hs).2

private theorem branches_agree_through {r : V → V → Prop} {T B C p i : V}
    (hT : IsTreeOn r T) (hB : IsBranchOn r T B) (hC : IsBranchOn r T C)
    (hpB : p ∈ˢ B) (hpC : p ∈ˢ C) (hi : i ∈ˢ vsucc (nodeHeight r T p)) :
    branchNode r B i = branchNode r C i := by
  rcases mem_vsucc.mp hi with h | rfl
  · exact branchNode_agrees_before hT hB hC hpB hpC h
  · rw [branchNode_height hT hB hpB, branchNode_height hT hC hpC]

private theorem prefix_node_comparison {r : V → V → Prop} {T F p x y B C : V} (hT : IsTreeOn r T)
    (hB : IsBranchOn r T B) (hC : IsBranchOn r T C) (hp : p ∈ˢ T)
    (hx : x ∈ˢ treeImmediateSuccessors r T p) (hy : y ∈ˢ treeImmediateSuccessors r T p)
    (hxB : x ∈ˢ B) (hyC : y ∈ˢ C) (hlt : RationalOrdinalLT (value (value F p) x) (value (value F p) y)) :
    SuslinBranchLT r T F B C := by
  have hxa := (mem_treeLevel.mp (mem_sep.mp hx).1).2
  have hya := (mem_treeLevel.mp (mem_sep.mp hy).1).2
  have hpB := successor_in_branch hT hB hp hx hxB
  have hpC := successor_in_branch hT hC hp hy hyC
  have hBn := branchNode_height hT hB hxB
  have hCn := branchNode_height hT hC hyC
  rw [hxa] at hBn
  rw [hya] at hCn
  refine ⟨vsucc (nodeHeight r T p), hxa ▸ height_mem_branchLength hT hB hxB,
    hya ▸ height_mem_branchLength hT hC hyC, fun j hj => branches_agree_through hT hB hC hpB hpC hj,
    p, hp, ?_⟩
  rw [hBn, hCn]
  exact ⟨hx, hy, hlt⟩

/-- **Source:** Jech, branch intervals in Lemma 9.14(b), p. 116.
**Definition:** The cone of a node consists of all maximal branches containing it.
**Rationale:** Such intervals witness density, the chain condition, and failure of separability.
**Formalization:** Each cone is an actual subset of the maximal-branch carrier. -/
noncomputable def suslinBranchCone (r : V → V → Prop) (T x : V) : V :=
  sep (suslinBranchCarrier r T) (fun B => x ∈ˢ B)

private theorem cone_in_interval {r : V → V → Prop} {T F B C : V} (hT : IsTreeOn r T)
    (hF : ∀ p, p ∈ˢ T → IsBijectionFrom (value F p) (treeImmediateSuccessors r T p) rationalOrdinalSet)
    (hB : B ∈ˢ suslinBranchCarrier r T) (hC : C ∈ˢ suslinBranchCarrier r T)
    (hBC : SuslinBranchLT r T F B C) :
    ∃ x, x ∈ˢ T ∧ suslinBranchCone r T x ⊆ˢ orderInterval (SuslinBranchLT r T F) (suslinBranchCarrier r T) B C := by
  obtain ⟨i, hiB, hiC, _, p, hp, hx, hy, hlt⟩ := hBC
  have hf := hF _ hp
  obtain ⟨q, hq, hl, hr⟩ := rationalOrdinalDenseOrder.between (function_value_mem hf.1 hx)
    (function_value_mem hf.1 hy) hlt
  obtain ⟨z, hz, he⟩ := surjection_value_surjective ⟨hf.1, hf.2.2⟩ hq
  refine ⟨z, (mem_treeLevel.mp (mem_sep.mp hz).1).1, ?_⟩
  intro E hE
  obtain ⟨heE, hzE⟩ := mem_sep.mp hE
  refine mem_orderInterval.mpr ⟨heE, ?_, ?_⟩
  · exact prefix_node_comparison hT (branch_mem.mp hB) (branch_mem.mp heE) hp hx hz
      (branchNode_spec hT (branch_mem.mp hB) hiB).1 hzE (he.symm ▸ hl)
  · exact prefix_node_comparison hT (branch_mem.mp heE) (branch_mem.mp hC) hp hz hy hzE
      (branchNode_spec hT (branch_mem.mp hC) hiC).1 (he.symm ▸ hr)

private theorem branchCone_convex {r : V → V → Prop} {T F B E C x : V}
    (hT : IsNormalTreeOn r T (hartogs omega))
    (hF : ∀ p, p ∈ˢ T → IsBijectionFrom (value F p) (treeImmediateSuccessors r T p) rationalOrdinalSet)
    (hB : B ∈ˢ suslinBranchCarrier r T) (hE : E ∈ˢ suslinBranchCarrier r T)
    (hC : C ∈ˢ suslinBranchCarrier r T) (hxB : x ∈ˢ B) (hxC : x ∈ˢ C)
    (hBE : SuslinBranchLT r T F B E) (hEC : SuslinBranchLT r T F E C) : x ∈ˢ E := by
  let htree := hT.toIsTreeOn
  obtain ⟨i, hiB, hiE, hi, p, hp, hpB, hpE, hlt⟩ := hBE
  have hb := branch_mem.mp hB
  have hc := branch_mem.mp hC
  have he := branch_mem.mp hE
  have hiO := (branchLength_ordinal htree hb).mem hiB
  have hxO := nodeHeight_ordinal htree (hb.1.1 _ hxB)
  classical
  by_cases h : nodeHeight r T x ∈ˢ i
  · have hxe := hi _ h
    rw [branchNode_height htree hb hxB] at hxe
    exact hxe.symm ▸ (branchNode_spec htree he ((branchLength_ordinal htree he).transitive _ _ hiE h)).1
  · have hic : i ∈ˢ vsucc (nodeHeight r T x) := by
      rcases hiO.trichotomy hxO with h' | h' | h'
      · exact mem_vsucc.mpr (Or.inl h')
      · exact mem_vsucc.mpr (Or.inr h')
      · exact (h h').elim
    have hiC : i ∈ˢ branchLength r C := by
      rcases mem_vsucc.mp hic with h' | h'
      · exact (branchLength_ordinal htree hc).transitive _ _ (height_mem_branchLength htree hc hxC) h'
      · exact h'.symm ▸ height_mem_branchLength htree hc hxC
    have hiBC := branches_agree_through htree hb hc hxB hxC hic
    have hCE : SuslinBranchLT r T F C E := by
      refine ⟨i, hiC, hiE, fun j hj => ?_, p, hp, hiBC ▸ hpB, hpE, hiBC ▸ hlt⟩
      exact (branches_agree_through htree hb hc hxB hxC ((hxO.succ).transitive _ _ hic hj)).symm.trans (hi j hj)
    have hlin := suslinBranch_linearOrder hT hF
    exact (hlin.irrefl hE (hlin.trans hE hC hE hEC hCE)).elim

private theorem omegaOne_isLimit : IsLimitOrdinal (hartogs (omega : V)) := by
  apply infinite_cardinal_isLimit (hartogs_cardinal omega)
  intro hf
  exact omega_infiniteSet (finiteSet_subset hf
    ((hartogs_ordinal omega).subset_of_mem (ordinal_mem_hartogs ordinal_omega)))

private theorem suslin_successorLabels (hAC : AxiomOfChoice V) {r : V → V → Prop} {T : V}
    (hT : IsNormalTreeOn r T (hartogs omega)) :
    ∃ F, ∀ p, p ∈ˢ T → IsBijectionFrom (value F p) (treeImmediateSuccessors r T p) rationalOrdinalSet := by
  have hQ : CountableSet (rationalOrdinalSet : V) := treeRational_countable
  obtain ⟨F, _, hF⟩ := hAC.select T (power (prod T rationalOrdinalSet))
    (fun p f => IsBijectionFrom f (treeImmediateSuccessors r T p) rationalOrdinalSet) (by
      intro p hp
      have hi := hT.successors_infinite omegaOne_isLimit hp
      have ha : vsucc (nodeHeight r T p) ∈ˢ hartogs omega :=
        (omegaOne_isLimit (V := V)).succ_mem (hT.height ▸ nodeHeight_mem_treeHeight hp)
      have hs : treeImmediateSuccessors r T p ⊆ˢ T := fun _ h => (mem_treeLevel.mp (mem_sep.mp h).1).1
      have hc : AtMostCountable (treeImmediateSuccessors r T p) :=
        atMostCountable_subset (hT.levels _ ha) sep_subset
      have hb := countable_iff_atMostCountable_and_infinite.mpr ⟨hc, hi⟩
      obtain ⟨f, hf⟩ := hb.trans hQ.symm
      refine ⟨f, mem_power.mpr ?_, hf⟩
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp (function_subset_prod hf.1 z hz)
      exact kpair_mem_prod.mpr ⟨hs x hx, hy⟩)
  exact ⟨F, hF⟩

private theorem suslinBranch_ccc (hAC : AxiomOfChoice V) {r : V → V → Prop} {T F : V}
    (hN : IsNormalTreeOn r T (hartogs omega)) (hT : IsSuslinTreeOn r T)
    (hF : ∀ p, p ∈ˢ T → IsBijectionFrom (value F p) (treeImmediateSuccessors r T p) rationalOrdinalSet) :
    HasCountableChainCondition (SuslinBranchLT r T F) (suslinBranchCarrier r T) := by
  intro S hS hdis hne
  obtain ⟨f, hf, hcone⟩ := hAC.select S T (fun U x => suslinBranchCone r T x ⊆ˢ U) (by
    intro U hU
    obtain ⟨B, hB, C, hC, rfl⟩ := mem_intervalBasis.mp (hS _ hU)
    obtain ⟨E, hE⟩ := nonempty_iff_ne_empty.mpr (hne _ hU)
    obtain ⟨he, hb, hc⟩ := mem_orderInterval.mp hE
    exact cone_in_interval hT.toIsTreeOn hF hB hC
      ((suslinBranch_linearOrder hN hF).trans hB he hC hb hc))
  have hinj : IsInjectionFrom f S T := by
    refine ⟨hf, ?_⟩
    intro U W x hU hW
    have hUm : U ∈ˢ S := hf.2.1 ▸ mem_dom.mpr ⟨x, hU⟩
    have hWm : W ∈ˢ S := hf.2.1 ▸ mem_dom.mpr ⟨x, hW⟩
    have hxT := hf.2.2 x (mem_ran.mpr ⟨U, hU⟩)
    obtain ⟨B, hB, hxB⟩ := branch_through hAC hT.toIsTreeOn hxT
    have hBx := mem_sep.mpr ⟨hB, hxB⟩
    have hBU := hcone _ hUm B ((value_eq_of_pair hf.1 hU).symm ▸ hBx)
    have hBW := hcone _ hWm B ((value_eq_of_pair hf.1 hW).symm ▸ hBx)
    exact Classical.byContradiction (fun he => hdis U W hUm hWm he B hBU hBW)
  have hanti : IsAntichainOn r T (ran f) := by
    refine ⟨hf.2.2, ?_⟩
    intro x hx y hy hxy hlt
    obtain ⟨U, hU⟩ := mem_ran.mp hx
    obtain ⟨W, hW⟩ := mem_ran.mp hy
    have hUm : U ∈ˢ S := hf.2.1 ▸ mem_dom.mpr ⟨x, hU⟩
    have hWm : W ∈ˢ S := hf.2.1 ▸ mem_dom.mpr ⟨y, hW⟩
    have hn : U ≠ W := by
      intro he
      exact hxy (hf.1.2 U x y hU (he.symm ▸ hW))
    obtain ⟨B, hB, hyB⟩ := branch_through hAC hT.toIsTreeOn (hf.2.2 _ hy)
    have hxB := ((branch_mem.mp hB).downwardClosed hT.toIsTreeOn).2 _ hyB _ (hf.2.2 _ hx) hlt
    exact hdis U W hUm hWm hn B
      (hcone U hUm B ((value_eq_of_pair hf.1 hU).symm ▸ mem_sep.mpr ⟨hB, hxB⟩))
      (hcone W hWm B ((value_eq_of_pair hf.1 hW).symm ▸ mem_sep.mpr ⟨hB, hyB⟩))
  exact atMostCountable_iff_cardinalLE_omega.mpr
    ((show CardinalLE S (ran f) from ⟨f, ⟨hinj.toRange.1, hinj.2⟩⟩).trans (hT.antichains _ hanti).cardinalLE)

private theorem suslinBranch_nonseparable (hAC : AxiomOfChoice V) {r : V → V → Prop} {T F : V}
    (hN : IsNormalTreeOn r T (hartogs omega)) (hT : IsSuslinTreeOn r T)
    (hF : ∀ p, p ∈ˢ T → IsBijectionFrom (value F p) (treeImmediateSuccessors r T p) rationalOrdinalSet) :
    ¬ IsOrderSeparableOn (SuslinBranchLT r T F) (suslinBranchCarrier r T) := by
  rintro ⟨D, hDc, hDsub, hDdense⟩
  let O := image (nodeHeight r T) (sUnion D)
  have hDt : sUnion D ⊆ˢ T := by
    intro z hz
    obtain ⟨B, hBD, hzB⟩ := mem_sUnion.mp hz
    exact (branch_mem.mp (hDsub B hBD)).1.1 z hzB
  have hOc : AtMostCountable O := atMostCountable_image
    (countableChoice_union hAC.countableChoice hDc (fun B hBD => hT.branches B (branch_mem.mp (hDsub B hBD)))) _
  have hO : O ⊆ˢ hartogs omega := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := mem_image.mp ha
    exact hT.height ▸ nodeHeight_mem_treeHeight (hDt _ ht)
  obtain ⟨a, ha, habound⟩ := omegaOne_countable_strict_bound hAC hO hOc
  obtain ⟨p, hp⟩ := (treeLevel_nonempty_iff hT.toIsTreeOn).mpr (hT.height.symm ▸ ha)
  have hpT := (mem_treeLevel.mp hp).1
  have hpa := (mem_treeLevel.mp hp).2
  have hf := hF p hpT
  obtain ⟨x, hx, hxq⟩ := surjection_value_surjective ⟨hf.1, hf.2.2⟩ rationalOrdinalZero_mem
  obtain ⟨y, hy, hyq⟩ := surjection_value_surjective ⟨hf.1, hf.2.2⟩ rationalOrdinalOne_mem
  obtain ⟨B, hB, hxB⟩ := branch_through hAC hT.toIsTreeOn (mem_treeLevel.mp (mem_sep.mp hx).1).1
  obtain ⟨C, hC, hyC⟩ := branch_through hAC hT.toIsTreeOn (mem_treeLevel.mp (mem_sep.mp hy).1).1
  have hlt : RationalOrdinalLT (value (value F p) x) (value (value F p) y) := by
    rw [hxq, hyq]
    exact rationalOrdinalZero_lt_one
  have hBC := prefix_node_comparison hT.toIsTreeOn (branch_mem.mp hB) (branch_mem.mp hC)
    hpT hx hy hxB hyC hlt
  obtain ⟨E, hED, hBE, hEC⟩ := hDdense B hB C hC hBC
  have hpE := branchCone_convex hN hF hB (hDsub _ hED) hC
    (successor_in_branch hT.toIsTreeOn (branch_mem.mp hB) hpT hx hxB)
    (successor_in_branch hT.toIsTreeOn (branch_mem.mp hC) hpT hy hyC) hBE hEC
  have hh := habound _ (mem_image.mpr ⟨p, mem_sUnion.mpr ⟨E, hED, hpE⟩, rfl⟩)
  exact ((hartogs_ordinal omega).mem ha).not_mem_self (hpa ▸ hh)

/-- **Source:** Jech, Lemma 9.14(b), pp. 115–116.
**Statement:** A normal Suslin tree yields rational successor labels whose lexicographic order on maximal branches is a Suslin line.
**Proof:** First divergence occurs at sibling nodes. Every open interval includes a node cone, so disjoint intervals yield an antichain.
A countable family of branches misses all nodes at a sufficiently high countable level, and each of those cones contains a nonempty interval.
**Formalization:** The points, labels, and cones are actual internal sets.
**Axiom note:** The explicit Choice parameter selects the fibre labels, extends chains to branches, and bounds the countable family. -/
theorem normal_suslin_branch_line (hAC : AxiomOfChoice V) {r : V → V → Prop} {T : V}
    (hN : IsNormalTreeOn r T (hartogs omega)) (hT : IsSuslinTreeOn r T) :
    ∃ F, IsSuslinLineOn (SuslinBranchLT r T F) (suslinBranchCarrier r T) := by
  obtain ⟨F, hF⟩ := suslin_successorLabels hAC hN
  refine ⟨F, ⟨⟨suslinBranch_linearOrder hN hF, ?_⟩,
    suslinBranch_ccc hAC hN hT hF, suslinBranch_nonseparable hAC hN hT hF⟩⟩
  intro B C hB hC hBC
  obtain ⟨x, hx, hcone⟩ := cone_in_interval hT.toIsTreeOn hF hB hC hBC
  obtain ⟨E, hE, hxE⟩ := branch_through hAC hT.toIsTreeOn hx
  exact ⟨E, mem_orderInterval.mp (hcone E (mem_sep.mpr ⟨hE, hxE⟩))⟩

/-- **Source:** Jech, the backward implication in Lemma 9.14, pp. 115–116.
**Statement:** Under Choice the existence of a normal Suslin tree implies the existence of a Suslin line.
**Proof:** Use the verified order of the actual maximal branches of the normal tree.
**Formalization:** The witness carrier is the power-set-bounded branch family. -/
theorem suslin_line_of_normal_tree (hAC : AxiomOfChoice V) {r : V → V → Prop} {T : V}
    (hN : IsNormalTreeOn r T (hartogs omega)) (hT : IsSuslinTreeOn r T) :
    ∃ P : V, ∃ s : V → V → Prop, IsSuslinLineOn s P := by
  obtain ⟨F, hF⟩ := normal_suslin_branch_line hAC hN hT
  exact ⟨suslinBranchCarrier r T, SuslinBranchLT r T F, hF⟩

/-- **Source:** Jech, the branch order in Lemma 9.14(b), p. 116.
**Statement:** The normal-tree construction yields a bounded relation graph of a Suslin line on the actual maximal branches.
**Proof:** Retain exactly the ordered pairs decided by the rational labels. The comparison, strict intervals, and dense subsets agree on the carrier.
**Formalization:** The graph is separated from the square of the branch carrier, with exact preservation of the Suslin line predicate. -/
theorem normal_suslin_branch_line_graph (hAC : AxiomOfChoice V) {r : V → V → Prop} {T : V}
    (hN : IsNormalTreeOn r T (hartogs omega)) (hT : IsSuslinTreeOn r T) :
    ∃ L, IsRelationOn L (suslinBranchCarrier r T) ∧ IsSuslinLineOn (RelationHolds L) (suslinBranchCarrier r T) := by
  obtain ⟨F, hF⟩ := normal_suslin_branch_line hAC hN hT
  let P := suslinBranchCarrier r T
  let s := SuslinBranchLT r T F
  let L := relationGraph s P
  let q := RelationHolds L
  have hcmp {x y : V} (hx : x ∈ˢ P) (hy : y ∈ˢ P) : q x y ↔ s x y :=
    ⟨fun h => (relationHolds_graph.mp h).2.2, fun h => relationHolds_graph.mpr ⟨hx, hy, h⟩⟩
  have hI {a b : V} (ha : a ∈ˢ P) (hb : b ∈ˢ P) : orderInterval q P a b = orderInterval s P a b := by
    apply ext
    intro x
    simp only [mem_orderInterval]
    exact ⟨fun ⟨hx, hl, hr⟩ => ⟨hx, (hcmp ha hx).mp hl, (hcmp hx hb).mp hr⟩,
      fun ⟨hx, hl, hr⟩ => ⟨hx, (hcmp ha hx).mpr hl, (hcmp hx hb).mpr hr⟩⟩
  have hB : intervalBasis q P P = intervalBasis s P P := by
    apply ext
    intro U
    simp only [mem_intervalBasis]
    exact ⟨fun ⟨a, ha, b, hb, he⟩ => ⟨a, ha, b, hb, he.trans (hI ha hb)⟩,
      fun ⟨a, ha, b, hb, he⟩ => ⟨a, ha, b, hb, he.trans (hI ha hb).symm⟩⟩
  refine ⟨L, relationGraph_isRelationOn s P, ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_, ?_⟩⟩
  · intro x hx he
    exact hF.irrefl hx ((hcmp hx hx).mp he)
  · intro x y z hx hy hz hxy hyz
    exact (hcmp hx hz).mpr (hF.trans hx hy hz ((hcmp hx hy).mp hxy) ((hcmp hy hz).mp hyz))
  · intro x y hx hy
    exact (hF.trichotomy hx hy).imp ((hcmp hx hy).mpr) (Or.imp id ((hcmp hy hx).mpr))
  · intro x y hx hy hxy
    obtain ⟨z, hz, hl, hr⟩ := hF.between hx hy ((hcmp hx hy).mp hxy)
    exact ⟨z, hz, (hcmp hx hz).mpr hl, (hcmp hz hy).mpr hr⟩
  · change HasCountableChainCondition q P
    intro U hU
    exact hF.ccc U (hB ▸ hU)
  · rintro ⟨D, hD, hsub, hdense⟩
    apply hF.nonseparable
    refine ⟨D, hD, hsub, ?_⟩
    intro x hx y hy hxy
    obtain ⟨z, hz, hl, hr⟩ := hdense x hx y hy ((hcmp hx hy).mpr hxy)
    exact ⟨z, hz, (hcmp hx (hsub z hz)).mp hl, (hcmp (hsub z hz) hy).mp hr⟩

end Jech.Chapter09
