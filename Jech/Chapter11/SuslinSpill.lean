import Jech.Chapter11.CylinderImageChildren

/-!
# The spill sets of a Suslin scheme

At a finite node $s$, its spill consists of the points in $B_s$ that
belong to none of its immediate child values. A point in the root
value that avoids every spill has a successful branch. Indeed, the
nodes whose every prefix retains that point form a tree without
maximal nodes. The least-successor construction produces the branch.
Thus the root value exceeds the Suslin value only within the union
of the spills, as in display (11.18).
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, one-coordinate child values in (11.18), p. 151.
**Definition:** Collect the values of the scheme at the immediate children of a node.
**Rationale:** Each child is indexed by a single natural coordinate.
**Formalization:** Replacement gives an actual omega-indexed family of sets. -/
noncomputable def suslinChildValues (F s : V) : V :=
  image (fun k => value F (sequenceAppend s (dom s) k)) omega

/-- **Source:** Jech, the discarded points in (11.18), p. 151.
**Definition:** The spill at a node is its value with every immediate child value removed.
**Rationale:** Only these points can obstruct a successful continuation from that node.
**Formalization:** Difference and union apply to actual internal sets. -/
noncomputable def suslinSpill (F s : V) : V :=
  diff (value F s) (sUnion (suslinChildValues F s))

private theorem append_prefix_cases {s t k : V}
    (hs : s ∈ˢ finiteSequences (omega : V)) (ht : t ∈ˢ finiteSequences (omega : V))
    (hst : t ⊆ˢ sequenceAppend s (dom s) k) :
    t ⊆ˢ s ∨ t = sequenceAppend s (dom s) k := by
  obtain ⟨n, hn, hsf⟩ := mem_finiteSequences.mp hs
  obtain ⟨m, hm, htf⟩ := mem_finiteSequences.mp ht
  have hseq : IsSequence s (dom s) := ⟨hsf.2.1.symm ▸ ordinal_natural hn, hsf.1, rfl⟩
  have hd := (hseq.append k).2.2
  by_cases he : dom t = dom (sequenceAppend s (dom s) k)
  · right
    exact function_ext htf.1 (hseq.append k).2.1 he
      ((function_subset_iff htf.1 (hseq.append k).2.1).mp hst).2
  · left
    have hmem : dom t ∈ˢ vsucc (dom s) := by
      rw [← hd]
      exact (htf.2.1.symm ▸ ordinal_natural hm : IsOrdinal (dom t)).mem_of_subset_of_ne
        (hd.symm ▸ hseq.1.succ) (dom_mono hst) he
    have hdom : dom t ⊆ˢ dom s := by
      rcases mem_vsucc.mp hmem with hlt | hEq
      · exact hseq.1.subset_of_mem hlt
      · exact hEq ▸ Subset.refl _
    intro p hp
    obtain ⟨i, y, rfl⟩ := htf.1.1 p hp
    rcases kpair_mem_sequenceAppend.mp (hst _ hp) with h | ⟨hi, _⟩
    · exact h
    · exact (hseq.1.not_mem_self (hi ▸ hdom i (mem_dom.mpr ⟨y, hp⟩))).elim

/-- **Source:** Jech, inclusion (11.18), p. 151.
**Statement:** The root value of a carrier-valued scheme minus its Suslin value
lies in the union of all its finite-node spills.
**Proof:** A point outside the spills can extend every successful prefix.
The corresponding pruned sequential tree has a canonical branch of successful tests.
**Formalization:** The branch uses the least natural successor at each node. -/
theorem suslinRoot_diff_subset_spills {X F : V}
    (hF : IsFunctionFrom F (finiteSequences omega) (power X)) :
    diff (value F empty) (suslinOperation X F) ⊆ˢ
      sUnion (image (suslinSpill F) (finiteSequences omega)) := by
  classical
  intro x hx
  have hxRoot := (mem_diff.mp hx).1
  have hxX := mem_power.mp (function_value_mem hF empty_mem_finiteSequences_omega) x hxRoot
  apply Classical.byContradiction
  intro hnx
  let S := sep (finiteSequences omega) (fun s =>
    ∀ t, t ∈ˢ finiteSequences omega → t ⊆ˢ s → x ∈ˢ value F t)
  have hS : IsSequentialTree S := by
    refine ⟨sep_subset, ?_⟩
    intro s t hs ht hst
    exact mem_sep.mpr ⟨hs, fun r hr hrs => (mem_sep.mp ht).2 r hr (Subset.trans hrs hst)⟩
  have hzero : empty ∈ˢ S := by
    refine mem_sep.mpr ⟨empty_mem_finiteSequences_omega, ?_⟩
    intro t _ ht
    have he := Subset.antisymm ht (empty_subset _)
    exact he.symm ▸ hxRoot
  have hnext : HasNoMaximalNodes S := by
    intro s hs
    have hs' := mem_sep.mp hs
    have hm : x ∈ˢ sUnion (suslinChildValues F s) := by
      apply Classical.byContradiction
      intro hn
      exact hnx (mem_sUnion.mpr ⟨suslinSpill F s, mem_image.mpr ⟨s, hs'.1, rfl⟩,
        mem_diff.mpr ⟨hs'.2 s hs'.1 (Subset.refl _), hn⟩⟩)
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hm
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hA
    have hab := finiteSequence_append_natural hs'.1 hk
    have hsub : s ⊆ˢ sequenceAppend s (dom s) k := fun p hp => mem_binUnion.mpr (Or.inl hp)
    refine ⟨sequenceAppend s (dom s) k, mem_sep.mpr ⟨hab, ?_⟩, hsub, ?_⟩
    · intro r hr hrs
      rcases append_prefix_cases hs'.1 hr hrs with h | rfl
      · exact hs'.2 r hr h
      · exact hxA
    · intro he
      obtain ⟨n, hn, hsf⟩ := mem_finiteSequences.mp hs'.1
      have hseq : IsSequence s (dom s) := ⟨hsf.2.1.symm ▸ ordinal_natural hn, hsf.1, rfl⟩
      have hh := congrArg dom he
      rw [(hseq.append k).2.2] at hh
      have hm : dom s ∈ˢ vsucc (dom s) := self_mem_vsucc (dom s)
      rw [← hh] at hm
      exact hseq.1.not_mem_self hm
  let a := treeBranch S empty
  have ha := mem_treePaths.mp (treeBranch_spec hS hnext hzero).1
  apply (mem_diff.mp hx).2
  exact mem_suslinOperation.mpr ⟨hxX, a, ha.1, fun n hn =>
    (mem_sep.mp (ha.2 n hn)).2 _ (bairePrefix_mem ha.1 hn) (Subset.refl _)⟩

end Jech.Chapter11
