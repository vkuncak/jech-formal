import Jech.Chapter11.SuslinSpill
import Jech.Chapter11.BorelSeparation

/-!
# Regularity of analytic sets from envelopes

A continuous Baire image has two Suslin descriptions, using its cylinder
images and using their closures. Place an envelope between each image
and its closure. The envelopes give the same Suslin value. The spill at
a node is an algebra member disjoint from the original node image because
each immediate child image lies inside its child envelope. Consequently
every spill is negligible. The difference between the root envelope and
the analytic set is negligible as a subset of the countable union of the
spills. Removing this difference from the root envelope proves regularity.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private theorem algebra_diff_mem {M X A B : V} (hM : IsSetAlgebra M X) (hA : A ∈ˢ M) (hB : B ∈ˢ M) :
    diff A B ∈ˢ M := by
  have he : diff A B = inter A (diff X B) := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨hxA, hxB⟩ := mem_diff.mp hx
      exact mem_inter.mpr ⟨hxA, mem_diff.mpr ⟨hM.member_subset hA x hxA, hxB⟩⟩
    · intro hx
      obtain ⟨hxA, hxD⟩ := mem_inter.mp hx
      exact mem_diff.mpr ⟨hxA, (mem_diff.mp hxD).2⟩
  rw [he]
  exact hM.inter_mem hA (hM.complement_mem hB)

/-- **Source:** Jech, the common argument for Theorem 11.18(i) and (ii), pp. 150–151.
**Statement:** Analytic sets belong to any sigma-algebra containing the closed sets
and admitting envelopes whose measurable remainders are negligible.
The negligible sets must be algebra members and be closed under subsets and countable unions.
**Proof:** Insert envelopes between all cylinder images and their closures. Apply the
spill inclusion (11.18) and countable closure of the negligible sets.
**Formalization:** Countable Choice selects the envelopes on the actual finite-sequence carrier. -/
theorem analytic_mem_of_envelopes (hCC : CountableChoice V) {T X M A : V}
    (hT : IsTopologyOn T X) (hHaus : IsHausdorffSpace T X) (hM : IsSigmaAlgebra M X)
    (N : V → Prop)
    (hclosed : ∀ {D}, IsClosed T X D → D ∈ˢ M)
    (hN : ∀ {D}, N D → D ∈ˢ M)
    (hNsub : ∀ {D E}, D ⊆ˢ E → N E → N D)
    (hNunion : ∀ {C}, AtMostCountable C → (∀ D, D ∈ˢ C → N D) → N (sUnion C))
    (hEnv : ∀ {S}, S ⊆ˢ X → ∃ B, B ∈ˢ M ∧ S ⊆ˢ B ∧ ∀ D, D ∈ˢ M → D ⊆ˢ diff B S → N D)
    (hA : IsAnalytic T X A) : A ∈ˢ M := by
  rcases hA.2 with rfl | ⟨f, hf, rfl⟩
  · exact hM.toIsSetAlgebra.empty_mem
  let P := baireImageScheme f
  let Q := baireClosureScheme T X f
  have hP := baireImageScheme_function hf.1
  let R := fun s B => value P s ⊆ˢ B ∧ B ⊆ˢ value Q s ∧
    ∀ D, D ∈ˢ M → D ⊆ˢ diff B (value P s) → N D
  have henvelope (s : V) (hs : s ∈ˢ finiteSequences (omega : V)) : ∃ B, B ∈ˢ M ∧ R s B := by
    have hsX := mem_power.mp (function_value_mem hP hs)
    obtain ⟨B, hB, hsB, hsmall⟩ := hEnv hsX
    have heQ : value Q s = topologicalClosure T X (value P s) := by
      rw [value_baireClosureScheme hs, value_baireImageScheme hs]
    have hQclosed : IsClosed T X (value Q s) := heQ ▸ hT.closure_closed (value P s)
    have hsQ : value P s ⊆ˢ value Q s := heQ.symm ▸ subset_topologicalClosure hT hsX
    refine ⟨inter B (value Q s), hM.toIsSetAlgebra.inter_mem hB (hclosed hQclosed), ?_, ?_, ?_⟩
    · intro x hx
      exact mem_inter.mpr ⟨hsB x hx, hsQ x hx⟩
    · exact inter_subset_right _ _
    · intro D hD hd
      exact hsmall D hD (fun x hx => mem_diff.mpr
        ⟨(mem_inter.mp (mem_diff.mp (hd x hx)).1).1, (mem_diff.mp (hd x hx)).2⟩)
  obtain ⟨F, hF, hsel⟩ := countableChoice_select_countable hCC finiteSequences_omega_countable M R henvelope
  have hF' : IsFunctionFrom F (finiteSequences omega) (power X) :=
    ⟨hF.1, hF.2.1, Subset.trans hF.2.2 hM.toIsSetAlgebra.subsets⟩
  have heA : suslinOperation X F = ran f := by
    apply Subset.antisymm
    · rw [← baireClosureScheme_suslin_range hT hHaus hf]
      exact suslinOperation_mono (fun s hs => (hsel s hs).2.1)
    · rw [← baireImageScheme_suslin_range hT hHaus hf]
      exact suslinOperation_mono (fun s hs => (hsel s hs).1)
  have hspill (s : V) (hs : s ∈ˢ finiteSequences (omega : V)) : N (suslinSpill F s) := by
    have hU : sUnion (suslinChildValues F s) ∈ˢ M := by
      apply hM.atMostCountable_union_mem (atMostCountable_image (Or.inr omega_countable) _)
      intro D hD
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hD
      exact function_value_mem hF (finiteSequence_append_natural hs hk)
    apply (hsel s hs).2.2 _ (algebra_diff_mem hM.toIsSetAlgebra (function_value_mem hF hs) hU)
    intro x hx
    have hn := (mem_diff.mp hx).2
    refine mem_diff.mpr ⟨(mem_diff.mp hx).1, ?_⟩
    intro hxP
    rw [show value P s = sUnion (suslinChildValues P s) by
      rw [baireImageScheme_children hs, ran_graph_eq_image]; rfl] at hxP
    obtain ⟨D, hD, hxD⟩ := mem_sUnion.mp hxP
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hD
    exact hn (mem_sUnion.mpr ⟨_, mem_image.mpr ⟨k, hk, rfl⟩,
      (hsel _ (finiteSequence_append_natural hs hk)).1 x hxD⟩)
  have hsmall : N (diff (value F empty) (ran f)) := by
    rw [← heA]
    apply hNsub (suslinRoot_diff_subset_spills hF')
    apply hNunion (atMostCountable_image (Or.inr finiteSequences_omega_countable) _)
    intro D hD
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hD
    exact hspill s hs
  have hroot : ran f ⊆ˢ value F empty := by
    rw [← heA]
    intro x hx
    obtain ⟨_, a, _, hax⟩ := mem_suslinOperation.mp hx
    have he : bairePrefix a empty = empty := by
      apply eq_empty
      intro p hp
      obtain ⟨_, i, _, _, hi⟩ := mem_sep.mp hp
      exact not_mem_empty i hi
    have h := hax empty empty_mem_omega
    rwa [he] at h
  have he : diff (value F empty) (diff (value F empty) (ran f)) = ran f := by
    apply ext
    intro x
    constructor
    · intro hx
      exact Classical.byContradiction (fun hn => (mem_diff.mp hx).2 (mem_diff.mpr ⟨(mem_diff.mp hx).1, hn⟩))
    · intro hx
      exact mem_diff.mpr ⟨hroot x hx, fun h => (mem_diff.mp h).2 hx⟩
  rw [← he]
  exact algebra_diff_mem hM.toIsSetAlgebra (function_value_mem hF empty_mem_finiteSequences_omega) (hN hsmall)

end Jech.Chapter11
