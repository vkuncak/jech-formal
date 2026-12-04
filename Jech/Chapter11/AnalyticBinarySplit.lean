import Jech.Chapter11.AnalyticTreeDerivative
import Jech.Chapter11.BorelSeparation

/-!
# Separating images of successor subtrees

A surviving node has two paths with distinct images. Disjoint open
neighborhoods of the two images pull back to open Baire sets. Extending
the node far enough along each of its two paths puts the corresponding
cylinders inside these preimages, giving proper extensions with disjoint
node images.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private theorem two_points_of_uncountable {A : V} (hA : UncountableSet A) :
    ∃ x, x ∈ˢ A ∧ ∃ y, y ∈ˢ A ∧ x ≠ y := by
  classical
  have hne : ∃ x, x ∈ˢ A := by
    apply Classical.byContradiction
    intro hn
    have he : A = empty := eq_empty (fun x hx => hn ⟨x, hx⟩)
    exact hA.1 (he.symm ▸ empty_finiteSet)
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, hx, ?_⟩
  apply Classical.byContradiction
  intro hn
  have hsub : A ⊆ˢ sing x := by
    intro y hy
    exact mem_sing.mpr (Classical.byContradiction (fun h => hn ⟨y, hy, Ne.symm h⟩))
  exact (uncountable_iff_not_atMostCountable.mp hA)
    (atMostCountable_subset (Or.inl (finiteSet_singleton x)) hsub)

private theorem prefix_subset_of_domain_subset {s a n : V}
    (hs : s ∈ˢ finiteSequences (omega : V)) (has : s ⊆ˢ a) (h : dom s ⊆ˢ n) :
    s ⊆ˢ bairePrefix a n := by
  obtain ⟨_, _, hsf⟩ := mem_finiteSequences.mp hs
  intro p hp
  obtain ⟨i, y, rfl⟩ := hsf.1.1 p hp
  exact kpair_mem_restrict.mpr ⟨has _ hp, h i (mem_dom.mpr ⟨y, hp⟩)⟩

private theorem analytic_extends_inside {f T TY X s a U : V}
    (hT : IsSequentialTree T) (hf : IsContinuousFrom f baireSpace baireTopology X TY)
    (hs : s ∈ˢ T) (ha : a ∈ˢ treePaths T) (has : s ⊆ˢ a) (hU : U ∈ˢ TY)
    (hfU : value f a ∈ˢ U) :
    ∃ t, t ∈ˢ T ∧ s ⊆ˢ t ∧ s ≠ t ∧ analyticNodeImage f T t ⊆ˢ U := by
  have hap := mem_treePaths.mp ha
  have hapre := (preimage_mem_iff hf.1).mpr ⟨hap.1, hfU⟩
  obtain ⟨n, hn, hpre⟩ := baire_open_prefix (hf.2 U hU) hapre
  obtain ⟨k, hk, hsk⟩ := mem_finiteSequences.mp (hT.subsets s hs)
  have hsk' : dom s = k := hsk.2.1
  have hLong : ∃ m, m ∈ˢ (omega : V) ∧ n ⊆ˢ m ∧ vsucc (dom s) ⊆ˢ m := by
    have hkm : vsucc (dom s) ∈ˢ (omega : V) := hsk'.symm ▸ vsucc_mem_omega hk
    rcases (ordinal_natural hn).subset_total (ordinal_natural hkm) with h | h
    · exact ⟨vsucc (dom s), hkm, h, Subset.refl _⟩
    · exact ⟨n, hn, Subset.refl _, h⟩
  obtain ⟨m, hm, hnm, hsm⟩ := hLong
  have hsDom : dom s ⊆ˢ m := Subset.trans (fun i hi => mem_vsucc.mpr (Or.inl hi)) hsm
  have hS : s ⊆ˢ bairePrefix a m := prefix_subset_of_domain_subset (hT.subsets s hs) has hsDom
  refine ⟨bairePrefix a m, hap.2 m hm, hS, ?_, ?_⟩
  · intro he
    have hd : dom s = m := (congrArg dom he).trans (bairePrefix_function hap.1 hm).2.1
    have hh := hsm _ (self_mem_vsucc (dom s))
    rw [← hd] at hh
    exact (hsk'.symm ▸ ordinal_natural hk : IsOrdinal (dom s)).not_mem_self hh
  · intro y hy
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    obtain ⟨hbB, hmb⟩ := mem_baireCylinder.mp (mem_inter.mp hb).2
    have hnm' : bairePrefix a n ⊆ˢ bairePrefix a m := by
      intro p hp
      obtain ⟨i, z, rfl⟩ := (bairePrefix_function hap.1 hn).1.1 p hp
      obtain ⟨hAZ, hi⟩ := kpair_mem_restrict.mp hp
      exact kpair_mem_restrict.mpr ⟨hAZ, hnm i hi⟩
    exact ((preimage_mem_iff hf.1).mp
      (hpre b (mem_baireCylinder.mpr ⟨hbB, Subset.trans hnm' hmb⟩))).2

/-- **Source:** Jech, the binary splitting in Theorem 11.18(iii), p. 152.
**Statement:** A tree node with uncountable image has two proper extensions in the tree with disjoint images.
**Proof:** Choose paths through the node with distinct images. Pull back disjoint Hausdorff neighborhoods, then extend the node inside each preimage.
**Formalization:** These extensions are finite graphs in the same sequential tree. -/
theorem analyticNode_exists_disjoint_extensions {f T TY X s : V}
    (hT : IsSequentialTree T) (hH : IsHausdorffSpace TY X)
    (hf : IsContinuousFrom f baireSpace baireTopology X TY)
    (hs : s ∈ˢ T) (hlarge : UncountableSet (analyticNodeImage f T s)) :
    ∃ t u, t ∈ˢ T ∧ u ∈ˢ T ∧ s ⊆ˢ t ∧ s ⊆ˢ u ∧ s ≠ t ∧ s ≠ u ∧
      DisjointSets (analyticNodeImage f T t) (analyticNodeImage f T u) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := two_points_of_uncountable hlarge
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  obtain ⟨haB, has⟩ := mem_baireCylinder.mp (mem_inter.mp ha).2
  obtain ⟨hbB, hbs⟩ := mem_baireCylinder.mp (mem_inter.mp hb).2
  obtain ⟨U, W, hU, hW, hxU, hyW, he⟩ := hH _ (function_value_mem hf.1 haB)
    _ (function_value_mem hf.1 hbB) hxy
  obtain ⟨t, ht, hst, hneT, hiT⟩ :=
    analytic_extends_inside hT hf hs (mem_inter.mp ha).1 has hU hxU
  obtain ⟨u, hu, hsu, hneU, hiU⟩ :=
    analytic_extends_inside hT hf hs (mem_inter.mp hb).1 hbs hW hyW
  exact ⟨t, u, ht, hu, hst, hsu, hneT, hneU,
    fun z hzT hzU => not_mem_empty z (he ▸ mem_inter.mpr ⟨hiT z hzT, hiU z hzU⟩)⟩

end Jech.Chapter11
