import Jech.Chapter07.FiniteBooleanSplitting

/-!
# Extending a finite Boolean isomorphism

The separate target pieces selected above have a finite sum $v$.
Different old atoms have disjoint images, so meeting $v$ with the
image of an old atom recovers exactly its selected piece. This
recovers both empty and full intersection patterns.

Every old element is the sum of the old atoms below it. Distributing
a meet through this finite sum shows that its intersection with $u$
vanishes exactly when its image's intersection with $v$ vanishes.
The same holds for the complements of $u$ and $v$. These two tests
provide both the admissibility needed for the one-generator
homomorphism and the zero-reflection needed for injectivity.

<details class="proof" markdown="1">
<summary>Why the extension loses no information</summary>

Write a new source element as $[a,b]_u$. Its image is
$[f(a),f(b)]_v$. If that image is zero, both pieces of this
join are zero. The two intersection tests imply $u\cdot a=0$
and $(-u)\cdot b=0$, hence the original element is zero.
A Boolean homomorphism reflecting zero is injective, because
the symmetric difference of two elements with equal images
must then be zero.

The enlarged source is finite: it is the image of the finite
set of coefficient pairs from the old algebra. Its actual
range is therefore another finite subalgebra. Thus adjoining
one prescribed source element produces another finite partial
isomorphism, with every old graph pair retained.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {A B b0 b1 C c0 c1 : V}
variable {bj bm cj cm : V → V → V} {bn cn : V → V}
variable {hB : IsBooleanAlgebraOn B b0 b1 bj bm bn}
variable {hC : IsBooleanAlgebraOn C c0 c1 cj cm cn}

/-- **Source:** Jech, Chapter 7, finite intersection tests in Exercise 7.22, p.87.
**Statement:** A meet with an existing supremum is zero exactly when its meet with every summand is zero.
**Proof:** Use monotonicity for one direction and distribution with the supremum's universal property for the other.
**Formalization:** This holds for every existing supremum, including the empty one. -/
theorem IsBooleanSupremum.meet_eq_zero_iff {F a x : V}
    (hs : IsBooleanSupremum hB F a) (hx : x ∈ˢ B) :
    bm x a = b0 ↔ ∀ p, p ∈ˢ F → bm x p = b0 := by
  constructor
  · intro he p hp
    apply (hB.le_zero_iff (hB.meet_closed hx (hs.1 p hp))).mp
    have hh := hB.meet_mono hx (hs.1 p hp) hx hs.2.1
      (hB.le_refl hx) (hs.2.2.1 p hp)
    exact he ▸ hh
  · intro h
    apply (hB.le_zero_iff (hB.meet_closed hx hs.2.1)).mp
    apply (hs.meet_left hx).2.2.2 b0 hB.zero_mem
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    rw [h p hp]
    exact hB.le_refl hB.zero_mem

/-- **Source:** Jech, Chapter 7, lifting atom patterns in Exercise 7.22, p.87.
**Statement:** Matching zero intersections on the finite old atoms matches zero intersections on every old element.
**Proof:** Reconstruct an old element from its atoms and distribute the respective meets through the corresponding finite sums.
**Formalization:** The image family and the source atom family are actual finite internal sets. -/
theorem finiteBooleanAtom_zero_test
    (hA : IsBooleanSubalgebra A B b0 b1 bj bm bn) (hfin : FiniteSet A)
    {f u v : V} (hf : IsBooleanEmbedding (hA.booleanAlgebra hB) hC f)
    (hu : u ∈ˢ B) (hv : v ∈ˢ C)
    (hpattern : ∀ p, IsBooleanAtom (hA.booleanAlgebra hB) p →
      (cm (value f p) v = c0 ↔ bm p u = b0)) {a : V} (ha : a ∈ˢ A) :
    cm (value f a) v = c0 ↔ bm a u = b0 := by
  let F := booleanAtomsBelow (hA.booleanAlgebra hB) a
  have hFfin : FiniteSet F := finiteSet_subset hfin (Subset.trans sep_subset sep_subset)
  have hsA := (finiteBooleanAlgebra_atomic (hB := hA.booleanAlgebra hB) hfin).atoms_dense.supremum_below ha
  have hsB := finiteSubalgebra_atomsBelow_supremum (hB := hB) hA hfin ha
  have hsC := hf.map_finite_supremum hFfin hsA
  rw [hC.meet_comm (function_value_mem hf.1.function ha) hv,
    hB.meet_comm (hA.subset a ha) hu,
    hsC.meet_eq_zero_iff hv, hsB.meet_eq_zero_iff hu]
  constructor
  · intro h p hp
    have hpa := mem_booleanAtoms.mp (mem_sep.mp hp).1
    have hh := h (value f p) (mem_image.mpr ⟨p, hp, rfl⟩)
    rw [hC.meet_comm hv (function_value_mem hf.1.function hpa.1)] at hh
    rw [hB.meet_comm hu (hA.subset p hpa.1)]
    exact (hpattern p hpa).mp hh
  · intro h z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    have hpa := mem_booleanAtoms.mp (mem_sep.mp hp).1
    rw [hC.meet_comm hv (function_value_mem hf.1.function hpa.1)]
    apply (hpattern p hpa).mpr
    rw [hB.meet_comm (hA.subset p hpa.1) hu]
    exact h p hp

/-- **Source:** Jech, Chapter 7, joining selected target pieces in Exercise 7.22, p.87.
**Statement:** There is a target element matching both intersection-zero patterns of a prescribed new source element.
**Proof:** Sum the selected finite pieces, recover each piece by projection onto its old atom image, and lift both atom tests to old elements.
**Formalization:** The proper pieces are specified by least indices in the supplied target enumeration; no countable selection principle occurs. -/
theorem finiteBooleanMatchingElement
    (hA : IsBooleanSubalgebra A B b0 b1 bj bm bn) (hfin : FiniteSet A)
    {f e u : V} (hf : IsBooleanEmbedding (hA.booleanAlgebra hB) hC f)
    (hatomless : IsAtomlessBooleanAlgebra hC) (he : IsFunctionOnto e omega C)
    (hu : u ∈ˢ B) :
    ∃ v, v ∈ˢ C ∧ ∀ a, a ∈ˢ A →
      (cm (value f a) v = c0 ↔ bm a u = b0) ∧
      (cm (value f a) (cn v) = c0 ↔ bm a (bn u) = b0) := by
  classical
  let P := booleanAtoms (hA.booleanAlgebra hB)
  let w := booleanAtomSplitValue b0 c0 bm cm cn e f u
  have hPfin : FiniteSet P := finiteSet_subset hfin sep_subset
  have hw : ∀ p, p ∈ˢ P → w p ∈ˢ C ∧ BooleanLE c0 cm cn (w p) (value f p) ∧
      (w p = c0 ↔ bm p u = b0) ∧ (w p = value f p ↔ bm p u = p) := by
    intro p hp
    exact booleanAtomSplitValue_spec (hB := hB) hA hf hatomless he (mem_booleanAtoms.mp hp)
  have hWC : image w P ⊆ˢ C := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    exact (hw p hp).1
  have hs := booleanSum_spec (finite_boolean_bounds hC (finiteSet_image hPfin w) hWC).1
  let v := booleanSum hC (image w P)
  have hv : v ∈ˢ C := hs.2.1
  have hproject : ∀ p, p ∈ˢ P → cm (value f p) v = w p := by
    intro p hp
    have hpA := mem_booleanAtoms.mp hp
    have hfp := function_value_mem hf.1.function hpA.1
    have hwp := hw p hp
    apply hC.le_antisymm (hC.meet_closed hfp hv) hwp.1
    · apply (hs.meet_left hfp).2.2.2 _ hwp.1
      intro z hz
      obtain ⟨qv, hqv, rfl⟩ := mem_image.mp hz
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hqv
      have hqA := mem_booleanAtoms.mp hq
      have hfq := function_value_mem hf.1.function hqA.1
      have hwq := hw q hq
      by_cases heqp : p = q
      · subst q
        rw [hC.meet_comm hfp hwp.1, (hC.le_iff_meet_eq hwp.1 hfp).mp hwp.2.1]
        exact hC.le_refl hwp.1
      · have hdis : cm (value f p) (value f q) = c0 := by
          rw [← hf.1.map_meet hpA.1 hqA.1, hpA.disjoint hqA heqp, hf.1.map_zero]
        have hle := hC.meet_mono hfp hwq.1 hfp hfq (hC.le_refl hfp) hwq.2.1
        have hz := (hC.le_zero_iff (hC.meet_closed hfp hwq.1)).mp (hdis ▸ hle)
        rw [hz]
        exact hC.zero_le hwp.1
    · exact hC.le_meet hwp.1 hfp hv hwp.2.1
        (hs.2.2.1 _ (mem_image.mpr ⟨p, hp, rfl⟩))
  have hpattern : ∀ p, IsBooleanAtom (hA.booleanAlgebra hB) p →
      (cm (value f p) v = c0 ↔ bm p u = b0) := by
    intro p hp
    rw [hproject p (mem_booleanAtoms.mpr hp)]
    exact (hw p (mem_booleanAtoms.mpr hp)).2.2.1
  have hnpattern : ∀ p, IsBooleanAtom (hA.booleanAlgebra hB) p →
      (cm (value f p) (cn v) = c0 ↔ bm p (bn u) = b0) := by
    intro p hp
    change BooleanLE c0 cm cn (value f p) v ↔ BooleanLE b0 bm bn p u
    rw [hC.le_iff_meet_eq (function_value_mem hf.1.function hp.1) hv,
      hB.le_iff_meet_eq (hA.subset p hp.1) hu, hproject p (mem_booleanAtoms.mpr hp)]
    exact (hw p (mem_booleanAtoms.mpr hp)).2.2.2
  exact ⟨v, hv, fun a ha =>
    ⟨finiteBooleanAtom_zero_test (hB := hB) hA hfin hf hu hv hpattern ha,
      finiteBooleanAtom_zero_test (hB := hB) hA hfin hf (hB.neg_closed hu) (hC.neg_closed hv) hnpattern ha⟩⟩

/-- **Source:** Jech, Chapter 7, finite extension principle for Exercise 7.22, p.87.
**Statement:** An embedding of a finite subalgebra into an enumerated atomless algebra extends to an embedding after adjoining any one source element.
**Proof:** Use the matching element for admissibility, apply the constructed one-generator homomorphism, and use the two zero tests to reflect zero.
**Formalization:** The enlarged actual carrier is finite and the original graph is a subset of the new graph.
**Axiom note:** No internal Choice principle is assumed. -/
theorem finiteBooleanEmbedding_extend
    (hA : IsBooleanSubalgebra A B b0 b1 bj bm bn) (hfin : FiniteSet A)
    {f e u : V} (hf : IsBooleanEmbedding (hA.booleanAlgebra hB) hC f)
    (hatomless : IsAtomlessBooleanAlgebra hC) (he : IsFunctionOnto e omega C)
    (hu : u ∈ˢ B) :
    ∃ g, IsBooleanEmbedding
      ((booleanAdjoin_isSubalgebra (hB := hB) hA hu).booleanAlgebra hB) hC g ∧
      f ⊆ˢ g ∧ FiniteSet (booleanAdjoin A bj bm bn u) := by
  obtain ⟨v, hv, htest⟩ := finiteBooleanMatchingElement (hB := hB) hA hfin hf hatomless he hu
  have hadm : IsAdmissibleBooleanImage hB hC A f u v := by
    refine ⟨hv, ?_, ?_⟩
    · intro a ha hau
      exact (htest a ha).2.mpr hau
    · intro a ha hua
      have hh : bm (bn a) u = b0 := (hB.meet_comm (hB.neg_closed (hA.subset a ha)) hu).trans hua
      have ht := (htest (bn a) (hA.neg_closed ha)).1.mpr hh
      rw [hf.1.map_neg ha, hC.meet_comm (hC.neg_closed (function_value_mem hf.1.function ha)) hv] at ht
      exact ht
  let g := booleanOneGeneratorExtension A bj bm bn cj cm cn f u v
  have hg := booleanOneGeneratorExtension_homomorphism (hB := hB) hA hf.1 hu hadm
  have hginj : IsInjective g := by
    apply hg.injective_of_zero_reflecting
    intro x hx hxzero
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_booleanAdjoin.mp hx
    rw [booleanOneGeneratorExtension_value (hB := hB) hA hf.1 hu hadm ha hb] at hxzero
    have hfa := function_value_mem hf.1.function ha
    have hfb := function_value_mem hf.1.function hb
    have hleft : cm v (value f a) = c0 := by
      have hh := hC.blend_left hv hfa hfb
      rw [hxzero, hC.meet_zero hv] at hh
      exact hh.symm
    have hright : cm (cn v) (value f b) = c0 := by
      have hh := hC.blend_right hv hfa hfb
      rw [hxzero, hC.meet_zero (hC.neg_closed hv)] at hh
      exact hh.symm
    rw [hC.meet_comm hv hfa] at hleft
    rw [hC.meet_comm (hC.neg_closed hv) hfb] at hright
    have hsa := (htest a ha).1.mp hleft
    have hsb := (htest b hb).2.mp hright
    rw [booleanBlend, hB.meet_comm hu (hA.subset a ha), hsa,
      hB.meet_comm (hB.neg_closed hu) (hA.subset b hb), hsb,
      hB.join_zero hB.zero_mem]
  exact ⟨g, ⟨hg, hginj⟩,
    booleanOneGeneratorExtension_extends (hB := hB) hA hf.1 hu hadm,
    finiteSet_image (finiteSet_subset
      (finiteSet_power (finiteSet_power (finiteSet_binUnion hfin hfin)))
      (prod_subset_doublePower A A)) _⟩

end Jech.Chapter07
