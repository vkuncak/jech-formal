import Jech.Chapter04.HilbertCube
import Jech.Chapter10.MeasureContinuity
import Jech.Chapter10.MeasureArithmetic

/-!
# Finite rectangle weight bounds

Give each base set a nonnegative real weight. The sum seen at a point
retains the weights of the base sets containing it. If every point in
a finite-measure measurable set sees weight at least (t), then (t)
times that set's measure is at most the weighted sum of the measures
of its intersections with the base sets.

The proof splits the measurable set by the last base set. On one
piece this last weight can be subtracted from the threshold. On the
other piece it contributes zero. Finite additivity combines the two
estimates. Allowing signed intermediate thresholds makes the induction
work even when the last weight exceeds the threshold.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter10

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, countable rectangle argument for Lemma 11.12, p. 148.
**Definition:** Keep a weight at a natural index if the base point belongs to that index's set, and use zero otherwise.
**Rationale:** These weights bound the measure of a section of the union of rectangles.
**Formalization:** The natural-indexed weight sequence is an actual graph. -/
noncomputable def rectangleRowWeights (H W x : V) : V := by
  classical
  exact graph omega (fun i => if x ∈ˢ value H i then value W i else realZero)

/-- **Source:** Jech, finite rectangle estimate for Lemma 11.12, p. 148.
**Definition:** The localized cost at an index is the weight times the measure of its base intersected with a specified set.
**Rationale:** Splitting the specified set separates its contribution into the costs of the two pieces.
**Formalization:** The costs form an internal sequence. -/
noncomputable def rectangleLocalCosts (m H W E : V) : V :=
  graph omega (fun i => realMul (value m (inter E (value H i))) (value W i))

private theorem measure_diff_mem {m M X A B : V} (hm : IsMeasureOn m M X)
    (hA : A ∈ˢ M) (hB : B ∈ˢ M) : diff A B ∈ˢ M := by
  have hAlg := hm.sigmaAlgebra.toIsSetAlgebra
  have he : diff A B = inter A (diff X B) := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨hxA, hxB⟩ := mem_diff.mp hx
      exact mem_inter.mpr ⟨hxA, mem_diff.mpr ⟨hAlg.member_subset hA x hxA, hxB⟩⟩
    · intro hx
      obtain ⟨hxA, hxD⟩ := mem_inter.mp hx
      exact mem_diff.mpr ⟨hxA, (mem_diff.mp hxD).2⟩
  rw [he]
  exact hAlg.inter_mem hA (hAlg.complement_mem hB)

private theorem measure_split_inter_diff {m M X A B : V} (hm : IsMeasureOn m M X)
    (hA : A ∈ˢ M) (hB : B ∈ˢ M) :
    value m A = realAdd (value m (inter A B)) (value m (diff A B)) := by
  classical
  have he : binUnion (inter A B) (diff A B) = A := by
    apply ext
    intro x
    constructor
    · intro hx
      exact (mem_binUnion.mp hx).elim (fun h => (mem_inter.mp h).1) (fun h => (mem_diff.mp h).1)
    · intro hx
      by_cases hxb : x ∈ˢ B
      · exact mem_binUnion.mpr (Or.inl (mem_inter.mpr ⟨hx, hxb⟩))
      · exact mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨hx, hxb⟩))
  have h := measure_binary_add hm (hm.sigmaAlgebra.toIsSetAlgebra.inter_mem hA hB)
    (measure_diff_mem hm hA hB) (fun _ hxI hxD => (mem_diff.mp hxD).2 (mem_inter.mp hxI).2)
  rw [he] at h
  exact h

private theorem finite_measure_of_subset {m M X A E : V} (hm : IsMeasureOn m M X)
    (hA : A ∈ˢ M) (hE : E ∈ˢ M) (hf : value m E ∈ˢ realSet) (hAE : A ⊆ˢ E) :
    value m A ∈ˢ realSet :=
  enn_finite_of_subset_real (function_value_mem hm.function hA) hf (measure_monotone hm hA hE hAE)

private theorem partial_congr {f g n : V} (hn : n ∈ˢ (omega : V))
    (h : ∀ i, i ∈ˢ (omega : V) → value f i = value g i) :
    ennPartialSum f n = ennPartialSum g n := by
  apply natural_induction (fun n => ennPartialSum f n = ennPartialSum g n) _ _ hn
  · rw [ennPartialSum_zero, ennPartialSum_zero]
  · intro n hn ih
    rw [ennPartialSum_succ f hn, ennPartialSum_succ g hn, ih, h n hn]

private theorem row_partial_real {H W x n : V} (hW : IsFunctionFrom W omega realSet)
    (hn : n ∈ˢ (omega : V)) : ennPartialSum (rectangleRowWeights H W x) n ∈ˢ realSet := by
  classical
  apply natural_induction (fun n => ennPartialSum (rectangleRowWeights H W x) n ∈ˢ realSet) _ _ hn
  · rw [ennPartialSum_zero]
    exact real_zero_one_mem.1
  · intro i hi ih
    rw [ennPartialSum_succ _ hi, rectangleRowWeights, value_graph_on _ _ hi]
    apply realAdd_mem_realSet ih
    by_cases h : x ∈ˢ value H i
    · rw [ite_eq_left h]
      exact function_value_mem hW hi
    · rw [ite_eq_right h]
      exact real_zero_one_mem.1

private theorem localCosts_split {m M X H W E U n : V} (hm : IsMeasureOn m M X)
    (hH : IsFunctionFrom H omega M) (hW : IsFunctionFrom W omega realSet)
    (hE : E ∈ˢ M) (hU : U ∈ˢ M) (hfinite : value m E ∈ˢ realSet)
    (hn : n ∈ˢ (omega : V)) :
    ennPartialSum (rectangleLocalCosts m H W E) n =
      realAdd (ennPartialSum (rectangleLocalCosts m H W (inter E U)) n)
        (ennPartialSum (rectangleLocalCosts m H W (diff E U)) n) := by
  let P := inter E U
  let N := diff E U
  let C := rectangleLocalCosts m H W
  change ennPartialSum (C E) n = ennAdd (ennPartialSum (C P) n) (ennPartialSum (C N) n)
  rw [← ennPartialSum_add (f := C P) (g := C N) hn]
  apply partial_congr hn
  intro i hi
  have hAlg := hm.sigmaAlgebra.toIsSetAlgebra
  have hI := function_value_mem hH hi
  have hEI := hAlg.inter_mem hE hI
  have hIw := function_value_mem hW hi
  have hP : inter P (value H i) = inter (inter E (value H i)) U := by
    apply ext
    intro x
    constructor
    · rintro h
      let h₁ := mem_inter.mp h
      let h₂ := mem_inter.mp h₁.1
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨h₂.1, h₁.2⟩, h₂.2⟩
    · rintro h
      let h₁ := mem_inter.mp h
      let h₂ := mem_inter.mp h₁.1
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨h₂.1, h₁.2⟩, h₂.2⟩
  have hN : inter N (value H i) = diff (inter E (value H i)) U := by
    apply ext
    intro x
    constructor
    · intro h
      obtain ⟨hx, hi⟩ := mem_inter.mp h
      obtain ⟨he, hu⟩ := mem_diff.mp hx
      exact mem_diff.mpr ⟨mem_inter.mpr ⟨he, hi⟩, hu⟩
    · intro h
      obtain ⟨hx, hu⟩ := mem_diff.mp h
      obtain ⟨he, hi⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨mem_diff.mpr ⟨he, hu⟩, hi⟩
  have hpf := finite_measure_of_subset hm (hAlg.inter_mem (hAlg.inter_mem hE hU) hI) hE hfinite
    (Subset.trans (inter_subset_left _ _) (inter_subset_left _ _))
  have hnf := finite_measure_of_subset hm (hAlg.inter_mem (measure_diff_mem hm hE hU) hI) hE hfinite
    (Subset.trans (inter_subset_left _ _) sep_subset)
  change value (C E) i = value (ennSequenceAdd (C P) (C N)) i
  simp only [C, rectangleLocalCosts, ennSequenceAdd, value_graph_on _ _ hi]
  rw [measure_split_inter_diff hm hEI hU, ← hP, ← hN, realMul_add_left hpf hnf hIw]
  rfl

/-- **Source:** Jech, finite weight estimate for the Fubini null-section lemma, p. 148.
**Statement:** If every point of a finite-measure measurable set sees at least a given weight
in a finite prefix of a rectangle cover, that threshold times its measure is bounded by the localized cost.
**Proof:** Split by the last base set, subtract its weight on the piece that receives it,
then combine the two bounds by finite additivity and distributivity.
**Formalization:** The finite length and all measure, weight and cost values are internal sets. -/
theorem rectangle_finite_weight_bound {m M X H W E t n : V} (hm : IsMeasureOn m M X)
    (hH : IsFunctionFrom H omega M) (hW : IsFunctionFrom W omega realSet)
    (hn : n ∈ˢ (omega : V)) (hE : E ∈ˢ M) (hfinite : value m E ∈ˢ realSet)
    (ht : t ∈ˢ realSet) (hpoint : ∀ x, x ∈ˢ E → t ⊆ˢ ennPartialSum (rectangleRowWeights H W x) n) :
    realMul t (value m E) ⊆ˢ ennPartialSum (rectangleLocalCosts m H W E) n := by
  classical
  let P := fun n => ∀ E t, E ∈ˢ M → value m E ∈ˢ realSet → t ∈ˢ realSet →
    (∀ x, x ∈ˢ E → t ⊆ˢ ennPartialSum (rectangleRowWeights H W x) n) →
    realMul t (value m E) ⊆ˢ ennPartialSum (rectangleLocalCosts m H W E) n
  suffices h : P n from h E t hE hfinite ht hpoint
  apply natural_induction P _ _ hn
  · intro E t hE hf ht hrow
    rw [ennPartialSum_zero]
    by_cases he : E = empty
    · rw [he, hm.empty_eq, realMul_zero ht]
      exact Subset.refl _
    · obtain ⟨x, hx⟩ : ∃ x, x ∈ˢ E := Classical.byContradiction
        (fun h => he (eq_empty (fun x hx => h ⟨x, hx⟩)))
      have h := hrow x hx
      rw [ennPartialSum_zero] at h
      have hm0 := enn_nonnegative (function_value_mem hm.function hE)
      have hbound := realMul_mono_left_of_nonneg hf ht real_zero_one_mem.1 hm0 h
      rwa [realMul_comm hf ht, realMul_zero hf] at hbound
  · intro n hn ih E t hE hf ht hrow
    let U := value H n
    let w := value W n
    let A := inter E U
    let B := diff E U
    have hU := function_value_mem hH hn
    have hw := function_value_mem hW hn
    have hAlg := hm.sigmaAlgebra.toIsSetAlgebra
    have hA := hAlg.inter_mem hE hU
    have hB := measure_diff_mem hm hE hU
    have ha := finite_measure_of_subset hm hA hE hf (inter_subset_left _ _)
    have hb := finite_measure_of_subset hm hB hE hf sep_subset
    have htw := realSub_mem_realSet ht hw
    have hP : realMul (realSub t w) (value m A) ⊆ˢ ennPartialSum (rectangleLocalCosts m H W A) n := by
      apply ih A (realSub t w) hA ha htw
      intro x hx
      have h : t ⊆ˢ ennPartialSum (rectangleRowWeights H W x) (vsucc n) := hrow x (mem_inter.mp hx).1
      rw [ennPartialSum_succ _ hn, rectangleRowWeights, value_graph_on _ _ hn, ite_eq_left (mem_inter.mp hx).2] at h
      apply (realAdd_subset_iff htw (row_partial_real hW hn) hw).mp
      rw [realSub_add_cancel ht hw]
      exact h
    have hN : realMul t (value m B) ⊆ˢ ennPartialSum (rectangleLocalCosts m H W B) n := by
      apply ih B t hB hb ht
      intro x hx
      have h := hrow x (mem_diff.mp hx).1
      rw [ennPartialSum_succ _ hn, rectangleRowWeights, value_graph_on _ _ hn, ite_eq_right (mem_diff.mp hx).2]
        at h
      change t ⊆ˢ realAdd (ennPartialSum (rectangleRowWeights H W x) n) realZero at h
      rwa [realAdd_zero (row_partial_real hW hn)] at h
    have hPA : realAdd (realMul (realSub t w) (value m A)) (realMul (value m A) w) = realMul t (value m A) := by
      rw [realMul_comm ha hw, ← realMul_add_left htw hw ha, realSub_add_cancel ht hw]
    have hnew := ennAdd_mono (ennAdd_mono hP (Subset.refl (realMul (value m A) w))) hN
    change realAdd (realAdd (realMul (realSub t w) (value m A)) (realMul (value m A) w))
      (realMul t (value m B)) ⊆ˢ
      realAdd (realAdd (ennPartialSum (rectangleLocalCosts m H W A) n) (realMul (value m A) w))
        (ennPartialSum (rectangleLocalCosts m H W B) n) at hnew
    rw [hPA, ← realMul_add ht ha hb, ← measure_split_inter_diff hm hE hU] at hnew
    rw [realAdd_assoc, realAdd_comm (realMul (value m A) w),
      ← realAdd_assoc, ← localCosts_split hm hH hW hE hU hf hn] at hnew
    rw [ennPartialSum_succ _ hn, rectangleLocalCosts, value_graph_on _ _ hn]
    exact hnew

private noncomputable def prefixSupport (H n : V) : V := sUnion (image (value H) n)

private theorem support_succ (H n : V) :
    prefixSupport H (vsucc n) = binUnion (prefixSupport H n) (value H n) := by
  apply ext
  intro x
  constructor
  · intro h
    obtain ⟨D, hD, hx⟩ := mem_sUnion.mp h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hD
    rcases mem_vsucc.mp hi with hi' | rfl
    · exact mem_binUnion.mpr (Or.inl (mem_sUnion.mpr ⟨_, mem_image.mpr ⟨i, hi', rfl⟩, hx⟩))
    · exact mem_binUnion.mpr (Or.inr hx)
  · intro h
    rcases mem_binUnion.mp h with h | h
    · obtain ⟨D, hD, hx⟩ := mem_sUnion.mp h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hD
      exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨i, mem_vsucc.mpr (Or.inl hi), rfl⟩, hx⟩
    · exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨n, self_mem_vsucc n, rfl⟩, h⟩

private theorem support_finite_measure {m M X H n : V} (hm : IsMeasureOn m M X)
    (hH : IsFunctionFrom H omega M) (hHfin : ∀ i, i ∈ˢ (omega : V) → value m (value H i) ∈ˢ realSet)
    (hn : n ∈ˢ (omega : V)) : prefixSupport H n ∈ˢ M ∧ value m (prefixSupport H n) ∈ˢ realSet := by
  classical
  have hAlg := hm.sigmaAlgebra.toIsSetAlgebra
  apply natural_induction (fun n => prefixSupport H n ∈ˢ M ∧ value m (prefixSupport H n) ∈ˢ realSet) _ _ hn
  · have he : prefixSupport H (empty : V) = empty := by
      apply eq_empty
      intro x hx
      obtain ⟨D, hD, _⟩ := mem_sUnion.mp hx
      obtain ⟨n, hn, _⟩ := mem_image.mp hD
      exact not_mem_empty n hn
    rw [he, hm.empty_eq]
    exact ⟨hAlg.empty_mem, real_zero_one_mem.1⟩
  · intro n hn ih
    rw [support_succ]
    have hHn := function_value_mem hH hn
    have hD := measure_diff_mem hm hHn ih.1
    have hd := finite_measure_of_subset hm hD hHn (hHfin n hn) sep_subset
    have he : binUnion (prefixSupport H n) (value H n) =
        binUnion (prefixSupport H n) (diff (value H n) (prefixSupport H n)) := by
      apply ext
      intro x
      constructor
      · intro hx
        rcases mem_binUnion.mp hx with h | h
        · exact mem_binUnion.mpr (Or.inl h)
        · by_cases hs : x ∈ˢ prefixSupport H n
          · exact mem_binUnion.mpr (Or.inl hs)
          · exact mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨h, hs⟩))
      · intro hx
        exact mem_binUnion.mpr ((mem_binUnion.mp hx).imp_right (fun h => (mem_diff.mp h).1))
    refine ⟨hAlg.union_mem ih.1 hHn, ?_⟩
    rw [he, measure_binary_add hm ih.1 hD (fun _ hA hB => (mem_diff.mp hB).2 hA)]
    exact realAdd_mem_realSet ih.2 hd

private theorem outside_support_weight_zero {H W n x : V} (hn : n ∈ˢ (omega : V))
    (hx : ¬ x ∈ˢ prefixSupport H n) : ennPartialSum (rectangleRowWeights H W x) n = realZero := by
  classical
  apply natural_induction (fun n => (¬ x ∈ˢ prefixSupport H n) →
    ennPartialSum (rectangleRowWeights H W x) n = realZero) _ _ hn hx
  · intro _
    exact ennPartialSum_zero _
  · intro n hn ih h
    rw [support_succ] at h
    have h₁ : ¬ x ∈ˢ prefixSupport H n := fun hx => h (mem_binUnion.mpr (Or.inl hx))
    have h₂ : ¬ x ∈ˢ value H n := fun hx => h (mem_binUnion.mpr (Or.inr hx))
    rw [ennPartialSum_succ _ hn, ih h₁, rectangleRowWeights, value_graph_on _ _ hn,
      ite_eq_right h₂, ennAdd_zero realZero_mem_ennrealSet]

private noncomputable def prefixThreshold (X H W t n : V) : V :=
  sep X (fun x => RealLT t (ennPartialSum (rectangleRowWeights H W x) n))

private theorem prefixThreshold_measurable {m M X H W n t : V} (hm : IsMeasureOn m M X)
    (hH : IsFunctionFrom H omega M) (hW : IsFunctionFrom W omega realSet)
    (hn : n ∈ˢ (omega : V)) (ht : t ∈ˢ realSet) :
    prefixThreshold X H W t n ∈ˢ M := by
  classical
  have hAlg := hm.sigmaAlgebra.toIsSetAlgebra
  apply natural_induction (fun n => ∀ t, t ∈ˢ (realSet : V) → prefixThreshold X H W t n ∈ˢ M) _ _ hn t ht
  · intro t _
    by_cases ht : RealLT t (realZero : V)
    · have he : prefixThreshold X H W t empty = X := by
        apply ext
        intro x
        rw [prefixThreshold, mem_sep, ennPartialSum_zero]
        exact ⟨And.left, fun hx => ⟨hx, ht⟩⟩
      rw [he]
      exact hAlg.whole_mem
    · have he : prefixThreshold X H W t empty = empty := by
        apply eq_empty
        intro x hx
        have h : RealLT t (ennPartialSum (rectangleRowWeights H W x) empty) := (mem_sep.mp hx).2
        rw [ennPartialSum_zero] at h
        exact ht h
      rw [he]
      exact hAlg.empty_mem
  · intro n hn ih t ht
    let U := value H n
    let w := value W n
    have hU := function_value_mem hH hn
    have hw := function_value_mem hW hn
    have he : prefixThreshold X H W t (vsucc n) =
        binUnion (inter (prefixThreshold X H W (realSub t w) n) U)
          (diff (prefixThreshold X H W t n) U) := by
      apply ext
      intro x
      have hS : ennPartialSum (rectangleRowWeights H W x) n ∈ˢ realSet := row_partial_real hW hn
      have htw := realSub_mem_realSet ht hw
      have hz : ennPartialSum (rectangleRowWeights H W x) (vsucc n) =
          realAdd (ennPartialSum (rectangleRowWeights H W x) n)
            (if x ∈ˢ U then w else realZero) := by
        rw [ennPartialSum_succ _ hn, rectangleRowWeights, value_graph_on _ _ hn]
        rfl
      have hshift : RealLT t (realAdd (ennPartialSum (rectangleRowWeights H W x) n) w) ↔
          RealLT (realSub t w) (ennPartialSum (rectangleRowWeights H W x) n) := by
        rw [← realAdd_lt_iff htw hS hw, realSub_add_cancel ht hw]
      by_cases hx : x ∈ˢ U
      · rw [ite_eq_left hx] at hz
        simp only [prefixThreshold, mem_sep, mem_binUnion, mem_inter, mem_diff,
          hz, hshift, hx, and_true, not_true_eq_false, and_false, or_false]
      · rw [ite_eq_right hx, realAdd_zero hS] at hz
        simp only [prefixThreshold, mem_sep, mem_binUnion, mem_inter, mem_diff,
          hz, hx, and_false, false_or, not_false_eq_true, and_true]
    rw [he]
    exact hAlg.union_mem (hAlg.inter_mem (ih _ (realSub_mem_realSet ht hw)) hU) (measure_diff_mem hm (ih _ ht) hU)

private theorem rowWeights_function {H W x : V} (hW : IsFunctionFrom W omega realSet)
    (hW0 : ∀ i, i ∈ˢ (omega : V) → realZero ⊆ˢ value W i) :
    IsFunctionFrom (rectangleRowWeights H W x) omega ennrealSet := by
  classical
  apply graph_isFunctionFrom
  intro i hi
  by_cases h : x ∈ˢ value H i
  · rw [ite_eq_left h]
    exact mem_ennrealSet.mpr (Or.inl ⟨function_value_mem hW hi, hW0 i hi⟩)
  · rw [ite_eq_right h]
    exact realZero_mem_ennrealSet

/-- **Source:** Jech, countable rectangle argument for Lemma 11.12, p. 148.
**Definition:** Take all base points for which the sum of the retained rectangle weights exceeds a prescribed threshold.
**Rationale:** The set detects where the section estimate can exceed that positive threshold.
**Formalization:** Separation is bounded by the actual base carrier. -/
noncomputable def rectangleSeriesThreshold (X H W t : V) : V :=
  sep X (fun x => RealLT t (ennSum (rectangleRowWeights H W x)))

private theorem threshold_eq_union {X H W t : V} (hW : IsFunctionFrom W omega realSet)
    (ht : t ∈ˢ realSet) (ht0 : RealLT realZero t) :
    rectangleSeriesThreshold X H W t = sUnion (ran (graph omega (prefixThreshold X H W t))) := by
  classical
  rw [ran_graph_eq_image]
  apply ext
  intro x
  constructor
  · intro hx
    have hX := (mem_sep.mp hx).1
    have h := (mem_sep.mp hx).2
    have hex : ∃ n, n ∈ˢ (omega : V) ∧ ¬ ennPartialSum (rectangleRowWeights H W x) n ⊆ˢ t := by
      apply Classical.byContradiction
      intro hnone
      apply h.2
      apply Subset.antisymm h.1
      apply (ennSum_subset_iff (mem_ennrealSet.mpr (Or.inl ⟨ht, ht0.1⟩))).mpr
      intro n hn
      exact Classical.byContradiction (fun h => hnone ⟨n, hn, h⟩)
    obtain ⟨n, hn, hnt⟩ := hex
    have hp := row_partial_real (H := H) (x := x) hW hn
    have hlt : RealLT t (ennPartialSum (rectangleRowWeights H W x) n) := by
      rcases (mem_realSet.mp ht).subset_total rational_linearOrder (mem_realSet.mp hp) with hs | hs
      · exact ⟨hs, fun he => hnt (he ▸ Subset.refl t)⟩
      · exact (hnt hs).elim
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨n, hn, rfl⟩, mem_sep.mpr ⟨hX, hlt⟩⟩
  · intro hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion.mp hx
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hD
    have h := (mem_sep.mp hxD).2
    have hle := ennPartialSum_subset_sum (f := rectangleRowWeights H W x) hn
    exact mem_sep.mpr ⟨(mem_sep.mp hxD).1, Subset.trans h.1 hle,
      fun he => h.2 (Subset.antisymm h.1 (he.symm ▸ hle))⟩

/-- **Source:** Jech, countable rectangle estimate in Lemma 11.12, p. 148.
**Statement:** If the total rectangle cost is at most a positive threshold times (c),
then the measurable set of base points seeing more than that threshold has measure at most (c).
**Proof:** Apply the finite weight bound to each finite-prefix threshold, then pass to its increasing union.
**Formalization:** The weight, cost and threshold sequences are internal omega-indexed graphs. -/
theorem rectangle_countable_threshold_bound {m M X H W C t c : V}
    (hm : IsMeasureOn m M X) (hH : IsFunctionFrom H omega M)
    (hHfin : ∀ i, i ∈ˢ (omega : V) → value m (value H i) ∈ˢ realSet)
    (hW : IsFunctionFrom W omega realSet) (hW0 : ∀ i, i ∈ˢ (omega : V) → realZero ⊆ˢ value W i)
    (hC : ∀ i, i ∈ˢ (omega : V) → realMul (value m (value H i)) (value W i) ⊆ˢ value C i)
    (ht : t ∈ˢ realSet) (ht0 : RealLT realZero t) (hc : c ∈ˢ realSet) (hc0 : realZero ⊆ˢ c)
    (hbudget : ennSum C ⊆ˢ realMul t c) :
    rectangleSeriesThreshold X H W t ∈ˢ M ∧ value m (rectangleSeriesThreshold X H W t) ⊆ˢ c := by
  let F := graph (omega : V) (prefixThreshold X H W t)
  have hF : IsFunctionFrom F omega M := graph_isFunctionFrom (fun n hn => prefixThreshold_measurable hm hH hW hn ht)
  have he : rectangleSeriesThreshold X H W t = sUnion (ran F) := threshold_eq_union hW ht ht0
  rw [he]
  refine ⟨hm.sigmaAlgebra.countable_union_mem F hF, ?_⟩
  apply measure_increasing_union_le hm hF (mem_ennrealSet.mpr (Or.inl ⟨hc, hc0⟩))
  · intro n hn i hi x hxi
    have hi' : i ∈ˢ (omega : V) := ordinal_omega.transitive _ _ hn hi
    rw [value_graph_on _ _ hn]
    rw [value_graph_on _ _ hi'] at hxi
    have h := (mem_sep.mp hxi).2
    have hmono := ennPartialSum_mono (rowWeights_function (H := H) (x := x) hW hW0) hi' hn
      ((ordinal_natural hn).subset_of_mem hi)
    exact mem_sep.mpr ⟨(mem_sep.mp hxi).1, Subset.trans h.1 hmono,
      fun he => h.2 (Subset.antisymm h.1 (he.symm ▸ hmono))⟩
  · intro n hn
    rw [value_graph_on _ _ hn]
    let E := prefixThreshold X H W t n
    have hE : E ∈ˢ M := prefixThreshold_measurable hm hH hW hn ht
    obtain ⟨hS, hfin⟩ := support_finite_measure hm hH hHfin hn
    have hsub : E ⊆ˢ prefixSupport H n := by
      intro x hx
      apply Classical.byContradiction
      intro h
      have hlt := (mem_sep.mp hx).2
      rw [outside_support_weight_zero (W := W) hn h] at hlt
      exact ht0.2 (Subset.antisymm ht0.1 hlt.1)
    have hEf := finite_measure_of_subset hm hE hS hfin hsub
    have hweight := rectangle_finite_weight_bound hm hH hW hn hE hEf ht (fun _ hx => (mem_sep.mp hx).2.1)
    have hcost : ennPartialSum (rectangleLocalCosts m H W E) n ⊆ˢ ennPartialSum C n := by
      apply ennPartialSum_mono_values _ hn
      intro i hi
      rw [rectangleLocalCosts, value_graph_on _ _ hi]
      have hI := function_value_mem hH hi
      have hEI := hm.sigmaAlgebra.toIsSetAlgebra.inter_mem hE hI
      have hEfI := finite_measure_of_subset hm hEI hE hEf (inter_subset_left _ _)
      have hWi := function_value_mem hW hi
      have hIh := hHfin i hi
      have hle := measure_monotone hm hEI hI (inter_subset_right _ _)
      have hmul := realMul_mono_left_of_nonneg hWi hEfI hIh (hW0 i hi) hle
      rw [realMul_comm hWi hEfI, realMul_comm hWi hIh] at hmul
      exact Subset.trans hmul (hC i hi)
    have hgoal := Subset.trans hweight (Subset.trans hcost (Subset.trans (ennPartialSum_subset_sum hn) hbudget))
    rcases (mem_realSet.mp hEf).subset_total rational_linearOrder (mem_realSet.mp hc) with h | h
    · exact h
    · by_cases heq : c = value m E
      · exact heq ▸ Subset.refl _
      · have hlt := (realMul_lt_mul_left_iff ht hc hEf ht0).mpr ⟨h, heq⟩
        exact (hlt.2 (Subset.antisymm hlt.1 hgoal)).elim

end Jech.Chapter11
