import Jech.Chapter11.PlaneOuterMeasure
import Jech.Chapter10.PositiveSeriesScaling

/-!
# Product bounds by countable interval covers

Cover each coordinate set by half-open intervals. For one interval in
the first cover, the intervals of the second cover bound the strip's
outer area by its width times their total length. Summing the strips
bounds the entire product by the product of the two cover costs.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter10

universe u
variable {V : Type u} [SetTheory V]
variable {A B F G : V}

private theorem cover_costSequence_function {F : V}
    (hF : IsFunctionFrom F omega lebesgueIntervalCodes) :
    IsFunctionFrom (graph omega (fun i => value lebesgueCoverCosts (value F i))) omega ennrealSet :=
  graph_isFunctionFrom (fun _ hi => function_value_mem lebesgueCoverCosts_function (function_value_mem hF hi))

private theorem scaled_cover_subadd {m X Z F q : V} (hm : IsOuterMeasure m X)
    (hF : IsFunctionFrom F omega lebesgueIntervalCodes)
    (hfin : coverCost lebesgueCoverCosts F ∈ˢ (realSet : V))
    (hq : q ∈ˢ (realSet : V)) (hq0 : realZero ⊆ˢ q)
    (Q : V → V) (hQ : ∀ i, i ∈ˢ (omega : V) → Q i ⊆ˢ X)
    (hZ : Z ⊆ˢ X) (hcov : Z ⊆ˢ sUnion (image Q omega))
    (hcost : ∀ i, i ∈ˢ (omega : V) →
      value m (Q i) ⊆ˢ realMul q (value lebesgueCoverCosts (value F i))) :
    value m Z ⊆ˢ realMul q (coverCost lebesgueCoverCosts F) := by
  let E := graph omega Q
  let T := graph omega (fun i => value lebesgueCoverCosts (value F i))
  have hE : IsFunctionFrom E omega (power X) := graph_isFunctionFrom (fun i hi => mem_power.mpr (hQ i hi))
  have he : sUnion (ran E) = sUnion (image Q omega) := congrArg sUnion (ran_graph_eq_image _ _)
  have hEX : sUnion (ran E) ⊆ˢ X := by
    intro x hx
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
    exact mem_power.mp (hE.2.2 U hU) x hxU
  have hsub := hm.monotone _ _ hZ hEX (he.symm ▸ hcov)
  apply Subset.trans hsub
  apply Subset.trans (hm.countable_subadd E hE)
  apply Subset.trans ?_ (realScaledSequence_sum_le hq hq0 (cover_costSequence_function hF) hfin)
  apply ennSum_mono (realScaledSequence_function hq hq0 (cover_costSequence_function hF) hfin)
  intro i hi
  rw [value_graph_on _ _ hi, realScaledSequence_value hi]
  change value m (value (graph omega Q) i) ⊆ˢ realMul q (value (graph omega _) i)
  rw [value_graph_on _ _ hi, value_graph_on _ _ hi]
  exact hcost i hi

/-- **Source:** Jech, Chapter 11, rectangular product bound for Lemma 11.12, p.148.
**Statement:** The outer area of a product is bounded by the product of the costs of two finite-cost interval covers of its factors.
**Proof:** Apply countable subadditivity first along the vertical cover of each strip and then along the horizontal cover. The scalar factors are moved outside the nonnegative sums.
**Formalization:** Both covers are actual omega-domain functions and each rectangular term uses the assigned area bound. -/
theorem planeOuter_product_le_coverCosts (hCC : CountableChoice V)
    (hA : A ⊆ˢ (realSet : V)) (hB : B ⊆ˢ (realSet : V))
    (hF : F ∈ˢ outerCovers lebesgueCoverSets lebesgueIntervalCodes A)
    (hG : G ∈ˢ outerCovers lebesgueCoverSets lebesgueIntervalCodes B)
    (hFfin : coverCost lebesgueCoverCosts F ∈ˢ (realSet : V))
    (hGfin : coverCost lebesgueCoverCosts G ∈ˢ (realSet : V)) :
    value planeOuterMeasure (prod A B) ⊆ˢ
      realMul (coverCost lebesgueCoverCosts G) (coverCost lebesgueCoverCosts F) := by
  obtain ⟨hf, hFc⟩ := mem_outerCovers.mp hF
  obtain ⟨hg, hGc⟩ := mem_outerCovers.mp hG
  have houter := planeOuter_isOuterMeasure hCC
  let I := fun i => value lebesgueCoverSets (value F i)
  let J := fun j => value lebesgueCoverSets (value G j)
  have hIs : ∀ i, i ∈ˢ (omega : V) → I i ⊆ˢ realSet := fun i hi =>
    mem_power.mp (function_value_mem lebesgueCoverSets_function (function_value_mem hf hi))
  have hJs : ∀ j, j ∈ˢ (omega : V) → J j ⊆ˢ realSet := fun j hj =>
    mem_power.mp (function_value_mem lebesgueCoverSets_function (function_value_mem hg hj))
  apply scaled_cover_subadd houter hf hFfin hGfin
    (enn_nonnegative (coverCost_mem lebesgueCoverCosts_function hg)) (fun i => prod (I i) B)
    (fun i hi => product_subset (hIs i hi) hB) (product_subset hA hB)
  · intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    obtain ⟨i, hi, hxi⟩ := mem_coverUnion.mp (hFc x hx)
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨i, hi, rfl⟩, kpair_mem_prod.mpr ⟨hxi, hy⟩⟩
  · intro i hi
    have hci := function_value_mem hf hi
    rw [realMul_comm hGfin (intervalCost_real hci)]
    apply scaled_cover_subadd houter hg hGfin (intervalCost_real hci)
      (enn_nonnegative (function_value_mem lebesgueCoverCosts_function hci)) (fun j => prod (I i) (J j))
      (fun j hj => product_subset (hIs i hi) (hJs j hj)) (product_subset (hIs i hi) hB)
    · intro p hp
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
      obtain ⟨j, hj, hyj⟩ := mem_coverUnion.mp (hGc y hy)
      exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨j, hj, rfl⟩, kpair_mem_prod.mpr ⟨hx, hyj⟩⟩
    · intro j hj
      have hcj := function_value_mem hg hj
      have hp := kpair_mem_prod.mpr ⟨hci, hcj⟩
      have hb := planeOuter_le_rectangle hp
      rw [planeCoverSets_value hp, planeCoverCosts_value hp, pairFirst_kpair, pairSecond_kpair] at hb
      exact hb


private theorem lineCover_below {A a : V} (hA : A ⊆ˢ (realSet : V))
    (hAr : value lebesgueOuterMeasure A ∈ˢ (realSet : V))
    (ha : a ∈ˢ (realSet : V)) (hlt : RealLT (value lebesgueOuterMeasure A) a) :
    ∃ F, F ∈ˢ outerCovers lebesgueCoverSets lebesgueIntervalCodes A ∧
      coverCost lebesgueCoverCosts F ∈ˢ (realSet : V) ∧ RealLT (coverCost lebesgueCoverCosts F) a := by
  let a₀ := value lebesgueOuterMeasure A
  let e := realSub a a₀
  have he : e ∈ˢ (realSet : V) := realAdd_mem_realSet ha (realNeg_mem_realSet hAr)
  have hp : RealLT realZero e := (realSub_pos_iff ha hAr).mpr hlt
  have hval : coverOuterValue lebesgueCoverSets lebesgueCoverCosts lebesgueIntervalCodes A = a₀ :=
    (value_graph_on _ _ (mem_power.mpr hA)).symm
  have hfin : coverOuterValue lebesgueCoverSets lebesgueCoverCosts lebesgueIntervalCodes A ∈ˢ (realSet : V) := by
    rw [hval]
    exact hAr
  obtain ⟨F, hF, hcost⟩ := coverOuterValue_approx lebesgueCoverCosts_function hfin he hp
  rw [hval, ennAdd, realAdd_comm, realSub_add_cancel ha hAr] at hcost
  exact ⟨F, hF, enn_finite_of_subset_real (coverCost_mem lebesgueCoverCosts_function (mem_outerCovers.mp hF).1)
    ha hcost.1, hcost⟩

private theorem lineCover_finite {A : V} (hA : A ⊆ˢ (realSet : V))
    (hAr : value lebesgueOuterMeasure A ∈ˢ (realSet : V)) :
    ∃ F, F ∈ˢ outerCovers lebesgueCoverSets lebesgueIntervalCodes A ∧
      coverCost lebesgueCoverCosts F ∈ˢ (realSet : V) := by
  have hx := realAdd_lt_add_left real_zero_one_mem.1 real_zero_one_mem.2 hAr realZero_lt_one
  rw [realAdd_zero hAr] at hx
  obtain ⟨F, hF, hfin, _⟩ := lineCover_below hA hAr (realAdd_mem_realSet hAr real_zero_one_mem.2) hx
  exact ⟨F, hF, hfin⟩

private theorem lineOuter_bound_of_coverCosts {A r q : V} (hA : A ⊆ˢ (realSet : V))
    (hAr : value lebesgueOuterMeasure A ∈ˢ (realSet : V)) (hr : r ∈ˢ (realSet : V))
    (hq : q ∈ˢ (realSet : V)) (hq0 : realZero ⊆ˢ q)
    (hbound : ∀ F, F ∈ˢ outerCovers lebesgueCoverSets lebesgueIntervalCodes A →
      coverCost lebesgueCoverCosts F ∈ˢ (realSet : V) → r ⊆ˢ realMul q (coverCost lebesgueCoverCosts F)) :
    r ⊆ˢ realMul q (value lebesgueOuterMeasure A) := by
  classical
  by_cases hz : q = realZero
  · obtain ⟨F, hF, hfin⟩ := lineCover_finite hA hAr
    have h := hbound F hF hfin
    rw [hz, realMul_comm real_zero_one_mem.1 hfin, realMul_zero hfin] at h
    rwa [hz, realMul_comm real_zero_one_mem.1 hAr, realMul_zero hAr]
  · let d := realDiv r q
    have hd : d ∈ˢ (realSet : V) := realDiv_mem_realSet hr hq
    have hqp : RealLT realZero q := ⟨hq0, Ne.symm hz⟩
    have he : realMul q d = r := (realMul_comm hq hd).trans (realDiv_mul_cancel hr hq hz)
    apply Classical.byContradiction
    intro hn
    have hdn : ¬ d ⊆ˢ value lebesgueOuterMeasure A := by
      intro hsub
      exact hn (he ▸ realMul_mono_left_of_nonneg hq hd hAr hq0 hsub)
    have hlt : RealLT (value lebesgueOuterMeasure A) d :=
      ⟨(real_subset_total hAr hd).resolve_right hdn, fun h => hdn (h ▸ Subset.refl _)⟩
    obtain ⟨F, hF, hfin, hf⟩ := lineCover_below hA hAr hd hlt
    have hc := realMul_lt_mul_left hq hfin hd hqp hf
    rw [he] at hc
    exact hc.2 (Subset.antisymm hc.1 (hbound F hF hfin))

/-- **Source:** Jech, Chapter 11, the product bound used in Lemma 11.12, p.148.
**Statement:** For factors of finite Lebesgue outer measure, the outer area of their product is at most the product of their outer measures.
**Proof:** Bound the area by the product of the costs of two interval covers. Take the infimum one cover at a time, using multiplication by a positive real to preserve strict comparisons.
**Formalization:** The factors may be arbitrary subsets; measurability is unnecessary for the upper bound. -/
theorem planeOuter_product_le_finite (hCC : CountableChoice V)
    (hA : A ⊆ˢ (realSet : V)) (hB : B ⊆ˢ (realSet : V))
    (hAr : value lebesgueOuterMeasure A ∈ˢ (realSet : V))
    (hBr : value lebesgueOuterMeasure B ∈ˢ (realSet : V)) :
    value planeOuterMeasure (prod A B) ⊆ˢ
      realMul (value lebesgueOuterMeasure B) (value lebesgueOuterMeasure A) := by
  let r := value planeOuterMeasure (prod A B)
  obtain ⟨F, hF, hFfin⟩ := lineCover_finite hA hAr
  obtain ⟨G, hG, hGfin⟩ := lineCover_finite hB hBr
  have hr : r ∈ˢ (realSet : V) := enn_finite_of_subset_real
    ((planeOuter_isOuterMeasure hCC).value_mem (product_subset hA hB))
    (realMul_mem_realSet hGfin hFfin) (planeOuter_product_le_coverCosts hCC hA hB hF hG hFfin hGfin)
  rw [realMul_comm hBr hAr]
  apply lineOuter_bound_of_coverCosts hB hBr hr hAr
    (enn_nonnegative ((lebesgueOuter_isOuterMeasure hCC).value_mem hA))
  intro H hH hHfin
  rw [realMul_comm hAr hHfin]
  apply lineOuter_bound_of_coverCosts hA hAr hr hHfin
    (enn_nonnegative (coverCost_mem lebesgueCoverCosts_function (mem_outerCovers.mp hH).1))
  intro C hC hCfin
  exact planeOuter_product_le_coverCosts hCC hA hB hC hH hCfin hHfin

end Jech.Chapter11
