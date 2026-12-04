import Jech.Chapter11.PlaneMeasurability

/-!
# Open approximations from countable covers

A finite outer value strictly below a real bound has a coded cover
whose cost is below that bound. Spend the difference on a summable
sequence of positive errors. Enlarging each generator to an open
set within its own error budget gives one open cover within the
original bound.

For line Lebesgue measure, lower the left endpoint of each half-open
interval by the allowed error. The open interval with the new
endpoint contains the old half-open interval, and its outer value
is bounded by the new interval length.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 11, regular approximation in (11.15)(vii), pp.147–148.
**Statement:** A countable-cover outer measure admits open upper approximations if each generator has them with arbitrarily small excess over its assigned cost.
**Proof:** Start with a cover priced below the proposed real bound. Divide the gap into a summable sequence
of positive errors, then take the union of enlarged generators.
**Formalization:** One CountableChoice selection yields the actual sequence of open sets within the error bounds. -/
theorem coverOuterMeasure_openUpper {U c C T X A r : V} (hT : IsTopologyOn T X)
    (hm : IsOuterMeasure (coverOuterMeasure U c C X) X) (hc : IsFunctionFrom c C ennrealSet)
    (hCC : CountableChoice V)
    (hGrow : ∀ p, p ∈ˢ C → ∀ e, e ∈ˢ (realSet : V) → RealLT realZero e →
      ∃ O, O ∈ˢ T ∧ value U p ⊆ˢ O ∧
        value (coverOuterMeasure U c C X) O ⊆ˢ ennAdd (value c p) e)
    (hA : A ⊆ˢ X) (hr : r ∈ˢ (realSet : V))
    (hlt : CutLT (value (coverOuterMeasure U c C X) A) r) :
    ∃ O, O ∈ˢ T ∧ A ⊆ˢ O ∧ value (coverOuterMeasure U c C X) O ⊆ˢ r := by
  let m := coverOuterMeasure U c C X
  have hrE : r ∈ˢ (ennrealSet : V) := mem_ennrealSet.mpr
    (Or.inl ⟨hr, Subset.trans (enn_nonnegative (hm.value_mem hA)) hlt.1⟩)
  have hv : value m A = coverOuterValue U c C A := value_graph_on _ _ (mem_power.mpr hA)
  change CutLT (value m A) r at hlt
  rw [hv] at hlt
  obtain ⟨s, hs, hsr⟩ := (ennInf_lt_iff (coverCosts_subset hc) hrE).mp hlt
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hs
  obtain ⟨hfC, hfA⟩ := mem_outerCovers.mp hf
  let s := coverCost c f
  have hsR : s ∈ˢ (realSet : V) := enn_finite_of_subset_real (coverCost_mem hc hfC) hr hsr.1
  let e := realSub r s
  have he := realSub_mem_realSet hr hsR
  have hep := (realSub_pos_iff hr hsR).mpr hsr
  let R := fun n O => value U (value f n) ⊆ˢ O ∧
    value m O ⊆ˢ ennAdd (value c (value f n)) (value (ennErrorSequence e) n)
  obtain ⟨G, hG, hR⟩ := hCC.select T R (by
    intro n hn
    have hterm := ennErrorSequence_term he hep hn
    exact hGrow (value f n) (function_value_mem hfC hn) (value (ennErrorSequence e) n) hterm.1 hterm.2)
  refine ⟨sUnion (ran G), hT.union_mem _ hG.2.2, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn, hxn⟩ := mem_coverUnion.mp (hfA x hx)
    exact (mem_sequenceSup hG.1).mpr ⟨n, hG.2.1.symm ▸ hn, (hR n hn).1 x hxn⟩
  · have hG' : IsFunctionFrom G omega (power X) :=
      ⟨hG.1, hG.2.1, fun a ha => hT.subsets a (hG.2.2 a ha)⟩
    let F := graph (omega : V) (fun n => value c (value f n))
    have hF : IsFunctionFrom F omega ennrealSet :=
      graph_isFunctionFrom (fun _ hn => function_value_mem hc (function_value_mem hfC hn))
    have herr := ennErrorSequence_function he hep
    have hsum : ennSum (graph omega (fun n => value m (value G n))) ⊆ˢ
        ennSum (ennSequenceAdd F (ennErrorSequence e)) := by
      apply ennSum_mono (ennSequenceAdd_function hF herr)
      intro n hn
      rw [value_graph_on _ _ hn]
      change value m (value G n) ⊆ˢ value
        (graph (omega : V) (fun i => ennAdd (value F i) (value (ennErrorSequence e) i))) n
      rw [value_graph_on _ _ hn, value_graph_on _ _ hn]
      exact (hR n hn).2
    have heq : ennAdd s e = r := by
      change realAdd s (realSub r s) = r
      rw [realAdd_comm, realSub_add_cancel hr hsR]
    rw [ennSum_add hF herr] at hsum
    have hlast : ennAdd (ennSum F) (ennSum (ennErrorSequence e)) ⊆ˢ ennAdd s e :=
      ennAdd_mono (Subset.refl _) (ennErrorSequence_sum_le he hep)
    rw [heq] at hlast
    exact Subset.trans (hm.countable_subadd G hG') (Subset.trans hsum hlast)

/-- **Source:** Jech, Chapter 11, interval upper approximation in (11.15)(vii), pp.147–148.
**Statement:** Subtracting a positive real strictly lowers the endpoint and increases the opposite interval length by that real.
**Proof:** Translate the strict positivity inequality. Cancelling the subtracted term in the real subtraction identity gives the length equation.
**Formalization:** Endpoints and errors are actual real cuts. -/
theorem lowering_endpoint {a b e : V} (ha : a ∈ˢ (realSet : V)) (hb : b ∈ˢ realSet)
    (he : e ∈ˢ realSet) (hep : RealLT realZero e) :
    RealLT (realSub a e) a ∧ realSub b (realSub a e) = realAdd (realSub b a) e := by
  have h := realAdd_lt_add_left real_zero_one_mem.1 he ha hep
  rw [realAdd_zero ha] at h
  refine ⟨(realSub_lt_iff_add ha he ha).mpr h, ?_⟩
  have hL := realSub_chain hb ha (realSub_mem_realSet ha he)
  rw [realSub_sub_cancel ha he] at hL
  exact hL.symm

/-- **Source:** Jech, Chapter 11, open real covers for regular approximation in (11.15)(vii), pp.147–148.
**Statement:** If a real subset has outer value strictly below a real bound, it has an open superset with outer value at most that bound.
**Proof:** Enlarge each half-open cover interval to an open interval by lowering its left endpoint according
to its allocated positive error. Apply the countable cover enlargement theorem.
**Formalization:** The result concerns the existing real-line interval-cover graph. -/
theorem lebesgue_outer_openUpper {A r : V} (hCC : CountableChoice V)
    (hA : A ⊆ˢ (realSet : V)) (hr : r ∈ˢ realSet) (hlt : CutLT (value lebesgueOuterMeasure A) r) :
    ∃ O, O ∈ˢ (realTopology : V) ∧ A ⊆ˢ O ∧ value lebesgueOuterMeasure O ⊆ˢ r := by
  apply coverOuterMeasure_openUpper real_topology (lebesgueOuter_isOuterMeasure hCC)
    lebesgueCoverCosts_function hCC ?_ hA hr hlt
  intro p hp e he hep
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp (mem_sep.mp hp).1
  have hab : a ⊆ˢ b := by
    have h := (lebesgueIntervalCode_spec hp).2.2.1
    rwa [pairFirst_kpair, pairSecond_kpair] at h
  obtain ⟨hl, hlen⟩ := lowering_endpoint ha hb he hep
  let l := realSub a e
  let O := orderInterval RealLT (realSet : V) l b
  have hlR := realSub_mem_realSet ha he
  have hlb : l ⊆ˢ b := Subset.trans hl.1 hab
  have hO : O ∈ˢ realTopology := (intervals_basis_orderTopology real_dense real_noEndpoints).1 O
    (mem_intervalBasis.mpr ⟨l, hlR, b, hb, rfl⟩)
  refine ⟨O, hO, ?_, ?_⟩
  · rw [lebesgueCoverSets_value ha hb hab]
    intro x hx
    obtain ⟨hxR, hax, hxb⟩ := mem_halfOpenRealInterval.mp hx
    exact mem_orderInterval.mpr ⟨hxR, RealLT.of_lt_of_subset hl hax, hxb⟩
  · have hsub : O ⊆ˢ halfOpenRealInterval l b := by
      intro x hx
      obtain ⟨hxR, hlx, hxb⟩ := mem_orderInterval.mp hx
      exact mem_halfOpenRealInterval.mpr ⟨hxR, hlx.1, hxb⟩
    have hm := lebesgueOuter_isOuterMeasure (V := V) hCC
    have h := Subset.trans (hm.monotone _ _ (real_topology.open_subset hO) sep_subset hsub)
      (lebesgueOuter_interval_le hlR hb hlb)
    change value lebesgueOuterMeasure O ⊆ˢ realSub b (realSub a e) at h
    rw [hlen] at h
    rw [lebesgueCoverCosts_value ha hb hab]
    exact h


private theorem rectangle_area_increase {w h e : V}
    (hw : w ∈ˢ (realSet : V)) (hh : h ∈ˢ realSet)
    (hw0 : realZero ⊆ˢ w) (hh0 : realZero ⊆ˢ h) (he : e ∈ˢ realSet)
    (hep : RealLT realZero e) :
    ∃ d, d ∈ˢ realSet ∧ RealLT realZero d ∧
      realMul (realAdd w d) (realAdd h d) ⊆ˢ realAdd (realMul w h) e := by
  let b := realAdd (realAdd w h) realOne
  have hwh := realAdd_mem_realSet hw hh
  have hwh0 := realAdd_nonneg hw hh hw0 hh0
  have hb : b ∈ˢ (realSet : V) := realAdd_mem_realSet hwh real_zero_one_mem.2
  have hbpos : RealLT realZero b := by
    unfold b
    rw [realAdd_comm]
    exact realAdd_pos_of_pos_nonneg real_zero_one_mem.2 hwh realZero_lt_one hwh0
  let t := realMul e (realInv b)
  have hInv := realInv_mem_realSet hb
  have ht : t ∈ˢ (realSet : V) := realMul_mem_realSet he hInv
  have htpos : RealLT realZero t := realMul_pos he hInv hep (realInv_pos hb hbpos)
  obtain ⟨n, hn, hnt⟩ := dyadicRadius_small ht htpos
  let d := dyadicRadius n
  have hd : d ∈ˢ (realSet : V) := dyadicRadius_mem n
  have hdpos : RealLT realZero d := dyadicRadius_pos n
  have hd1 : d ⊆ˢ (realOne : V) := (dyadicRadius_lt_one hn).1
  have hdb := (realMul_lt_mul_left_iff hb hd ht hbpos).mpr hnt
  have hbt : realMul b t = e := by
    unfold t
    rw [realMul_comm hb (realMul_mem_realSet he hInv), realMul_assoc he hInv hb,
      realMul_comm hInv hb, realMul_inv_cancel hb hbpos.2.symm, realMul_one he]
  rw [hbt, realMul_comm hb hd] at hdb
  have hbnd := realMul_mono_left_of_nonneg hd (realAdd_mem_realSet hwh hd) hb hdpos.1
    (by
      unfold b
      rw [realAdd_comm (realAdd w h) d, realAdd_comm (realAdd w h) realOne]
      exact realAdd_mono_right hd1)
  have heq : realMul (realAdd w d) (realAdd h d) =
      realAdd (realMul w h) (realMul d (realAdd (realAdd w h) d)) := by
    have hhd := realAdd_mem_realSet hh hd
    rw [realMul_add_left hw hd hhd, realMul_add hw hh hd,
      realAdd_assoc (realMul w h) (realMul w d) (realMul d (realAdd h d)),
      realMul_comm hw hd, ← realMul_add hd hw hhd, ← realAdd_assoc w h d]
  refine ⟨d, hd, hdpos, ?_⟩
  rw [heq, realAdd_comm (realMul w h), realAdd_comm (realMul w h)]
  exact realAdd_mono_right (Subset.trans hbnd hdb.1)

/-- **Source:** Jech, Chapter 11, open plane covers for regular approximation in (11.15)(vii), pp.147–148.
**Statement:** If a plane subset has outer value strictly below a real bound, it has an open superset with outer value at most the bound.
**Proof:** Enlarge each half-open cover rectangle by lowering its two left endpoints. Choose a common positive
decrement small enough that the area increase fits the allocated error, and use countable open cover enlargement.
**Formalization:** Both the topology and outer measure are on the actual real Cartesian square. -/
theorem plane_outer_openUpper {A r : V} (hCC : CountableChoice V)
    (hA : A ⊆ˢ prod (realSet : V) realSet) (hr : r ∈ˢ realSet)
    (hlt : CutLT (value planeOuterMeasure A) r) :
    ∃ O, O ∈ˢ productTopology realTopology (realSet : V) realTopology realSet ∧
      A ⊆ˢ O ∧ value planeOuterMeasure O ⊆ˢ r := by
  apply coverOuterMeasure_openUpper (productTopology_isTopology real_topology real_topology)
    (planeOuter_isOuterMeasure hCC) planeCoverCosts_function hCC ?_ hA hr hlt
  intro p hp e he hep
  obtain ⟨k, hk, l, hl, rfl⟩ := mem_prod.mp hp
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp (mem_sep.mp hk).1
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_prod.mp (mem_sep.mp hl).1
  have hab : a ⊆ˢ b := by
    have h := (lebesgueIntervalCode_spec hk).2.2.1
    rwa [pairFirst_kpair, pairSecond_kpair] at h
  have hcd : c ⊆ˢ d := by
    have h := (lebesgueIntervalCode_spec hl).2.2.1
    rwa [pairFirst_kpair, pairSecond_kpair] at h
  obtain ⟨s, hs, hsp, harea⟩ := rectangle_area_increase
    (realSub_mem_realSet hb ha) (realSub_mem_realSet hd hc)
    ((realSub_nonneg_iff hb ha).mpr hab) ((realSub_nonneg_iff hd hc).mpr hcd) he hep
  obtain ⟨hsa, hlen₁⟩ := lowering_endpoint ha hb hs hsp
  obtain ⟨hsc, hlen₂⟩ := lowering_endpoint hc hd hs hsp
  let a' := realSub a s
  let c' := realSub c s
  let X := (realSet : V)
  let O := orderInterval RealLT X a' b
  let W := orderInterval RealLT X c' d
  have ha' := realSub_mem_realSet ha hs
  have hc' := realSub_mem_realSet hc hs
  have ha'b : a' ⊆ˢ b := Subset.trans hsa.1 hab
  have hc'd : c' ⊆ˢ d := Subset.trans hsc.1 hcd
  have hO : O ∈ˢ realTopology := (intervals_basis_orderTopology real_dense real_noEndpoints).1 O
    (mem_intervalBasis.mpr ⟨a', ha', b, hb, rfl⟩)
  have hW : W ∈ˢ realTopology := (intervals_basis_orderTopology real_dense real_noEndpoints).1 W
    (mem_intervalBasis.mpr ⟨c', hc', d, hd, rfl⟩)
  refine ⟨prod O W, product_rectangle_open real_topology real_topology hO hW, ?_, ?_⟩
  · rw [planeCoverSets_value hp, pairFirst_kpair, pairSecond_kpair,
      lebesgueCoverSets_value ha hb hab, lebesgueCoverSets_value hc hd hcd]
    apply product_subset
    · intro x hx
      obtain ⟨hxR, hax, hxb⟩ := mem_halfOpenRealInterval.mp hx
      exact mem_orderInterval.mpr ⟨hxR, RealLT.of_lt_of_subset hsa hax, hxb⟩
    · intro y hy
      obtain ⟨hyR, hcy, hyd⟩ := mem_halfOpenRealInterval.mp hy
      exact mem_orderInterval.mpr ⟨hyR, RealLT.of_lt_of_subset hsc hcy, hyd⟩
  · let p' := kpair (kpair a' b) (kpair c' d)
    have hp' : p' ∈ˢ (planeRectangleCodes : V) := kpair_mem_prod.mpr
      ⟨lebesgueIntervalCode_mem ha' hb ha'b, lebesgueIntervalCode_mem hc' hd hc'd⟩
    have hEm : prod O W ⊆ˢ value planeCoverSets p' := by
      rw [planeCoverSets_value hp']
      dsimp only [p']
      rw [pairFirst_kpair, pairSecond_kpair, lebesgueCoverSets_value ha' hb ha'b,
        lebesgueCoverSets_value hc' hd hc'd]
      apply product_subset
      · intro x hx
        obtain ⟨hxR, hax, hxb⟩ := mem_orderInterval.mp hx
        exact mem_halfOpenRealInterval.mpr ⟨hxR, hax.1, hxb⟩
      · intro y hy
        obtain ⟨hyR, hcy, hyd⟩ := mem_orderInterval.mp hy
        exact mem_halfOpenRealInterval.mpr ⟨hyR, hcy.1, hyd⟩
    have hm := planeOuter_isOuterMeasure (V := V) hCC
    have hp'X := mem_power.mp (function_value_mem planeCoverSets_function hp')
    have houter := Subset.trans (hm.monotone _ _ (Subset.trans hEm hp'X) hp'X hEm)
      (planeOuter_le_rectangle hp')
    rw [planeCoverCosts_value hp'] at houter
    dsimp only [p'] at houter
    rw [pairFirst_kpair, pairSecond_kpair, lebesgueCoverCosts_value ha' hb ha'b,
      lebesgueCoverCosts_value hc' hd hc'd] at houter
    change value planeOuterMeasure (prod O W) ⊆ˢ
      realMul (realSub b (realSub a s)) (realSub d (realSub c s)) at houter
    rw [hlen₁, hlen₂] at houter
    rw [planeCoverCosts_value hp, pairFirst_kpair, pairSecond_kpair,
      lebesgueCoverCosts_value ha hb hab, lebesgueCoverCosts_value hc hd hcd]
    exact Subset.trans houter harea

private theorem finite_measurable_openExcess {m T X A e : V} (hT : IsTopologyOn T X)
    (hm : IsOuterMeasure m X)
    (hUpper : ∀ ⦃B r : V⦄, B ⊆ˢ X → r ∈ˢ (realSet : V) → CutLT (value m B) r →
      ∃ O, O ∈ˢ T ∧ B ⊆ˢ O ∧ value m O ⊆ˢ r)
    (hA : IsCaratheodoryMeasurable m X A) (hAf : value m A ∈ˢ (realSet : V))
    (he : e ∈ˢ (realSet : V)) (hep : RealLT realZero e) :
    ∃ O, O ∈ˢ T ∧ A ⊆ˢ O ∧ value m (diff O A) ⊆ˢ e := by
  have hlt := realAdd_lt_add_left real_zero_one_mem.1 he hAf hep
  rw [realAdd_zero hAf] at hlt
  obtain ⟨U, hU, hAU, hbound⟩ := hUpper hA.1 (realAdd_mem_realSet hAf he) hlt
  have hUX := hT.open_subset hU
  have hdU : diff U A ⊆ˢ U := fun x hx => (mem_diff.mp hx).1
  have hdX := Subset.trans hdU hUX
  have hdf := enn_finite_of_subset_real (hm.value_mem hdX)
    (realAdd_mem_realSet hAf he) (Subset.trans (hm.monotone _ _ hdX hUX hdU) hbound)
  have hI : inter U A = A := by
    apply ext
    intro x
    exact ⟨fun hx => (mem_inter.mp hx).2, fun hx => mem_inter.mpr ⟨hAU x hx, hx⟩⟩
  have hs := hA.2 U hUX
  rw [hI] at hs
  rw [hs] at hbound
  change realAdd (value m A) (value m (diff U A)) ⊆ˢ realAdd (value m A) e at hbound
  rw [realAdd_comm (value m A) _, realAdd_comm (value m A) e] at hbound
  exact ⟨U, hU, hAU, (realAdd_subset_iff hdf he hAf).mp hbound⟩

/-!
## Open and closed approximations up to null sets

A finite measurable set has an open superset with arbitrarily small
excess. For general measurable sets, distribute one error budget
among the pieces of a finite-value exhaustion. Intersect the
resulting open supersets for errors decreasing to zero. Apply the
same construction to the complement and then take its complement to
obtain a countable union of closed sets on the other side.
-/

/-- **Source:** Jech, Chapter 11, preparation for (11.15)(vii), pp.147–148.
**Statement:** In a sigma-finite space with open upper approximations, every measurable set has an open superset whose excess has arbitrarily small outer value.
**Proof:** Allocate a summable error budget to the finite measurable pieces of an exhaustion.
The union of the open approximations covers the set, and its excess is covered by the individual errors.
**Formalization:** CountableChoice selects an actual open sequence, with the errors bounded by the internal extended-real series. -/
theorem measurable_openExcess {m T X A e E : V} (hT : IsTopologyOn T X)
    (hm : IsOuterMeasure m X) (hCC : CountableChoice V)
    (hUpper : ∀ ⦃B r : V⦄, B ⊆ˢ X → r ∈ˢ (realSet : V) → CutLT (value m B) r →
      ∃ O, O ∈ˢ T ∧ B ⊆ˢ O ∧ value m O ⊆ˢ r)
    (hE : IsFunctionFrom E omega (caratheodorySets m X)) (hcover : sUnion (ran E) = X)
    (hf : ∀ n, n ∈ˢ (omega : V) → value m (value E n) ∈ˢ realSet)
    (hA : IsCaratheodoryMeasurable m X A) (he : e ∈ˢ (realSet : V)) (hep : RealLT realZero e) :
    ∃ O, O ∈ˢ T ∧ A ⊆ˢ O ∧ value m (diff O A) ⊆ˢ e := by
  let P := fun n => inter (value E n) A
  let err := ennErrorSequence e
  have hP : ∀ n, n ∈ˢ (omega : V) → IsCaratheodoryMeasurable m X (P n) := by
    intro n hn
    exact mem_caratheodorySets.mp ((caratheodory_sigmaAlgebra hm).toIsSetAlgebra.inter_mem
      (function_value_mem hE hn) (mem_caratheodorySets.mpr hA))
  have hPA : ∀ n, P n ⊆ˢ A := fun n => inter_subset_right _ _
  have hPf : ∀ n, n ∈ˢ (omega : V) → value m (P n) ∈ˢ realSet := by
    intro n hn
    have hEn := (mem_caratheodorySets.mp (function_value_mem hE hn)).1
    exact enn_finite_of_subset_real (hm.value_mem (hP n hn).1) (hf n hn)
      (hm.monotone _ _ (hP n hn).1 hEn (inter_subset_left _ _))
  obtain ⟨G, hG, hprop⟩ := hCC.select T
    (fun n O => P n ⊆ˢ O ∧ value m (diff O (P n)) ⊆ˢ value err n) (by
      intro n hn
      obtain ⟨hnR, hnp⟩ := ennErrorSequence_term he hep hn
      exact finite_measurable_openExcess hT hm hUpper (hP n hn) (hPf n hn) hnR hnp)
  let O := sUnion (ran G)
  have hO : O ∈ˢ T := hT.union_mem _ hG.2.2
  let D := graph (omega : V) (fun n => diff (value G n) (P n))
  have hD : IsFunctionFrom D omega (power X) := by
    apply graph_isFunctionFrom
    intro n hn
    exact mem_power.mpr (fun x hx =>
      hT.open_subset (function_value_mem hG hn) x (mem_diff.mp hx).1)
  refine ⟨O, hO, ?_, ?_⟩
  · intro x hx
    have hxX := hA.1 x hx
    rw [← hcover] at hxX
    obtain ⟨n, hn, hxn⟩ := (mem_sequenceSup hE.1).mp hxX
    have hnω := hE.2.1 ▸ hn
    exact (mem_sequenceSup hG.1).mpr
      ⟨n, hG.2.1.symm ▸ hnω, (hprop n hnω).1 x (mem_inter.mpr ⟨hxn, hx⟩)⟩
  · have hdX : diff O A ⊆ˢ X := fun x hx => hT.open_subset hO x (mem_diff.mp hx).1
    have hsub : diff O A ⊆ˢ sUnion (ran D) := by
      intro x hx
      obtain ⟨hxO, hxA⟩ := mem_diff.mp hx
      obtain ⟨n, hn, hxn⟩ := (mem_sequenceSup hG.1).mp hxO
      have hnω := hG.2.1 ▸ hn
      apply (mem_sequenceSup hD.1).mpr
      refine ⟨n, hD.2.1.symm ▸ hnω, ?_⟩
      rw [value_graph_on _ _ hnω]
      exact mem_diff.mpr ⟨hxn, fun hp => hxA (hPA n x hp)⟩
    have hu := hm.monotone _ _ hdX (setSequenceUnion_subset hD) hsub
    have htot := hm.countable_subadd D hD
    have hsum : ennSum (graph omega (fun n => value m (value D n))) ⊆ˢ ennSum err := by
      apply ennSum_mono (ennErrorSequence_function he hep)
      intro n hn
      rw [value_graph_on _ _ hn, value_graph_on _ _ hn]
      exact (hprop n hn).2
    exact Subset.trans hu (Subset.trans htot (Subset.trans hsum (ennErrorSequence_sum_le he hep)))

private theorem measurable_gDeltaExcess {m T X A E : V} (hT : IsTopologyOn T X)
    (hm : IsOuterMeasure m X) (hCC : CountableChoice V)
    (hUpper : ∀ ⦃B r : V⦄, B ⊆ˢ X → r ∈ˢ (realSet : V) → CutLT (value m B) r →
      ∃ O, O ∈ˢ T ∧ B ⊆ˢ O ∧ value m O ⊆ˢ r)
    (hE : IsFunctionFrom E omega (caratheodorySets m X)) (hcover : sUnion (ran E) = X)
    (hf : ∀ n, n ∈ˢ (omega : V) → value m (value E n) ∈ˢ realSet)
    (hA : IsCaratheodoryMeasurable m X A) :
    ∃ G, IsGDelta T X G ∧ A ⊆ˢ G ∧ value m (diff G A) = realZero := by
  obtain ⟨F, hF, hprop⟩ := hCC.select T (fun n O =>
    A ⊆ˢ O ∧ value m (diff O A) ⊆ˢ dyadicRadius n) (by
      intro n hn
      exact measurable_openExcess hT hm hCC hUpper hE hcover hf hA
        (dyadicRadius_mem n) (dyadicRadius_pos n))
  let G := familyInter X (ran F)
  let D := diff G A
  have hG : G ⊆ˢ X := familyInter_subset _ _
  have hD : D ⊆ˢ X := fun x hx => hG x (mem_diff.mp hx).1
  refine ⟨G, ⟨F, hF, rfl⟩, ?_, ?_⟩
  · intro x hx
    apply (mem_familyInter_function hF).mpr
    exact ⟨hA.1 x hx, fun n hn => (hprop n hn).1 x hx⟩
  · have hd := hm.value_mem hD
    apply Subset.antisymm _ (enn_nonnegative hd)
    apply enn_subset_of_forall_pos_add hd real_zero_one_mem.1
    intro e he hep
    obtain ⟨n, hn, hnsmall⟩ := dyadicRadius_small he hep
    have hDX : diff (value F n) A ⊆ˢ X := fun x hx =>
      hT.open_subset (function_value_mem hF hn) x (mem_diff.mp hx).1
    have hsub : D ⊆ˢ diff (value F n) A := by
      intro x hx
      obtain ⟨hxG, hxA⟩ := mem_diff.mp hx
      exact mem_diff.mpr ⟨((mem_familyInter_function hF).mp hxG).2 n hn, hxA⟩
    have hle := Subset.trans (hm.monotone _ _ hD hDX hsub)
      (Subset.trans (hprop n hn).2 hnsmall.1)
    rw [ennZero_add (mem_ennrealSet.mpr (Or.inl ⟨he, hep.1⟩))]
    exact hle

/-- **Source:** Jech, Chapter 11, (11.15)(vii), pp.147–148.
**Statement:** Each measurable set of a sigma-finite space with open upper approximations lies between an F sigma set and a G delta set with outer-null difference.
**Proof:** Intersect open supersets at vanishing error. Use the complement to obtain the F sigma subset.
The remaining difference is covered by the two null errors.
**Formalization:** The witnesses are countable internal sequences of open and closed sets in the given topology. -/
theorem measurable_regular_null_gap {m T X A E : V} (hT : IsTopologyOn T X)
    (hm : IsOuterMeasure m X) (hCC : CountableChoice V)
    (hUpper : ∀ ⦃B r : V⦄, B ⊆ˢ X → r ∈ˢ (realSet : V) → CutLT (value m B) r →
      ∃ O, O ∈ˢ T ∧ B ⊆ˢ O ∧ value m O ⊆ˢ r)
    (hE : IsFunctionFrom E omega (caratheodorySets m X)) (hcover : sUnion (ran E) = X)
    (hf : ∀ n, n ∈ˢ (omega : V) → value m (value E n) ∈ˢ realSet)
    (hA : IsCaratheodoryMeasurable m X A) :
    ∃ F G, IsFSigma T X F ∧ IsGDelta T X G ∧ F ⊆ˢ A ∧ A ⊆ˢ G ∧ value m (diff G F) = realZero := by
  obtain ⟨G, hG, hAG, hzG⟩ := measurable_gDeltaExcess hT hm hCC hUpper hE hcover hf hA
  have hAc := mem_caratheodorySets.mp ((caratheodory_sigmaAlgebra hm).complement_mem
    (mem_caratheodorySets.mpr hA))
  obtain ⟨P, hP, hAP, hzP⟩ := measurable_gDeltaExcess hT hm hCC hUpper hE hcover hf hAc
  let F := diff X P
  have hFA : F ⊆ˢ A := by
    intro x hx
    obtain ⟨hxX, hxP⟩ := mem_diff.mp hx
    apply Classical.byContradiction
    intro hxA
    exact hxP (hAP x (mem_diff.mpr ⟨hxX, hxA⟩))
  refine ⟨F, G, hP.complement hT, hG, hFA, hAG, ?_⟩
  have hD : diff G A ⊆ˢ X := fun x hx => hG.subset x (mem_diff.mp hx).1
  have hQ : diff P (diff X A) ⊆ˢ X := fun x hx => hP.subset x (mem_diff.mp hx).1
  have hU : binUnion (diff G A) (diff P (diff X A)) ⊆ˢ X := by
    intro x hx
    exact (mem_binUnion.mp hx).elim (hD x) (hQ x)
  have hu := IsOuterMeasure.binary_subadd hm hD hQ
  rw [hzG, hzP, ennAdd_zero realZero_mem_ennrealSet] at hu
  have hzU := Subset.antisymm hu (enn_nonnegative (hm.value_mem hU))
  apply (hm.null_subset hU hzU ?_).2
  intro x hx
  obtain ⟨hxG, hxF⟩ := mem_diff.mp hx
  by_cases hxA : x ∈ˢ A
  · have hxP : x ∈ˢ P := by
      apply Classical.byContradiction
      intro h
      exact hxF (mem_diff.mpr ⟨hG.subset x hxG, h⟩)
    exact mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨hxP, fun h => (mem_diff.mp h).2 hxA⟩))
  · exact mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hxG, hxA⟩))

/-- **Source:** Jech, Chapter 11, (11.15)(vii), p.147.
**Statement:** Each Lebesgue measurable plane set lies between an F sigma set and a G delta set with outer-null difference.
**Proof:** Specialize open regular approximation to the rectangle outer measure and its finite measurable exhaustion.
**Formalization:** All sets use the actual real product topology and plane outer-measure graph. -/
theorem plane_regular_null_gap {A : V} (hCC : CountableChoice V) (hA : A ∈ˢ (planeMeasurableSets : V)) :
    ∃ F G, IsFSigma (productTopology realTopology realSet realTopology realSet) (prod realSet realSet) F ∧
      IsGDelta (productTopology realTopology realSet realTopology realSet) (prod realSet realSet) G ∧
      F ⊆ˢ A ∧ A ⊆ˢ G ∧ value planeOuterMeasure (diff G F) = realZero := by
  obtain ⟨E, hE, hc, hf⟩ := plane_finiteExhaustion hCC
  exact measurable_regular_null_gap (productTopology_isTopology real_topology real_topology)
    (planeOuter_isOuterMeasure hCC) hCC (fun {_ _} => plane_outer_openUpper hCC) hE hc hf (mem_caratheodorySets.mp hA)

/-- **Source:** Jech, Chapter 11, (11.15)(vii), p.147.
**Statement:** Each Lebesgue measurable real set lies between an F sigma set and a G delta set with outer-null difference.
**Proof:** Specialize open regular approximation to the interval outer measure and its finite measurable exhaustion.
**Formalization:** The witnesses use the actual topology, measurable family, and outer measure of the constructed real line. -/
theorem lebesgue_regular_null_gap {A : V} (hCC : CountableChoice V)
    (hA : A ∈ˢ (lebesgueMeasurableSets : V)) :
    ∃ F G, IsFSigma realTopology realSet F ∧ IsGDelta realTopology realSet G ∧
      F ⊆ˢ A ∧ A ⊆ˢ G ∧ value lebesgueOuterMeasure (diff G F) = realZero := by
  obtain ⟨E, hE, hc, hf⟩ := lebesgue_finiteExhaustion hCC
  exact measurable_regular_null_gap real_topology (lebesgueOuter_isOuterMeasure hCC)
    hCC (fun {_ _} => lebesgue_outer_openUpper hCC) hE hc hf (mem_caratheodorySets.mp hA)

end Jech.Chapter11
