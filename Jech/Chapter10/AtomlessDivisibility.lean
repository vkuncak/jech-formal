import Jech.Chapter04.DyadicOrdinalRadiiBridge
import Jech.Chapter10.MeasureAtoms
import Jech.Chapter10.MeasureContinuity
import Jech.Chapter10.MeasureSaturation
import Jech.Chapter10.UlamSaturation

/-!
# Dividing the measure of an atomless set

## Exercise 10.3

**Statement.** An atomless probability space has a subset of mass one
half. More generally, every carrier subset has a subpart with half its
mass.

The required splitting follows from divisibility at every prescribed
mass between zero and the mass of a carrier subset.

<details class="proof" markdown="1">
<summary>Solution: descend through the countable ordinals</summary>

A positive set has a positive piece below any positive threshold. Split it
into two positive pieces and repeatedly use the smaller bound supplied by
halving the previous dyadic bound. The ordinal dyadic radii tend to zero.

Starting from the given set, remove a positive piece of mass at most the gap
above the target whenever that gap is positive. At a limit ordinal take the
intersection. Before $\omega_1$, the complements form a countable nested
family, so continuity keeps its union below the permitted complement mass.
If no stage had exactly the target mass, the successive differences would
form an uncountable family of disjoint positive sets.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
  Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

private theorem smaller_positive_child {m S A e : V} (hm : IsAtomlessMeasure m S)
    (hA : A ⊆ˢ S) (hp : RealLT realZero (value m A)) (he : e ∈ˢ (realSet : V))
    (hbound : value m A ⊆ˢ realAdd e e) :
    ∃ C, C ⊆ˢ A ∧ RealLT realZero (value m C) ∧ value m C ⊆ˢ e := by
  obtain ⟨C, D, hC, hD, hd, hu, hcp, hdp⟩ :=
    measure_nonatom_positive_split hm.toIsNontrivialMeasure hA hp (hm.no_atom A)
  have hcr := probability_value_real hm.toIsNontrivialMeasure.probability
    (mem_power.mpr (Subset.trans hC hA))
  have hdr := probability_value_real hm.toIsNontrivialMeasure.probability
    (mem_power.mpr (Subset.trans hD hA))
  by_cases hc : value m C ⊆ˢ e
  · exact ⟨C, hC, hcp, hc⟩
  by_cases hdf : value m D ⊆ˢ e
  · exact ⟨D, hD, hdp, hdf⟩
  have hltC : RealLT e (value m C) := ⟨(real_subset_total he hcr).resolve_right hc,
    fun h => hc (h ▸ Subset.refl _)⟩
  have hleD := (real_subset_total he hdr).resolve_right hdf
  have hlt := ((realAdd_lt_iff he hcr he).mpr hltC).of_lt_of_subset
    (realAdd_mono (Subset.refl _) hleD)
  have hsum := measure_binary_add hm.toIsNontrivialMeasure.toIsMeasureOn
    (mem_power.mpr (Subset.trans hC hA)) (mem_power.mpr (Subset.trans hD hA)) hd
  rw [hu] at hsum
  change value m A = realAdd (value m C) (value m D) at hsum
  exact (hlt.2 (Subset.antisymm hlt.1 (hsum ▸ hbound))).elim

/-- **Source:** Jech, Chapter 10, the small positive pieces in the solution of Exercise 10.3, p.137.
**Statement:** Each positive set for an atomless measure contains a positive subset of mass below any given positive threshold.
**Proof:** Inductively choose a positive child below each ordinal dyadic bound, then take a bound smaller than the threshold.
**Formalization:** All witnesses are internal subsets, and the dyadic choice is indexed by omega. -/
theorem atomless_small_positive_subset {m S A e : V} (hm : IsAtomlessMeasure m S)
    (hA : A ⊆ˢ S) (hp : RealLT realZero (value m A)) (he : e ∈ˢ (realSet : V))
    (hep : RealLT realZero e) : ∃ C, C ⊆ˢ A ∧ RealLT realZero (value m C) ∧ RealLT (value m C) e := by
  obtain ⟨n, hn, hsmall⟩ := dyadicOrdinalRadius_small he hep
  have hP : ∃ C, C ⊆ˢ A ∧ RealLT realZero (value m C) ∧ value m C ⊆ˢ dyadicOrdinalRadius n := by
    apply natural_induction (fun i => ∃ C, C ⊆ˢ A ∧ RealLT realZero (value m C) ∧
      value m C ⊆ˢ dyadicOrdinalRadius i) _ _ hn
    · apply smaller_positive_child hm hA hp (dyadicOrdinalRadius_mem empty_mem_omega)
      rw [dyadicOrdinalRadius_first_double]
      exact (probability_value_bounds hm.toIsNontrivialMeasure.probability (mem_power.mpr hA)).2
    · intro i hi ih
      obtain ⟨D, hD, hdp, hbound⟩ := ih
      have hbound' := (dyadicOrdinalRadius_double hi).symm ▸ hbound
      obtain ⟨C, hC, hcp, hsmall'⟩ := smaller_positive_child hm (Subset.trans hD hA) hdp
        (dyadicOrdinalRadius_mem (vsucc_mem_omega hi)) hbound'
      exact ⟨C, Subset.trans hC hD, hcp, hsmall'⟩
  obtain ⟨C, hC, hcp, hsmall'⟩ := hP
  exact ⟨C, hC, hcp, hsmall.of_subset_of_lt hsmall'⟩

private theorem target_move {m S A t : V} (hm : IsAtomlessMeasure m S)
    (hA : A ⊆ˢ S) (ht : t ∈ˢ (realSet : V)) (ht0 : (realZero : V) ⊆ˢ t)
    (hp : RealLT t (value m A)) :
    ∃ C, C ⊆ˢ A ∧ t ⊆ˢ value m C ∧ RealLT (value m C) (value m A) := by
  have hprob := hm.toIsNontrivialMeasure.probability
  have hAr := probability_value_real hprob (mem_power.mpr hA)
  obtain ⟨D, hD, hDp, hDl⟩ := atomless_small_positive_subset hm hA
    (hp.of_subset_of_lt ht0)
    (realSub_mem_realSet hAr ht) ((realSub_pos_iff hAr ht).mpr hp)
  let C := diff A D
  have hC : C ⊆ˢ A := sep_subset
  have hrD := probability_value_real hprob (mem_power.mpr (Subset.trans hD hA))
  have hrC := probability_value_real hprob (mem_power.mpr (Subset.trans hC hA))
  have hEq : realAdd (value m D) (value m C) = value m A := by
    have hu : binUnion D C = A := by
      apply ext
      intro x
      rw [mem_binUnion, show C = diff A D from rfl, mem_diff]
      exact ⟨fun h => h.elim (hD x) And.left, fun h => Classical.em (x ∈ˢ D) |>.elim Or.inl
        (fun hn => Or.inr ⟨h, hn⟩)⟩
    exact (measure_binary_add hprob.1 (mem_power.mpr (Subset.trans hD hA))
      (mem_power.mpr (Subset.trans hC hA)) (fun x hx hy => (mem_diff.mp hy).2 hx)).symm.trans
      (congrArg (value m) hu)
  have htC : t ⊆ˢ value m C := by
    apply (realAdd_subset_iff ht hrC hrD).mp
    rw [realAdd_comm (value m C), hEq, realAdd_comm t]
    have h := (realAdd_lt_iff hrD (realSub_mem_realSet hAr ht) ht).mpr hDl
    rw [realSub_add_cancel hAr ht] at h
    exact h.1
  refine ⟨C, hC, htC, measure_monotone hprob.1 (mem_power.mpr (Subset.trans hC hA))
    (mem_power.mpr hA) hC, ?_⟩
  intro hsame
  have hCancel := realAdd_right_cancel hrD real_zero_one_mem.1 hrC
  rw [← hsame] at hEq
  exact hDp.2 (hCancel (hEq.trans (realZero_add hrC).symm)).symm

private theorem target_intersection {m S t a : V} {F : V → V}
    (hm : IsNontrivialMeasure m S) (ht : t ∈ˢ (realSet : V))
    (hte : t ⊆ˢ (realOne : V)) (hc : AtMostCountable a)
    (hF : ∀ b, b ∈ˢ a → F b ⊆ˢ S) (hchain : ∀ b c, b ∈ˢ a → c ∈ˢ a →
      F b ⊆ˢ F c ∨ F c ⊆ˢ F b) (hb : ∀ b, b ∈ˢ a → t ⊆ˢ value m (F b)) :
    t ⊆ˢ value m (sep S (fun x => ∀ b, b ∈ˢ a → x ∈ˢ F b)) := by
  let e := realSub realOne t
  have htr := realSub_mem_realSet real_zero_one_mem.2 ht
  have heen : e ∈ˢ (ennrealSet : V) := mem_ennrealSet.mpr (Or.inl ⟨htr,
    (realSub_nonneg_iff real_zero_one_mem.2 ht).mpr hte⟩)
  have hcomp : ∀ X, X ⊆ˢ S → t ⊆ˢ value m X → value m (diff S X) ⊆ˢ e := by
    intro X hX htX
    have hr := probability_value_real hm.probability (mem_power.mpr (sep_subset (a := S)
      (p := fun x => ¬ x ∈ˢ X)))
    apply (realAdd_subset_iff hr htr ht).mp
    change realAdd (value m (diff S X)) t ⊆ˢ realAdd e t
    rw [realSub_add_cancel real_zero_one_mem.2 ht, ← probability_complement_add_eq_one hm.probability hX,
      realAdd_comm (value m (diff S X)) t]
    exact realAdd_mono htX (Subset.refl _)
  have hW' : image (fun b => diff S (F b)) a ⊆ˢ power S := by
    intro X hX
    obtain ⟨b, _, rfl⟩ := mem_image.mp hX
    exact mem_power.mpr sep_subset
  have hbound := total_measure_countable_chain_union_le hm.toIsMeasureOn hW'
    (atMostCountable_image hc _) heen (by
      intro X hX Y hY
      obtain ⟨b, hb', rfl⟩ := mem_image.mp hX
      obtain ⟨c, hc', rfl⟩ := mem_image.mp hY
      rcases hchain b c hb' hc' with h | h
      · exact Or.inr (fun x hx => mem_diff.mpr ⟨(mem_diff.mp hx).1, fun hb => (mem_diff.mp hx).2 (h x hb)⟩)
      · exact Or.inl (fun x hx => mem_diff.mpr ⟨(mem_diff.mp hx).1, fun hb => (mem_diff.mp hx).2 (h x hb)⟩))
    (by
      intro X hX
      obtain ⟨b, hb', rfl⟩ := mem_image.mp hX
      exact hcomp _ (hF b hb') (hb b hb'))
  let Y := sep S (fun x => ∀ b, b ∈ˢ a → x ∈ˢ F b)
  have hY : Y ⊆ˢ S := sep_subset
  have hcompl : diff S Y = sUnion (image (fun b => diff S (F b)) a) := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨hxS, hn⟩ := mem_diff.mp hx
      have hex : ∃ b, b ∈ˢ a ∧ ¬ x ∈ˢ F b := by
        apply Classical.byContradiction
        intro h
        exact hn (mem_sep.mpr ⟨hxS, fun b hb => Classical.byContradiction (fun hxb => h ⟨b, hb, hxb⟩)⟩)
      obtain ⟨b, hb', hnb⟩ := hex
      exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨b, hb', rfl⟩, mem_diff.mpr ⟨hxS, hnb⟩⟩
    · intro hx
      obtain ⟨X, hX, hxX⟩ := mem_sUnion.mp hx
      obtain ⟨b, hb', rfl⟩ := mem_image.mp hX
      exact mem_diff.mpr ⟨(mem_diff.mp hxX).1, fun hy => (mem_diff.mp hxX).2 ((mem_sep.mp hy).2 b hb')⟩
  have hD : diff S Y ⊆ˢ S := sep_subset
  have hDr := probability_value_real hm.probability (mem_power.mpr hD)
  have hYr := probability_value_real hm.probability (mem_power.mpr hY)
  change t ⊆ˢ value m Y
  apply (realAdd_subset_iff ht hYr hDr).mp
  rw [probability_complement_add_eq_one hm.probability hY, ← realSub_add_cancel real_zero_one_mem.2 ht,
    realAdd_comm e t]
  exact realAdd_mono (Subset.refl _) (hcompl.symm ▸ hbound)

private def IsTargetStep (m t A C : V) : Prop :=
  C ⊆ˢ A ∧ t ⊆ˢ value m C ∧ RealLT (value m C) (value m A)

private noncomputable def targetTrim (m t A : V) : V := by
  classical
  exact if h : ∃ C, IsTargetStep m t A C then Classical.choose h else A

private theorem targetTrim_bounds {m t A : V} (ht : t ⊆ˢ value m A) :
    targetTrim m t A ⊆ˢ A ∧ t ⊆ˢ value m (targetTrim m t A) := by
  classical
  by_cases he : ∃ C, IsTargetStep m t A C
  · rw [targetTrim, dite_eq_left he]
    exact ⟨(Classical.choose_spec he).1, (Classical.choose_spec he).2.1⟩
  · rw [targetTrim, dite_eq_right he]
    exact ⟨Subset.refl _, ht⟩

private theorem targetTrim_strict {m S t A : V} (hm : IsAtomlessMeasure m S)
    (hA : A ⊆ˢ S) (ht : t ∈ˢ (realSet : V)) (htz : (realZero : V) ⊆ˢ t)
    (hp : RealLT t (value m A)) : RealLT (value m (targetTrim m t A)) (value m A) := by
  classical
  have he := target_move hm hA ht htz hp
  change ∃ C, IsTargetStep m t A C at he
  rw [targetTrim, dite_eq_left he]
  exact (Classical.choose_spec he).2.2

private noncomputable def targetRule (m S A t h : V) : V := by
  classical
  exact if dom h = empty then A else if IsLimitOrdinal (dom h) then
    sep S (fun x => ∀ b, b ∈ˢ dom h → x ∈ˢ value h b)
    else targetTrim m t (value h (sUnion (dom h)))

private noncomputable def targetStage (m S A t a : V) : V := ordinalRecursion (targetRule m S A t) a

private theorem targetStage_zero (m S A t : V) : targetStage m S A t empty = A := by
  classical
  rw [targetStage, ordinalRecursion_equation _ ordinal_empty, targetRule, dom_graph, ite_eq_left rfl]

private theorem targetStage_succ (m S A t : V) {a : V} (ha : IsOrdinal a) :
    targetStage m S A t (vsucc a) = targetTrim m t (targetStage m S A t a) := by
  classical
  rw [targetStage, ordinalRecursion_equation _ ha.succ, targetRule, dom_graph,
    ite_eq_right (vsucc_ne_empty a), ite_eq_right (fun h : IsLimitOrdinal (vsucc a) => h.2 a ha rfl),
    ha.union_succ, value_graph_on _ _ (self_mem_vsucc a)]
  rfl

private theorem targetStage_limit (m S A t : V) {a : V} (ha : IsLimitOrdinal a) (hn : a ≠ empty) :
    targetStage m S A t a = sep S (fun x => ∀ b, b ∈ˢ a → x ∈ˢ targetStage m S A t b) := by
  classical
  rw [targetStage, ordinalRecursion_equation _ ha.1, targetRule, dom_graph, ite_eq_right hn, ite_eq_left ha]
  apply ext
  intro x
  simp only [mem_sep]
  have e : ∀ b, b ∈ˢ a → value (graph a (ordinalRecursion (targetRule m S A t))) b =
      targetStage m S A t b := fun _ hb => value_graph_on _ _ hb
  exact ⟨fun h => ⟨h.1, fun b hb => e b hb ▸ h.2 b hb⟩,
    fun h => ⟨h.1, fun b hb => (e b hb).symm ▸ h.2 b hb⟩⟩

private theorem targetStage_bounds (hAC : AxiomOfChoice V) {m S A t a : V} (hm : IsNontrivialMeasure m S)
    (hA : A ⊆ˢ S) (ht : t ∈ˢ (realSet : V)) (htA : t ⊆ˢ value m A)
    (ha : a ∈ˢ cardinalSuccessor (omega : V)) :
    targetStage m S A t a ⊆ˢ A ∧ t ⊆ˢ value m (targetStage m S A t a) ∧
      ∀ b, b ∈ˢ a → targetStage m S A t a ⊆ˢ targetStage m S A t b := by
  let F := targetStage m S A t
  let K := cardinalSuccessor (omega : V)
  let hK : IsCardinal K := cardinalSuccessor_isCardinal omega
  apply transfinite_induction (fun a => a ∈ˢ K → F a ⊆ˢ A ∧ t ⊆ˢ value m (F a) ∧
    ∀ b, b ∈ˢ a → F a ⊆ˢ F b) ?_ ?_ ?_ a (hK.ordinal.mem ha) ha
  · intro _
    change targetStage m S A t empty ⊆ˢ A ∧ t ⊆ˢ value m (targetStage m S A t empty) ∧ _
    rw [targetStage_zero]
    exact ⟨Subset.refl _, htA, fun b h => (not_mem_empty b h).elim⟩
  · intro b hb ih hbk
    have hb' := hK.ordinal.transitive _ _ hbk (self_mem_vsucc b)
    have hprev := ih hb'
    change targetStage m S A t (vsucc b) ⊆ˢ A ∧ t ⊆ˢ value m (targetStage m S A t (vsucc b)) ∧
      ∀ d, d ∈ˢ vsucc b → targetStage m S A t (vsucc b) ⊆ˢ F d
    rw [targetStage_succ _ _ _ _ hb]
    have hstep := targetTrim_bounds hprev.2.1
    refine ⟨Subset.trans hstep.1 hprev.1, hstep.2, ?_⟩
    intro d hd
    rcases mem_vsucc.mp hd with hd | rfl
    · exact Subset.trans hstep.1 (hprev.2.2 d hd)
    · exact hstep.1
  · intro b hb hn ih hbk
    have hi := fun d hd => ih d hd (hK.ordinal.transitive _ _ hbk hd)
    have h0 := ordinal_empty.mem_of_subset_of_ne hb.1 (empty_subset b) (fun he => hn he.symm)
    have hcount := (small_omegaSuccessor_iff_countable hAC).mp
      ⟨cardinalLE_of_subset (hK.ordinal.subset_of_mem hbk), fun he => hK.2 b hbk he.symm⟩
    change targetStage m S A t b ⊆ˢ A ∧ t ⊆ˢ value m (targetStage m S A t b) ∧
      ∀ d, d ∈ˢ b → targetStage m S A t b ⊆ˢ F d
    rw [targetStage_limit _ _ _ _ hb hn]
    refine ⟨fun x hx => (hi empty h0).1 x ((mem_sep.mp hx).2 empty h0), ?_,
      fun d hd x hx => (mem_sep.mp hx).2 d hd⟩
    apply target_intersection hm ht (Subset.trans htA (probability_value_bounds hm.probability (mem_power.mpr hA)).2)
      hcount (fun d hd => Subset.trans (hi d hd).1 hA) ?_ (fun d hd => (hi d hd).2.1)
    intro c d hc hd
    rcases (hb.1.mem hc).trichotomy (hb.1.mem hd) with h | he | h
    · exact Or.inr ((hi d hd).2.2 c h)
    · exact Or.inl (he ▸ Subset.refl _)
    · exact Or.inl ((hi c hc).2.2 d h)

/-- **Source:** Jech, Chapter 10, the transfinite descent of Exercise 10.3, p.137.
**Statement:** A subset of an atomless probability space contains a subset of every mass between zero and its own mass.
**Proof:** The decreasing sequence of candidate sets stays above the target by continuity at countable limits. If every candidate were strictly above the target, successive differences would form an uncountable disjoint positive family.
**Formalization:** Uses ordinal recursion through the first uncountable cardinal and the actual internal family of successive differences. -/
theorem atomless_subset_of_prescribed_mass (hAC : AxiomOfChoice V) {m S A t : V}
    (hm : IsAtomlessMeasure m S) (hA : A ⊆ˢ S) (ht : t ∈ˢ (realSet : V))
    (ht0 : (realZero : V) ⊆ˢ t) (htA : t ⊆ˢ value m A) : ∃ C, C ⊆ˢ A ∧ value m C = t := by
  let hprob := hm.toIsNontrivialMeasure
  let K := cardinalSuccessor (omega : V)
  let hK : IsCardinal K := cardinalSuccessor_isCardinal omega
  have hω := cardinalSuccessor_gt (ordinal_omega (V := V))
  have hlimit : IsLimitOrdinal K := infinite_cardinal_isLimit hK
    ((ordinal_infinite_iff_omega_subset hK.ordinal).mpr (hK.ordinal.subset_of_mem hω))
  let F := targetStage m S A t
  let D := fun a => diff (F a) (F (vsucc a))
  have hb := fun a ha => targetStage_bounds hAC hprob hA ht htA (a := a) ha
  apply Classical.byContradiction
  intro hno
  have hD : ∀ a, a ∈ˢ K → RealLT realZero (value m (D a)) := by
    intro a ha
    have hS := Subset.trans (hb a ha).1 hA
    have hp : RealLT t (value m (F a)) := ⟨(hb a ha).2.1, fun he => hno ⟨F a, (hb a ha).1, he.symm⟩⟩
    have hlt := targetTrim_strict hm hS ht ht0 hp
    have hsub := (hb (vsucc a) (hlimit.succ_mem ha)).2.2 a (self_mem_vsucc a)
    have hnoNull : value m (D a) ≠ realZero := by
      intro hz
      apply hlt.2
      have he : F (vsucc a) = targetTrim m t (F a) := targetStage_succ _ _ _ _ (hK.ordinal.mem ha)
      exact (congrArg (value m) he).symm.trans
        ((probability_same_mass_iff_null_remainder hprob.probability hS hsub).mpr hz)
    exact ⟨(probability_value_bounds hprob.probability (mem_power.mpr (Subset.trans sep_subset hS))).1,
      fun he => hnoNull he.symm⟩
  have hdis : ∀ a b, a ∈ˢ K → b ∈ˢ K → a ∈ˢ b → DisjointSets (D a) (D b) := by
    intro a b ha hb' hab x hx hy
    have hsub : F b ⊆ˢ F (vsucc a) := by
      have hao := hK.ordinal.mem ha
      have hbo := hK.ordinal.mem hb'
      rcases (hao.succ.subset_iff hbo).mp (hbo.succ_subset_iff.mpr hab) with he | hlt
      · exact he ▸ Subset.refl _
      · exact (hb b hb').2.2 _ hlt
    exact (mem_diff.mp hx).2 (hsub x (mem_diff.mp hy).1)
  have hpw : ∀ a b, a ∈ˢ K → b ∈ˢ K → a ≠ b → DisjointSets (D a) (D b) := by
    intro a b ha hb hne
    rcases (hK.ordinal.mem ha).trichotomy (hK.ordinal.mem hb) with hab | he | hba
    · exact hdis a b ha hb hab
    · exact (hne he).elim
    · exact fun x hx hy => hdis b a hb ha hba x hy hx
  have hcount : AtMostCountable (image D K) := by
    apply probability_disjoint_positive_countable hAC.countableChoice hprob.probability
    · intro C hC
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hC
      exact mem_power.mpr (Subset.trans sep_subset (Subset.trans (hb a ha).1 hA))
    · intro C E hC hE hne
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hC
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hE
      exact hpw a b ha hb (fun he => hne (congrArg D he))
    · intro C hC
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hC
      exact hD a ha
  apply hK.not_cardinalLE_smaller hω
  apply CardinalLE.trans ?_ hcount.cardinalLE
  refine ⟨graph K D, graph_isInjectionFrom (fun a ha => mem_image.mpr ⟨a, ha, rfl⟩) ?_⟩
  intro a b ha hb he
  apply Classical.byContradiction
  intro hne
  have hz : D a = empty := eq_empty (fun x hx => hpw a b ha hb hne x hx (he ▸ hx))
  exact (hD a ha).2 (by rw [hz, hprob.empty_eq])

/-- **Source:** Jech, Chapter 10, Exercise 10.3 and the binary partition, pp.131,137.
**Statement:** Each carrier subset admits a disjoint split into a subpart and its complement, each with exactly half the original mass.
**Proof:** Prescribe half the original mass using divisibility. Finite additivity and cancellation give the same mass to the remainder.
**Formalization:** The half factor is the first ordinal dyadic cut. The proof includes null subsets. -/
theorem atomless_exact_halves (hAC : AxiomOfChoice V) {m S A : V}
    (hm : IsAtomlessMeasure m S) (hA : A ⊆ˢ S) :
    ∃ C, C ⊆ˢ A ∧ value m C = realMul (dyadicOrdinalRadius empty) (value m A) ∧
      value m (diff A C) = realMul (dyadicOrdinalRadius empty) (value m A) := by
  let hprob := hm.toIsNontrivialMeasure.probability
  let d := dyadicOrdinalRadius (empty : V)
  let t := realMul d (value m A)
  have hd := dyadicOrdinalRadius_mem (empty_mem_omega (V := V))
  have hdp := (dyadicOrdinalRadius_pos (empty_mem_omega (V := V))).1
  have hAr := probability_value_real hprob (mem_power.mpr hA)
  have hA0 := (probability_value_bounds hprob (mem_power.mpr hA)).1
  have ht : t ∈ˢ (realSet : V) := realMul_mem_realSet hd hAr
  have ht0 : (realZero : V) ⊆ˢ t := by
    change (realZero : V) ⊆ˢ realMul d (value m A)
    rw [realMul_of_nonneg hdp hA0]
    exact realPosMul_nonneg _ _
  have hdouble : realAdd t t = value m A := by
    change realAdd (realMul d (value m A)) (realMul d (value m A)) = value m A
    rw [← realMul_add_left hd hd hAr, dyadicOrdinalRadius_first_double,
      realMul_comm real_zero_one_mem.2 hAr, realMul_one hAr]
  have htA : t ⊆ˢ value m A := by
    calc
      t = realAdd t realZero := (realAdd_zero ht).symm
      _ ⊆ˢ realAdd t t := realAdd_mono (Subset.refl _) ht0
      _ = value m A := hdouble
  obtain ⟨C, hC, hCt⟩ := atomless_subset_of_prescribed_mass hAC hm hA ht ht0 htA
  have hD : diff A C ⊆ˢ S := Subset.trans sep_subset hA
  have hu : binUnion C (diff A C) = A := by
    apply ext
    intro x
    rw [mem_binUnion, mem_diff]
    exact ⟨fun h => h.elim (hC x) And.left, fun h => (Classical.em (x ∈ˢ C)).elim Or.inl
      (fun hn => Or.inr ⟨h, hn⟩)⟩
  have hadd := measure_binary_add hprob.1 (mem_power.mpr (Subset.trans hC hA)) (mem_power.mpr hD)
    (fun x hx hy => (mem_diff.mp hy).2 hx)
  rw [hu, hCt] at hadd
  change value m A = realAdd t (value m (diff A C)) at hadd
  refine ⟨C, hC, hCt, ?_⟩
  apply realAdd_right_cancel (probability_value_real hprob (mem_power.mpr hD)) ht ht
  rw [realAdd_comm (value m (diff A C)), ← hadd, hdouble]

end Jech.Chapter10
