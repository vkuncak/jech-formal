import Jech.Chapter11.LebesgueQuotients
import Jech.Chapter11.MeasurableEnvelopes
import Jech.Chapter10.MeasurableFamilySums
import Jech.Chapter05.CountableSubsets
import Jech.Chapter07.BooleanSmallAntichains

/-!
# The Lebesgue measure quotients are complete

For a family of positive measurable sets with null pairwise intersections,
restrict the sets to one member of a countable exhaustion by finite-measure
sets. Above any fixed positive threshold for the restricted measures,
there can be only finitely many members. Otherwise select a countably
infinite sequence and remove each member's intersections with earlier
members. This removes only null pieces. The remaining sets are disjoint
and still exceed the threshold, contrary to the finite measure bound.

Each positive measurable set has a positive restriction to some member of
the exhaustion. The ordinal dyadic thresholds eventually fall below its
positive mass there. The original family is thus covered by countably many
finite families. Applying this to representatives of a Boolean antichain
gives the countable chain condition. Together with countable completeness,
this gives arbitrary suprema and infima in both measure quotients.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
  Jech.Chapter04 Jech.Chapter05 Jech.Chapter07 Jech.Chapter10

universe u
variable {V : Type u} [SetTheory V]

private theorem positive_threshold_ne_null {A c : V} (hCC : CountableChoice V)
    (hc : RealLT realZero c) (hval : c ⊆ˢ value lebesgueMeasure A) :
    ¬ A ∈ˢ (lebesgueNullIdeal : V) := by
  intro h
  have he := ((mem_lebesgueNullIdeal_iff_measure hCC).mp h).2
  rw [he] at hval
  exact hc.2 (Subset.antisymm hc.1 hval)

private theorem almostDisjoint_threshold_finite (hCC : CountableChoice V) {W B c : V}
    (hW : W ⊆ˢ lebesgueMeasurableSets) (hB : IsLebesgueMeasurable B)
    (hfinite : value lebesgueMeasure B ∈ˢ (realSet : V))
    (hbound : ∀ A, A ∈ˢ W → A ⊆ˢ B)
    (hd : ∀ A, A ∈ˢ W → ∀ D, D ∈ˢ W → A ≠ D → inter A D ∈ˢ (lebesgueNullIdeal : V))
    (hc : c ∈ˢ realSet) (hcp : RealLT realZero c)
    (hvalues : ∀ A, A ∈ˢ W → c ⊆ˢ value lebesgueMeasure A) : FiniteSet W := by
  classical
  apply Classical.byContradiction
  intro hinf
  obtain ⟨D, hDW, hD⟩ := countableChoice_countable_subset hCC (show InfiniteSet W from hinf)
  obtain ⟨f, hf⟩ := hD.symm
  let m : V := lebesgueMeasure
  let hM := lebesgue_sigmaAlgebra (V := V) hCC
  let hI := exercise_7_14 (V := V) hCC
  have hv : ∀ i, i ∈ˢ omega → value f i ∈ˢ W :=
    fun _ hi => hDW _ (function_value_mem hf.1 hi)
  let omitted := fun i => sUnion (image (fun j => inter (value f i) (value f j)) i)
  let keep := fun i => diff (value f i) (omitted i)
  have homit : ∀ i, i ∈ˢ (omega : V) → omitted i ∈ˢ lebesgueNullIdeal := by
    intro i hi
    have hiCount := atMostCountable_subset (Or.inr omega_countable) (ordinal_omega.subset_of_mem hi)
    apply hI.countable_union_mem _ (atMostCountable_image hiCount _)
    intro Z hZ
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hZ
    have hj' := ordinal_omega.transitive _ _ hi hj
    apply hd _ (hv i hi) _ (hv j hj')
    intro he
    obtain rfl := bijection_value_injective hf hi hj' he
    exact (ordinal_omega.mem hi).not_mem_self hj
  have hkeep : ∀ i, i ∈ˢ (omega : V) → IsLebesgueMeasurable (keep i) := by
    intro i hi
    exact hM.toIsSetAlgebra.diff_mem (hW _ (hv i hi))
      ((mem_lebesgueNullIdeal_iff_measure hCC).mp (homit i hi)).1
  have hmass : ∀ i, i ∈ˢ (omega : V) → value m (keep i) = value m (value f i) := by
    intro i hi
    have hiM := hW _ (hv i hi)
    have hp := mem_outerNullFamily.mp (homit i hi)
    rw [lebesgueMeasure_value hCC (hkeep i hi), lebesgueMeasure_value hCC hiM]
    exact (lebesgueOuter_isOuterMeasure hCC).eq_of_agree_off_null
      (fun x hx => hM.toIsSetAlgebra.member_subset hiM x (mem_diff.mp hx).1)
      (hM.toIsSetAlgebra.member_subset hiM) hp.1 hp.2
      (fun _ _ hn => ⟨fun hx => (mem_diff.mp hx).1, fun hx => mem_diff.mpr ⟨hx, hn⟩⟩)
  have hkpos : ∀ i, i ∈ˢ (omega : V) → ¬ keep i ∈ˢ lebesgueNullIdeal :=
    fun i hi => positive_threshold_ne_null hCC hcp ((hmass i hi).symm ▸ hvalues _ (hv i hi))
  have hdis : ∀ i, i ∈ˢ (omega : V) → ∀ j, j ∈ˢ (omega : V) → i ≠ j →
      DisjointSets (keep i) (keep j) := by
    have hlt : ∀ {i j}, i ∈ˢ j → DisjointSets (keep i) (keep j) := by
      intro i j hij x hx hy
      exact (mem_diff.mp hy).2 (mem_sUnion.mpr ⟨inter (value f j) (value f i),
        mem_image.mpr ⟨i, hij, rfl⟩, mem_inter.mpr ⟨(mem_diff.mp hy).1, (mem_diff.mp hx).1⟩⟩)
    intro i hi j hj hne
    rcases (ordinal_omega.mem hi).trichotomy (ordinal_omega.mem hj) with he | he | he
    · exact hlt he
    · exact (hne he).elim
    · exact fun x hx hy => hlt he x hy hx
  let U := image keep (omega : V)
  have hUcount := atMostCountable_image (Or.inr (omega_countable (V := V))) keep
  have hUfinite : FiniteSet U := by
    have hm : IsMeasureOn m lebesgueMeasurableSets realSet :=
      (lebesgue_complete_measure hCC).1
    refine measurable_disjoint_threshold_finite hm hUcount ?_ ?_ hB hfinite ?_ hc hcp ?_
    · intro A hA
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
      exact hkeep i hi
    · intro A D hA hD hne
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hD
      exact hdis i hi j hj (fun he => hne (congrArg keep he))
    · intro x hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
      exact hbound _ (hv i hi) x (mem_diff.mp hxA).1
    · intro A hA
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
      exact (hmass i hi).symm ▸ hvalues _ (hv i hi)
  have hUc : CountableSet U := by
    apply EquinumerousSets.symm
    refine ⟨graph (omega : V) keep, graph_isBijectionFrom
      (fun i hi => mem_image.mpr ⟨i, hi, rfl⟩) ?_ ?_⟩
    · intro i j hi hj he
      apply Classical.byContradiction
      intro hij
      have he' : keep i = empty := eq_empty
        (fun x hx => hdis i hi j hj hij x hx (he ▸ hx))
      exact hkpos i hi (he'.symm ▸ hI.empty_mem)
    · intro A hA
      obtain ⟨i, hi, he⟩ := mem_image.mp hA
      exact ⟨i, hi, he.symm⟩
  exact hUc.infinite hUfinite

private theorem almostDisjoint_measurable_countable (hCC : CountableChoice V) {W : V}
    (hW : W ⊆ˢ lebesgueMeasurableSets) (hp : ∀ A, A ∈ˢ W → ¬ A ∈ˢ (lebesgueNullIdeal : V))
    (hd : ∀ A, A ∈ˢ W → ∀ D, D ∈ˢ W → A ≠ D → inter A D ∈ˢ (lebesgueNullIdeal : V)) :
    AtMostCountable W := by
  classical
  let M := (lebesgueMeasurableSets : V)
  let m := (lebesgueMeasure : V)
  let hM := (lebesgue_sigmaAlgebra (V := V) hCC).toIsSetAlgebra
  let hI := exercise_7_14 (V := V) hCC
  obtain ⟨E, hE, hEU, hEf⟩ := lebesgue_finiteExhaustion hCC
  let L := fun n A => inter A (value E n)
  let K := fun p => sep W (fun A => dyadicOrdinalRadius (pairSecond p) ⊆ˢ value m (L (pairFirst p) A))
  have hLm : ∀ n, n ∈ˢ (omega : V) → ∀ A, A ∈ˢ W → L n A ∈ˢ M :=
    fun n hn A hA => hM.inter_mem (hW A hA) (function_value_mem hE hn)
  have hmeasure : ∀ n, n ∈ˢ (omega : V) → value m (value E n) ∈ˢ (realSet : V) := by
    intro n hn
    rw [lebesgueMeasure_value hCC (function_value_mem hE hn)]
    exact hEf n hn
  have hKf : ∀ p, p ∈ˢ prod (omega : V) omega → FiniteSet (K p) := by
    intro p hp'
    obtain ⟨n, hn, k, hk, rfl⟩ := mem_prod.mp hp'
    let D := sep W (fun A => dyadicOrdinalRadius k ⊆ˢ value m (L n A))
    have hKD : K (kpair n k) = D := by
      simp only [K, D, pairFirst_kpair, pairSecond_kpair]
    rw [hKD]
    let G := image (L n) D
    have hmem : ∀ A, A ∈ˢ D → dyadicOrdinalRadius k ⊆ˢ value m (L n A) :=
      fun _ hA => (mem_sep.mp hA).2
    have hGf : FiniteSet G := by
      refine almostDisjoint_threshold_finite hCC ?_ (function_value_mem hE hn) (hmeasure n hn)
        ?_ ?_ (dyadicOrdinalRadius_mem hk) (dyadicOrdinalRadius_pos hk) ?_
      · intro B hB
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
        exact hLm n hn A (mem_sep.mp hA).1
      · intro B hB x hx
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
        exact (mem_inter.mp hx).2
      · intro Y hY Z hZ he
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hY
        obtain ⟨B, hB, rfl⟩ := mem_image.mp hZ
        apply hI.downwards (hd A (mem_sep.mp hA).1 B (mem_sep.mp hB).1
          (fun hab => he (congrArg (L n) hab)))
        intro x hx
        exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp (mem_inter.mp hx).2).1⟩
      · intro B hB
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
        exact hmem A hA
    have he : EquinumerousSets D G := by
      refine ⟨graph D (L n), graph_isBijectionFrom (fun A hA => mem_image.mpr ⟨A, hA, rfl⟩) ?_ ?_⟩
      · intro A B hA hB he
        apply Classical.byContradiction
        intro hne
        exact positive_threshold_ne_null hCC (dyadicOrdinalRadius_pos hk) (hmem A hA)
          (hI.downwards (hd A (mem_sep.mp hA).1 B (mem_sep.mp hB).1 hne)
            (fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_inter.mp (he ▸ hx)).1⟩))
      · intro B hB
        obtain ⟨A, hA, he⟩ := mem_image.mp hB
        exact ⟨A, hA, he.symm⟩
    obtain ⟨i, hi, hsize⟩ := hGf
    exact ⟨i, hi, (show EquinumerousSets i G from hsize).trans he.symm⟩
  have hcover : W ⊆ˢ sUnion (image K (prod (omega : V) omega)) := by
    intro A hA
    have hpos : ∃ n, n ∈ˢ (omega : V) ∧ ¬ L n A ∈ˢ lebesgueNullIdeal := by
      apply Classical.byContradiction
      intro hnone
      let D := image (fun n => L n A) (omega : V)
      have hD : D ⊆ˢ lebesgueNullIdeal := by
        intro B hB
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hB
        exact Classical.byContradiction (fun h => hnone ⟨n, hn, h⟩)
      apply hp A hA
      apply hI.downwards (hI.countable_union_mem hD (atMostCountable_image (Or.inr omega_countable) _))
      intro x hx
      have hxR := hM.member_subset (hW A hA) x hx
      obtain ⟨n, hn, hxE⟩ := (mem_sequenceSup hE.1).mp (hEU.symm ▸ hxR)
      exact mem_sUnion.mpr ⟨L n A, mem_image.mpr ⟨n, hE.2.1 ▸ hn, rfl⟩, mem_inter.mpr ⟨hx, hxE⟩⟩
    obtain ⟨n, hn, hnpos⟩ := hpos
    have hl := hLm n hn A hA
    have hm := (lebesgue_complete_measure hCC).1
    have hmval := function_value_mem hm.function hl
    have hclip : L n A ⊆ˢ value E n := fun _ hx => (mem_inter.mp hx).2
    have hreal := enn_finite_of_subset_real hmval (hmeasure n hn)
      (measure_monotone hm hl (function_value_mem hE hn) hclip)
    have hpos' : RealLT realZero (value m (L n A)) :=
      ⟨enn_nonnegative hmval, fun he => hnpos ((mem_lebesgueNullIdeal_iff_measure hCC).mpr ⟨hl, he.symm⟩)⟩
    obtain ⟨k, hk, hk'⟩ := dyadicOrdinalRadius_small hreal hpos'
    exact mem_sUnion.mpr ⟨K (kpair n k), mem_image.mpr ⟨_, kpair_mem_prod.mpr ⟨hn, hk⟩, rfl⟩,
      mem_sep.mpr ⟨hA, by simpa only [pairSecond_kpair, pairFirst_kpair] using hk'.1⟩⟩
  apply atMostCountable_subset (countableChoice_union hCC
    (atMostCountable_image (Or.inr omega_square_countable) K) ?_) hcover
  intro F hF
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hF
  exact Or.inl (hKf p hp)

/-- **Source:** Jech, Chapter 11, saturation of the Lebesgue-null quotient
after (11.15), p.147.
**Statement:** A set subalgebra of the Lebesgue measurable sets has the
countable chain condition modulo null sets.
**Proof:** Representatives of distinct positive classes have null intersections.
A countable finite-measure exhaustion and the positive-threshold estimate
bound such a family by a countable union of finite families.
**Formalization:** Representatives are chosen by a graph on the antichain. -/
theorem lebesgueSubalgebraQuotient_ccc (hAC : AxiomOfChoice V) {F : V}
    (hF : IsSetAlgebra F realSet) (hFM : F ⊆ˢ lebesgueMeasurableSets) :
    HasCountableBooleanChainCondition
      (setSubalgebraQuotient_isBoolean (exercise_7_14 hAC.countableChoice).toIsIdealOn hF) := by
  let hCC := hAC.countableChoice
  let hI := (exercise_7_14 hCC).toIsIdealOn
  let C := setSubalgebraClass realSet F lebesgueNullIdeal
  intro W hW
  obtain ⟨f, hf, hsel⟩ := hAC.select W F (fun w a => C a = w) (by
    intro w hw
    obtain ⟨A, hA, he⟩ := mem_quotient.mp (hW.subset w hw)
    exact ⟨A, hA, he.symm⟩)
  let U := image (value f) W
  have hUf : U ⊆ˢ F := by
    intro A hA
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hA
    exact function_value_mem hf hw
  have hUc := almostDisjoint_measurable_countable hCC (Subset.trans hUf hFM) (by
    intro A hA hn
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hA
    have he := ((hI.restrict_boolean hF).class_zero_iff (function_value_mem hf hw)).mpr
      (mem_inter.mpr ⟨function_value_mem hf hw, hn⟩)
    exact hW.ne_zero hw ((hsel w hw).symm.trans he)) (by
    intro A hA B hB hne
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hA
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hB
    have hmeet := (hI.restrict_boolean hF).congruence.meet_class
      (function_value_mem hf hu) (function_value_mem hf hv)
    have hd := hW.2 u hu v hv (fun he => hne (congrArg (value f) he))
    rw [← hsel u hu, ← hsel v hv] at hd
    have hh := ((hI.restrict_boolean hF).class_zero_iff
      (hF.inter_mem (function_value_mem hf hu) (function_value_mem hf hv))).mp (hmeet.symm.trans hd)
    exact (mem_inter.mp hh).2)
  apply atMostCountable_iff_cardinalLE_omega.mpr
  refine CardinalLE.trans ?_ hUc.cardinalLE
  exact ⟨graph W (value f), graph_isInjectionFrom (fun w hw => mem_image.mpr ⟨w, hw, rfl⟩)
    (fun u v hu hv he => (hsel u hu).symm.trans ((congrArg C he).trans (hsel v hv)))⟩

/-- **Source:** Jech, Chapter 11, completeness of the Lebesgue measure
quotients after (11.15), p.147.
**Statement:** Both the Borel and Lebesgue measurable quotients by null
sets are complete Boolean algebras.
**Proof:** Apply the theorem that a countably complete Boolean algebra
with the countable chain condition is complete.
**Formalization:** The conclusion gives bounds for arbitrary internal
families of quotient classes. -/
theorem lebesgueQuotients_complete (hAC : AxiomOfChoice V) :
    let hCC := hAC.countableChoice
    let hI := (exercise_7_14 hCC).toIsIdealOn
    IsCompleteBooleanAlgebra
        (setSubalgebraQuotient_isBoolean hI (lebesgue_sigmaAlgebra hCC).toIsSetAlgebra) ∧
      IsCompleteBooleanAlgebra
        (setSubalgebraQuotient_isBoolean hI (real_borel_sigma (V := V)).toIsSetAlgebra) := by
  dsimp only
  obtain ⟨hM, hB⟩ := lebesgueQuotients_countablyComplete hAC
  exact ⟨hM.complete_of_ccc hAC (lebesgueSubalgebraQuotient_ccc hAC
      (lebesgue_sigmaAlgebra hAC.countableChoice).toIsSetAlgebra (Subset.refl _)),
    hB.complete_of_ccc hAC (lebesgueSubalgebraQuotient_ccc hAC real_borel_sigma.toIsSetAlgebra
      (fun _ hA => borel_lebesgue_measurable hAC.countableChoice hA))⟩

end Jech.Chapter11
