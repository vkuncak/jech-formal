import Jech.Chapter10.NullBranchPartitions
import Jech.Chapter10.AtomUltrafilters
import Jech.Chapter10.LeastMeasurable
import Jech.Chapter10.MeasurableInaccessible
import Jech.Chapter10.UlamConsequences
import Jech.Chapter10.IdealPushforwards
import Jech.Chapter10.IdealRestrictions
import Jech.Chapter04.Continuum

/-!
# The two branches of Ulam's theorem

An atom yields a two-valued measure on the original carrier.
Without atoms, the positive splitting construction partitions that
carrier into null pieces indexed by a cardinal at most the continuum.
The measure of an index set is the original measure of its inverse
image. The same inverse-image construction transports a saturated
ideal. A prime restriction of a complete ideal instead gives a
cardinal measure using the restriction's dual ultrafilter.

## Exercise 10.2

**Statement.** Show directly that the measure induced by the partition
into null branch parts in Lemma 10.9(i) is atomless.

<details class="proof" markdown="1">
<summary>Solution: follow the positive intersections</summary>

Pull back a putative atom to a positive subset of the carrier. At a split
of a tree node, both children cannot have positive intersection with
this subset. Each node is a union of terminal branch parts, so two positive
intersections would give a split of the putative atom on the index space.
At each countable limit stage, removing the earlier null differences
leaves a positive intersection with the limiting node. Thus the positive
intersections would give a coherent branch of length $\omega_1$.
The successive positive differences in the splitting tree rule out such
a branch.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

private theorem diff_eq_other_split {A B C : V} (hC : C ⊆ˢ A)
    (hd : DisjointSets B C) (hu : binUnion B C = A) : diff A B = C := by
  apply ext
  intro x
  constructor
  · intro hx
    have h := mem_diff.mp hx
    exact (mem_binUnion.mp (hu.symm ▸ h.1)).elim (fun hB => (h.2 hB).elim) id
  · intro hx
    exact mem_diff.mpr ⟨hC x hx, fun h => hd x h hx⟩

private theorem atomless_nullIdeal_splits {m S : V} (hm : IsAtomlessMeasure m S) :
    ∀ A, A ⊆ˢ S → ¬ A ∈ˢ measureNullIdeal m S → ∃ B, B ⊆ˢ A ∧
      ¬ B ∈ˢ measureNullIdeal m S ∧ ¬ diff A B ∈ˢ measureNullIdeal m S := by
  intro A hA hpos
  obtain ⟨B, C, hB, hC, hd, hu, hb, hc⟩ := measure_nonatom_positive_split hm.toIsNontrivialMeasure
    hA (hm.toIsNontrivialMeasure.positive_of_not_null hA hpos) (hm.no_atom A)
  refine ⟨B, hB, fun h => hb.2 (mem_measureNullIdeal.mp h).2.symm, ?_⟩
  rw [diff_eq_other_split hC hd hu]
  exact fun h => hc.2 (mem_measureNullIdeal.mp h).2.symm

private theorem prime_or_splits {I S : V} (hI : IsIdealOn I S) :
    (∃ A, A ⊆ˢ S ∧ ¬ A ∈ˢ I ∧ IsPrimeIdealOn (idealRestriction I A) A) ∨
      (∀ A, A ⊆ˢ S → ¬ A ∈ˢ I → ∃ B, B ⊆ˢ A ∧ ¬ B ∈ˢ I ∧ ¬ diff A B ∈ˢ I) := by
  classical
  by_cases hex : ∃ A, A ⊆ˢ S ∧ ¬ A ∈ˢ I ∧ IsPrimeIdealOn (idealRestriction I A) A
  · exact Or.inl hex
  · refine Or.inr (fun A hA hpos => ?_)
    apply Classical.byContradiction
    intro hn
    apply hex
    refine ⟨A, hA, hpos, ⟨idealRestriction_isIdeal hI hA hpos, ?_⟩⟩
    intro B hB
    by_cases hb : B ∈ˢ I
    · exact Or.inl (mem_idealRestriction.mpr ⟨hB, hb⟩)
    · exact Or.inr (mem_idealRestriction.mpr ⟨sep_subset,
        Classical.byContradiction (fun hd => hn ⟨B, hB, hb, hd⟩)⟩)

private theorem all_fibres_null {I S c f k : V} (hf : IsFunctionOnto f S k)
    (h : ∀ x, x ∈ˢ S → inverseImage f (sing (value f x)) = nullBranchPart I S c x ∧
      nullBranchPart I S c x ∈ˢ I) :
    ∀ i, i ∈ˢ k → inverseImage f (sing i) ∈ˢ I := by
  intro i hi
  obtain ⟨x, hx, rfl⟩ := surjection_value_surjective hf hi
  rw [(h x hx).1]
  exact (h x hx).2

/-- **Source:** Jech, Chapter 10, Lemma 10.9(i), p.130.
**Statement:** An atomless measure induces a nontrivial measure on a cardinal at most the continuum.
**Proof:** Split the positive sets, index the null branch parts and push the original measure through their label map.
**Formalization:** Returns the splitting choice, the onto label graph with exact null branch fibers, and the nontrivial pushforward measure.
**Axiom note:** Choice supplies the branch partition and countable saturation of the null ideal. -/
theorem lemma_10_9_i (hAC : AxiomOfChoice V) {m S : V} (hm : IsAtomlessMeasure m S) :
    ∃ c, IsPositiveSplitChoice (measureNullIdeal m S) S c ∧
      ∃ k, IsCardinal k ∧ k ⊆ˢ continuum hAC (omega : V) ∧
        ∃ f, IsFunctionOnto f S k ∧
          (∀ x, x ∈ˢ S → inverseImage f (sing (value f x)) = nullBranchPart (measureNullIdeal m S) S c x ∧
            nullBranchPart (measureNullIdeal m S) S c x ∈ˢ measureNullIdeal m S) ∧
          IsNontrivialMeasure (measurePushforward m f k) k := by
  obtain ⟨c, hc⟩ := positiveSplitChoice_exists hAC (atomless_nullIdeal_splits hm)
  obtain ⟨k, hk, hbound, f, hf, h⟩ := nullBranchPartition hAC
    (hm.toIsNontrivialMeasure.sigmaSaturatedNullIdeal hAC.countableChoice) hc
  refine ⟨c, hc, k, hk, hbound, f, hf, h, ?_⟩
  exact (measurePushforward_nontrivial_iff hm.toIsNontrivialMeasure.probability hf.1).mpr
    (fun i hi => (mem_measureNullIdeal.mp (all_fibres_null hf h i hi)).2)

/-- **Source:** Jech, Chapter 10, Exercise 10.2, p.137.
**Exercise:** Prove directly that the measure induced by the null-branch partition in Lemma 10.9(i) is atomless.
**Statement:** The branch pushforward has no atoms for every positive splitting choice and its null-part label map.
**Proof:** An atom pulls back to a positive subset. The positive-intersection branch argument finds a positive class that divides this subset into two positive pieces. The class is a union of null branch parts, so the split descends to the putative atom.
**Formalization:** Uses the actual branch classes and inverse image graph, without invoking an inaccessible cardinal. -/
theorem exercise_10_2 (hAC : AxiomOfChoice V) {m S c f k : V} (hm : IsNontrivialMeasure m S)
    (hc : IsPositiveSplitChoice (measureNullIdeal m S) S c) (hf : IsFunctionOnto f S k)
    (hparts : ∀ x, x ∈ˢ S → inverseImage f (sing (value f x)) = nullBranchPart (measureNullIdeal m S) S c x ∧
      nullBranchPart (measureNullIdeal m S) S c x ∈ˢ measureNullIdeal m S) :
    IsAtomlessMeasure (measurePushforward m f k) k := by
  let I := measureNullIdeal m S
  let ν := measurePushforward m f k
  have hν : IsNontrivialMeasure ν k := (measurePushforward_nontrivial_iff hm.probability hf.1).mpr
    (fun i hi => (mem_measureNullIdeal.mp (all_fibres_null hf hparts i hi)).2)
  refine ⟨hν, ?_⟩
  intro Z hZ
  let Y := inverseImage f Z
  have hYS : Y ⊆ˢ S := fun _ h => ((preimage_mem_iff hf.1).mp h).1
  have hpos : ¬ Y ∈ˢ I := by
    intro h
    exact hZ.2.1.2 (((measurePushforward_value hZ.1).trans (mem_measureNullIdeal.mp h).2).symm)
  have hI := hm.sigmaSaturatedNullIdeal hAC.countableChoice
  obtain ⟨a, ha, A, hA, hleft, hright⟩ := positiveSplitLevel_splits_positive hAC hI hc hYS hpos
  have hAS : A ⊆ˢ S := mem_power.mp (mem_sep.mp hA).1
  let T := directImage f A
  have hSat : ∀ x, x ∈ˢ S → (value f x ∈ˢ T ↔ x ∈ˢ A) := by
    intro x hx
    constructor
    · intro hv
      obtain ⟨y, hyA, _, he⟩ := (mem_directImage_iff_value hf.1.1).mp hv
      have hy := hAS _ hyA
      have hxpart : x ∈ˢ nullBranchPart I S c y := (hparts y hy).1 ▸
        (preimage_mem_iff hf.1).mpr ⟨hx, mem_sing.mpr he⟩
      exact nullBranchPart_subset_positive_class hI hc ha hA hyA x hxpart
    · intro hxA
      exact (mem_directImage_iff_value hf.1.1).mpr ⟨x, hxA, hf.1.2.1.symm ▸ hx, rfl⟩
  let B := inter Z T
  have hBZ : B ⊆ˢ Z := fun _ h => (mem_inter.mp h).1
  have hBk : B ⊆ˢ k := Subset.trans hBZ hZ.1
  have hpreB : inverseImage f B = inter Y A := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨hxS, hv⟩ := (preimage_mem_iff hf.1).mp hx
      obtain ⟨hxZ, hxT⟩ := mem_inter.mp hv
      exact mem_inter.mpr ⟨(preimage_mem_iff hf.1).mpr ⟨hxS, hxZ⟩, (hSat x hxS).mp hxT⟩
    · intro hx
      obtain ⟨hxY, hxA⟩ := mem_inter.mp hx
      obtain ⟨hxS, hxZ⟩ := (preimage_mem_iff hf.1).mp hxY
      exact (preimage_mem_iff hf.1).mpr ⟨hxS, mem_inter.mpr ⟨hxZ, (hSat x hxS).mpr hxA⟩⟩
  have hpreC : inverseImage f (diff Z B) = diff Y A := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨hxS, hxZB⟩ := (preimage_mem_iff hf.1).mp hx
      obtain ⟨hxZ, hxBn⟩ := mem_diff.mp hxZB
      exact mem_diff.mpr ⟨(preimage_mem_iff hf.1).mpr ⟨hxS, hxZ⟩,
        fun hxA => hxBn (mem_inter.mpr ⟨hxZ, (hSat x hxS).mpr hxA⟩)⟩
    · intro hx
      obtain ⟨hxY, hxAn⟩ := mem_diff.mp hx
      obtain ⟨hxS, hxZ⟩ := (preimage_mem_iff hf.1).mp hxY
      exact (preimage_mem_iff hf.1).mpr ⟨hxS, mem_diff.mpr ⟨hxZ,
        fun hxB => hxAn ((hSat x hxS).mp (mem_inter.mp hxB).2)⟩⟩
  rcases hZ.2.2 B hBZ with hz | hfull
  · apply hleft
    have hv := (measurePushforward_value (m := m) (f := f) hBk).symm.trans hz
    rw [hpreB] at hv
    exact mem_measureNullIdeal.mpr ⟨fun _ h => hYS _ (mem_inter.mp h).1, hv⟩
  · apply hright
    have he := (probability_same_mass_iff_null_remainder hν.probability hZ.1 hBZ).mp hfull
    have hv := (measurePushforward_value (m := m) (f := f)
      (show diff Z B ⊆ˢ k from Subset.trans sep_subset hZ.1)).symm.trans he
    rw [hpreC] at hv
    exact mem_measureNullIdeal.mpr ⟨fun _ h => hYS _ (mem_diff.mp h).1, hv⟩

/-- **Source:** Jech, Chapter 10, Lemma 10.9(ii), p.130.
**Statement:** A countably complete sigma-saturated ideal has a prime positive restriction or induces such an ideal on a cardinal at most the continuum.
**Proof:** In the absence of a prime restriction, split every positive set and push the ideal through the null branch partition.
**Formalization:** Both the positive restriction and the induced ideal use actual internal sets and the second alternative gives the onto label graph.
**Axiom note:** Choice is used in selecting splits and indexing the branch parts. -/
theorem lemma_10_9_ii (hAC : AxiomOfChoice V) {I S : V} (hI : IsSigmaSaturatedSetIdealOn I S) :
    (∃ A, A ⊆ˢ S ∧ ¬ A ∈ˢ I ∧ IsPrimeIdealOn (idealRestriction I A) A) ∨
      ∃ k, IsCardinal k ∧ k ⊆ˢ continuum hAC (omega : V) ∧
        ∃ f, IsFunctionOnto f S k ∧ (∀ i, i ∈ˢ k → inverseImage f (sing i) ∈ˢ I) ∧
          IsSigmaSaturatedSetIdealOn (pushforwardIdeal f I k) k := by
  rcases prime_or_splits hI.toIsIdealOn with hp | hs
  · exact Or.inl hp
  · obtain ⟨c, hc⟩ := positiveSplitChoice_exists hAC hs
    obtain ⟨k, hk, hbound, f, hf, h⟩ := nullBranchPartition hAC hI hc
    have hn := all_fibres_null hf h
    exact Or.inr ⟨k, hk, hbound, f, hf, hn, pushforwardIdeal_sigmaSaturated hI hf.1 hn⟩

private theorem ideal_prime_restriction_measurable {I k A : V} (hk : IsCardinal k)
    (hI : IsSigmaSaturatedSetIdealOn I k) (hK : IsKappaCompleteIdealOn I k k)
    (hA : A ⊆ˢ k) (hpos : ¬ A ∈ˢ I) (hp : IsPrimeIdealOn (idealRestriction I A) A) :
    IsMeasurableCardinal k := by
  let f := graph A id
  let J := pushforwardIdeal f (idealRestriction I A) k
  have hf : IsFunctionFrom f A k := graph_isFunctionFrom hA
  have hJA := idealRestriction_kappaComplete hK hA hpos
  have hJ := pushforwardIdeal_kappaComplete hk hJA hf
  have hprime : IsPrimeIdealOn J k := by
    refine ⟨hJ.toIsIdealOn, ?_⟩
    intro X hX
    have hpre : inverseImage f X ⊆ˢ A := (fun _ hx => ((preimage_mem_iff hf).mp hx).1)
    rcases hp.decides hpre with h | h
    · exact Or.inl (mem_pushforwardIdeal.mpr ⟨hX, h⟩)
    · apply Or.inr
      refine mem_pushforwardIdeal.mpr ⟨sep_subset, ?_⟩
      rwa [preimage_relativeComplement hf]
  have hsing : ∀ x, x ∈ˢ k → sing x ∈ˢ J := by
    intro x hx
    have hsub : inverseImage f (sing x) ⊆ˢ sing x := by
      intro z hz
      have h := (preimage_mem_iff hf).mp hz
      have hv := h.2
      rwa [value_graph_on _ _ h.1] at hv
    exact mem_pushforwardIdeal.mpr ⟨fun y hy => (mem_sing.mp hy).symm ▸ hx,
      mem_idealRestriction.mpr ⟨fun y hy => ((preimage_mem_iff hf).mp hy).1,
        hI.downwards (hI.singleton_mem x hx) hsub⟩⟩
  have hunc : (omega : V) ∈ˢ k := by
    rcases hk.ordinal.trichotomy ordinal_omega with h | h | h
    · exact (hI.not_countable (Or.inl (natural_finiteSet h))).elim
    · exact (hI.not_countable (h.symm ▸ Or.inr omega_countable)).elim
    · exact h
  refine ⟨hk, hunc, dualFamily k J, ⟨hprime.dual, hJ.dual.small_inter_mem, ?_⟩⟩
  intro hp
  obtain ⟨x, hx, he⟩ := hprime.dual.principal_iff_point.mp hp
  have hsub : sing x ⊆ˢ k := fun _ hy => (mem_sing.mp hy).symm ▸ hx
  have hbig : sing x ∈ˢ dualFamily k J :=
    he.symm ▸ mem_principalFilter.mpr ⟨hsub, Subset.refl _⟩
  have hcom : diff k (sing x) ∈ˢ J := (mem_dualFamily.mp hbig).2
  have hu := hJ.toIsIdealOn.union_mem (hsing x hx) hcom
  apply hJ.whole_not_mem (hJ.downwards hu ?_)
  intro y hy
  classical
  by_cases hyx : y ∈ˢ sing x
  · exact mem_binUnion.mpr (Or.inl hyx)
  · exact mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨hy, hyx⟩))

private theorem kappaComplete_no_small_null_fibres {I S k a f : V} (hk : IsCardinal k)
    (hI : IsKappaCompleteIdealOn I S k) (ha : CardinalLT a k) (hf : IsFunctionFrom f S a)
    (hn : ∀ i, i ∈ˢ a → inverseImage f (sing i) ∈ˢ I) : False := by
  let H := image (fun i => inverseImage f (sing i)) a
  have hH : H ⊆ˢ I := by
    intro B hB
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hB
    exact hn i hi
  have hu : sUnion H = S := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
      exact hI.mem_subset (hH A hA) _ hxA
    · intro hx
      have hi := function_value_mem hf hx
      exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨value f x, hi, rfl⟩,
        (preimage_mem_iff hf).mpr ⟨hx, mem_sing.mpr rfl⟩⟩
  exact hI.whole_not_mem (hu ▸ hI.small_union_mem hH (cardinalSmall_image hk ha _))

/-- **Source:** Jech, Chapter 10, ideal form of Corollary 10.10, p.131.
**Statement:** A cardinal with a kappa-complete sigma-saturated ideal is measurable or at most the continuum.
**Proof:** A prime positive restriction yields a nonprincipal complete ultrafilter on the cardinal. Otherwise a smaller null-fiber partition would violate completeness.
**Formalization:** The measurable alternative constructs an internal dual ultrafilter and the size bound compares actual cardinal ordinals.
**Axiom note:** Choice supplies the partition from Lemma 10.9(ii). -/
theorem corollary_10_10_ideal (hAC : AxiomOfChoice V) {I k : V} (hk : IsCardinal k)
    (hI : IsSigmaSaturatedSetIdealOn I k) (hK : IsKappaCompleteIdealOn I k k) :
    IsMeasurableCardinal k ∨ k ⊆ˢ continuum hAC (omega : V) := by
  rcases lemma_10_9_ii hAC hI with ⟨A, hA, hpos, hp⟩ | ⟨a, ha, hbound, f, hf, hn, _⟩
  · exact Or.inl (ideal_prime_restriction_measurable hk hI hK hA hpos hp)
  · refine Or.inr ?_
    rcases hk.ordinal.subset_total ha.ordinal with h | h
    · exact Subset.trans h hbound
    · rcases (ha.ordinal.subset_iff hk.ordinal).mp h with he | hlt
      · exact he ▸ hbound
      · exact (kappaComplete_no_small_null_fibres hk hK ((cardinalLT_iff_mem_of_cardinals ha hk).mpr hlt)
          hf.1 hn).elim

/-- **Source:** Jech, Chapter 10, Corollary 10.10, p.131.
**Statement:** A real-valued measurable cardinal is measurable or at most the continuum.
**Proof:** Apply the ideal alternative to the measure's complete saturated null ideal.
**Formalization:** The proof preserves the distinction between the two notions of cardinal measure.
**Axiom note:** Choice supplies countable saturation and the bound from Lemma 10.9(ii). -/
theorem corollary_10_10 (hAC : AxiomOfChoice V) {k : V} (hk : IsRealValuedMeasurableCardinal k) :
    IsMeasurableCardinal k ∨ k ⊆ˢ continuum hAC (omega : V) := by
  obtain ⟨m, hm⟩ := hk.2.2
  exact corollary_10_10_ideal hAC hk.1 (hm.toIsNontrivialMeasure.sigmaSaturatedNullIdeal hAC.countableChoice)
    (hm.nullIdeal_kappaComplete hk.1)


private theorem least_countablyCompleteUltrafilter_below (hAC : AxiomOfChoice V) {S : V}
    (hS : HasNonprincipalCountablyCompleteUltrafilter S) :
    ∃ k, IsLeastCountablyCompleteUltrafilterCardinal k ∧ k ⊆ˢ cardinality hAC S := by
  obtain ⟨U, hU, hC, hn⟩ := hS
  obtain ⟨f, hf⟩ := cardinality_equinumerous hAC S
  have hT : HasNonprincipalCountablyCompleteUltrafilter (cardinality hAC S) :=
    ⟨pushforwardFilter f U _, exercise_7_5 hU hf.1, countablyCompleteFilter_pushforward hC hf.1,
      injective_pushforward_nonprincipal hU hn ⟨hf.1, hf.2.1⟩⟩
  obtain ⟨k, hk, hleast⟩ := ordinal_class_least
    (fun k => IsCardinal k ∧ HasNonprincipalCountablyCompleteUltrafilter k) (fun _ h => h.1.ordinal)
    ⟨_, cardinality_isCardinal hAC S, hT⟩
  refine ⟨k, ⟨hk.1, hk.2, ?_⟩, ?_⟩
  · intro a ha hak hA
    rcases hleast a ⟨ha, hA⟩ with h | h
    · exact hk.1.ordinal.not_mem_self (h ▸ hak)
    · exact hk.1.ordinal.mem_asymm hak h
  · rcases hleast _ ⟨cardinality_isCardinal hAC S, hT⟩ with h | h
    · rw [h]
      exact Subset.refl _
    · exact (cardinality_isCardinal hAC S).ordinal.subset_of_mem h

private theorem least_nontrivialMeasure_below {S m : V} (hk : IsCardinal S) (hm : IsNontrivialMeasure m S) :
    ∃ k, IsLeastNontrivialMeasureCardinal k ∧ k ⊆ˢ S := by
  obtain ⟨k, h, hleast⟩ := ordinal_class_least (fun k => IsCardinal k ∧ ∃ m, IsNontrivialMeasure m k)
    (fun _ h => h.1.ordinal) ⟨S, hk, m, hm⟩
  refine ⟨k, ⟨h.1, h.2, ?_⟩, ?_⟩
  · intro a ha hak hA
    rcases hleast a ⟨ha, hA⟩ with he | hs
    · exact h.1.ordinal.not_mem_self (he ▸ hak)
    · exact h.1.ordinal.mem_asymm hak hs
  · rcases hleast S ⟨hk, m, hm⟩ with he | hs
    · rw [he]
      exact Subset.refl _
    · exact hk.ordinal.subset_of_mem hs

/-- **Source:** Jech, Chapter 10, consequence of Lemma 10.4 following Corollary 10.10, p.131.
**Statement:** Every nontrivial measure on a carrier of size at most the continuum is atomless.
**Proof:** An atom yields a nonprincipal countably complete ultrafilter, and the least such cardinal is measurable. It cannot inject into the power set of omega, contradicting the size bound.
**Formalization:** Uses exact injection comparisons across the carrier, its cardinal and the internal power set.
**Axiom note:** Choice provides the cardinal representative of the carrier and the continuum bound. -/
theorem continuum_size_measure_atomless (hAC : AxiomOfChoice V) {m S : V}
    (hm : IsNontrivialMeasure m S) (hS : CardinalLE S (continuum hAC (omega : V))) :
    IsAtomlessMeasure m S := by
  refine ⟨hm, ?_⟩
  intro A ha
  obtain ⟨k, hleast, hbound⟩ := least_countablyCompleteUltrafilter_below hAC
    ⟨atomFullMeasureFamily m S A, atomFullMeasureFamily_ultrafilter hm ha,
      atomFullMeasureFamily_countablyComplete hm ha, atomFullMeasureFamily_nonprincipal hm ha⟩
  have hk := hleast.measurable
  obtain ⟨U, hu⟩ := hk.2.2
  have hinj := (cardinalLE_of_subset hbound).trans
    ((cardinality_equinumerous hAC S).symm.cardinalLE.trans hS)
  rw [continuum_eq_cardinality_power hAC omega] at hinj
  exact hu.not_injects_power_smaller hk.1 hk.2.1
    (hinj.trans (cardinality_equinumerous hAC (power (omega : V))).symm.cardinalLE)

private theorem measurePushforward_nontrivial_of_injection {m S T f : V} (hm : IsNontrivialMeasure m S)
    (hf : IsInjectionFrom f S T) : IsNontrivialMeasure (measurePushforward m f T) T := by
  classical
  apply (measurePushforward_nontrivial_iff hm.probability hf.1).mpr
  intro y _
  let A := inverseImage f (sing y)
  by_cases he : A = empty
  · rw [show inverseImage f (sing y) = empty from he, hm.empty_eq]
  · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr he
    have hx' := (preimage_mem_iff hf.1).mp hx
    have htail : A = sing x := by
      apply Subset.antisymm
      · intro z hz
        have hz' := (preimage_mem_iff hf.1).mp hz
        exact mem_sing.mpr (hf.value_injective hz'.1 hx'.1
          ((mem_sing.mp hz'.2).trans (mem_sing.mp hx'.2).symm))
      · intro z hz
        exact (mem_sing.mp hz).symm ▸ hx
    exact (congrArg (value m) htail).trans (hm.singleton_eq _ hx'.1)

/-- **Source:** Jech, Chapter 10, extension from a smaller cardinal to the continuum, p.131.
**Statement:** An atomless measure on a subset of the continuum extends by intersecting each set with the smaller carrier.
**Proof:** Push the measure through the carrier inclusion and evaluate its inverse images.
**Formalization:** Gives an actual atomless measure graph on the entire continuum cardinal and its exact extension rule. -/
theorem atomlessMeasure_extend_continuum (hAC : AxiomOfChoice V) {m k : V}
    (hm : IsAtomlessMeasure m k) (hk : k ⊆ˢ continuum hAC (omega : V)) :
    ∃ n, IsAtomlessMeasure n (continuum hAC (omega : V)) ∧
      ∀ B, B ⊆ˢ continuum hAC (omega : V) → value n B = value m (inter k B) := by
  let C := continuum hAC (omega : V)
  let f := graph k id
  have hf : IsInjectionFrom f k C := ⟨graph_isFunctionFrom hk, graph_isInjective (fun _ _ _ _ h => h)⟩
  refine ⟨measurePushforward m f C, continuum_size_measure_atomless hAC
    (measurePushforward_nontrivial_of_injection hm.toIsNontrivialMeasure hf) (cardinalLE_of_subset (Subset.refl _)), ?_⟩
  intro B hB
  rw [measurePushforward_value hB]
  congr 1
  apply ext
  intro x
  constructor
  · intro hx
    have h := (preimage_mem_iff hf.1).mp hx
    have hv : value f x = x := value_graph_on k id h.1
    exact mem_inter.mpr ⟨h.1, hv ▸ h.2⟩
  · intro hx
    have h := mem_inter.mp hx
    have hv : value f x = x := value_graph_on k id h.1
    exact (preimage_mem_iff hf.1).mpr ⟨h.1, hv.symm ▸ h.2⟩

/-- **Source:** Jech, Chapter 10, consequence of Lemma 10.9(i), p.131.
**Statement:** If an atomless measure exists, there is one on the continuum cardinal and one on the real line.
**Proof:** The branch-induced measure is atomless by the continuum bound. Extend it to the continuum cardinal and transport it to the equinumerous real carrier.
**Formalization:** Supplies both actual total measure graphs. -/
theorem atomlessMeasure_on_continuum_and_reals (hAC : AxiomOfChoice V) {m S : V}
    (hm : IsAtomlessMeasure m S) :
    (∃ n, IsAtomlessMeasure n (continuum hAC (omega : V))) ∧ ∃ n, IsAtomlessMeasure n (realSet : V) := by
  obtain ⟨c, hc, k, _, hbound, f, hf, hparts, _⟩ := lemma_10_9_i hAC hm
  have hA := exercise_10_2 hAC hm.toIsNontrivialMeasure hc hf hparts
  obtain ⟨n, hn, _⟩ := atomlessMeasure_extend_continuum hAC hA hbound
  have hEq : EquinumerousSets (realSet : V) (continuum hAC (omega : V)) := by
    rw [continuum_eq_cardinality_power]
    exact real_equinumerous_power_omega.trans (cardinality_equinumerous hAC _)
  obtain ⟨e, he⟩ := hEq.symm
  exact ⟨⟨n, hn⟩, measurePushforward n e realSet, continuum_size_measure_atomless hAC
    (measurePushforward_nontrivial_of_injection hn.toIsNontrivialMeasure ⟨he.1, he.2.1⟩) hEq.cardinalLE⟩

/-- **Source:** Jech, Chapter 10, Theorem 10.1 (Ulam), pp.126, 133.
**Statement:** A nontrivial countably additive measure gives either a two-valued measure on its carrier and an inaccessible cardinal at most its size, or an atomless measure on the continuum and a weakly inaccessible cardinal at most the continuum.
**Proof:** An atom yields the two-valued measure and bounds the least measurable cardinal. An atomless measure induces one on the continuum and bounds the least real-valued measurable cardinal.
**Formalization:** Each alternative includes the actual measure witness and the corresponding least measure-carrying cardinal.
**Axiom note:** Choice supplies the cardinal bounds, the branch partition, and Ulam's inaccessibility conclusions. -/
theorem theorem_10_1 (hAC : AxiomOfChoice V) {m S : V} (hm : IsNontrivialMeasure m S) :
    ((∃ n, IsTwoValuedMeasure n S) ∧ ∃ k, IsLeastCountablyCompleteUltrafilterCardinal k ∧
      IsInaccessibleCardinal hAC k ∧ k ⊆ˢ cardinality hAC S) ∨
    ((∃ n, IsAtomlessMeasure n (continuum hAC (omega : V))) ∧ ∃ k, IsLeastNontrivialMeasureCardinal k ∧
      IsWeaklyInaccessible k ∧ k ⊆ˢ continuum hAC (omega : V)) := by
  classical
  by_cases ha : ∃ A, IsMeasureAtom m S A
  · obtain ⟨A, hA⟩ := ha
    obtain ⟨n, hn, _⟩ := twoValuedMeasure_of_atom hm hA
    obtain ⟨k, hleast, hbound⟩ := least_countablyCompleteUltrafilter_below hAC
      ⟨atomFullMeasureFamily m S A, atomFullMeasureFamily_ultrafilter hm hA,
        atomFullMeasureFamily_countablyComplete hm hA, atomFullMeasureFamily_nonprincipal hm hA⟩
    exact Or.inl ⟨⟨n, hn⟩, k, hleast, lemma_10_4 hAC hleast.measurable, hbound⟩
  · have hmA : IsAtomlessMeasure m S := ⟨hm, fun A hA => ha ⟨A, hA⟩⟩
    obtain ⟨⟨n, hn⟩, _⟩ := atomlessMeasure_on_continuum_and_reals hAC hmA
    obtain ⟨k, hleast, hbound⟩ := least_nontrivialMeasure_below (continuum_isCardinal hAC omega)
      hn.toIsNontrivialMeasure
    exact Or.inr ⟨⟨n, hn⟩, k, hleast,
      corollary_10_15 hAC (hleast.realValued_measurable hAC.countableChoice), hbound⟩

end Jech.Chapter10
