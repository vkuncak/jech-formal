import Jech.Chapter10.OrdinalVitaliTranslations

/-!
# The local family of ordinal dyadic translates

For a set in the lower half of the unit interval, translation by the
ordinal dyadic radii keeps every image inside the unit interval. A
nonempty rationally separated set gives an injective translate graph.
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, local form of the Vitali argument, pp. 125, 137.
**Statement:** Translation preserves ordinal rational separation on real subsets.
**Proof:** The difference between two translated points equals their original difference.
**Formalization:** The translated points belong to the actual Replacement image. -/
theorem IsOrdinalRationallySeparated.translate {M t : V} (hM : IsOrdinalRationallySeparated M)
    (hMR : M ⊆ˢ realOrdinalSet) (ht : t ∈ˢ realOrdinalSet) :
    IsOrdinalRationallySeparated (ordinalRealTranslate t M) := by
  intro x hx y hy hq
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  rw [realOrdinalSub_add_both (hMR b hb) ht] at hq
  exact congrArg (fun z => realOrdinalAdd z t) (hM a ha b hb hq)

/-- **Source:** Jech, Chapter 10, local Vitali families in the argument after (10.2), p. 125.
**Definition:** The ordinal half-unit interval is the unit interval up to the first dyadic radius.
**Rationale:** Adding a nonnegative shift of at most the first radius keeps the set in the unit interval.
**Formalization:** Both the half endpoint and the enclosing interval use ordinal rational cuts. -/
noncomputable def ordinalHalfUnitInterval : V :=
  sep ordinalUnitInterval (fun x => x ⊆ˢ dyadicOrdinalRadius empty)

/-- **Source:** Jech, Chapter 10, the half-interval reduction after (10.2), p. 125.
**Statement:** Doubling the first ordinal dyadic radius gives the real unit cut.
**Proof:** Use the doubling identity for normalized ordinal weights and pass to their principal cuts.
**Formalization:** The radius and unit are actual ordinal rational cuts. -/
theorem ordinalFirstDyadic_double :
    realOrdinalAdd (dyadicOrdinalRadius (empty : V)) (dyadicOrdinalRadius empty) = realOrdinalOne := by
  have h := dyadicOrdinalWeight_mem (empty_mem_omega (V := V))
  change realOrdinalAdd (rationalOrdinalReal (dyadicOrdinalWeight (empty : V)))
    (rationalOrdinalReal (dyadicOrdinalWeight empty)) = realOrdinalOne
  rw [← rationalOrdinalReal_add h h, dyadicOrdinalWeight_first_double]
  rfl

/-- **Source:** Jech, Chapter 10, half-interval reduction for (10.2), p.125.
**Statement:** A half-unit point translated by a real between zero and one half remains in the unit interval.
**Proof:** Add the lower and upper bounds and use the doubled-half identity.
**Formalization:** Supplies the exact local-domain condition for translation invariance. -/
theorem ordinalHalfUnit_translate_subset {N q : V} (hN : N ⊆ˢ ordinalHalfUnitInterval)
    (hq : q ∈ˢ (realOrdinalSet : V)) (hq0 : realOrdinalZero ⊆ˢ q)
    (hqh : q ⊆ˢ dyadicOrdinalRadius empty) : ordinalRealTranslate q N ⊆ˢ ordinalUnitInterval := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  have h := mem_sep.mp (hN x hx)
  have hxI := mem_ordinalUnitInterval.mp h.1
  refine mem_ordinalUnitInterval.mpr ⟨realOrdinalAdd_mem hxI.1 hq, ?_, ?_⟩
  · have ha : realOrdinalAdd realOrdinalZero q ⊆ˢ realOrdinalAdd x q := realOrdinalAdd_mono_right hxI.2.1
    rw [realOrdinalZero_add hq] at ha
    exact Subset.trans hq0 ha
  · have ha : realOrdinalAdd x q ⊆ˢ realOrdinalAdd (dyadicOrdinalRadius empty) q := realOrdinalAdd_mono_right h.2
    have hb : realOrdinalAdd (dyadicOrdinalRadius empty) q ⊆ˢ
        realOrdinalAdd (dyadicOrdinalRadius empty) (dyadicOrdinalRadius empty) := by
      rw [realOrdinalAdd_comm (dyadicOrdinalRadius empty) q]
      exact realOrdinalAdd_mono_right hqh
    exact Subset.trans ha (ordinalFirstDyadic_double (V := V) ▸ hb)

/-- **Source:** Jech, Chapter 10, upper-half reduction for the translation-invariance obstruction, p.125.
**Statement:** Translating a unit subset whose points lie above one half by negative one half puts it inside the half-unit interval.
**Proof:** Compare the translated point with half minus half and one minus half, then cancel using the doubled-half identity.
**Formalization:** Every arithmetic input is in the existing real carrier. -/
theorem ordinalUpperHalf_translate_subset {N : V} (hN : N ⊆ˢ ordinalUnitInterval)
    (hlo : ∀ x, x ∈ˢ N → dyadicOrdinalRadius empty ⊆ˢ x) :
    ordinalRealTranslate (realOrdinalNeg (dyadicOrdinalRadius empty)) N ⊆ˢ (ordinalHalfUnitInterval : V) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  have h := mem_ordinalUnitInterval.mp (hN x hx)
  have hh : dyadicOrdinalRadius (empty : V) ∈ˢ realOrdinalSet := ordinalRationalReals_subset _ (ordinalDyadicRadius_rational empty_mem_omega)
  have hzR := realOrdinalAdd_mem h.1 (realOrdinalNeg_mem hh)
  have hz0 : realOrdinalZero ⊆ˢ realOrdinalAdd x (realOrdinalNeg (dyadicOrdinalRadius empty)) := by
    have ha := realOrdinalAdd_mono_right (z := realOrdinalNeg (dyadicOrdinalRadius empty)) (hlo x hx)
    rw [realOrdinalAdd_neg_cancel hh] at ha
    exact ha
  have hzh : realOrdinalAdd x (realOrdinalNeg (dyadicOrdinalRadius empty)) ⊆ˢ dyadicOrdinalRadius empty := by
    have ha := realOrdinalAdd_mono_right (z := realOrdinalNeg (dyadicOrdinalRadius empty)) h.2.2
    have he : realOrdinalAdd realOrdinalOne (realOrdinalNeg (dyadicOrdinalRadius (empty : V))) = dyadicOrdinalRadius empty := by
      rw [← ordinalFirstDyadic_double (V := V), realOrdinalAdd_assoc, realOrdinalAdd_neg_cancel hh, realOrdinalAdd_zero hh]
    rw [he] at ha
    exact ha
  have hh1 : dyadicOrdinalRadius (empty : V) ⊆ˢ realOrdinalOne :=
    (mem_sep.mp (ordinalDyadicRadius_mem_shiftParameters empty_mem_omega)).2.2
  exact mem_sep.mpr ⟨mem_ordinalUnitInterval.mpr ⟨hzR, hz0, Subset.trans hzh hh1⟩, hzh⟩

/-- **Source:** Jech, Chapter 10, local Vitali families after (10.2), p. 125.
**Definition:** The ordinal dyadic family consists of the translates by the ordinal dyadic radii.
**Rationale:** The shifts form a countable supply of distinct translates of a separated set.
**Formalization:** Replacement forms the image of actual omega. -/
noncomputable def ordinalDyadicTranslateFamily (N : V) : V :=
  image (fun n => ordinalRealTranslate (dyadicOrdinalRadius n) N) omega

/-- **Source:** Jech, Chapter 10, local Vitali families after (10.2), p. 125.
**Definition:** The ordinal dyadic translate graph sends each finite ordinal to the corresponding translated set.
**Rationale:** Its injectivity will witness that the family is infinite.
**Formalization:** Separation bounds the graph by omega times its image family. -/
noncomputable def ordinalDyadicTranslateGraph (N : V) : V :=
  boundedGraph omega (ordinalDyadicTranslateFamily N) (fun n => ordinalRealTranslate (dyadicOrdinalRadius n) N)

/-- **Source:** Jech, Chapter 10, countable additivity in the local Vitali argument, p. 125.
**Statement:** Every ordinal dyadic translate family is at most countable.
**Proof:** Take the image of the countable internal omega.
**Formalization:** The image map need not be injective for this countability assertion. -/
theorem ordinalDyadicTranslateFamily_countable (N : V) : AtMostCountable (ordinalDyadicTranslateFamily N) :=
  atMostCountable_image (Or.inr omega_countable) (fun n => ordinalRealTranslate (dyadicOrdinalRadius n) N)

/-- **Source:** Jech, Chapter 10, disjoint translates in the argument after (10.2), p. 125.
**Statement:** The ordinal dyadic family of a rationally separated real subset is pairwise disjoint.
**Proof:** Distinct translates have distinct rational shifts.
**Formalization:** The disjointness predicate is on the actual family of images. -/
theorem ordinalDyadicTranslateFamily_disjoint {N : V} (hN : IsOrdinalRationallySeparated N)
    (hNR : N ⊆ˢ realOrdinalSet) : PairwiseDisjoint (ordinalDyadicTranslateFamily N) := by
  intro A B hA hB hne
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hB
  exact ordinalRationalTranslates_disjoint hN hNR (ordinalDyadicRadius_rational hi)
    (ordinalDyadicRadius_rational hj) (fun he => hne (congrArg (fun q => ordinalRealTranslate q N) he))

/-- **Source:** Jech, Chapter 10, local bounded translates after (10.2), p. 125.
**Statement:** The union of all ordinal dyadic translates of a half-unit subset stays in the unit interval.
**Proof:** The shifts are positive and bounded by the first dyadic radius.
**Formalization:** The containment holds for the actual union of the native translate family. -/
theorem ordinalDyadicTranslateFamily_bounded {N : V} (hN : N ⊆ˢ ordinalHalfUnitInterval) :
    sUnion (ordinalDyadicTranslateFamily N) ⊆ˢ (ordinalUnitInterval : V) := by
  intro x hx
  obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hA
  have hle : dyadicOrdinalRadius n ⊆ˢ dyadicOrdinalRadius empty := by
    by_cases he : n = empty
    · rw [he]
      exact Subset.refl _
    · exact (ordinalDyadicRadius_strict empty_mem_omega hn ((ordinal_natural hn).zero_mem_iff.mpr he)).1
  exact ordinalHalfUnit_translate_subset hN (ordinalRationalReals_subset _ (ordinalDyadicRadius_rational hn))
    (ordinalDyadicRadius_pos hn).1 hle x hxA

/-- **Source:** Jech, Chapter 10, infinitely many translates in the local Vitali argument, p. 125.
**Statement:** The ordinal dyadic translate graph for a nonempty separated set is injective.
**Proof:** Equal translates contain a common point and force equal rational shifts, then equal ordinal indices.
**Formalization:** The bounded graph injects actual omega into the family of actual translated sets. -/
theorem ordinalDyadicTranslateGraph_injection {N : V} (hN : IsOrdinalRationallySeparated N)
    (hNR : N ⊆ˢ realOrdinalSet) (hne : ∃ x, x ∈ˢ N) :
    IsInjectionFrom (ordinalDyadicTranslateGraph N) omega (ordinalDyadicTranslateFamily N) := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨boundedGraph_isFunctionFrom (fun n hn => mem_image.mpr ⟨n, hn, rfl⟩), ?_⟩
  intro i j A hi hj
  obtain ⟨hi', _, hAi⟩ := kpair_mem_boundedGraph.mp hi
  obtain ⟨hj', _, hAj⟩ := kpair_mem_boundedGraph.mp hj
  have hr : dyadicOrdinalRadius i = dyadicOrdinalRadius j := by
    apply Classical.byContradiction
    intro hne'
    have hd := ordinalRationalTranslates_disjoint hN hNR
      (ordinalDyadicRadius_rational hi') (ordinalDyadicRadius_rational hj') hne'
    have hp : realOrdinalAdd x (dyadicOrdinalRadius i) ∈ˢ ordinalRealTranslate (dyadicOrdinalRadius i) N :=
      mem_image.mpr ⟨x, hx, rfl⟩
    exact hd _ hp ((hAi.symm.trans hAj) ▸ hp)
  rcases (ordinal_natural hi').trichotomy (ordinal_natural hj') with hij | hij | hji
  · exact ((ordinalDyadicRadius_strict hi' hj' hij).2 hr.symm).elim
  · exact hij
  · exact ((ordinalDyadicRadius_strict hj' hi' hji).2 hr).elim

/-- **Source:** Jech, Chapter 10, infinitely many translates in the local Vitali argument, p. 125.
**Statement:** The ordinal dyadic family of a nonempty rationally separated real subset is infinite.
**Proof:** Its internal omega injection witnesses Dedekind infinitude.
**Formalization:** The proof uses the exact ordinal dyadic translate graph. -/
theorem ordinalDyadicTranslateFamily_infinite {N : V} (hN : IsOrdinalRationallySeparated N)
    (hNR : N ⊆ˢ realOrdinalSet) (hne : ∃ x, x ∈ˢ N) :
    InfiniteSet (ordinalDyadicTranslateFamily N) :=
  (dedekindInfinite_of_omega_cardinalLE ⟨_, ordinalDyadicTranslateGraph_injection hN hNR hne⟩).infinite

end Jech.Chapter10
