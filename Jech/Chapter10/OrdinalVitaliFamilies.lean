import Jech.Chapter10.OrdinalVitaliTranslations

/-!
# Bounded families of ordinal real translates

The bounded rational family covers the unit interval and fits inside
the interval from minus one to two. A second family, indexed by ordinal
dyadic radii, fits inside the unit interval when its starting set lies
in the lower half. Their shift-to-translate graphs have the exact
translated families as their codomains.
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, bounded translates in Exercise 10.1, p. 137.
**Definition:** The ordinal Vitali family consists of the translates by the allowed rational shifts.
**Rationale:** Its actual union is the subject of the covering argument.
**Formalization:** The family is a Replacement image of the bounded rational shift carrier. -/
noncomputable def ordinalVitaliTranslateFamily (M : V) : V :=
  image (fun q => ordinalRealTranslate q M) ordinalRationalShiftParameters

/-- **Source:** Jech, Chapter 10, translated families in Exercise 10.1, p. 137.
**Definition:** The ordinal Vitali shift graph pairs a shift with the corresponding translated set.
**Rationale:** A graph with this domain and range witnesses the size of the translated family.
**Formalization:** The graph is bounded by the exact parameter and family product. -/
noncomputable def ordinalVitaliTranslateGraph (M : V) : V :=
  boundedGraph ordinalRationalShiftParameters (ordinalVitaliTranslateFamily M) (fun q => ordinalRealTranslate q M)

/-- **Source:** Jech, Chapter 10, bounded containing interval in Exercise 10.1, p. 137.
**Definition:** The bounding interval runs from minus one to two.
**Rationale:** This is a fixed bounded interval containing every allowed translate of the unit interval.
**Formalization:** Its endpoints and order use the ordinal real cut field. -/
noncomputable def ordinalVitaliBoundingInterval : V :=
  closedOrderInterval CutLT realOrdinalSet (realOrdinalNeg realOrdinalOne) (realOrdinalAdd realOrdinalOne realOrdinalOne)

/-- **Source:** Jech, Chapter 10, countable families in Exercise 10.1, p. 137.
**Statement:** Every ordinal Vitali translate family is at most countable.
**Proof:** Use countability of the shift carrier and take its image.
**Formalization:** The image and counting witness are internal sets. -/
theorem ordinalVitaliTranslateFamily_countable (M : V) : AtMostCountable (ordinalVitaliTranslateFamily M) :=
  atMostCountable_image ordinalRationalShiftParameters_countable (fun q => ordinalRealTranslate q M)

/-- **Source:** Jech, Chapter 10, disjoint translates in Exercise 10.1, p. 137.
**Statement:** The ordinal Vitali translate family of a representative set is pairwise disjoint.
**Proof:** Distinct family members have distinct shifts and distinct rational shifts have disjoint translates.
**Formalization:** Disjointness concerns the actual image sets. -/
theorem ordinalVitaliTranslateFamily_disjoint {M : V} (hM : IsOrdinalVitaliRepresentative M) :
    PairwiseDisjoint (ordinalVitaliTranslateFamily M) := by
  intro A B hA hB hne
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hA
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hB
  exact ordinalRationalTranslates_disjoint hM.2.1 (Subset.trans hM.1 ordinalUnitInterval_subset)
    (mem_sep.mp hr).1 (mem_sep.mp hs).1 (fun he => hne (congrArg (fun q => ordinalRealTranslate q M) he))

/-- **Source:** Jech, Chapter 10, the first inclusion in Exercise 10.1, p. 137.
**Statement:** The union of the ordinal Vitali translates covers the entire unit interval.
**Proof:** Use a representative with rational difference and the unit-interval bounds on the difference.
**Formalization:** The point belongs to the translate by its actual ordinal rational difference. -/
theorem ordinalVitaliTranslateFamily_covers {M : V} (hM : IsOrdinalVitaliRepresentative M) :
    (ordinalUnitInterval : V) ⊆ˢ sUnion (ordinalVitaliTranslateFamily M) := by
  intro x hx
  obtain ⟨y, hy, hq⟩ := hM.rational_cover hx
  have hbounds := ordinalUnitDifference_bounds hx (hM.1 y hy)
  have hpar : realOrdinalSub x y ∈ˢ ordinalRationalShiftParameters := mem_sep.mpr ⟨hq, hbounds⟩
  refine mem_sUnion.mpr ⟨ordinalRealTranslate (realOrdinalSub x y) M, mem_image.mpr ⟨_, hpar, rfl⟩, ?_⟩
  refine mem_image.mpr ⟨y, hy, ?_⟩
  rw [realOrdinalAdd_comm]
  exact (realOrdinalSub_add_cancel (ordinalUnitInterval_subset x hx)
    (ordinalUnitInterval_subset y (hM.1 y hy))).symm

private theorem add_mono_left {a b c : V} (hab : a ⊆ˢ b) : realOrdinalAdd c a ⊆ˢ realOrdinalAdd c b := by
  rw [realOrdinalAdd_comm c a, realOrdinalAdd_comm c b]
  exact realOrdinalAdd_mono_right hab

private theorem cutLT_or_eq_of_subset {a b : V} (hab : a ⊆ˢ b) : CutLT a b ∨ a = b := by
  by_cases he : a = b
  · exact Or.inr he
  · exact Or.inl ⟨hab, he⟩

/-- **Source:** Jech, Chapter 10, the second inclusion in Exercise 10.1, p. 137.
**Statement:** Every bounded ordinal rational translate of a unit-interval subset lies in the interval from minus one to two.
**Proof:** Add the endpoint bounds of each original point and its shift.
**Formalization:** The containment is an inclusion of actual cut sets. -/
theorem ordinalVitaliTranslateFamily_bounded {M : V} (hM : M ⊆ˢ ordinalUnitInterval) :
    sUnion (ordinalVitaliTranslateFamily M) ⊆ˢ (ordinalVitaliBoundingInterval : V) := by
  intro x hx
  obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hA
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hxA
  have h : y ∈ˢ realOrdinalSet ∧ realOrdinalZero ⊆ˢ y ∧ y ⊆ˢ realOrdinalOne := mem_sep.mp (hM y hy)
  have h' : q ∈ˢ ordinalRationalReals ∧ realOrdinalNeg realOrdinalOne ⊆ˢ q ∧ q ⊆ˢ realOrdinalOne :=
    mem_sep.mp hq
  have hqR := ordinalRationalReals_subset q h'.1
  have hlo : realOrdinalNeg realOrdinalOne ⊆ˢ realOrdinalAdd y q := by
    have hle : realOrdinalAdd realOrdinalZero (realOrdinalNeg realOrdinalOne) ⊆ˢ
        realOrdinalAdd y (realOrdinalNeg realOrdinalOne) := realOrdinalAdd_mono_right h.2.1
    rw [realOrdinalZero_add (realOrdinalNeg_mem realOrdinalOne_mem)] at hle
    exact Subset.trans hle (add_mono_left h'.2.1)
  have hhi : realOrdinalAdd y q ⊆ˢ realOrdinalAdd realOrdinalOne realOrdinalOne :=
    Subset.trans (realOrdinalAdd_mono_right h.2.2) (add_mono_left h'.2.2)
  exact mem_closedOrderInterval.mpr ⟨realOrdinalAdd_mem h.1 hqR,
    cutLT_or_eq_of_subset hlo, cutLT_or_eq_of_subset hhi⟩

/-- **Source:** Jech, Chapter 10, distinct translates in Exercise 10.1, p. 137.
**Statement:** The ordinal rational shift-to-translate graph of a Vitali representative set is injective.
**Proof:** A representative of zero makes translates nonempty, and distinct shifts would give disjoint translates.
**Formalization:** The bounded graph has the translated family as codomain. -/
theorem ordinalVitaliTranslateGraph_injection {M : V} (hM : IsOrdinalVitaliRepresentative M) :
    IsInjectionFrom (ordinalVitaliTranslateGraph M) ordinalRationalShiftParameters (ordinalVitaliTranslateFamily M) := by
  obtain ⟨x, hx, _⟩ := hM.rational_cover ordinalUnitInterval_zero
  refine ⟨boundedGraph_isFunctionFrom (fun q hq => mem_image.mpr ⟨q, hq, rfl⟩), ?_⟩
  intro r s A hr hs
  obtain ⟨hr', _, hAr⟩ := kpair_mem_boundedGraph.mp hr
  obtain ⟨hs', _, hAs⟩ := kpair_mem_boundedGraph.mp hs
  apply Classical.byContradiction
  intro hne
  have hd := ordinalRationalTranslates_disjoint hM.2.1 (Subset.trans hM.1 ordinalUnitInterval_subset)
    (mem_sep.mp hr').1 (mem_sep.mp hs').1 hne
  have hp : realOrdinalAdd x r ∈ˢ ordinalRealTranslate r M := mem_image.mpr ⟨x, hx, rfl⟩
  exact hd _ hp ((hAr.symm.trans hAs) ▸ hp)

/-- **Source:** Jech, Chapter 10, infinite disjoint families in Exercise 10.1, p. 137.
**Statement:** The ordinal Vitali translate family is infinite.
**Proof:** Compose the ordinal dyadic shift injection with the shift-to-translate injection.
**Formalization:** An actual injection from omega witnesses Dedekind infinitude. -/
theorem ordinalVitaliTranslateFamily_infinite {M : V} (hM : IsOrdinalVitaliRepresentative M) :
    InfiniteSet (ordinalVitaliTranslateFamily M) := by
  have hle : CardinalLE (omega : V) (ordinalVitaliTranslateFamily M) :=
    (show CardinalLE (omega : V) ordinalRationalShiftParameters from ⟨_, ordinalDyadicShift_injection⟩).trans
      ⟨_, ordinalVitaliTranslateGraph_injection hM⟩
  exact (dedekindInfinite_of_omega_cardinalLE hle).infinite

end Jech.Chapter10
