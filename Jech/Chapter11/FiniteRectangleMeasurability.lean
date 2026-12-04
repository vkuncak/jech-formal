import Jech.Chapter11.FiniteRectangleOuterMeasure
import Jech.Chapter11.PlaneMeasurability

/-!
# Coordinate cuts of finite-dimensional rectangles

A cut in a single coordinate gives two finite rectangles. The cuts
in that coordinate split its interval length additively, so the two
volumes add to the original one. The one-rectangle outer bounds then
prove the Carathéodory condition for every coordinate lower ray.
Intersect coordinate strips to obtain measurability of each rectangle.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def atCoordinate (A : V → V) (j Z : V) (i : V) : V := by
  classical
  exact if i = j then Z else A i

omit [SetTheory V] in
private theorem atCoordinate_self (A : V → V) (j Z : V) : atCoordinate A j Z j = Z := by
  classical
  rw [atCoordinate, ite_eq_left rfl]

omit [SetTheory V] in
private theorem atCoordinate_ne {A : V → V} {j Z i : V} (h : i ≠ j) : atCoordinate A j Z i = A i := by
  classical
  rw [atCoordinate, ite_eq_right h]

/-- **Source:** Jech, Chapter 11, coordinate strips in Euclidean products, p. 147.
**Definition:** Restrict one coordinate to a given set and leave every other coordinate in the real carrier.
**Rationale:** Using lower rays as the restricted sets gives the elementary measurable coordinate tests.
**Formalization:** The strip has the same finite Cartesian presentation as the ambient real product. -/
noncomputable def finiteRectangleSlab (n j Z : V) : V := finiteCartesian (atCoordinate (fun _ => realSet) j Z) n

private theorem mem_product_components {p A B : V} :
    p ∈ˢ prod A B ↔ pairFirst p ∈ˢ A ∧ pairSecond p ∈ˢ B ∧ p = kpair (pairFirst p) (pairSecond p) :=
  ⟨prod_coordinates, fun ⟨hA, hB, he⟩ => he.symm ▸ kpair_mem_prod.mpr ⟨hA, hB⟩⟩

private theorem product_inter (A B C D : V) : inter (prod A B) (prod C D) = prod (inter A C) (inter B D) := by
  apply ext
  intro p
  simp only [mem_product_components, mem_inter]
  grind

private theorem product_diff_left {A B C D : V} (hB : B ⊆ˢ D) :
    diff (prod A B) (prod C D) = prod (diff A C) B := by
  apply ext
  intro p
  simp only [mem_diff, mem_product_components]
  have hb : pairSecond p ∈ˢ B → pairSecond p ∈ˢ D := hB _
  grind

private theorem product_diff_right {A B C D : V} (hA : A ⊆ˢ C) :
    diff (prod A B) (prod C D) = prod A (diff B D) := by
  apply ext
  intro p
  simp only [mem_diff, mem_product_components]
  have ha : pairFirst p ∈ˢ A → pairFirst p ∈ˢ C := hA _
  grind

private theorem inter_of_sub {A B : V} (h : A ⊆ˢ B) : inter A B = A :=
  Subset.antisymm (inter_subset_left _ _) (fun x hx => mem_inter.mpr ⟨hx, h x hx⟩)

private theorem finiteCartesian_inter (A B : V → V) {n : V} (hn : n ∈ˢ (omega : V)) :
    inter (finiteCartesian A n) (finiteCartesian B n) = finiteCartesian (fun i => inter (A i) (B i)) n := by
  apply natural_induction (fun n => inter (finiteCartesian A n) (finiteCartesian B n) =
    finiteCartesian (fun i => inter (A i) (B i)) n) ?_ ?_ hn
  · rw [finiteCartesian_zero, finiteCartesian_zero, finiteCartesian_zero, inter_of_sub (Subset.refl _)]
  · intro n hn ih
    rw [finiteCartesian_succ A hn, finiteCartesian_succ B hn, finiteCartesian_succ _ hn, product_inter, ih]

private theorem finiteCartesian_inter_coordinate {A B : V → V} {j Z n : V} (hn : n ∈ˢ (omega : V))
    (h : ∀ i, i ∈ˢ n → A i ⊆ˢ B i) :
    inter (finiteCartesian A n) (finiteCartesian (atCoordinate B j Z) n) =
      finiteCartesian (atCoordinate A j (inter (A j) Z)) n := by
  classical
  rw [finiteCartesian_inter _ _ hn]
  apply finiteCartesian_congr hn
  intro i hi
  by_cases hj : i = j
  · subst i
    rw [atCoordinate_self, atCoordinate_self]
  · rw [atCoordinate_ne hj, atCoordinate_ne hj, inter_of_sub (h i hi)]

private theorem finiteCartesian_diff_coordinate {A B : V → V} {j Z n : V} (hn : n ∈ˢ (omega : V))
    (hj : j ∈ˢ n) (h : ∀ i, i ∈ˢ n → A i ⊆ˢ B i) :
    diff (finiteCartesian A n) (finiteCartesian (atCoordinate B j Z) n) =
      finiteCartesian (atCoordinate A j (diff (A j) Z)) n := by
  classical
  apply natural_induction (fun n => j ∈ˢ n → (∀ i, i ∈ˢ n → A i ⊆ˢ B i) →
    diff (finiteCartesian A n) (finiteCartesian (atCoordinate B j Z) n) =
      finiteCartesian (atCoordinate A j (diff (A j) Z)) n) ?_ ?_ hn hj h
  · intro hj _
    exact (not_mem_empty _ hj).elim
  · intro n hn ih hj h
    have hpre : ∀ i, i ∈ˢ n → A i ⊆ˢ B i := fun i hi => h i (mem_vsucc.mpr (Or.inl hi))
    rw [finiteCartesian_succ A hn, finiteCartesian_succ (atCoordinate B j Z) hn,
      finiteCartesian_succ (atCoordinate A j (diff (A j) Z)) hn]
    rcases mem_vsucc.mp hj with hjn | he
    · have hne : n ≠ j := fun he => (ordinal_natural hn).not_mem_self (he.symm ▸ hjn)
      rw [atCoordinate_ne hne, atCoordinate_ne hne,
        product_diff_left (h n (self_mem_vsucc n)), ih hjn hpre]
    · subst j
      rw [atCoordinate_self, atCoordinate_self]
      have hb : finiteCartesian (atCoordinate B n Z) n = finiteCartesian B n :=
        finiteCartesian_congr hn (fun i hi => atCoordinate_ne (fun he => (ordinal_natural hn).not_mem_self (he ▸ hi)))
      have ha : finiteCartesian (atCoordinate A n (diff (A n) Z)) n = finiteCartesian A n :=
        finiteCartesian_congr hn (fun i hi => atCoordinate_ne (fun he => (ordinal_natural hn).not_mem_self (he ▸ hi)))
      rw [hb, ha, product_diff_right (finiteCartesian_subset hn hpre)]

private noncomputable def changeCode (n p j w : V) : V := graph n (atCoordinate (value p) j w)

private theorem changeCode_value {n p j w i : V} (hi : i ∈ˢ n) :
    value (changeCode n p j w) i = atCoordinate (value p) j w i := value_graph_on _ _ hi

private theorem changeCode_mem {n p j w : V} (hp : p ∈ˢ finiteRectangleCodes n)
    (hw : w ∈ˢ (lebesgueIntervalCodes : V)) : changeCode n p j w ∈ˢ finiteRectangleCodes n := by
  classical
  apply mem_functionSet.mpr
  apply graph_isFunctionFrom
  intro i hi
  by_cases hj : i = j
  · subst i
    rw [atCoordinate_self]
    exact hw
  · rw [atCoordinate_ne hj]
    exact function_value_mem (mem_functionSet.mp hp) hi

private theorem rectangle_changeCode {n p j w : V} (hn : n ∈ˢ (omega : V)) :
    finiteRectangle n (changeCode n p j w) =
      finiteCartesian (atCoordinate (fun i => value lebesgueCoverSets (value p i)) j (value lebesgueCoverSets w)) n := by
  classical
  apply finiteCartesian_congr hn
  intro i hi
  rw [changeCode_value hi]
  by_cases hj : i = j
  · subst i
    rw [atCoordinate_self, atCoordinate_self]
  · rw [atCoordinate_ne hj, atCoordinate_ne hj]

/-- **Source:** Jech, Chapter 11, products of side lengths in (11.15), p. 147.
**Statement:** The volume only uses the coordinate values in the rectangle's dimension ordinal.
**Proof:** Both initial products are one and the factors used at each successor are equal.
**Formalization:** Equality of finite ordinal side values suffices, even when the two input graphs have larger domains. -/
theorem finiteRectangleVolume_congr {n p q : V} (hn : n ∈ˢ (omega : V))
    (h : ∀ i, i ∈ˢ n → value p i = value q i) : finiteRectangleVolume n p = finiteRectangleVolume n q := by
  apply natural_induction (fun n => (∀ i, i ∈ˢ n → value p i = value q i) →
    finiteRectangleVolume n p = finiteRectangleVolume n q) ?_ ?_ hn h
  · intro _
    rw [finiteRectangleVolume_zero, finiteRectangleVolume_zero]
  · intro n hn ih h
    rw [finiteRectangleVolume_succ _ hn, finiteRectangleVolume_succ _ hn,
      ih (fun i hi => h i (mem_vsucc.mpr (Or.inl hi))), h n (self_mem_vsucc n)]

private theorem volume_split {n p L R j : V} (hn : n ∈ˢ (omega : V)) (hj : j ∈ˢ n)
    (hp : ∀ i, i ∈ˢ n → value p i ∈ˢ lebesgueIntervalCodes)
    (hL : ∀ i, i ∈ˢ n → value L i ∈ˢ lebesgueIntervalCodes)
    (hR : ∀ i, i ∈ˢ n → value R i ∈ˢ lebesgueIntervalCodes)
    (hrest : ∀ i, i ∈ˢ n → i ≠ j → value L i = value p i ∧ value R i = value p i)
    (hcut : realAdd (value lebesgueCoverCosts (value L j)) (value lebesgueCoverCosts (value R j)) =
      value lebesgueCoverCosts (value p j)) :
    realAdd (finiteRectangleVolume n L) (finiteRectangleVolume n R) = finiteRectangleVolume n p := by
  apply natural_induction (fun n => j ∈ˢ n →
    (∀ i, i ∈ˢ n → value p i ∈ˢ lebesgueIntervalCodes) →
    (∀ i, i ∈ˢ n → value L i ∈ˢ lebesgueIntervalCodes) →
    (∀ i, i ∈ˢ n → value R i ∈ˢ lebesgueIntervalCodes) →
    (∀ i, i ∈ˢ n → i ≠ j → value L i = value p i ∧ value R i = value p i) →
    realAdd (finiteRectangleVolume n L) (finiteRectangleVolume n R) = finiteRectangleVolume n p)
    ?_ ?_ hn hj hp hL hR hrest
  · intro hj
    exact (not_mem_empty _ hj).elim
  · intro n hn hjPrev hj hp hL hR hrest
    let incl : ∀ i, i ∈ˢ n → i ∈ˢ vsucc n := fun _ hi => mem_vsucc.mpr (Or.inl hi)
    have hv := (finiteRectangleVolume_valid hn (fun i hi => hp i (incl i hi))).1
    have hvL := (finiteRectangleVolume_valid hn (fun i hi => hL i (incl i hi))).1
    have hvR := (finiteRectangleVolume_valid hn (fun i hi => hR i (incl i hi))).1
    have hlast := self_mem_vsucc n
    rw [finiteRectangleVolume_succ _ hn, finiteRectangleVolume_succ _ hn, finiteRectangleVolume_succ _ hn]
    rcases mem_vsucc.mp hj with hjn | he
    · have he := hrest n hlast (fun h => (ordinal_natural hn).not_mem_self (h.symm ▸ hjn))
      rw [he.1, he.2, ← realMul_add_left hvL hvR (intervalCost_real (hp n hlast)),
        hjPrev hjn (fun i hi => hp i (incl i hi)) (fun i hi => hL i (incl i hi))
          (fun i hi => hR i (incl i hi)) (fun i hi => hrest i (incl i hi))]
    · subst j
      have hne (i : V) (hi : i ∈ˢ n) : i ≠ n := fun he => (ordinal_natural hn).not_mem_self (he ▸ hi)
      have heL := finiteRectangleVolume_congr (p := L) (q := p) hn
        (fun i hi => (hrest i (incl i hi) (hne i hi)).1)
      have heR := finiteRectangleVolume_congr (p := R) (q := p) hn
        (fun i hi => (hrest i (incl i hi) (hne i hi)).2)
      rw [heL, heR, ← realMul_add hv (intervalCost_real (hL n hlast)) (intervalCost_real (hR n hlast)), hcut]

/-- **Source:** Jech, Chapter 11, measurable Euclidean rectangles, p. 147.
**Statement:** A coordinate cut of a valid rectangle gives two valid rectangle codes, and their volumes sum to the original volume.
**Proof:** Split the selected side at the real endpoint and leave all other sides unchanged. Distributivity gives additive volume.
**Formalization:** Both pieces are exact internal sets, including the cuts that leave an empty piece. -/
theorem finiteRectangle_cut {n p j r : V} (hn : n ∈ˢ (omega : V)) (hj : j ∈ˢ n)
    (hp : p ∈ˢ finiteRectangleCodes n) (hr : r ∈ˢ (realSet : V)) :
    ∃ L R, L ∈ˢ finiteRectangleCodes n ∧ R ∈ˢ finiteRectangleCodes n ∧
      inter (finiteRectangle n p) (finiteRectangleSlab n j (realLowerRay r)) = finiteRectangle n L ∧
      diff (finiteRectangle n p) (finiteRectangleSlab n j (realLowerRay r)) = finiteRectangle n R ∧
      realAdd (finiteRectangleVolume n L) (finiteRectangleVolume n R) = finiteRectangleVolume n p := by
  have hP := mem_functionSet.mp hp
  obtain ⟨l, u, hl, hu, hleft, hright, hlen⟩ := interval_code_split (function_value_mem hP hj) hr
  let L := changeCode n p j l
  let R := changeCode n p j u
  have hL := changeCode_mem (j := j) hp hl
  have hR := changeCode_mem (j := j) hp hu
  have hsub : ∀ i, i ∈ˢ n → value lebesgueCoverSets (value p i) ⊆ˢ realSet :=
    fun i hi => mem_power.mp (function_value_mem lebesgueCoverSets_function (function_value_mem hP hi))
  refine ⟨L, R, hL, hR, ?_, ?_, ?_⟩
  · rw [finiteRectangleSlab, finiteRectangle, finiteCartesian_inter_coordinate hn hsub, hleft]
    exact (rectangle_changeCode hn).symm
  · rw [finiteRectangleSlab, finiteRectangle, finiteCartesian_diff_coordinate hn hj hsub, hright]
    exact (rectangle_changeCode hn).symm
  · apply volume_split hn hj (fun i hi => function_value_mem hP hi)
      (fun i hi => function_value_mem (mem_functionSet.mp hL) hi)
      (fun i hi => function_value_mem (mem_functionSet.mp hR) hi)
    · intro i hi hij
      rw [changeCode_value hi, changeCode_value hi, atCoordinate_ne hij, atCoordinate_ne hij]
      exact ⟨rfl, rfl⟩
    · rw [changeCode_value hj, changeCode_value hj, atCoordinate_self, atCoordinate_self]
      exact hlen

/-- **Source:** Jech, Chapter 11, coordinate strips underlying (11.15)(i)–(ii), p. 147.
**Statement:** Each lower-ray strip is Carathéodory measurable in positive finite dimension.
**Proof:** The exact coordinate cut splits every generator in two, and each piece has outer value at most its assigned volume.
**Formalization:** The countable-cover criterion proves measurability for the constructed outer measure. -/
theorem finiteRectangle_lowerSlab_measurable (hCC : CountableChoice V) {n j r : V}
    (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) (hj : j ∈ˢ n) (hr : r ∈ˢ (realSet : V)) :
    IsCaratheodoryMeasurable (finiteRectangleOuterMeasure n) (finiteRectangleSpace n)
      (finiteRectangleSlab n j (realLowerRay r)) := by
  classical
  have hS : finiteRectangleSlab n j (realLowerRay r) ⊆ˢ finiteRectangleSpace n :=
    finiteCartesian_subset hn (fun i _ => by
      by_cases hi : i = j
      · subst i
        rw [atCoordinate_self]
        exact sep_subset
      · rw [atCoordinate_ne hi]
        exact Subset.refl _)
  apply cover_measurable_of_generator_split (finiteRectangleCoverSets_function hn)
    (finiteRectangleCoverCosts_function hn) (finiteRectangleOuter_isOuterMeasure hCC hn hn0) hS
  intro p hp
  obtain ⟨L, R, hL, hR, hint, hdiff, hsum⟩ := finiteRectangle_cut hn hj hp hr
  have he : value (finiteRectangleCoverSets n) p = finiteRectangle n p := value_graph_on _ _ hp
  have hc : value (finiteRectangleCoverCosts n) p = finiteRectangleVolume n p := value_graph_on _ _ hp
  rw [he, hc, hint, hdiff]
  have h := ennAdd_mono (finiteRectangleOuter_le_volume hn hn0 hL) (finiteRectangleOuter_le_volume hn hn0 hR)
  change _ ⊆ˢ realAdd (finiteRectangleVolume n L) (finiteRectangleVolume n R) at h
  rwa [hsum] at h

private theorem lowerRay_diff_halfOpen {a b : V} (ha : a ∈ˢ (realSet : V)) :
    diff (realLowerRay b) (realLowerRay a) = halfOpenRealInterval a b := by
  apply ext
  intro x
  constructor
  · intro hx
    have hl := mem_sep.mp (mem_diff.mp hx).1
    have hn : ¬ RealLT x a := fun hlt => (mem_diff.mp hx).2 (mem_sep.mpr ⟨hl.1, hlt⟩)
    exact mem_halfOpenRealInterval.mpr ⟨hl.1, (real_not_lt_iff_subset hl.1 ha).mp hn, hl.2⟩
  · intro hx
    have hi := mem_halfOpenRealInterval.mp hx
    refine mem_diff.mpr ⟨mem_sep.mpr ⟨hi.1, hi.2.2⟩, ?_⟩
    intro hl
    exact (real_not_lt_iff_subset hi.1 ha).mpr hi.2.1 (mem_sep.mp hl).2

private theorem halfOpenSlab_eq_diff {n j a b : V} (hn : n ∈ˢ (omega : V)) (hj : j ∈ˢ n)
    (ha : a ∈ˢ (realSet : V)) : finiteRectangleSlab n j (halfOpenRealInterval a b) =
      diff (finiteRectangleSlab n j (realLowerRay b)) (finiteRectangleSlab n j (realLowerRay a)) := by
  classical
  rw [finiteRectangleSlab, finiteRectangleSlab, finiteRectangleSlab,
    finiteCartesian_diff_coordinate hn hj (show ∀ i, i ∈ˢ n →
      atCoordinate (fun _ => realSet) j (realLowerRay b) i ⊆ˢ realSet from by
      intro i _
      by_cases hi : i = j
      · subst i
        rw [atCoordinate_self]
        exact sep_subset
      · rw [atCoordinate_ne hi]
        exact Subset.refl _), atCoordinate_self, lowerRay_diff_halfOpen ha]
  apply finiteCartesian_congr hn
  intro i hi
  by_cases he : i = j
  · subst i
    rw [atCoordinate_self, atCoordinate_self]
  · rw [atCoordinate_ne he, atCoordinate_ne he, atCoordinate_ne he]

/-- **Source:** Jech, Chapter 11, measurable Euclidean intervals in (11.15)(i), p. 147.
**Statement:** Every half-open coordinate strip is measurable for the finite-dimensional rectangle outer measure.
**Proof:** It is the difference of two measurable lower-ray strips.
**Formalization:** The two real endpoints and the coordinate are internal, and no condition on other coordinates is imposed. -/
theorem finiteRectangle_halfOpenSlab_measurable (hCC : CountableChoice V) {n j a b : V}
    (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) (hj : j ∈ˢ n) (ha : a ∈ˢ (realSet : V)) (hb : b ∈ˢ (realSet : V)) :
    IsCaratheodoryMeasurable (finiteRectangleOuterMeasure n) (finiteRectangleSpace n)
      (finiteRectangleSlab n j (halfOpenRealInterval a b)) := by
  rw [halfOpenSlab_eq_diff hn hj ha]
  have hM := caratheodory_algebra (finiteRectangleOuter_isOuterMeasure hCC hn hn0)
  exact mem_caratheodorySets.mp (hM.diff_mem
    (mem_caratheodorySets.mpr (finiteRectangle_lowerSlab_measurable hCC hn hn0 hj hb))
    (mem_caratheodorySets.mpr (finiteRectangle_lowerSlab_measurable hCC hn hn0 hj ha)))

/-- **Source:** Jech, Chapter 11, measurable Euclidean rectangles in (11.15)(i), p. 147.
**Statement:** Every finite-dimensional rectangle generator is measurable.
**Proof:** Keep an increasing finite prefix of its coordinate strips. At each successor intersect with the next measurable strip.
**Formalization:** The induction occurs inside the fixed ambient product and uses the actual extent of each half-open side. -/
theorem finiteRectangle_measurable (hCC : CountableChoice V) {n p : V}
    (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) (hp : p ∈ˢ finiteRectangleCodes n) :
    IsCaratheodoryMeasurable (finiteRectangleOuterMeasure n) (finiteRectangleSpace n) (finiteRectangle n p) := by
  classical
  let M := caratheodorySets (finiteRectangleOuterMeasure n) (finiteRectangleSpace n)
  let side : V → V := fun i => value lebesgueCoverSets (value p i)
  let clipped : V → V := fun d => finiteCartesian (fun i => if i ∈ˢ d then side i else realSet) n
  have hM := caratheodory_algebra (finiteRectangleOuter_isOuterMeasure hCC hn hn0)
  have hside (i : V) (hi : i ∈ˢ n) : side i ⊆ˢ realSet := mem_power.mp
    (function_value_mem lebesgueCoverSets_function (function_value_mem (mem_functionSet.mp hp) hi))
  have hall : ∀ d, d ∈ˢ (omega : V) → d ⊆ˢ n → clipped d ∈ˢ M := by
    intro d hd
    apply natural_induction (fun d => d ⊆ˢ n → clipped d ∈ˢ M) ?_ ?_ hd
    · intro _
      have he : clipped empty = finiteRectangleSpace n := by
        apply finiteCartesian_congr hn
        intro i _
        rw [ite_eq_right (not_mem_empty i)]
      rw [he]
      exact hM.whole_mem
    · intro d hd ih hdsub
      have hdn : d ∈ˢ n := hdsub _ (self_mem_vsucc d)
      have hp' := function_value_mem (mem_functionSet.mp hp) hdn
      have hpart : finiteRectangleSlab n d (side d) ∈ˢ M := by
        obtain ⟨ha, hb, hab, he⟩ := lebesgueIntervalCode_spec hp'
        have he' : side d = halfOpenRealInterval (pairFirst (value p d)) (pairSecond (value p d)) :=
          value_graph_on _ _ hp'
        rw [he']
        exact mem_caratheodorySets.mpr (finiteRectangle_halfOpenSlab_measurable hCC hn hn0 hdn ha hb)
      have he : inter (clipped d) (finiteRectangleSlab n d (side d)) = clipped (vsucc d) := by
        change inter (finiteCartesian (fun i => if i ∈ˢ d then side i else realSet) n)
          (finiteCartesian (atCoordinate (fun _ => realSet) d (side d)) n) = _
        rw [finiteCartesian_inter _ _ hn]
        apply finiteCartesian_congr hn
        intro i hi
        by_cases hEq : i = d
        · subst i
          rw [atCoordinate_self, ite_eq_right (ordinal_natural hd).not_mem_self,
            ite_eq_left (self_mem_vsucc d), inter_comm, inter_of_sub (hside d hi)]
        · rw [atCoordinate_ne hEq]
          by_cases hmem : i ∈ˢ d
          · rw [ite_eq_left hmem, ite_eq_left (mem_vsucc.mpr (Or.inl hmem)), inter_of_sub (hside i hi)]
          · have hns : ¬ i ∈ˢ vsucc d := fun h=> (mem_vsucc.mp h).elim hmem hEq
            rw [ite_eq_right hmem, ite_eq_right hns, inter_of_sub (Subset.refl _)]
      rw [← he]
      exact hM.inter_mem (ih (fun i hi => hdsub _ (mem_vsucc.mpr (Or.inl hi)))) hpart
  have he : clipped n = finiteRectangle n p := by
    apply finiteCartesian_congr hn
    intro i hi
    rw [ite_eq_left hi]
  exact mem_caratheodorySets.mp (he ▸ hall n hn (Subset.refl _))

end Jech.Chapter11
