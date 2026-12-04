import Jech.Chapter04.LebesgueMeasure
import Jech.Chapter03.Projections

/-!
# Measurable envelopes

For a finite outer value, take measurable supersets whose values lie
below the rational bounds above that outer value. The intersection of
the chosen supersets has exactly the original outer value. A measurable
portion of the excess can then be removed. The splitting law and
cancellation of a finite value force the removed part to have value zero.

For a space exhausted by countably many measurable sets of finite
value, apply the finite construction to each part of the original set.
The union of the resulting supersets is an envelope, since a measurable
portion of the excess is a countable union of null pieces.

For interval Lebesgue measure, countable covers by measurable intervals
supply the approximations, and bounded intervals with rational
endpoints supply the exhaustion.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 11, measurable approximation in Lemma 11.13, p.148.
**Definition:** An outer measure admits measurable upper approximations if every strict upper bound on an outer value allows a measurable superset below that bound.
**Rationale:** This is the infimum property of measurable supersets used in the finite-measure argument.
**Formalization:** The upper bound and both outer values are actual nonnegative cuts. -/
def HasMeasurableUpperApproximations (m X : V) : Prop :=
  ∀ A, A ⊆ˢ X → ∀ r, r ∈ˢ (ennrealSet : V) → CutLT (value m A) r →
    ∃ B, IsCaratheodoryMeasurable m X B ∧ A ⊆ˢ B ∧ value m B ⊆ˢ r

/-- **Source:** Jech, Chapter 11, approximation by Borel sets and Lemma 11.13, pp.147–148.
**Definition:** A family supplies upper approximations when every strictly larger outer bound allows a containing family member below that bound.
**Rationale:** The same countable intersection proof works inside any suitable sigma algebra, including the Borel family.
**Formalization:** The approximation family is an actual internal set. -/
def HasUpperApproximationsIn (m X S : V) : Prop :=
  ∀ A, A ⊆ˢ X → ∀ r, r ∈ˢ (ennrealSet : V) → CutLT (value m A) r →
    ∃ B, B ∈ˢ S ∧ A ⊆ˢ B ∧ value m B ⊆ˢ r

private theorem rational_between_real {a b : V} (ha : a ∈ˢ (realSet : V))
    (hb : b ∈ˢ realSet) (hlt : RealLT a b) :
    ∃ r, r ∈ˢ rationalRealImage ∧ RealLT a r ∧ RealLT r b :=
  rationalRealImage_dense.2 a ha b hb hlt

/-- **Source:** Jech, Chapter 11, the finite-value case of Lemma 11.13, p.148.
**Statement:** A carrier subset with finite outer value has a measurable superset with that same value.
**Proof:** Choose measurable supersets for the countably many strict rational upper bounds and intersect them.
Every strict real gap between the original value and the resulting value would contain an already-used rational bound.
**Formalization:** CountableChoice selects an internal sequence in the measurable family. -/
private theorem hull_of_finite_in {m X A S : V} (hm : IsOuterMeasure m X) (hCC : CountableChoice V)
    (hS : IsSigmaAlgebra S X) (hApprox : HasUpperApproximationsIn m X S) (hA : A ⊆ˢ X)
    (hfin : value m A ∈ˢ (realSet : V)) :
    ∃ B, B ∈ˢ S ∧ A ⊆ˢ B ∧ value m B = value m A := by
  classical
  obtain ⟨e, he⟩ := (rationalRealImage_countable (V := V)).symm
  let R := fun n B => A ⊆ˢ B ∧ (CutLT (value m A) (value e n) → value m B ⊆ˢ value e n)
  obtain ⟨F, hF, hR⟩ := hCC.select S R (by
    intro n hn
    by_cases hlt : CutLT (value m A) (value e n)
    · have hr : value e n ∈ˢ (realSet : V) := rationalRealImage_dense.1 _
        (function_value_mem he.1 hn)
      have hrE : value e n ∈ˢ (ennrealSet : V) :=
        mem_ennrealSet.mpr (Or.inl ⟨hr, Subset.trans (enn_nonnegative (hm.value_mem hA)) hlt.1⟩)
      obtain ⟨B, hB, hAB, hBm⟩ := hApprox A hA (value e n) hrE hlt
      exact ⟨B, hB, hAB, fun _ => hBm⟩
    · exact ⟨X, hS.whole_mem, hA, fun h => (hlt h).elim⟩)
  let B := familyInter X (ran F)
  have hB : B ∈ˢ S := hS.countable_inter_mem hF
  have hBX := hS.toIsSetAlgebra.member_subset hB
  have hAB : A ⊆ˢ B := by
    intro x hx
    apply mem_familyInter.mpr
    refine ⟨hA x hx, ?_⟩
    intro C hC
    obtain ⟨n, hn⟩ := mem_ran.mp hC
    have hnω : n ∈ˢ (omega : V) := hF.2.1 ▸ mem_dom.mpr ⟨C, hn⟩
    exact value_eq_of_pair hF.1 hn ▸ (hR n hnω).1 x hx
  have hbound {q : V} (hq : q ∈ˢ rationalRealImage) (hlt : CutLT (value m A) q) :
      value m B ⊆ˢ q := by
    obtain ⟨n, hn, rfl⟩ := surjection_value_surjective ⟨he.1, he.2.2⟩ hq
    have hterm := hS.toIsSetAlgebra.member_subset (function_value_mem hF hn)
    have hfR : value F n ∈ˢ ran F := value_mem_ran hF.1 (hF.2.1.symm ▸ hn)
    exact Subset.trans (hm.monotone B (value F n) hBX hterm
      (fun x hx => (mem_familyInter.mp hx).2 _ hfR)) ((hR n hn).2 hlt)
  obtain ⟨u, hu, hau⟩ := real_noEndpoints.above (value m A) hfin
  obtain ⟨q, hq, haq, _⟩ := rational_between_real hfin hu hau
  have hBfin := enn_finite_of_subset_real (hm.value_mem hBX)
    (rationalRealImage_dense.1 q hq) (hbound hq haq)
  have hmle := hm.monotone A B hA hBX hAB
  refine ⟨B, hB, hAB, ?_⟩
  apply Classical.byContradiction
  intro hne
  obtain ⟨r, hr, har, hrB⟩ := rational_between_real hfin hBfin ⟨hmle, fun h => hne h.symm⟩
  exact hrB.2 (Subset.antisymm hrB.1 (hbound hr har))

/-- **Source:** Jech, Chapter 11, the finite-value case of Lemma 11.13, p.148.
**Statement:** A carrier subset with finite outer value has a measurable superset with that same value.
**Proof:** Use the countable hull argument in the Carathéodory sigma algebra.
**Formalization:** CountableChoice selects the actual sequence of approximating supersets. -/
theorem measurableHull_of_finite {m X A : V} (hm : IsOuterMeasure m X) (hCC : CountableChoice V)
    (hApprox : HasMeasurableUpperApproximations m X) (hA : A ⊆ˢ X)
    (hfin : value m A ∈ˢ (realSet : V)) :
    ∃ B, IsCaratheodoryMeasurable m X B ∧ A ⊆ˢ B ∧ value m B = value m A := by
  have h := hull_of_finite_in hm hCC (caratheodory_sigmaAlgebra hm) (by
    intro C hC r hr hlt
    obtain ⟨B, hB, hCB, hb⟩ := hApprox C hC r hr hlt
    exact ⟨B, mem_caratheodorySets.mpr hB, hCB, hb⟩) hA hfin
  obtain ⟨B, hB, hAB, he⟩ := h
  exact ⟨B, mem_caratheodorySets.mp hB, hAB, he⟩

private theorem finiteHull_null_excess {m X A B Z : V} (hm : IsOuterMeasure m X)
    (hA : A ⊆ˢ X) (hB : IsCaratheodoryMeasurable m X B)
    (hAB : A ⊆ˢ B) (hfin : value m A ∈ˢ (realSet : V)) (he : value m B = value m A)
    (hZ : IsCaratheodoryMeasurable m X Z) (hZB : Z ⊆ˢ diff B A) :
    value m Z = realZero := by
  have hZsub : Z ⊆ˢ B := fun x hx => (mem_diff.mp (hZB x hx)).1
  have hAZ : A ⊆ˢ diff B Z := fun x hx => mem_diff.mpr
    ⟨hAB x hx, fun hz => (mem_diff.mp (hZB x hz)).2 hx⟩
  have hBZ : diff B Z ⊆ˢ X := fun x hx => hB.1 x (mem_diff.mp hx).1
  have hBZle : diff B Z ⊆ˢ B := fun x hx => (mem_diff.mp hx).1
  have hme : value m (diff B Z) = value m B := Subset.antisymm
    (hm.monotone _ _ hBZ hB.1 hBZle) (he ▸ hm.monotone _ _ hA hBZ hAZ)
  have hsplit := hZ.2 B hB.1
  have hI : inter B Z = Z := Subset.antisymm (inter_subset_right _ _)
    (fun x hx => mem_inter.mpr ⟨hZsub x hx, hx⟩)
  rw [hI, hme] at hsplit
  have hbfin : value m B ∈ˢ (realSet : V) := he.symm ▸ hfin
  have hzfin := enn_finite_of_subset_real (hm.value_mem hZ.1) hbfin
    (hm.monotone Z B hZ.1 hB.1 hZsub)
  apply realAdd_right_cancel hzfin real_zero_one_mem.1 hbfin
  change ennAdd (value m Z) (value m B) = ennAdd realZero (value m B)
  rw [← hsplit, ennAdd_comm realZero, ennAdd_zero (hm.value_mem hB.1)]

/-- **Source:** Jech, Chapter 11, the sigma-finite step of Lemma 11.13, p.148.
**Statement:** A sigma-finite outer measure with measurable upper approximations gives a measurable envelope of every carrier subset.
**Proof:** Intersect the subset with each finite-measure part of the exhaustion. Use finite hulls for these pieces.
Every measurable subset of the excess splits across the hulls into countably many null pieces.
**Formalization:** The exhaustion and the chosen family of finite hulls are internal omega-domain graphs. -/
theorem exists_measurableEnvelope_in {m X E A S : V} (hm : IsOuterMeasure m X) (hCC : CountableChoice V)
    (hS : IsSigmaAlgebra S X) (hSm : S ⊆ˢ caratheodorySets m X)
    (hApprox : HasUpperApproximationsIn m X S)
    (hE : IsFunctionFrom E omega (caratheodorySets m X)) (hEX : sUnion (ran E) = X)
    (hEfin : ∀ n, n ∈ˢ (omega : V) → value m (value E n) ∈ˢ (realSet : V))
    (hA : A ⊆ˢ X) :
    ∃ B, B ∈ˢ S ∧ A ⊆ˢ B ∧
      ∀ Z, IsCaratheodoryMeasurable m X Z → Z ⊆ˢ diff B A → value m Z = realZero := by
  have hσ := caratheodory_sigmaAlgebra hm
  let H := fun n => inter A (value E n)
  have hH : ∀ n, H n ⊆ˢ X := fun _ => Subset.trans (inter_subset_left _ _) hA
  have hHfin (n : V) (hn : n ∈ˢ (omega : V)) : value m (H n) ∈ˢ (realSet : V) :=
    enn_finite_of_subset_real (hm.value_mem (hH n)) (hEfin n hn)
      (hm.monotone _ _ (hH n) (mem_caratheodorySets.mp (function_value_mem hE hn)).1
        (inter_subset_right _ _))
  let R := fun n B => H n ⊆ˢ B ∧ value m B = value m (H n)
  obtain ⟨F, hF, hR⟩ := hCC.select S R (by
    intro n hn
    obtain ⟨B, hB, hHB, he⟩ := hull_of_finite_in hm hCC hS hApprox (hH n) (hHfin n hn)
    exact ⟨B, hB, hHB, he⟩)
  let B := sUnion (ran F)
  have hB : B ∈ˢ S := hS.countable_union_mem F hF
  refine ⟨B, hB, ?_, ?_⟩
  · intro x hx
    have hxE : x ∈ˢ sUnion (ran E) := hEX.symm ▸ hA x hx
    obtain ⟨n, hn, hxn⟩ := (mem_sequenceSup hE.1).mp hxE
    have hnω : n ∈ˢ (omega : V) := hE.2.1 ▸ hn
    exact (mem_sequenceSup hF.1).mpr ⟨n, hF.2.1.symm ▸ hnω,
      (hR n hnω).1 x (mem_inter.mpr ⟨hx, hxn⟩)⟩
  · intro Z hZ hZB
    let G := graph (omega : V) (fun n => inter Z (value F n))
    have hG : IsFunctionFrom G omega (power X) := graph_isFunctionFrom (fun _ _ =>
      mem_power.mpr (Subset.trans (inter_subset_left _ _) hZ.1))
    have hzero (n : V) (hn : n ∈ˢ (omega : V)) : value m (value G n) = realZero := by
      rw [value_graph_on _ _ hn]
      have hFnM := hSm _ (function_value_mem hF hn)
      have hFn := mem_caratheodorySets.mp hFnM
      have hZF := mem_caratheodorySets.mp
        (hσ.toIsSetAlgebra.inter_mem (mem_caratheodorySets.mpr hZ) hFnM)
      apply finiteHull_null_excess hm (hH n) hFn (hR n hn).1 (hHfin n hn) (hR n hn).2 hZF
      intro x hx
      obtain ⟨hxZ, hxFn⟩ := mem_inter.mp hx
      exact mem_diff.mpr ⟨hxFn, fun h => (mem_diff.mp (hZB x hxZ)).2 (mem_inter.mp h).1⟩
    have hZG : Z = sUnion (ran G) := by
      apply ext
      intro x
      constructor
      · intro hx
        obtain ⟨n, hn, hxn⟩ := (mem_sequenceSup hF.1).mp ((mem_diff.mp (hZB x hx)).1)
        have hnω : n ∈ˢ (omega : V) := hF.2.1 ▸ hn
        apply (mem_sequenceSup hG.1).mpr
        refine ⟨n, hG.2.1.symm ▸ hnω, ?_⟩
        rw [value_graph_on _ _ hnω]
        exact mem_inter.mpr ⟨hx, hxn⟩
      · intro hx
        obtain ⟨n, hn, hx⟩ := (mem_sequenceSup hG.1).mp hx
        rw [value_graph_on _ _ (hG.2.1 ▸ hn)] at hx
        exact (mem_inter.mp hx).1
    let M := graph (omega : V) (fun n => value m (value G n))
    have hM : IsFunctionFrom M omega ennrealSet := hm.sequence_function hG
    have hsum : ennSum M = realZero := (ennSum_eq_zero_iff hM).mpr (by
      intro n hn
      rw [value_graph_on _ _ hn]
      exact hzero n hn)
    have hle := hm.countable_subadd G hG
    rw [← hZG] at hle
    change value m Z ⊆ˢ ennSum M at hle
    rw [hsum] at hle
    exact Subset.antisymm hle (enn_nonnegative (hm.value_mem hZ.1))

/-- **Source:** Jech, Chapter 11, Lemma 11.13, p.148.
**Statement:** A sigma-finite outer measure with measurable upper approximations gives a measurable envelope of every carrier subset.
**Proof:** Apply the envelope construction inside the Carathéodory sigma algebra.
**Formalization:** The result includes the vanishing of every measurable part of the excess, even when the original outer value is infinite. -/
theorem exists_measurableEnvelope {m X E A : V} (hm : IsOuterMeasure m X) (hCC : CountableChoice V)
    (hApprox : HasMeasurableUpperApproximations m X)
    (hE : IsFunctionFrom E omega (caratheodorySets m X)) (hEX : sUnion (ran E) = X)
    (hEfin : ∀ n, n ∈ˢ (omega : V) → value m (value E n) ∈ˢ (realSet : V))
    (hA : A ⊆ˢ X) :
    ∃ B, IsCaratheodoryMeasurable m X B ∧ A ⊆ˢ B ∧
      ∀ Z, IsCaratheodoryMeasurable m X Z → Z ⊆ˢ diff B A → value m Z = realZero := by
  have h := exists_measurableEnvelope_in hm hCC (caratheodory_sigmaAlgebra hm) (Subset.refl _) (by
    intro C hC r hr hlt
    obtain ⟨B, hB, hCB, hb⟩ := hApprox C hC r hr hlt
    exact ⟨B, mem_caratheodorySets.mpr hB, hCB, hb⟩) hE hEX hEfin hA
  obtain ⟨B, hB, hAB, he⟩ := h
  exact ⟨B, mem_caratheodorySets.mp hB, hAB, he⟩

/-- **Source:** Jech, Chapter 11, the outer-measure infimum in Lemma 11.13, p.148.
**Statement:** An outer measure generated by countable covers has measurable upper approximations
when each cover generator is measurable with outer value at most its cost.
**Proof:** Select a cover with total cost below the prescribed bound. Its union is measurable,
and countable subadditivity bounds its outer value by the cover cost.
**Formalization:** The covers and their measurable interpretation are actual function graphs. -/
theorem coverOuterMeasure_upperApproximationsIn {U c C X S : V}
    (hm : IsOuterMeasure (coverOuterMeasure U c C X) X) (hc : IsFunctionFrom c C ennrealSet)
    (hS : IsSigmaAlgebra S X) (hSm : S ⊆ˢ caratheodorySets (coverOuterMeasure U c C X) X)
    (hgen : ∀ p, p ∈ˢ C → value U p ∈ˢ S)
    (hcost : ∀ p, p ∈ˢ C → value (coverOuterMeasure U c C X) (value U p) ⊆ˢ value c p) :
    HasUpperApproximationsIn (coverOuterMeasure U c C X) X S := by
  intro A hA r hr hlt
  rw [coverOuterMeasure, value_graph_on _ _ (mem_power.mpr hA)] at hlt
  change CutLT (ennInf (image (coverCost c) (outerCovers U C A))) r at hlt
  obtain ⟨s, hs, hsr⟩ := (ennInf_lt_iff (coverCosts_subset hc) hr).mp hlt
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hs
  obtain ⟨hfC, hAf⟩ := mem_outerCovers.mp hf
  let F := graph (omega : V) (fun n => value U (value f n))
  have hF : IsFunctionFrom F omega S :=
    graph_isFunctionFrom (fun n hn => hgen _ (function_value_mem hfC hn))
  have hU : sUnion (ran F) = coverUnion U f := by
    rw [ran_graph_eq_image]
    rfl
  have hcover := hS.countable_union_mem F hF
  have hb := hm.countable_subadd F (caratheodorySequence_subsets ⟨hF.1, hF.2.1, Subset.trans hF.2.2 hSm⟩)
  rw [hU] at hb hcover
  refine ⟨coverUnion U f, hcover, hAf,
    Subset.trans hb (Subset.trans ?_ hsr.1)⟩
  have hCf : IsFunctionFrom (graph (omega : V) (fun n => value c (value f n))) omega ennrealSet :=
    graph_isFunctionFrom (fun _ hn => function_value_mem hc (function_value_mem hfC hn))
  apply ennSum_mono hCf
  intro n hn
  rw [value_graph_on _ _ hn, value_graph_on _ _ hn, value_graph_on _ _ hn]
  exact hcost _ (function_value_mem hfC hn)

/-- **Source:** Jech, Chapter 11, the outer-measure infimum in Lemma 11.13, p.148.
**Statement:** Measurable cover generators of outer value at most their cost supply measurable upper approximations.
**Proof:** Apply the upper approximation theorem inside the Carathéodory sigma algebra.
**Formalization:** The cover and approximating set use the actual interpretation and cost graphs. -/
theorem coverOuterMeasure_measurableUpperApproximations {U c C X : V}
    (hm : IsOuterMeasure (coverOuterMeasure U c C X) X) (hc : IsFunctionFrom c C ennrealSet)
    (hmeas : ∀ p, p ∈ˢ C → IsCaratheodoryMeasurable (coverOuterMeasure U c C X) X (value U p))
    (hcost : ∀ p, p ∈ˢ C → value (coverOuterMeasure U c C X) (value U p) ⊆ˢ value c p) :
    HasMeasurableUpperApproximations (coverOuterMeasure U c C X) X := by
  have h := coverOuterMeasure_upperApproximationsIn hm hc (caratheodory_sigmaAlgebra hm) (Subset.refl _)
    (fun p hp => mem_caratheodorySets.mpr (hmeas p hp)) hcost
  intro A hA r hr hlt
  obtain ⟨B, hB, hAB, hb⟩ := h A hA r hr hlt
  exact ⟨B, mem_caratheodorySets.mp hB, hAB, hb⟩

/-- **Source:** Jech, Chapter 11, Lebesgue measurable upper approximation in Lemma 11.13, p.148.
**Statement:** The actual interval outer measure on the real line admits measurable upper approximations.
**Proof:** Every cover code is a measurable half-open interval, with outer value its assigned length.
**Formalization:** Applies the cover theorem to the existing interval interpretation and cost graphs. -/
theorem lebesgue_measurableUpperApproximations (hCC : CountableChoice V) :
    HasMeasurableUpperApproximations (lebesgueOuterMeasure : V) realSet := by
  apply coverOuterMeasure_measurableUpperApproximations (lebesgueOuter_isOuterMeasure hCC)
    lebesgueCoverCosts_function
  · intro p hp
    obtain ⟨ha, hb, _, he⟩ := lebesgueIntervalCode_spec hp
    rw [he, lebesgueCoverSets_value ha hb (lebesgueIntervalCode_spec hp).2.2.1]
    exact lebesgue_halfOpen_measurable hCC ha hb
  · intro p hp
    obtain ⟨ha, hb, hab, he⟩ := lebesgueIntervalCode_spec hp
    rw [he, lebesgueCoverSets_value ha hb hab, lebesgueCoverCosts_value ha hb hab]
    change value (lebesgueOuterMeasure : V) (halfOpenRealInterval _ _) ⊆ˢ _
    rw [lebesgueOuter_halfOpen hCC ha hb hab]
    exact Subset.refl _

/-- **Source:** Jech, Chapter 11, sigma finiteness in (11.15)(iv) and Lemma 11.13, pp.147–148.
**Statement:** The real line is an internal countable union of closed intervals of finite Lebesgue outer value.
**Proof:** Enumerate the ordered pairs of rational real endpoints. Density and the absence of endpoints
put every real in at least one resulting interval. The interval length is a finite real cut.
**Formalization:** The exhaustion is one actual function from omega into the measurable algebra. -/
theorem lebesgue_finiteExhaustion (hCC : CountableChoice V) :
    ∃ E, IsFunctionFrom E omega (lebesgueMeasurableSets : V) ∧ sUnion (ran E) = realSet ∧
      ∀ n, n ∈ˢ (omega : V) → value lebesgueOuterMeasure (value E n) ∈ˢ realSet := by
  let P := prod (rationalRealImage : V) rationalRealImage
  let D := inter P (lebesgueIntervalCodes : V)
  have hCount : AtMostCountable D :=
    atMostCountable_subset (atMostCountable_prod (Or.inr rationalRealImage_countable)
      (Or.inr rationalRealImage_countable)) (inter_subset_left _ _)
  obtain ⟨j, hj⟩ := (rationalRealImage_countable (V := V)).symm
  let q := value j empty
  have hq := function_value_mem hj.1 (empty_mem_omega (V := V))
  have hqR : q ∈ˢ (realSet : V) := rationalRealImage_dense.1 q hq
  have hD : ∃ p, p ∈ˢ D := ⟨kpair q q, mem_inter.mpr ⟨kpair_mem_prod.mpr ⟨hq, hq⟩,
    lebesgueIntervalCode_mem hqR hqR (Subset.refl _)⟩⟩
  obtain ⟨e, he⟩ := projectsOnto_of_cardinalLE hCount.cardinalLE hD
  let interval := fun p => closedOrderInterval RealLT (realSet : V) (pairFirst p) (pairSecond p)
  have hI (p : V) (hp : p ∈ˢ D) :
      IsLebesgueMeasurable (interval p) ∧
        value (lebesgueMeasure : V) (interval p) = realSub (pairSecond p) (pairFirst p) := by
    obtain ⟨ha, hb, hab, _⟩ := lebesgueIntervalCode_spec (mem_inter.mp hp).2
    exact lebesgue_interval_measure hCC ha hb hab (orderInterval_subset_closed RealLT realSet _ _)
      (Subset.refl _)
  let E := graph (omega : V) (fun n => interval (value e n))
  have hE : IsFunctionFrom E omega lebesgueMeasurableSets :=
    graph_isFunctionFrom (fun _ hn => (hI _ (function_value_mem he.1 hn)).1)
  refine ⟨E, hE, ?_, ?_⟩
  · apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨n, hn, hx⟩ := (mem_sequenceSup hE.1).mp hx
      rw [value_graph_on _ _ (hE.2.1 ▸ hn)] at hx
      exact (mem_closedOrderInterval.mp hx).1
    · intro hx
      obtain ⟨a, ha, hax⟩ := real_noEndpoints.below x hx
      obtain ⟨b, hb, hxb⟩ := real_noEndpoints.above x hx
      obtain ⟨r, hr, _, hrx⟩ := rational_between_real ha hx hax
      obtain ⟨s, hs, hxs, _⟩ := rational_between_real hx hb hxb
      have hcode := lebesgueIntervalCode_mem (rationalRealImage_dense.1 r hr)
        (rationalRealImage_dense.1 s hs) (Subset.trans hrx.1 hxs.1)
      have hDpair : kpair r s ∈ˢ D := mem_inter.mpr ⟨kpair_mem_prod.mpr ⟨hr, hs⟩, hcode⟩
      obtain ⟨n, hn, hv⟩ := surjection_value_surjective he hDpair
      apply (mem_sequenceSup hE.1).mpr
      refine ⟨n, hE.2.1.symm ▸ hn, ?_⟩
      rw [value_graph_on _ _ hn, hv]
      change x ∈ˢ closedOrderInterval RealLT realSet (pairFirst (kpair r s)) (pairSecond (kpair r s))
      rw [pairFirst_kpair, pairSecond_kpair]
      exact mem_closedOrderInterval.mpr ⟨hx, Or.inl hrx, Or.inl hxs⟩
  · intro n hn
    rw [value_graph_on _ _ hn]
    have hp := function_value_mem he.1 hn
    have hc := lebesgueIntervalCode_spec (mem_inter.mp hp).2
    rw [← lebesgueMeasure_value hCC (hI _ hp).1, (hI _ hp).2]
    exact realSub_mem_realSet hc.2.1 hc.1

/-- **Source:** Jech, Chapter 11, Lemma 11.13 on the real line, p.148.
**Statement:** Every subset of the real line has a Lebesgue measurable envelope,
and every Lebesgue measurable subset of its excess has measure zero.
**Proof:** Apply the sigma-finite envelope theorem to interval cover approximation and the rational-interval exhaustion.
**Formalization:** Both the outer-measure graph and its measurable restriction are the previously constructed real-line Lebesgue values. -/
theorem lebesgue_measurableEnvelope {A : V} (hCC : CountableChoice V) (hA : A ⊆ˢ (realSet : V)) :
    ∃ B, IsLebesgueMeasurable B ∧ A ⊆ˢ B ∧
      ∀ Z, IsLebesgueMeasurable Z → Z ⊆ˢ diff B A → value (lebesgueMeasure : V) Z = realZero := by
  obtain ⟨E, hE, he, hf⟩ := lebesgue_finiteExhaustion hCC
  obtain ⟨B, hB, hAB, hnull⟩ := exists_measurableEnvelope (lebesgueOuter_isOuterMeasure hCC) hCC
    (lebesgue_measurableUpperApproximations hCC) hE he hf hA
  refine ⟨B, mem_caratheodorySets.mpr hB, hAB, ?_⟩
  intro Z hZ hZB
  rw [lebesgueMeasure_value hCC hZ]
  exact hnull Z (mem_caratheodorySets.mp hZ) hZB

end Jech.Chapter11
