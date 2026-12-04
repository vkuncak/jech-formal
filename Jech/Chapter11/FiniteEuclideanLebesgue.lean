import Jech.Chapter11.FiniteRectangleMeasurability
import Jech.Chapter11.AnalyticRegularity

/-!
# Lebesgue envelopes and analytic sets in finite Euclidean products

Rational half-open boxes refine the open neighborhoods of the finite
Euclidean topology. Their code family is countable because finite graphs
of rational endpoint pairs inject into finite natural sequences. The
measurable boxes thus give both Borel inclusion and a countable cover by
sets of finite measure. The general approximation and envelope theorems
then apply to the actual rectangle outer measure in every positive
internal finite dimension.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

private theorem finiteEuclideanPresentation_succ {n : V} (hn : n ∈ˢ (omega : V)) :
    finiteEuclideanPresentation (vsucc n) =
      kpair (productTopology (pairFirst (finiteEuclideanPresentation n)) (pairSecond (finiteEuclideanPresentation n))
        realTopology realSet) (prod (pairSecond (finiteEuclideanPresentation n)) realSet) := by
  rw [finiteEuclideanPresentation, finitePolishProduct_succ _ hn, value_graph_on _ _ hn, pairFirst_kpair, pairSecond_kpair]
  rfl

/-- **Source:** Jech, Chapter 11, finite-dimensional Euclidean sets, p. 147.
**Statement:** The underlying carrier for rectangle covers is the actual carrier of the finite Euclidean presentation.
**Proof:** The two products use the same singleton and append copies of the same real carrier.
**Formalization:** Equality of carriers identifies the precise domain of the resulting measure graph. -/
theorem finiteRectangleSpace_eq_euclidean {n : V} (hn : n ∈ˢ (omega : V)) :
    finiteRectangleSpace n = pairSecond (finiteEuclideanPresentation n) := by
  apply natural_induction (fun n => finiteRectangleSpace n = pairSecond (finiteEuclideanPresentation n)) ?_ ?_ hn
  · unfold finiteRectangleSpace finiteEuclideanPresentation
    rw [finiteCartesian_zero, (finitePolishProduct_zero _).1]
  · intro n hn ih
    rw [finiteEuclideanPresentation_succ hn, pairSecond_kpair, ← ih]
    exact finiteCartesian_succ _ hn

private theorem finiteEuclidean_polish {n : V} (hn : n ∈ˢ (omega : V)) :
    IsPolishSpace (pairFirst (finiteEuclideanPresentation n)) (pairSecond (finiteEuclideanPresentation n)) := by
  unfold finiteEuclideanPresentation
  apply polish_finite_product _ hn
  intro i hi
  rw [value_graph_on _ _ (ordinal_omega.transitive _ _ hn hi), pairFirst_kpair, pairSecond_kpair]
  exact real_polish

private theorem rationalBoxes_countable {n : V} (hn : n ∈ˢ (omega : V)) :
    AtMostCountable (functionSet n (rationalIntervalCodes : V)) := by
  obtain ⟨e, he⟩ := (rationalIntervalCodes_countable (V := V)).cardinalLE
  let E := fun p => graph n (fun i => value e (value p i))
  have hF : IsInjectionFrom (graph (functionSet n rationalIntervalCodes) E)
      (functionSet n rationalIntervalCodes) (finiteSequences omega) := by
    apply graph_isInjectionFrom
    · intro p hp
      exact mem_finiteSequences.mpr ⟨n, hn, graph_isFunctionFrom (fun i hi =>
        function_value_mem he.1 (function_value_mem (mem_functionSet.mp hp) hi))⟩
    · intro p q hp hq heq
      have hp' := mem_functionSet.mp hp
      have hq' := mem_functionSet.mp hq
      apply function_ext hp'.1 hq'.1 (hp'.2.1.trans hq'.2.1.symm)
      intro i hi
      have hin := hp'.2.1 ▸ hi
      have hl : value (E p) i = value (E q) i := congrArg (fun r => value r i) heq
      rw [show value (E p) i = value e (value p i) from value_graph_on _ _ hin,
        show value (E q) i = value e (value q i) from value_graph_on _ _ hin] at hl
      exact he.value_injective (function_value_mem hp' hin) (function_value_mem hq' hin) hl
  exact atMostCountable_iff_cardinalLE_omega.mpr
    ((show CardinalLE (functionSet n rationalIntervalCodes) (finiteSequences omega) from ⟨_, hF⟩).trans
      finiteSequences_omega_countable.cardinalLE)

private theorem rationalBoxes_valid {n p : V} (hp : p ∈ˢ functionSet n (rationalIntervalCodes : V)) :
    p ∈ˢ finiteRectangleCodes n := by
  have h := mem_functionSet.mp hp
  exact mem_functionSet.mpr ⟨h.1, h.2.1, fun _ hi => (mem_rationalIntervalCodes.mp (h.2.2 _ hi)).2⟩

private theorem append_rationalBox {n p q : V} (hn : n ∈ˢ (omega : V))
    (hp : p ∈ˢ functionSet n (rationalIntervalCodes : V)) (hq : q ∈ˢ rationalIntervalCodes) :
    sequenceAppend p n q ∈ˢ functionSet (vsucc n) rationalIntervalCodes := by
  have h := mem_functionSet.mp hp
  have hs : IsSequence p n := ⟨ordinal_natural hn, h.1, h.2.1⟩
  refine mem_functionSet.mpr ⟨(hs.append q).2.1, (hs.append q).2.2, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_ran.mp hx
  rcases kpair_mem_sequenceAppend.mp hi with hi | ⟨_, rfl⟩
  · exact h.2.2 _ (mem_ran.mpr ⟨i, hi⟩)
  · exact hq

private theorem rectangle_append {n p q : V} (hn : n ∈ˢ (omega : V))
    (hp : p ∈ˢ functionSet n (rationalIntervalCodes : V)) :
    finiteRectangle (vsucc n) (sequenceAppend p n q) =
      prod (finiteRectangle n p) (value lebesgueCoverSets q) := by
  have h := mem_functionSet.mp hp
  have hs : IsSequence p n := ⟨ordinal_natural hn, h.1, h.2.1⟩
  unfold finiteRectangle
  rw [finiteCartesian_succ _ hn, value_sequenceAppend_last hs]
  apply congrArg (fun A => prod A (value lebesgueCoverSets q))
  apply finiteCartesian_congr hn
  intro i hi
  rw [value_sequenceAppend_of_mem hs q hi]

/-- **Source:** Jech, Chapter 11, Euclidean Borel measurability in (11.15)(ii), p. 147.
**Statement:** Every point of an open set in a finite Euclidean product belongs to a rational half-open box inside that open set.
**Proof:** A product-open neighborhood contains a rectangle. Induct on the number of coordinates and refine the last factor by a rational half-open interval.
**Formalization:** The code is an actual function on the dimension ordinal, and no countable choices of local neighborhoods are needed. -/
theorem finiteEuclidean_open_rational_box {n U x : V} (hn : n ∈ˢ (omega : V))
    (hU : U ∈ˢ pairFirst (finiteEuclideanPresentation n)) (hx : x ∈ˢ U) :
    ∃ p, p ∈ˢ functionSet n rationalIntervalCodes ∧ x ∈ˢ finiteRectangle n p ∧ finiteRectangle n p ⊆ˢ U := by
  apply natural_induction (fun n => ∀ U, U ∈ˢ pairFirst (finiteEuclideanPresentation n) →
    ∀ x, x ∈ˢ U → ∃ p, p ∈ˢ functionSet n rationalIntervalCodes ∧
      x ∈ˢ finiteRectangle n p ∧ finiteRectangle n p ⊆ˢ U) ?_ ?_ hn U hU x hx
  · intro U hU x hx
    have hX : pairSecond (finiteEuclideanPresentation (empty : V)) = sing (baireExtend empty empty) :=
      (finitePolishProduct_zero _).1
    have h' := (finiteEuclidean_polish (V := V) empty_mem_omega).1.open_subset hU x hx
    rw [hX] at h'
    refine ⟨empty, ?_, ?_, ?_⟩
    · rw [functionSet_empty_domain]
      exact mem_sing.mpr rfl
    · simpa only [finiteRectangle, finiteCartesian_zero] using h'
    · intro y hy
      rw [finiteRectangle, finiteCartesian_zero] at hy
      exact ((mem_sing.mp h').trans (mem_sing.mp hy).symm) ▸ hx
  · intro n hn ih U hU x hx
    rw [finiteEuclideanPresentation_succ hn, pairFirst_kpair] at hU
    obtain ⟨A, B, hA, hB, hxAB, hAB⟩ := (mem_productTopology.mp hU).2 x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_prod.mp hxAB
    obtain ⟨p, hp, hyp, hpA⟩ := ih A hA y hy
    obtain ⟨q, hq, hzq, hqB⟩ := real_open_rational_halfOpen hB hz
    refine ⟨sequenceAppend p n q, append_rationalBox hn hp hq, ?_, ?_⟩
    · rw [rectangle_append hn hp]
      exact kpair_mem_prod.mpr ⟨hyp, hzq⟩
    · rw [rectangle_append hn hp]
      exact Subset.trans (product_subset hpA hqB) hAB

/-- **Source:** Jech, Chapter 11, Lebesgue measurable sets in (11.15)(ii), p. 147.
**Definition:** The finite-dimensional measurable family is the actual Carathéodory family of the rectangle outer measure.
**Rationale:** It is the domain of the finite-dimensional Lebesgue measure.
**Formalization:** Its members are actual subsets of the same finite product carrier. -/
noncomputable def finiteEuclideanMeasurableSets (n : V) : V :=
  caratheodorySets (finiteRectangleOuterMeasure n) (finiteRectangleSpace n)

/-- **Source:** Jech, Chapter 11, Lebesgue measure in (11.15)(ii)–(iii), p. 147.
**Definition:** Restrict the finite-dimensional rectangle outer measure to its measurable sets.
**Rationale:** This gives the countably additive measure used in the envelope and analytic regularity theorems.
**Formalization:** This is a graph on the actual Carathéodory domain. -/
noncomputable def finiteEuclideanLebesgueMeasure (n : V) : V :=
  caratheodoryMeasure (finiteRectangleOuterMeasure n) (finiteRectangleSpace n)

/-- **Source:** Jech, Chapter 11, (11.15)(ii)–(iii) and (v), p. 147.
**Statement:** The finite-dimensional rectangle measure is complete and countably additive in positive dimension.
**Proof:** Apply the Carathéodory measure theorem to the verified outer measure.
**Formalization:** The measure, domain and Euclidean carrier are actual internal sets. -/
theorem finiteEuclidean_completeMeasure (hCC : CountableChoice V) {n : V}
    (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) :
    IsCompleteMeasureOn (finiteEuclideanLebesgueMeasure n) (finiteEuclideanMeasurableSets n) (finiteRectangleSpace n) :=
  caratheodoryMeasure_complete (finiteRectangleOuter_isOuterMeasure hCC hn hn0)

/-- **Source:** Jech, Chapter 11, Borel inclusion in (11.15)(ii), p. 147.
**Statement:** The finite-dimensional measurable family contains every product-open set.
**Proof:** The countable family of rational boxes contained in the open set covers it, and every box is measurable.
**Formalization:** The covering family is the image of a separated internal code subfamily. -/
theorem finiteEuclidean_open_measurable (hCC : CountableChoice V) {n U : V}
    (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) (hU : U ∈ˢ pairFirst (finiteEuclideanPresentation n)) :
    U ∈ˢ finiteEuclideanMeasurableSets n := by
  let D := sep (functionSet n rationalIntervalCodes) (fun p => finiteRectangle n p ⊆ˢ U)
  let F := image (finiteRectangle n) D
  have hc : AtMostCountable F := atMostCountable_image
    (atMostCountable_subset (rationalBoxes_countable hn) (show D ⊆ˢ functionSet n rationalIntervalCodes from sep_subset)) _
  have hF : F ⊆ˢ finiteEuclideanMeasurableSets n := by
    intro A hA
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hA
    exact mem_caratheodorySets.mpr (finiteRectangle_measurable hCC hn hn0 (rationalBoxes_valid (mem_sep.mp hp).1))
  have hUF : U = sUnion F := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨p, hp, hxp, hsub⟩ := finiteEuclidean_open_rational_box hn hU hx
      exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨p, mem_sep.mpr ⟨hp, hsub⟩, rfl⟩, hxp⟩
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hA
      exact (mem_sep.mp hp).2 x hxA
  exact hUF.symm ▸ (caratheodory_sigmaAlgebra (finiteRectangleOuter_isOuterMeasure hCC hn hn0)).atMostCountable_union_mem hc hF

/-- **Source:** Jech, Chapter 11, Borel inclusion in (11.15)(ii), p. 147.
**Statement:** Every Borel set in a positive finite Euclidean dimension is Lebesgue measurable.
**Proof:** A sigma-algebra containing the open sets contains the Borel sets.
**Formalization:** Borelness is taken for the actual finite product topology and carrier. -/
theorem finiteEuclidean_borel_inclusion (hCC : CountableChoice V) {n : V}
    (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) :
    borelSets (pairFirst (finiteEuclideanPresentation n)) (pairSecond (finiteEuclideanPresentation n)) ⊆ˢ
      finiteEuclideanMeasurableSets n := by
  rw [← finiteRectangleSpace_eq_euclidean hn]
  exact borel_minimal (caratheodory_sigmaAlgebra (finiteRectangleOuter_isOuterMeasure hCC hn hn0))
    (fun _ => finiteEuclidean_open_measurable hCC hn hn0)

/-- **Source:** Jech, Chapter 11, measurable cover approximation in Lemma 11.13, p. 148.
**Statement:** The finite-dimensional rectangle outer measure admits measurable upper approximations.
**Proof:** Use countable unions of the verified measurable rectangle generators and the one-rectangle outer bounds.
**Formalization:** Applies the general cover criterion to the dimension's actual interpretation and volume graphs. -/
theorem finiteEuclidean_measurableUpperApproximations (hCC : CountableChoice V) {n : V}
    (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) :
    HasMeasurableUpperApproximations (finiteRectangleOuterMeasure n) (finiteRectangleSpace n) := by
  apply coverOuterMeasure_measurableUpperApproximations (finiteRectangleOuter_isOuterMeasure hCC hn hn0)
    (finiteRectangleCoverCosts_function hn)
  · intro p hp
    have he : value (finiteRectangleCoverSets n) p = finiteRectangle n p := value_graph_on _ _ hp
    rw [he]
    exact finiteRectangle_measurable hCC hn hn0 hp
  · intro p hp
    have he : value (finiteRectangleCoverSets n) p = finiteRectangle n p := value_graph_on _ _ hp
    have hc : value (finiteRectangleCoverCosts n) p = finiteRectangleVolume n p := value_graph_on _ _ hp
    rw [he, hc]
    exact finiteRectangleOuter_le_volume hn hn0 hp

private theorem finiteRectangleSpace_nonempty {n : V} (hn : n ∈ˢ (omega : V)) :
    ∃ x, x ∈ˢ finiteRectangleSpace n := by
  apply natural_induction (fun n => ∃ x, x ∈ˢ finiteRectangleSpace n) ?_ ?_ hn
  · rw [finiteRectangleSpace, finiteCartesian_zero]
    exact ⟨_, mem_sing.mpr rfl⟩
  · intro n hn ⟨x, hx⟩
    rw [finiteRectangleSpace, finiteCartesian_succ _ hn]
    exact ⟨kpair x realZero, kpair_mem_prod.mpr ⟨hx, real_zero_one_mem.1⟩⟩

/-- **Source:** Jech, Chapter 11, sigma finiteness in (11.15)(iv), p. 147.
**Statement:** The finite-dimensional Euclidean carrier has a countable measurable cover by sets of finite outer value.
**Proof:** Enumerate all rational boxes. They cover the space, and each has outer value at most its finite volume.
**Formalization:** The exhaustion is an actual omega-domain graph on the given Cartesian carrier. -/
theorem finiteEuclidean_finiteExhaustion (hCC : CountableChoice V) {n : V}
    (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) :
    ∃ E, IsFunctionFrom E omega (finiteEuclideanMeasurableSets n) ∧ sUnion (ran E) = finiteRectangleSpace n ∧
      ∀ i, i ∈ˢ (omega : V) → value (finiteRectangleOuterMeasure n) (value E i) ∈ˢ realSet := by
  have hX := finiteRectangleSpace_eq_euclidean hn
  have hwhole := (finiteEuclidean_polish hn).1.whole_mem
  have hne : ∃ p, p ∈ˢ functionSet n (rationalIntervalCodes : V) := by
    obtain ⟨x, hx⟩ := finiteRectangleSpace_nonempty hn
    obtain ⟨p, hp, _, _⟩ := finiteEuclidean_open_rational_box hn hwhole (hX ▸ hx)
    exact ⟨p, hp⟩
  obtain ⟨e, he⟩ := projectsOnto_of_cardinalLE (rationalBoxes_countable hn).cardinalLE hne
  let E := graph omega (fun i => finiteRectangle n (value e i))
  have hE : IsFunctionFrom E omega (finiteEuclideanMeasurableSets n) :=
    graph_isFunctionFrom (fun i hi => mem_caratheodorySets.mpr
      (finiteRectangle_measurable hCC hn hn0 (rationalBoxes_valid (function_value_mem he.1 hi))))
  refine ⟨E, hE, ?_, ?_⟩
  · apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy, hxy⟩ := mem_sUnion.mp hx
      exact (mem_caratheodorySets.mp (hE.2.2 y hy)).1 x hxy
    · intro hx
      obtain ⟨p, hp, hxp, _⟩ := finiteEuclidean_open_rational_box hn hwhole (hX ▸ hx)
      obtain ⟨i, hi, heq⟩ := surjection_value_surjective he hp
      apply (mem_sequenceSup hE.1).mpr
      refine ⟨i, hE.2.1.symm ▸ hi, ?_⟩
      rwa [value_graph_on _ _ hi, heq]
  · intro i hi
    rw [value_graph_on _ _ hi]
    have hp := rationalBoxes_valid (function_value_mem he.1 hi)
    have hv := (finiteRectangleVolume_valid hn (fun j hj => function_value_mem (mem_functionSet.mp hp) hj)).1
    have hM := finiteRectangleOuter_isOuterMeasure hCC hn hn0
    have hb : finiteRectangle n (value e i) ⊆ˢ finiteRectangleSpace n := by
      have hm := mem_power.mp (function_value_mem (finiteRectangleCoverSets_function hn) hp)
      rw [show value (finiteRectangleCoverSets n) (value e i) = finiteRectangle n (value e i)
        from value_graph_on _ _ hp] at hm
      exact hm
    exact enn_finite_of_subset_real (hM.value_mem hb) hv (finiteRectangleOuter_le_volume hn hn0 hp)

/-- **Source:** Jech, Chapter 11, the Euclidean measurable envelope in Lemma 11.13, p. 148.
**Statement:** Every subset of a positive finite-dimensional Euclidean product has a measurable envelope whose measurable excess subsets have measure zero.
**Proof:** Apply the sigma-finite envelope construction with the rectangle upper approximations and rational-box exhaustion.
**Formalization:** No additional geometric premise is needed for the actual rectangle measure. -/
theorem finiteEuclidean_measurableEnvelope (hCC : CountableChoice V) {n A : V}
    (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) (hA : A ⊆ˢ pairSecond (finiteEuclideanPresentation n)) :
    ∃ B, B ∈ˢ finiteEuclideanMeasurableSets n ∧ A ⊆ˢ B ∧
      ∀ Z, Z ∈ˢ finiteEuclideanMeasurableSets n → Z ⊆ˢ diff B A → value (finiteEuclideanLebesgueMeasure n) Z = realZero := by
  have hA' := (finiteRectangleSpace_eq_euclidean hn).symm ▸ hA
  have hm := finiteRectangleOuter_isOuterMeasure hCC hn hn0
  obtain ⟨E, hE, hEX, hEfin⟩ := finiteEuclidean_finiteExhaustion hCC hn hn0
  obtain ⟨B, hB, hAB, hnull⟩ := exists_measurableEnvelope hm hCC
    (finiteEuclidean_measurableUpperApproximations hCC hn hn0) hE hEX hEfin hA'
  refine ⟨B, mem_caratheodorySets.mpr hB, hAB, ?_⟩
  intro Z hZ hZA
  rw [finiteEuclideanLebesgueMeasure, caratheodoryMeasure_value hm hZ]
  exact hnull Z (mem_caratheodorySets.mp hZ) hZA

/-- **Source:** Jech, Theorem 11.18(i), pp. 150–151.
**Statement:** Every analytic subset of a positive finite-dimensional Euclidean product is Lebesgue measurable.
**Proof:** Use the general analytic envelope theorem with the finite rectangle outer measure, its measurable open sets,
its upper approximations, and its countable finite-measure exhaustion.
**Formalization:** All geometric hypotheses are discharged for the actual finite product and its measure. -/
theorem finiteEuclidean_analytic_lebesgueMeasurable (hCC : CountableChoice V) {n A : V}
    (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty)
    (hA : IsAnalytic (pairFirst (finiteEuclideanPresentation n)) (pairSecond (finiteEuclideanPresentation n)) A) :
    A ∈ˢ finiteEuclideanMeasurableSets n := by
  have he := finiteRectangleSpace_eq_euclidean hn
  have hP : IsPolishSpace (pairFirst (finiteEuclideanPresentation n)) (finiteRectangleSpace n) :=
    he.symm ▸ finiteEuclidean_polish hn
  obtain ⟨E, hE, hEX, hEfin⟩ := finiteEuclidean_finiteExhaustion hCC hn hn0
  exact mem_caratheodorySets.mpr (analytic_caratheodory_measurable hCC hP
    (finiteRectangleOuter_isOuterMeasure hCC hn hn0) (finiteEuclidean_measurableUpperApproximations hCC hn hn0)
    hE hEX hEfin (fun _ => finiteEuclidean_open_measurable hCC hn hn0) (he.symm ▸ hA))

end Jech.Chapter11
