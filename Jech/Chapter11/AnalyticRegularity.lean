import Jech.Chapter11.AnalyticEnvelopeTransfer
import Jech.Chapter11.MeasurableEnvelopes
import Jech.Chapter11.CategoryEnvelopes
import Jech.Chapter11.ProjectiveHierarchy
import Jech.Chapter11.FinitePolishProducts
import Jech.Chapter04.CantorMetric
import Jech.Chapter04.CantorProbability

/-!
# Measure and category regularity of analytic sets

For a suitable outer measure, being negligible means having outer value
zero. Every subset of a negligible set is negligible and measurable.
Countable subadditivity ensures that their countable unions remain
negligible. The measurable envelope theorem therefore yields
measurability for analytic sets. It applies to Lebesgue measure and to
the completed binary probability measure on Cantor space.

For category, first-category sets play the same role: each has the
Baire property, and their subsets and countable unions remain first
category. Category envelopes then prove the Baire property for analytic
subsets of every Polish space. Both properties pass to coanalytic real
sets by closure under relative complement.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

private theorem outer_null_family {m X C : V} (hm : IsOuterMeasure m X)
    (hC : AtMostCountable C) (hnull : ∀ D, D ∈ˢ C → D ⊆ˢ X ∧ value m D = realZero) :
    sUnion C ⊆ˢ X ∧ value m (sUnion C) = realZero := by
  classical
  have hCX : sUnion C ⊆ˢ X := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion.mp hx
    exact (hnull D hD).1 x hxD
  refine ⟨hCX, ?_⟩
  obtain ⟨q, hq⟩ := hC.cardinalLE
  have hi := inverse_isBijectionFrom hq.toRange
  let F := graph (omega : V) (fun n => if n ∈ˢ ran q then value (inverse q) n else empty)
  have hF : IsFunctionFrom F omega (power X) := by
    apply graph_isFunctionFrom
    intro n _
    by_cases hn : n ∈ˢ ran q
    · rw [ite_eq_left hn]
      exact mem_power.mpr (hnull _ (function_value_mem hi.1 hn)).1
    · rw [ite_eq_right hn]
      exact mem_power.mpr (empty_subset X)
  have hcover : sUnion C ⊆ˢ sUnion (ran F) := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion.mp hx
    have hqD := function_value_mem hq.1 hD
    have hterm : value F (value q D) = D := by
      rw [value_graph_on _ _ hqD,
        ite_eq_left (value_mem_ran hq.1.1 (hq.1.2.1.symm ▸ hD)), bijection_inverse_value hq.toRange hD]
    exact mem_sUnion.mpr ⟨D, hterm ▸ value_mem_ran hF.1 (hF.2.1.symm ▸ hqD), hxD⟩
  have hz : ennSum (graph omega (fun n => value m (value F n))) = realZero := by
    apply (ennSum_eq_zero_iff (hm.sequence_function hF)).mpr
    intro n hn
    rw [value_graph_on _ _ hn, value_graph_on _ _ hn]
    by_cases hnq : n ∈ˢ ran q
    · rw [ite_eq_left hnq]
      exact (hnull _ (function_value_mem hi.1 hnq)).2
    · rw [ite_eq_right hnq, hm.empty_eq]
  have hle := Subset.trans (hm.monotone _ _ hCX (setSequenceUnion_subset hF) hcover) (hm.countable_subadd F hF)
  rw [hz] at hle
  exact Subset.antisymm hle (enn_nonnegative (hm.value_mem hCX))

/-- **Source:** Jech, the measure extension in Theorem 11.18(i), pp. 150–151.
**Statement:** Analytic subsets of a Polish space are measurable for an outer measure whose open sets
are measurable, which has measurable upper approximations, and which has a countable finite-measure exhaustion.
**Proof:** The measurable envelope theorem supplies the envelopes, and outer-null sets have the requisite countable ideal laws.
**Formalization:** The sufficient measure hypotheses are on the actual outer graph used to form the completed measurable algebra. -/
theorem analytic_caratheodory_measurable (hCC : CountableChoice V) {T X m E A : V}
    (hP : IsPolishSpace T X) (hm : IsOuterMeasure m X)
    (hApprox : HasMeasurableUpperApproximations m X)
    (hE : IsFunctionFrom E omega (caratheodorySets m X))
    (hEX : sUnion (ran E) = X)
    (hEfin : ∀ n, n ∈ˢ (omega : V) → value m (value E n) ∈ˢ realSet)
    (hOpen : T ⊆ˢ caratheodorySets m X) (hA : IsAnalytic T X A) :
    IsCaratheodoryMeasurable m X A := by
  have hM := caratheodory_sigmaAlgebra hm
  apply mem_caratheodorySets.mp
  apply analytic_mem_of_envelopes hCC hP.1 (polish_hausdorff hP) hM
    (fun D => D ⊆ˢ X ∧ value m D = realZero) _ _ _ _ _ hA
  · intro D hD
    have h := hM.toIsSetAlgebra.complement_mem (hOpen _ hD.2)
    rwa [relativeComplement_involution hD.1] at h
  · intro D hD
    exact mem_caratheodorySets.mpr (hm.null_subset hD.1 hD.2 (Subset.refl D)).1
  · intro D E hDE hE
    exact ⟨Subset.trans hDE hE.1, (hm.null_subset hE.1 hE.2 hDE).2⟩
  · intro C hC hD
    exact outer_null_family hm hC hD
  · intro S hS
    obtain ⟨B, hB, hSB, hN⟩ := exists_measurableEnvelope hm hCC hApprox hE hEX hEfin hS
    refine ⟨B, mem_caratheodorySets.mpr hB, hSB, ?_⟩
    intro D hD hSD
    exact ⟨hM.toIsSetAlgebra.member_subset hD, hN D (mem_caratheodorySets.mp hD) hSD⟩

/-- **Source:** Jech, the Euclidean case in the proof of Theorem 11.18(i), p. 150.
**Definition:** Form the finite product of copies of the real line, with its topology in the first coordinate and carrier in the second.
**Rationale:** This presents each finite-dimensional Euclidean space using the internal finite product.
**Formalization:** The number of factors is an actual finite ordinal. -/
noncomputable def finiteEuclideanPresentation (n : V) : V :=
  finitePolishProduct (graph omega (fun _ => kpair realTopology realSet)) n

/-- **Source:** Jech, the Euclidean case in the proof of Theorem 11.18(i), p. 150.
**Statement:** Analytic subsets of a finite-dimensional Euclidean space are measurable for any outer
measure with measurable open sets, measurable upper approximations, and a countable finite-measure exhaustion.
**Proof:** The real line is Polish, so its finite products are Polish. Apply the general measurable-envelope theorem.
**Formalization:** The outer measure and its exhaustion are explicit arguments on the internal product carrier. -/
theorem finiteEuclidean_analytic_measurable (hCC : CountableChoice V) {n m E A : V}
    (hn : n ∈ˢ (omega : V))
    (hm : IsOuterMeasure m (pairSecond (finiteEuclideanPresentation n)))
    (hApprox : HasMeasurableUpperApproximations m (pairSecond (finiteEuclideanPresentation n)))
    (hE : IsFunctionFrom E omega (caratheodorySets m (pairSecond (finiteEuclideanPresentation n))))
    (hEX : sUnion (ran E) = pairSecond (finiteEuclideanPresentation n))
    (hEfin : ∀ k, k ∈ˢ (omega : V) → value m (value E k) ∈ˢ realSet)
    (hOpen : pairFirst (finiteEuclideanPresentation n) ⊆ˢ caratheodorySets m (pairSecond (finiteEuclideanPresentation n)))
    (hA : IsAnalytic (pairFirst (finiteEuclideanPresentation n)) (pairSecond (finiteEuclideanPresentation n)) A) :
    IsCaratheodoryMeasurable m (pairSecond (finiteEuclideanPresentation n)) A := by
  have hP : IsPolishSpace (pairFirst (finiteEuclideanPresentation n)) (pairSecond (finiteEuclideanPresentation n)) := by
    unfold finiteEuclideanPresentation
    apply polish_finite_product _ hn
    intro k hk
    rw [value_graph_on _ _ (ordinal_omega.transitive _ _ hn hk), pairFirst_kpair, pairSecond_kpair]
    exact real_polish
  exact analytic_caratheodory_measurable hCC hP hm hApprox hE hEX hEfin hOpen hA

/-- **Source:** Jech, Theorem 11.18(i), pp. 150–151.
**Statement:** Every analytic set of reals is Lebesgue measurable.
**Proof:** Apply the common measurable-envelope argument to Lebesgue outer measure on the real line.
**Formalization:** The countable finite exhaustion and interval cover approximation come from the proved real measure construction. -/
theorem theorem_11_18_i (hCC : CountableChoice V) {A : V}
    (hA : IsAnalytic realTopology realSet A) : IsLebesgueMeasurable A := by
  obtain ⟨E, hE, hEX, hEfin⟩ := lebesgue_finiteExhaustion hCC
  exact mem_caratheodorySets.mpr (analytic_caratheodory_measurable hCC real_polish
    (lebesgueOuter_isOuterMeasure hCC) (lebesgue_measurableUpperApproximations hCC)
    hE hEX hEfin (fun _ hU => borel_lebesgue_measurable hCC (open_isBorel real_polish.1 hU)) hA)

/-- **Source:** Jech, Theorem 11.18(ii), pp. 150–151.
**Statement:** Every analytic subset of a Polish space has the Baire property.
**Proof:** Use the category envelopes and the sigma ideal of first-category sets in the common envelope argument.
**Formalization:** The ambient topology, its countable basis and the envelopes refer to the same internal Polish carrier. -/
theorem theorem_11_18_ii (hCC : CountableChoice V) {T X A : V}
    (hP : IsPolishSpace T X) (hA : IsAnalytic T X A) : HasBaireProperty T X A := by
  apply mem_bairePropertySets.mp
  apply analytic_mem_of_envelopes hCC hP.1 (polish_hausdorff hP) (lemma_11_15 hP.1 hCC).1
    (IsFirstCategory T X) _ _ _ _ _ hA
  · exact fun h => mem_bairePropertySets.mpr (closed_hasBaireProperty hP.1 h)
  · exact fun h => mem_bairePropertySets.mpr (firstCategory_hasBaireProperty hP.1 h)
  · exact fun hd h => firstCategory_subset hP.1 h hd
  · exact firstCategory_countable_union hP.1 hCC
  · intro S hS
    obtain ⟨B, hB, hSB, hN⟩ := exists_categoryEnvelope hP.1 (polish_secondCountable hP) hCC hS
    exact ⟨B, mem_bairePropertySets.mpr hB, hSB, fun D hD hSD => hN D (mem_bairePropertySets.mp hD) hSD⟩

/-- **Source:** Jech, Corollary 11.19, p. 150.
**Statement:** Every coanalytic set of reals is Lebesgue measurable and has the Baire property.
**Proof:** Its complement is analytic and both regularity classes are sigma-algebras.
**Formalization:** The hypothesis is membership in the first internal projective Pi family. -/
theorem corollary_11_19 (hCC : CountableChoice V) {A : V}
    (hA : A ∈ˢ projectivePi realTopology realSet (vsucc empty)) :
    IsLebesgueMeasurable A ∧ HasBaireProperty realTopology realSet A := by
  obtain ⟨hsub, hC⟩ := mem_projectivePi_one.mp hA
  have hm := (lebesgue_complete_measure hCC).1.sigmaAlgebra.toIsSetAlgebra.complement_mem
    (theorem_11_18_i hCC hC)
  have hB := (lemma_11_15 real_polish.1 hCC).1.toIsSetAlgebra.complement_mem
    (mem_bairePropertySets.mpr (theorem_11_18_ii hCC real_polish hC))
  rw [relativeComplement_involution hsub] at hm hB
  exact ⟨hm, mem_bairePropertySets.mp hB⟩

private theorem cantor_measurableUpperApproximations (hCC : CountableChoice V) :
    HasMeasurableUpperApproximations (cantorOuterMeasure : V) cantorSpace := by
  apply coverOuterMeasure_measurableUpperApproximations (cantorOuter_isOuterMeasure hCC)
    cantorCoverCosts_function
  · intro p hp
    rw [cantorCoverSets, value_graph_on _ _ hp]
    rcases mem_cantorCoverCodes.mp hp with rfl | ⟨s, hs, rfl⟩
    · rw [cantorCover_empty.2.1]
      exact mem_caratheodorySets.mp (cantor_measurable_sigmaAlgebra hCC).toIsSetAlgebra.empty_mem
    · rw [(cantorCover_tag hs).2.1]
      exact cantor_cylinder_measurable hCC hs
  · intro p hp
    rw [cantorCoverSets, value_graph_on _ _ hp, cantorCoverCosts, value_graph_on _ _ hp]
    change value (cantorOuterMeasure : V) (cantorCoverSet p) ⊆ˢ cantorCoverCost p
    rcases mem_cantorCoverCodes.mp hp with rfl | ⟨s, hs, rfl⟩
    · rw [cantorCover_empty.2.1, cantorCover_empty.2.2, (cantorOuter_isOuterMeasure hCC).empty_eq]
      exact Subset.refl _
    · rw [(cantorCover_tag hs).2.1, (cantorCover_tag hs).2.2, cantorOuter_cylinder hs]
      exact Subset.refl _

/-- **Source:** Jech, the Polish-measure extension of Theorem 11.18(i), pp. 148, 150.
**Statement:** Every analytic subset of Cantor space is measurable for the completed binary product measure.
**Proof:** Measurable cylinders provide upper approximations for the cover outer measure, and the whole carrier has finite outer value one.
**Formalization:** The application uses the existing internal Cantor product measure. -/
theorem cantor_analytic_measurable (hCC : CountableChoice V) {A : V}
    (hA : IsAnalytic cantorTopology cantorSpace A) : A ∈ˢ cantorMeasurableSets := by
  let E := graph (omega : V) (fun _ => (cantorSpace : V))
  have hE : IsFunctionFrom E omega (cantorMeasurableSets : V) :=
    graph_isFunctionFrom (fun _ _ => (cantor_measurable_sigmaAlgebra hCC).toIsSetAlgebra.whole_mem)
  have hEX : sUnion (ran E) = cantorSpace := by
    rw [ran_graph_eq_image]
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hx
      obtain ⟨_, _, rfl⟩ := mem_image.mp hC
      exact hxC
    · intro hx
      exact mem_sUnion.mpr ⟨cantorSpace, mem_image.mpr ⟨empty, empty_mem_omega, rfl⟩, hx⟩
  have hfin (n : V) (hn : n ∈ˢ (omega : V)) : value cantorOuterMeasure (value E n) ∈ˢ realSet := by
    rw [value_graph_on _ _ hn, ← cantorCylinder_empty, cantorOuter_cylinder empty_mem_finiteSequences_two,
      cantorCylinderWeight_empty]
    exact real_zero_one_mem.2
  exact mem_caratheodorySets.mpr (analytic_caratheodory_measurable hCC cantor_polish
    (cantorOuter_isOuterMeasure hCC) (cantor_measurableUpperApproximations hCC)
    hE hEX hfin (cantor_open_measurable hCC) hA)

end Jech.Chapter11
