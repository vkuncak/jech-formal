import Jech.Chapter10.LebesgueExtension
import Jech.Chapter10.LebesgueTranslations
import Jech.Chapter10.CountableMeasureSums
import Jech.Chapter10.MeasureRestrictions
import Jech.Chapter10.VitaliRepresentatives

/-!
# Extending Lebesgue measure on the whole real line

Starting from the total extension on $[0,1]$, enumerate the rational
translates of the unit interval. They cover the real line: for a real
$x$, take a rational $q$ strictly between $x-1$ and $x$. Put a real
in the first interval of the enumeration that contains it. This gives
a disjoint measurable partition, with each piece contained in its
corresponding translate.

<details class="proof" markdown="1">
<summary>Proof of the extension</summary>

Translate one piece back inside the unit interval and restrict the
total extension there. Push this restricted measure to the real line
by translating forward. The resulting measure is concentrated on the
piece. For a Lebesgue measurable set $A$, its value is the Lebesgue
measure of the intersection of $A$ with that piece by translation
invariance and the established unit-interval agreement.

Sum these measures over the partition. Countable additivity follows
from the exchange of the two nonnegative series. On each Lebesgue
measurable set the sum is its original Lebesgue value, since the
intersections with the pieces form a disjoint measurable cover.
In particular, singletons are null, and agreement includes all Borel
sets and all Lebesgue measurable subsets of the real line.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, extending Lebesgue measure to the real line, p. 131.
**Definition:** Translate the unit interval by each value of a supplied countable listing of rational reals.
**Rationale:** The translates cover the real line and can be disjointified into measurable pieces.
**Formalization:** The sequence consists of actual image sets under real addition. -/
noncomputable def rationalUnitIntervalCover (Q : V) : V :=
  graph omega (fun i => ordinalRealTranslate (value Q i) ordinalUnitInterval)

/-- **Source:** Jech, Chapter 10, extending Lebesgue measure to the real line, p. 131.
**Statement:** The ordinal unit-cover graph equals the graph of the earlier real translates.
**Proof:** The interval and translations agree at each index by their exact comparisons.
**Formalization:** This is equality of the whole internal sequence, without changing the rational listing. -/
theorem rationalUnitIntervalCover_eq (Q : V) : rationalUnitIntervalCover Q =
    graph omega (fun i => realTranslate (value Q i) unitInterval) := by
  unfold rationalUnitIntervalCover
  rw [ordinalUnitInterval_eq]
  exact congrArg (graph omega) (funext fun i => ordinalRealTranslate_eq_realTranslate (value Q i) unitInterval)

private theorem unitInterval_measurable (hCC : CountableChoice V) : IsLebesgueMeasurable (unitInterval : V) := by
  rw [unitInterval_eq_closedOrderInterval]
  exact (lebesgue_interval_measure hCC real_zero_one_mem.1 real_zero_one_mem.2 realZero_lt_one.1
    (orderInterval_subset_closed RealLT (realSet : V) realZero realOne) (Subset.refl _)).1

/-- **Source:** Jech, Chapter 10, extending Lebesgue measure to the real line, p. 131.
**Statement:** The rational translates of the unit interval form a measurable countable cover of the real line.
**Proof:** Measurability is translation invariant. A rational between x minus one and x places any real x in one of the translated unit intervals.
**Formalization:** The cover graph evaluates on internal omega, and its union is the entire real carrier. -/
theorem rationalUnitIntervalCover_spec (hCC : CountableChoice V) {Q : V}
    (hQ : IsFunctionOnto Q omega (rationalRealImage : V)) :
    IsFunctionFrom (rationalUnitIntervalCover Q) omega lebesgueMeasurableSets ∧
      sUnion (ran (rationalUnitIntervalCover Q)) = (realSet : V) := by
  have hQR (i : V) (hi : i ∈ˢ (omega : V)) : value Q i ∈ˢ (realSet : V) :=
    rationalRealImage_dense.1 _ (function_value_mem hQ.1 hi)
  rw [rationalUnitIntervalCover_eq]
  refine ⟨graph_isFunctionFrom (fun i hi => IsLebesgueMeasurable.translate
    (unitInterval_measurable hCC) (hQR i hi)), ?_⟩
  rw [ran_graph_eq_image]
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
    exact realTranslate_subset (hQR i hi) unitInterval_subset x hxA
  · intro hx
    have hlt : RealLT (realSub x (realOne : V)) x := by
      apply (realSub_lt_iff_add hx real_zero_one_mem.2 hx).mpr
      have h := realAdd_lt_add_left real_zero_one_mem.1 real_zero_one_mem.2 hx realZero_lt_one
      rwa [realAdd_zero hx] at h
    obtain ⟨q, hq, hlow, hhigh⟩ := rationalRealImage_dense.2 _
      (realSub_mem_realSet hx real_zero_one_mem.2) x hx hlt
    have hqR := rationalRealImage_dense.1 q hq
    obtain ⟨i, hi, he⟩ := surjection_value_surjective hQ hq
    have hz : (realZero : V) ⊆ˢ realSub x q := (realSub_nonneg_iff hx hqR).mpr hhigh.1
    have hu : RealLT (realSub x q) (realOne : V) := by
      apply (realSub_lt_iff_add hx hqR real_zero_one_mem.2).mpr
      rw [realAdd_comm]
      exact (realSub_lt_iff_add hx real_zero_one_mem.2 hqR).mp hlow
    have hxu : realSub x q ∈ˢ (unitInterval : V) :=
      mem_unitInterval.mpr ⟨realSub_mem_realSet hx hqR, hz, hu.1⟩
    have ht : x ∈ˢ realTranslate q (unitInterval : V) := (mem_realTranslate hqR unitInterval_subset hx).mpr hxu
    refine mem_sUnion.mpr ⟨realTranslate (value Q i) unitInterval, mem_image.mpr ⟨i, hi, rfl⟩, ?_⟩
    rwa [he]

private noncomputable def unitPieceBase (t P : V) : V := ordinalRealTranslate (realOrdinalNeg t) P

private noncomputable def unitPieceTranslation (t P : V) : V :=
  graph (unitPieceBase t P) (fun x => realOrdinalAdd x t)

private theorem unitPieceBase_eq (t P : V) : unitPieceBase t P = realTranslate (realNeg t) P := by
  rw [unitPieceBase, ordinalRealTranslate_eq_realTranslate, realOrdinalNeg_eq]

private theorem unitPieceTranslation_eq (t P : V) :
    unitPieceTranslation t P = graph (unitPieceBase t P) (fun x => realAdd x t) := by
  unfold unitPieceTranslation
  exact congrArg (graph (unitPieceBase t P)) (funext fun x => realOrdinalAdd_eq x t)

private theorem unitPieceBase_subset {t P : V} (ht : t ∈ˢ (realSet : V))
    (hP : P ⊆ˢ realTranslate t unitInterval) : unitPieceBase t P ⊆ˢ (unitInterval : V) := by
  rw [unitPieceBase_eq]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  have h : realAdd y (realNeg t) ∈ˢ realTranslate (realNeg t) (realTranslate t (unitInterval : V)) :=
    mem_image.mpr ⟨y, hP y hy, rfl⟩
  rwa [realTranslate_inverse ht unitInterval_subset] at h

private theorem unitPieceTranslation_function {t P : V} (ht : t ∈ˢ (realSet : V))
    (hP : P ⊆ˢ realTranslate t unitInterval) :
    IsFunctionFrom (unitPieceTranslation t P) (unitPieceBase t P) realSet := by
  rw [unitPieceTranslation_eq]
  exact graph_isFunctionFrom (fun x hx => realAdd_mem_realSet (unitInterval_subset x (unitPieceBase_subset ht hP x hx)) ht)

private theorem unitPieceTranslation_value {t P x : V} (hx : x ∈ˢ unitPieceBase t P) :
    value (unitPieceTranslation t P) x = realAdd x t := by
  rw [unitPieceTranslation_eq, value_graph_on _ _ hx]

private theorem unitPieceTranslation_preimage {t P A : V} (ht : t ∈ˢ (realSet : V))
    (hP : P ⊆ˢ realTranslate t unitInterval) (hA : A ⊆ˢ realSet) :
    inverseImage (unitPieceTranslation t P) A = realTranslate (realNeg t) (inter A P) := by
  let B := unitPieceBase t P
  let j := unitPieceTranslation t P
  have hj := unitPieceTranslation_function ht hP
  have hPR := hP.trans (realTranslate_subset ht unitInterval_subset)
  have hBR := (unitPieceBase_subset ht hP).trans unitInterval_subset
  have hnt := realNeg_mem_realSet ht
  have he := realTranslate_inter hnt hA hPR
  rw [he]
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxB, hxA⟩ := (preimage_mem_iff hj).mp hx
    rw [unitPieceTranslation_value hxB] at hxA
    refine mem_inter.mpr ⟨(mem_realTranslate hnt hA (hBR x hxB)).mpr ?_, unitPieceBase_eq t P ▸ hxB⟩
    change realAdd x (realNeg (realNeg t)) ∈ˢ A
    rwa [realNeg_neg ht]
  · intro hx
    obtain ⟨hxA, hxB⟩ := mem_inter.mp hx
    have hxB' : x ∈ˢ B := by
      change x ∈ˢ unitPieceBase t P
      rwa [unitPieceBase_eq]
    apply (preimage_mem_iff hj).mpr
    refine ⟨hxB', ?_⟩
    have hxa := (mem_realTranslate hnt hA (hBR x hxB')).mp hxA
    change realAdd x (realNeg (realNeg t)) ∈ˢ A at hxa
    rwa [realNeg_neg ht, ← unitPieceTranslation_value hxB'] at hxa

/-- **Source:** Jech, Chapter 10, extension of the unit-interval measure to the real line, p. 131.
**Definition:** The measure on a translated piece is the forward translation of the unit-interval measure restricted to the inverse-translated piece.
**Rationale:** The forward measure is defined on all real subsets and is supported on that piece.
**Formalization:** Restriction, translation graph, and pushforward are the established internal operations. -/
noncomputable def translatedUnitPieceMeasure (ν t P : V) : V :=
  measurePushforward (measureRestriction ν (unitPieceBase t P)) (unitPieceTranslation t P) realOrdinalSet

private theorem translatedUnitPieceMeasure_eq (ν t P : V) : translatedUnitPieceMeasure ν t P =
    measurePushforward (measureRestriction ν (unitPieceBase t P)) (unitPieceTranslation t P) realSet := by
  rw [translatedUnitPieceMeasure, realOrdinalSet_eq_realSet]

/-- **Source:** Jech, Chapter 10, extension of the unit-interval measure to the real line, p. 131.
**Statement:** A piece inside a translate of the unit interval carries the translated restricted total measure on the full real power set.
**Proof:** Restrict the unit-interval measure to the piece's inverse translate and push along the forward translation graph.
**Formalization:** The piece is allowed to be empty, and the construction uses no normalization of its mass. -/
theorem translatedUnitPieceMeasure_isMeasure {ν t P : V} (hν : IsMeasureOn ν (power (unitInterval : V)) unitInterval)
    (ht : t ∈ˢ (realSet : V)) (hP : P ⊆ˢ realTranslate t unitInterval) :
    IsMeasureOn (translatedUnitPieceMeasure ν t P) (power (realSet : V)) realSet := by
  rw [translatedUnitPieceMeasure_eq]
  exact measurePushforward_isMeasure (measureRestriction_isMeasure hν (unitPieceBase_subset ht hP))
    (unitPieceTranslation_function ht hP)

/-- **Source:** Jech, Chapter 10, extension of the unit-interval measure to the real line, p. 131.
**Statement:** A transported piece measure evaluates a Lebesgue measurable set as the Lebesgue measure of its intersection with the piece.
**Proof:** Its inverse image is exactly the inverse translate of that intersection, so apply agreement on the unit interval and Lebesgue translation invariance.
**Formalization:** Both the translated graph and the evaluated sets are internal. -/
theorem translatedUnitPieceMeasure_agrees (hCC : CountableChoice V) {ν t P A : V}
    (hν : ∀ B, B ⊆ˢ (unitInterval : V) → IsLebesgueMeasurable B → value ν B = value lebesgueMeasure B)
    (ht : t ∈ˢ (realSet : V)) (hP : P ⊆ˢ realTranslate t unitInterval)
    (hPm : IsLebesgueMeasurable P) (hAm : IsLebesgueMeasurable A) :
    value (translatedUnitPieceMeasure ν t P) A = value (lebesgueMeasure : V) (inter A P) := by
  let j := unitPieceTranslation t P
  have hA := (mem_caratheodorySets.mp hAm).1
  have hj := unitPieceTranslation_function ht hP
  have hpre := unitPieceTranslation_preimage ht hP hA
  have hunit : realTranslate (realNeg t) (inter A P) ⊆ˢ (unitInterval : V) := by
    rw [← hpre]
    exact (preimage_subset hj A).trans (unitPieceBase_subset ht hP)
  have hI := (lebesgue_sigmaAlgebra hCC).toIsSetAlgebra.inter_mem hAm hPm
  have htranslate := IsLebesgueMeasurable.translate hI (realNeg_mem_realSet ht)
  rw [translatedUnitPieceMeasure_eq]
  rw [measurePushforward_value hA, measureRestriction_value (preimage_subset hj A), hpre,
    hν _ hunit htranslate, lebesgueMeasure_translate hCC hI (realNeg_mem_realSet ht)]

/-- **Source:** Jech, Chapter 10, extension of the unit-interval measure to the real line, p. 131.
**Statement:** An extension on the unit interval gives a countably additive measure on all real subsets agreeing with Lebesgue measure on its entire measurable family.
**Proof:** Enumerate rational unit-interval translates and disjointify their cover. Sum the transported restricted measures and compare the summands on the intersections with each piece.
**Formalization:** The partition, sequence of measures, and full real-line sum are actual internal graphs. The resulting measure is allowed infinite values.
**Axiom note:** CountableChoice is explicit for the existing Lebesgue interface. -/
theorem unitInterval_extension_extends_lebesgue_line (hCC : CountableChoice V) {ν : V}
    (hνm : IsMeasureOn ν (power (unitInterval : V)) unitInterval)
    (hν : ∀ B, B ⊆ˢ (unitInterval : V) → IsLebesgueMeasurable B → value ν B = value lebesgueMeasure B) :
    ∃ μ, IsMeasureOn μ (power (realSet : V)) realSet ∧
      ∀ A, IsLebesgueMeasurable A → value μ A = value lebesgueMeasure A := by
  obtain ⟨Q, hQ⟩ := (rationalRealImage_countable (V := V)).symm
  let T := rationalUnitIntervalCover Q
  let P := disjointify T
  let M := graph omega (fun i => translatedUnitPieceMeasure ν (value Q i) (value P i))
  have hL := (lebesgue_complete_measure hCC).1
  have hcover := rationalUnitIntervalCover_spec hCC ⟨hQ.1, hQ.2.2⟩
  have hTP : IsFunctionFrom T omega (power (realSet : V)) :=
    ⟨hcover.1.1, hcover.1.2.1, fun A hA => mem_power.mpr
      (mem_caratheodorySets.mp (hcover.1.2.2 A hA)).1⟩
  have hP := hL.sigmaAlgebra.toIsSetAlgebra.disjointify_function hcover.1
  have hPU : sUnion (ran P) = (realSet : V) := (disjointify_union hTP).trans hcover.2
  have hQR (i : V) (hi : i ∈ˢ (omega : V)) : value Q i ∈ˢ (realSet : V) :=
    rationalRealImage_dense.1 _ (function_value_mem hQ.1 hi)
  have hpiece (i : V) (hi : i ∈ˢ (omega : V)) : value P i ⊆ˢ realTranslate (value Q i) unitInterval := by
    have hT : value T i = realTranslate (value Q i) unitInterval := by
      change value (rationalUnitIntervalCover Q) i = _
      rw [rationalUnitIntervalCover_eq, value_graph_on _ _ hi]
    rw [show value P i = diff (value T i) (setPrefixUnion T i) from value_graph_on _ _ hi,
      hT]
    exact sep_subset
  have hMv (i : V) (hi : i ∈ˢ (omega : V)) : value M i = translatedUnitPieceMeasure ν (value Q i) (value P i) :=
    value_graph_on _ _ hi
  have hM (i : V) (hi : i ∈ˢ (omega : V)) : IsMeasureOn (value M i) (power (realSet : V)) realSet := by
    rw [hMv i hi]
    exact translatedUnitPieceMeasure_isMeasure hνm (hQR i hi) (hpiece i hi)
  refine ⟨countableTotalMeasureSum realSet M, countableTotalMeasureSum_isMeasure hM, ?_⟩
  intro A hA
  have hAR := (mem_caratheodorySets.mp hA).1
  let E : V := graph omega (fun i => inter A (value P i))
  have hE : IsFunctionFrom E omega (lebesgueMeasurableSets : V) :=
    graph_isFunctionFrom (fun i hi => hL.sigmaAlgebra.toIsSetAlgebra.inter_mem hA (function_value_mem hP hi))
  have hEv (i : V) (hi : i ∈ˢ (omega : V)) : value E i = inter A (value P i) := value_graph_on _ _ hi
  have hEd : IsDisjointSetSequence E := by
    intro i hi j hj hij x hxi hxj
    rw [hEv i hi] at hxi
    rw [hEv j hj] at hxj
    exact disjointify_disjoint T i hi j hj hij x (mem_inter.mp hxi).2 (mem_inter.mp hxj).2
  have hEU : sUnion (ran E) = A := by
    rw [show E = graph omega (fun i => inter A (value P i)) from rfl, ran_graph_eq_image]
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hB
      exact (mem_inter.mp hxB).1
    · intro hx
      obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp (hPU.symm ▸ hAR x hx)
      obtain ⟨i, hiB⟩ := mem_ran.mp hB
      have hi : i ∈ˢ (omega : V) := hP.2.1 ▸ mem_dom.mpr ⟨B, hiB⟩
      exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨i, hi, rfl⟩,
        mem_inter.mpr ⟨hx, (value_eq_of_pair hP.1 hiB).symm ▸ hxB⟩⟩
  have he := hL.countable_add E hE hEd
  rw [hEU] at he
  rw [countableTotalMeasureSum_value hAR, he]
  apply ennSum_congr
    (graph_isFunctionFrom (fun i hi => function_value_mem (hM i hi).function (mem_power.mpr hAR)))
    (graph_isFunctionFrom (fun i hi => function_value_mem hL.function (function_value_mem hE hi)))
  intro i hi
  have hl : value (graph omega (fun j => value (value M j) A)) i = value (value M i) A :=
    value_graph_on _ _ hi
  have hr : value (graph omega (fun j => value (lebesgueMeasure : V) (value E j))) i =
      value (lebesgueMeasure : V) (value E i) := value_graph_on _ _ hi
  rw [hl, hr, hMv i hi, hEv i hi]
  exact translatedUnitPieceMeasure_agrees hCC hν (hQR i hi) (hpiece i hi) (function_value_mem hP hi) hA

/-- **Source:** Jech, Chapter 10, full Lebesgue extension after Corollary 10.10, p. 131.
**Statement:** An atomless probability measure gives a countably additive measure on the entire real power set, with null singletons, agreeing with Lebesgue measure on every Lebesgue measurable real set.
**Proof:** Obtain the total unit-interval extension by the fair binary construction, then combine its translations on the disjoint measurable partition of the line.
**Formalization:** The conclusion is a total measure rather than a finite probability normalization, and it supplies the actual extension graph. -/
theorem atomlessMeasure_extends_lebesgue_realLine (hAC : AxiomOfChoice V) {m S : V}
    (hm : IsAtomlessMeasure m S) : ∃ μ, IsMeasureOn μ (power (realSet : V)) realSet ∧
      (∀ x, x ∈ˢ (realSet : V) → value μ (sing x) = realZero) ∧
      ∀ A, IsLebesgueMeasurable A → value μ A = value lebesgueMeasure A := by
  have hCC := hAC.countableChoice
  obtain ⟨ν, hνm, hν⟩ := atomlessMeasure_extends_lebesgue_unitInterval hAC hm
  obtain ⟨μ, hμ, hLeb⟩ := unitInterval_extension_extends_lebesgue_line hCC hνm.toIsMeasureOn hν
  refine ⟨μ, hμ, ?_, hLeb⟩
  intro x hx
  have hs : sing x ⊆ˢ (realSet : V) := fun y hy => (mem_sing.mp hy).symm ▸ hx
  have hz := lebesgueOuter_singleton hCC hx
  have hmeas := ((lebesgueOuter_isOuterMeasure hCC).null_subset hs hz (Subset.refl _)).1
  have hsL : IsLebesgueMeasurable (sing x) := mem_caratheodorySets.mpr hmeas
  exact (hLeb _ hsL).trans ((lebesgueMeasure_value hCC hsL).trans hz)

end Jech.Chapter10
