import Jech.Chapter07.BooleanSmallAntichains
import Jech.Chapter07.BooleanPartitions
import Jech.Chapter07.SetQuotientCompleteness

/-!
# Saturation of an ideal and of its quotient

## Positive sets that are almost disjoint

For an ideal $I$ on $S$, a set is **positive** when it is a
subset of $S$ outside $I$. The analogue of a Boolean antichain
is a family of positive sets whose pairwise intersections belong
to $I$. These sets need not be literally disjoint. Their classes
in $\mathcal P(S)/I$ are nonzero and have zero pairwise meets.

This is the convention for **saturation of an ideal** used with
Boolean quotients. It is kept separate from bounds on families
of genuinely disjoint positive sets, which occur in the measure
section of Chapter 10. Converting between those two set-family
conditions can require additional completeness or selection
arguments; it is not part of the definition here.

The quotient correspondence preserves the exact cardinality
of an antichain. Distinct almost-disjoint positive sets cannot
have the same class: their common class would be the class of
their intersection, hence zero. Conversely, selecting one
representative for each member of a quotient antichain gives
an almost-disjoint positive family of the same size.

<details class="proof" markdown="1">
<summary>Proof of the cardinal-preserving correspondence</summary>

Map each member of a set antichain to its actual equivalence
class. Positivity follows from the zero-class criterion. For
distinct representatives, their intersection is in the ideal,
so the quotient meet is zero. If their classes were equal,
idempotence would identify that zero meet with their positive
class. The class map is therefore a bijection onto its image.

For a quotient antichain, use the explicitly assumed Axiom of
Choice to select a subset representative of each class. The
selection map is injective, since equal representatives have
equal classes. Its image consists of positive sets, and distinct
members have ideal-small intersection by the quotient-meet
formula. Taking classes of this image recovers the original
antichain exactly.

Only this simultaneous representative selection uses internal
Choice. The passage from a given family of subsets to its class
family needs none. Consequently, quotient chain conditions
always imply their ideal-family versions; the converse is stated
with the selection assumption.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, saturation and quotients, pp.80,84; Chapter 10, ideal conventions.
**Definition:** An ideal antichain is a family of subsets outside the ideal with ideal-small intersections between distinct members.
**Rationale:** These are precisely the positive representatives of Boolean quotient antichains.
**Formalization:** Retains the actual carrier and intersection condition; literal disjointness is not substituted for small intersection. -/
def IsIdealAntichain (I S W : V) : Prop :=
  W ⊆ˢ power S ∧ (∀ A, A ∈ˢ W → ¬ A ∈ˢ I) ∧
    ∀ A, A ∈ˢ W → ∀ B, B ∈ˢ W → A ≠ B → inter A B ∈ˢ I

/-- **Source:** Jech, Chapter 7, ideal form of the kappa-chain condition, p.84.
**Definition:** A proper ideal is kappa-saturated when no ideal antichain admits an injection from kappa.
**Rationale:** Expresses saturation using actual subsets before passing to the quotient.
**Formalization:** Includes proper-ideal laws and uses internal injection comparison without implicit cardinal comparability. -/
structure IsKappaSaturatedIdealOn (I S k : V) : Prop where
  ideal : IsIdealOn I S
  chainCondition : ∀ W, IsIdealAntichain I S W → ¬ CardinalLE k W

/-- **Source:** Jech, Chapter 7, ideal form of c.c.c., p.84; Chapter 10, positive-set families.
**Definition:** A proper ideal has the countable ideal chain condition when each ideal antichain is at most countable.
**Rationale:** Gives a direct countability interface for later measure ideals.
**Formalization:** This refers to intersections in the ideal, not merely empty intersections. -/
structure HasCountableIdealChainCondition (I S : V) : Prop where
  ideal : IsIdealOn I S
  countable : ∀ W, IsIdealAntichain I S W → AtMostCountable W

/-- **Source:** Jech, Chapter 7, antichain subfamilies in ideal quotients, pp.80,84.
**Statement:** A subfamily of an ideal antichain remains an ideal antichain.
**Proof:** Restrict the carrier, positivity, and intersection requirements.
**Formalization:** Does not require Choice or ideal completeness. -/
theorem IsIdealAntichain.mono {I S W Z : V} (hW : IsIdealAntichain I S W) (hZW : Z ⊆ˢ W) :
    IsIdealAntichain I S Z :=
  ⟨Subset.trans hZW hW.1, fun A hA => hW.2.1 A (hZW A hA),
    fun A hA B hB hne => hW.2.2 A (hZW A hA) B (hZW B hB) hne⟩

/-- **Source:** Jech, Chapter 7, antichains and actual quotient classes, pp.80,84.
**Statement:** Classes of an ideal antichain form a quotient antichain equinumerous with the original family.
**Proof:** The quotient operations give zero meets, and equal positive classes would contradict their ideal-small intersection.
**Formalization:** Constructs the image family and actual bijection graph without selecting representatives. -/
theorem IsIdealAntichain.quotient {I S W : V} (hW : IsIdealAntichain I S W)
    (hI : IsIdealOn I S) :
    IsBooleanAntichain hI.quotientAlgebra (image (setIdealClass S I) W) ∧
      EquinumerousSets W (image (setIdealClass S I) W) := by
  have hsub : ∀ A, A ∈ˢ W → A ⊆ˢ S := fun A hA => mem_power.mp (hW.1 A hA)
  have hinj : ∀ A B, A ∈ˢ W → B ∈ˢ W → setIdealClass S I A = setIdealClass S I B → A = B := by
    intro A B hA hB he
    apply Classical.byContradiction
    intro hn
    have hz := (hI.class_zero_iff (Subset.trans (fun x hx => (mem_inter.mp hx).1) (hsub A hA))).mpr
      (hW.2.2 A hA B hB hn)
    have hm := (hI.quotient_operations (hsub A hA) (hsub B hB)).2.1
    rw [← he, hI.quotientAlgebra.meet_self (setIdealClass_mem (hsub A hA)), hz] at hm
    exact hW.2.1 A hA ((hI.class_zero_iff (hsub A hA)).mp hm)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro q hq
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hq
    exact mem_booleanPositive.mpr ⟨setIdealClass_mem (hsub A hA),
      fun he => hW.2.1 A hA ((hI.class_zero_iff (hsub A hA)).mp he)⟩
  · intro q hq r hr hne
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hq
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hr
    have hAB : A ≠ B := fun he => hne (congrArg (setIdealClass S I) he)
    rw [(hI.quotient_operations (hsub A hA) (hsub B hB)).2.1]
    exact (hI.class_zero_iff (Subset.trans (fun x hx => (mem_inter.mp hx).1) (hsub A hA))).mpr
      (hW.2.2 A hA B hB hAB)
  · refine ⟨graph W (setIdealClass S I), graph_isBijectionFrom ?_ hinj ?_⟩
    · exact fun A hA => mem_image.mpr ⟨A, hA, rfl⟩
    · intro q hq
      obtain ⟨A, hA, he⟩ := mem_image.mp hq
      exact ⟨A, hA, he.symm⟩

/-- **Source:** Jech, Chapter 7, representatives of quotient antichains, pp.80,84.
**Statement:** Under AC each quotient antichain has an equinumerous ideal-antichain family of representatives whose class image is exactly the original family.
**Proof:** Select one bounded subset representative per class, then use class identities to prove positivity, small intersections, and injectivity.
**Formalization:** Returns the actual representative family and exact image equality, not only a cardinal estimate.
**Axiom note:** AC is used precisely to select representatives simultaneously. -/
theorem booleanAntichain_ideal_representatives (hAC : AxiomOfChoice V) {I S W : V}
    (hI : IsIdealOn I S) (hW : IsBooleanAntichain hI.quotientAlgebra W) :
    ∃ P, IsIdealAntichain I S P ∧ EquinumerousSets P W ∧ image (setIdealClass S I) P = W := by
  obtain ⟨f, hf, hrep⟩ := hAC.select W (power S) (fun q A => setIdealClass S I A = q) (by
    intro q hq
    obtain ⟨A, hA, he⟩ := mem_setIdealQuotient.mp (hW.subset q hq)
    exact ⟨A, mem_power.mpr hA, he.symm⟩)
  have hsub : ∀ q, q ∈ˢ W → value f q ⊆ˢ S :=
    fun q hq => mem_power.mp (function_value_mem hf hq)
  have hinj : ∀ q r, q ∈ˢ W → r ∈ˢ W → value f q = value f r → q = r := by
    intro q r hq hr he
    exact (hrep q hq).symm.trans ((congrArg (setIdealClass S I) he).trans (hrep r hr))
  let P := image (value f) W
  have hP : IsIdealAntichain I S P := by
    refine ⟨?_, ?_, ?_⟩
    · intro A hA
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hA
      exact function_value_mem hf hq
    · intro A hA hAI
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hA
      have hz := (hI.class_zero_iff (hsub q hq)).mpr hAI
      rw [hrep q hq] at hz
      exact hW.ne_zero hq hz
    · intro A hA B hB hn
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hA
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hB
      have hqr : q ≠ r := fun he => hn (congrArg (value f) he)
      apply (hI.class_zero_iff (Subset.trans (fun x hx => (mem_inter.mp hx).1) (hsub q hq))).mp
      rw [← (hI.quotient_operations (hsub q hq) (hsub r hr)).2.1, hrep q hq, hrep r hr]
      exact hW.2 q hq r hr hqr
  have he : EquinumerousSets W P := by
    refine ⟨graph W (value f), graph_isBijectionFrom ?_ hinj ?_⟩
    · exact fun q hq => mem_image.mpr ⟨q, hq, rfl⟩
    · intro A hA
      obtain ⟨q, hq, hAq⟩ := mem_image.mp hA
      exact ⟨q, hq, hAq.symm⟩
  refine ⟨P, hP, he.symm, ?_⟩
  apply ext
  intro q
  constructor
  · intro hq
    obtain ⟨A, hA, hqA⟩ := mem_image.mp hq
    obtain ⟨r, hr, hAr⟩ := mem_image.mp hA
    rw [hAr, hrep r hr] at hqA
    exact hqA.symm ▸ hr
  · intro hq
    exact mem_image.mpr ⟨value f q, mem_image.mpr ⟨q, hq, rfl⟩, (hrep q hq).symm⟩

/-- **Source:** Jech, Chapter 7, saturation passes from the quotient to its ideal, p.84.
**Statement:** A quotient kappa-chain condition implies kappa-saturation of the ideal's positive-set families.
**Proof:** An ideal antichain maps bijectively to a quotient antichain, so a forbidden injection transfers to its class image.
**Formalization:** This implication uses no internal Choice. -/
theorem IsIdealOn.saturated_of_quotient {I S k : V} (hI : IsIdealOn I S)
    (h : IsKappaChainCondition hI.quotientAlgebra k) : IsKappaSaturatedIdealOn I S k := by
  refine ⟨hI, ?_⟩
  intro W hW hkW
  have hh := hW.quotient hI
  exact h _ hh.1 (hkW.trans hh.2.cardinalLE)

/-- **Source:** Jech, Chapter 7, quotient form of saturated ideals, p.84.
**Statement:** Under AC a saturated ideal gives the same chain condition on its actual Boolean quotient.
**Proof:** Lift any quotient antichain to an equinumerous positive-set antichain and transfer a proposed forbidden injection.
**Formalization:** Uses the proved representative construction.
**Axiom note:** AC is confined to simultaneous representative selection. -/
theorem IsKappaSaturatedIdealOn.quotient {I S k : V} (h : IsKappaSaturatedIdealOn I S k)
    (hAC : AxiomOfChoice V) : IsKappaChainCondition h.ideal.quotientAlgebra k := by
  intro W hW hkW
  obtain ⟨P, hP, he, _⟩ := booleanAntichain_ideal_representatives hAC h.ideal hW
  exact h.chainCondition P hP (hkW.trans he.symm.cardinalLE)

/-- **Source:** Jech, Chapter 7, exact ideal/Boolean saturation correspondence, p.84.
**Statement:** Under AC, saturation of a proper ideal is equivalent to the same chain condition of its quotient.
**Proof:** Combine the representative-selection direction with the choice-free class-image direction.
**Formalization:** Both carriers and all operation graphs are the existing actual internal quotient construction. -/
theorem ideal_saturated_iff_quotient_chainCondition (hAC : AxiomOfChoice V) {I S k : V}
    (hI : IsIdealOn I S) :
    IsKappaSaturatedIdealOn I S k ↔ IsKappaChainCondition hI.quotientAlgebra k :=
  ⟨fun h => h.quotient hAC, hI.saturated_of_quotient⟩

/-- **Source:** Jech, Chapter 7, quotient c.c.c. and ideal-positive families, p.84.
**Statement:** Direct countability of quotient antichains implies countability of ideal antichains.
**Proof:** Compose the class-image bijection with the countable quotient family's injection into omega.
**Formalization:** Uses no internal Choice. -/
theorem IsIdealOn.countableChainCondition_of_quotient {I S : V} (hI : IsIdealOn I S)
    (h : HasCountableBooleanChainCondition hI.quotientAlgebra) :
    HasCountableIdealChainCondition I S := by
  refine ⟨hI, ?_⟩
  intro W hW
  have hh := hW.quotient hI
  exact atMostCountable_iff_cardinalLE_omega.mpr (hh.2.cardinalLE.trans (h _ hh.1).cardinalLE)

/-- **Source:** Jech, Chapter 7, ideal c.c.c. and Boolean quotient antichains, p.84.
**Statement:** Under AC, countability of ideal antichains implies countability of quotient antichains.
**Proof:** Lift the quotient family to an equinumerous family of representatives and transfer its countable injection.
**Formalization:** Preserves the direct countability formulation rather than assuming arbitrary families are comparable with aleph one.
**Axiom note:** AC is used to select class representatives. -/
theorem HasCountableIdealChainCondition.quotient {I S : V} (h : HasCountableIdealChainCondition I S)
    (hAC : AxiomOfChoice V) : HasCountableBooleanChainCondition h.ideal.quotientAlgebra := by
  intro W hW
  obtain ⟨P, hP, he, _⟩ := booleanAntichain_ideal_representatives hAC h.ideal hW
  exact atMostCountable_iff_cardinalLE_omega.mpr (he.symm.cardinalLE.trans (h.countable P hP).cardinalLE)

/-- **Source:** Jech, Chapter 7, c.c.c. correspondence for ideal quotients, p.84.
**Statement:** Under AC, the countable ideal chain condition is equivalent to c.c.c. of the quotient algebra.
**Proof:** Combine the two countability transfers.
**Formalization:** Keeps properness of the ideal explicit. -/
theorem ideal_countableChainCondition_iff_quotient (hAC : AxiomOfChoice V) {I S : V}
    (hI : IsIdealOn I S) :
    HasCountableIdealChainCondition I S ↔ HasCountableBooleanChainCondition hI.quotientAlgebra :=
  ⟨fun h => h.quotient hAC, hI.countableChainCondition_of_quotient⟩

/-- **Source:** Jech, Chapter 7, Exercise 7.33 applied to ideal quotients, pp.82,84,88.
**Statement:** Under AC, a kappa-complete and kappa-saturated ideal has a complete Boolean quotient.
**Proof:** The existing quotient theorem supplies kappa-completeness, the representative bridge supplies the chain condition, and Exercise 7.33 gives full completeness.
**Formalization:** Concerns all actual internal families of quotient classes, not only families with supplied representatives.
**Axiom note:** AC is explicit in representative selection and maximal-antichain construction. -/
theorem IsKappaCompleteIdealOn.saturated_quotient_complete {I S k : V}
    (hc : IsKappaCompleteIdealOn I S k) (hk : IsOrdinal k) (hAC : AxiomOfChoice V)
    (hs : IsKappaSaturatedIdealOn I S k) :
    IsCompleteBooleanAlgebra hc.toIsIdealOn.quotientAlgebra :=
  exercise_7_33 hAC (hc.quotient_complete hk hAC) (hs.quotient hAC)

/-- **Source:** Jech, Chapter 7, literal partition convention for a complete ideal quotient, p.84.
**Statement:** Under AC, saturation of an ideal with complete quotient is equivalent to the absence of a quotient partition of the given nonempty size.
**Proof:** Combine the exact representative correspondence with the proved antichain-to-partition construction.
**Formalization:** The completeness premise is retained at precisely the bridge from antichains to maximal partitions. -/
theorem ideal_saturated_iff_no_quotient_partition (hAC : AxiomOfChoice V) {I S k : V}
    (hI : IsIdealOn I S) (hk : k ≠ empty) (hc : IsCompleteBooleanAlgebra hI.quotientAlgebra) :
    IsKappaSaturatedIdealOn I S k ↔ HasNoBooleanPartitionOfSize hI.quotientAlgebra k :=
  (ideal_saturated_iff_quotient_chainCondition hAC hI).trans (kappaChainCondition_iff_no_partition hk hc)

end Jech.Chapter07
