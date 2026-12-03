import Jech.Chapter10.InvariantNullSets
import Jech.Chapter10.VitaliCoverBounds
import Jech.Chapter07.NullIdeals

/-!
# No invariant measure on every subset of the interval

## Completing the opening argument of Chapter 10

Under the Axiom of Choice, the unit interval has a maximal
rationally separated subset $M$. Suppose a countably additive
probability measure were defined on every subset of $[0,1]$
and satisfied translation invariance whenever the translated
set stayed in $[0,1]$. The preceding theorem would make every
rationally separated unit subset null.

For each rational $q\in[-1,1]$, take the clipped translate

$$C_q=(M+q)\cap[0,1].$$

Every $C_q$ is a unit subset and remains rationally separated.
It therefore has measure zero. These sets form an at most
countable family, and maximality of $M$ makes their union
exactly $[0,1]$. Countable null-union closure would give the
unit interval measure zero, contradicting its mass one.

This proves the claim after (10.2) for the exact unit-interval
domain. The sets outside the interval in the usual Vitali picture
have been clipped before any measure value is used. The argument
does not assume that a hypothetical total measure agrees with
Lebesgue measure. It excludes every total probability having the
stated translation property. The unrestricted Measure Problem
remains meaningful because its measure need not be invariant.

The role of Choice is also separated. A supplied maximal
representative set suffices for the contradiction with no further
Choice. AC is used in the existence corollary only to supply that
actual set through the earlier Zorn construction.

<details class="proof" markdown="1">
<summary>Proof of the translation-invariance obstruction</summary>

Form the actual image of the bounded rational parameter set under
$q\mapsto(M+q)\cap[0,1]$. It is at most countable. Its union
stays inside the interval by construction. Conversely, every
$x\in[0,1]$ is rationally related to a representative
$y\in M$. The difference $q=x-y$ lies in $[-1,1]$,
so $x$ belongs to the corresponding clipped translate.

Rational separation is inherited by translation and intersection.
The previous local nullness theorem therefore applies to every
family member. The total measure is an outer measure on the same
carrier, so its proved countable null-union theorem makes the
whole interval null. The equality $0=1$ contradicts the real
order. Finally, use AC to obtain a maximal representative set
and apply this conditional contradiction.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, the obstruction after (10.2), p.125, using Exercise 10.1, p.137.
**Definition:** The clipped Vitali family consists of the bounded rational translates intersected with the unit interval.
**Rationale:** Its members remain in the domain of a hypothetical total unit-interval measure.
**Formalization:** An actual Replacement image of the existing bounded rational shift carrier. -/
noncomputable def clippedVitaliFamily (M : V) : V :=
  image (fun q => inter (realTranslate q M) unitInterval) rationalShiftParameters

/-- **Source:** Jech, Chapter 10, the countable cover in the obstruction after (10.2), p.125.
**Statement:** The clipped Vitali family is at most countable.
**Proof:** It is an image of the at most countable bounded rational shift set.
**Formalization:** Repeated or empty clipped translates cause no problem. -/
theorem clippedVitaliFamily_countable (M : V) : AtMostCountable (clippedVitaliFamily M) :=
  atMostCountable_image rationalShiftParameters_countable
    (fun q => inter (realTranslate q M) unitInterval)

/-- **Source:** Jech, Chapter 10, the cover used after (10.2), pp.125,137.
**Statement:** The clipped translates of a maximal representative set have union exactly the unit interval.
**Proof:** Clipping gives one inclusion; the already proved rational-translate cover gives the other.
**Formalization:** Equality is of the actual constructed set union and unit carrier. -/
theorem clippedVitaliFamily_union {M : V} (hM : IsVitaliRepresentative M) :
    sUnion (clippedVitaliFamily M) = (unitInterval : V) := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    obtain ⟨q, _, rfl⟩ := mem_image.mp hA
    exact (mem_inter.mp hxA).2
  · intro hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp (vitaliTranslateFamily_covers hM x hx)
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hA
    exact mem_sUnion.mpr ⟨inter (realTranslate q M) unitInterval,
      mem_image.mpr ⟨q, hq, rfl⟩, mem_inter.mpr ⟨hxA, hx⟩⟩

/-- **Source:** Jech, Chapter 10, the no-invariant-total-measure assertion after (10.2), p.125.
**Statement:** A maximal Vitali representative set contradicts every translation-invariant total probability on the unit interval.
**Proof:** Its clipped rational translates are countably many rationally separated unit subsets, hence null, but their union is the whole interval of measure one.
**Formalization:** Uses the actual clipped family, proved coverage, and local-domain translation nullness theorem.
**Axiom note:** No additional Choice is used once the representative set is supplied. -/
theorem vitali_no_invariant_probability {M m : V} (hM : IsVitaliRepresentative M)
    (hm : IsProbabilityMeasureOn m (power (unitInterval : V)) unitInterval)
    (hinv : IsTranslationInvariantOnUnit m) : False := by
  have hfamily : clippedVitaliFamily M ⊆ˢ power unitInterval := by
    intro A hA
    obtain ⟨q, _, rfl⟩ := mem_image.mp hA
    exact mem_power.mpr (inter_subset_right _ _)
  have hnull : ∀ A, A ∈ˢ clippedVitaliFamily M → value m A = realZero := by
    intro A hA
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hA
    have hqR := rationalRealImage_dense.1 q (mem_rationalShiftParameters.mp hq).1
    have ht := hM.2.1.translate (Subset.trans hM.1 unitInterval_subset) hqR
    exact invariant_separated_null hm hinv (inter_subset_right _ _)
      (ht.subset (inter_subset_left _ _))
  have hz := outerMeasure_countable_union_null (total_measure_isOuterMeasure hm.1)
    hfamily (clippedVitaliFamily_countable M) hnull
  rw [clippedVitaliFamily_union hM, hm.2] at hz
  exact (realZero_lt_one (V := V)).2 hz.symm

/-- **Source:** Jech, Chapter 10, the no-invariant-total-measure assertion after (10.2), p.125.
**Statement:** Under AC no total probability measure on the unit interval is translation invariant on that interval.
**Proof:** Construct a maximal rationally separated subset by Zorn and apply the proved conditional Vitali contradiction.
**Formalization:** Covers every actual total probability graph, without assuming agreement with Lebesgue measure or inserting null-singleton assumptions.
**Axiom note:** AC is explicit for existence of the representative set. -/
theorem no_translationInvariant_unit_probability (hAC : AxiomOfChoice V) {m : V}
    (hm : IsProbabilityMeasureOn m (power (unitInterval : V)) unitInterval) :
    ¬ IsTranslationInvariantOnUnit m := by
  intro hinv
  obtain ⟨M, hM⟩ := exists_vitaliRepresentative hAC
  exact vitali_no_invariant_probability hM hm hinv

/-- **Source:** Jech, Chapter 10, (10.1) and the obstruction following (10.2), p.125.
**Statement:** Under AC a nontrivial measure on the unit interval cannot satisfy translation invariance.
**Proof:** Its probability interface is already sufficient for the preceding impossibility theorem.
**Formalization:** Gives the exact Chapter 10 measure predicate as an immediate specialization.
**Axiom note:** AC is explicit. -/
theorem no_translationInvariant_unit_measure (hAC : AxiomOfChoice V) {m : V}
    (hm : IsNontrivialMeasure m (unitInterval : V)) :
    ¬ IsTranslationInvariantOnUnit m :=
  no_translationInvariant_unit_probability hAC hm.probability

end Jech.Chapter10
