import Jech.Chapter10.KappaAdditiveMeasures

/-!
# Real-valued measurable cardinals

## Definition 10.8

An uncountable cardinal $\kappa$ is **real-valued measurable**
when it carries a nontrivial $\kappa$-additive measure. The
measure is defined on every subset of $\kappa$, has total mass
one, and assigns zero to every singleton. Its values are ordinary
nonnegative reals, as already proved from the probability bound.
The phrase “real-valued” permits intermediate values between zero
and one; a two-valued measure is a special possibility.

This is an existence property of a cardinal, not an assumption
that such a cardinal exists. Corollary 10.7 shows that if a least
measure-carrying cardinal exists, it is real-valued measurable
under the Countable Choice used in that corollary.

## Small sets are null, and positive sets have full size

If $A$ has cardinality less than $\kappa$, it is the union of
fewer than $\kappa$ null singletons. Completeness of the null
ideal therefore makes $A$ null. In particular, a positive subset
of $\kappa$ cannot be smaller than $\kappa$. Inclusion gives
the opposite cardinal bound, so every positive subset has exactly
the full carrier cardinality.

## Regularity

A real-valued measurable cardinal is regular. At a singular
cardinal, the earlier ideal theorem makes every
$\kappa$-complete ideal principal, by covering the carrier with
fewer than $\kappa$ small pieces. The null ideal cannot be
principal: its null singletons cover the whole carrier, while
the whole carrier has mass one. This contradiction rules out
singularity. The Ulam-matrix argument will also rule out successor
cardinals and yield the weak inaccessibility conclusion.

<details class="proof" markdown="1">
<summary>Proof of the least-carrier, small-set and regularity consequences</summary>

For the least carrier, take any of its witnessing measures, use
the already proved uncountability, and apply Corollary 10.7.
For small subsets, the null ideal has union equal to the carrier
because it contains every singleton. Its general small-subset
closure theorem therefore applies directly. A positive subset
cannot satisfy that smallness condition; with its inclusion
injection into the cardinal, failure of equinumerosity would
give precisely the forbidden strict cardinal comparison.

For regularity, use the regular-or-singular dichotomy for infinite
cardinals. In the singular case, apply Exercise 7.13 to the
$\kappa$-complete null ideal. Its resulting principality
contradicts the previously proved nonprincipality of a nontrivial
measure's null ideal. These latter consequences require no
additional Choice once the stated measure exists.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, Definition 10.8, p.130.
**Definition:** An uncountable cardinal is real-valued measurable when an actual nontrivial kappa-additive measure exists on it.
**Rationale:** The least measure carrier has exactly this stronger additivity property.
**Formalization:** The measure witness is an internal graph with full power-set domain; no large-cardinal existence is postulated. -/
def IsRealValuedMeasurableCardinal (k : V) : Prop :=
  IsCardinal k ∧ (omega : V) ∈ˢ k ∧ ∃ m, IsKappaAdditiveMeasure m k k

/-- **Source:** Jech, Chapter 10, Corollary 10.7 and Definition 10.8, p.130.
**Statement:** Under Countable Choice, the least cardinal supporting a nontrivial measure is real-valued measurable.
**Proof:** It is uncountable and each witnessing measure becomes kappa-additive by Corollary 10.7.
**Formalization:** This is a conditional consequence of leastness, not an existence theorem for such a cardinal. -/
theorem IsLeastNontrivialMeasureCardinal.realValued_measurable (hCC : CountableChoice V)
    {k : V} (hk : IsLeastNontrivialMeasureCardinal k) : IsRealValuedMeasurableCardinal k := by
  obtain ⟨m, hm⟩ := hk.2.1
  exact ⟨hk.1, hk.uncountable, m, corollary_10_7 hCC hk hm⟩

/-- **Source:** Jech, Chapter 10, small null sets for kappa-additive measures, pp.129–132.
**Statement:** Every carrier subset of size less than the cardinal additivity bound has measure zero.
**Proof:** It lies in the union of the null ideal, so that complete ideal's small-subset theorem puts it in the ideal.
**Formalization:** Reuses the actual singleton-family argument already proved for complete ideals.
**Axiom note:** No additional Choice is needed. -/
theorem IsKappaAdditiveMeasure.small_null {m S k A : V}
    (hm : IsKappaAdditiveMeasure m S k) (hk : IsCardinal k)
    (hA : A ⊆ˢ S) (hsmall : CardinalLT A k) : value m A = (realZero : V) := by
  have hI := hm.nullIdeal_kappaComplete hk
  have hcover : A ⊆ˢ sUnion (measureNullIdeal m S) := by
    rw [hm.toIsNontrivialMeasure.nullIdeal_union]
    exact hA
  exact (mem_measureNullIdeal.mp (hI.small_subset_union_mem hcover hsmall)).2

/-- **Source:** Jech, Chapter 10, positive-set size for complete measures, pp.129–132.
**Statement:** Every positive subset of a cardinal carrying a nontrivial kappa-additive measure has exactly the carrier's cardinality.
**Proof:** Inclusion gives a cardinal upper bound; strict smallness would force measure zero.
**Formalization:** The conclusion is internal equinumerosity, hence existence of an actual bijection.
**Axiom note:** No additional Choice is required. -/
theorem IsKappaAdditiveMeasure.positive_equinumerous {m k A : V}
    (hm : IsKappaAdditiveMeasure m k k) (hk : IsCardinal k)
    (hA : A ⊆ˢ k) (hp : RealLT realZero (value m A)) : EquinumerousSets A k := by
  apply Classical.byContradiction
  intro hn
  exact hp.2 (hm.small_null hk hA ⟨cardinalLE_of_subset hA, hn⟩).symm

/-- **Source:** Jech, Chapter 10, regularity of real-valued measurable cardinals in Corollary 10.15, p.132.
**Statement:** Every real-valued measurable cardinal is regular.
**Proof:** A complete ideal on a singular cardinal is principal, contradicting the measure-null ideal's nonprincipality.
**Formalization:** Reuses the proved internal singular cofinal-cover theorem through Exercise 7.13.
**Axiom note:** No additional Choice is needed once the measure witness is given. -/
theorem IsRealValuedMeasurableCardinal.regular {k : V}
    (hk : IsRealValuedMeasurableCardinal k) : IsRegularCardinal k := by
  obtain ⟨m, hm⟩ := hk.2.2
  rcases infinite_cardinal_regular_or_singular hk.1 (hk.1.ordinal.subset_of_mem hk.2.1) with hr | hs
  · exact hr
  · exact False.elim (hm.toIsNontrivialMeasure.nullIdeal_nonprincipal
      (exercise_7_13 hs (hm.nullIdeal_kappaComplete hk.1)))

end Jech.Chapter10
