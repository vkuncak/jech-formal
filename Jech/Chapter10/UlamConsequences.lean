import Jech.Chapter10.UlamSaturation
import Jech.Chapter10.RealValuedMeasurable
import Jech.Chapter10.MeasureSaturation

/-!
# The first uncountable cardinal and weak inaccessibility

## Lemma 10.13

**Statement.** The first uncountable cardinal $\omega_1$ admits
no nontrivial countably additive measure. More generally, it admits
no countably complete sigma-saturated ideal containing all
singletons.

This is the first uncountable obstruction, beyond the elementary
fact that countable carriers cannot support a nontrivial measure.
The Ulam matrix uses only countably many columns in this case.
Countable completeness is exactly the amount of closure required
to make an all-null row null. The countable complement is also null.

The formal statement uses the actual cardinal successor of
$\omega$ as $\omega_1$. The earlier cardinal theory identifies
this ordinal with $\aleph_1$. The cardinality comparison needed
to pass between countable families and families smaller than
$\omega_1$ is already proved, with its explicit Choice premise.

## Corollary 10.15

**Statement.** Every real-valued measurable cardinal is weakly
inaccessible: it is uncountable, regular, and a limit cardinal.

Uncountability is part of real-valued measurability, and regularity
was proved using completeness of the null ideal. The new matrix
argument excludes every successor cardinal. The successor-or-limit
dichotomy for infinite cardinals then forces the remaining
limit-cardinal alternative.

Weak inaccessibility leaves a distinction from the strong-limit
conclusion for two-valued measurable cardinals. The present proof
does not assert that a real-valued measurable cardinal is a strong
limit, and it does not assert the existence of either kind of
large cardinal. It extracts necessary cardinal properties from an
actual measure witness satisfying the stated hypotheses.

<details class="proof" markdown="1">
<summary>Proof of Lemma 10.13 and Corollary 10.15</summary>

Given a countably complete saturated ideal on $\omega_1$,
convert its closure condition into $\omega_1$-completeness by
the established equivalence between at most countability and
cardinality below $\omega_1$. Lemma 10.14 with predecessor
$\omega$ gives a contradiction. A nontrivial measure would
supply exactly such an ideal through its null sets.

For a real-valued measurable cardinal, use the actual witnessing
$\kappa$-additive measure. Its null ideal is $\kappa$-complete.
It is sigma-saturated by the finite positive-threshold estimates
and Countable Choice, which follows here from the explicit AC
premise. If $\kappa$ had a successor aleph index, its aleph
recursion equation would express it as the cardinal successor of
the preceding aleph. Lemma 10.14 would then contradict the null
ideal. The limit alternative, together with the previously proved
regularity and uncountability, is weak inaccessibility.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, the general ideal form of Lemma 10.13, p.132.
**Statement:** No countably complete sigma-saturated ideal exists on the first uncountable cardinal.
**Proof:** Convert countable completeness to successor-omega completeness and apply Lemma 10.14.
**Formalization:** Uses the actual cardinal successor of omega and its proved small-family characterization.
**Axiom note:** AC is explicit for the Ulam construction and the size conversion. -/
theorem lemma_10_13_ideal (hAC : AxiomOfChoice V) {I : V} :
    ¬ IsSigmaSaturatedSetIdealOn I (cardinalSuccessor (omega : V)) := by
  intro hI
  have hc : IsKappaCompleteIdealOn I (cardinalSuccessor (omega : V))
      (cardinalSuccessor omega) :=
    ⟨hI.toIsIdealOn, fun hH hs =>
      hI.countable_union_mem hH ((small_omegaSuccessor_iff_countable hAC).mp hs)⟩
  exact lemma_10_14 hAC omega_isCardinal hI hc

/-- **Source:** Jech, Chapter 10, Lemma 10.13, p.132.
**Statement:** The first uncountable cardinal carries no nontrivial countably additive measure.
**Proof:** Its null ideal would be a countably complete sigma-saturated ideal, contradicting the preceding theorem.
**Formalization:** The conclusion rules out actual full-power-set measure graphs. -/
theorem lemma_10_13 (hAC : AxiomOfChoice V) {m : V} :
    ¬ IsNontrivialMeasure m (cardinalSuccessor (omega : V)) := by
  intro hm
  exact lemma_10_13_ideal hAC (hm.sigmaSaturatedNullIdeal hAC.countableChoice)

/-- **Source:** Jech, Chapter 10, Corollary 10.15, p.132.
**Statement:** Every real-valued measurable cardinal is weakly inaccessible under AC.
**Proof:** Regularity is already proved; an infinite successor-cardinal case contradicts Lemma 10.14 for the actual complete saturated null ideal, leaving the limit-cardinal alternative.
**Formalization:** Supplies all three components of weak inaccessibility and does not assume a strong-limit conclusion or any large-cardinal existence.
**Axiom note:** AC is explicit for the Ulam-matrix argument and its countability consequences. -/
theorem corollary_10_15 (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRealValuedMeasurableCardinal k) : IsWeaklyInaccessible k := by
  refine ⟨hk.regular, hk.2.1, ?_⟩
  rcases infinite_cardinal_successor_or_limit hk.1 (hk.1.ordinal.subset_of_mem hk.2.1) with hs | hl
  · obtain ⟨a, ha, he⟩ := hs
    rw [aleph_succ ha] at he
    obtain ⟨m, hm⟩ := hk.2.2
    have hI := hm.toIsNontrivialMeasure.sigmaSaturatedNullIdeal hAC.countableChoice
    have hc := hm.nullIdeal_kappaComplete hk.1
    rw [he] at hI hc
    exact (lemma_10_14 hAC (aleph_cardinal ha) hI hc).elim
  · exact hl

end Jech.Chapter10
