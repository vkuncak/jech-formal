import Jech.Chapter10.RealValuedMeasurable
import Jech.Chapter10.TwoValuedMeasures
import Jech.Chapter10.CardinalMeasures

/-!
# Two-valued additivity and ultrafilter completeness

## Exercise 10.4 — The measure and ultrafilter forms agree

**Statement.** Let $\mu$ be a two-valued measure on $S$, and let
$U=\{A\subseteq S:\mu(A)=1\}$. Show that $\mu$ is
$\kappa$-additive if and only if $U$ is $\kappa$-complete.

This exercise connects the two descriptions of measurability.
The null ideal and the full-measure filter are exact duals, and
duality preserves completeness at any cardinal bound. The only
remaining issue is the relation between null completeness and
additivity. For general measures we counted positive members by
using Countable Choice. A two-valued measure admits a sharper
argument: a disjoint family has at most one positive member.

The positive-support argument therefore has a stronger conclusion
in this setting. Its finite form lets the equivalence avoid any
additional Choice assumption. This distinction explains precisely
which part of the general measure argument becomes simpler when
only the values zero and one are available.

It follows that every measurable cardinal is real-valued
measurable. Its cardinal measure gives the actual zero-one
indicator graph already constructed. The graph is a nontrivial
countably additive measure, and the exercise upgrades it to
$\kappa$-additivity using completeness of the original
ultrafilter. This is a conditional implication between the two
large-cardinal properties, with an explicit constructed witness.

<details class="proof" markdown="1">
<summary>Solution to Exercise 10.4 and the two-valued consequence</summary>

First identify the full-measure family with the dual of the null
ideal. Taking the dual twice recovers the null ideal, and the
proved ideal/filter duality transfers $\kappa$-completeness in
both directions.

For a disjoint family, each nonzero measure value is one. If
the positive support is nonempty, fix one of its members.
Every other positive member must equal it, since otherwise their
empty intersection would belong to the full-measure filter.
Thus the support is contained in a singleton and is finite.
The empty-support case is finite as well. Apply the previously
proved positive/null decomposition using this finite support;
then convert the family sum to the indexed sum. This proves
$\kappa$-additivity from null completeness without Countable
Choice. The converse is the general null-completeness consequence
of indexed additivity. Duality now yields the stated equivalence.

Finally, for a measurable cardinal, use its actual ultrafilter
indicator measure. Its full-measure family is exactly the given
ultrafilter. Apply the equivalence and retain the same measure
graph as the witness to real-valued measurability.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, duality used in Exercise 10.4, p.137.
**Statement:** The full-measure filter is kappa-complete exactly when the null ideal is kappa-complete.
**Proof:** Use the exact dual-family identity and the involutive completeness-preserving duality.
**Formalization:** This identity holds for every nontrivial probability measure, independently of two-valuedness or cardinalhood of the bound. -/
theorem IsNontrivialMeasure.fullMeasure_kappaComplete_iff {m S k : V}
    (hm : IsNontrivialMeasure m S) :
    IsKappaCompleteFilterOn (fullMeasureFamily m S) S k ↔
      IsKappaCompleteIdealOn (measureNullIdeal m S) S k := by
  rw [fullMeasureFamily_eq_dual hm.probability]
  constructor
  · intro h
    have hd := h.dual
    rwa [dualFamily_involutive hm.nullIdeal.subset_power] at hd
  · exact IsKappaCompleteIdealOn.dual

/-- **Source:** Jech, Chapter 10, the disjoint-positive-family argument specialized to Exercise 10.4, pp.128,137.
**Statement:** A disjoint family in a two-valued probability space has a finite positive support, indeed one contained in a singleton if nonempty.
**Proof:** Two distinct positive members would be disjoint members of the full-measure filter, contradicting properness.
**Formalization:** Proves finiteness of the actual internal support without a countable selection principle. -/
theorem IsTwoValuedMeasure.disjoint_positive_finite {m S W : V}
    (hm : IsTwoValuedMeasure m S) (hW : W ⊆ˢ power S) (hd : PairwiseDisjoint W) :
    FiniteSet (nonzeroIndices m W) := by
  classical
  let P := nonzeroIndices m W
  change FiniteSet P
  have hfull : ∀ A, A ∈ˢ P → A ∈ˢ fullMeasureFamily m S := by
    intro A hA
    obtain ⟨hAW, hpos⟩ := mem_nonzeroIndices.mp hA
    have hAS := mem_power.mp (hW A hAW)
    refine mem_fullMeasureFamily.mpr ⟨hAS, ?_⟩
    rcases hm.zero_or_one A hAS with hz | ho
    · exact (hpos hz).elim
    · exact ho
  by_cases he : P = empty
  · exact he.symm ▸ empty_finiteSet
  obtain ⟨A, hA⟩ := nonempty_iff_ne_empty.mpr he
  apply finiteSet_subset (finiteSet_singleton A)
  intro B hB
  apply mem_sing.mpr
  apply Classical.byContradiction
  intro hne
  have hempty : inter B A = empty := by
    apply eq_empty
    intro x hx
    exact hd B A (mem_nonzeroIndices.mp hB).1 (mem_nonzeroIndices.mp hA).1 hne x
      (mem_inter.mp hx).1 (mem_inter.mp hx).2
  have hinter := hm.fullMeasure_ultrafilter.inter_mem (hfull B hB) (hfull A hA)
  rw [hempty] at hinter
  exact hm.fullMeasure_ultrafilter.empty_not_mem hinter

/-- **Source:** Jech, Chapter 10, the reverse implication in Exercise 10.4, p.137.
**Statement:** A two-valued measure with complete null ideal is kappa-additive for a cardinal bound, without Countable Choice.
**Proof:** Its disjoint positive support is finite; apply the countable-support family decomposition and the indexed-to-range bridge.
**Formalization:** Avoids importing an unnecessary Choice premise from the more general positive-family theorem. -/
theorem IsTwoValuedMeasure.kappaAdditive_of_nullIdeal {m S k : V}
    (hm : IsTwoValuedMeasure m S) (hk : IsCardinal k)
    (hI : IsKappaCompleteIdealOn (measureNullIdeal m S) S k) :
    IsKappaAdditiveMeasure m S k := by
  refine ⟨hm.toIsNontrivialMeasure, ?_⟩
  intro a ha F hF hd
  have hasmall : CardinalLT a k := cardinalLT_iff.mpr
    ⟨cardinalLE_of_subset (hk.ordinal.subset_of_mem ha), hk.not_cardinalLE_smaller ha⟩
  have hrsmall : CardinalLT (ran F) k := by
    rw [← image_values_eq_range hF]
    exact cardinalSmall_image hk hasmall (value F)
  have hfamily := nullIdeal_complete_family_add_of_countable_support hm.toIsNontrivialMeasure
    hI hF.2.2 hrsmall (hd.range_pairwise hF)
    (Or.inl (hm.disjoint_positive_finite hF.2.2 (hd.range_pairwise hF)))
  exact hfamily.trans (measureFamilyValues_sum_range hm.toIsMeasureOn hF hd).symm

/-- **Source:** Jech, Chapter 10, Exercise 10.4, p.137.
**Statement:** A two-valued measure is kappa-additive exactly when its measure-one ultrafilter is kappa-complete.
**Proof:** Translate ultrafilter completeness to null-ideal completeness by exact duality; the positive support is finite, so the reverse additivity proof needs no Choice.
**Formalization:** Uses the actual full-measure family and the exact arbitrary indexed sum of (10.10)–(10.11).
**Axiom note:** No additional Choice is assumed in either direction. -/
theorem exercise_10_4 {m S k : V} (hm : IsTwoValuedMeasure m S) (hk : IsCardinal k) :
    IsKappaAdditiveMeasure m S k ↔ IsKappaCompleteFilterOn (fullMeasureFamily m S) S k :=
  ⟨fun h => hm.toIsNontrivialMeasure.fullMeasure_kappaComplete_iff.mpr (h.nullIdeal_kappaComplete hk),
    fun h => hm.kappaAdditive_of_nullIdeal hk (hm.toIsNontrivialMeasure.fullMeasure_kappaComplete_iff.mp h)⟩

/-- **Source:** Jech, Chapter 10, Definitions 10.3 and 10.8 and Exercise 10.4, pp.127,130,137.
**Statement:** Every measurable cardinal is real-valued measurable.
**Proof:** Its actual ultrafilter indicator measure is nontrivial and two-valued; its full-measure family is the given complete ultrafilter, so Exercise 10.4 gives kappa-additivity.
**Formalization:** Supplies the constructed indicator graph as the real-valued measure witness.
**Axiom note:** No additional Choice is required. -/
theorem IsMeasurableCardinal.realValued_measurable {k : V} (hk : IsMeasurableCardinal k) :
    IsRealValuedMeasurableCardinal k := by
  obtain ⟨U, hU⟩ := hk.2.2
  have hm := ultrafilterMeasure_twoValued hU.toIsUltrafilterOn
    (hU.countablyComplete hk.1 hk.2.1) hU.nonprincipal
  refine ⟨hk.1, hk.2.1, ultrafilterMeasure U k, (exercise_10_4 hm hk.1).mpr ?_⟩
  rw [fullMeasureFamily_ultrafilterMeasure hU.toIsUltrafilterOn]
  exact hU.toIsKappaCompleteFilterOn

end Jech.Chapter10
