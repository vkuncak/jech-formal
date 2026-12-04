import Jech.Chapter10.CardinalMeasures
import Jech.Chapter08.NormalFilterExercises

/-!
# Normal measures and stationary large sets

## Normality adds a diagonal closure law

A **normal measure** on $\kappa$ is a nonprincipal
$\kappa$-complete ultrafilter that is also normal in the
sense of Chapter 8. Given an actual sequence of large sets
$\langle X_\xi:\xi<\kappa\rangle$, the moving intersection

$$\mathop{\triangle}_{\xi<\kappa}X_\xi
=\{\alpha<\kappa:\alpha\in X_\xi\text{ for every }\xi<\alpha\}$$

is large. Ordinary completeness only handles fewer than
$\kappa$ simultaneous conditions. Normality permits a full
$\kappa$-sequence because each point is tested only against
its earlier coordinates.

For an ultrafilter, the ideal-positive sets for its dual ideal
are exactly its large sets. Exercise 8.8 therefore has a precise
measure form: normality is equivalent to every regressive
function on a large set being constant on a large subset.
We use the actual fibre of the constant value as that subset.
The definition of regressiveness retains the exceptional value
at zero, exactly as in Chapter 8.

## Lemma 10.19

**Statement.** Every member of a normal measure on an uncountable
cardinal $\kappa$ is stationary in $\kappa$.

A cardinal measure contains every strict final segment: the
discarded initial successor segment has size below $\kappa$.
Normality and Lemma 8.11 then put every closed unbounded subset
of $\kappa$ into the measure. A large set meets each such club,
since their intersection is a nonempty filter member. This is
exactly stationarity.

<details class="proof" markdown="1">
<summary>Proof of the pressing-down equivalence and Lemma 10.19</summary>

For a carrier subset $S$, membership in the dual ideal means
that its complement is large. The ultrafilter decision law says
that failure of this membership is exactly largeness of $S$.
Apply the proved positive-fibre theorem for the dual normal
ideal. In the converse direction, the large-fibre assumption
gives positive pressing down for the dual ideal, which is normal
by the proved converse of Exercise 8.8. Double complement
duality recovers the original normal filter.

An infinite cardinal is a limit ordinal, so $\alpha+1<\kappa$
for every $\alpha<\kappa$. Initiality makes that successor
segment small. Its complement, the strict final segment, is
large. Apply the earlier theorem that a normal filter containing
all final segments contains every club. Intersect a given large
set with each club and use filter properness to obtain an
actual point in their intersection.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07 Jech.Chapter08

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, normal measures preceding Lemma 10.19, p.134.
**Definition:** A normal measure is a cardinal measure whose underlying filter is normal.
**Rationale:** Combines nonprincipality and small-intersection completeness with the additional diagonal closure law.
**Formalization:** Both fields refer to the same actual internal family; cardinalhood and uncountability are stated separately in the source-facing consequences. -/
structure IsNormalMeasure (U k : V) : Prop extends IsCardinalMeasure U k where
  /-- The underlying filter is closed under actual carrier-indexed diagonal intersections. -/
  normal : IsNormalFilterOn U k

/-- **Source:** Jech, Chapter 10, the measure form of Exercise 8.8 recalled on p.134.
**Statement:** For an ultrafilter, positivity for the dual ideal is exactly membership in the ultrafilter.
**Proof:** Dual membership means largeness of the complement; the ultrafilter decides between each subset and its complement.
**Formalization:** Retains the carrier bound in the ideal-positive predicate. -/
theorem idealPositive_dual_iff_large {U k S : V} (hU : IsUltrafilterOn U k) :
    IsIdealPositive (dualFamily k U) k S ↔ S ∈ˢ U := by
  constructor
  · intro h
    rcases hU.decides h.1 with hs | hc
    · exact hs
    · exact (h.2 (mem_dualFamily.mpr ⟨h.1, hc⟩)).elim
  · intro h
    exact ⟨hU.mem_subset h, fun hd => hU.complement_not_mem h (mem_dualFamily.mp hd).2⟩

/-- **Source:** Jech, Chapter 10, the regressive characterization of normality, p.134.
**Statement:** Every regressive graph on a member of a normal measure has a large constant fibre.
**Proof:** Pass to the dual normal ideal, apply its positive-fibre theorem, and identify positive sets with large sets.
**Formalization:** The fibre is the existing actual separated subset; the exceptional zero boundary is retained. -/
theorem IsNormalMeasure.regressive_fibre {U k S f : V} (hU : IsNormalMeasure U k)
    (hk : IsOrdinal k) (hS : S ∈ˢ U) (hf : IsRegressiveOn f S) :
    ∃ g, stationaryFiber f S g ∈ˢ U := by
  obtain ⟨g, hg⟩ := hU.normal.dual.positive_fibre hk
    ((idealPositive_dual_iff_large hU.toIsUltrafilterOn).mpr hS) hf
  exact ⟨g, (idealPositive_dual_iff_large hU.toIsUltrafilterOn).mp hg⟩

/-- **Source:** Jech, Chapter 10, converse regressive characterization used in Theorem 10.20, pp.134–135.
**Statement:** A cardinal measure on an ordinal is normal if every regressive graph on a large set has a large constant fibre.
**Proof:** The fibre property gives positive pressing down for the dual ideal; its normality and double duality give normality of the original filter.
**Formalization:** Reuses the proved exact Exercise 8.8 converse and actual complement families, without assuming a diagonal law. -/
theorem normalMeasure_of_regressive_fibres {U k : V} (hU : IsCardinalMeasure U k)
    (hk : IsOrdinal k)
    (hpress : ∀ S, S ∈ˢ U → ∀ f, IsRegressiveOn f S →
      ∃ g, stationaryFiber f S g ∈ˢ U) : IsNormalMeasure U k := by
  have hI := hU.toIsFilterOn.dual
  have hp : HasPositivePressingDown (dualFamily k U) k := by
    intro S hS f hf
    obtain ⟨g, hg⟩ := hpress S ((idealPositive_dual_iff_large hU.toIsUltrafilterOn).mp hS) f hf
    exact ⟨stationaryFiber f S g, sep_subset,
      (idealPositive_dual_iff_large hU.toIsUltrafilterOn).mpr hg, g,
      fun a ha => (mem_stationaryFiber.mp ha).2⟩
  have hn := (normalIdeal_of_pressingDown hI hk hp).normal_dual
  rw [dualFamily_involutive hU.subset_power] at hn
  exact ⟨hU, hn⟩

/-- **Source:** Jech, Chapter 10, normal-measure characterization preceding Lemma 10.19, p.134.
**Statement:** A cardinal measure is normal exactly when every regressive graph on a large set has a large constant fibre.
**Proof:** Combine the two proved implications through the dual ideal.
**Formalization:** Gives the exact measure formulation while retaining the existing definition by diagonal closure. -/
theorem normalMeasure_iff_regressive_fibres {U k : V} (hU : IsCardinalMeasure U k)
    (hk : IsOrdinal k) : IsNormalMeasure U k ↔
      ∀ S, S ∈ˢ U → ∀ f, IsRegressiveOn f S → ∃ g, stationaryFiber f S g ∈ˢ U :=
  ⟨fun hn _ hS _ hf => hn.regressive_fibre hk hS hf, normalMeasure_of_regressive_fibres hU hk⟩

/-- **Source:** Jech, Chapter 10, final segments in the proof of Lemma 10.19, p.134.
**Statement:** A cardinal measure on an infinite cardinal contains every strict final segment.
**Proof:** The complementary initial successor segment is a smaller ordinal and is therefore excluded by the cardinal measure.
**Formalization:** Uses the exact earlier equality between final segments and relative complements. -/
theorem IsCardinalMeasure.finalSegment_mem {U k a : V} (hU : IsCardinalMeasure U k)
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) (ha : a ∈ˢ k) : finalSegment k a ∈ˢ U := by
  have hlim := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.ordinal).mpr hω)
  have hs := hlim.succ_mem ha
  have hsmall : CardinalLT (vsucc a) k := cardinalLT_iff.mpr
    ⟨cardinalLE_of_subset (hk.ordinal.subset_of_mem hs), hk.not_cardinalLE_smaller hs⟩
  rw [finalSegment_eq_complement_successor hk.ordinal ha]
  exact (mem_dualFamily.mp (hU.small_mem_dual (hk.ordinal.subset_of_mem hs) hsmall)).2

/-- **Source:** Jech, Chapter 10, application of Lemma 8.11 in Lemma 10.19, p.134.
**Statement:** Every club in an infinite cardinal belongs to a normal measure on that cardinal.
**Proof:** Normality together with the proved final-segment membership satisfies the exact earlier club-containment theorem.
**Formalization:** No club is added as an axiom or generator of the supplied measure. -/
theorem IsNormalMeasure.contains_club {U k C : V} (hU : IsNormalMeasure U k)
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) (hC : IsClub k C) : C ∈ˢ U := by
  have hlim := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.ordinal).mpr hω)
  exact hU.normal.contains_club hlim hU.carrier_ne_empty
    (fun a ha => hU.toIsCardinalMeasure.finalSegment_mem hk hω ha) hC

/-- **Source:** Jech, Chapter 10, Lemma 10.19, p.134.
**Statement:** Every member of a normal measure on an uncountable cardinal is stationary.
**Proof:** Every club is large, so its intersection with the given member is a nonempty filter member.
**Formalization:** Produces an actual meeting point for every club, exactly as required by the stationarity predicate.
**Axiom note:** No additional Choice is required. -/
theorem lemma_10_19 {U k S : V} (hk : IsCardinal k) (hω : (omega : V) ∈ˢ k)
    (hU : IsNormalMeasure U k) (hS : S ∈ˢ U) : IsStationary k S := by
  refine ⟨hU.mem_subset hS, ?_⟩
  intro C hC
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr
    (hU.member_ne_empty (hU.inter_mem hS (hU.contains_club hk (hk.ordinal.subset_of_mem hω) hC)))
  exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩

end Jech.Chapter10
