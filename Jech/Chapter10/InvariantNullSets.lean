import Jech.Chapter10.DyadicTranslateFamilies
import Jech.Chapter10.MeasurableFamilySums

/-!
# Rationally separated sets must be null

## What a hypothetical invariant total measure would imply

Suppose $\mu$ is a countably additive probability measure on
every subset of $[0,1]$, and suppose it is invariant under every
translation that stays in the interval. We prove that every
rationally separated subset $M$ of the interval must have
measure zero.

First let $N\subseteq[0,1/2]$. If $\mu(N)>0$, then
$N$ is nonempty. The preceding dyadic family is consequently
infinite, at most countable, and pairwise disjoint. Every member
stays in the unit interval and has the same positive measure
as $N$. The finite-mass threshold theorem would make the family
finite, a contradiction. Thus $\mu(N)=0$.

For a general $M\subseteq[0,1]$, write

$$L=\{x\in M:x\le1/2\},\qquad U=M\setminus L.$$

The lower part is null by the first step. The translate
$U-1/2$ also lies in $[0,1/2]$ and is rationally separated,
so it is null. Translation invariance gives $\mu(U)=0$.
The two parts are disjoint and cover $M$, so finite additivity
gives $\mu(M)=0$.

This argument applies to a hypothetical measure with full domain;
it does not identify that measure with Lebesgue measure. It even
uses only probability and translation invariance, without an
extra assumption about singleton values. Every function value
appearing below is evaluated at a proved subset of its carrier.

<details class="proof" markdown="1">
<summary>Proof of nullness in the half interval and the whole interval</summary>

Probability bounds every measure value between zero and one, so
a nonzero value is a positive finite real. Apply the proved
finite-mass bound to the dyadic translates, with containing set
$[0,1]$ of measure one and positive threshold $\mu(N)$.
Their countability and disjointness supply all premises. A nonzero
measure also excludes $N=\varnothing$, supplying the nonempty
point needed for the family injection and infinitude contradiction.

For the two-part reduction, totality of the real order shows that
a point of $U$ is at least one half. The local interval lemma
puts $U-1/2$ inside the half interval. Subsets and translations
preserve rational separation. Both pieces are therefore null;
the binary-additivity theorem and $L\cup U=M$ finish the proof.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, proof of the obstruction following (10.2), p.125.
**Statement:** An invariant total unit-interval probability gives every rationally separated half-interval subset measure zero.
**Proof:** A positive value would give an infinite countable disjoint dyadic family of equally positive measure inside a set of measure one, contradicting finite-threshold finiteness.
**Formalization:** The family, injection, bounds and all measure-domain premises are actual constructed objects.
**Axiom note:** No additional Choice is required for this conditional statement. -/
theorem invariant_half_separated_null {m N : V}
    (hm : IsProbabilityMeasureOn m (power (unitInterval : V)) unitInterval)
    (hinv : IsTranslationInvariantOnUnit m) (hN : N ⊆ˢ halfUnitInterval)
    (hsep : IsRationallySeparated N) : value m N = realZero := by
  by_cases hz : value m N = realZero
  · exact hz
  have hNI : N ⊆ˢ unitInterval := Subset.trans hN sep_subset
  have hNR := Subset.trans hNI unitInterval_subset
  have hne : ∃ x, x ∈ˢ N := by
    apply Classical.byContradiction
    intro hn
    have he : N = empty := by
      apply ext
      intro x
      constructor
      · intro hx
        exact (hn ⟨x, hx⟩).elim
      · exact fun hx => (not_mem_empty x hx).elim
    exact hz (he ▸ hm.1.empty_eq)
  let W := dyadicTranslateFamily N
  have hb : sUnion W ⊆ˢ unitInterval := dyadicTranslateFamily_bounded hN
  have hW : W ⊆ˢ power unitInterval := by
    intro A hA
    exact mem_power.mpr (fun x hx => hb x (mem_sUnion.mpr ⟨A, hA, hx⟩))
  have hsame : ∀ A, A ∈ˢ W → value m A = value m N := by
    intro A hA
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hA
    exact hinv N (dyadicRadius n) hNI (dyadicRadius_mem n)
      (halfUnit_translate_subset hN (dyadicRadius_mem n) (dyadicRadius_pos n).1
        (dyadicRadius_antitone empty_mem_omega hn (empty_subset n)))
  have hr := probability_value_real hm (mem_power.mpr hNI)
  have hp : RealLT realZero (value m N) :=
    ⟨(probability_value_bounds hm (mem_power.mpr hNI)).1, fun he => hz he.symm⟩
  have hwhole : value m unitInterval ∈ˢ (realSet : V) := hm.2 ▸ real_zero_one_mem.2
  have hfinite := measurable_disjoint_threshold_finite hm.1
    (dyadicTranslateFamily_countable N) hW (dyadicTranslateFamily_disjoint hsep hNR)
    (mem_power.mpr (Subset.refl unitInterval)) hwhole hb hr hp (by
      intro A hA
      rw [hsame A hA]
      exact Subset.refl _)
  exact (dyadicTranslateFamily_infinite hsep hNR hne hfinite).elim

/-- **Source:** Jech, Chapter 10, proof of the obstruction following (10.2), p.125.
**Statement:** An invariant total unit-interval probability gives every rationally separated unit subset measure zero.
**Proof:** Split at one half; the lower part and the translate of the upper part into the half interval are null. Invariance and finite additivity give the result.
**Formalization:** Both pieces and the translated piece are actual sets with proved unit-interval inclusion.
**Axiom note:** No additional Choice is required. -/
theorem invariant_separated_null {m M : V}
    (hm : IsProbabilityMeasureOn m (power (unitInterval : V)) unitInterval)
    (hinv : IsTranslationInvariantOnUnit m) (hM : M ⊆ˢ unitInterval)
    (hsep : IsRationallySeparated M) : value m M = realZero := by
  let L := sep M (fun x => x ⊆ˢ dyadicRadius empty)
  let U := diff M L
  have hLM : L ⊆ˢ M := sep_subset
  have hUM : U ⊆ˢ M := sep_subset
  have hLI := Subset.trans hLM hM
  have hUI := Subset.trans hUM hM
  have hLhalf : L ⊆ˢ halfUnitInterval := by
    intro x hx
    have h := mem_sep.mp hx
    exact mem_sep.mpr ⟨hM x h.1, h.2⟩
  have hLzero := invariant_half_separated_null hm hinv hLhalf (hsep.subset hLM)
  have hupper : ∀ x, x ∈ˢ U → dyadicRadius empty ⊆ˢ x := by
    intro x hx
    have h := mem_diff.mp hx
    rcases real_subset_total (unitInterval_subset x (hM x h.1)) (dyadicRadius_mem empty) with hh | hh
    · exact (h.2 (mem_sep.mpr ⟨h.1, hh⟩)).elim
    · exact hh
  have hT := upperHalf_translate_subset hUI hupper
  have htR : realNeg (dyadicRadius (empty : V)) ∈ˢ realSet := realNeg_mem_realSet (dyadicRadius_mem empty)
  have hTsep := (hsep.subset hUM).translate (Subset.trans hUI unitInterval_subset) htR
  have hTzero := invariant_half_separated_null hm hinv hT hTsep
  have heT := hinv U (realNeg (dyadicRadius empty)) hUI htR (Subset.trans hT sep_subset)
  have hUzero : value m U = realZero := heT.symm.trans hTzero
  have hdis : DisjointSets L U := fun x hx hu => (mem_diff.mp hu).2 hx
  have hunion : binUnion L U = M := by
    apply ext
    intro x
    constructor
    · intro hx
      exact (mem_binUnion.mp hx).elim (hLM x) (hUM x)
    · intro hx
      by_cases hxl : x ∈ˢ L
      · exact mem_binUnion.mpr (Or.inl hxl)
      · exact mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨hx, hxl⟩))
  have hadd := measure_binary_add hm.1 (mem_power.mpr hLI) (mem_power.mpr hUI) hdis
  rw [hunion, hLzero, hUzero, ennAdd_zero realZero_mem_ennrealSet] at hadd
  exact hadd

end Jech.Chapter10
