import Jech.Chapter10.NormalMeasureCofinality
import Jech.Chapter10.MeasurableInaccessible
import Jech.Chapter08.Mahlo

/-!
# Measurable cardinals are Mahlo

## Lemma 10.21

**Lemma 10.21.** Every measurable cardinal is a Mahlo cardinal.

The earlier inaccessibility theorem already supplies regularity
and the strong-limit property. Mahloness adds a stationary
supply of smaller regular cardinals. A normal measure gives
more: the regular cardinals below $\kappa$ form a member of
the measure itself.

To see why, consider the singular cardinals below $\kappa$.
Their cofinality is strictly below the cardinal, so the
cofinality graph is regressive on that set. If the set were
large, normality would make the cofinality constant on a
large subset. The fixed-cofinality obstruction just proved
rules this out.

The complement of the singular cardinals alone also contains
ordinals that are not cardinals. We remove that possible
distraction using the club of cardinals below the inaccessible
$\kappa$ and the final segment above $\omega$. Both are
large. Inside their intersection, every point is an infinite
cardinal and the regular-or-singular alternative applies.
Hence regular cardinals form a large set.

<details class="proof" markdown="1">
<summary>Proof of Lemma 10.21 and the stronger measure assertions</summary>

Use Theorem 10.20 to obtain a normal measure $U$ on the
measurable cardinal. The actual cofinality graph on the
singular-cardinal set is regressive, since singularity includes
$\operatorname{cf}(\alpha)<\alpha$. If that set belonged
to $U$, a large constant fibre would consist entirely of
positive limit ordinals of the same cofinality
$\lambda<\kappa$. This contradicts the preceding coordinate
argument. Thus the singular-cardinal set is small.

Intersect its large complement with the club of cardinals and
the final segment above $\omega$. Every member is regular,
so upward closure makes the whole regular-cardinal set large.
Lemma 10.19 says that every member of a normal measure is
stationary. Together with inaccessibility this is exactly
the definition of Mahloness.

Intersecting further with the club of strong-limit cardinals
shows that the inaccessible cardinals themselves form a
normal-measure member. In particular they are stationary,
recovering the source's stronger way of expressing the
conclusion.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07 Jech.Chapter08

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, the singular-cardinal obstruction in Lemma 10.21, p.135.
**Definition:** The actual set of singular cardinals below the measured cardinal.
**Rationale:** The cofinality graph is regressive on precisely this infinite-cardinal carrier.
**Formalization:** Separation retains the existing strict-cofinality definition of singularity. -/
noncomputable def singularCardinalsBelow (k : V) : V := sep k IsSingularCardinal

/-- **Source:** Jech, Chapter 10, normal pressing down of cofinality in Lemma 10.21, p.135.
**Statement:** Singular cardinals below the carrier do not form a member of a normal measure.
**Proof:** The actual cofinality graph would have a large constant fibre, contradicting the proved fixed-cofinality obstruction.
**Formalization:** Proves ordinal-valuedness and regressiveness from singularity and produces the exact large fibre before applying the obstruction.
**Axiom note:** AC is explicit for the cofinal-sequence and coordinate selections in that obstruction. -/
theorem normalMeasure_singulars_null (hAC : AxiomOfChoice V) {U k : V}
    (hk : IsCardinal k) (hU : IsNormalMeasure U k) :
    ¬ singularCardinalsBelow k ∈ˢ U := by
  intro hS
  let S := singularCardinalsBelow k
  let C := graph S cofinality
  have hC : IsRegressiveOn C S := by
    refine ⟨graph_isFunction _ _, dom_graph _ _, ?_, ?_⟩
    · intro a ha
      rw [show value C a = cofinality a from value_graph_on S _ ha]
      have hs := (mem_sep.mp ha).2
      exact hs.1.ordinal.mem hs.2.2
    · intro a ha _
      rw [show value C a = cofinality a from value_graph_on S _ ha]
      exact (mem_sep.mp ha).2.2.2
  obtain ⟨l, hl⟩ := hU.regressive_fibre hk.ordinal hS hC
  let E := stationaryFiber C S l
  have hE : E ⊆ˢ k := Subset.trans sep_subset sep_subset
  have hdata : ∀ a, a ∈ˢ E → IsLimitOrdinal a ∧ a ≠ empty ∧ cofinality a = l := by
    intro a ha
    have hd := mem_stationaryFiber.mp ha
    have hs := (mem_sep.mp hd.1).2
    have he := hd.2
    rw [show value C a = cofinality a from value_graph_on S _ hd.1] at he
    exact ⟨infinite_cardinal_isLimit hs.1 ((ordinal_infinite_iff_omega_subset hs.1.ordinal).mpr hs.2.1),
      ne_empty_of_mem (hs.2.1 empty empty_mem_omega), he⟩
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr (hU.member_ne_empty hl)
  have hd := mem_stationaryFiber.mp ha
  have hcfmem := (mem_sep.mp hd.1).2.2.2
  have hlk : l ∈ˢ k := (hdata a ha).2.2 ▸
    hk.ordinal.transitive _ _ (hE a ha) hcfmem
  exact normalMeasure_fixedCofinality_null hAC hk hU hlk hE hdata hl

/-- **Source:** Jech, Chapter 10, the regular-cardinal measure-one assertion in Lemma 10.21, p.135.
**Statement:** The actual set of smaller regular cardinals belongs to every normal measure on a measurable cardinal.
**Proof:** Intersect the large complement of singular cardinals with the cardinal club and the final segment above omega; the regular-or-singular alternative forces regularity there.
**Formalization:** Handles noncardinal ordinals and finite-cardinal boundaries explicitly rather than identifying their complement with the singular cardinals. -/
theorem normalMeasure_regulars_mem (hAC : AxiomOfChoice V) {U k : V}
    (hk : IsMeasurableCardinal k) (hU : IsNormalMeasure U k) :
    regularCardinalsBelow k ∈ˢ U := by
  have hi := lemma_10_4 hAC hk
  have hω := hk.1.ordinal.subset_of_mem hk.2.1
  have hc := hU.contains_club hk.1 hω (cardinalsBelow_isClub (hi.weaklyInaccessible hAC).2.2)
  have ht := hU.toIsCardinalMeasure.finalSegment_mem hk.1 hω hk.2.1
  have hn := (hU.toIsUltrafilterOn.not_mem_iff_complement (A := singularCardinalsBelow k) sep_subset).mp
    (normalMeasure_singulars_null hAC hk.1 hU)
  apply hU.upwards (hU.inter_mem (hU.inter_mem hc ht) hn) sep_subset
  intro a ha
  have hinner := mem_inter.mp (mem_inter.mp ha).1
  have hca := mem_cardinalsBelow.mp hinner.1
  have hta := mem_finalSegment.mp hinner.2
  have hna := mem_diff.mp (mem_inter.mp ha).2
  rcases infinite_cardinal_regular_or_singular hca.2 (hca.2.ordinal.subset_of_mem hta.2) with h | h
  · exact mem_regularCardinalsBelow.mpr ⟨hca.1, h⟩
  · exact (hna.2 (mem_sep.mpr ⟨hca.1, h⟩)).elim

/-- **Source:** Jech, Chapter 10, the inaccessible-cardinal strengthening in Lemma 10.21, p.135.
**Statement:** The actual set of inaccessible cardinals below a measurable cardinal belongs to every normal measure on it.
**Proof:** Intersect the regular-cardinal measure member with the strong-limit club and the final segment above omega.
**Formalization:** Uses the exact earlier internal inaccessible-cardinal predicate and club constructions. -/
theorem normalMeasure_inaccessibles_mem (hAC : AxiomOfChoice V) {U k : V}
    (hk : IsMeasurableCardinal k) (hU : IsNormalMeasure U k) :
    inaccessiblesBelow hAC k ∈ˢ U := by
  have hω := hk.1.ordinal.subset_of_mem hk.2.1
  have hr := normalMeasure_regulars_mem hAC hk hU
  have hs := hU.contains_club hk.1 hω (strongLimitsBelow_isClub hAC (lemma_10_4 hAC hk))
  have ht := hU.toIsCardinalMeasure.finalSegment_mem hk.1 hω hk.2.1
  apply hU.upwards (hU.inter_mem (hU.inter_mem hr hs) ht) sep_subset
  intro a ha
  have hi := mem_inter.mp (mem_inter.mp ha).1
  have hreg := mem_regularCardinalsBelow.mp hi.1
  have hstrong := (mem_strongLimitsBelow hAC).mp hi.2
  have htail := mem_finalSegment.mp (mem_inter.mp ha).2
  exact (mem_inaccessiblesBelow hAC).mpr ⟨hreg.1, hreg.2, htail.2, hstrong.2⟩

/-- **Source:** Jech, Chapter 10, Lemma 10.21, p.135.
**Statement:** Every measurable cardinal is Mahlo.
**Proof:** Construct a normal measure, prove its regular-cardinal member is stationary by Lemma 10.19, and combine with the established inaccessibility theorem.
**Formalization:** Proves the existing Chapter 8 Mahlo predicate from measurability; no stationarity or normal-measure witness is assumed.
**Axiom note:** The explicit AC premise supplies the normalizing and cofinal-family selections. -/
theorem lemma_10_21 (hAC : AxiomOfChoice V) {k : V} (hk : IsMeasurableCardinal k) :
    IsMahloCardinal hAC k := by
  obtain ⟨U, hU⟩ := theorem_10_20 hAC hk
  exact ⟨lemma_10_4 hAC hk, lemma_10_19 hk.1 hk.2.1 hU
    (normalMeasure_regulars_mem hAC hk hU)⟩

/-- **Source:** Jech, Chapter 10, stationarily many inaccessible cardinals in Lemma 10.21, p.135.
**Statement:** The inaccessible cardinals below any measurable cardinal form a stationary set.
**Proof:** Apply the established stationary-inaccessible consequence of Mahloness to Lemma 10.21.
**Formalization:** Retains the actual separated family of inaccessible cardinals. -/
theorem measurable_stationary_inaccessibles (hAC : AxiomOfChoice V) {k : V}
    (hk : IsMeasurableCardinal k) : IsStationary k (inaccessiblesBelow hAC k) :=
  (lemma_10_21 hAC hk).stationary_inaccessibles hAC

end Jech.Chapter10

