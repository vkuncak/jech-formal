import Jech.Chapter10.MeasureNullIdeals
import Jech.Chapter07.FreeUltrafilters

/-!
# Two-valued measures and countably complete ultrafilters

## Turning probability into a yes-or-no decision

A **two-valued measure** takes only the values zero and one.
For each subset of its carrier, either that subset has mass one
or its complement does. The full-measure filter from the preceding
module is therefore an ultrafilter. Countable additivity makes it
countably complete, and null singletons make it nonprincipal.

Conversely, let $U$ be a countably complete ultrafilter on $S$.
Define the actual function on $\mathcal P(S)$ by

$$\mu_U(X)=\begin{cases}1&X\in U,\\0&X\notin U.\end{cases} \tag{10.4}$$

This is a countably additive probability measure. For a disjoint
sequence, at most one term can belong to the ultrafilter. If a
term does belong, its union has mass one and the series is a
single nonzero term of size one. If no term belongs, countable
completeness says that the union does not belong either; both
sides of the additivity identity are zero.

To satisfy the chapter's **nontriviality** requirement, the
ultrafilter must also be nonprincipal. Without that qualification
the construction gives a point mass when $U$ is a point
ultrafilter. The zero-one probability construction works in
either case; the equivalence with a nontrivial measure retains
nonprincipality explicitly.

<details class="proof" markdown="1">
<summary>Proof of the exact correspondence</summary>

A countably complete ultrafilter contains a countable union
exactly when it contains one of the members of that family.
If none belonged, all their complements would belong, as would
their intersection. That intersection is the complement of the
union, so the union could not belong. The other direction is
upward closure.

Apply this criterion to the actual range of a disjoint sequence.
Its range is at most countable, with an enumeration given by the
sequence itself. Two large terms would have a large empty
intersection. Thus the value series is either identically zero
or precisely a one-term spike; the already verified series
identities give countable additivity.

The full-measure family of $\mu_U$ is exactly $U$, by its
definition. Conversely, a two-valued measure is recovered point
by point from its full-measure family. Function extensionality
identifies the entire internal graphs. These inverse identities
establish a correspondence of actual sets and functions, not
only an equivalence of informal descriptions.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter07
open scoped Classical

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, two-valued measures preceding (10.3), p.126.
**Definition:** A two-valued measure is a nontrivial total measure taking only zero and one.
**Rationale:** Each subset receives a definite small-or-large decision.
**Formalization:** The underlying graph, countable additivity, normalization and null singletons are retained. -/
structure IsTwoValuedMeasure (m S : V) : Prop extends IsNontrivialMeasure m S where
  /-- Only the two probability endpoints occur. -/
  zero_or_one : ∀ A, A ⊆ˢ S → value m A = realZero ∨ value m A = realOne

/-- **Source:** Jech, Chapter 10, the ultrafilter assertion after (10.3), p.126.
**Statement:** The full-measure family of a two-valued measure is an ultrafilter.
**Proof:** The family is already a filter; a zero-valued set has a full-valued complement, and a one-valued set belongs itself.
**Formalization:** Proves the subset-decision field on the exact full-measure family. -/
theorem IsTwoValuedMeasure.fullMeasure_ultrafilter {m S : V} (hm : IsTwoValuedMeasure m S) :
    IsUltrafilterOn (fullMeasureFamily m S) S := by
  refine ⟨hm.toIsNontrivialMeasure.fullMeasure_countablyComplete.toIsFilterOn, ?_⟩
  intro A hA
  rcases hm.zero_or_one A hA with hz | ho
  · right
    apply mem_fullMeasureFamily.mpr
    refine ⟨sep_subset, (probability_full_iff_complement_null hm.toIsNontrivialMeasure.probability sep_subset).mpr ?_⟩
    change value m (diff S (diff S A)) = realZero
    rw [relativeComplement_involution hA]
    exact hz
  · exact Or.inl (mem_fullMeasureFamily.mpr ⟨hA, ho⟩)

/-- **Source:** Jech, Chapter 10, nonprincipality in the two-valued correspondence, pp.126–127.
**Statement:** The full-measure ultrafilter of a nontrivial two-valued measure is nonprincipal.
**Proof:** A principal ultrafilter contains its generating singleton, contradicting its zero measure.
**Formalization:** Uses the exact singleton characterization of principal ultrafilters. -/
theorem IsTwoValuedMeasure.fullMeasure_nonprincipal {m S : V} (hm : IsTwoValuedMeasure m S) :
    ¬ IsPrincipalFilterOn (fullMeasureFamily m S) S := by
  intro hp
  obtain ⟨a, ha, he⟩ := hm.fullMeasure_ultrafilter.principal_iff_point.mp hp
  have hs : sing a ∈ˢ fullMeasureFamily m S := he.symm ▸ mem_principalFilter.mpr
    ⟨fun _ hx => (mem_sing.mp hx).symm ▸ ha, Subset.refl _⟩
  exact realZero_lt_one.2 ((hm.singleton_eq a ha).symm.trans (mem_fullMeasureFamily.mp hs).2)

/-- **Source:** Jech, Chapter 10, countable partition criterion after (10.3), p.126.
**Statement:** A countably complete ultrafilter contains an at most countable union exactly when it contains one family member.
**Proof:** If every member is absent, its dual ideal contains the family and its countable union; the original filter cannot also contain that union.
**Formalization:** Includes the empty family and does not assume disjointness. -/
theorem countablyCompleteUltrafilter_union_mem {U S H : V} (hU : IsUltrafilterOn U S)
    (hC : IsCountablyCompleteFilterOn U S) (hH : H ⊆ˢ power S) (hc : AtMostCountable H) :
    sUnion H ∈ˢ U ↔ ∃ A, A ∈ˢ H ∧ A ∈ˢ U := by
  constructor
  · intro hu
    apply Classical.byContradiction
    intro hn
    have hd : H ⊆ˢ dualFamily S U := by
      intro A hA
      have hAS := mem_power.mp (hH A hA)
      exact mem_dualFamily.mpr ⟨hAS, (hU.not_mem_iff_complement hAS).mp
        (fun hAU => hn ⟨A, hA, hAU⟩)⟩
    have hcU := (mem_dualFamily.mp (hC.dual.countable_union_mem hd hc)).2
    exact hU.toIsFilterOn.complement_not_mem hu hcU
  · rintro ⟨A, hA, hAU⟩
    apply hU.upwards hAU
    · intro x hx
      obtain ⟨Y, hY, hxY⟩ := mem_sUnion.mp hx
      exact mem_power.mp (hH Y hY) x hxY
    · intro x hx
      exact mem_sUnion.mpr ⟨A, hA, hx⟩

/-- **Source:** Jech, Chapter 10, equation (10.4), p.126.
**Definition:** The ultrafilter probability graph sends members to one and other carrier subsets to zero.
**Rationale:** Converts an ultrafilter decision into a numerical measure value.
**Formalization:** The graph's domain is exactly the internal carrier power set. -/
noncomputable def ultrafilterMeasure (U S : V) : V :=
  graph (power S) (fun A => if A ∈ˢ U then realOne else realZero)

/-- **Source:** Jech, Chapter 10, equation (10.4), p.126.
**Statement:** The ultrafilter probability graph evaluates to its specified zero-one decision on every carrier subset.
**Proof:** Evaluate the actual graph on its domain.
**Formalization:** No filter assumption is needed for the graph identity. -/
theorem ultrafilterMeasure_value {U S A : V} (hA : A ⊆ˢ S) :
    value (ultrafilterMeasure U S) A = (if A ∈ˢ U then realOne else realZero) :=
  value_graph_on _ _ (mem_power.mpr hA)

/-- **Source:** Jech, Chapter 10, value carrier for (10.4), p.126.
**Statement:** The ultrafilter probability graph is a function on the power set with extended nonnegative values.
**Proof:** Both zero and one belong to the proved nonnegative value carrier.
**Formalization:** Finite real-valuedness will also follow from the resulting probability measure. -/
theorem ultrafilterMeasure_function (U S : V) :
    IsFunctionFrom (ultrafilterMeasure U S) (power S) ennrealSet := by
  apply graph_isFunctionFrom
  intro A _
  by_cases hA : A ∈ˢ U
  · simpa only [ite_eq_left hA] using (realOne_mem_ennrealSet (V := V))
  · simpa only [ite_eq_right hA] using (realZero_mem_ennrealSet (V := V))

/-- **Source:** Jech, Chapter 10, countable additivity of (10.4), p.126.
**Statement:** Every countably complete ultrafilter gives a total probability measure by its zero-one graph.
**Proof:** A disjoint sequence has either no large term, giving a zero series, or one large term, giving an exact one-term spike; the countable-union criterion determines the union's value.
**Formalization:** Checks the existing internal measure interface and actual nonnegative series.
**Axiom note:** No additional Choice is used; a principal ultrafilter is allowed at this stage. -/
theorem ultrafilterMeasure_probability {U S : V} (hU : IsUltrafilterOn U S)
    (hC : IsCountablyCompleteFilterOn U S) :
    IsProbabilityMeasureOn (ultrafilterMeasure U S) (power S) S := by
  have hf := ultrafilterMeasure_function U S
  refine ⟨⟨power_isSigmaAlgebra S, hf, ?_, ?_⟩, ?_⟩
  · rw [ultrafilterMeasure_value (empty_subset S), ite_eq_right hU.empty_not_mem]
  · intro F hF hdis
    have hrc : AtMostCountable (ran F) := by
      apply atMostCountable_of_cover (Or.inr (omega_countable (V := V))) (value F)
      · intro n hn
        exact value_mem_ran hF.1 (hF.2.1.symm ▸ hn)
      · intro A hA
        obtain ⟨n, hn⟩ := mem_ran.mp hA
        exact ⟨n, hF.2.1 ▸ mem_dom.mpr ⟨A, hn⟩, value_eq_of_pair hF.1 hn⟩
    have hsumf : IsFunctionFrom (graph omega
        (fun n => value (ultrafilterMeasure U S) (value F n))) omega ennrealSet :=
      graph_isFunctionFrom (fun _ hn => function_value_mem hf (function_value_mem hF hn))
    have hUS : sUnion (ran F) ⊆ˢ S := setSequenceUnion_subset hF
    by_cases hlarge : ∃ n, n ∈ˢ (omega : V) ∧ value F n ∈ˢ U
    · obtain ⟨j, hj, hjU⟩ := hlarge
      have hother : ∀ n, n ∈ˢ (omega : V) → n ≠ j → ¬ value F n ∈ˢ U := by
        intro n hn hne hnU
        have he : inter (value F n) (value F j) = empty :=
          eq_empty (fun x hx => hdis n hn j hj hne x (mem_inter.mp hx).1 (mem_inter.mp hx).2)
        exact hU.empty_not_mem (he ▸ hU.inter_mem hnU hjU)
      have hUnion : sUnion (ran F) ∈ˢ U := hU.upwards hjU hUS
        (fun x hx => mem_sUnion.mpr ⟨value F j,
          value_mem_ran hF.1 (hF.2.1.symm ▸ hj), hx⟩)
      rw [ultrafilterMeasure_value hUS, ite_eq_left hUnion]
      have hs := ennSum_congr hsumf (ennSpike_function realOne_mem_ennrealSet j) (by
        intro n hn
        rw [value_graph_on _ _ hn, ultrafilterMeasure_value (mem_power.mp (function_value_mem hF hn))]
        change (if value F n ∈ˢ U then realOne else realZero) =
          value (graph omega (fun i => if i = j then realOne else realZero)) n
        rw [value_graph_on _ _ hn]
        by_cases he : n = j
        · subst n
          rw [ite_eq_left hjU, ite_eq_left rfl]
        · rw [ite_eq_right (hother n hn he), ite_eq_right he])
      exact (hs.trans (ennSum_spike realOne_mem_ennrealSet hj)).symm
    · have hnone : ∀ n, n ∈ˢ (omega : V) → ¬ value F n ∈ˢ U :=
        fun n hn h => hlarge ⟨n, hn, h⟩
      have hUnion : ¬ sUnion (ran F) ∈ˢ U := by
        intro hu
        obtain ⟨A, hA, hAU⟩ := (countablyCompleteUltrafilter_union_mem hU hC hF.2.2 hrc).mp hu
        obtain ⟨n, hn⟩ := mem_ran.mp hA
        exact hnone n (hF.2.1 ▸ mem_dom.mpr ⟨A, hn⟩) ((value_eq_of_pair hF.1 hn).symm ▸ hAU)
      rw [ultrafilterMeasure_value hUS, ite_eq_right hUnion]
      symm
      apply (ennSum_eq_zero_iff hsumf).mpr
      intro n hn
      rw [value_graph_on _ _ hn, ultrafilterMeasure_value (mem_power.mp (function_value_mem hF hn)),
        ite_eq_right (hnone n hn)]
  · rw [ultrafilterMeasure_value (Subset.refl S), ite_eq_left hU.whole_mem]

/-- **Source:** Jech, Chapter 10, nontriviality of (10.4), pp.126–127.
**Statement:** A nonprincipal countably complete ultrafilter gives a nontrivial two-valued measure.
**Proof:** The probability theorem gives countable additivity; singleton membership would make the ultrafilter principal, so every singleton has value zero.
**Formalization:** Nonprincipality is stated explicitly, as required by the chapter's null-singleton condition. -/
theorem ultrafilterMeasure_twoValued {U S : V} (hU : IsUltrafilterOn U S)
    (hC : IsCountablyCompleteFilterOn U S) (hnp : ¬ IsPrincipalFilterOn U S) :
    IsTwoValuedMeasure (ultrafilterMeasure U S) S := by
  have hp := ultrafilterMeasure_probability hU hC
  refine ⟨⟨hp.1, hp.2, ?_⟩, ?_⟩
  · intro a ha
    have hs : ¬ sing a ∈ˢ U := fun h => hnp
      (hU.principal_iff_point.mpr ⟨a, ha, hU.eq_pointFilter_of_singleton h⟩)
    rw [ultrafilterMeasure_value (fun _ hx => (mem_sing.mp hx).symm ▸ ha), ite_eq_right hs]
  · intro A hA
    rw [ultrafilterMeasure_value hA]
    by_cases hu : A ∈ˢ U
    · exact Or.inr (ite_eq_left hu)
    · exact Or.inl (ite_eq_right hu)

/-- **Source:** Jech, Chapter 10, inverse constructions (10.3)–(10.4), p.126.
**Statement:** Taking the full-measure family of an ultrafilter's zero-one graph recovers the ultrafilter exactly.
**Proof:** On carrier subsets the graph has value one exactly on ultrafilter members.
**Formalization:** This is equality of internal families, not merely equivalence of their filter properties. -/
theorem fullMeasureFamily_ultrafilterMeasure {U S : V} (hU : IsUltrafilterOn U S) :
    fullMeasureFamily (ultrafilterMeasure U S) S = U := by
  apply ext
  intro A
  constructor
  · intro h
    have ha := mem_fullMeasureFamily.mp h
    apply Classical.byContradiction
    intro hn
    rw [ultrafilterMeasure_value ha.1, ite_eq_right hn] at ha
    exact realZero_lt_one.2 ha.2
  · intro hA
    apply mem_fullMeasureFamily.mpr
    refine ⟨hU.mem_subset hA, ?_⟩
    rw [ultrafilterMeasure_value (hU.mem_subset hA), ite_eq_left hA]

/-- **Source:** Jech, Chapter 10, inverse constructions (10.3)–(10.4), p.126.
**Statement:** A two-valued measure is exactly the zero-one graph associated with its full-measure ultrafilter.
**Proof:** On each carrier subset its value is one precisely when that subset belongs to the full-measure family; otherwise the two-valued condition forces zero.
**Formalization:** Function extensionality identifies the full internal graphs. -/
theorem IsTwoValuedMeasure.eq_ultrafilterMeasure {m S : V} (hm : IsTwoValuedMeasure m S) :
    m = ultrafilterMeasure (fullMeasureFamily m S) S := by
  have hg := ultrafilterMeasure_function (fullMeasureFamily m S) S
  apply function_ext hm.function.1 hg.1 (hm.function.2.1.trans hg.2.1.symm)
  intro A hA
  have hAS := mem_power.mp (hm.function.2.1 ▸ hA)
  rw [ultrafilterMeasure_value hAS]
  by_cases hfull : A ∈ˢ fullMeasureFamily m S
  · rw [ite_eq_left hfull]
    exact (mem_fullMeasureFamily.mp hfull).2
  · rw [ite_eq_right hfull]
    rcases hm.zero_or_one A hAS with hz | ho
    · exact hz
    · exact (hfull (mem_fullMeasureFamily.mpr ⟨hAS, ho⟩)).elim

/-- **Source:** Jech, Chapter 10, measure-ultrafilter equivalence before Lemma 10.2, pp.126–127.
**Statement:** A carrier admits a nontrivial two-valued measure exactly when it admits a nonprincipal countably complete ultrafilter.
**Proof:** Use the full-measure family in one direction and the explicit zero-one graph in the other.
**Formalization:** Both directions construct actual internal witnesses and retain all completeness and nonprincipality clauses. -/
theorem twoValuedMeasure_exists_iff {S : V} :
    (∃ m, IsTwoValuedMeasure m S) ↔
      ∃ U, IsUltrafilterOn U S ∧ IsCountablyCompleteFilterOn U S ∧ ¬ IsPrincipalFilterOn U S := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨fullMeasureFamily m S, hm.fullMeasure_ultrafilter,
      hm.toIsNontrivialMeasure.fullMeasure_countablyComplete, hm.fullMeasure_nonprincipal⟩
  · rintro ⟨U, hU, hC, hnp⟩
    exact ⟨ultrafilterMeasure U S, ultrafilterMeasure_twoValued hU hC hnp⟩

end Jech.Chapter10
