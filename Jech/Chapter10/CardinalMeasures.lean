import Jech.Chapter07.SingularIdeals
import Jech.Chapter07.UniformFilters
import Jech.Chapter07.CompleteFilterExamples
import Jech.Chapter07.FreeUltrafilters

/-!
# Measurability expressed by an ultrafilter

## Definition 10.3: measurable cardinals

An uncountable cardinal $\kappa$ is **measurable** if it carries a
nonprincipal $\kappa$-complete ultrafilter. Such an ultrafilter regards
some subsets as having measure one and all others as having measure
zero. The correspondence with a two-valued probability-measure graph
will be proved separately; the definition here uses the already
established filter and completeness notions directly.

The word nonprincipal rules out concentration at one point.
Completeness strengthens that exclusion: a large set cannot even have
cardinality below $\kappa$. Its singleton subsets would all be small,
and fewer than $\kappa$ small sets still have small union. Consequently
every large subset of $\kappa$ has exactly cardinality $\kappa$.

## Uniformity and regularity

**Proposition.** A nonprincipal $\kappa$-complete ultrafilter on
$\kappa$ is uniform. If $\kappa$ is an infinite cardinal, then
$\kappa$ is regular. When it is uncountable, the ultrafilter is also
countably complete.

<details class="proof" markdown="1">
<summary>Small singletons, small unions, and singularity</summary>

Let $I$ be the ideal dual to the ultrafilter. Every singleton belongs
to $I$: otherwise that singleton would be large and the ultrafilter
would be principal. Thus the union of $I$ is the whole carrier.
The small-union theorem for complete ideals puts every subset of size
less than $\kappa$ into $I$. Its complement is large, so the subset
itself cannot be large. A large subset already injects into $\kappa$;
failure of strict smallness therefore gives an actual bijection.

If $\kappa$ were singular, the short cofinal cover would express the
carrier as fewer than $\kappa$ small sets, contradicting properness.
We apply the checked form of that argument from Exercise 7.13: the
dual ideal on a singular carrier would be principal, while its null
singletons force its principal generator to be the entire carrier.

Finally, an at most countable family has size at most $\omega$, which
is strictly below uncountable $\kappa$. Its intersection is therefore
large by $\kappa$-completeness. None of these deductions needs an
additional set-theoretic Choice hypothesis.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, Definition 10.3 and its measure terminology, p.127.
**Definition:** A cardinal measure is a nonprincipal kappa-complete ultrafilter on kappa.
**Rationale:** This is the ultrafilter witness in the definition of measurability.
**Formalization:** Reuses the actual Chapter 7 family and small-intersection predicates; cardinalhood and uncountability are imposed separately where needed. -/
structure IsCardinalMeasure (U k : V) : Prop extends IsUltrafilterOn U k where
  /-- Every family of fewer than kappa large sets has large intersection. -/
  small_inter_mem : ∀ {H : V}, H ⊆ˢ U → CardinalLT H k → familyInter k H ∈ˢ U
  /-- The measure does not concentrate at a single point. -/
  nonprincipal : ¬ IsPrincipalFilterOn U k

/-- **Source:** Jech, Chapter 10, completeness in Definition 10.3, p.127.
**Statement:** A cardinal measure satisfies the established kappa-complete filter interface.
**Proof:** Its underlying ultrafilter supplies the filter laws and its small-intersection field supplies completeness.
**Formalization:** Gives an explicit documented bridge while retaining the same internal family and carrier. -/
theorem IsCardinalMeasure.toIsKappaCompleteFilterOn {U k : V} (hU : IsCardinalMeasure U k) :
    IsKappaCompleteFilterOn U k k := ⟨hU.toIsFilterOn, hU.small_inter_mem⟩

/-- **Source:** Jech, Chapter 10, Definition 10.3, p.127.
**Definition:** A measurable cardinal is an uncountable cardinal admitting a nonprincipal kappa-complete ultrafilter.
**Rationale:** The witness decides every subset while preserving intersections of all smaller families.
**Formalization:** Asserts existence of an actual internal filter family; it does not assert that any measurable cardinal exists. -/
def IsMeasurableCardinal (k : V) : Prop :=
  IsCardinal k ∧ (omega : V) ∈ˢ k ∧ ∃ U, IsCardinalMeasure U k

/-- **Source:** Jech, Chapter 10, null singletons in a cardinal measure, p.127.
**Statement:** Every singleton of the carrier belongs to the dual ideal of a cardinal measure.
**Proof:** A large singleton would make the ultrafilter principal; its complement must therefore be large.
**Formalization:** The dual family is the actual relative-complement family from Chapter 7. -/
theorem IsCardinalMeasure.singleton_mem_dual {U k a : V} (hU : IsCardinalMeasure U k)
    (ha : a ∈ˢ k) : sing a ∈ˢ dualFamily k U := by
  have hs : sing a ⊆ˢ k := fun x hx => (mem_sing.mp hx).symm ▸ ha
  have hn : ¬ sing a ∈ˢ U := fun h => hU.nonprincipal
    (hU.toIsUltrafilterOn.principal_iff_point.mpr ⟨a,ha,hU.toIsUltrafilterOn.eq_pointFilter_of_singleton h⟩)
  exact mem_dualFamily.mpr ⟨hs,(hU.toIsUltrafilterOn.not_mem_iff_complement hs).mp hn⟩

/-- **Source:** Jech, Chapter 10, singleton coverage in the uniformity argument, p.127.
**Statement:** The union of the ideal dual to a cardinal measure is its whole carrier.
**Proof:** Each point belongs to its null singleton, and every ideal member is a carrier subset.
**Formalization:** Equality is an equality of actual internal sets. -/
theorem IsCardinalMeasure.dual_union {U k : V} (hU : IsCardinalMeasure U k) :
    sUnion (dualFamily k U) = k := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨A,hA,hx⟩ := mem_sUnion.mp hx
    exact (mem_dualFamily.mp hA).1 x hx
  · intro x hx
    exact mem_sUnion.mpr ⟨sing x,hU.singleton_mem_dual hx,mem_sing.mpr rfl⟩

/-- **Source:** Jech, Chapter 10, small sets are null for a cardinal measure, p.127.
**Statement:** Every carrier subset of cardinality less than kappa belongs to the dual ideal.
**Proof:** Apply small-union closure to its singleton family, using whole-carrier coverage of the dual ideal.
**Formalization:** The size bound is the existing internal injection/bijection CardinalLT predicate. -/
theorem IsCardinalMeasure.small_mem_dual {U k X : V} (hU : IsCardinalMeasure U k)
    (hX : X ⊆ˢ k) (hsmall : CardinalLT X k) : X ∈ˢ dualFamily k U :=
  hU.toIsKappaCompleteFilterOn.dual.small_subset_union_mem
    (hU.dual_union.symm ▸ hX) hsmall

/-- **Source:** Jech, Chapter 10, exclusion of small large sets, p.127.
**Statement:** A carrier subset smaller than kappa cannot belong to a cardinal measure.
**Proof:** Its complement is large by dual-ideal membership, and a proper filter cannot contain both.
**Formalization:** No cardinal arithmetic or additional Choice hypothesis is needed. -/
theorem IsCardinalMeasure.small_not_mem {U k X : V} (hU : IsCardinalMeasure U k)
    (hX : X ⊆ˢ k) (hsmall : CardinalLT X k) : ¬ X ∈ˢ U := by
  intro h
  exact hU.complement_not_mem h (mem_dualFamily.mp (hU.small_mem_dual hX hsmall)).2

/-- **Source:** Jech, Chapter 10, co-small sets have measure one, p.127.
**Statement:** A cardinal measure contains every subset whose carrier complement is smaller than kappa.
**Proof:** The small complement is null and double relative complementation recovers the original subset.
**Formalization:** Reuses the exact co-small filter family introduced in Chapter 7. -/
theorem IsCardinalMeasure.contains_coSmall {U k : V} (hU : IsCardinalMeasure U k) :
    coSmallFilter k ⊆ˢ U := by
  intro X hX
  have hx := mem_coSmallFilter.mp hX
  have h := (mem_dualFamily.mp (hU.small_mem_dual sep_subset hx.2)).2
  exact relativeComplement_involution hx.1 ▸ h

/-- **Source:** Jech, Chapter 10, uniformity following Definition 10.3, p.127.
**Statement:** Every member of a cardinal measure has exactly the carrier's cardinality.
**Proof:** The measure contains the co-small filter, so the checked uniformity criterion applies.
**Formalization:** Uniformity supplies actual bijective internal graphs for all large members. -/
theorem IsCardinalMeasure.uniform {U k : V} (hU : IsCardinalMeasure U k) :
    IsUniformUltrafilterOn U k :=
  hU.toIsUltrafilterOn.uniform_of_coSmall hU.contains_coSmall

/-- **Source:** Jech, Chapter 10, regularity argument preceding Lemma 10.4, p.127.
**Statement:** An infinite cardinal supporting a cardinal measure is regular.
**Proof:** Exercise 7.13 makes the dual ideal principal in the singular case, but its null singletons force the forbidden whole-carrier generator.
**Formalization:** Applies the actual cofinal-cover theorem through its checked ideal corollary, without an additional Choice premise. -/
theorem IsCardinalMeasure.regular {U k : V} (hU : IsCardinalMeasure U k)
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) : IsRegularCardinal k := by
  rcases infinite_cardinal_regular_or_singular hk hω with hr | hs
  · exact hr
  · obtain ⟨A,hA,hne,he⟩ := exercise_7_13 hs hU.toIsKappaCompleteFilterOn.dual
    apply (hne ?_).elim
    apply Subset.antisymm hA
    intro x hx
    exact (mem_power.mp (he ▸ hU.singleton_mem_dual hx)) x (mem_sing.mpr rfl)

/-- **Source:** Jech, Chapter 10, countable completeness of a measurable-cardinal witness, p.127.
**Statement:** A cardinal measure on an uncountable cardinal is countably complete.
**Proof:** Every at most countable family has cardinality at most omega, strictly below the carrier.
**Formalization:** The countable-to-small comparison uses actual injections and needs no simultaneous choice. -/
theorem IsCardinalMeasure.countablyComplete {U k : V} (hU : IsCardinalMeasure U k)
    (hk : IsCardinal k) (hω : (omega : V) ∈ˢ k) : IsCountablyCompleteFilterOn U k := by
  refine ⟨hU.toIsFilterOn,?_⟩
  intro H hH hc
  have hHω := atMostCountable_iff_cardinalLE_omega.mp hc
  have hωk := (cardinalLT_iff_mem_of_cardinals omega_isCardinal hk).mpr hω
  exact hU.small_inter_mem hH (cardinalLT_iff.mpr
    ⟨hHω.trans hωk.1,fun h => (cardinalLT_iff.mp hωk).2 (h.trans hHω)⟩)

/-- **Source:** Jech, Chapter 10, regularity part of Lemma 10.4, pp.127–128.
**Statement:** Every measurable cardinal is regular.
**Proof:** Apply the cardinal-measure regularity theorem to its witnessing ultrafilter.
**Formalization:** This uses only the exact measurability hypothesis and earlier set-coded constructions. -/
theorem IsMeasurableCardinal.regular {k : V} (hk : IsMeasurableCardinal k) :
    IsRegularCardinal k := by
  obtain ⟨U,hU⟩ := hk.2.2
  exact hU.regular hk.1 (hk.1.ordinal.subset_of_mem hk.2.1)

end Jech.Chapter10
