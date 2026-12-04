import Jech.Chapter10.StrongCompactness

/-!
# Supercompact cardinals

## Definition 10.24

An uncountable cardinal $\kappa$ is **supercompact** if, for every
base $A$ of size at least $\kappa$, there is a normal fine measure
on $P_\kappa(A)$. Normality is the diagonal-intersection law, or
equivalently the pressing-down property on this space.

In particular, a supercompact cardinal is measurable. Take $A=\kappa$.
A fine measure on this one space already suffices. Map each small
subset $x$ to its ordinal supremum $\bigcup x$; the pushforward along
that graph gives a cardinal measure.

<details class="proof" markdown="1">
<summary>Proof of the measurability consequence</summary>

If $\kappa$ were singular, cover it by fewer than $\kappa$ smaller sets.
The fine measure contains the cone above each of these sets. By
completeness, the intersection of the cones is large. Each point of the
intersection would contain the whole cardinal, which is too large to
be a point of $P_\kappa(\kappa)$. Thus $\kappa$ is regular.

Every small subset of the regular ordinal is bounded, so its supremum
is below $\kappa$. The resulting supremum graph preserves completeness
when pushing forward the ultrafilter. If the pushforward concentrated
at an ordinal $\alpha$, the inverse image of $\{\alpha\}$ would be large.
But the singleton cone requiring $\alpha+1$ is large and disjoint from
that inverse image: every point of that cone has supremum strictly
above $\alpha$. This rules out principality.

</details>

The further study of these two large-cardinal properties belongs to Part II.
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07 Jech.Chapter08

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, Definition 10.24, p. 136.
**Definition:** A supercompact cardinal is an uncountable cardinal supporting a normal fine measure on every small-subset space with base at least as large.
**Rationale:** The measures combine full completeness, fineness, and diagonal normality at all these bases.
**Formalization:** The small-subset carrier uses the canonical cardinality operation under explicit AC. -/
def IsSupercompactCardinal (hAC : AxiomOfChoice V) (k : V) : Prop :=
  IsCardinal k ∧ (omega : V) ∈ˢ k ∧
    ∀ A : V, CardinalLE k A → ∃ U, IsNormalFineMeasure hAC U k A

/-- **Source:** Jech, Chapter 10, measurability underlying Definition 10.24, p. 136.
**Statement:** An infinite cardinal admitting a fine measure on its own small-subset space is regular.
**Proof:** A short cover of a singular cardinal by small sets gives a small family of large cones with empty intersection.
**Formalization:** The covering graph, its family of cones, and their intersection are internal sets. -/
theorem IsFineMeasure.regular_self {hAC : AxiomOfChoice V} {U k : V} (hU : IsFineMeasure hAC U k k)
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) : IsRegularCardinal k := by
  rcases infinite_cardinal_regular_or_singular hk hω with hr | hs
  · exact hr
  obtain ⟨l, hl, hlk, F, hF⟩ := (singular_iff_small_cover hk hω).mp hs
  let C := fun i => smallSubsetCone hAC k k (value F i)
  let H := image C l
  have hHU : H ⊆ˢ U := by
    intro X hX
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hX
    apply hU.cone_mem hk
    have hcard := (cardinality_lt_iff hAC).mpr (hF.2.2 i hi)
    rw [cardinality_of_cardinal hAC hk] at hcard
    exact (mem_smallCardinalSubsets hAC).mpr ⟨mem_power.mp (function_value_mem hF.1 hi), hcard⟩
  have hsmall : CardinalLT H k := smallSubsets_image_small hAC
    ((cardinalLT_iff_mem_of_cardinals hl hk).mpr hlk) C
  have hlarge := hU.small_inter_mem hHU hsmall
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr (hU.member_ne_empty hlarge)
  have hx' := mem_familyInter.mp hx
  have hfill : k ⊆ˢ x := by
    intro a ha
    obtain ⟨A, hA, haa⟩ := mem_sUnion.mp (hF.2.1.symm ▸ ha)
    obtain ⟨i, hip⟩ := mem_ran.mp hA
    have hi : i ∈ˢ l := hF.1.2.1 ▸ mem_dom.mpr ⟨A, hip⟩
    have hcone : x ∈ˢ C i := hx'.2 _ (mem_image.mpr ⟨i, hi, rfl⟩)
    exact ((mem_smallSubsetCone hAC).mp hcone).2 a ((value_eq_of_pair hF.1.1 hip).symm ▸ haa)
  have hxsmall := ((mem_smallCardinalSubsets hAC).mp hx'.1).2
  have hlt : CardinalLT x k := (cardinality_lt_iff hAC).mp ((cardinality_of_cardinal hAC hk).symm ▸ hxsmall)
  exact ((cardinalLT_iff.mp hlt).2 (cardinalLE_of_subset hfill)).elim

/-- **Source:** Jech, Chapter 10, projection to a cardinal underlying Definition 10.24, p. 136.
**Definition:** The supremum graph assigns each small subset of the ordinal its ordinal union.
**Rationale:** This projection allows a fine measure to induce an ordinary measure on the ordinal.
**Formalization:** The graph is defined on the actual small-subset carrier and uses internal Union. -/
noncomputable def smallSubsetSupremumGraph (hAC : AxiomOfChoice V) (k : V) : V :=
  graph (smallCardinalSubsets hAC k k) sUnion

/-- **Source:** Jech, Chapter 10, projection to a cardinal underlying Definition 10.24, p. 136.
**Statement:** For a regular infinite cardinal the supremum graph is a function from its small-subset carrier to the cardinal.
**Proof:** Every such subset is bounded because its size is below the ordinal's cofinality.
**Formalization:** The same graph includes the empty subset with supremum zero. -/
theorem smallSubsetSupremumGraph_function {hAC : AxiomOfChoice V} {k : V} (hk : IsRegularCardinal k) :
    IsFunctionFrom (smallSubsetSupremumGraph hAC k) (smallCardinalSubsets hAC k k) k := by
  have hlim := infinite_cardinal_isLimit hk.1 ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  have hne := ne_empty_of_mem (hk.2.1 _ empty_mem_omega)
  apply graph_isFunctionFrom
  intro x hx
  have hxs := (mem_smallCardinalSubsets hAC).mp hx
  have hlt : CardinalLT x k := (cardinality_lt_iff hAC).mp ((cardinality_of_cardinal hAC hk.1).symm ▸ hxs.2)
  exact (small_subset_bounded hlim hne hxs.1 (hk.2.2.symm ▸ hlt)).2

/-- **Source:** Jech, Chapter 10, measurability underlying Definition 10.24, p. 136.
**Statement:** The supremum pushforward of a fine measure on the small-subset space of an infinite cardinal is a cardinal measure.
**Proof:** Fineness gives a large cone containing the successor of each ordinal. This cone avoids the fibre at that ordinal and prevents the pushforward from concentrating at a point.
**Formalization:** The pushforward is the actual inverse-image ultrafilter family, and completeness is transported along the supremum graph. -/
theorem IsFineMeasure.supremum_pushforward {hAC : AxiomOfChoice V} {U k : V} (hU : IsFineMeasure hAC U k k)
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) :
    IsCardinalMeasure (pushforwardFilter (smallSubsetSupremumGraph hAC k) U k) k := by
  let j := smallSubsetSupremumGraph hAC k
  have hr := hU.regular_self hk hω
  have hj := smallSubsetSupremumGraph_function (hAC := hAC) hr
  have hu := exercise_7_5 hU.toIsUltrafilterOn hj
  have hc := kappaCompleteFilter_pushforward hk hU.toIsKappaCompleteFilterOn hj
  refine ⟨hu, hc.small_inter_mem, ?_⟩
  intro hp
  obtain ⟨a, ha, he⟩ := hu.principal_iff_point.mp hp
  have hs : sing a ⊆ˢ k := fun x hx => (mem_sing.mp hx).symm ▸ ha
  have hsing : sing a ∈ˢ pushforwardFilter j U k := he.symm ▸ mem_principalFilter.mpr ⟨hs, Subset.refl _⟩
  have hpre := (mem_pushforwardFilter.mp hsing).2
  have hlim := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.ordinal).mpr hω)
  have hcone := hU.fine (vsucc a) (hlim.succ_mem ha)
  have hinter := hU.inter_mem hcone hpre
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr (hU.member_ne_empty hinter)
  obtain ⟨hxc, hxp⟩ := mem_inter.mp hx
  have hx' := (mem_smallSubsetCone hAC).mp hxc
  have hax : vsucc a ∈ˢ x := hx'.2 _ (mem_sing.mpr rfl)
  have haU : a ∈ˢ sUnion x := mem_sUnion.mpr ⟨vsucc a, hax, self_mem_vsucc a⟩
  have hjx : value j x = sUnion x := value_graph_on _ _ hx'.1
  have hva : value j x = a := mem_sing.mp ((preimage_mem_iff hj).mp hxp).2
  rw [← hjx, hva] at haU
  exact (hk.ordinal.mem ha).not_mem_self haU

/-- **Source:** Jech, Chapter 10, measurability consequence of Definition 10.24, p. 136.
**Statement:** Every supercompact cardinal is measurable.
**Proof:** Apply its normal fine measure hypothesis to the cardinal itself and use the fine measure's supremum pushforward.
**Formalization:** The proof constructs the witnessing cardinal measure on the original cardinal. -/
theorem IsSupercompactCardinal.measurable {hAC : AxiomOfChoice V} {k : V} (hk : IsSupercompactCardinal hAC k) :
    IsMeasurableCardinal k := by
  obtain ⟨U, hU⟩ := hk.2.2 k (CardinalLE.refl k)
  exact ⟨hk.1, hk.2.1, _, hU.toIsFineMeasure.supremum_pushforward hk.1 (hk.1.ordinal.subset_of_mem hk.2.1)⟩

/-- **Source:** Jech, Chapter 10, comparison of Definitions 10.23 and 10.24, p.136.
**Statement:** Every supercompact cardinal is strongly compact.
**Proof:** Use its normal fine measures as fine measures and apply the filter-extension construction.
**Formalization:** The conclusion extends every complete filter on its original carrier. -/
theorem IsSupercompactCardinal.stronglyCompact {hAC : AxiomOfChoice V} {k : V}
    (hk : IsSupercompactCardinal hAC k) : IsStronglyCompactCardinal k := by
  apply stronglyCompact_of_fineMeasures hAC hk.1 hk.2.1
  intro A hA
  obtain ⟨U, hU⟩ := hk.2.2 A hA
  exact ⟨U, hU.toIsFineMeasure⟩

end Jech.Chapter10
