import Jech.Chapter08.SilverFamilies
import Jech.Chapter08.NormalFilters
import Jech.Chapter07.Ultrafilters
import Jech.Chapter05.InitialSegmentBounds

/-!
# The successor bound for almost disjoint products

## Counting restrictions whose domains vary

Lemma 8.15 allows the product fibre at coordinate $i$ to have
size at most $\kappa_i^+$, instead of $\kappa_i$. Its
conclusion correspondingly becomes $|F|\leq\kappa^+$.
The proof orders the family with an ultrafilter and shows that
every strict initial segment has size at most $\kappa$.

There is a counting detail to make explicit. Different functions
may lie below a fixed function on different stationary sets.
Group them by a witnessing stationary domain $T$. Within each
group the same local fibre bounds apply, so the previous
stationary-restriction count bounds the group by $\kappa$.
There are at most $2^\lambda\leq\kappa$ possible domains.
The union of the groups therefore still has size at most
$\kappa$. Both the groups and their image family are actual
sets in the formal proof.

<details class="proof" markdown="1">
<summary>Counting the varying-domain family</summary>

For each $T\subseteq\lambda$, form the group of functions
whose coded values belong to the given small fibres on $T$,
and require $T$ to be stationary and included in the good
coordinate set. An empty group needs no witnesses. From a
nonempty group, those shared properties follow from any member.
Select coordinate injections for this fixed $T$ and apply the
previous bounded-restriction argument to the group.

Every original family member belongs to at least one group by
its witnessing domain. The group family is an image of
$\mathcal P(\lambda)$, and the binary-power estimate bounds
its size. Apply the infinite-cardinal union theorem to the
actual union of groups.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, varying stationary domains in the proof of Lemma 8.15, p.99.
**Statement:** An eventually different family still has size at most k when each member satisfies the same local small-fibre bounds on its own stationary subset of the good coordinates.
**Proof:** Group by the actual stationary restriction domain, bound each group by the stationary-record argument, and take a union of at most k groups.
**Formalization:** Allows injective coordinate coding of arbitrary original values and explicitly proves the suppressed varying-domain union step. -/
theorem silver_stationary_partial_family_bound (hAC : AxiomOfChoice V)
    {l K k A F S : V} (hl : IsRegularCardinal l) (hu : (omega : V) ∈ˢ l)
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (hK : IsNormalCardinalSequence K l k)
    (hp : ∀ i, i ∈ˢ l → cardinalPow hAC (value K i) l ⊆ˢ k)
    (hdiff : IsEventuallyDifferentFamily l F) (E : V → V → V)
    (hinj : ∀ i, i ∈ˢ S → ∀ f, f ∈ˢ F → ∀ g, g ∈ˢ F →
      E f i = E g i → value f i = value g i)
    (hA : ∀ i, i ∈ˢ S → CardinalLE (value A i) (value K i))
    (hcover : ∀ f, f ∈ˢ F → ∃ T, IsStationary l T ∧ T ⊆ˢ S ∧
      ∀ i, i ∈ˢ T → E f i ∈ˢ value A i) : CardinalLE F k := by
  classical
  let M := fun T => sep F (fun f => IsStationary l T ∧ T ⊆ˢ S ∧
    ∀ i, i ∈ˢ T → E f i ∈ˢ value A i)
  have hbin := hK.binary_power_le hAC hk hω hp
  have hdomains : CardinalLE (power l) k := by
    apply (cardinality_equinumerous hAC (power l)).cardinalLE.trans
    apply cardinalLE_of_subset
    rwa [continuum_eq_cardinality_power] at hbin
  have hgroups : ∀ T, T ∈ˢ power l → CardinalLE (M T) k := by
    intro T _
    by_cases hzero : M T = empty
    · rw [hzero]
      exact cardinalLE_of_subset (empty_subset k)
    obtain ⟨f₀, hf₀⟩ := nonempty_iff_ne_empty.mpr hzero
    have hdata := (mem_sep.mp hf₀).2
    have hT : IsStationary l T := hdata.1
    have hTS : T ⊆ˢ S := hdata.2.1
    obtain ⟨B, _, hB⟩ := choose_fibre_injections hAC
      (show ∀ i, i ∈ˢ T → CardinalLE (value A i) (value K i) from
        fun i hi => hA i (hTS i hi))
    let D := fun f i => value (value B i) (E f i)
    have hd : IsEventuallyDifferentFamily l (M T) :=
      fun f hf g hg hne => hdiff f (mem_sep.mp hf).1 g (mem_sep.mp hg).1 hne
    apply stationary_bounded_restrictions_cardinalLE hAC (S := T) hK.cofinal.2.1 hk hω
      (cardinalLE_of_subset (hK.index_le hk.ordinal)) (hK.binary_power_le hAC hk hω hp) hp
      (fun i hi => (hK.cardinal i hi).ordinal) hd D
    · intro i hi f hf g hg he
      apply hinj i (hTS i hi) f (mem_sep.mp hf).1 g (mem_sep.mp hg).1
      exact (hB i hi).value_injective ((mem_sep.mp hf).2.2.2 i hi)
        ((mem_sep.mp hg).2.2.2 i hi) he
    · intro f hf
      apply stationary_bounded_on_normal_cardinals hAC hl hu hK hT (D f)
      intro i hi
      exact function_value_mem (hB i hi).1 ((mem_sep.mp hf).2.2.2 i hi)
  have hunion : CardinalLE (sUnion (image M (power l))) k := by
    apply union_cardinalLE_infinite hAC hk hω
    · exact ((cardinality_le_iff hAC).mp (cardinality_image_le hAC (power l) M)).trans hdomains
    · intro X hX
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hX
      exact hgroups T hT
  apply (cardinalLE_of_subset ?_).trans hunion
  intro f hf
  obtain ⟨T, hT, hTS, hvalues⟩ := hcover f hf
  exact mem_sUnion.mpr ⟨M T, mem_image.mpr ⟨T, mem_power.mpr hT.subset, rfl⟩,
    mem_sep.mpr ⟨hf, hT, hTS, hvalues⟩⟩

/-!
## Choose an ultrafilter which sees the good coordinates

An ultrafilter extending the club filter has only stationary
members. For the local fibre bounds, it must also contain the
stationary good-coordinate set $S$. This is possible: adjoining
$S$ to the club filter preserves the finite intersection
property, because every club meets $S$. The ultrafilter extension
theorem then supplies the desired internal ultrafilter.

Keeping $S$ in the ultrafilter makes the phrase “we may assume
the fibres are bounded” precise even when the source only gives
that bound on a stationary set. Outside $S$ no ordinal recoding
or comparison is required.

<details class="proof" markdown="1">
<summary>The filter and its stationary members</summary>

If an ultrafilter member were nonstationary, a club would avoid
it. That club is another filter member, contradicting properness
of their intersection. To adjoin $S$, observe that its complement
cannot contain a club. The proved filter-adjunction criterion
therefore gives finite consistency, and explicit AC extends the
generated filter to an ultrafilter containing both requirements.

</details>
-/

/-- **Source:** Jech, Chapter 8, stationary members of a club-extending ultrafilter, p.99.
**Statement:** Every member of a proper filter containing the club filter is stationary.
**Proof:** Intersect it with each included club and use properness for a point in the intersection.
**Formalization:** The stronger proper-filter scope avoids any unnecessary ultrafilter or Choice premise. -/
theorem filter_member_stationary {U l S : V}
    (hU : IsFilterOn U l) (hclubs : clubFilter l ⊆ˢ U) (hS : S ∈ˢ U) :
    IsStationary l S := by
  refine ⟨hU.mem_subset hS, ?_⟩
  intro C hC
  have hCU := hclubs C (mem_clubFilter.mpr ⟨hC.subset, C, hC, Subset.refl C⟩)
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr (hU.member_ne_empty (hU.inter_mem hS hCU))
  exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩

/-- **Source:** Jech, Chapter 8, ultrafilter choice in Lemma 8.15, p.99.
**Statement:** A stationary set belongs to some ultrafilter extending the club filter under AC.
**Proof:** Its complement contains no club, so adjoining it is finitely consistent; extend the resulting family to an ultrafilter.
**Formalization:** Retains the stationary good-coordinate set as an explicit ultrafilter member, which is required when local fibre bounds hold only there. -/
theorem ultrafilter_extending_clubs_and_stationary (hAC : AxiomOfChoice V) {l S : V}
    (hl : IsRegularCardinal l) (hu : (omega : V) ∈ˢ l) (hS : IsStationary l S) :
    ∃ U, IsUltrafilterOn U l ∧ clubFilter l ⊆ˢ U ∧ S ∈ˢ U := by
  have hn : ¬ diff l S ∈ˢ clubFilter l := by
    intro h
    obtain ⟨_, C, hC, hCS⟩ := mem_clubFilter.mp h
    obtain ⟨x, hx, hxC⟩ := hS.meets C hC
    exact (mem_diff.mp (hCS x hxC)).2 hx
  obtain ⟨U, hU, hinc⟩ := ultrafilter_of_finiteIntersectionProperty hAC
    ((clubFilter_isFilter hl hu).adjoin_finiteIntersectionProperty hS.subset hn)
  exact ⟨U, hU, fun C hC => hinc C (mem_binUnion.mpr (Or.inl hC)),
    hinc S (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)))⟩

/-- **Source:** Jech, Chapter 8, comparison set in equation (8.10), p.99.
**Definition:** The coordinate comparison set consists of good coordinates where the first coded ordinal value is smaller.
**Rationale:** An ultrafilter will decide which direction of comparison holds on a large coordinate set.
**Formalization:** Separation produces an actual subset of the good-coordinate carrier. -/
noncomputable def ordinalComparisonSet (S : V) (E : V → V → V) (f g : V) : V :=
  sep S (fun i => E f i ∈ˢ E g i)

/-- **Source:** Jech, Chapter 8, equation (8.10), p.99.
**Definition:** One family member is smaller modulo the ultrafilter when its coordinate comparison set belongs to that ultrafilter.
**Rationale:** Supplies the source's ordering of the almost disjoint family.
**Formalization:** The relation is interpreted on the actual original family, with explicit faithful coordinate coding. -/
def UltrafilterFunctionLT (U S : V) (E : V → V → V) (f g : V) : Prop :=
  ordinalComparisonSet S E f g ∈ˢ U

/-- **Source:** Jech, Chapter 8, linearity after equation (8.10), p.99.
**Statement:** A club-extending ultrafilter containing the good-coordinate set linearly orders an eventually different family by faithful ordinal coordinate codes.
**Proof:** Filter intersections prove transitivity; eventual difference excludes coded equality on a filter tail, so ultrafilter decisions and ordinal trichotomy give comparability.
**Formalization:** Proves all strict linear-order fields on the actual family without assuming the ultrafilter is complete. -/
theorem ultrafilterFunctionLT_linear {l U S F : V} (hl : IsLimitOrdinal l)
    (hU : IsUltrafilterOn U l) (hclubs : clubFilter l ⊆ˢ U) (hS : S ∈ˢ U)
    (hdiff : IsEventuallyDifferentFamily l F) (E : V → V → V)
    (hord : ∀ i, i ∈ˢ S → ∀ f, f ∈ˢ F → IsOrdinal (E f i))
    (hinj : ∀ i, i ∈ˢ S → ∀ f, f ∈ˢ F → ∀ g, g ∈ˢ F →
      E f i = E g i → value f i = value g i) :
    IsLinearOrderOn (UltrafilterFunctionLT U S E) F := by
  classical
  have hSl := hU.toIsFilterOn.mem_subset hS
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro f hf hff
    have he : ordinalComparisonSet S E f f = empty := eq_empty (by
      intro i hi
      have h := mem_sep.mp hi
      exact (hord i h.1 f hf).not_mem_self h.2)
    exact hU.empty_not_mem (he ▸ hff)
  · intro f g h hf hg hh hfg hgh
    apply hU.upwards (hU.inter_mem hfg hgh) (Subset.trans sep_subset hSl)
    intro i hi
    have hifg := mem_sep.mp (mem_inter.mp hi).1
    have high := mem_sep.mp (mem_inter.mp hi).2
    exact mem_sep.mpr ⟨hifg.1, (hord i hifg.1 h hh).transitive (E g i) (E f i) high.2 hifg.2⟩
  · intro f g hf hg
    by_cases he : f = g
    · exact Or.inr (Or.inl he)
    obtain ⟨a, ha, hneq⟩ := hdiff f hf g hg he
    have htail := hclubs (finalSegment l a)
      (mem_clubFilter.mpr ⟨sep_subset, finalSegment l a, isClub_finalSegment hl ha,
        Subset.refl _⟩)
    rcases hU.decides (Subset.trans (sep_subset : ordinalComparisonSet S E f g ⊆ˢ S) hSl) with hfg | hnot
    · exact Or.inl hfg
    · apply Or.inr
      apply Or.inr
      apply hU.upwards (hU.inter_mem (hU.inter_mem hS htail) hnot) (Subset.trans sep_subset hSl)
      intro i hi
      have hih := mem_inter.mp hi
      have hiS := (mem_inter.mp hih.1).1
      have hiT := mem_finalSegment.mp (mem_inter.mp hih.1).2
      have hifg := (mem_diff.mp hih.2).2
      refine mem_sep.mpr ⟨hiS, ?_⟩
      rcases (hord i hiS f hf).trichotomy (hord i hiS g hg) with h | heq | h
      · exact (hifg (mem_sep.mpr ⟨hiS, h⟩)).elim
      · exact (hneq i hiT.1 ((hl.1.mem hiT.1).subset_of_mem hiT.2)
          (hinj i hiS f hf g hg heq)).elim
      · exact h

/-!
## Lemma 8.15: every initial segment has the smaller bound

On the stationary good-coordinate set, recode each fibre
injectively into $\kappa_i^+$. For a fixed member $f$, a
smaller member $g$ in the ultrafilter ordering satisfies
$g(i)<f(i)$ on an ultrafilter member, hence on a stationary set.
The ordinal $f(i)<\kappa_i^+$ has cardinality at most
$\kappa_i$. Thus the varying-domain bound just proved applies
to the strict initial segment at $f$, giving size at most
$\kappa$.

The linear-order bound from Exercise 5.3 now finishes the proof:
every strict initial segment has size less than $\kappa^+$,
so the whole linearly ordered family has size at most
$\kappa^+$. This step requires only a linear order, not a
well-order or any completeness of the ultrafilter.

<details class="proof" markdown="1">
<summary>From local successor bounds to the family bound</summary>

Select one fibre injection at each good coordinate and keep the
original family as the ordered carrier. Define comparison using
the coded ordinal values. Coordinate injectivity and eventual
disagreement verify the linear-order theorem above.

For fixed $f$, use the actual graph $i\mapsto f(i)$ of its
coded values as the new fibre family. At each good coordinate,
membership below the Hartogs successor supplies an injection of
that ordinal into $\kappa_i$. A member of the strict initial
segment has values in those smaller fibres on its comparison
set with $f$. That set is a stationary ultrafilter member.
The varying-domain count bounds the whole initial segment.
Finally transport this non-strict $\kappa$ bound to a strict
$\kappa^+$ bound by Hartogs, and apply Exercise 5.3.

</details>
-/

/-- **Source:** Jech, Chapter 8, equation (8.8) in general cofinality, p.97.
**Definition:** The successor-bounded coordinates are those where the product fibre injects into the successor of the cardinal-sequence value.
**Rationale:** This is the weaker local assumption in Lemma 8.15.
**Formalization:** Uses exact internal CardinalLE comparison and the existing Hartogs cardinal successor. -/
noncomputable def successorCoordinateBoundSet (l A K : V) : V :=
  sep l (fun i => CardinalLE (value A i) (cardinalSuccessor (value K i)))

/-- **Source:** Jech, Chapter 8, successor-coordinate membership in (8.8), p.97.
**Statement:** Membership is the domain condition together with the fibre's successor-cardinal bound.
**Proof:** Expand Separation.
**Formalization:** Exposes the injection comparison used for coordinate recoding. -/
theorem mem_successorCoordinateBoundSet {l A K i : V} :
    i ∈ˢ successorCoordinateBoundSet l A K ↔
      i ∈ˢ l ∧ CardinalLE (value A i) (cardinalSuccessor (value K i)) := mem_sep

/-- **Source:** Jech, Chapter 8, Lemma 8.15 in the general form required for Lemma 8.14, pp.97–99.
**Statement:** An eventually different product family has size at most k-plus when successor coordinate bounds hold stationarily often along a normal cofinal cardinal sequence whose coordinate powers are at most k.
**Proof:** Order the original family by a club-extending ultrafilter containing the good coordinates; bound each strict initial segment by the varying-domain stationary restriction theorem, then apply the linear-order cardinal bound.
**Formalization:** Includes arbitrary set fibres, actual coordinate injection graphs, the full initial-segment family count, and the actual internal injection into the cardinal successor.
**Axiom note:** Coordinate selection, ultrafilter extension, and the cardinal counts all consume the explicit AC premise. -/
theorem silver_successor_family_bound (hAC : AxiomOfChoice V) {l K k A F : V}
    (hl : IsRegularCardinal l) (hu : (omega : V) ∈ˢ l)
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (hK : IsNormalCardinalSequence K l k)
    (hp : ∀ i, i ∈ˢ l → cardinalPow hAC (value K i) l ⊆ˢ k)
    (hF : F ⊆ˢ indexedProduct l A) (hdiff : IsEventuallyDifferentFamily l F)
    (hgood : IsStationary l (successorCoordinateBoundSet l A K)) :
    CardinalLE F (cardinalSuccessor k) := by
  let S := successorCoordinateBoundSet l A K
  let G := graph S (fun i => cardinalSuccessor (value K i))
  have hcomp : ∀ i, i ∈ˢ S → CardinalLE (value A i) (value G i) := by
    intro i hi
    rw [show value G i = cardinalSuccessor (value K i) from value_graph_on S _ hi]
    exact (mem_successorCoordinateBoundSet.mp hi).2
  obtain ⟨B, _, hBraw⟩ := choose_fibre_injections hAC hcomp
  have hB : ∀ i, i ∈ˢ S → IsInjectionFrom (value B i) (value A i)
      (cardinalSuccessor (value K i)) := by
    intro i hi
    have h := hBraw i hi
    rwa [show value G i = cardinalSuccessor (value K i) from value_graph_on S _ hi] at h
  let E := fun f i => value (value B i) (value f i)
  have hvalues : ∀ i, i ∈ˢ S → ∀ f, f ∈ˢ F → E f i ∈ˢ cardinalSuccessor (value K i) := by
    intro i hi f hf
    exact function_value_mem (hB i hi).1
      ((mem_indexedProduct.mp (hF f hf)).2.2 i (mem_successorCoordinateBoundSet.mp hi).1)
  have hord : ∀ i, i ∈ˢ S → ∀ f, f ∈ˢ F → IsOrdinal (E f i) :=
    fun i hi f hf => (cardinalSuccessor_isCardinal (value K i)).ordinal.mem (hvalues i hi f hf)
  have hinj : ∀ i, i ∈ˢ S → ∀ f, f ∈ˢ F → ∀ g, g ∈ˢ F →
      E f i = E g i → value f i = value g i := by
    intro i hi f hf g hg he
    have hil := (mem_successorCoordinateBoundSet.mp hi).1
    exact (hB i hi).value_injective ((mem_indexedProduct.mp (hF f hf)).2.2 i hil)
      ((mem_indexedProduct.mp (hF g hg)).2.2 i hil) he
  obtain ⟨U, hU, hclubs, hSU⟩ := ultrafilter_extending_clubs_and_stationary hAC hl hu hgood
  let r := UltrafilterFunctionLT U S E
  have hr : IsLinearOrderOn r F :=
    ultrafilterFunctionLT_linear hK.cofinal.2.1 hU hclubs hSU hdiff E hord hinj
  apply exercise_5_3 hAC hr (cardinalSuccessor_isCardinal k)
  intro f hf
  let P := initialSegment r F f
  let M := graph l (E f)
  have hP : CardinalLE P k := by
    have hd : IsEventuallyDifferentFamily l P :=
      fun g hg h hh hne => hdiff g (mem_initialSegment.mp hg).1 h (mem_initialSegment.mp hh).1 hne
    apply silver_stationary_partial_family_bound hAC (A := M) (S := S) hl hu hk hω hK hp hd E
    · intro i hi g hg h hh he
      exact hinj i hi g (mem_initialSegment.mp hg).1 h (mem_initialSegment.mp hh).1 he
    · intro i hi
      rw [show value M i = E f i from value_graph_on l _ (mem_successorCoordinateBoundSet.mp hi).1]
      exact (mem_hartogs_iff.mp (hvalues i hi f hf)).2
    · intro g hg
      have hc : ordinalComparisonSet S E g f ∈ˢ U := (mem_initialSegment.mp hg).2
      refine ⟨ordinalComparisonSet S E g f,
        filter_member_stationary hU.toIsFilterOn hclubs hc, sep_subset, ?_⟩
      intro i hi
      have h := mem_sep.mp hi
      rw [show value M i = E f i from value_graph_on l _ (mem_successorCoordinateBoundSet.mp h.1).1]
      exact h.2
  refine ⟨hP.trans (cardinalSuccessor_cardinalLT hk.ordinal).1, ?_⟩
  intro he
  exact hartogs_not_cardinalLE k (he.symm.cardinalLE.trans hP)

/-- **Source:** Jech, Chapter 8, general-cofinality form of Lemma 8.15, pp.97–99.
**Statement:** Under the source's strict coordinate-power hypotheses, the eventually different family has size at most the target cardinal's successor.
**Proof:** Turn strict bounds into the non-strict hypotheses of the stronger theorem just proved.
**Formalization:** Covers every regular uncountable index domain used by Lemma 8.14. -/
theorem lemma_8_15_general (hAC : AxiomOfChoice V) {l K k A F : V}
    (hl : IsRegularCardinal l) (hu : (omega : V) ∈ˢ l)
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (hK : IsNormalCardinalSequence K l k)
    (hp : ∀ i, i ∈ˢ l → cardinalPow hAC (value K i) l ∈ˢ k)
    (hF : F ⊆ˢ indexedProduct l A) (hdiff : IsEventuallyDifferentFamily l F)
    (hgood : IsStationary l (successorCoordinateBoundSet l A K)) :
    CardinalLE F (cardinalSuccessor k) :=
  silver_successor_family_bound hAC hl hu hk hω hK
    (fun i hi => hk.ordinal.subset_of_mem (hp i hi)) hF hdiff hgood

/-!
### The printed omega-one successor estimate

For $\kappa_i=\aleph_i$ on $\omega_1$, the good-coordinate
set is exactly

$$\{i<\omega_1:|A_i|\leq\aleph_{i+1}\},$$

as in (8.8). The general theorem gives
$|F|\leq\aleph_{\omega_1+1}$ under the source's power
hypothesis. The comparison relation used in the proof is (8.10)
on the faithfully recoded good coordinates; the ultrafilter
contains those coordinates, so no unspecified values outside
them affect the order or the cardinal bound.
-/

/-- **Source:** Jech, Chapter 8, Lemma 8.15 and equation (8.8), pp.97–99.
**Statement:** The source's omega-one eventually different family with stationary successor-aleph fibre bounds has size at most aleph of omega one plus one.
**Proof:** Specialize the general successor theorem to the normal aleph sequence; rewrite each cardinal successor as the next aleph.
**Formalization:** The good-coordinate set and the final successor cardinal are exactly those printed in the book. -/
theorem lemma_8_15 (hAC : AxiomOfChoice V) {A F : V}
    (hp : ∀ i, i ∈ˢ aleph (vsucc (empty : V)) →
      cardinalPow hAC (aleph i) (aleph (vsucc empty)) ∈ˢ aleph (aleph (vsucc empty)))
    (hF : F ⊆ˢ indexedProduct (aleph (vsucc empty)) A)
    (hdiff : IsEventuallyDifferentFamily (aleph (vsucc empty)) F)
    (hS : IsStationary (aleph (vsucc empty))
      (sep (aleph (vsucc empty)) (fun i => CardinalLE (value A i) (aleph (vsucc i))))) :
    CardinalLE F (aleph (vsucc (aleph (vsucc empty)))) := by
  let l : V := aleph (vsucc empty)
  have hlo : IsOrdinal l := aleph_ordinal ordinal_empty.succ
  have hll : IsLimitOrdinal l := aleph_isLimit ordinal_empty.succ
  have hln : l ≠ empty := aleph_ne_zero ordinal_empty.succ
  have hlr : IsRegularCardinal l := aleph_succ_regular hAC ordinal_empty
  have hu : (omega : V) ∈ˢ l := by
    dsimp [l]
    rw [aleph_succ ordinal_empty, aleph_zero]
    exact cardinalSuccessor_gt ordinal_omega
  have hK := normalCardinalSequence_of_normalFunction aleph_normal
    (fun _ hi => aleph_cardinal hi) hll hln
  have hpK : ∀ i, i ∈ˢ l → cardinalPow hAC (value (graph l aleph) i) l ∈ˢ aleph l := by
    intro i hi
    rw [value_graph_on l aleph hi]
    exact hp i hi
  change CardinalLE F (aleph (vsucc l))
  rw [aleph_succ hlo]
  apply lemma_8_15_general hAC hlr hu (aleph_cardinal hlo) (omega_subset_aleph hlo) hK hpK hF hdiff
  have he : successorCoordinateBoundSet l A (graph l aleph) =
      sep l (fun i => CardinalLE (value A i) (aleph (vsucc i))) := by
    apply ext
    intro i
    rw [mem_successorCoordinateBoundSet, mem_sep]
    constructor
    · rintro ⟨hi, hh⟩
      rw [value_graph_on l aleph hi, ← aleph_succ (hlo.mem hi)] at hh
      exact ⟨hi, hh⟩
    · rintro ⟨hi, hh⟩
      refine ⟨hi, ?_⟩
      rwa [value_graph_on l aleph hi, ← aleph_succ (hlo.mem hi)]
  rw [he]
  exact hS

end Jech.Chapter08
