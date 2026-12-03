import Jech.Chapter07.BooleanSaturationCofinality
import Jech.Chapter05.SingularCardinalSums

/-!
# The saturation cardinal is regular

## Theorem 7.15

**Statement.** If $B$ is an infinite complete Boolean algebra,
then $\operatorname{sat}(B)$ is a regular uncountable cardinal.
The internal Axiom of Choice is explicit in the proof.

Uncountability was established using an actual countably
infinite antichain. For regularity, suppose the least chain
condition cardinal $\kappa$ were singular. Choose a partition
$T$ of stable positive parts. The preceding counting theorem
shows that their relative saturation values have supremum
$\kappa$. Two constructions rule this out.

### A stable part with singular saturation

<details class="proof" markdown="1">
<summary>Proof of the stable-part obstruction, corresponding to Case I</summary>

Let a stable part $a$ have singular saturation $\kappa$.
Choose an antichain below $a$ of size $\operatorname{cf}\kappa$
and enumerate it as $\langle u_i:i<\operatorname{cf}\kappa\rangle$.
Every $u_i$ still has relative saturation $\kappa$, by
stability. Chapter 5 supplies an actual cardinal-valued family
of smaller cardinals with index $\operatorname{cf}\kappa$
whose tagged cardinal sum is $\kappa$.

For each $i$, choose an antichain below $u_i$ at least as
large as that cardinal value. Finite and zero values are
handled by a countably infinite antichain, available because
$\kappa>\omega$. The union of these refinements is an
antichain below $a$. The indexed-sum injection proves that
its size is at least $\kappa$, contradicting the defining
chain condition. All these are actual internal graph and set
constructions; the simultaneous choices are bounded by
$\mathcal P(B)$.

</details>

### Cofinally many smaller relative values

The second case uses the same refinements, but chooses their
parents from the original stable partition. We will enumerate
the cofinal set of relative saturation cardinals in increasing
order. A parent with the value at a successor position can
support an antichain of the preceding position's cardinality.
Successor values are distinct, so the chosen parents are
distinct. The preceding values remain cofinal, and their
tagged sum therefore contains an injection from $\kappa$.

This realizes the source's requirement to choose distinct
parents with sufficiently large relative saturation. Using
the increasing enumeration of the actual value set makes
the distinctness automatic, in place of a separate avoidance
recursion.
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, Theorem 7.15, Case I, p.84.
**Statement:** A stable positive element cannot have a singular relative saturation cardinal.
**Proof:** Split it into cofinality many positive parents, refine each parent by a sufficiently large antichain, and inject an actual cofinality-indexed cardinal sum into the resulting antichain union.
**Formalization:** Every family and enumeration is an actual internal set or function graph, including finite cardinal fibres of the supplied sum.
**Axiom note:** AC selects the refinements and their cardinal injections simultaneously. -/
theorem IsStableBooleanElement.saturation_not_singular {a : V} (ha : IsStableBooleanElement hB a)
    (hAC : AxiomOfChoice V) : ¬ IsSingularCardinal (booleanRelativeSaturation hB a) := by
  intro hs
  let k := booleanRelativeSaturation hB a
  have hk : IsCardinal k := hs.1
  have hlim := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.ordinal).mpr hs.2.1)
  have hkn : k ≠ empty := ne_empty_of_mem (singularCardinal_omega_lt hs)
  have hcf := cofinality_isCardinal hlim hkn
  have hcfω := (cofinality_regular hlim hkn).2.1
  obtain ⟨W, hW, hWa, hWcf⟩ := booleanRelativeSaturation_below_antichain
    ha.1 ha.2.1 hcf hcfω hs.2.2
  obtain ⟨U, hU⟩ := hWcf.symm
  have hUB : IsFunctionFrom U (cofinality k) B :=
    ⟨hU.1.1, hU.1.2.1, Subset.trans hU.1.2.2 hW.subset⟩
  have hparent : ∀ i, i ∈ˢ cofinality k →
      booleanRelativeSaturation hB (value U i) = k := by
    intro i hi
    have hui := function_value_mem hU.1 hi
    exact ha.2.2 _ (hW.subset _ hui) (hW.ne_zero hui) (hWa _ hui)
  have hdis : ∀ i, i ∈ˢ cofinality k → ∀ j, j ∈ˢ cofinality k → i ≠ j →
      meet (value U i) (value U j) = zero := by
    intro i hi j hj hn
    apply hW.2 _ (function_value_mem hU.1 hi) _ (function_value_mem hU.1 hj)
    intro he
    exact hn ((show IsInjectionFrom U (cofinality k) W from ⟨hU.1, hU.2.1⟩).value_injective hi hj he)
  obtain ⟨F, hF, hFcard, hsum⟩ := cardinal_eq_cofinality_indexedSum hAC hk hs.2.1
  obtain ⟨D, _, hD⟩ := hAC.select (cofinality k) (power B)
    (fun i Z => IsBooleanAntichain hB Z ∧
      (∀ x, x ∈ˢ Z → BooleanLE zero meet neg x (value U i)) ∧ CardinalLE (value F i) Z) (by
    intro i hi
    have hui := function_value_mem hU.1 hi
    have hωi : omega ∈ˢ booleanRelativeSaturation hB (value U i) := by
      rw [hparent i hi]
      exact singularCardinal_omega_lt hs
    have hki : value F i ∈ˢ booleanRelativeSaturation hB (value U i) := by
      rw [hparent i hi]
      exact function_value_mem hF hi
    obtain ⟨Z, hZ, hbelow, hcard⟩ := booleanRelativeSaturation_below_antichain_bound
      (hW.subset _ hui) (hW.ne_zero hui) (hFcard i hi) hωi hki
    exact ⟨Z, mem_power.mpr hZ.subset, hZ, hbelow, hcard⟩)
  have hanti := (booleanAntichain_union_refinements hUB hdis
    (fun i hi => (hD i hi).1) (fun i hi => (hD i hi).2.1)).1
  have hsumle := booleanAntichain_refinement_sum_le hAC hUB hdis
    (fun i hi => (hD i hi).1) (fun i hi => (hD i hi).2.1) (fun i hi => (hD i hi).2.2)
  have heq : EquinumerousSets (indexedSum (cofinality k) F) k := by
    have hh := cardinality_equinumerous hAC (indexedSum (cofinality k) F)
    change EquinumerousSets (indexedSum (cofinality k) F) (indexedCardinalSum hAC (cofinality k) F) at hh
    rwa [hsum] at hh
  have hsize : CardinalLE k (indexedUnion (cofinality k) D) := heq.symm.cardinalLE.trans hsumle
  have hrel := hanti.to_relative ha.1 ha.2.1 (by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_indexedUnion.mp hx
    exact hB.le_trans ((hD i hi).1.subset x hxi) (function_value_mem hUB hi) ha.1
      ((hD i hi).2.1 x hxi) (hWa _ (function_value_mem hU.1 hi)))
  have hcc := (booleanSaturationCardinal_spec (relativeBooleanAlgebra_isBoolean (hB := hB) ha.1 ha.2.1)).2.2.1
  rw [← booleanRelativeSaturation_eq ha.1 ha.2.1] at hcc
  exact hcc _ hrel hsize

/-- **Source:** Jech, Chapter 7, stable parts in the two cases of Theorem 7.15, pp.84–85.
**Statement:** Every stable positive part has a regular relative saturation cardinal under AC.
**Proof:** It is an infinite cardinal, and the singular alternative has just been excluded by the actual refinement construction.
**Formalization:** Includes relative saturation omega, which is regular; uncountability is a separate ambient conclusion for infinite complete algebras. -/
theorem IsStableBooleanElement.saturation_regular {a : V} (ha : IsStableBooleanElement hB a)
    (hAC : AxiomOfChoice V) : IsRegularCardinal (booleanRelativeSaturation hB a) := by
  have hk := booleanRelativeSaturation_cardinal hB a
  exact (infinite_cardinal_regular_or_singular hk.1 hk.2).elim id
    (fun hs => (ha.saturation_not_singular hAC hs).elim)

/-!
<details class="proof" markdown="1">
<summary>Proof of the cofinal-parent obstruction, corresponding to Case II</summary>

Let $C$ be the set of relative saturation values on the
given antichain of parents, all strictly below $\kappa$,
with $\bigcup C=\kappa$. Use the inverse of its ordinal
order-type map to enumerate $C$ increasingly. Its domain
$\delta$ is a nonzero limit ordinal: strictness and
cofinality rule out a last position.

For each $i<\delta$, choose a parent whose relative
saturation is the value at $i+1$. It supports an antichain
of size equal to the value at $i$. If two selected parents
were equal, their relative values would agree, and injectivity
of the increasing enumeration would give $i+1=j+1$, hence
$i=j$. Thus the parent family is pairwise disjoint.

Select the refinements simultaneously. Their union is an
antichain, and it receives an injection from the tagged sum
of the enumerated cardinal values. Their ordinary union is
$\kappa$; the established union-to-tagged-sum injection
therefore gives an injection from $\kappa$ into this
antichain. This contradicts the $\kappa$-chain condition.

For the final argument, choose the stable partition. Each
relative saturation is regular by the stable-part obstruction.
If ambient saturation were singular, none of those regular
values could equal it. The preceding supremum theorem makes
them cofinal below it, and the cofinal-parent obstruction gives
the contradiction. This proves regularity for the standard
antichain saturation convention. Combining it with the proved
uncountability gives exactly Theorem 7.15 for infinite complete
algebras, where the partition and antichain definitions agree.

</details>
-/

/-- **Source:** Jech, Chapter 7, Theorem 7.15, Case II, p.85.
**Statement:** If the relative saturation values of an antichain are strictly below a nonzero ordinal and cofinal in it, the algebra has an antichain at least as large as that ordinal.
**Proof:** Increasingly enumerate the actual value set, choose parents at successor positions, and refine each with the preceding cardinal size. Distinct successor values force distinct parents, and the actual cofinal tagged sum injects into their union.
**Formalization:** Provides the antichain and internal injection, implementing the source's distinct-parent construction by canonical order-type enumeration instead of a separate avoidance recursion.
**Axiom note:** AC selects the parents, refinements, and fibre injections simultaneously. -/
theorem cofinal_relativeSaturation_antichain (hAC : AxiomOfChoice V) {T k : V}
    (hT : IsBooleanAntichain hB T) (hk : IsOrdinal k) (hkn : k ≠ empty)
    (hsmall : ∀ t, t ∈ˢ T → booleanRelativeSaturation hB t ∈ˢ k)
    (hcofinal : booleanPartitionSaturationSup hB T = k) :
    ∃ W, IsBooleanAntichain hB W ∧ CardinalLE k W := by
  let C := image (booleanRelativeSaturation hB) T
  have hC : C ⊆ˢ k := by
    intro c hc
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hc
    exact hsmall t ht
  have hCW := hk.wellOrder.mono hC
  let d := orderType Mem C
  let E := Jech.Chapter01.inverse (orderTypeMap Mem C)
  have hd : IsOrdinal d := orderType_isOrdinal hCW
  have hE : IsOrderIsomorphism Mem Mem d C E := (orderTypeMap_isomorphism hCW).inverse
  have hEk : IsFunctionFrom E d k := ⟨hE.1.1.1, hE.1.1.2.1, Subset.trans hE.1.1.2.2 hC⟩
  have hEc : IsCofinalMap E d k := by
    refine ⟨hEk, ?_⟩
    change sUnion (ran E) = k
    rw [hE.1.2.2]
    exact hcofinal
  have hdl := strict_cofinalMap_domain_limit hk hkn hd hEc hE.orderPreserving.2
  obtain ⟨U, hU, hrep⟩ := hAC.select d T
    (fun i t => booleanRelativeSaturation hB t = value E (vsucc i)) (by
    intro i hi
    obtain ⟨t, ht, he⟩ := mem_image.mp (function_value_mem hE.1.1 (hdl.1.succ_mem hi))
    exact ⟨t, ht, he.symm⟩)
  have hUB : IsFunctionFrom U d B := ⟨hU.1, hU.2.1, Subset.trans hU.2.2 hT.subset⟩
  have hUinj : ∀ i j, i ∈ˢ d → j ∈ˢ d → value U i = value U j → i = j := by
    intro i j hi hj he
    have hvals : value E (vsucc i) = value E (vsucc j) :=
      (hrep i hi).symm.trans ((congrArg (booleanRelativeSaturation hB) he).trans (hrep j hj))
    have hsucc := (show IsInjectionFrom E d C from ⟨hE.1.1, hE.1.2.1⟩).value_injective
      (hdl.1.succ_mem hi) (hdl.1.succ_mem hj) hvals
    have hu := congrArg sUnion hsucc
    rwa [(hd.mem hi).union_succ, (hd.mem hj).union_succ] at hu
  have hdis : ∀ i, i ∈ˢ d → ∀ j, j ∈ˢ d → i ≠ j → meet (value U i) (value U j) = zero := by
    intro i hi j hj hn
    exact hT.2 _ (function_value_mem hU hi) _ (function_value_mem hU hj)
      (fun he => hn (hUinj i j hi hj he))
  obtain ⟨D, _, hD⟩ := hAC.select d (power B)
    (fun i Z => IsBooleanAntichain hB Z ∧
      (∀ x, x ∈ˢ Z → BooleanLE zero meet neg x (value U i)) ∧ CardinalLE (value E i) Z) (by
    intro i hi
    have hui := function_value_mem hU hi
    have hki : value E i ∈ˢ booleanRelativeSaturation hB (value U i) := by
      rw [hrep i hi]
      exact hE.orderPreserving.2 i hi (vsucc i) (hdl.1.succ_mem hi) (self_mem_vsucc i)
    have hci : IsCardinal (value E i) ∧ omega ⊆ˢ value E i := by
      obtain ⟨t, _, he⟩ := mem_image.mp (function_value_mem hE.1.1 hi)
      exact he.symm ▸ booleanRelativeSaturation_cardinal hB t
    obtain ⟨Z, hZ, hbelow, hcard⟩ := booleanRelativeSaturation_below_antichain
      (hT.subset _ hui) (hT.ne_zero hui) hci.1 hci.2 hki
    exact ⟨Z, mem_power.mpr hZ.subset, hZ, hbelow, hcard.symm.cardinalLE⟩)
  have hanti := (booleanAntichain_union_refinements hUB hdis
    (fun i hi => (hD i hi).1) (fun i hi => (hD i hi).2.1)).1
  have hsumle := booleanAntichain_refinement_sum_le hAC hUB hdis
    (fun i hi => (hD i hi).1) (fun i hi => (hD i hi).2.1) (fun i hi => (hD i hi).2.2)
  have hlower := indexedUnion_cardinalLE_sum hAC d E
  rw [indexedUnion_of_cofinalMap hEc] at hlower
  exact ⟨indexedUnion d D, hanti, hlower.trans hsumle⟩

/-- **Source:** Jech, Chapter 7, regularity argument of Theorem 7.15, pp.84–85.
**Statement:** Under AC the least infinite antichain chain-condition cardinal of a Boolean algebra is regular.
**Proof:** A singular ambient bound has a stable partition with cofinal smaller relative values; stable values are regular and the cofinal-parent construction produces a forbidden ambient antichain.
**Formalization:** Uses actual stable partitions, ordinal value images, internal enumerations and refinement families. Completeness is not needed for this stronger antichain-convention form.
**Axiom note:** All maximal-antichain and simultaneous selection uses are carried by the explicit AC premise. -/
theorem booleanSaturationCardinal_regular (hB : IsBooleanAlgebraOn B zero one join meet neg)
    (hAC : AxiomOfChoice V) : IsRegularCardinal (booleanSaturationCardinal hB) := by
  have hk := booleanSaturationCardinal_spec hB
  rcases infinite_cardinal_regular_or_singular hk.1 hk.2.1 with hr | hs
  · exact hr
  · obtain ⟨T, hT, hstable⟩ := stableBooleanElements_partition hB hAC
    have hsup := singular_partition_saturation_sup hAC hT hs
    have hsmall : ∀ t, t ∈ˢ T → booleanRelativeSaturation hB t ∈ˢ booleanSaturationCardinal hB := by
      intro t ht
      have hst := mem_booleanStableElements.mp (hstable t ht)
      have hreg := hst.saturation_regular hAC
      apply hreg.1.ordinal.mem_of_subset_of_ne hk.1.ordinal
        (booleanRelativeSaturation_le (hT.1.subset t ht) (hT.1.ne_zero ht))
      intro he
      have hkr : IsRegularCardinal (booleanSaturationCardinal hB) := he ▸ hreg
      have hh := hs.2.2
      rw [hkr.2.2] at hh
      exact hk.1.ordinal.not_mem_self hh
    obtain ⟨W, hW, hsize⟩ := cofinal_relativeSaturation_antichain hAC hT.1 hk.1.ordinal
      (ne_empty_of_mem (singularCardinal_omega_lt hs)) hsmall hsup
    exact (hk.2.2.1 W hW hsize).elim

/-- **Source:** Jech, Chapter 7, Theorem 7.15, pp.84–85.
**Statement:** Under AC the saturation cardinal of an infinite complete Boolean algebra is a regular uncountable cardinal.
**Proof:** Combine the checked stable-part regularity proof with the actual countably infinite antichain establishing uncountability.
**Formalization:** Gives the exact source conclusion for the actual least saturation ordinal; completeness also justifies the previously proved equivalence with the source partition convention.
**Axiom note:** AC is explicit throughout the antichain selections and cardinal comparisons. -/
theorem theorem_7_15 (hAC : AxiomOfChoice V) (hc : IsCompleteBooleanAlgebra hB) (hinf : InfiniteSet B) :
    IsRegularCardinal (booleanSaturationCardinal hB) ∧ omega ∈ˢ booleanSaturationCardinal hB :=
  ⟨booleanSaturationCardinal_regular hB hAC, booleanSaturationCardinal_uncountable hAC hc hinf⟩

end Jech.Chapter07
