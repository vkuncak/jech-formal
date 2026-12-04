import Jech.Chapter10.NormalMeasureConstruction

/-!
# A fixed cofinality cannot carry a normal measure

## The key argument for Lemma 10.21

Let $U$ be a normal measure on $\kappa$, and fix
$\lambda<\kappa$. A large set cannot consist entirely of
positive limit ordinals of cofinality $\lambda$.

For each such ordinal $\alpha$, choose an increasing cofinal
sequence of length $\lambda$. At any fixed coordinate, its
value is below $\alpha$. Normality therefore makes that
coordinate constant on a large subset. Intersect these large
sets for all $\lambda$ coordinates. Completeness makes the
intersection large, yet every ordinal in it is the supremum
of the very same coordinate sequence. The intersection has at
most one member, contradicting nonprincipality.

Two different selections occur. First we choose one internal
cofinal graph for every ordinal in the large set. Then we
choose one large constant fibre at every coordinate. Both
families are bounded sets and are selected with an explicit
Axiom of Choice premise. The final intersection has size
below $\kappa$ because its index set is the ordinal
$\lambda<\kappa$.

<details class="proof" markdown="1">
<summary>Proof of the fixed-cofinality obstruction</summary>

All selected cofinal sequences take values below $\kappa$,
so the internal function set $\kappa^\lambda$ bounds the
first choice family. For each coordinate $\xi<\lambda$,
form the actual value graph on the original large set. Its
values lie below their input ordinals, making it regressive.
Choose a constant whose fibre is large; a point of that fibre
shows that the constant lies below $\kappa$.

The image of $\lambda$ under the fibre assignment is a family
of fewer than $\kappa$ large sets. Intersect that family and
the original large set. At any two points of the intersection,
the selected sequence graphs have the same domain and agree
at every coordinate. Function extensionality identifies the
graphs, and their cofinality identities identify their
suprema, hence the two points themselves. Properness supplies
one point of the intersection; upward closure would then make
its singleton large, contrary to the nonprincipal measure.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07 Jech.Chapter08

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, coordinate functions in the proof of Lemma 10.21, p.135.
**Definition:** A column of a selected family of cofinal sequences is its actual coordinate-value graph on the ordinal family.
**Rationale:** Normality will make each such regressive column constant on a large set.
**Formalization:** The graph has exactly the stated family as its domain. -/
noncomputable def cofinalSequenceColumn (E F i : V) : V :=
  graph E (fun a => value (value F a) i)

/-- **Source:** Jech, Chapter 10, regressiveness of sequence coordinates in Lemma 10.21, p.135.
**Statement:** Every coordinate of cofinal sequences into their own input ordinals is regressive on the ordinal family.
**Proof:** Function typing puts the coordinate value strictly below the input ordinal.
**Formalization:** Both ordinal-valuedness and the regressive comparison are proved for the actual column graph. -/
theorem cofinalSequenceColumn_regressive {k E F l i : V} (hk : IsOrdinal k)
    (hE : E ⊆ˢ k) (hF : ∀ a, a ∈ˢ E → IsIncreasingCofinalSequence (value F a) l a)
    (hi : i ∈ˢ l) : IsRegressiveOn (cofinalSequenceColumn E F i) E := by
  refine ⟨graph_isFunction _ _, dom_graph _ _, ?_, ?_⟩
  · intro a ha
    rw [cofinalSequenceColumn, value_graph_on E _ ha]
    exact (hk.mem (hE a ha)).mem (function_value_mem (hF a ha).1.1 hi)
  · intro a ha _
    rw [cofinalSequenceColumn, value_graph_on E _ ha]
    exact function_value_mem (hF a ha).1.1 hi

/-- **Source:** Jech, Chapter 10, fixed-cofinality contradiction in Lemma 10.21, p.135.
**Statement:** A normal measure cannot contain a set of positive limit ordinals all having the same cofinality below the measured cardinal.
**Proof:** Select cofinal sequences, press down each coordinate, intersect the smaller family of constant fibres, and use function extensionality and cofinal suprema to make that large intersection a singleton.
**Formalization:** Both selected families, all coordinate graphs and the intersection are actual internal sets.
**Axiom note:** AC is explicit for the two bounded witness selections. -/
theorem normalMeasure_fixedCofinality_null (hAC : AxiomOfChoice V) {U k E l : V}
    (hk : IsCardinal k) (hU : IsNormalMeasure U k) (hl : l ∈ˢ k)
    (hE : E ⊆ˢ k)
    (hcf : ∀ a, a ∈ˢ E → IsLimitOrdinal a ∧ a ≠ empty ∧ cofinality a = l) :
    ¬ E ∈ˢ U := by
  intro hlarge
  obtain ⟨F, _, hF⟩ := hAC.select E (functionSet l k)
    (fun a s => IsIncreasingCofinalSequence s l a) (by
      intro a ha
      obtain ⟨s, hs⟩ := (cofinality_spec (hcf a ha).1 (hcf a ha).2.1).1
      rw [(hcf a ha).2.2] at hs
      have hf : IsFunctionFrom s l k :=
        ⟨hs.1.1.1, hs.1.1.2.1, Subset.trans hs.1.1.2.2 (hk.ordinal.subset_of_mem (hE a ha))⟩
      exact ⟨s, mem_functionSet.mpr hf, hs⟩)
  have hcol : ∀ i, i ∈ˢ l →
      ∃ c, c ∈ˢ k ∧ stationaryFiber (cofinalSequenceColumn E F i) E c ∈ˢ U := by
    intro i hi
    obtain ⟨c, hc⟩ := hU.regressive_fibre hk.ordinal hlarge
      (cofinalSequenceColumn_regressive hk.ordinal hE hF hi)
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr (hU.member_ne_empty hc)
    have hv := mem_stationaryFiber.mp ha
    have he := hv.2
    rw [cofinalSequenceColumn, value_graph_on E _ hv.1] at he
    exact ⟨c, he ▸ hk.ordinal.transitive _ _ (hE a hv.1)
      (function_value_mem (hF a hv.1).1.1 hi), hc⟩
  obtain ⟨Y, _, hY⟩ := hAC.select l k
    (fun i c => stationaryFiber (cofinalSequenceColumn E F i) E c ∈ˢ U) hcol
  let H := image (fun i => stationaryFiber (cofinalSequenceColumn E F i) E (value Y i)) l
  have hH : H ⊆ˢ U := by
    intro A hA
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
    exact hY i hi
  have hsmall : CardinalLT l k := cardinalLT_iff.mpr
    ⟨cardinalLE_of_subset (hk.ordinal.subset_of_mem hl), hk.not_cardinalLE_smaller hl⟩
  let A := inter E (familyInter k H)
  have hA : A ∈ˢ U := hU.inter_mem hlarge
    (hU.small_inter_mem hH (cardinalSmall_image hk hsmall _))
  have hvalues : ∀ a, a ∈ˢ A → ∀ i, i ∈ˢ l → value (value F a) i = value Y i := by
    intro a ha i hi
    have hmem := (mem_familyInter.mp (mem_inter.mp ha).2).2 _
      (mem_image.mpr ⟨i, hi, rfl⟩)
    have hd := mem_stationaryFiber.mp hmem
    have he := hd.2
    rw [cofinalSequenceColumn, value_graph_on E _ hd.1] at he
    exact he
  have hsingle : ∀ a, a ∈ˢ A → ∀ b, b ∈ˢ A → a = b := by
    intro a ha b hb
    have hfa := hF a (mem_inter.mp ha).1
    have hfb := hF b (mem_inter.mp hb).1
    have he : value F a = value F b := by
      apply function_ext hfa.1.1.1 hfb.1.1.1 (hfa.1.1.2.1.trans hfb.1.1.2.1.symm)
      intro i hi
      have hil : i ∈ˢ l := hfa.1.1.2.1 ▸ hi
      exact (hvalues a ha i hil).trans (hvalues b hb i hil).symm
    exact hfa.1.2.symm.trans ((congrArg sequenceSup he).trans hfb.1.2)
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr (hU.member_ne_empty hA)
  have hak := hU.mem_subset hA a ha
  have hsing : sing a ∈ˢ U := hU.upwards hA
    (fun x hx => (mem_sing.mp hx).symm ▸ hak)
    (fun b hb => mem_sing.mpr (hsingle b hb a ha))
  exact hU.nonprincipal (hU.toIsUltrafilterOn.principal_iff_point.mpr
    ⟨a, hak, hU.toIsUltrafilterOn.eq_pointFilter_of_singleton hsing⟩)

end Jech.Chapter10

