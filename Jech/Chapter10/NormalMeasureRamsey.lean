import Jech.Chapter10.NormalPartitionTools
import Jech.Chapter10.NormalMeasureConstruction
import Jech.Chapter09.OrdinalPairTargets
import Jech.Chapter09.PartitionCardinals

/-!
# A normal measure supplies homogeneous sets

## Theorem 10.22

**Theorem 10.22.** Let $U$ be a normal measure on an
uncountable cardinal $\kappa$. If the finite subsets of
$\kappa$ are colored with fewer than $\kappa$ colors, there
is a member $H$ of $U$ which is homogeneous at every finite
arity. Consequently every measurable cardinal is Ramsey.

“Homogeneous at every arity” allows the common color to depend
on the arity. For example, a coloring that records the parity
of a finite set's size is already constant at each fixed
arity, although its colors differ between even and odd sizes.
The assertion is that one and the same set $H$ works for all
arities.

The proof first handles one fixed natural number by induction.
It then selects a large homogeneous set for each arity and
takes their countable intersection. This last intersection is
large because uncountable cardinal measures are countably
complete. The intermediate diagonal intersection has a
different role: it combines the local extension colors during
the induction step.

<details class="proof" markdown="1">
<summary>Proof of the finite-arity induction and Theorem 10.22</summary>

Arity zero is immediate: there is only one empty configuration.
For the induction step, fix $\alpha<\kappa$ and color an
$n$-element set by the color obtained on adjoining $\alpha$.
To obtain a total coloring even on sets already containing
$\alpha$, use an existing color there. Such a color exists
because the original successor-arity coloring has a nonempty
domain.

Apply the induction hypothesis and trim the resulting large
homogeneous set to the final segment above $\alpha$. On that
trimmed set the totalization is never used. Select these
large sets for all $\alpha$, and select their local colors.
The color carrier is small, so one local-color fibre is large.
The preceding diagonal gluing lemma supplies a large
homogeneous set at arity $n+1$.

For the simultaneous assertion, restrict the original
finite-set coloring to each arity, select the resulting large
homogeneous sets, and intersect the actual countable family.
Every finite configuration in the intersection belongs to
the selected set for its arity, so its homogeneity is retained.

Finally, Theorem 10.20 supplies a normal measure on any
measurable cardinal. Every member of a cardinal measure has
the full cardinality of the carrier; as a subset of that
cardinal it also has the same inherited ordinal order type.
Applying the simultaneous result to two colors gives exactly
the established Ramsey-cardinal predicate.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07 Jech.Chapter08 Jech.Chapter09

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, induction step in Theorem 10.22, p.136.
**Statement:** If every n-configuration coloring has a large homogeneous set, the same holds at successor arity for fewer than kappa colors under a normal measure.
**Proof:** Construct total local colorings, trim their large homogeneous sets above the selected point, select local colors, and combine a large color fibre with the actual diagonal intersection.
**Formalization:** Every coloring and selected family is an internal full-domain graph; the small color carrier need not be an ordinal.
**Axiom note:** AC is explicit for bounded selections of local sets and colors. -/
theorem normalMeasure_arity_successor (hAC : AxiomOfChoice V) {U k n I : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) (hU : IsNormalMeasure U k)
    (hn : n ∈ˢ (omega : V)) (hI : CardinalLT I k)
    (ih : ∀ g, IsColoring g k n I → ∃ H, H ∈ˢ U ∧ IsHomogeneousOn g H n)
    (f : V) (hf : IsColoring f k (vsucc n) I) :
    ∃ H, H ∈ˢ U ∧ IsHomogeneousOn f H (vsucc n) := by
  classical
  have hkinf := (ordinal_infinite_iff_omega_subset hk.ordinal).mpr hω
  obtain ⟨Y₀, hY₀⟩ := subsetsOfSize_nonempty_of_infinite hkinf (vsucc_mem_omega hn)
  let c₀ := value f Y₀
  have hc₀ : c₀ ∈ˢ I := function_value_mem hf hY₀
  let R : V → V → Prop := fun a H => H ∈ˢ U ∧
    ∃ c, c ∈ˢ I ∧ ∀ Y, Y ∈ˢ Jech.Chapter09.subsetsOfSize H n → value f (binUnion Y (sing a)) = c
  have hpossible : ∀ a, a ∈ˢ k → ∃ H, H ∈ˢ power k ∧ R a H := by
    intro a ha
    let F : V → V := fun Y => if a ∈ˢ Y then c₀ else value f (binUnion Y (sing a))
    let g := graph (Jech.Chapter09.subsetsOfSize k n) F
    have hg : IsColoring g k n I := by
      apply graph_isFunctionFrom
      intro Y hY
      change (if a ∈ˢ Y then c₀ else value f (binUnion Y (sing a))) ∈ˢ I
      by_cases haY : a ∈ˢ Y
      · rw [ite_eq_left haY]
        exact hc₀
      · rw [ite_eq_right haY]
        apply function_value_mem hf
        obtain ⟨hYk, hsize⟩ := mem_subsetsOfSize.mp hY
        refine mem_subsetsOfSize.mpr ⟨?_, hasSize_adjoin hsize hn haY⟩
        intro x hx
        rcases mem_binUnion.mp hx with hx | hx
        · exact hYk x hx
        · exact (mem_sing.mp hx).symm ▸ ha
    obtain ⟨K, hK, hKhom⟩ := ih g hg
    let H := inter K (finalSegment k a)
    have hH : H ∈ˢ U := hU.inter_mem hK (hU.toIsCardinalMeasure.finalSegment_mem hk hω ha)
    have hHK : H ⊆ˢ K := inter_subset_left _ _
    have hHk := hU.mem_subset hH
    have hHinf := (hU.toIsUltrafilterOn.nonprincipal_iff_infinite_members.mp hU.nonprincipal) H hH
    obtain ⟨c, hcI, hc⟩ := (homogeneous_iff_monochromatic hg hHk
      (subsetsOfSize_nonempty_of_infinite hHinf hn)).mp (hKhom.mono hHK)
    refine ⟨H, mem_power.mpr hHk, hH, c, hcI, ?_⟩
    intro Y hY
    have haY : ¬ a ∈ˢ Y := by
      intro h
      have haH := (mem_subsetsOfSize.mp hY).1 a h
      exact (hk.ordinal.mem ha).not_mem_self (mem_finalSegment.mp (mem_inter.mp haH).2).2
    have hv := hc Y hY
    change value (graph (Jech.Chapter09.subsetsOfSize k n) F) Y = c at hv
    rw [value_graph_on _ _ (subsetsOfSize_mono hHk Y hY)] at hv
    change (if a ∈ˢ Y then c₀ else value f (binUnion Y (sing a))) = c at hv
    rwa [ite_eq_right haY] at hv
  obtain ⟨X, _, hX⟩ := hAC.select k (power k) R hpossible
  obtain ⟨C, hCF, hC⟩ := hAC.select k I
    (fun a c => ∀ Y, Y ∈ˢ Jech.Chapter09.subsetsOfSize (value X a) n → value f (binUnion Y (sing a)) = c)
    (fun a ha => (hX a ha).2)
  let T := graph k (value X)
  have hT : IsFunctionFrom T k U := graph_isFunctionFrom (fun a ha => (hX a ha).1)
  obtain ⟨i, _, hi⟩ := completeUltrafilter_small_fibre hk hU.toIsUltrafilterOn
    hU.toIsCardinalMeasure.toIsKappaCompleteFilterOn hU.whole_mem hCF hI
  apply normalMeasure_diagonal_homogeneous hk.ordinal hU hn hT hi
  intro a ha Y hY
  have he : value T a = value X a := value_graph_on k _ ha
  rw [he] at hY
  exact hC a ha Y hY

/-- **Source:** Jech, Chapter 10, fixed-arity assertion in Theorem 10.22, p.136.
**Statement:** Every coloring of a fixed natural arity into fewer than kappa colors has a homogeneous member of a normal measure.
**Proof:** Use zero-arity homogeneity and the proved successor step in internal natural induction.
**Formalization:** The induction covers all internal natural numbers, including zero, and every coloring is an actual graph.
**Axiom note:** AC is explicit for the successor-step family selections. -/
theorem normalMeasure_fixed_arity (hAC : AxiomOfChoice V) {U k n I : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) (hU : IsNormalMeasure U k)
    (hn : n ∈ˢ (omega : V)) (hI : CardinalLT I k) :
    ∀ f, IsColoring f k n I → ∃ H, H ∈ˢ U ∧ IsHomogeneousOn f H n := by
  apply natural_induction (fun n => ∀ f, IsColoring f k n I →
    ∃ H, H ∈ˢ U ∧ IsHomogeneousOn f H n) ?_ ?_ hn
  · intro f _
    exact ⟨k, hU.whole_mem, homogeneous_zero f k⟩
  · intro m hm ih
    exact normalMeasure_arity_successor hAC hk hω hU hm hI ih

/-- **Source:** Jech, Chapter 10, Theorem 10.22, p.136.
**Statement:** Every coloring of all finite subsets of an uncountable cardinal into fewer than that cardinal's many colors is homogeneous at every arity on one member of a normal measure.
**Proof:** Construct the fixed-arity restrictions, select large homogeneous sets for all natural arities, and intersect their actual countable family.
**Formalization:** One internal set works for every finite arity; its common color may depend on that arity.
**Axiom note:** AC supplies the local and countable selections, while cardinal-measure completeness makes their intersection large. -/
theorem theorem_10_22 (hAC : AxiomOfChoice V) {U k I f : V}
    (hk : IsCardinal k) (hω : (omega : V) ∈ˢ k) (hU : IsNormalMeasure U k)
    (hI : CardinalLT I k) (hf : IsFunctionFrom f (finiteSubsets k) I) :
    ∃ H, H ∈ˢ U ∧ ∀ n, n ∈ˢ (omega : V) → IsHomogeneousOn f H n := by
  have hpossible : ∀ n, n ∈ˢ (omega : V) → ∃ H, H ∈ˢ U ∧ IsHomogeneousOn f H n := by
    intro n hn
    let g := graph (Jech.Chapter09.subsetsOfSize k n) (value f)
    have hg : IsColoring g k n I := by
      apply graph_isFunctionFrom
      intro Y hY
      have hd := mem_subsetsOfSize.mp hY
      exact function_value_mem hf (mem_finiteSubsets.mpr ⟨hd.1, n, hn, hd.2⟩)
    obtain ⟨H, hH, hhom⟩ := normalMeasure_fixed_arity hAC hk (hk.ordinal.subset_of_mem hω) hU hn hI g hg
    refine ⟨H, hH, (homogeneous_congr_values ?_).mp hhom⟩
    intro Y hY
    exact value_graph_on (Jech.Chapter09.subsetsOfSize k n) (value f)
      (subsetsOfSize_mono (hU.mem_subset hH) Y hY)
  obtain ⟨F, hF, hhom⟩ := hAC.select omega U (fun n H => IsHomogeneousOn f H n) hpossible
  let W := image (value F) omega
  have hW : W ⊆ˢ U := by
    intro H hH
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hH
    exact function_value_mem hF hn
  let H := familyInter k W
  have hH : H ∈ˢ U := (hU.toIsCardinalMeasure.countablyComplete hk hω).countable_inter_mem
    hW (atMostCountable_image (Or.inr omega_countable) _)
  refine ⟨H, hH, ?_⟩
  intro n hn
  apply (hhom n hn).mono
  intro a ha
  exact (mem_familyInter.mp ha).2 _ (mem_image.mpr ⟨n, hn, rfl⟩)

/-- **Source:** Jech, Chapter 10, the Ramsey-cardinal conclusion of Theorem 10.22, p.136.
**Statement:** Every measurable cardinal is a Ramsey cardinal.
**Proof:** Construct a normal measure, apply simultaneous homogeneity to two colors, and use uniformity to identify the homogeneous member's full inherited order type.
**Formalization:** Proves the exact Chapter 9 Ramsey predicate from measurability, including its actual order-isomorphism witness.
**Axiom note:** All required selections are covered by the explicit AC premise. -/
theorem measurable_ramsey (hAC : AxiomOfChoice V) {k : V} (hk : IsMeasurableCardinal k) :
    IsRamseyCardinal k := by
  obtain ⟨U, hU⟩ := theorem_10_20 hAC hk
  have hω := hk.1.ordinal.subset_of_mem hk.2.1
  have htwo : (vnat 2 : V) ∈ˢ k := hω _ (vnat_mem_omega 2)
  have hsmall : CardinalLT (vnat 2) k := cardinalLT_iff.mpr
    ⟨cardinalLE_of_subset (hk.1.ordinal.subset_of_mem htwo), hk.1.not_cardinalLE_smaller htwo⟩
  refine ⟨hk.1, hω, ?_⟩
  intro f hf
  obtain ⟨H, hH, hhom⟩ := theorem_10_22 hAC hk.1 hk.2.1 hU hsmall hf
  exact ⟨H, hU.mem_subset hH, ordinalSubset_orderIsomorphic_cardinal hk.1 (hU.mem_subset hH)
    (hU.toIsCardinalMeasure.uniform.uniform hH), hhom⟩

end Jech.Chapter10

