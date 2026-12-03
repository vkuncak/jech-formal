import Jech.Chapter05.StrongLimits

/-!
# Singularity as a short cardinal sum

An infinite cardinal is singular precisely when it can be assembled
as the sum of fewer smaller cardinals. More explicitly,

$$\kappa\text{ is singular}\quad\Longleftrightarrow\quad
 \kappa=\sum_{i<\lambda}\kappa_i
 \text{ for some }\lambda<\kappa
 \text{ with every }\kappa_i<\kappa.$$

The sum counts a disjoint union: its elements are pairs consisting
of an index and an element of that index's cardinal. This matters
because the cardinal ordinals themselves overlap. Our family is
an actual graph, its domain is the displayed index cardinal, and
its values are actual smaller cardinal ordinals.

<details class="proof" markdown="1">
<summary>From a cofinal sequence to a cardinal sum, and back</summary>

A cofinal sequence in $\kappa$ has length
$\operatorname{cf}\kappa$. Its ordinal values have union
$\kappa$, and their tagged sum has cardinality $\kappa$:
the union injects into the sum, while the sum injects into
$\operatorname{cf}\kappa\times\kappa$. Replace each
ordinal value by its cardinality. Choice supplies the simultaneous
fibre bijections, so this replacement preserves the cardinal sum.
Initiality makes each resulting cardinal smaller than $\kappa$.
For a singular cardinal the index cardinal is smaller as well.

Conversely, a regular cardinal cannot be such a sum. Each tagged
fibre is small, and the family of tagged fibres has cardinality at
most the smaller index cardinal. Regular small-union closure makes
their union small, contradicting the asserted sum. This argument
also covers finite index sets and zero fibres; no positivity
assumption is needed in the characterization.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem ordinal_le_lt_mem {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive _ _ hbc hm

/-- **Source:** Jech, Chapter 5, singularity characterization following Lemma 5.8, p.53.
**Statement:** Every infinite cardinal is a sum of smaller cardinal values indexed by its cofinality.
**Proof:** Normalize the values of an actual cofinal sequence to cardinalities and transfer the cofinal tagged-sum cardinality through fibre bijections.
**Formalization:** Constructs an internal family graph with exact cofinality domain and smaller cardinal values; the sum is the actual normalized tagged union. -/
theorem cardinal_eq_cofinality_indexedSum (hAC : AxiomOfChoice V) {k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) :
    ∃ F, IsFunctionFrom F (cofinality k) k ∧
      (∀ i, i ∈ˢ cofinality k → IsCardinal (value F i)) ∧
      indexedCardinalSum hAC (cofinality k) F = k := by
  have hlim := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.ordinal).mpr hω)
  have hkn := ne_empty_of_mem (hω _ empty_mem_omega)
  obtain ⟨F, hF⟩ := (cofinality_spec hlim hkn).1
  let G := graph (cofinality k) (fun i => cardinality hAC (value F i))
  have hG : IsFunctionFrom G (cofinality k) k := graph_isFunctionFrom (fun i hi =>
    cardinality_ordinal_lt hAC hk.ordinal (function_value_mem hF.1.1 hi))
  refine ⟨G, hG, ?_, ?_⟩
  · intro i hi
    change IsCardinal (value (graph (cofinality k) _) i)
    rw [value_graph_on _ _ hi]
    exact cardinality_isCardinal hAC _
  · have he : EquinumerousSets (indexedSum (cofinality k) F) (indexedSum (cofinality k) G) := by
      apply indexedSum_congr hAC
      intro i hi
      change EquinumerousSets (value F i) (value (graph (cofinality k) _) i)
      rw [value_graph_on _ _ hi]
      exact cardinality_equinumerous hAC _
    exact (cardinality_congr hAC he).symm.trans
      (cofinalMap_indexedSum_cardinality hAC hk hω hF.1
        (cardinalLE_of_subset (cofinality_le hlim hkn)))

/-- **Source:** Jech, Chapter 5, reverse implication in the short-sum singularity characterization, p.53.
**Statement:** At a regular cardinal, a sum with smaller cardinal index and smaller cardinal fibres is itself smaller.
**Proof:** The family of tagged fibres is no larger than its index, each tagged fibre is no larger than its cardinal carrier, and regular small-union closure applies.
**Formalization:** Includes finite and empty index sets and zero fibres, using actual Replacement images for both levels of the tagged sum. -/
theorem regular_indexedSum_small (hAC : AxiomOfChoice V) {k l F : V}
    (hk : IsRegularCardinal k) (hl : IsCardinal l) (hlk : l ∈ˢ k)
    (hF : ∀ i, i ∈ˢ l → IsCardinal (value F i))
    (hsmall : ∀ i, i ∈ˢ l → value F i ∈ˢ k) :
    indexedCardinalSum hAC l F ∈ˢ k := by
  let S := image (fun i => image (kpair i) (value F i)) l
  have hSle : cardinality hAC S ⊆ˢ l := by
    have h := cardinality_image_le hAC l (fun i => image (kpair i) (value F i))
    rwa [cardinality_of_cardinal hAC hl] at h
  have hS : cardinality hAC S ∈ˢ k := ordinal_le_lt_mem
    (cardinality_isCardinal hAC S).ordinal hl.ordinal hk.1.ordinal hSle hlk
  have hm : ∀ X, X ∈ˢ S → cardinality hAC X ∈ˢ k := by
    intro X hX
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hX
    have hle : cardinality hAC (image (kpair i) (value F i)) ⊆ˢ value F i := by
      have h := cardinality_image_le hAC (value F i) (kpair i)
      rwa [cardinality_of_cardinal hAC (hF i hi)] at h
    exact ordinal_le_lt_mem (cardinality_isCardinal hAC _).ordinal (hF i hi).ordinal
      hk.1.ordinal hle (hsmall i hi)
  exact regular_smallUnion_closed hAC hk hS hm

/-- **Source:** Jech, Chapter 5, singularity characterized by cardinal sums, p.53.
**Statement:** An infinite cardinal is singular exactly when it is a cardinal sum of fewer smaller cardinals.
**Proof:** A cofinality-indexed cardinal family supplies the forward direction; regular small-sum closure excludes the regular alternative in the reverse direction.
**Formalization:** The existential family is an actual function graph into k, every value is a cardinal, and the conclusion is equality with the normalized internal tagged sum. -/
theorem singular_iff_short_cardinal_sum (hAC : AxiomOfChoice V) {k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) :
    IsSingularCardinal k ↔
      ∃ l, IsCardinal l ∧ l ∈ˢ k ∧ ∃ F, IsFunctionFrom F l k ∧
        (∀ i, i ∈ˢ l → IsCardinal (value F i)) ∧ indexedCardinalSum hAC l F = k := by
  constructor
  · intro hs
    obtain ⟨F, hF, hcard, hsum⟩ := cardinal_eq_cofinality_indexedSum hAC hk hω
    exact ⟨cofinality k, (infiniteCardinal_cofinality_data hk hω).1, hs.2.2,
      F, hF, hcard, hsum⟩
  · rintro ⟨l, hl, hlk, F, hF, hcard, hsum⟩
    rcases infinite_cardinal_regular_or_singular hk hω with hr | hs
    · have hsmall := regular_indexedSum_small hAC hr hl hlk hcard
        (fun _ hi => function_value_mem hF hi)
      rw [hsum] at hsmall
      exact False.elim (hk.ordinal.not_mem_self hsmall)
    · exact hs

end Jech.Chapter05
