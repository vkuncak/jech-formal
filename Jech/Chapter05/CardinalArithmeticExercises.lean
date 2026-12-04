import Jech.Chapter05.IndexedCardinalReindex
import Jech.Chapter03.Alephs

/-!
# Products of finite cardinals and alephs

## Exercise 5.11: a product of growing finite factors

**Statement.** Prove

$$\prod_{0<n<\omega}n=2^{\aleph_0}.$$

Each individual factor is finite, but a product chooses one value at
every positive natural number. There are therefore infinitely many
independent choices. The first factor is the singleton $1$ and adds
no freedom; the later factors grow without bound.

<details class="proof" markdown="1">
<summary>Solution by relabeling and the nondecreasing-product lemma</summary>

Relabel the positive natural indices by $n\mapsto n+1$ on
$\omega$. The factors become the nondecreasing sequence
$1,2,3,\ldots$, whose supremum is $\omega$. Lemma 5.9 gives
the product $\aleph_0^{\aleph_0}$. Lemma 5.6 then identifies this
with $2^{\aleph_0}$. The relabeling is an actual bijection of index
sets, and it induces the checked bijection of the tuple carriers.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem natural_successor_injective {m n : V} (hm : m ∈ˢ (omega : V))
    (hn : n ∈ˢ (omega : V)) (he : vsucc m = vsucc n) : m = n := by
  have hmO := ordinal_natural hm
  have hnO := ordinal_natural hn
  rcases hmO.trichotomy hnO with h | h | h
  · have hs := hnO.succ_subset_iff.mpr h
    exact (hnO.not_mem_self (hs n (he.symm ▸ self_mem_vsucc n))).elim
  · exact h
  · have hs := hmO.succ_subset_iff.mpr h
    exact (hmO.not_mem_self (hs m (he ▸ self_mem_vsucc m))).elim

private theorem successor_positive_naturals :
    IsBijectionFrom (graph (omega : V) vsucc) omega (diff omega (sing empty)) := by
  apply graph_isBijectionFrom
  · intro n hn
    exact mem_diff.mpr ⟨vsucc_mem_omega hn,
      fun h => vsucc_ne_empty n (mem_sing.mp h)⟩
  · intro m n hm hn he
    exact natural_successor_injective hm hn he
  · intro n hn
    obtain ⟨m, hm, he⟩ := natural_is_successor (mem_diff.mp hn).1
      (fun he => (mem_diff.mp hn).2 (mem_sing.mpr he))
    exact ⟨m, hm, he.symm⟩

/-- **Source:** Jech, Chapter 5, Exercise 5.11, p.60.
**Statement:** The product of the positive finite cardinal factors has cardinality two to the power omega.
**Proof:** Reindex by natural successor, evaluate the nondecreasing product at its supremum omega, and apply Lemma 5.6.
**Formalization:** Uses the exact index set omega minus its zero singleton and actual product tuple graphs. -/
theorem exercise_5_11 (hAC : AxiomOfChoice V) :
    indexedCardinalProduct hAC (diff omega (sing empty))
      (graph (diff omega (sing empty)) (fun n : V => n)) =
      cardinalPow hAC (vsucc (vsucc empty)) omega := by
  let P : V := diff omega (sing empty)
  have hshift := successor_positive_naturals (V := V)
  have heq : indexedProduct (omega : V)
      (graph omega (fun n => value (graph P (fun m => m)) (value (graph omega vsucc) n))) =
      indexedProduct omega (graph omega vsucc) := by
    apply indexedProduct_eq_of_values
    intro n hn
    rw [value_graph_on omega _ hn, value_graph_on omega _ hn]
    exact value_graph_on P _ (mem_diff.mpr ⟨vsucc_mem_omega hn,
      fun h => vsucc_ne_empty n (mem_sing.mp h)⟩)
  have hreindex : indexedCardinalProduct hAC P (graph P (fun n => n)) =
      indexedCardinalProduct hAC omega (graph omega vsucc) := by
    apply cardinality_congr hAC
    have h := indexedProduct_reindex (F := graph P (fun n => n)) hshift
    rw [heq] at h
    exact h
  have hsup : indexedUnion (omega : V) (graph omega vsucc) = omega := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨n, hn, hx⟩ := mem_indexedUnion.mp hx
      rw [value_graph_on omega _ hn] at hx
      exact ordinal_omega.transitive _ _ (vsucc_mem_omega hn) hx
    · intro hx
      exact mem_indexedUnion.mpr ⟨x, hx,
        (value_graph_on omega vsucc hx).symm ▸ self_mem_vsucc x⟩
  have hproduct := indexedCardinalProduct_nondecreasing hAC omega_isCardinal (Subset.refl omega)
    (F := graph omega vsucc)
    (fun n hn => (value_graph_on omega vsucc hn).symm ▸ natural_isCardinal (vsucc_mem_omega hn))
    (fun n hn => (value_graph_on omega vsucc hn).symm ▸ vsucc_ne_empty n) (by
      intro n hn m hm hnm
      rw [value_graph_on omega _ hn, value_graph_on omega _ hm]
      exact (ordinal_natural hm).succ.succ_subset_iff.mpr (mem_vsucc.mpr (Or.inl hnm)))
  rw [hsup] at hproduct
  calc
    indexedCardinalProduct hAC P (graph P (fun n => n)) =
        cardinalPow hAC omega omega := hreindex.trans hproduct
    _ = cardinalPow hAC (vsucc (vsucc empty)) omega := cardinalPow_eq_binary hAC omega_isCardinal
      (Subset.refl omega) (ordinal_omega.subset_of_mem (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega))) (Subset.refl omega)

/-!
## Exercise 5.12: the first omega many alephs

**Statement.** Prove

$$\prod_{n<\omega}\aleph_n=\aleph_\omega^{\aleph_0}.$$

This is the same product principle with infinite factors. The aleph
sequence is increasing, and continuity of the aleph function says
that the supremum of its first omega many values is $\aleph_\omega$.
It is useful to retain the argument at any infinite cardinal index:
the product of the earlier alephs is the aleph at that index raised
to the index cardinal.

<details class="proof" markdown="1">
<summary>Solution and the general index form</summary>

An infinite cardinal is a nonzero limit ordinal. Its earlier alephs
are nonzero cardinals, form a nondecreasing family, and have supremum
equal to the aleph at the limit index. Apply Lemma 5.9 and its
cardinal normalization. Substituting the first infinite cardinal
gives the exercise exactly.

</details>
-/

/-- **Source:** Jech, Chapter 5, Lemma 5.9 applied to the family in Exercise 5.12, pp.54,60.
**Statement:** The product of the alephs below an infinite cardinal index equals the aleph at that index raised to the index cardinal.
**Proof:** The index is a nonzero limit, the aleph family is increasing, and its supremum is its continuous limit value.
**Formalization:** The entire indexed family is the actual graph of aleph on the index set. -/
theorem indexedCardinalProduct_aleph (hAC : AxiomOfChoice V) {l : V}
    (hl : IsCardinal l) (hω : (omega : V) ⊆ˢ l) :
    indexedCardinalProduct hAC l (graph l aleph) = cardinalPow hAC (aleph l) l := by
  have hlim := infinite_cardinal_isLimit hl ((ordinal_infinite_iff_omega_subset hl.ordinal).mpr hω)
  have hln : l ≠ empty := ne_empty_of_mem (hω _ empty_mem_omega)
  have h := indexedCardinalProduct_nondecreasing hAC hl hω (F := graph l aleph)
    (fun i hi => (value_graph_on l aleph hi).symm ▸ aleph_cardinal (hl.ordinal.mem hi))
    (fun i hi => (value_graph_on l aleph hi).symm ▸ aleph_ne_zero (hl.ordinal.mem hi)) (by
      intro i hi j hj hij
      rw [value_graph_on l _ hi, value_graph_on l _ hj]
      exact aleph_mono (hl.ordinal.mem hi) (hl.ordinal.mem hj) ((hl.ordinal.mem hj).subset_of_mem hij))
  rwa [indexedUnion_graph, ← aleph_limit hlim hln] at h

/-- **Source:** Jech, Chapter 5, Exercise 5.12, p.60.
**Statement:** The product of the first omega many alephs is aleph omega to the power omega.
**Proof:** Specialize the preceding infinite-index product formula to omega.
**Formalization:** Omega is used as the actual first infinite cardinal in both the index and exponent. -/
theorem exercise_5_12 (hAC : AxiomOfChoice V) :
    indexedCardinalProduct hAC omega (graph omega (aleph : V → V)) =
      cardinalPow hAC (aleph omega) omega :=
  indexedCardinalProduct_aleph hAC omega_isCardinal (Subset.refl omega)

end Jech.Chapter05
