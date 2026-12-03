import Jech.Chapter04.MetricConstructions
import Jech.Chapter04.MeasureSequences
import Jech.Chapter03.OrdinalSelections

/-!
# Finite prefixes of countable open covers

Compactness supplies a finite subfamily of an open cover. When the
cover is already given as a sequence, we can say more conveniently
that some **finite initial part** covers the compact set. The selected
subfamily may contain sets occurring several times in the sequence;
assign to each one its first occurrence. These finitely many natural
indices have a common strict upper bound.

This passage needs no Countable Choice. We are not choosing a witness
from infinitely many fibres: first occurrences are uniquely determined
by the natural order, and only a finite set of them is bounded. The
result will let us apply a finite interval-length estimate to an
arbitrary countable interval cover of a closed real interval.

<details class="proof" markdown="1">
<summary>Proof of the finite-prefix extraction</summary>

Let $F:\omega\to T$ enumerate open sets covering a compact $K$.
Choose a finite subcover $D\subseteq\operatorname{ran}F$. For
each $U\in D$, its least preimage under $F$ exists. Replacement
forms the finite image $I$ of these indices. Finite-set induction
gives an $n\in\omega$ with every member of $I$ below $n$.

If $x\in K$, some $U\in D$ contains it. The first index of
this $U$ is below $n$, so $x$ belongs to the union of the first
$n$ sequence values. If $K$ and its finite subcover are empty,
the same proof permits the empty initial part.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, finite-index bounds used in compact
countable covers, p. 42.
**Statement:** Every finite subset of omega is contained in a natural ordinal.
**Proof:** Finite-set induction bounds an adjoined index by one more than
the larger of the old bound and the new index.
**Formalization:** The finite carrier and the strict upper bound are internal. -/
theorem finite_naturals_bounded {I : V} (hI : FiniteSet I) (hIω : I ⊆ˢ (omega : V)) :
    ∃ n, n ∈ˢ (omega : V) ∧ I ⊆ˢ n := by
  apply finiteSet_induction (fun I => I ⊆ˢ (omega : V) →
    ∃ n, n ∈ˢ (omega : V) ∧ I ⊆ˢ n) ?_ ?_ hI hIω
  · intro _
    exact ⟨empty, empty_mem_omega, empty_subset _⟩
  · intro A a _ ih hAa
    have ha : a ∈ˢ (omega : V) := hAa a (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)))
    obtain ⟨n, hn, hAn⟩ := ih (fun x hx => hAa x (mem_binUnion.mpr (Or.inl hx)))
    rcases (ordinal_natural hn).subset_total (ordinal_natural ha) with hna | han
    · refine ⟨vsucc a, vsucc_mem_omega ha, ?_⟩
      intro x hx
      rcases mem_binUnion.mp hx with hx | hx
      · exact mem_vsucc.mpr (Or.inl (hna x (hAn x hx)))
      · exact mem_vsucc.mpr (Or.inr (mem_sing.mp hx))
    · refine ⟨vsucc n, vsucc_mem_omega hn, ?_⟩
      intro x hx
      rcases mem_binUnion.mp hx with hx | hx
      · exact mem_vsucc.mpr (Or.inl (hAn x hx))
      · have he := mem_sing.mp hx
        subst x
        rcases ((ordinal_natural ha).subset_iff (ordinal_natural hn)).mp han with he | h
        · exact mem_vsucc.mpr (Or.inr he)
        · exact mem_vsucc.mpr (Or.inl h)

/-- **Source:** Jech, Chapter 4, compactness step in Lebesgue interval
calibration, p. 42.
**Statement:** An internal omega-indexed open cover of a compact set
already covers it in some finite initial part.
**Proof:** Extract a finite subcover, take least occurrence indices,
and bound their finite image inside a natural ordinal.
**Formalization:** The conclusion uses the actual setPrefixUnion of the
given function graph, without reindexing the cover or assuming Choice. -/
theorem compact_countable_cover_prefix {T X K F : V}
    (hK : IsCompactSet T X K) (hF : IsFunctionFrom F omega T)
    (hcover : K ⊆ˢ sUnion (ran F)) :
    ∃ n, n ∈ˢ (omega : V) ∧ K ⊆ˢ setPrefixUnion F n := by
  obtain ⟨D, hD, hDran, hKD⟩ := hK.2 (ran F) hF.2.2 hcover
  let I := image (firstPreimage F omega) D
  have hI : FiniteSet I := finiteSet_image hD _
  have hIω : I ⊆ˢ (omega : V) := by
    intro i hi
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hi
    exact (firstPreimage_spec ordinal_omega hF.1 hF.2.1 (hDran U hU)).1
  obtain ⟨n, hn, hIn⟩ := finite_naturals_bounded hI hIω
  refine ⟨n, hn, ?_⟩
  intro x hx
  obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp (hKD x hx)
  have hfirst := firstPreimage_spec ordinal_omega hF.1 hF.2.1 (hDran U hU)
  refine mem_setPrefixUnion.mpr ⟨firstPreimage F omega U,
    hIn _ (mem_image.mpr ⟨U, hU, rfl⟩), ?_⟩
  rw [hfirst.2.1]
  exact hxU

end Jech.Chapter04
