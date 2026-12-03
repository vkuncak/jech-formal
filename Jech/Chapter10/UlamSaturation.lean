import Jech.Chapter10.UlamMatrices
import Jech.Chapter10.SigmaSaturatedIdeals

/-!
# Why Ulam matrices exclude complete saturated ideals

## Counting the positive rows of a column

An entry is positive when it does not belong to the ideal. Fix a
column of an Ulam matrix. Its positive entries form a pairwise
disjoint family, so sigma-saturation makes that family at most
countable. We also need to count their row indices. This requires
a small extra check: different positive row indices give different
sets, because an entry equal to another disjoint entry would have
to be empty. The empty set belongs to every ideal.

Thus each column has at most countably many positive rows. For a
$\lambda$-column matrix with $\lambda$ infinite, the union of
these exceptional row-index sets has cardinality at most
$\lambda$, under Choice. A matrix with $\lambda^+$ rows
therefore has a row in which every entry is null.

## Lemma 10.14

**Statement.** If $\kappa=\lambda^+$, there is no
$\kappa$-complete sigma-saturated ideal on $\kappa$.

This conclusion concerns the exact literal-disjointness definition
of sigma-saturation from (10.8). It therefore applies directly to
the null ideal of a measure. No identification with antichains in
a Boolean quotient is needed for the argument.

The distinction between a large union of null sets and a small
union of null sets is decisive. The all-null row has only
$\lambda<\kappa$ entries, so its union is null by completeness.
The complement of that union has size at most $\lambda$, and
is null for the same reason, using the singleton condition. The
two sets cover the carrier. Properness forbids their union from
being null.

<details class="proof" markdown="1">
<summary>Proof of the column count and successor obstruction</summary>

For each column $\eta$, let $P_\eta$ be the set of row indices
of its positive entries. Map each such index to its entry. This is
an injection onto a disjoint positive family, hence $P_\eta$
is at most countable. The internal family
$\{P_\eta:\eta<\lambda\}$ has size at most $\lambda$.
The established union bound gives
$|\bigcup_{\eta<\lambda}P_\eta|\le\lambda$.

If every row index were in that union, inclusion followed by the
union bound would inject $\lambda^+$ into $\lambda$,
contradicting Hartogs's theorem. Choose one row index outside the
union. Its range consists of ideal members and has cardinality
less than $\lambda^+$. Its union therefore belongs to the ideal.
The row-complement bound and the proved small-subset closure put
the complement in the ideal as well. Binary union closure now
contradicts properness.

For a finite predecessor, the successor carrier is at most
countable, which already contradicts the countable-carrier
obstruction for a sigma-saturated ideal. Thus the lemma also
includes the finite boundary instead of silently assuming an
infinite predecessor.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, positive column entries in Lemmas 10.13–10.14, p.132.
**Definition:** The positive row indices of a column are those whose entry does not belong to the ideal.
**Rationale:** Counting indices, not just distinct entry sets, is needed to choose a row outside all positive columns.
**Formalization:** An actual separated subset of the row carrier. -/
noncomputable def ulamPositiveRows (A k I i : V) : V :=
  sep k (fun a => ¬ value (value A a) i ∈ˢ I)

/-- **Source:** Jech, Chapter 10, positive-index selection in Lemma 10.14, p.132.
**Statement:** Positive row membership is exactly carrier membership and nonmembership of the entry in the ideal.
**Proof:** Expand Separation.
**Formalization:** Uses the actual entry evaluation on the supplied indices. -/
theorem mem_ulamPositiveRows {A k I i a : V} :
    a ∈ˢ ulamPositiveRows A k I i ↔ a ∈ˢ k ∧ ¬ value (value A a) i ∈ˢ I := mem_sep

/-- **Source:** Jech, Chapter 10, countability step in Lemmas 10.13–10.14, p.132.
**Statement:** Each Ulam-matrix column has at most countably many positive row indices for a sigma-saturated ideal.
**Proof:** Map the positive indices injectively to the disjoint positive entry family; equal disjoint entries would be empty and hence null.
**Formalization:** Proves the actual injection, so no multiplicity assumption is hidden in the saturation argument.
**Axiom note:** No additional Choice is used. -/
theorem IsUlamMatrix.positiveRows_countable {A k l I i : V}
    (hA : IsUlamMatrix A k l) (hI : IsSigmaSaturatedSetIdealOn I k) (hi : i ∈ˢ l) :
    AtMostCountable (ulamPositiveRows A k I i) := by
  let P := ulamPositiveRows A k I i
  let E := fun a => value (value A a) i
  let W := image E P
  have hW : W ⊆ˢ power k := by
    intro B hB
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hB
    exact function_value_mem (mem_functionSet.mp
      (function_value_mem hA.function (mem_ulamPositiveRows.mp ha).1)) hi
  have hpos : ∀ B, B ∈ˢ W → ¬ B ∈ˢ I := by
    intro B hB
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hB
    exact (mem_ulamPositiveRows.mp ha).2
  have hd : ∀ B, B ∈ˢ W → ∀ C, C ∈ˢ W → B ≠ C → DisjointSets B C := by
    intro B hB C hC hne
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hB
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hC
    exact hA.column_disjoint a (mem_ulamPositiveRows.mp ha).1 b
      (mem_ulamPositiveRows.mp hb).1 (fun he => hne (congrArg E he)) i hi
  have hcount := hI.disjoint_countable W hW hpos hd
  have hinj : IsInjectionFrom (graph P E) P W := by
    apply graph_isInjectionFrom
    · intro a ha
      exact mem_image.mpr ⟨a, ha, rfl⟩
    · intro a b ha hb he
      apply Classical.byContradiction
      intro hne
      have hdis := hA.column_disjoint a (mem_ulamPositiveRows.mp ha).1 b
        (mem_ulamPositiveRows.mp hb).1 hne i hi
      change DisjointSets (E a) (E b) at hdis
      have hempty : E a = empty := by
        apply eq_empty
        intro x hx
        exact hdis x hx (he ▸ hx)
      apply (mem_ulamPositiveRows.mp ha).2
      change E a ∈ˢ I
      rw [hempty]
      exact hI.empty_mem
  exact atMostCountable_iff_cardinalLE_omega.mpr
    ((show CardinalLE P W from ⟨graph P E, hinj⟩).trans hcount.cardinalLE)

private theorem small_trans {X Y k : V} (hXY : CardinalLE X Y) (hY : CardinalLT Y k) :
    CardinalLT X k := cardinalLT_iff.mpr
  ⟨hXY.trans (cardinalLT_iff.mp hY).1, fun h => (cardinalLT_iff.mp hY).2 (h.trans hXY)⟩

/-- **Source:** Jech, Chapter 10, Ulam contradiction in Lemma 10.14, p.132.
**Statement:** An Ulam matrix on the successor of an infinite cardinal rules out a complete sigma-saturated ideal on that carrier.
**Proof:** The union of all positive-row index sets has size at most the predecessor. A row outside it and its small complement are both null, contradicting properness.
**Formalization:** Uses the actual positive-index family, an internal union-cardinality injection, and the exact completeness closure.
**Axiom note:** AC is explicit for the union bound. -/
theorem IsUlamMatrix.no_complete_saturated_ideal (hAC : AxiomOfChoice V) {A l I : V}
    (hl : IsCardinal l) (hω : (omega : V) ⊆ˢ l)
    (hA : IsUlamMatrix A (cardinalSuccessor l) l)
    (hI : IsSigmaSaturatedSetIdealOn I (cardinalSuccessor l))
    (hc : IsKappaCompleteIdealOn I (cardinalSuccessor l) (cardinalSuccessor l)) : False := by
  classical
  let k := cardinalSuccessor l
  let P := fun i => ulamPositiveRows A k I i
  let H := image P l
  have hHle : CardinalLE H l :=
    (cardinality_le_iff hAC).mp (cardinality_image_le hAC l P)
  have hbound : ∀ X, X ∈ˢ H → CardinalLE X l := by
    intro X hX
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hX
    exact (hA.positiveRows_countable hI hi).cardinalLE.trans (cardinalLE_of_subset hω)
  have hUle : CardinalLE (sUnion H) l := union_cardinalLE_infinite hAC hl hω hHle hbound
  have hex : ∃ a, a ∈ˢ k ∧ ¬ a ∈ˢ sUnion H := by
    apply Classical.byContradiction
    intro hn
    have hs : k ⊆ˢ sUnion H := by
      intro a ha
      apply Classical.byContradiction
      intro hout
      exact hn ⟨a, ha, hout⟩
    exact hartogs_not_cardinalLE l ((cardinalLE_of_subset hs).trans hUle)
  obtain ⟨a, ha, hout⟩ := hex
  have hrow : IsFunctionFrom (value A a) l (power k) :=
    mem_functionSet.mp (function_value_mem hA.function ha)
  have hall : ∀ i, i ∈ˢ l → value (value A a) i ∈ˢ I := by
    intro i hi
    apply Classical.byContradiction
    intro hp
    exact hout (mem_sUnion.mpr ⟨P i, mem_image.mpr ⟨i, hi, rfl⟩,
      mem_ulamPositiveRows.mpr ⟨ha, hp⟩⟩)
  have hRI : ran (value A a) ⊆ˢ I := by
    intro B hB
    obtain ⟨i, hi⟩ := mem_ran.mp hB
    have hil : i ∈ˢ l := hrow.2.1 ▸ mem_dom.mpr ⟨B, hi⟩
    exact value_eq_of_pair hrow.1 hi ▸ hall i hil
  have hlk : CardinalLT l k := (cardinalLT_iff_mem_of_cardinals hl
    (cardinalSuccessor_isCardinal l)).mpr (cardinalSuccessor_gt hl.ordinal)
  have hRle : CardinalLE (ran (value A a)) l := cardinalLE_of_projectsOnto hAC
    ⟨value A a, ⟨hrow.1, hrow.2.1, Subset.refl _⟩, rfl⟩
  have hu : sUnion (ran (value A a)) ∈ˢ I := hc.small_union_mem hRI (small_trans hRle hlk)
  have hcomp : diff k (sUnion (ran (value A a))) ∈ˢ I := by
    apply hc.small_subset_union_mem
    · rw [hI.union_eq]
      exact fun _ hx => (mem_diff.mp hx).1
    · exact small_trans (hA.row_complement a ha) hlk
  have he : binUnion (sUnion (ran (value A a))) (diff k (sUnion (ran (value A a)))) = k := by
    apply ext
    intro x
    constructor
    · intro hx
      rcases mem_binUnion.mp hx with hx | hx
      · exact hI.mem_subset hu x hx
      · exact (mem_diff.mp hx).1
    · intro hx
      by_cases hu' : x ∈ˢ sUnion (ran (value A a))
      · exact mem_binUnion.mpr (Or.inl hu')
      · exact mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨hx, hu'⟩))
  apply hI.whole_not_mem
  change k ∈ˢ I
  rw [← he]
  exact hI.union_mem hu hcomp

/-- **Source:** Jech, Chapter 10, Lemma 10.14, p.132.
**Statement:** No successor cardinal carries a complete sigma-saturated ideal at its own cardinal bound.
**Proof:** Construct an Ulam matrix for an infinite predecessor and use the matrix contradiction; a finite predecessor gives an at most countable successor carrier, already impossible.
**Formalization:** Includes the finite boundary and constructs the combinatorial witness used in the infinite case.
**Axiom note:** AC is explicit for the matrix selection and union-cardinality estimate. -/
theorem lemma_10_14 (hAC : AxiomOfChoice V) {l I : V} (hl : IsCardinal l)
    (hI : IsSigmaSaturatedSetIdealOn I (cardinalSuccessor l))
    (hc : IsKappaCompleteIdealOn I (cardinalSuccessor l) (cardinalSuccessor l)) : False := by
  have hω : (omega : V) ⊆ˢ l := by
    rcases ordinal_omega.trichotomy hl.ordinal with h | h | h
    · exact hl.ordinal.subset_of_mem h
    · exact h ▸ Subset.refl (omega : V)
    · exact (hI.not_countable (atMostCountable_iff_cardinalLE_omega.mpr
        (cardinalLE_of_subset (cardinalSuccessor_minimal omega_isCardinal h)))).elim
  obtain ⟨A, hA⟩ := exists_ulamMatrix hAC hl hω
  exact hA.no_complete_saturated_ideal hAC hl hω hI hc

end Jech.Chapter10
