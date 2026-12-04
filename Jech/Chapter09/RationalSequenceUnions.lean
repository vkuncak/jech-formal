import Jech.Chapter09.RationalTreeSequences
import Jech.Chapter09.SpecialTrees

/-!
# Unions of compatible rational sequences

At a limit level of the Aronszajn construction we take the union of
a chain of previously constructed rational sequences. This must be
verified as an operation on actual function graphs. Comparability
prevents conflicting values, and the domain of the union is exactly
the union of the individual domains.

The gap at a position is already present in any chain member whose
domain contains that position. Every other member agrees with it on
the common domain. Consequently all earlier values of the union at
that position are the same as the old prefix, and the old rational
gap survives. A single common rational upper bound survives the union
as well. The only later work at a limit stage will be arranging a chain
which reaches the desired length while retaining such a common bound.

<details class="proof" markdown="1">
<summary>Functionality, domains, and preserved prefixes</summary>

Given two alleged values of one input in the union, take chain members
containing the corresponding ordered pairs. The larger graph contains
both pairs and is a function, so the outputs coincide. An input occurs
in the union exactly when it occurs in one of those graphs, proving the
domain formula. On the domain of any member, its value agrees with the
union value by function extension. Restricting both graphs to an earlier
ordinal therefore gives equal graphs. This identifies every gap in the
union with a previously proved gap in a member.

There is also a useful size obstruction. A strictly increasing rational
sequence injects its ordinal length into the countable rational set.
Its length is therefore below $\omega_1$. Hence a prefix-closed tree of
such sequences has no uncountable branch: a full-length branch would
unite to a rational sequence of length $\omega_1$.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, the chain union in equation (9.11), p.117.
**Statement:** The domain of a union of graphs is the union of their domains.
**Proof:** An ordered pair lies in the union exactly when some member graph contains it.
**Formalization:** This identity holds for actual sets even before functionality is imposed. -/
theorem sequenceUnion_domain (C : V) : dom (sUnion C) = sUnion (image dom C) := by
  apply ext
  intro i
  constructor
  · intro hi
    obtain ⟨x, hx⟩ := mem_dom.mp hi
    obtain ⟨s, hs, his⟩ := mem_sUnion.mp hx
    exact mem_sUnion.mpr ⟨dom s, mem_image.mpr ⟨s, hs, rfl⟩, mem_dom.mpr ⟨x, his⟩⟩
  · intro hi
    obtain ⟨a, ha, hia⟩ := mem_sUnion.mp hi
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ha
    obtain ⟨x, hx⟩ := mem_dom.mp hia
    exact mem_dom.mpr ⟨x, mem_sUnion.mpr ⟨s, hs, hx⟩⟩

/-- **Source:** Jech, Chapter 9, compatibility in the proof of equation (9.11).
**Statement:** A chain under inclusion of actual function graphs has a functional union.
**Proof:** Two pairs with the same input belong together to the larger of their two chain members, whose outputs agree.
**Formalization:** Relationhood and single-valuedness are both proved for the literal internal union. -/
theorem chainFunctionUnion_isFunction {C : V}
    (hf : ∀ s, s ∈ˢ C → IsFunction s)
    (hc : ∀ s, s ∈ˢ C → ∀ t, t ∈ˢ C → s ⊆ˢ t ∨ t ⊆ˢ s) :
    IsFunction (sUnion C) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨s, hs, hps⟩ := mem_sUnion.mp hp
    exact (hf s hs).1 p hps
  · intro i x y hix hiy
    obtain ⟨s, hs, his⟩ := mem_sUnion.mp hix
    obtain ⟨t, ht, hit⟩ := mem_sUnion.mp hiy
    rcases hc s hs t ht with hst | hts
    · exact (hf t ht).2 i x y (hst _ his) hit
    · exact (hf s hs).2 i x y his (hts _ hit)

/-- **Source:** Jech, Chapter 9, prefix agreement for the chain union in (9.11).
**Statement:** On any subset of a chain member's domain, the union and that member have equal restrictions.
**Proof:** Both restrictions have the specified domain, and function inclusion preserves every value there.
**Formalization:** The conclusion is equality of the actual restricted graphs. -/
theorem chainFunctionUnion_restrict {C s A : V}
    (hf : ∀ t, t ∈ˢ C → IsFunction t)
    (hc : ∀ t, t ∈ˢ C → ∀ u, u ∈ˢ C → t ⊆ˢ u ∨ u ⊆ˢ t)
    (hs : s ∈ˢ C) (hA : A ⊆ˢ dom s) :
    restrict (sUnion C) A = restrict s A := by
  have hu := chainFunctionUnion_isFunction hf hc
  have hsub : s ⊆ˢ sUnion C := fun p hp => mem_sUnion.mpr ⟨s, hs, hp⟩
  have he := (function_subset_iff (hf s hs) hu).mp hsub
  apply function_ext (restrict_isFunction hu A) (restrict_isFunction (hf s hs) A)
  · rw [dom_restrict_eq_of_subset (Subset.trans hA he.1), dom_restrict_eq_of_subset hA]
  · intro i hi
    have hiA := (mem_dom_restrict.mp hi).2
    rw [value_restrict hu (he.1 i (hA i hiA)) hiA,
      value_restrict (hf s hs) (hA i hiA) hiA]
    exact (he.2 i (hA i hiA)).symm

/-- **Source:** Jech, Chapter 9, bounded chain union in (9.11).
**Statement:** Every common positive rational upper bound remains an upper bound for the union of a nonempty chain of functions.
**Proof:** Take each input and its value from a member graph and use agreement with the union; positivity comes from any member.
**Formalization:** A single fixed rational is used throughout, so the statement does not exchange a varying family of bounds for a common one. -/
theorem rationalSequenceUpper_union {C q : V}
    (hf : ∀ s, s ∈ˢ C → IsFunction s)
    (hc : ∀ s, s ∈ˢ C → ∀ t, t ∈ˢ C → s ⊆ˢ t ∨ t ⊆ˢ s)
    (hne : ∃ s, s ∈ˢ C) (hq : ∀ s, s ∈ˢ C → IsRationalSequenceUpper s q) :
    IsRationalSequenceUpper (sUnion C) q := by
  obtain ⟨s, hs⟩ := hne
  have hu := chainFunctionUnion_isFunction hf hc
  refine ⟨(hq s hs).1, (hq s hs).2.1, ?_⟩
  intro i hi
  obtain ⟨x, hx⟩ := mem_dom.mp hi
  obtain ⟨t, ht, hit⟩ := mem_sUnion.mp hx
  have hitdom : i ∈ˢ dom t := mem_dom.mpr ⟨x, hit⟩
  have hsub : t ⊆ˢ sUnion C := fun p hp => mem_sUnion.mpr ⟨t, ht, hp⟩
  rw [← ((function_subset_iff (hf t ht) hu).mp hsub).2 i hitdom]
  exact (hq t ht).2.2 i hitdom

/-- **Source:** Jech, Chapter 9, the actual rational chain union in equation (9.11).
**Statement:** The union of any inclusion chain of rational tree sequences is a rational tree sequence on the union of their domains.
**Proof:** The graph union is functional; its ordinal domain is the union of ordinal domains, and each prefix gap is inherited from a member containing that position.
**Formalization:** The conclusion proves the exact graph and length, without an external sequence or an assumed limit node. -/
theorem rationalTreeSequence_union {C : V}
    (hC : ∀ s, s ∈ˢ C → IsRationalTreeSequence s (dom s))
    (hc : ∀ s, s ∈ˢ C → ∀ t, t ∈ˢ C → s ⊆ˢ t ∨ t ⊆ˢ s) :
    IsRationalTreeSequence (sUnion C) (sUnion (image dom C)) := by
  have hu := chainFunctionUnion_isFunction (fun s hs => (hC s hs).function.1) hc
  have ho : IsOrdinal (sUnion (image dom C)) := by
    apply ordinal_union
    intro a ha
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ha
    exact (hC s hs).ordinal
  refine ⟨ho, ⟨hu, sequenceUnion_domain C, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_ran.mp hx
    obtain ⟨s, hs, his⟩ := mem_sUnion.mp hi
    exact (hC s hs).function.2.2 x (mem_ran.mpr ⟨i, his⟩)
  · intro i hi
    obtain ⟨a, ha, hia⟩ := mem_sUnion.mp hi
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ha
    have hsub : s ⊆ˢ sUnion C := fun p hp => mem_sUnion.mpr ⟨s, hs, hp⟩
    have hsU := (function_subset_iff (hC s hs).function.1 hu).mp hsub
    have he : restrict (sUnion C) i = restrict s i := by
      apply function_ext (restrict_isFunction hu i) (restrict_isFunction (hC s hs).function.1 i)
      · rw [dom_restrict_eq_of_subset (Subset.trans ((hC s hs).ordinal.subset_of_mem hia) hsU.1),
          dom_restrict_eq_of_subset ((hC s hs).ordinal.subset_of_mem hia)]
      · intro j hj
        have hji := (mem_dom_restrict.mp hj).2
        have hjs := (hC s hs).ordinal.transitive i j hia hji
        rw [value_restrict hu (hsU.1 j hjs) hji,
          value_restrict (hC s hs).function.1 hjs hji]
        exact (hsU.2 j hjs).symm
    rw [he, ← hsU.2 i hia]
    exact (hC s hs).gaps i hia

/-- **Source:** Jech, Chapter 9, impossibility of an omega-one increasing rational sequence in Theorem 9.16.
**Statement:** Every rational tree sequence has length strictly below omega one.
**Proof:** Its length is an ordinal with an actual injection into omega, so it belongs to the defining Hartogs ordinal.
**Formalization:** This is an internal membership assertion and uses no Choice. -/
theorem IsRationalTreeSequence.length_mem_omegaOne {s a : V}
    (hs : IsRationalTreeSequence s a) : a ∈ˢ hartogs (omega : V) :=
  mem_hartogs_iff.mpr ⟨hs.ordinal, hs.countable_domain.cardinalLE⟩

/-- **Source:** Jech, Chapter 9, countable-branch argument in Theorem 9.16, pp.116–117.
**Statement:** A prefix-closed tree of rational tree sequences of height omega one has only at most countable branches.
**Proof:** An uncountable branch has length omega one; its union then has that exact domain, contradicting the Hartogs bound for an increasing rational sequence.
**Formalization:** The branch is an actual maximal chain, and its union is the internally verified function graph. -/
theorem rationalSequenceTree_branches_countable {T : V}
    (hT : IsOrdinalSequenceTree T (hartogs omega) rationalOrdinalSet)
    (hheight : treeHeight TreeSequenceLT T = hartogs omega)
    (hseq : ∀ s, s ∈ˢ T → IsRationalTreeSequence s (dom s)) :
    ∀ B, IsBranchOn TreeSequenceLT T B → AtMostCountable B := by
  classical
  intro B hB
  apply Classical.byContradiction
  intro hnot
  have hfull := (branch_uncountable_iff_length_omegaOne hT.isTree hheight hB).mp
    (uncountable_iff_not_atMostCountable.mpr hnot)
  have hc : ∀ s, s ∈ˢ B → ∀ t, t ∈ˢ B → s ⊆ˢ t ∨ t ⊆ˢ s := by
    intro s hs t ht
    rcases hB.1.2.trichotomy hs ht with hst | he | hts
    · exact Or.inl hst.1
    · exact Or.inl (he ▸ Subset.refl s)
    · exact Or.inr hts.1
  have hu := rationalTreeSequence_union (fun s hs => hseq s (hB.1.1 s hs)) hc
  have hωsub : (omega : V) ⊆ˢ hartogs omega :=
    (hartogs_ordinal omega).subset_of_mem (cardinalSuccessor_gt ordinal_omega)
  have hlim := infinite_cardinal_isLimit (hartogs_cardinal (omega : V))
    ((ordinal_infinite_iff_omega_subset (hartogs_ordinal omega)).mpr hωsub)
  have hdom : sUnion (image dom B) = hartogs (omega : V) := by
    apply Subset.antisymm
    · intro i hi
      obtain ⟨a, ha, hia⟩ := mem_sUnion.mp hi
      obtain ⟨s, hs, rfl⟩ := mem_image.mp ha
      exact (hartogs_ordinal omega).transitive (dom s) i
        (hT.functions s (hB.1.1 s hs)).1 hia
    · intro i hi
      have hnext := hlim.succ_mem hi
      obtain ⟨s, hs, _⟩ := branch_at_height hT.isTree hB (hfull.symm ▸ hnext)
      have hsB := (mem_inter.mp hs).1
      have hlevel := (mem_treeLevel.mp (mem_inter.mp hs).2).2
      have hds : dom s = vsucc i := (hT.nodeHeight (hB.1.1 s hsB)).symm.trans hlevel
      exact mem_sUnion.mpr ⟨dom s, mem_image.mpr ⟨s, hsB, rfl⟩,
        hds.symm ▸ self_mem_vsucc i⟩
  have hbad := hu.length_mem_omegaOne
  rw [hdom] at hbad
  exact (hartogs_ordinal omega).not_mem_self hbad

end Jech.Chapter09
