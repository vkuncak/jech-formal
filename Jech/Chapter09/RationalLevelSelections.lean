import Jech.Chapter09.RationalLimitBranches
import Jech.Chapter05.CountableChoiceConsequences

/-!
# Selecting the levels of the Aronszajn tree

We now keep track of the properties required of a selected level
$U_\alpha$. Every member is a bounded rational sequence of length
$\alpha$; the level is nonempty and at most countable; its shorter
prefixes lie in the corresponding earlier levels; and every earlier
node extends to it while retaining any prescribed gap above its old
supremum. The last condition is the strengthened form of (9.10) used
in the limit-branch construction.

At zero the level is the singleton containing the empty graph.
At a successor, take **all** allowed one-entry appends to the previous
level. This family is countable because its defining pairs form a
subset of the product of a countable level and the rational set.

At a nonzero countable limit, there are only countably many earlier
nodes. Pair each such node with each rational above its supremum and
select one full-length extension supplied by the limit-branch theorem.
The selected level is the image of this countable set of requests.

All possible node graphs lie in one fixed power set of
$\omega_1\times\mathbb Q$. One actual choice function on the
nonempty subsets of this fixed graph bound suffices for every limit
stage. This makes the selector in the upcoming ordinal recursion an
explicit internal set, rather than an implicit family of unrelated
metalevel choices.

<details class="proof" markdown="1">
<summary>The level invariants</summary>

For a successor prefix shorter than the old length, first restrict the
append back to its old graph and use the previous prefix invariant.
At the old length the restriction is exactly that old graph. To extend
an earlier node to the new level, first extend it to the preceding
level if necessary, then use the gap-preserving append lemma.

For a limit stage, the union of the earlier levels is a rational
extension tree. Its countability uses the explicit countable-union
consequence of Choice. The limit theorem supplies a nonempty candidate
set for every node-and-bound request. Every selected candidate has
the prescribed length, bounds and prefixes by membership in that set.
The same request directly witnesses the extension invariant for the
new level.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, the induction requirements for Theorem 9.16 and equation (9.10).
**Definition:** A selected level consists of bounded nodes of its exact ordinal length, is nonempty and at most countable, contains the appropriate prefixes in earlier levels, and extends every earlier node with any old rational gap.
**Rationale:** These are the invariants which must be verified at each step of the actual level recursion.
**Formalization:** The assignment of earlier internal sets is a semantic class parameter; every level and the bounded graph of earlier levels are actual sets. -/
structure IsRationalLevelAt (F : V → V) (U a : V) : Prop where
  /-- The level index is an ordinal. -/
  ordinal : IsOrdinal a
  /-- Nodes are bounded rational graphs of exactly the indexed length. -/
  nodes : U ⊆ˢ rationalTreeSequences a
  /-- The level contains at most countably many nodes. -/
  countable : AtMostCountable U
  /-- No level is empty. -/
  inhabited : ∃ s, s ∈ˢ U
  /-- Proper prefixes belong to the selected earlier levels. -/
  prefixes : ∀ s, s ∈ˢ U → ∀ b, b ∈ˢ a → restrict s b ∈ˢ F b
  /-- Every earlier node extends to this level retaining any prescribed old gap. -/
  extension : ∀ b, b ∈ˢ a → ∀ s, s ∈ˢ F b → ∀ q, HasRationalSequenceGap s q →
    ∃ t, t ∈ˢ U ∧ s ⊆ˢ t ∧ HasRationalSequenceGap t q

/-- **Source:** Jech, Chapter 9, the old tree below a stage in Theorem 9.16.
**Definition:** The earlier node carrier is the union of all selected levels at smaller indices.
**Rationale:** This is the actual tree to which the countable-limit extension theorem applies.
**Formalization:** Replacement and Union form an internal set from the bounded earlier assignment. -/
noncomputable def earlierRationalTree (F : V → V) (a : V) : V := sUnion (image F a)

/-- **Source:** Jech, Chapter 9, exact lengths in the level construction of Theorem 9.16.
**Statement:** Every earlier node belongs to the selected level at its actual domain and is bounded at precisely that length.
**Proof:** A witness to union membership lies at some earlier level; its function-domain equality identifies that level with the actual graph domain.
**Formalization:** This prevents confusing membership in the old union with membership at a prescribed level. -/
theorem earlierRationalTree_node {F : V → V} {a s : V}
    (hprev : ∀ b, b ∈ˢ a → IsRationalLevelAt F (F b) b)
    (hs : s ∈ˢ earlierRationalTree F a) :
    dom s ∈ˢ a ∧ s ∈ˢ F (dom s) ∧ s ∈ˢ rationalTreeSequences (dom s) := by
  obtain ⟨U, hU, hsU⟩ := mem_sUnion.mp hs
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hU
  have hnode := (hprev b hb).nodes s hsU
  have hd := (mem_rationalTreeSequences.mp hnode).1.function.2.1
  rw [hd]
  exact ⟨hb, hsU, hnode⟩

/-- **Source:** Jech, Chapter 9, applying (9.10) below a limit in Theorem 9.16.
**Statement:** Levels satisfying the preceding invariants form a rational extension tree below their ordinal bound.
**Proof:** Exact node lengths recover the appropriate level for each prefix or extension, and the previous level invariants provide the required nodes.
**Formalization:** The conclusion concerns the actual earlier-level union. -/
theorem earlierRationalTree_extensionTree {F : V → V} {a : V} (ha : IsOrdinal a)
    (hprev : ∀ b, b ∈ˢ a → IsRationalLevelAt F (F b) b) :
    IsRationalExtensionTree (earlierRationalTree F a) a := by
  refine ⟨ha, ?_, ?_, ?_⟩
  · intro s hs
    have h := earlierRationalTree_node hprev hs
    exact ⟨h.1, h.2.2⟩
  · intro s hs b hb
    have h := earlierRationalTree_node hprev hs
    have hba := ha.transitive _ _ h.1 hb
    exact mem_sUnion.mpr ⟨F b, mem_image.mpr ⟨b, hba, rfl⟩,
      (hprev (dom s) h.1).prefixes s h.2.1 b hb⟩
  · intro s hs b hb hsb q hq
    have h := earlierRationalTree_node hprev hs
    obtain ⟨t, ht, hst, htq⟩ := (hprev b hb).extension (dom s) hsb s h.2.1 q hq
    have htd := (mem_rationalTreeSequences.mp ((hprev b hb).nodes t ht)).1.function.2.1
    exact ⟨t, mem_sUnion.mpr ⟨F b, mem_image.mpr ⟨b, hb, rfl⟩, ht⟩, htd, hst, htq⟩

/-- **Source:** Jech, Chapter 9, countability of the old tree at a countable limit stage, p.117.
**Statement:** Countably many earlier countable levels have an at most countable node union under explicit Choice.
**Proof:** The range of the earlier-level assignment is at most countable, and the established countable-union theorem applies.
**Formalization:** The countable union and its family are actual internal sets.
**Axiom note:** Only the proved countable-choice consequence of the supplied AC hypothesis is used here. -/
theorem earlierRationalTree_countable (hAC : AxiomOfChoice V) {F : V → V} {a : V}
    (ha : AtMostCountable a) (hprev : ∀ b, b ∈ˢ a → IsRationalLevelAt F (F b) b) :
    AtMostCountable (earlierRationalTree F a) := by
  apply countableChoice_union hAC.countableChoice (atMostCountable_image ha F)
  intro U hU
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hU
  exact (hprev b hb).countable

/-- **Source:** Jech, Chapter 9, initial level in Theorem 9.16.
**Statement:** The singleton empty-node level satisfies all level invariants at zero.
**Proof:** Its only node is the verified empty sequence with a gap below one, and all earlier-level conditions are vacuous.
**Formalization:** The root carrier is the literal singleton of the empty graph. -/
theorem rationalLevel_zero (F : V → V) : IsRationalLevelAt F (sing empty) (empty : V) := by
  refine ⟨ordinal_empty, ?_, Or.inl (finiteSet_singleton empty),
    ⟨empty, mem_sing.mpr rfl⟩, ?_, ?_⟩
  · intro s hs
    have he := mem_sing.mp hs
    subst s
    exact mem_rationalTreeSequences.mpr ⟨empty_rationalTreeSequence, rationalOrdinalOne,
      empty_rationalSequenceGap_iff.mpr ⟨rationalOrdinalOne_mem,
        (treeRationalLT_iff rationalOrdinalZero_mem rationalOrdinalOne_mem).mpr rationalOrdinalZero_lt_one⟩⟩
  · exact fun _ _ b hb => (not_mem_empty b hb).elim
  · exact fun b hb => (not_mem_empty b hb).elim

/-- **Source:** Jech, Chapter 9, all permitted successor appends in Theorem 9.16, p.117.
**Definition:** The successor level is the image of all pairs of an old node and a rational with an old gap under the actual append operation.
**Rationale:** Retaining all permissible rational appends makes the extension invariant immediate and preserves countability.
**Formalization:** Both the request family and its append image are bounded internal sets. -/
noncomputable def rationalSuccessorLevel (U a : V) : V :=
  image (fun p => sequenceAppend (pairFirst p) a (pairSecond p))
    (sep (prod U rationalOrdinalSet) (fun p => HasRationalSequenceGap (pairFirst p) (pairSecond p)))

/-- **Source:** Jech, Chapter 9, successor-level membership in Theorem 9.16.
**Statement:** A successor-level node is exactly a permitted append to an old node.
**Proof:** Unpack the request pair and the append image; rational membership follows from the gap condition in the reverse direction.
**Formalization:** The characterization gives literal equality of the resulting internal graph. -/
theorem mem_rationalSuccessorLevel {U a t : V} :
    t ∈ˢ rationalSuccessorLevel U a ↔
      ∃ s, s ∈ˢ U ∧ ∃ q, HasRationalSequenceGap s q ∧ t = sequenceAppend s a q := by
  constructor
  · intro ht
    obtain ⟨p, hp, he⟩ := mem_image.mp ht
    have hpp := mem_sep.mp hp
    obtain ⟨s, hs, q, _, rfl⟩ := mem_prod.mp hpp.1
    rw [pairFirst_kpair, pairSecond_kpair] at he
    have hg : HasRationalSequenceGap s q := by
      simpa only [pairFirst_kpair, pairSecond_kpair] using hpp.2
    exact ⟨s, hs, q, hg, he⟩
  · rintro ⟨s, hs, q, hq, rfl⟩
    refine mem_image.mpr ⟨kpair s q, mem_sep.mpr ⟨kpair_mem_prod.mpr ⟨hs, hq.1⟩, ?_⟩, ?_⟩
    · simpa only [pairFirst_kpair, pairSecond_kpair] using hq
    · rw [pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 9, the successor induction step for Theorem 9.16 and (9.10).
**Statement:** All earlier valid levels yield a valid successor level by taking every permitted append to the preceding level.
**Proof:** The append lemmas give bounded nodes and prefixes, the request product is countable, and an old node first extends to the previous level and then appends within its prescribed bound.
**Formalization:** The resulting level is the actual append image, with exact successor domains and all six verified invariants. -/
theorem rationalSuccessorLevel_spec {F : V → V} {a : V} (ha : IsOrdinal a)
    (hprev : ∀ b, b ∈ˢ vsucc a → IsRationalLevelAt F (F b) b) :
    IsRationalLevelAt F (rationalSuccessorLevel (F a) a) (vsucc a) := by
  have hA := hprev a (self_mem_vsucc a)
  have hcount : AtMostCountable (rationalSuccessorLevel (F a) a) :=
    atMostCountable_image (atMostCountable_subset
      (atMostCountable_prod hA.countable (Or.inr treeRational_countable)) sep_subset) _
  have hext : ∀ b, b ∈ˢ vsucc a → ∀ s, s ∈ˢ F b → ∀ q,
      HasRationalSequenceGap s q → ∃ t, t ∈ˢ rationalSuccessorLevel (F a) a ∧
        s ⊆ˢ t ∧ HasRationalSequenceGap t q := by
    intro b hb s hs q hq
    have hold : ∃ z, z ∈ˢ F a ∧ s ⊆ˢ z ∧ HasRationalSequenceGap z q := by
      rcases mem_vsucc.mp hb with hb | he
      · exact hA.extension b hb s hs q hq
      · subst b
        exact ⟨s, hs, Subset.refl s, hq⟩
    obtain ⟨z, hz, hsz, hzq⟩ := hold
    have hzs := (mem_rationalTreeSequences.mp (hA.nodes z hz)).1
    obtain ⟨v, _, happ, hnew⟩ := rationalTreeSequence_append_below hzs hzq
    have hgap := happ.gaps a (self_mem_vsucc a)
    rw [sequenceAppend_restrict_domain hzs.sequence v, value_sequenceAppend_last hzs.sequence v] at hgap
    exact ⟨sequenceAppend z a v, mem_rationalSuccessorLevel.mpr ⟨z, hz, v, hgap, rfl⟩,
      Subset.trans hsz (subset_binUnion_left z (sing (kpair a v))), hnew⟩
  refine ⟨ha.succ, ?_, hcount, ?_, ?_, hext⟩
  · intro t ht
    obtain ⟨s, hs, q, hq, rfl⟩ := mem_rationalSuccessorLevel.mp ht
    exact rationalTreeSequence_append_mem (mem_rationalTreeSequences.mp (hA.nodes s hs)).1 hq
  · obtain ⟨s, hs⟩ := hA.inhabited
    obtain ⟨_, q, hq⟩ := mem_rationalTreeSequences.mp (hA.nodes s hs)
    exact ⟨sequenceAppend s a q, mem_rationalSuccessorLevel.mpr ⟨s, hs, q, hq, rfl⟩⟩
  · intro t ht b hb
    obtain ⟨s, hs, q, _, rfl⟩ := mem_rationalSuccessorLevel.mp ht
    have hss := (mem_rationalTreeSequences.mp (hA.nodes s hs)).1.sequence
    rcases mem_vsucc.mp hb with hb | rfl
    · have he : restrict (sequenceAppend s a q) b = restrict s b :=
        (restrict_restrict_subset (sequenceAppend s a q) (ha.subset_of_mem hb)).symm.trans
          (congrArg (fun t => restrict t b) (sequenceAppend_restrict_domain hss q))
      rw [he]
      exact hA.prefixes s hs b hb
    · rw [sequenceAppend_restrict_domain hss q]
      exact hs

end Jech.Chapter09
