import Jech.Chapter09.RationalSupremumBranches
import Jech.Chapter09.Aronszajn

/-!
# Rational-supremum candidates for the existing level recursion

The refined branch argument does not require changing the recursion
that already constructs an Aronszajn tree. Its successor clause takes
every permitted rational append. Thus, below a limit stage, the old
node carrier has precisely the extra append-closure property needed
for the refined limit argument.

Consequently every old-node/bound request has a candidate whose real
supremum is rational. We can keep the same candidate sets and the same
recursive equations, and choose a selector which prefers a rational-
supremum candidate whenever one exists. All the previously checked
height, countability, prefix, extension and branch conclusions then
apply to this selector without alteration.

<details class="proof" markdown="1">
<summary>Connecting the refined branches to the actual recursion</summary>

A node in the earlier-level union belongs to the level indexed by its
actual graph domain. The successor equation therefore puts each of
its permitted appends in the next level, provided that level is still
below the current bound. This proves append closure.

The refined limit theorem gives a full-length rational-supremum graph
whose proper prefixes belong to the earlier union. Each prefix has
its restriction domain as its exact length, so membership in that union
identifies the correct earlier level. These are exactly the original
candidate-set conditions.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, the all-appends successor clause used in the special-Aronszajn refinement after Theorem 9.16.
**Statement:** Below any countable stage of the actual Aronszajn level recursion, every permitted append whose new length is still below that stage belongs to the earlier-level union.
**Proof:** Identify the old node's level with its domain, apply the exact successor-level equation, and include that level in the earlier union.
**Formalization:** This closure holds for every valid internal selector, before any rational-supremum preference is imposed.
**Axiom note:** The level specification uses the displayed AC hypothesis. -/
theorem earlierAronszajnTree_append (hAC : AxiomOfChoice V) {c a s v : V}
    (hc : IsChoiceFunction c rationalSequenceChoiceFamily) (ha : a ∈ˢ hartogs omega)
    (hs : s ∈ˢ earlierRationalTree (aronszajnLevel c) a)
    (hv : HasRationalSequenceGap s v) (hnext : vsucc (dom s) ∈ˢ a) :
    sequenceAppend s (dom s) v ∈ˢ earlierRationalTree (aronszajnLevel c) a := by
  have hprev := fun b hb => aronszajnLevel_spec hAC hc b
    ((hartogs_ordinal omega).transitive a b ha hb)
  have hnode := earlierRationalTree_node hprev hs
  have hd : IsOrdinal (dom s) := ((hartogs_ordinal omega).mem ha).mem hnode.1
  have ht : sequenceAppend s (dom s) v ∈ˢ aronszajnLevel c (vsucc (dom s)) := by
    rw [aronszajnLevel_succ c hd]
    exact mem_rationalSuccessorLevel.mpr ⟨s, hnode.2.1, v, hv, rfl⟩
  exact mem_sUnion.mpr ⟨aronszajnLevel c (vsucc (dom s)),
    mem_image.mpr ⟨vsucc (dom s), hnext, rfl⟩, ht⟩

/-- **Source:** Jech, Chapter 9, the rational-valued refinement after Theorem 9.16, p.117.
**Statement:** Every limit-stage extension request in the actual Aronszajn recursion has a candidate with rational supremum.
**Proof:** The earlier-level union is an extension tree closed under all permitted appends; apply the refined branch theorem, then identify every prefix's exact earlier level by its graph domain.
**Formalization:** The witness belongs to the original actual candidate family, so the existing recursive rule can be reused with a more careful selector.
**Axiom note:** The bounded branch recursion and earlier-level specification use explicit AC. -/
theorem rationalLimitCandidates_hasRationalSupremum (hAC : AxiomOfChoice V)
    {c a x q : V} (hc : IsChoiceFunction c rationalSequenceChoiceFamily)
    (ha : IsLimitOrdinal a) (haω : a ∈ˢ hartogs omega)
    (hx : x ∈ˢ earlierRationalTree (aronszajnLevel c) a)
    (hq : HasRationalSequenceGap x q) :
    ∃ y, y ∈ˢ rationalLimitCandidates (graph a (aronszajnLevel c)) a x q ∧
      HasRationalSupremum y := by
  have hprev := fun b hb => aronszajnLevel_spec hAC hc b
    ((hartogs_ordinal omega).transitive a b haω hb)
  have hT := earlierRationalTree_extensionTree ha.1 hprev
  have hcount : AtMostCountable a :=
    atMostCountable_iff_cardinalLE_omega.mpr (mem_hartogs_iff.mp haω).2
  have happend := fun s hs v hv hn => earlierAronszajnTree_append hAC hc haω
    (s := s) (v := v) hs hv hn
  obtain ⟨y, hy, hxy, hyq, hp, hsup⟩ :=
    rational_limit_rational_supremum hAC hT ha hcount happend hx hq
  refine ⟨y, mem_sep.mpr ⟨hy, hxy, hyq, ?_⟩, hsup⟩
  intro b hb
  rw [value_graph_on a (aronszajnLevel c) hb]
  have hnode := earlierRationalTree_node hprev (hp b hb)
  have hys := (mem_rationalTreeSequences.mp hy).1
  have hd : dom (restrict y b) = b :=
    dom_restrict_eq_of_subset (hys.function.2.1.symm ▸ ha.1.subset_of_mem hb)
  rw [hd] at hnode
  exact hnode.2.1

end Jech.Chapter09
