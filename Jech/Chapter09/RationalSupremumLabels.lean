import Jech.Chapter09.RationalTreeSequences

/-!
# Refining node labels to rational suprema

After Theorem 9.16 the source observes that a more careful construction
can give a strictly increasing **rational-valued** map. We implement
that refinement by arranging that the real supremum of every node is
itself a rational real. The previously proved strict comparison of
node suprema then becomes strict comparison of rational labels.

Successor nodes already have rational supremum: their last entry is
their greatest value. At a limit stage, it will be necessary to force
the chosen entries to be cofinal below one prescribed rational. For
that purpose the append lemma below allows us simultaneously to pass
any specified smaller rational and to retain the old upper gap.

<details class="proof" markdown="1">
<summary>The successor and finite-step facts</summary>

For an append by $q$, every old entry and zero lie below $q$, while
the new last entry equals $q$. Its real supremum is therefore exactly
the principal rational cut for $q$.

Suppose a common old upper bound is $r_0<q$ and a scheduled rational
$p$ also lies below $q$. Choose $v$ between the larger of $p,r_0$
and $q$, and then choose $w$ with $v<w<q$. Appending $v$ passes $p$
and leaves the new sequence bounded by $w$, so a gap below $q$ remains.
The rational code of a rational supremum is unique by the rational-real
embedding. Separation followed by union of that singleton recovers it
without another selection principle.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, the special-Aronszajn refinement after Theorem 9.16, p.117.
**Definition:** A node has a rational supremum if its normalized real supremum equals the real image of an actual rational code.
**Rationale:** This extra invariant converts the already checked real-valued specialization into a rational-valued one.
**Formalization:** Equality is through the proved rational-real embedding, not a literal identification of the two carriers. -/
def HasRationalSupremum (s : V) : Prop :=
  ∃ q, q ∈ˢ rationalOrdinalSet ∧ rationalSequenceSup s = rationalOrdinalReal q

/-- **Source:** Jech, Chapter 9, upper bounds in the refined Aronszajn limit construction.
**Statement:** A positive pointwise rational upper bound is a non-strict upper bound of the node's real supremum.
**Proof:** Every cut in the defining union, including zero, is contained in the rational upper-bound cut.
**Formalization:** The conclusion is literal inclusion of the actual real cuts. -/
theorem rationalSequenceSup_le_upper {s a q : V}
    (hs : IsRationalTreeSequence s a) (hq : IsRationalSequenceUpper s q) :
    rationalSequenceSup s ⊆ˢ rationalOrdinalReal q := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_sUnion.mp hx
  rcases mem_binUnion.mp hy with hy | hy
  · have he := mem_sing.mp hy
    subst y
    exact ((treeRationalReal_lt_iff rationalOrdinalZero_mem hq.1).mpr hq.2.1).1 x hxy
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact ((treeRationalReal_lt_iff (function_value_mem hs.function (hs.function.2.1 ▸ hi)) hq.1).mpr
      (hq.2.2 i hi)).1 x hxy

/-- **Source:** Jech, Chapter 9, rational labels at successor levels in the special-Aronszajn refinement.
**Statement:** A permitted rational append has real supremum exactly equal to its last rational entry.
**Proof:** The last value belongs to the defining supremum family; every earlier value and zero are strictly below it.
**Formalization:** This computes the supremum of the actual appended graph, including an append to the empty node. -/
theorem rationalSequenceSup_append {s a q : V}
    (hs : IsRationalTreeSequence s a) (hq : HasRationalSequenceGap s q) :
    rationalSequenceSup (sequenceAppend s a q) = rationalOrdinalReal q := by
  have ht := hs.append hq
  apply Subset.antisymm
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion.mp hx
    rcases mem_binUnion.mp hy with hy | hy
    · have he := mem_sing.mp hy
      subst y
      exact ((treeRationalReal_lt_iff rationalOrdinalZero_mem hq.1).mpr hq.upper.2.1).1 x hxy
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      have hia : i ∈ˢ vsucc a := ht.function.2.1 ▸ hi
      rcases mem_vsucc.mp hia with hi | rfl
      · rw [value_sequenceAppend_of_mem hs.sequence q hi] at hxy
        exact ((treeRationalReal_lt_iff (function_value_mem hs.function hi) hq.1).mpr
          (hq.upper.2.2 i (hs.function.2.1.symm ▸ hi))).1 x hxy
      · rwa [value_sequenceAppend_last hs.sequence q] at hxy
  · have hlast : a ∈ˢ dom (sequenceAppend s a q) := ht.function.2.1.symm ▸ self_mem_vsucc a
    have h := rationalSequenceSup_value_le hlast
    rwa [value_sequenceAppend_last hs.sequence q] at h

/-- **Source:** Jech, Chapter 9, the root of the special-Aronszajn refinement.
**Statement:** The empty node has rational supremum zero.
**Proof:** Apply the normalized empty-supremum identity.
**Formalization:** The witness is the actual rational zero code. -/
theorem empty_hasRationalSupremum : HasRationalSupremum (empty : V) :=
  ⟨rationalOrdinalZero, rationalOrdinalZero_mem, rationalSequenceSup_empty⟩

/-- **Source:** Jech, Chapter 9, successor nodes in the special-Aronszajn refinement.
**Statement:** Every permitted append has a rational supremum, independently of whether the old node did.
**Proof:** Its last entry is the exact supremum by the append calculation.
**Formalization:** The appended graph itself is the subject of the rational-supremum predicate. -/
theorem append_hasRationalSupremum {s a q : V}
    (hs : IsRationalTreeSequence s a) (hq : HasRationalSequenceGap s q) :
    HasRationalSupremum (sequenceAppend s a q) :=
  ⟨q, hq.1, rationalSequenceSup_append hs hq⟩

/-- **Source:** Jech, Chapter 9, finite-step forcing of a rational limit supremum in the refinement after Theorem 9.16.
**Statement:** Below an old rational upper gap, one can append a value above any specified smaller rational and retain a gap below the old upper rational.
**Proof:** Insert an append value above both the intermediate old bound and the specified smaller rational, then insert one more rational to bound the new graph.
**Formalization:** The result gives the exact gap witnesses for the literal append and the scheduled strict comparison. -/
theorem rational_append_above_below {s a p q : V}
    (hs : IsRationalTreeSequence s a) (hq : HasRationalSequenceGap s q)
    (hp : p ∈ˢ rationalOrdinalSet) (hpq : TreeRationalLT p q) :
    ∃ v, HasRationalSequenceGap s v ∧
      HasRationalSequenceGap (sequenceAppend s a v) q ∧ TreeRationalLT p v := by
  obtain ⟨hqm, r, hr, hrq⟩ := hq
  have hmid : ∃ v, v ∈ˢ rationalOrdinalSet ∧ TreeRationalLT r v ∧ TreeRationalLT p v ∧ TreeRationalLT v q := by
    rcases treeRationalLinearOrder.trichotomy hr.1 hp with hrp | he | hpr
    · obtain ⟨v, hv, hpv, hvq⟩ := treeRational_between hp hqm hpq
      exact ⟨v, hv, treeRationalLinearOrder.trans hr.1 hp hv hrp hpv, hpv, hvq⟩
    · subst p
      obtain ⟨v, hv, hrv, hvq⟩ := treeRational_between hr.1 hqm hrq
      exact ⟨v, hv, hrv, hrv, hvq⟩
    · obtain ⟨v, hv, hrv, hvq⟩ := treeRational_between hr.1 hqm hrq
      exact ⟨v, hv, hrv, treeRationalLinearOrder.trans hp hr.1 hv hpr hrv, hvq⟩
  obtain ⟨v, hv, hrv, hpv, hvq⟩ := hmid
  obtain ⟨w, hw, hvw, hwq⟩ := treeRational_between hv hqm hvq
  have hg : HasRationalSequenceGap s v := ⟨hv, r, hr, hrv⟩
  have ht := hs.append hg
  refine ⟨v, hg, ⟨hqm, w, ⟨hw, ?_, ?_⟩, hwq⟩, hpv⟩
  · exact treeRationalLinearOrder.trans rationalOrdinalZero_mem hv hw hg.upper.2.1 hvw
  · intro i hi
    have hia : i ∈ˢ vsucc a := ht.function.2.1 ▸ hi
    rcases mem_vsucc.mp hia with hi | rfl
    · rw [value_sequenceAppend_of_mem hs.sequence v hi]
      exact treeRationalLinearOrder.trans (function_value_mem hs.function hi) hv hw
        (hg.upper.2.2 i (hs.function.2.1.symm ▸ hi)) hvw
    · rw [value_sequenceAppend_last hs.sequence v]
      exact hvw

/-- **Source:** Jech, Chapter 9, the rational-valued specialization in the refinement after Theorem 9.16.
**Definition:** Recover the rational label by separating all rational codes whose real image is the node supremum, then taking their union.
**Rationale:** When a rational supremum exists, injectivity makes the separated family a singleton.
**Formalization:** This canonical internal operation consumes no additional Choice. -/
noncomputable def rationalSupremumValue (s : V) : V :=
  sUnion (sep rationalOrdinalSet (fun q => rationalOrdinalReal q = rationalSequenceSup s))

/-- **Source:** Jech, Chapter 9, rational label recovery for the special-Aronszajn refinement.
**Statement:** If a node has rational supremum, the recovered label is an actual rational and its real image equals that supremum.
**Proof:** The separating family is the singleton containing the witnessed rational, by injectivity of the rational-real embedding.
**Formalization:** The conclusion validates the specified internal label operation. -/
theorem rationalSupremumValue_spec {s : V} (hs : HasRationalSupremum s) :
    rationalSupremumValue s ∈ˢ rationalOrdinalSet ∧
      rationalSequenceSup s = rationalOrdinalReal (rationalSupremumValue s) := by
  obtain ⟨q, hq, he⟩ := hs
  have hsing : sep rationalOrdinalSet (fun r => rationalOrdinalReal r = rationalSequenceSup s) = sing q := by
    apply ext
    intro r
    constructor
    · intro hr
      have h := mem_sep.mp hr
      apply mem_sing.mpr
      exact principalCut_injective rationalOrdinalLT_linearOrder h.1 hq (h.2.trans he)
    · intro hr
      have h := mem_sing.mp hr
      subst r
      exact mem_sep.mpr ⟨hq, he.symm⟩
  rw [rationalSupremumValue, hsing, sUnion_sing]
  exact ⟨hq, he⟩

end Jech.Chapter09
