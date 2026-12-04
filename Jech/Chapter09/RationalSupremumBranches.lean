import Jech.Chapter09.RationalLimitBranches
import Jech.Chapter09.RationalSupremumLabels

/-!
# Choosing a limit branch with an exact rational supremum

The extra care needed for a special Aronszajn tree is concentrated at
limit levels. An arbitrary bounded branch may have an irrational
supremum. We instead prescribe a rational $r$ and force the branch
values to be cofinal below $r$.

There are two countable lists of requirements. An enumeration of the
limit ordinal makes the successive nodes reach every earlier level.
An enumeration of the rationals makes their values eventually pass
every rational less than $r$. At each step we first reach the scheduled
level, then append a permitted rational value above the scheduled
rational when it is below $r$. A smaller gap below $r$ is retained at
every finite step.

The required additional tree hypothesis is concrete: every permitted
successor append whose length is still below the limit belongs to the
old tree. The all-appends successor clause of Aronszajn's construction
will supply exactly this hypothesis.

<details class="proof" markdown="1">
<summary>The two requirements and their union</summary>

The bounded node recursion constructs an actual omega sequence, starting
at the given node. Its successive values extend one another. Their
union is therefore a function and a rational tree sequence. The ordinal
requirements give its exact domain and put each proper prefix in the
old tree. The common upper bound puts its real supremum below the
principal cut for $r$.

Conversely, a rational in that principal cut occurs in the rational
enumeration. The corresponding requirement puts it below an actual
entry of a later node, hence below an entry of the union. Its rational
cut is consequently contained in the union's supremum. This proves
equality with the prescribed rational real, not merely an inequality.
To meet a request for a gap below $q$, first place $r$ strictly between
the old supremum and $q$; the exact-supremum branch then retains that
requested gap.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private theorem rational_refinement_above_two {a b c : V} (ha : IsLimitOrdinal a)
    (hb : b ∈ˢ a) (hc : c ∈ˢ a) : ∃ d, d ∈ˢ a ∧ b ∈ˢ d ∧ c ∈ˢ d := by
  rcases (ha.1.mem hb).trichotomy (ha.1.mem hc) with hbc | he | hcb
  · exact ⟨vsucc c, ha.succ_mem hc, mem_vsucc.mpr (Or.inl hbc), self_mem_vsucc c⟩
  · exact ⟨vsucc c, ha.succ_mem hc, he ▸ self_mem_vsucc c, self_mem_vsucc c⟩
  · exact ⟨vsucc b, ha.succ_mem hb, self_mem_vsucc b, mem_vsucc.mpr (Or.inl hcb)⟩

/-- **Source:** Jech, Chapter 9, the special-Aronszajn refinement after Theorem 9.16, p.117.
**Statement:** In a countable-limit rational extension tree closed under permitted successor appends, an old node with a gap below r extends to a full-length branch whose real supremum is exactly the rational real r.
**Proof:** Schedule both all earlier levels and all rational values below r, retain a smaller gap at each finite step, and take the union of the actual extending node sequence.
**Formalization:** Both schedules, the node sequence and its union are internal graphs; the exact supremum identity is proved by both cut inclusions.
**Axiom note:** The simultaneous bounded next-node choices use explicit AC. -/
theorem rational_limit_exact_supremum (hAC : AxiomOfChoice V) {T a x r : V}
    (hT : IsRationalExtensionTree T a) (ha : IsLimitOrdinal a)
    (hcount : AtMostCountable a)
    (happend : ∀ s, s ∈ˢ T → ∀ v, HasRationalSequenceGap s v →
      vsucc (dom s) ∈ˢ a → sequenceAppend s (dom s) v ∈ˢ T)
    (hx : x ∈ˢ T) (hxr : HasRationalSequenceGap x r) :
    ∃ y, IsRationalTreeSequence y a ∧ x ⊆ˢ y ∧
      IsRationalSequenceUpper y r ∧ rationalSequenceSup y = rationalOrdinalReal r ∧
      ∀ b, b ∈ˢ a → restrict y b ∈ˢ T := by
  classical
  obtain ⟨e, he⟩ := projectsOnto_of_cardinalLE hcount.cardinalLE ⟨dom x, (hT.nodes x hx).1⟩
  obtain ⟨j, hj⟩ := (treeRational_countable (V := V)).symm
  let S := sep T (fun s => HasRationalSequenceGap s r)
  let E := fun n s t : V => s ⊆ˢ t ∧ value e n ∈ˢ dom t ∧
    (TreeRationalLT (value j n) r → ∃ i, i ∈ˢ dom t ∧ TreeRationalLT (value j n) (value t i))
  have hserial : ∀ n, n ∈ˢ omega → ∀ s, s ∈ˢ S → ∃ t, t ∈ˢ S ∧ E n s t := by
    intro n hn s hs
    have hs' := mem_sep.mp hs
    obtain ⟨b, hb, hsb, heb⟩ := rational_refinement_above_two ha
      (hT.nodes s hs'.1).1 (function_value_mem he.1 hn)
    obtain ⟨z, hz, hdz, hsz, hzr⟩ := hT.extension s hs'.1 b hb hsb r hs'.2
    have hzs := (mem_rationalTreeSequences.mp (hT.nodes z hz).2).1
    have hv : ∃ v, HasRationalSequenceGap z v ∧
        HasRationalSequenceGap (sequenceAppend z (dom z) v) r ∧
        (TreeRationalLT (value j n) r → TreeRationalLT (value j n) v) := by
      by_cases hpr : TreeRationalLT (value j n) r
      · obtain ⟨v, hgv, hgr, hpv⟩ := rational_append_above_below hzs hzr
          (function_value_mem hj.1 hn) hpr
        exact ⟨v, hgv, hgr, fun _ => hpv⟩
      · obtain ⟨v, hgv, hgr, _⟩ := rational_append_above_below hzs hzr
          rationalOrdinalZero_mem hzr.upper.2.1
        exact ⟨v, hgv, hgr, fun h => (hpr h).elim⟩
    obtain ⟨v, hgv, hgr, hpv⟩ := hv
    have ht := hzs.append hgv
    have hzt : z ⊆ˢ sequenceAppend z (dom z) v :=
      fun p hp => mem_binUnion.mpr (Or.inl hp)
    refine ⟨sequenceAppend z (dom z) v, mem_sep.mpr ⟨happend z hz v hgv ?_, hgr⟩,
      Subset.trans hsz hzt, ?_, ?_⟩
    · exact hdz.symm ▸ ha.succ_mem hb
    · rw [ht.function.2.1, hdz]
      exact mem_vsucc.mpr (Or.inl heb)
    · intro hpr
      refine ⟨dom z, ht.function.2.1.symm ▸ self_mem_vsucc (dom z), ?_⟩
      rw [value_sequenceAppend_last hzs.sequence v]
      exact hpv hpr
  obtain ⟨f, hf, hzero, hnext⟩ := countable_node_recursion hAC E (mem_sep.mpr ⟨hx, hxr⟩) hserial
  let C := ran f
  have hN : ∀ n, n ∈ˢ omega → value f n ∈ˢ C :=
    fun n hn => value_mem_ran hf.1 (hf.2.1.symm ▸ hn)
  have hCnode : ∀ s, s ∈ˢ C → s ∈ˢ T ∧ HasRationalSequenceGap s r :=
    fun s hs => mem_sep.mp (hf.2.2 s hs)
  have hC : ∀ s, s ∈ˢ C → IsRationalTreeSequence s (dom s) :=
    fun s hs => (mem_rationalTreeSequences.mp (hT.nodes s (hCnode s hs).1).2).1
  have hc : ∀ s, s ∈ˢ C → ∀ t, t ∈ˢ C → s ⊆ˢ t ∨ t ⊆ˢ s :=
    omegaNodeSequence_range_chain hf (fun n hn => (hnext n hn).1)
  have hreaches : ∀ b, b ∈ˢ a → ∃ n, n ∈ˢ omega ∧ b ∈ˢ dom (value f n) := by
    intro b hb
    obtain ⟨n, hn⟩ := mem_ran.mp (he.2.symm ▸ hb)
    have hnω : n ∈ˢ omega := he.1.2.1 ▸ mem_dom.mpr ⟨b, hn⟩
    have hreach := (hnext n hnω).2.1
    rw [value_eq_of_pair he.1.1 hn] at hreach
    exact ⟨vsucc n, vsucc_mem_omega hnω, hreach⟩
  have hdom : sUnion (image dom C) = a := by
    apply Subset.antisymm
    · intro b hb
      obtain ⟨d, hd, hbd⟩ := mem_sUnion.mp hb
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hd
      exact ha.1.transitive _ _ (hT.nodes s (hCnode s hs).1).1 hbd
    · intro b hb
      obtain ⟨n, hn, hbn⟩ := hreaches b hb
      exact mem_sUnion.mpr ⟨dom (value f n),
        mem_image.mpr ⟨value f n, hN n hn, rfl⟩, hbn⟩
  have hy : IsRationalTreeSequence (sUnion C) a := hdom ▸ rationalTreeSequence_union hC hc
  have hupper : IsRationalSequenceUpper (sUnion C) r :=
    rationalSequenceUpper_union (fun s hs => (hC s hs).function.1) hc
      ⟨value f empty, hN empty empty_mem_omega⟩ (fun s hs => (hCnode s hs).2.upper)
  have hsup : rationalSequenceSup (sUnion C) = rationalOrdinalReal r := by
    apply Subset.antisymm (rationalSequenceSup_le_upper hy hupper)
    intro p hp
    have hpr := mem_principalCut.mp hp
    obtain ⟨n, hn⟩ := mem_ran.mp (hj.2.2.symm ▸ hpr.1)
    have hnω : n ∈ˢ omega := hj.1.2.1 ▸ mem_dom.mpr ⟨p, hn⟩
    have hpass := (hnext n hnω).2.2
    rw [value_eq_of_pair hj.1.1 hn] at hpass
    obtain ⟨i, hi, hpi⟩ := hpass ((treeRationalLT_iff hpr.1 hxr.1).mpr hpr.2)
    have htC := hN (vsucc n) (vsucc_mem_omega hnω)
    have htunion : value f (vsucc n) ⊆ˢ sUnion C :=
      fun z hz => mem_sUnion.mpr ⟨value f (vsucc n), htC, hz⟩
    have heval := ((function_subset_iff (hC _ htC).function.1 hy.function.1).mp htunion).2 i hi
    rw [heval] at hpi
    have hiU := dom_mono htunion i hi
    have hvi := function_value_mem hy.function (hy.function.2.1 ▸ hiU)
    exact rationalSequenceSup_value_le hiU p (mem_principalCut.mpr
      ⟨hpr.1, (treeRationalLT_iff hpr.1 hvi).mp hpi⟩)
  refine ⟨sUnion C, hy, ?_, hupper, hsup, ?_⟩
  · intro p hp
    exact mem_sUnion.mpr ⟨value f empty, hN empty empty_mem_omega, hzero.symm ▸ hp⟩
  · intro b hb
    obtain ⟨n, hn, hbn⟩ := hreaches b hb
    have hnC := hN n hn
    rw [chainFunctionUnion_restrict (fun s hs => (hC s hs).function.1) hc hnC
      ((hC _ hnC).ordinal.subset_of_mem hbn)]
    exact hT.prefixes _ (hCnode _ hnC).1 b hbn

/-- **Source:** Jech, Chapter 9, preserving the extension requests in the special-Aronszajn refinement after Theorem 9.16.
**Statement:** Every old-node and rational-gap request at a countable limit has a full-length extension with rational supremum, with the requested gap and all proper prefixes still in the old tree.
**Proof:** Choose a smaller rational target between the old bound and the requested one, then use the exact rational-supremum branch construction.
**Formalization:** The result satisfies the original candidate conditions together with the extra rational-supremum invariant.
**Axiom note:** The bounded branch recursion uses explicit AC. -/
theorem rational_limit_rational_supremum (hAC : AxiomOfChoice V) {T a x q : V}
    (hT : IsRationalExtensionTree T a) (ha : IsLimitOrdinal a)
    (hcount : AtMostCountable a)
    (happend : ∀ s, s ∈ˢ T → ∀ v, HasRationalSequenceGap s v →
      vsucc (dom s) ∈ˢ a → sequenceAppend s (dom s) v ∈ˢ T)
    (hx : x ∈ˢ T) (hq : HasRationalSequenceGap x q) :
    ∃ y, y ∈ˢ rationalTreeSequences a ∧ x ⊆ˢ y ∧
      HasRationalSequenceGap y q ∧ (∀ b, b ∈ˢ a → restrict y b ∈ˢ T) ∧
      HasRationalSupremum y := by
  obtain ⟨hqm, r₀, hr₀, hr₀q⟩ := hq
  obtain ⟨r, hr, hr₀r, hrq⟩ := treeRational_between hr₀.1 hqm hr₀q
  have hxr : HasRationalSequenceGap x r := ⟨hr, r₀, hr₀, hr₀r⟩
  obtain ⟨y, hy, hxy, hyr, hsup, hp⟩ :=
    rational_limit_exact_supremum hAC hT ha hcount happend hx hxr
  have hyq : HasRationalSequenceGap y q := ⟨hqm, r, hyr, hrq⟩
  exact ⟨y, mem_rationalTreeSequences.mpr ⟨hy, q, hyq⟩, hxy, hyq, hp, r, hr, hsup⟩

end Jech.Chapter09
