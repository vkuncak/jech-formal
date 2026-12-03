import Jech.Chapter07.BooleanSaturation

/-!
# Why saturation is called a chain condition

For a complete Boolean algebra and an infinite cardinal
$\kappa$, the $\kappa$-chain condition is equivalent to
the absence of a strictly descending sequence of length
$\kappa$. The strict sequence is an actual function graph
on the ordinal $\kappa$, and every later value lies strictly
below every earlier value.

The two directions use concrete and complementary
constructions. From a descending sequence, take the nonzero
differences between consecutive values. From an antichain,
take the sums of its successive tails. Completeness is needed
only for the latter sums. Internal Choice is not needed once
the displayed sequence or exact-size antichain is given.

<details class="proof" markdown="1">
<summary>Proof from a descending sequence to an antichain</summary>

Write the sequence as $\langle u_\alpha:\alpha<\kappa\rangle$
and put $d_\alpha=u_\alpha-u_{\alpha+1}$. Infinite cardinals
are limit ordinals, so each next position remains in the
domain. Strict descent makes every difference nonzero.

If $\alpha<\beta$, then $d_\beta\le u_\beta\le
u_{\alpha+1}$, whereas $d_\alpha\le-u_{\alpha+1}$.
The two differences therefore have zero meet. In particular,
they cannot be equal, since they are positive. The difference
graph is a bijection from the index ordinal onto its image,
which is an antichain of exactly the required size.

</details>

<details class="proof" markdown="1">
<summary>Proof from an antichain to a descending sequence</summary>

Enumerate the antichain as $\langle w_\alpha:\alpha<\kappa\rangle$
and define

$$u_\alpha=\sum\{w_\beta:\alpha\le\beta<\kappa\}.$$

Later tails are contained in earlier tails, so their sums
decrease. If $\alpha<\beta$, the earlier member $w_\alpha$
lies below $u_\alpha$ and is disjoint from every member of
the later tail. The complement $-w_\alpha$ bounds that tail,
so it also bounds $u_\beta$. Equality of the two tail sums
would force $w_\alpha\le-w_\alpha$, contradicting its
positivity. Thus every decrease is strict.

The formal result is first proved for any limit ordinal
index, and then specialized to infinite cardinal indices.
This makes the successor-closure requirement visible instead
of silently using a nonexistent last difference at a successor
length.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, descending-sequence characterization before Theorem 7.15, p.84.
**Definition:** An internal function on the index set whose later ordinal-indexed values lie strictly below earlier ones.
**Rationale:** Makes the displayed descending kappa-sequence an actual graph on its ordinal domain.
**Formalization:** Strictness is the conjunction of Boolean order and inequality; ordinal hypotheses are supplied by subsequent theorems. -/
def IsStrictlyDescendingBooleanSequence (_hB : IsBooleanAlgebraOn B zero one join meet neg)
    (f k : V) : Prop :=
  IsFunctionFrom f k B ∧ ∀ a, a ∈ˢ k → ∀ b, b ∈ˢ k → a ∈ˢ b →
    BooleanLE zero meet neg (value f b) (value f a) ∧ value f b ≠ value f a

/-- **Source:** Jech, Chapter 7, descending sequences yield incompatible differences, p.84.
**Statement:** A strictly descending sequence on a limit ordinal gives an antichain equinumerous with that ordinal.
**Proof:** Consecutive differences are positive and pairwise disjoint; their actual graph is a bijection onto its image.
**Formalization:** Limit closure supplies every successor position. Neither completeness nor internal Choice is required in this direction. -/
theorem strictlyDescendingBooleanSequence_antichain {f k : V} (hk : IsLimitOrdinal k)
    (hf : IsStrictlyDescendingBooleanSequence hB f k) :
    ∃ W, IsBooleanAntichain hB W ∧ EquinumerousSets W k := by
  let D := fun a => booleanDifference meet neg (value f a) (value f (vsucc a))
  have hv : ∀ a, a ∈ˢ k → value f a ∈ˢ B := fun _ ha => function_value_mem hf.1 ha
  have hd : ∀ a, a ∈ˢ k → D a ∈ˢ B :=
    fun a ha => hB.difference_closed (hv a ha) (hv _ (hk.succ_mem ha))
  have hn : ∀ a, a ∈ˢ k → D a ≠ zero := by
    intro a ha he
    have hle : BooleanLE zero meet neg (value f a) (value f (vsucc a)) := he
    have hs := hf.2 a ha (vsucc a) (hk.succ_mem ha) (self_mem_vsucc a)
    exact hs.2 (hB.le_antisymm (hv _ (hk.succ_mem ha)) (hv a ha) hs.1 hle)
  have hdislt : ∀ a, a ∈ˢ k → ∀ b, b ∈ˢ k → a ∈ˢ b → meet (D a) (D b) = zero := by
    intro a ha b hb hab
    have hnext := hk.succ_mem ha
    have hsle : vsucc a ⊆ˢ b := (hk.1.mem hb).succ_subset_iff.mpr hab
    have hub : BooleanLE zero meet neg (value f b) (value f (vsucc a)) := by
      rcases ((hk.1.mem hnext).subset_iff (hk.1.mem hb)).mp hsle with he | hlt
      · rw [he]
        exact hB.le_refl (hv b hb)
      · exact (hf.2 (vsucc a) hnext b hb hlt).1
    have hdb := hB.le_trans (hd b hb) (hv b hb) (hv _ hnext)
      (hB.difference_le (hv b hb) (hv _ (hk.succ_mem hb))) hub
    have hda : BooleanLE zero meet neg (D a) (neg (value f (vsucc a))) :=
      hB.meet_le_right (hv a ha) (hB.neg_closed (hv _ hnext))
    exact (hB.disjoint_iff_le_neg (hd a ha) (hd b hb)).mpr
      (hB.le_trans (hd a ha) (hB.neg_closed (hv _ hnext)) (hB.neg_closed (hd b hb))
        hda (hB.neg_antitone (hd b hb) (hv _ hnext) hdb))
  have hdis : ∀ a, a ∈ˢ k → ∀ b, b ∈ˢ k → a ≠ b → meet (D a) (D b) = zero := by
    intro a ha b hb hne
    rcases (hk.1.mem ha).trichotomy (hk.1.mem hb) with hlt | he | hgt
    · exact hdislt a ha b hb hlt
    · exact (hne he).elim
    · rw [hB.meet_comm (hd a ha) (hd b hb)]
      exact hdislt b hb a ha hgt
  have hinj : ∀ a b, a ∈ˢ k → b ∈ˢ k → D a = D b → a = b := by
    intro a b ha hb he
    apply Classical.byContradiction
    intro hne
    have hh := hdis a ha b hb hne
    rw [← he, hB.meet_self (hd a ha)] at hh
    exact hn a ha hh
  let W := image D k
  refine ⟨W, ⟨?_, ?_⟩, EquinumerousSets.symm ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact mem_booleanPositive.mpr ⟨hd a ha, hn a ha⟩
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact hdis a ha b hb (fun he => hxy (congrArg D he))
  · refine ⟨graph k D, graph_isBijectionFrom ?_ hinj ?_⟩
    · exact fun a ha => mem_image.mpr ⟨a, ha, rfl⟩
    · intro x hx
      obtain ⟨a, ha, he⟩ := mem_image.mp hx
      exact ⟨a, ha, he.symm⟩

/-- **Source:** Jech, Chapter 7, tail sums of an indexed antichain, p.84.
**Definition:** The actual image of the enumeration on the tail k minus a.
**Rationale:** For ordinal a contained in k, the difference consists of indices at least a.
**Formalization:** Both the tail and its image are internal sets. -/
noncomputable def booleanSequenceTail (k e a : V) : V := image (value e) (diff k a)

/-- **Source:** Jech, Chapter 7, antichains yield descending tail-sum sequences, p.84.
**Statement:** In a complete algebra an antichain equinumerous with an ordinal gives a strictly descending sequence on that ordinal.
**Proof:** Take actual sums of the enumerated tails. Inclusion orders the sums, and the omitted earlier positive member separates any two tail sums.
**Formalization:** The resulting sequence is the actual graph of the uniquely specified tail sums; no internal Choice is required. -/
theorem booleanAntichain_descending_sequence {W k : V} (hW : IsBooleanAntichain hB W)
    (hk : IsOrdinal k) (heq : EquinumerousSets W k) (hc : IsCompleteBooleanAlgebra hB) :
    ∃ f, IsStrictlyDescendingBooleanSequence hB f k := by
  obtain ⟨e, he⟩ := heq.symm
  have hv : ∀ a, a ∈ˢ k → value e a ∈ˢ B := fun a ha => hW.subset _ (function_value_mem he.1 ha)
  have ht : ∀ a, booleanSequenceTail k e a ⊆ˢ B := by
    intro a x hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    exact hv b (mem_diff.mp hb).1
  let S := fun a => booleanSum hB (booleanSequenceTail k e a)
  have hs : ∀ a, IsBooleanSupremum hB (booleanSequenceTail k e a) (S a) :=
    fun a => booleanSum_spec ((hc _ (ht a)).1)
  let f := graph k S
  refine ⟨f, graph_isFunctionFrom (fun a _ => (hs a).2.1), ?_⟩
  intro a ha b hb hab
  change BooleanLE zero meet neg (value (graph k S) b) (value (graph k S) a) ∧
    value (graph k S) b ≠ value (graph k S) a
  rw [value_graph_on _ _ hb, value_graph_on _ _ ha]
  refine ⟨?_, ?_⟩
  · apply (hs b).2.2.2 _ (hs a).2.1
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hi' := mem_diff.mp hi
    have hin : ¬ i ∈ˢ a := fun hia => hi'.2 ((hk.mem hb).transitive _ _ hab hia)
    exact (hs a).2.2.1 _ (mem_image.mpr ⟨i, mem_diff.mpr ⟨hi'.1, hin⟩, rfl⟩)
  · intro hsame
    have hea : value e a ∈ˢ W := function_value_mem he.1 ha
    have heaS : BooleanLE zero meet neg (value e a) (S a) :=
      (hs a).2.2.1 _ (mem_image.mpr ⟨a, mem_diff.mpr ⟨ha, (hk.mem ha).not_mem_self⟩, rfl⟩)
    have hbn : BooleanLE zero meet neg (S b) (neg (value e a)) := by
      apply (hs b).2.2.2 _ (hB.neg_closed (hv a ha))
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      have hi' := mem_diff.mp hi
      apply (hB.disjoint_iff_le_neg (hv i hi'.1) (hv a ha)).mp
      apply hW.2 _ (function_value_mem he.1 hi'.1) _ hea
      intro heq'
      have hia := (show IsInjectionFrom e k W from ⟨he.1, he.2.1⟩).value_injective hi'.1 ha heq'
      exact hi'.2 (hia.symm ▸ hab)
    rw [hsame] at hbn
    have hbad := (hB.disjoint_iff_le_neg (hv a ha) (hv a ha)).mpr
      (hB.le_trans (hv a ha) (hs a).2.1 (hB.neg_closed (hv a ha)) heaS hbn)
    rw [hB.meet_self (hv a ha)] at hbad
    exact hW.ne_zero hea hbad

/-- **Source:** Jech, Chapter 7, chain-condition characterization before Theorem 7.15, p.84.
**Statement:** In a complete Boolean algebra, the chain condition at a limit ordinal is equivalent to the absence of a strictly descending sequence of that length.
**Proof:** Consecutive differences convert a descending graph to an exact-size antichain, and tail sums convert such an antichain back to a descending graph.
**Formalization:** Proves both constructions on the actual index ordinal and exact internal sequence graphs without an AC premise. -/
theorem kappaChainCondition_iff_no_descending {k : V} (hk : IsLimitOrdinal k)
    (hc : IsCompleteBooleanAlgebra hB) :
    IsKappaChainCondition hB k ↔ ¬ ∃ f, IsStrictlyDescendingBooleanSequence hB f k := by
  constructor
  · intro hcc hseq
    obtain ⟨f, hf⟩ := hseq
    obtain ⟨W, hW, he⟩ := strictlyDescendingBooleanSequence_antichain hk hf
    exact hcc W hW he.symm.cardinalLE
  · intro hn
    apply (kappaChainCondition_iff_no_exact_antichain k).mpr
    intro W hW he
    exact hn (booleanAntichain_descending_sequence hW hk.1 he hc)

/-- **Source:** Jech, Chapter 7, the stated infinite-cardinal chain-condition equivalence, p.84.
**Statement:** For an infinite cardinal and a complete Boolean algebra, kappa-saturation is exactly the absence of a strictly descending kappa-sequence.
**Proof:** Infinite cardinals are limit ordinals, so the full sequence/antichain equivalence applies.
**Formalization:** Retains the explicit infinity and completeness hypotheses and needs no internal Choice. -/
theorem booleanSaturation_iff_no_descending {k : V} (hk : IsCardinal k) (hω : omega ⊆ˢ k)
    (hc : IsCompleteBooleanAlgebra hB) :
    IsKappaSaturatedBooleanAlgebra hB k ↔ ¬ ∃ f, IsStrictlyDescendingBooleanSequence hB f k :=
  kappaChainCondition_iff_no_descending
    (infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.ordinal).mpr hω)) hc

end Jech.Chapter07
