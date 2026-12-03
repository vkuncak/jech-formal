import Jech.Chapter09.RationalSequenceUnions
import Jech.Chapter05.DependentChoice

/-!
# Extending through a countable limit level

The essential limit step in Aronszajn's construction is a bounded branch
extension. Suppose the previously selected rational nodes already extend
to every higher level below a countable limit $\alpha$, with any prescribed
gap above their old supremum. Starting from a node $x$ and a rational
$q>M(x)$, we seek a sequence $y$ of length $\alpha$ such that

$$x\subseteq y,\qquad M(y)\leq q,\qquad
  y\mathbin{\upharpoonright}\beta\in T_\alpha
  \quad(\beta<\alpha).\tag{9.11}$$

We prove the stronger bound $M(y)<q$. It is obtained by choosing one rational $r$ with
$M(x)<r<q$ and preserving a gap below $r$ at every finite construction
step. The union need not retain a gap below $r$, but it retains a
pointwise bound by $r$, which gives the desired gap below $q$.

Enumerate the countable ordinal $\alpha$ by an actual surjection from
$\omega$. At each step extend the current node beyond both its old
length and the next enumerated ordinal. The union therefore has exactly
the full domain $\alpha$. This enumeration variant of the source's
cofinal-sequence argument does not require choosing a particular
increasing cofinal enumeration in advance.

<details class="proof" markdown="1">
<summary>The bounded state recursion</summary>

A state is an internal ordered pair consisting of a natural counter and
a previously constructed node which extends $x$ and has a gap below
$r$. The extension invariant gives a permitted next state for every
state. Explicit Choice selects one next-state function on this bounded
state set. Its verified internal omega iteration starts at $(0,x)$.

The counter at stage $n$ is exactly $n$, successive nodes extend one
another, and stage $n+1$ reaches beyond the $n$th enumerated ordinal.
Their union is a rational tree sequence by the graph-union theorem.
Every earlier prefix agrees with a prefix of one of the selected nodes,
so it already belongs to the old tree. The only simultaneous selection
in this argument is the displayed bounded use of Choice.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, the induction hypothesis (9.10), pp.116–117.
**Definition:** A rational extension tree below an ordinal has bounded rational nodes of smaller lengths, all their prefixes, and gap-preserving extensions to every strictly higher level below the bound.
**Rationale:** These are exactly the local properties used to construct a new node at a limit stage; countability of levels is a separate invariant.
**Formalization:** All nodes and extensions are actual graph members of the given internal carrier. -/
structure IsRationalExtensionTree (T a : V) : Prop where
  /-- The height bound is an ordinal. -/
  ordinal : IsOrdinal a
  /-- Each node has a smaller length and a bound above its full range. -/
  nodes : ∀ s, s ∈ˢ T → dom s ∈ˢ a ∧ s ∈ˢ rationalTreeSequences (dom s)
  /-- Every shorter prefix is already selected. -/
  prefixes : ∀ s, s ∈ˢ T → ∀ b, b ∈ˢ dom s → restrict s b ∈ˢ T
  /-- Every old gap can be retained at every strictly higher level below the bound. -/
  extension : ∀ s, s ∈ˢ T → ∀ b, b ∈ˢ a → dom s ∈ˢ b →
    ∀ q, HasRationalSequenceGap s q →
      ∃ t, t ∈ˢ T ∧ dom t = b ∧ s ⊆ˢ t ∧ HasRationalSequenceGap t q

/-- **Source:** Jech, Chapter 9, the rational tree below a limit stage in Theorem 9.16.
**Statement:** A rational extension tree is a prefix-closed ordinal sequence tree over the rational carrier.
**Proof:** Read the node-function and prefix fields of the extension invariant.
**Formalization:** Consequently the already proved tree structure and exact domain-height laws apply. -/
theorem IsRationalExtensionTree.sequenceTree {T a : V}
    (hT : IsRationalExtensionTree T a) : IsOrdinalSequenceTree T a rationalSet :=
  ⟨hT.ordinal, fun s hs => ⟨(hT.nodes s hs).1,
    (mem_rationalTreeSequences.mp (hT.nodes s hs).2).1.function⟩, hT.prefixes⟩

private theorem rational_limit_above_two {a b c : V} (ha : IsLimitOrdinal a)
    (hb : b ∈ˢ a) (hc : c ∈ˢ a) : ∃ d, d ∈ˢ a ∧ b ∈ˢ d ∧ c ∈ˢ d := by
  rcases (ha.1.mem hb).trichotomy (ha.1.mem hc) with hbc | he | hcb
  · exact ⟨vsucc c, ha.succ_mem hc, mem_vsucc.mpr (Or.inl hbc), self_mem_vsucc c⟩
  · exact ⟨vsucc c, ha.succ_mem hc, he ▸ self_mem_vsucc c, self_mem_vsucc c⟩
  · exact ⟨vsucc b, ha.succ_mem hb, self_mem_vsucc b, mem_vsucc.mpr (Or.inl hcb)⟩

/-- **Source:** Jech, Chapter 9, the limit-stage branch assertion (9.11), p.117.
**Statement:** Every old node in a rational extension tree below a countable limit extends to a full-length bounded rational sequence whose proper prefixes are all old nodes, retaining any prescribed strict rational supremum bound.
**Proof:** Keep a smaller fixed rational bound, enumerate the limit ordinal, choose a bounded next-state function, and take the union of its internally iterated sequence of extending nodes.
**Formalization:** The output and the omega state sequence are actual graphs. The conclusion retains a strict gap and thus strengthens the source's non-strict final bound.
**Axiom note:** The bounded next-state selection uses the explicit AC hypothesis. -/
theorem rational_limit_extension (hAC : AxiomOfChoice V) {T a x q : V}
    (hT : IsRationalExtensionTree T a) (ha : IsLimitOrdinal a)
    (hcount : AtMostCountable a) (hx : x ∈ˢ T) (hq : HasRationalSequenceGap x q) :
    ∃ y, y ∈ˢ rationalTreeSequences a ∧ x ⊆ˢ y ∧ HasRationalSequenceGap y q ∧
      ∀ b, b ∈ˢ a → restrict y b ∈ˢ T := by
  obtain ⟨hqm, r₀, hr₀, hr₀q⟩ := hq
  obtain ⟨r, hr, hr₀r, hrq⟩ := rational_between hr₀.1 hqm hr₀q
  have hxr : HasRationalSequenceGap x r := ⟨hr, r₀, hr₀, hr₀r⟩
  obtain ⟨e, he⟩ := projectsOnto_of_cardinalLE hcount.cardinalLE ⟨dom x, (hT.nodes x hx).1⟩
  let S := sep (prod omega T) (fun z => x ⊆ˢ pairSecond z ∧ HasRationalSequenceGap (pairSecond z) r)
  have hstate : ∀ z, z ∈ˢ S → pairFirst z ∈ˢ omega ∧ pairSecond z ∈ˢ T ∧
      x ⊆ˢ pairSecond z ∧ HasRationalSequenceGap (pairSecond z) r := by
    intro z hz
    have hp := mem_sep.mp hz
    obtain ⟨n, hn, s, hs, rfl⟩ := mem_prod.mp hp.1
    rw [pairFirst_kpair, pairSecond_kpair]
    simpa only [pairSecond_kpair] using And.intro hn (And.intro hs hp.2)
  let R := fun z w : V => pairFirst w = vsucc (pairFirst z) ∧
    pairSecond z ⊆ˢ pairSecond w ∧ value e (pairFirst z) ∈ˢ dom (pairSecond w)
  have hserial : ∀ z, z ∈ˢ S → ∃ w, w ∈ˢ S ∧ R z w := by
    intro z hz
    have hz' := hstate z hz
    have hen := function_value_mem he.1 hz'.1
    obtain ⟨b, hb, hsb, heb⟩ := rational_limit_above_two ha (hT.nodes _ hz'.2.1).1 hen
    obtain ⟨t, ht, hdt, hst, htr⟩ := hT.extension _ hz'.2.1 b hb hsb r hz'.2.2.2
    refine ⟨kpair (vsucc (pairFirst z)) t, ?_, ?_⟩
    · apply mem_sep.mpr
      refine ⟨kpair_mem_prod.mpr ⟨vsucc_mem_omega hz'.1, ht⟩, ?_⟩
      rw [pairSecond_kpair]
      exact ⟨Subset.trans hz'.2.2.1 hst, htr⟩
    · change pairFirst (kpair (vsucc (pairFirst z)) t) = vsucc (pairFirst z) ∧
        pairSecond z ⊆ˢ pairSecond (kpair (vsucc (pairFirst z)) t) ∧
        value e (pairFirst z) ∈ˢ dom (pairSecond (kpair (vsucc (pairFirst z)) t))
      rw [pairFirst_kpair, pairSecond_kpair]
      exact ⟨rfl, hst, hdt.symm ▸ heb⟩
  obtain ⟨g, hg, hselect⟩ := hAC.select S S R hserial
  have hstart : kpair empty x ∈ˢ S := by
    apply mem_sep.mpr
    refine ⟨kpair_mem_prod.mpr ⟨empty_mem_omega, hx⟩, ?_⟩
    rw [pairSecond_kpair]
    exact ⟨Subset.refl x, hxr⟩
  let H := omegaIteration (value g) (kpair empty x)
  let N := fun n : V => pairSecond (value H n)
  have hH : ∀ n, n ∈ˢ omega → value H n ∈ˢ S := fun n hn =>
    omegaIteration_mem_carrier (value g) hstart (fun z hz => function_value_mem hg hz) hn
  have hnext : ∀ n, n ∈ˢ omega →
      pairFirst (value H (vsucc n)) = vsucc (pairFirst (value H n)) ∧
      N n ⊆ˢ N (vsucc n) ∧ value e (pairFirst (value H n)) ∈ˢ dom (N (vsucc n)) := by
    intro n hn
    change pairFirst (value H (vsucc n)) = vsucc (pairFirst (value H n)) ∧
      pairSecond (value H n) ⊆ˢ pairSecond (value H (vsucc n)) ∧
      value e (pairFirst (value H n)) ∈ˢ dom (pairSecond (value H (vsucc n)))
    rw [show value H (vsucc n) = value g (value H n) from omegaIteration_succ _ _ hn]
    exact hselect _ (hH n hn)
  have hcounter : ∀ n, n ∈ˢ omega → pairFirst (value H n) = n := by
    intro n hn
    apply natural_induction (fun n => pairFirst (value H n) = n) _ _ hn
    · rw [show value H empty = kpair empty x from omegaIteration_zero _ _, pairFirst_kpair]
    · intro m hm ih
      exact (hnext m hm).1.trans (congrArg vsucc ih)
  have hN : ∀ n, n ∈ˢ omega → N n ∈ˢ T ∧ x ⊆ˢ N n ∧ HasRationalSequenceGap (N n) r :=
    fun n hn => (hstate _ (hH n hn)).2
  have hmono : ∀ m n : Nat, m ≤ n → N (vnat m) ⊆ˢ N (vnat n) := by
    intro m n hmn
    induction n with
    | zero =>
      obtain rfl := Nat.eq_zero_of_le_zero hmn
      exact Subset.refl _
    | succ n ih =>
      rcases Nat.le_or_eq_of_le_succ hmn with h | h
      · exact Subset.trans (ih h) (hnext (vnat n) (vnat_mem_omega n)).2.1
      · subst m
        exact Subset.refl _
  let C := image N omega
  have hC : ∀ s, s ∈ˢ C → IsRationalTreeSequence s (dom s) := by
    intro s hs
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hs
    exact (mem_rationalTreeSequences.mp (hT.nodes _ (hN n hn).1).2).1
  have hc : ∀ s, s ∈ˢ C → ∀ t, t ∈ˢ C → s ⊆ˢ t ∨ t ⊆ˢ s := by
    intro s hs t ht
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hs
    obtain ⟨m, hm, rfl⟩ := mem_image.mp ht
    obtain ⟨n, rfl⟩ := mem_omega_iff.mp hn
    obtain ⟨m, rfl⟩ := mem_omega_iff.mp hm
    rcases Nat.le_total n m with hnm | hmn
    · exact Or.inl (hmono n m hnm)
    · exact Or.inr (hmono m n hmn)
  have hreaches : ∀ b, b ∈ˢ a → ∃ n, n ∈ˢ omega ∧ b ∈ˢ dom (N n) := by
    intro b hb
    obtain ⟨n, hn⟩ := mem_ran.mp (he.2.symm ▸ hb)
    have hnω : n ∈ˢ omega := he.1.2.1 ▸ mem_dom.mpr ⟨b, hn⟩
    have hreach := (hnext n hnω).2.2
    rw [hcounter n hnω, value_eq_of_pair he.1.1 hn] at hreach
    exact ⟨vsucc n, vsucc_mem_omega hnω, hreach⟩
  have hdom : sUnion (image dom C) = a := by
    apply Subset.antisymm
    · intro b hb
      obtain ⟨d, hd, hbd⟩ := mem_sUnion.mp hb
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hd
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hs
      exact ha.1.transitive _ _ (hT.nodes _ (hN n hn).1).1 hbd
    · intro b hb
      obtain ⟨n, hn, hbn⟩ := hreaches b hb
      exact mem_sUnion.mpr ⟨dom (N n), mem_image.mpr ⟨N n, mem_image.mpr ⟨n, hn, rfl⟩, rfl⟩, hbn⟩
  have hy : IsRationalTreeSequence (sUnion C) a := hdom ▸ rationalTreeSequence_union hC hc
  have hupper : IsRationalSequenceUpper (sUnion C) r := by
    apply rationalSequenceUpper_union (fun s hs => (hC s hs).function.1) hc
      ⟨N empty, mem_image.mpr ⟨empty, empty_mem_omega, rfl⟩⟩
    intro s hs
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hs
    exact (hN n hn).2.2.upper
  have hgap : HasRationalSequenceGap (sUnion C) q := ⟨hqm, r, hupper, hrq⟩
  refine ⟨sUnion C, mem_rationalTreeSequences.mpr ⟨hy, q, hgap⟩, ?_, hgap, ?_⟩
  · intro p hp
    exact mem_sUnion.mpr ⟨N empty, mem_image.mpr ⟨empty, empty_mem_omega, rfl⟩,
      (hN empty empty_mem_omega).2.1 p hp⟩
  · intro b hb
    obtain ⟨n, hn, hbn⟩ := hreaches b hb
    have hnC : N n ∈ˢ C := mem_image.mpr ⟨n, hn, rfl⟩
    rw [chainFunctionUnion_restrict (fun s hs => (hC s hs).function.1) hc hnC
      ((hC _ hnC).ordinal.subset_of_mem hbn)]
    exact hT.prefixes _ (hN n hn).1 b hbn

/-- **Source:** Jech, Chapter 9, the assertion that the prefixes in (9.11) form a branch.
**Statement:** If all proper prefixes of a full-length function are nodes of an ordinal sequence tree, those prefixes form a maximal branch in that tree.
**Proof:** The canonical restriction graph makes the prefixes a chain; any node in a larger chain is comparable with the prefix of its own domain, and equal domains exclude either strict comparison.
**Formalization:** Maximality is proved for the actual internal prefix set, without a branch-extension choice principle. -/
theorem IsOrdinalSequenceTree.prefixes_branch {T a I f : V}
    (hT : IsOrdinalSequenceTree T a I) (hf : IsFunctionFrom f a I)
    (hp : ∀ b, b ∈ˢ a → restrict f b ∈ˢ T) :
    IsBranchOn TreeSequenceLT T (prefixSet a f) := by
  have hsub : prefixSet a f ⊆ˢ T := by
    intro s hs
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hs
    exact hp b hb
  refine ⟨⟨hsub, (prefixSet_orderIsomorphism hT.ordinal hf).linearOrder_target
    hT.ordinal.wellOrder.toLinearOrderOn⟩, ?_⟩
  intro C hC hPC
  apply Subset.antisymm ?_ hPC
  intro s hs
  have hsT := hC.1 s hs
  have hsf := hT.functions s hsT
  have hprefix : restrict f (dom s) ∈ˢ prefixSet a f := mem_image.mpr ⟨dom s, hsf.1, rfl⟩
  have hpd : dom (restrict f (dom s)) = dom s :=
    dom_restrict_eq_of_subset (hf.2.1.symm ▸ hT.ordinal.subset_of_mem hsf.1)
  rcases hC.2.trichotomy hs (hPC _ hprefix) with hlt | he | hgt
  · have hbad := nodeHeight_lt hT.isTree hsT (hsub _ hprefix) hlt
    rw [hT.nodeHeight hsT, hT.nodeHeight (hsub _ hprefix), hpd] at hbad
    exact ((hT.ordinal.mem hsf.1).not_mem_self hbad).elim
  · exact he.symm ▸ hprefix
  · have hbad := nodeHeight_lt hT.isTree (hsub _ hprefix) hsT hgt
    rw [hT.nodeHeight hsT, hT.nodeHeight (hsub _ hprefix), hpd] at hbad
    exact ((hT.ordinal.mem hsf.1).not_mem_self hbad).elim

/-- **Source:** Jech, Chapter 9, equation (9.11), p.117, with its stated branch interpretation.
**Statement:** At a countable limit, an old node extends below every rational strictly above its real supremum to a full-length rational sequence whose proper prefixes form an actual maximal branch of exactly the limit length.
**Proof:** Translate the strict supremum bound to a rational gap, apply the bounded limit-extension construction, and use the verified prefix isomorphism and maximality theorem.
**Formalization:** The conclusion includes the source's non-strict final supremum bound, the actual branch carrier, and its exact ordinal length.
**Axiom note:** The bounded recursive selections use explicit AC. -/
theorem equation_9_11 (hAC : AxiomOfChoice V) {T a x q : V}
    (hT : IsRationalExtensionTree T a) (ha : IsLimitOrdinal a)
    (hcount : AtMostCountable a) (hx : x ∈ˢ T) (hq : q ∈ˢ rationalSet)
    (hbound : RealLT (rationalSequenceSup x) (rationalReal q)) :
    ∃ y, y ∈ˢ rationalTreeSequences a ∧ x ⊆ˢ y ∧
      rationalSequenceSup y ⊆ˢ rationalReal q ∧
      IsBranchOn TreeSequenceLT T (prefixSet a y) ∧
      branchLength TreeSequenceLT (prefixSet a y) = a := by
  have hgap := (rationalSequenceGap_iff_sup_lt (hT.nodes x hx).2 hq).mpr hbound
  obtain ⟨y, hy, hxy, hyq, hp⟩ := rational_limit_extension hAC hT ha hcount hx hgap
  have hys := (mem_rationalTreeSequences.mp hy).1
  exact ⟨y, hy, hxy, (rationalSequenceSup_lt_of_gap hys hyq).1,
    hT.sequenceTree.prefixes_branch hys.function hp,
    prefixSet_branchLength ha.1 hys.function⟩

end Jech.Chapter09
