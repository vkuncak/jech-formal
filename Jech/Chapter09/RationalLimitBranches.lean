import Jech.Chapter09.RationalSequenceUnions
import Jech.Chapter09.CountableNodeRecursion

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

The next-node requirement at each internal index asks for an extension
that retains the gap below $r$ and reaches past the scheduled ordinal.
The bounded node recursion uses Choice to select one rule for these
requirements and yields an actual omega sequence starting at $x$.

Successive nodes extend one another, so the range is an inclusion chain
by induction on the internal indices. Each scheduled ordinal is in the
domain of a later node. Their union is a rational tree sequence by the
graph-union theorem.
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
    (hT : IsRationalExtensionTree T a) : IsOrdinalSequenceTree T a rationalOrdinalSet :=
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
  obtain ⟨r, hr, hr₀r, hrq⟩ := treeRational_between hr₀.1 hqm hr₀q
  have hxr : HasRationalSequenceGap x r := ⟨hr, r₀, hr₀, hr₀r⟩
  obtain ⟨e, he⟩ := projectsOnto_of_cardinalLE hcount.cardinalLE ⟨dom x, (hT.nodes x hx).1⟩
  let S := sep T (fun s => HasRationalSequenceGap s r)
  let E := fun n s t : V => s ⊆ˢ t ∧ value e n ∈ˢ dom t
  have hserial : ∀ n, n ∈ˢ omega → ∀ s, s ∈ˢ S → ∃ t, t ∈ˢ S ∧ E n s t := by
    intro n hn s hs
    have ⟨hsT, hsGap⟩ := mem_sep.mp hs
    have hen := function_value_mem he.1 hn
    obtain ⟨b, hb, hsb, heb⟩ := rational_limit_above_two ha (hT.nodes s hsT).1 hen
    obtain ⟨t, ht, hdt, hst, htr⟩ := hT.extension s hsT b hb hsb r hsGap
    exact ⟨t, mem_sep.mpr ⟨ht, htr⟩, hst, hdt.symm ▸ heb⟩
  obtain ⟨f, hf, hzero, hnext⟩ := countable_node_recursion hAC E (mem_sep.mpr ⟨hx, hxr⟩) hserial
  let C := ran f
  have hN (n : V) (hn : n ∈ˢ omega) : value f n ∈ˢ C :=
    value_mem_ran hf.1 (hf.2.1.symm ▸ hn)
  have hCnode (s : V) (hs : s ∈ˢ C) : s ∈ˢ T ∧ HasRationalSequenceGap s r :=
    mem_sep.mp (hf.2.2 s hs)
  have hC (s : V) (hs : s ∈ˢ C) : IsRationalTreeSequence s (dom s) :=
    (mem_rationalTreeSequences.mp (hT.nodes s (hCnode s hs).1).2).1
  have hc := omegaNodeSequence_range_chain hf (fun n hn => (hnext n hn).1)
  have hreaches : ∀ b, b ∈ˢ a → ∃ n, n ∈ˢ omega ∧ b ∈ˢ dom (value f n) := by
    intro b hb
    obtain ⟨n, hn⟩ := mem_ran.mp (he.2.symm ▸ hb)
    have hnω : n ∈ˢ omega := he.1.2.1 ▸ mem_dom.mpr ⟨b, hn⟩
    have hreach := (hnext n hnω).2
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
      exact mem_sUnion.mpr ⟨dom (value f n), mem_image.mpr ⟨value f n, hN n hn, rfl⟩, hbn⟩
  have hy : IsRationalTreeSequence (sUnion C) a := hdom ▸ rationalTreeSequence_union hC hc
  have hupper : IsRationalSequenceUpper (sUnion C) r :=
    rationalSequenceUpper_union (fun s hs => (hC s hs).function.1) hc
      ⟨value f empty, hN empty empty_mem_omega⟩ (fun s hs => (hCnode s hs).2.upper)
  have hgap : HasRationalSequenceGap (sUnion C) q := ⟨hqm, r, hupper, hrq⟩
  refine ⟨sUnion C, mem_rationalTreeSequences.mpr ⟨hy, q, hgap⟩, ?_, hgap, ?_⟩
  · intro p hp
    exact mem_sUnion.mpr ⟨value f empty, hN empty empty_mem_omega, hzero.symm ▸ hp⟩
  · intro b hb
    obtain ⟨n, hn, hbn⟩ := hreaches b hb
    have hnC := hN n hn
    rw [chainFunctionUnion_restrict (fun s hs => (hC s hs).function.1) hc hnC
      ((hC _ hnC).ordinal.subset_of_mem hbn)]
    exact hT.prefixes _ (hCnode _ hnC).1 b hbn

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
    (hcount : AtMostCountable a) (hx : x ∈ˢ T) (hq : q ∈ˢ rationalOrdinalSet)
    (hbound : CutLT (rationalSequenceSup x) (rationalOrdinalReal q)) :
    ∃ y, y ∈ˢ rationalTreeSequences a ∧ x ⊆ˢ y ∧
      rationalSequenceSup y ⊆ˢ rationalOrdinalReal q ∧
      IsBranchOn TreeSequenceLT T (prefixSet a y) ∧
      branchLength TreeSequenceLT (prefixSet a y) = a := by
  have hgap := (rationalSequenceGap_iff_sup_lt (hT.nodes x hx).2 hq).mpr hbound
  obtain ⟨y, hy, hxy, hyq, hp⟩ := rational_limit_extension hAC hT ha hcount hx hgap
  have hys := (mem_rationalTreeSequences.mp hy).1
  exact ⟨y, hy, hxy, (rationalSequenceSup_lt_of_gap hys hyq).1,
    hT.sequenceTree.prefixes_branch hys.function hp,
    prefixSet_branchLength ha.1 hys.function⟩

end Jech.Chapter09
