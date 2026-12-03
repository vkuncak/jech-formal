import Jech.Chapter05.DependentChoice

/-!
# From dependent choices to countable Choice

## Exercise 5.7: extending finite selections

**Statement.** Prove that the Principle of Dependent Choices implies
the Countable Axiom of Choice.

The input to CC is an entire sequence of nonempty sets, while DC
speaks about taking one permitted next step from a current state.
To connect them, let a state record the choices already made in a
finite initial part of the sequence. A next step appends one choice
for the next input set. Each state has a successor because that
one set is nonempty. DC turns this locally extendible construction
into a sequence of longer and longer finite selections.

<details class="proof" markdown="1">
<summary>Solution to Exercise 5.7</summary>

Let $(A_n)_{n\in\omega}$ be nonempty sets and put $U=\bigcup_n A_n$.
Consider all finite sequences $s$ in $U$ such that $s(i)\in A_i$
for every $i$ in their domain. This is an actual set, obtained by
Separation from the set of finite sequences in $U$. It contains the
empty sequence.

Relate $t$ to $s$ when $t$ extends $s$ by one position. A state of
length $k$ extends by any one member of $A_k$, so the relation is
serial. DC supplies states $s_0,s_1,\ldots$ with each $s_{n+1}$
extending $s_n$ by one position. The first state need not be empty:
induction still shows that the length of $s_n$ is at least $n$.
In particular, position $n$ is defined in $s_{n+1}$.

Define $a_n=s_{n+1}(n)$. The defining property of the states gives
$a_n\in A_n$. Replacement collects these uniquely specified values
in a graph on $\omega$. One could equivalently take the union of
the increasing states; the displayed diagonal formula directly
provides the required exact-domain selecting function.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, Exercise 5.7, p. 60.
**Statement:** Dependent Choice implies Countable Choice.
**Proof:** Apply DC to one-position extensions of finite selections,
then evaluate the (n+1)-st state at n.
**Formalization:** The state carrier is a separated set of internal finite
function graphs; the output has domain exactly omega.
**Axiom note:** The only simultaneous-selection premise is explicit DC. -/
theorem DependentChoice.countableChoice (hDC : DependentChoice V) : CountableChoice V := by
  intro F hF hd hne
  let U := sUnion (ran F)
  let S := sep (finiteSequences U) (fun s =>
    ∀ i, i ∈ˢ dom s → value s i ∈ˢ value F i)
  have hSmem : ∀ s, s ∈ˢ S →
      (∃ k, k ∈ˢ (omega : V) ∧ IsFunctionFrom s k U) ∧
      ∀ i, i ∈ˢ dom s → value s i ∈ˢ value F i := by
    intro s hs
    have hh := mem_sep.mp hs
    exact ⟨mem_finiteSequences.mp hh.1, hh.2⟩
  have hSnonempty : ∃ s, s ∈ˢ S := by
    let s := graph empty (fun _ : V => (empty : V))
    have hs : IsFunctionFrom s empty U := graph_isFunctionFrom
      (fun i hi => (not_mem_empty i hi).elim)
    refine ⟨s, mem_sep.mpr ⟨mem_finiteSequences.mpr ⟨empty, empty_mem_omega, hs⟩, ?_⟩⟩
    intro i hi
    exact (not_mem_empty i (hs.2.1 ▸ hi)).elim
  have hstep : ∀ s, s ∈ˢ S →
      ∃ t, t ∈ˢ S ∧ s ⊆ˢ t ∧ dom t = vsucc (dom s) := by
    intro s hs
    obtain ⟨⟨k, hk, hsk⟩, hsel⟩ := hSmem s hs
    obtain ⟨a, ha⟩ := hne k hk
    have haU : a ∈ˢ U := mem_sUnion.mpr
      ⟨value F k, value_mem_ran hF (hd.symm ▸ hk), ha⟩
    have hseq : IsSequence s k := ⟨ordinal_natural hk, hsk.1, hsk.2.1⟩
    let t := sequenceAppend s k a
    have htseq : IsSequence t (vsucc k) := hseq.append a
    have ht : IsFunctionFrom t (vsucc k) U := by
      refine ⟨htseq.2.1, htseq.2.2, ?_⟩
      intro x hx
      obtain ⟨i, hi⟩ := mem_ran.mp hx
      rcases kpair_mem_sequenceAppend.mp hi with hi | ⟨_, he⟩
      · exact hsk.2.2 x (mem_ran.mpr ⟨i, hi⟩)
      · exact he.symm ▸ haU
    refine ⟨t, mem_sep.mpr ⟨mem_finiteSequences.mpr
      ⟨vsucc k, vsucc_mem_omega hk, ht⟩, ?_⟩, ?_, ?_⟩
    · intro i hi
      rcases mem_vsucc.mp (ht.2.1 ▸ hi) with hi | he
      · rw [show value t i = value s i from value_sequenceAppend_of_mem hseq a hi]
        exact hsel i (hsk.2.1.symm ▸ hi)
      · subst i
        rw [show value t k = a from value_sequenceAppend_last hseq a]
        exact ha
    · intro p hp
      exact mem_binUnion.mpr (Or.inl hp)
    · exact ht.2.1.trans (congrArg vsucc hsk.2.1.symm)
  obtain ⟨B, hB, hnext⟩ := hDC.for_relation
    (fun t s => s ⊆ˢ t ∧ dom t = vsucc (dom s)) S hSnonempty hstep
  have hlength : ∀ n, n ∈ˢ (omega : V) → n ⊆ˢ dom (value B n) := by
    apply natural_induction (fun n => n ⊆ˢ dom (value B n))
    · exact empty_subset _
    · intro n hn ih i hi
      rw [(hnext n hn).2]
      rcases mem_vsucc.mp hi with hi | he
      · exact mem_vsucc.mpr (Or.inl (ih i hi))
      · subst i
        obtain ⟨⟨k, hk, hsk⟩, _⟩ := hSmem _ (function_value_mem hB hn)
        have hnk : n ⊆ˢ k := hsk.2.1 ▸ ih
        rcases ((ordinal_natural hn).subset_iff (ordinal_natural hk)).mp hnk with he | hlt
        · exact mem_vsucc.mpr (Or.inr (he.trans hsk.2.1.symm))
        · exact mem_vsucc.mpr (Or.inl (hsk.2.1.symm ▸ hlt))
  refine ⟨graph omega (fun n => value (value B (vsucc n)) n),
    graph_isFunction _ _, dom_graph _ _, ?_⟩
  intro n hn
  rw [value_graph_on _ _ hn]
  have hs := hSmem _ (function_value_mem hB (vsucc_mem_omega hn))
  exact hs.2 n (hlength _ (vsucc_mem_omega hn) n (mem_vsucc.mpr (Or.inr rfl)))

end Jech.Chapter05
