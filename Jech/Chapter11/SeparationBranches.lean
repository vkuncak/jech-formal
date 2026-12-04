import Jech.Chapter02.BoundedGraphs
import Jech.Chapter11.BorelSeparation
import Jech.Chapter11.BairePrefixLimits

/-!
# Constructing the bad branches in the separation proof

Suppose two cylinder images cannot be separated by a Borel set.
Each is the union of its immediate child images. If every pair of
children were separable, the countable combination theorem would
separate the parents. Thus some pair of children is still inseparable.

The source repeats this observation to obtain two infinite branches.
To make that repetition precise under the chapter's stated axioms,
we specify a single successor rule. Choose the least first natural
entry for which some inseparable pair of children exists, then the
least second entry that works with it. These are least elements of
subsets of omega, so their uniqueness gives a definite rule at every
applicable stage. Ordinary omega recursion now constructs the pair
of growing prefixes.

<details class="proof" markdown="1">
<summary>Proof of the bad-branch construction</summary>

At stage zero both prefixes are empty; their cylinder images are
the original ranges. Inductively, the least-entry rule appends one
natural coordinate to each prefix and preserves inseparability.
The prefixes at stage $n$ have domain exactly $n$. The union of the
left prefixes and the union of the right prefixes are Baire points
by the verified finite-prefix limit theorem. Their length-$n$
restrictions are exactly the stage-$n$ prefixes, so every pair of
corresponding cylinder images along these two branches remains
inseparable.

Only the preliminary countable combination of already existing
separators uses Countable Choice. The subsequent construction of the
two branches uses least natural witnesses and the established
recursion theorem, and adds no Dependent Choice premise.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, passing from inseparable parent images to children in Lemma 11.11, p.146.
**Statement:** An inseparable pair of cylinder images has an inseparable pair of immediate child images.
**Proof:** Otherwise the countable combination theorem and the exact child-union identities would separate the parents.
**Formalization:** Both child families are actual omega-indexed graphs of carrier subsets. -/
theorem inseparable_child_pair (hCC : CountableChoice V) {T X f g s t : V}
    (hf : IsFunctionFrom f baireSpace X) (hg : IsFunctionFrom g baireSpace X)
    (hs : s ∈ˢ finiteSequences (omega : V)) (ht : t ∈ˢ finiteSequences (omega : V))
    (hbad : ¬ IsBorelSeparated T X (value (baireImageScheme f) s) (value (baireImageScheme g) t)) :
    ∃ n, n ∈ˢ (omega : V) ∧ ∃ m, m ∈ˢ (omega : V) ∧
      ¬ IsBorelSeparated T X (value (baireImageScheme f) (sequenceAppend s (dom s) n))
        (value (baireImageScheme g) (sequenceAppend t (dom t) m)) := by
  classical
  apply Classical.byContradiction
  intro hnone
  apply hbad
  rw [baireImageScheme_children hs, baireImageScheme_children ht]
  apply borelSeparated_countable_unions hCC
    (graph_isFunctionFrom (fun _ hn => function_value_mem (baireImageScheme_function hf)
      (finiteSequence_append_natural hs hn)))
    (graph_isFunctionFrom (fun _ hm => function_value_mem (baireImageScheme_function hg)
      (finiteSequence_append_natural ht hm)))
  intro n hn m hm
  rw [value_graph_on _ _ hn, value_graph_on _ _ hm]
  apply Classical.byContradiction
  exact fun h => hnone ⟨n, hn, m, hm, h⟩

/-- **Source:** Jech, deterministic refinement of the branch construction in Lemma 11.11, p.146.
**Definition:** The first next entry is the least natural permitting an inseparable child pair.
**Rationale:** Replaces an unspecified repeated choice by a unique least witness.
**Formalization:** Leastness is with respect to the canonical ordinal omega. -/
noncomputable def separationNextLeft (T X f g s t : V) : V :=
  ordinalLeast omega (fun n => ∃ m, m ∈ˢ (omega : V) ∧
    ¬ IsBorelSeparated T X (value (baireImageScheme f) (sequenceAppend s (dom s) n))
      (value (baireImageScheme g) (sequenceAppend t (dom t) m)))

/-- **Source:** Jech, deterministic refinement of the branch construction in Lemma 11.11, p.146.
**Definition:** After the least first entry, choose the least second entry preserving inseparability.
**Rationale:** Completes one uniquely determined pair of child coordinates.
**Formalization:** The predicate uses the already specified first entry. -/
noncomputable def separationNextRight (T X f g s t : V) : V :=
  ordinalLeast omega (fun m =>
    ¬ IsBorelSeparated T X
      (value (baireImageScheme f) (sequenceAppend s (dom s) (separationNextLeft T X f g s t)))
      (value (baireImageScheme g) (sequenceAppend t (dom t) m)))

/-- **Source:** Jech, the successive pair of prefixes in Lemma 11.11, p.146.
**Definition:** Extend both coordinates of a state by their specified least bad-child entries.
**Rationale:** A single total set operation can now be iterated by the existing recursion theorem.
**Formalization:** States and their successor values are actual internal ordered pairs. -/
noncomputable def separationNextPair (T X f g z : V) : V :=
  kpair
    (sequenceAppend (pairFirst z) (dom (pairFirst z))
      (separationNextLeft T X f g (pairFirst z) (pairSecond z)))
    (sequenceAppend (pairSecond z) (dom (pairSecond z))
      (separationNextRight T X f g (pairFirst z) (pairSecond z)))

private theorem separation_append_function {s n k : V}
    (hs : IsFunctionFrom s n omega) (hn : n ∈ˢ (omega : V)) (hk : k ∈ˢ (omega : V)) :
    IsFunctionFrom (sequenceAppend s (dom s) k) (vsucc n) omega := by
  have hseq : IsSequence s n := ⟨ordinal_natural hn, hs.1, hs.2.1⟩
  rw [hs.2.1]
  refine ⟨(hseq.append k).2.1, (hseq.append k).2.2, ?_⟩
  intro y hy
  obtain ⟨i, hiy⟩ := mem_ran.mp hy
  rcases kpair_mem_sequenceAppend.mp hiy with hold | ⟨_, rfl⟩
  · exact hs.2.2 y (mem_ran.mpr ⟨i, hold⟩)
  · exact hk

/-- **Source:** Jech, preservation at one step of the bad-branch recursion, p.146.
**Statement:** The least-child step extends both prefixes by one natural coordinate and preserves their inseparability.
**Proof:** Apply ordinal leastness first to successful first entries and
then to successful second entries; the append laws give the domain and inclusion conclusions.
**Formalization:** This proves the successor rule correct on every applicable actual state. -/
theorem separationNextPair_spec (hCC : CountableChoice V) {T X f g z n : V}
    (hf : IsFunctionFrom f baireSpace X) (hg : IsFunctionFrom g baireSpace X)
    (hn : n ∈ˢ (omega : V)) (hs : IsFunctionFrom (pairFirst z) n omega)
    (ht : IsFunctionFrom (pairSecond z) n omega)
    (hbad : ¬ IsBorelSeparated T X (value (baireImageScheme f) (pairFirst z))
      (value (baireImageScheme g) (pairSecond z))) :
    IsFunctionFrom (pairFirst (separationNextPair T X f g z)) (vsucc n) omega ∧
      IsFunctionFrom (pairSecond (separationNextPair T X f g z)) (vsucc n) omega ∧
      pairFirst z ⊆ˢ pairFirst (separationNextPair T X f g z) ∧
      pairSecond z ⊆ˢ pairSecond (separationNextPair T X f g z) ∧
      ¬ IsBorelSeparated T X (value (baireImageScheme f) (pairFirst (separationNextPair T X f g z)))
        (value (baireImageScheme g) (pairSecond (separationNextPair T X f g z))) := by
  have hsS := mem_finiteSequences.mpr ⟨n, hn, hs⟩
  have htS := mem_finiteSequences.mpr ⟨n, hn, ht⟩
  have hfirst := ordinalLeast_spec ordinal_omega _ (inseparable_child_pair hCC hf hg hsS htS hbad)
  have hsecond := ordinalLeast_spec ordinal_omega _ hfirst.2.1
  simp only [separationNextPair, pairFirst_kpair, pairSecond_kpair]
  exact ⟨separation_append_function hs hn hfirst.1,
    separation_append_function ht hn hsecond.1,
    fun _ hp => mem_binUnion.mpr (Or.inl hp),
    fun _ hp => mem_binUnion.mpr (Or.inl hp), hsecond.2.1⟩

/-- **Source:** Jech, repeated bad-prefix refinement in Lemma 11.11, p.146.
**Definition:** The nth pair of prefixes is the nth iterate of the least-child rule from two empty graphs.
**Rationale:** Internal omega recursion gives all finite approximations in one set-coded sequence.
**Formalization:** The state index is the canonical internal natural ordinal. -/
noncomputable def separationStage (T X f g n : V) : V :=
  value (omegaIteration (separationNextPair T X f g) (kpair empty empty)) n

/-- **Source:** Jech, initial stage of the bad-branch construction, p.146.
**Statement:** The initial stage consists of the two empty prefixes.
**Proof:** Apply the initial-value equation of omega recursion.
**Formalization:** Equality of the actual state pair. -/
theorem separationStage_zero (T X f g : V) :
    separationStage T X f g empty = kpair empty empty := omegaIteration_zero _ _

/-- **Source:** Jech, successive stages of the bad-branch construction, p.146.
**Statement:** The next stage applies the specified least-child rule to the current state.
**Proof:** Apply the successor equation of omega recursion.
**Formalization:** The index is required to be a natural ordinal. -/
theorem separationStage_succ (T X f g : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    separationStage T X f g (vsucc n) = separationNextPair T X f g (separationStage T X f g n) :=
  omegaIteration_succ _ _ hn

/-- **Source:** Jech, the finite-stage invariant in Lemma 11.11, p.146.
**Statement:** If the original ranges are inseparable, both stage-n prefixes have domain n and their cylinder images remain inseparable.
**Proof:** At zero the empty cylinders are the whole Baire domain; at a successor use the proved least-child step.
**Formalization:** Verifies all states of the actual recursively constructed sequence. -/
theorem separationStage_spec (hCC : CountableChoice V) {T X f g n : V}
    (hf : IsFunctionFrom f baireSpace X) (hg : IsFunctionFrom g baireSpace X)
    (hbad : ¬ IsBorelSeparated T X (ran f) (ran g)) (hn : n ∈ˢ (omega : V)) :
    IsFunctionFrom (pairFirst (separationStage T X f g n)) n omega ∧
      IsFunctionFrom (pairSecond (separationStage T X f g n)) n omega ∧
      ¬ IsBorelSeparated T X (value (baireImageScheme f) (pairFirst (separationStage T X f g n)))
        (value (baireImageScheme g) (pairSecond (separationStage T X f g n))) := by
  apply natural_induction (fun n =>
    IsFunctionFrom (pairFirst (separationStage T X f g n)) n omega ∧
      IsFunctionFrom (pairSecond (separationStage T X f g n)) n omega ∧
      ¬ IsBorelSeparated T X (value (baireImageScheme f) (pairFirst (separationStage T X f g n)))
        (value (baireImageScheme g) (pairSecond (separationStage T X f g n)))) ?_ ?_ hn
  · rw [separationStage_zero, pairFirst_kpair, pairSecond_kpair]
    have he : IsFunctionFrom (empty : V) empty omega := by
      apply mem_functionSet.mp
      rw [functionSet_empty_domain]
      exact mem_sing.mpr rfl
    refine ⟨he, he, ?_⟩
    rw [value_baireImageScheme empty_mem_finiteSequences_omega,
      value_baireImageScheme empty_mem_finiteSequences_omega, baireCylinder_empty,
      image_values_eq_range hf, image_values_eq_range hg]
    exact hbad
  · intro m hm ih
    rw [separationStage_succ _ _ _ _ hm]
    have hs := separationNextPair_spec hCC hf hg hm ih.1 ih.2.1 ih.2.2
    exact ⟨hs.1, hs.2.1, hs.2.2.2.2⟩

/-- **Source:** Jech, compatibility of successive bad prefixes in Lemma 11.11, p.146.
**Statement:** Each coordinate prefix at a stage is contained in that coordinate at the next stage.
**Proof:** Apply the step invariant to the already verified current state.
**Formalization:** Gives the exact graph inclusions needed for the two branch unions. -/
theorem separationStage_extends (hCC : CountableChoice V) {T X f g n : V}
    (hf : IsFunctionFrom f baireSpace X) (hg : IsFunctionFrom g baireSpace X)
    (hbad : ¬ IsBorelSeparated T X (ran f) (ran g)) (hn : n ∈ˢ (omega : V)) :
    pairFirst (separationStage T X f g n) ⊆ˢ pairFirst (separationStage T X f g (vsucc n)) ∧
      pairSecond (separationStage T X f g n) ⊆ˢ pairSecond (separationStage T X f g (vsucc n)) := by
  have hs := separationStage_spec hCC hf hg hbad hn
  have hnext := separationNextPair_spec hCC hf hg hn hs.1 hs.2.1 hs.2.2
  rw [separationStage_succ _ _ _ _ hn]
  exact ⟨hnext.2.2.1, hnext.2.2.2.1⟩

/-- **Source:** Jech, the two bad infinite branches in Lemma 11.11, p.146.
**Statement:** Inseparable Baire-function ranges yield two actual Baire points whose corresponding prefix images are inseparable at every length.
**Proof:** Take the two prefix-family limits; their restrictions recover
the verified bad stage prefixes exactly.
**Formalization:** Take unions of the ranges of the two bounded graphs of prefixes.
**Axiom note:** No Dependent Choice is used; CountableChoice is confined to the countable separator-array argument. -/
theorem inseparable_baire_branches (hCC : CountableChoice V) {T X f g : V}
    (hf : IsFunctionFrom f baireSpace X) (hg : IsFunctionFrom g baireSpace X)
    (hbad : ¬ IsBorelSeparated T X (ran f) (ran g)) :
    ∃ a, a ∈ˢ (baireSpace : V) ∧ ∃ b, b ∈ˢ (baireSpace : V) ∧
      ∀ n, n ∈ˢ (omega : V) → ¬ IsBorelSeparated T X
        (value (baireImageScheme f) (bairePrefix a n))
        (value (baireImageScheme g) (bairePrefix b n)) := by
  let L := boundedGraph omega (finiteSequences omega) (fun n => pairFirst (separationStage T X f g n))
  let R := boundedGraph omega (finiteSequences omega) (fun n => pairSecond (separationStage T X f g n))
  have hLm (n : V) (hn : n ∈ˢ (omega : V)) :
      pairFirst (separationStage T X f g n) ∈ˢ finiteSequences omega :=
    mem_finiteSequences.mpr ⟨n, hn, (separationStage_spec hCC hf hg hbad hn).1⟩
  have hRm (n : V) (hn : n ∈ˢ (omega : V)) :
      pairSecond (separationStage T X f g n) ∈ˢ finiteSequences omega :=
    mem_finiteSequences.mpr ⟨n, hn, (separationStage_spec hCC hf hg hbad hn).2.1⟩
  have hLf := boundedGraph_isFunctionFrom hLm
  have hRf := boundedGraph_isFunctionFrom hRm
  have hLseq : IsSequence L (omega : V) := ⟨ordinal_omega, hLf.1, hLf.2.1⟩
  have hRseq : IsSequence R (omega : V) := ⟨ordinal_omega, hRf.1, hRf.2.1⟩
  have hLv (n : V) (hn : n ∈ˢ (omega : V)) :
      value L n = pairFirst (separationStage T X f g n) := value_boundedGraph hn (hLm n hn)
  have hRv (n : V) (hn : n ∈ˢ (omega : V)) :
      value R n = pairSecond (separationStage T X f g n) := value_boundedGraph hn (hRm n hn)
  have hL (n : V) (hn : n ∈ˢ (omega : V)) : IsFunctionFrom (value L n) n omega := by
    rw [hLv n hn]
    exact (separationStage_spec hCC hf hg hbad hn).1
  have hR (n : V) (hn : n ∈ˢ (omega : V)) : IsFunctionFrom (value R n) n omega := by
    rw [hRv n hn]
    exact (separationStage_spec hCC hf hg hbad hn).2.1
  have hLs (n : V) (hn : n ∈ˢ (omega : V)) : value L n ⊆ˢ value L (vsucc n) := by
    rw [hLv n hn, hLv (vsucc n) (vsucc_mem_omega hn)]
    exact (separationStage_extends hCC hf hg hbad hn).1
  have hRs (n : V) (hn : n ∈ˢ (omega : V)) : value R n ⊆ˢ value R (vsucc n) := by
    rw [hRv n hn, hRv (vsucc n) (vsucc_mem_omega hn)]
    exact (separationStage_extends hCC hf hg hbad hn).2
  refine ⟨finitePrefixLimit L, finitePrefixLimit_baire hLseq hL hLs,
    finitePrefixLimit R, finitePrefixLimit_baire hRseq hR hRs, ?_⟩
  intro n hn
  rw [finitePrefixLimit_prefix hLseq hL hLs hn, finitePrefixLimit_prefix hRseq hR hRs hn,
    hLv n hn, hRv n hn]
  exact (separationStage_spec hCC hf hg hbad hn).2.2

end Jech.Chapter11
