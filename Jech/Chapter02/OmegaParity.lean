import Jech.Chapter02.NormalFunctions

/-!
# Alternating parity on omega

The two colors are zero and its successor. Starting at zero and
switching colors at every step assigns one color to each internal
natural. Consequently distinct indices of one color have at least
one index strictly between them.
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def switchParity (a : V) : V := by
  classical
  exact if a = empty then vsucc empty else empty

/-- **Source:** Jech, Chapters 2 and 9, the omega iteration in Exercise 2.6
and alternating finite intervals in the proof of (9.2).
**Definition:** The parity graph starts at zero and switches colors on each successor.
**Rationale:** Its fibers mark alternating indices in the natural order.
**Formalization:** The entire function is constructed by internal omega recursion. -/
noncomputable def omegaParity : V := omegaIteration switchParity empty

/-- **Source:** Jech, Chapter 9, alternating finite intervals in the proof of (9.2).
**Statement:** Parity is an internal function from omega into the ordinal two.
**Proof:** The first color is zero and switching takes either color to a color.
**Formalization:** The two colors are the first two internal ordinals. -/
theorem omegaParity_isFunctionFrom :
    IsFunctionFrom (omegaParity : V) omega (vsucc (vsucc empty)) := by
  refine ⟨(omegaIteration_sequence switchParity (empty : V)).2.1,
    (omegaIteration_sequence switchParity (empty : V)).2.2, ?_⟩
  intro a ha
  obtain ⟨n, hn⟩ := mem_ran.mp ha
  have hn' : n ∈ˢ (omega : V) :=
    (omegaIteration_sequence switchParity (empty : V)).2.2 ▸ mem_dom.mpr ⟨a, hn⟩
  rw [← value_eq_of_pair (omegaIteration_sequence switchParity (empty : V)).2.1 hn]
  refine natural_induction (fun n => value (omegaParity : V) n ∈ˢ vsucc (vsucc empty)) ?_ ?_ hn'
  · rw [omegaParity, omegaIteration_zero]
    exact mem_vsucc.mpr (Or.inl (self_mem_vsucc empty))
  · intro m hm _
    rw [omegaParity, omegaIteration_succ _ _ hm]
    unfold switchParity
    split
    · exact self_mem_vsucc _
    · exact mem_vsucc.mpr (Or.inl (self_mem_vsucc empty))

/-- **Source:** Jech, Chapter 9, alternating finite intervals in the proof of (9.2).
**Statement:** Adjacent internal indices have different parity.
**Proof:** Switching changes zero to one and changes every other input to zero.
**Formalization:** The comparison is between values of the internal parity graph. -/
theorem omegaParity_succ_ne {n : V} (hn : n ∈ˢ (omega : V)) :
    value omegaParity (vsucc n) ≠ value omegaParity n := by
  unfold omegaParity
  rw [omegaIteration_succ _ _ hn]
  unfold switchParity
  split
  · next he => rw [he]; exact ne_empty_of_mem (self_mem_vsucc (empty : V))
  · next he => exact Ne.symm he

/-- **Source:** Jech, Chapter 9, alternating finite intervals in the proof of (9.2).
**Statement:** The second successor of an index is at most any later index of the same parity.
**Proof:** The first successor is at most the later index. Equality would give
opposite parity, so the first successor is strictly earlier as well.
**Formalization:** The strict and non-strict comparisons use membership and
inclusion of internal ordinals. -/
theorem omegaParity_same_separated {i j : V} (hi : i ∈ˢ (omega : V)) (hj : j ∈ˢ (omega : V))
    (hij : i ∈ˢ j) (hpar : value omegaParity i = value omegaParity j) : vsucc (vsucc i) ⊆ˢ j := by
  have hjO := ordinal_natural hj
  have hiO := ordinal_natural hi
  have hsub := hjO.succ_subset_iff.mpr hij
  apply hjO.succ_subset_iff.mpr
  rcases (hiO.succ.subset_iff hjO).mp hsub with he | h
  · exact (omegaParity_succ_ne hi ((congrArg (value omegaParity) he).trans hpar.symm)).elim
  · exact h

end Jech.Chapter02
