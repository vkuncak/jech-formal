import Jech.Chapter03.Countability
import Jech.Chapter03.FiniteOrdinalSequenceCodes

/-!
# Comparing the graph code with the former list code

The fold keeps its history and sequence operations internal. On the
finite ordinal sequences of Exercises 3.4 and 3.6, it gives exactly the
same value as recursive canonical pairing on the sequence's list of entries.
-/

namespace Jech.Chapter03

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

private theorem sequenceList_tail {f n : V} (hn : n ∈ˢ (omega : V)) (hdom : dom f = vsucc n) :
    finiteSequenceList f = value f empty :: finiteSequenceList (finiteOrdinalSequenceTail f) := by
  obtain ⟨m, rfl⟩ := mem_omega_iff.mp hn
  have htail := dom_finiteOrdinalSequenceTail hn hdom
  have hd : dom f = vnat (m + 1) := hdom
  rw [finiteSequenceList_of_domain hd, finiteSequenceList_of_domain htail, List.ofFn_succ]
  congr 1
  apply congrArg List.ofFn
  funext i
  have hi : (vnat i.val : V) ∈ˢ dom (finiteOrdinalSequenceTail f) :=
    htail.symm ▸ finiteOrdinal_mem_iff.mpr i.isLt
  exact (value_finiteOrdinalSequenceTail hi).symm

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p. 34.
**Statement:** The internal graph code of a finite ordinal sequence agrees with its previous list code.
**Proof:** Both codes return zero at the empty domain and pair the head with the same tail code in the successor case.
**Formalization:** This comparison uses the list representation on the boundary and leaves the graph algorithm independent of it. -/
theorem finiteOrdinalSequenceCode_eq_naturalListCode {f : V} (hf : IsFiniteOrdinalSequence f) :
    finiteOrdinalSequenceCode f = naturalListCode (finiteSequenceList f) := by
  let P (n : V) := ∀ f, IsFiniteOrdinalSequence f → dom f = n →
    finiteOrdinalSequenceCode f = naturalListCode (finiteSequenceList f)
  have hz : P empty := by
    intro f hf hd
    have hd' : dom f = vnat 0 := hd
    rw [finiteOrdinalSequenceCode_zero hf hd, finiteSequenceList_of_domain hd', List.ofFn_zero]
    rfl
  have hs : ∀ n, n ∈ˢ (omega : V) → P n → P (vsucc n) := by
    intro n hn ih f hf hd
    have ht := finiteOrdinalSequenceTail_ordinal hf hn hd
    rw [finiteOrdinalSequenceCode_succ hf hn hd, sequenceList_tail hn hd,
      ih _ ht (dom_finiteOrdinalSequenceTail hn hd)]
    rfl
  have hn : dom f ∈ˢ (omega : V) := by
    obtain ⟨n, hn, _, _, hd⟩ := hf.1
    exact hd.symm ▸ hn
  exact natural_induction P hz hs hn f hf rfl

end Jech.Chapter03
