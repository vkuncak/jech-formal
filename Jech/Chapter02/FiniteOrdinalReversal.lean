import Jech.Chapter02.Arithmetic

/-!
# Reversal of a finite ordinal

The decreasing enumeration of a nonempty finite ordinal $n=m+1$ sends
each $i\in n$ to the unique $j\in n$ with $i+j=m$. Its graph is a
subset of $n\times n$. This lets a recursion on the increasing indices
read a finite sequence in decreasing order.
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 2, finite ordinals and ordinal subtraction,
pp. 20, 24. **Definition:** Pair the finite indices whose sum is the
last index of the given length. **Rationale:** The union of a nonempty
finite ordinal is its last member. **Formalization:** Separation bounds
the graph by the square of the length. -/
noncomputable def finiteOrdinalReversal (n : V) : V :=
  sep (prod n n) (fun p => ∃ i, ∃ j, p = kpair i j ∧ ordinalAdd i j = sUnion n)

/-- **Source:** Jech, Chapter 2, finite ordinals and ordinal subtraction,
pp. 20, 24. **Statement:** A pair in the reversal graph has both
coordinates below the length and sum equal to the last index.
**Proof:** Unpack Separation and use injectivity of ordered pairs.
**Formalization:** The equivalence also covers the empty graph. -/
theorem kpair_mem_finiteOrdinalReversal {n i j : V} :
    kpair i j ∈ˢ finiteOrdinalReversal n ↔
      i ∈ˢ n ∧ j ∈ˢ n ∧ ordinalAdd i j = sUnion n := by
  constructor
  · intro h
    obtain ⟨hb, a, b, he, hab⟩ := mem_sep.mp h
    obtain ⟨rfl, rfl⟩ := kpair_inj he
    exact ⟨(kpair_mem_prod.mp hb).1, (kpair_mem_prod.mp hb).2, hab⟩
  · rintro ⟨hi, hj, he⟩
    exact mem_sep.mpr ⟨kpair_mem_prod.mpr ⟨hi, hj⟩, i, j, rfl, he⟩

/-- **Source:** Jech, Chapter 2, application of Lemma 2.25(ii), p. 24.
**Statement:** The reversal is a function from a finite ordinal to itself.
**Proof:** For $n=m+1$, each input is at most $m$. Ordinal subtraction
from $m$ gives the unique complementary index. **Formalization:** Both
input and output are members of the same finite ordinal set. -/
theorem finiteOrdinalReversal_isFunctionFrom {n : V} (hn : n ∈ˢ (omega : V)) :
    IsFunctionFrom (finiteOrdinalReversal n) n n := by
  have ho := ordinal_natural hn
  refine ⟨⟨fun p hp => prod_isRelation n n p (mem_sep.mp hp).1, ?_⟩, ?_, ?_⟩
  · intro i j k hij hik
    obtain ⟨hi, hj, he⟩ := kpair_mem_finiteOrdinalReversal.mp hij
    obtain ⟨_, hk, he'⟩ := kpair_mem_finiteOrdinalReversal.mp hik
    exact ordinalAdd_left_cancel (ho.mem hi) (ho.mem hj) (ho.mem hk) (he.trans he'.symm)
  · apply ext
    intro i
    constructor
    · rintro hi
      obtain ⟨j, hj⟩ := mem_dom.mp hi
      exact (kpair_mem_finiteOrdinalReversal.mp hj).1
    · intro hi
      obtain ⟨m, hm, rfl⟩ := natural_is_successor hn (ne_empty_of_mem hi)
      have hmo := ordinal_natural hm
      have him : i ⊆ˢ m := by
        rcases mem_vsucc.mp hi with h | rfl
        · exact hmo.subset_of_mem h
        · exact Subset.refl _
      obtain ⟨j, hjo, he, _⟩ := ordinalAdd_remainder (ho.mem hi) hmo him
      have hsub := ordinalAdd_right_subset (ho.mem hi) hjo
      rw [he] at hsub
      have hj : j ∈ˢ vsucc m := by
        rcases (hjo.subset_iff hmo).mp hsub with h | h
        · exact mem_vsucc.mpr (Or.inr h)
        · exact mem_vsucc.mpr (Or.inl h)
      exact mem_dom.mpr ⟨j, kpair_mem_finiteOrdinalReversal.mpr ⟨hi, hj,
        he.trans hmo.union_succ.symm⟩⟩
  · intro j hj
    obtain ⟨i, hi⟩ := mem_ran.mp hj
    exact (kpair_mem_finiteOrdinalReversal.mp hi).2.1

/-- **Source:** Jech, Chapter 2, application of Lemma 2.25(ii), p. 24.
**Statement:** Evaluation of reversal returns the complementary index.
**Proof:** The pair at the given input belongs to the graph.
**Formalization:** The membership premise ensures evaluation is defined. -/
theorem finiteOrdinalReversal_value {n i : V} (hn : n ∈ˢ (omega : V)) (hi : i ∈ˢ n) :
    value (finiteOrdinalReversal n) i ∈ˢ n ∧
      ordinalAdd i (value (finiteOrdinalReversal n) i) = sUnion n := by
  have hf := finiteOrdinalReversal_isFunctionFrom hn
  exact (kpair_mem_finiteOrdinalReversal.mp (pair_value_mem hf.1 (hf.2.1.symm ▸ hi))).2

/-- **Source:** Jech, Chapter 2, finite ordinals and ordinal subtraction,
pp. 20, 24. **Statement:** The last input in the longer reversal has
output zero. **Proof:** Adding zero to the last input leaves it fixed.
**Formalization:** Apply the membership characterization at this pair. -/
theorem finiteOrdinalReversal_last {n : V} (hn : n ∈ˢ (omega : V)) :
    value (finiteOrdinalReversal (vsucc n)) n = empty := by
  have h := finiteOrdinalReversal_isFunctionFrom (vsucc_mem_omega hn)
  apply value_eq_of_pair h.1
  refine kpair_mem_finiteOrdinalReversal.mpr ⟨self_mem_vsucc n, ?_, ?_⟩
  · rcases ((ordinal_natural hn).succ).trichotomy ordinal_empty with hlt | he | hgt
    · exact (not_mem_empty _ hlt).elim
    · exact (not_mem_empty n (he ▸ self_mem_vsucc n)).elim
    · exact hgt
  · rw [ordinalAdd_zero, (ordinal_natural hn).union_succ]

/-- **Source:** Jech, Chapter 2, finite ordinals and ordinal subtraction,
pp. 20, 24. **Statement:** Extending the length by one shifts every old
reversal value by one. **Proof:** The complement in the new length is
the successor of the complement in the old length, by the successor
equation for ordinal addition. **Formalization:** The equation compares
evaluations of the two set-coded reversal graphs. -/
theorem finiteOrdinalReversal_extend {n i : V} (hn : n ∈ˢ (omega : V)) (hi : i ∈ˢ n) :
    value (finiteOrdinalReversal (vsucc n)) i = vsucc (value (finiteOrdinalReversal n) i) := by
  obtain ⟨m, hm, rfl⟩ := natural_is_successor hn (ne_empty_of_mem hi)
  let j := value (finiteOrdinalReversal (vsucc m)) i
  have ⟨hj, he⟩ := finiteOrdinalReversal_value hn hi
  have hmO := ordinal_natural hm
  have hjO := (ordinal_natural hn).mem hj
  have hj' : vsucc j ∈ˢ vsucc (vsucc m) := by
    rcases mem_vsucc.mp hj with hj | hj
    · have hsub := hmO.succ_subset_iff.mpr hj
      rcases (hjO.succ.subset_iff hmO).mp hsub with h | h
      · exact mem_vsucc.mpr (Or.inl (mem_vsucc.mpr (Or.inr h)))
      · exact mem_vsucc.mpr (Or.inl (mem_vsucc.mpr (Or.inl h)))
    · exact mem_vsucc.mpr (Or.inr (congrArg vsucc hj))
  apply value_eq_of_pair (finiteOrdinalReversal_isFunctionFrom (vsucc_mem_omega hn)).1
  refine kpair_mem_finiteOrdinalReversal.mpr ⟨mem_vsucc.mpr (Or.inl hi), hj', ?_⟩
  rw [ordinalAdd_succ _ hjO, he, hmO.union_succ, hmO.succ.union_succ]

end Jech.Chapter02
