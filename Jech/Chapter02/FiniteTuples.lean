import Jech.Chapter02.Sequences

/-!
# Finite tuples and Cartesian products from coordinate graphs

The coordinate graph has domain $n^+$, where $n$ is an internal natural
number. The set encoding agrees with the left-associated pairing used
in Chapter 1. Products use the same recursion with Cartesian product in
place of pairing. A point in the product has a graph of coordinates.
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def foldTupleStep (combine : V → V → V) (f s : V) : V := by
  classical
  exact if dom s = empty then value f empty
    else combine (value s (sUnion (dom s))) (value f (dom s))

private noncomputable def foldTuple (combine : V → V → V) (n f : V) : V :=
  value (canonicalSequence (foldTupleStep combine f) (vsucc n)) n

private theorem foldTuple_zero (combine : V → V → V) (f : V) :
    foldTuple combine empty f = value f empty := by
  classical
  have h := canonicalSequence_solution (foldTupleStep combine f) ordinal_empty.succ
  unfold foldTuple
  rw [h.2.2 empty (self_mem_vsucc empty), foldTupleStep,
    dom_restrict_eq_of_subset (empty_subset _), ite_eq_left rfl]

private theorem foldTuple_succ (combine : V → V → V) {n f : V} (hn : n ∈ˢ (omega : V)) :
    foldTuple combine (vsucc n) f = combine (foldTuple combine n f) (value f (vsucc n)) := by
  classical
  have ho := (ordinal_natural hn).succ
  have hi := self_mem_vsucc (vsucc n)
  have h := canonicalSequence_solution (foldTupleStep combine f) ho.succ
  have h' := canonicalSequence_solution (foldTupleStep combine f) ho
  unfold foldTuple
  rw [h.2.2 _ hi, canonicalSequence_restrict _ ho.succ ho (ho.succ.subset_of_mem hi),
    foldTupleStep, h'.2.1, ite_eq_right (ne_empty_of_mem (self_mem_vsucc n)), (ordinal_natural hn).union_succ]

private theorem foldTuple_congr (combine : V → V → V) {n f g : V} (hn : n ∈ˢ (omega : V))
    (h : ∀ i, i ∈ˢ vsucc n → value f i = value g i) :
    foldTuple combine n f = foldTuple combine n g := by
  refine natural_induction (fun n => (∀ i, i ∈ˢ vsucc n → value f i = value g i) →
    foldTuple combine n f = foldTuple combine n g) ?_ ?_ hn h
  · intro he
    rw [foldTuple_zero, foldTuple_zero, he _ (self_mem_vsucc empty)]
  · intro k hk ih he
    rw [foldTuple_succ _ hk, foldTuple_succ _ hk, he _ (self_mem_vsucc _),
      ih (fun i hi => he i (mem_vsucc.mpr (Or.inl hi)))]

/-- **Source:** Jech, Chapter 1, p. 7, left-associated ordered tuples.
**Definition:** Encode the coordinates of a graph of successor length
by left-associated pairing. At length one the encoding is its only value.
**Rationale:** This is the same encoding as the iterated Kuratowski tuple.
**Formalization:** The index is the predecessor of the arity. Recursion
constructs an internal history through that index. -/
noncomputable def tupleGraph (n f : V) : V :=
  foldTuple kpair n f

/-- **Source:** Jech, Chapter 1, p. 10, finite Cartesian products.
**Definition:** Take the left-associated product of the factors in a graph.
**Rationale:** Using the tuple recursion gives the matching set encoding.
**Formalization:** The index is the predecessor of the positive arity. -/
noncomputable def nfoldProdGraph (n A : V) : V :=
  foldTuple prod n A

/-- **Source:** Jech, Chapter 1, p. 7, one-coordinate tuple.
**Statement:** The tuple of arity one is its zeroth coordinate.
**Proof:** The history at zero takes its initial branch.
**Formalization:** The address is the empty ordinal. -/
theorem tupleGraph_zero (f : V) : tupleGraph empty f = value f empty :=
  foldTuple_zero kpair f

/-- **Source:** Jech, Chapter 1, p. 7, successor tuple.
**Statement:** An extra coordinate appends a pair to the encoded prefix.
**Proof:** Read the recursive history at the new last index.
**Formalization:** The same coordinate graph supplies the prefix values. -/
theorem tupleGraph_succ {n f : V} (hn : n ∈ˢ (omega : V)) :
    tupleGraph (vsucc n) f = kpair (tupleGraph n f) (value f (vsucc n)) :=
  foldTuple_succ kpair hn

/-- **Source:** Jech, Chapter 1, p. 10, one-factor product.
**Statement:** The product of arity one is its zeroth factor.
**Proof:** The initial history returns the first value.
**Formalization:** The address is the empty ordinal. -/
theorem nfoldProdGraph_zero (A : V) : nfoldProdGraph empty A = value A empty :=
  foldTuple_zero prod A

/-- **Source:** Jech, Chapter 1, p. 10, finite product with one further factor.
**Statement:** A further factor takes the Cartesian product of the prefix
product and the factor at the new index.
**Proof:** Read the recursive history at the new last index.
**Formalization:** The same factor graph supplies the prefix values. -/
theorem nfoldProdGraph_succ {n A : V} (hn : n ∈ˢ (omega : V)) :
    nfoldProdGraph (vsucc n) A = prod (nfoldProdGraph n A) (value A (vsucc n)) :=
  foldTuple_succ prod hn

/-- **Source:** Jech, Chapter 1, p. 7, equality of finite tuples.
**Statement:** Fixed-length tuple encodings are equal precisely when
their values at every coordinate are equal.
**Proof:** The initial encoding is a single value. At each successor,
ordered-pair injectivity recovers the prefix and the new coordinate.
**Formalization:** The coordinate domain is the internal successor of n. -/
theorem tupleGraph_eq_iff {n f g : V} (hn : n ∈ˢ (omega : V)) :
    tupleGraph n f = tupleGraph n g ↔ ∀ i, i ∈ˢ vsucc n → value f i = value g i := by
  refine ⟨?_, foldTuple_congr kpair hn⟩
  refine natural_induction (fun n => tupleGraph n f = tupleGraph n g →
    ∀ i, i ∈ˢ vsucc n → value f i = value g i) ?_ ?_ hn
  · intro he i hi
    rw [tupleGraph_zero, tupleGraph_zero] at he
    rcases mem_vsucc.mp hi with hi | rfl
    · exact (not_mem_empty _ hi).elim
    · exact he
  · intro k hk ih he i hi
    rw [tupleGraph_succ hk, tupleGraph_succ hk] at he
    obtain ⟨hp, hl⟩ := kpair_inj he
    rcases mem_vsucc.mp hi with hi | rfl
    · exact ih hp i hi
    · exact hl

/-- **Source:** Jech, Chapter 1, p. 7, equality of finite tuples.
**Statement:** If both coordinate graphs have the indicated domain,
their tuple encodings are equal exactly when the graphs are equal.
**Proof:** Fixed-length tuple equality recovers the values, and functions
with the same domain and values are equal.
**Formalization:** This compares the actual coordinate graphs. -/
theorem tupleGraph_eq_iff_sequence {n f g : V} (hn : n ∈ˢ (omega : V))
    (hf : IsSequence f (vsucc n)) (hg : IsSequence g (vsucc n)) :
    tupleGraph n f = tupleGraph n g ↔ f = g := by
  refine ⟨fun h => function_ext hf.2.1 hg.2.1 (hf.2.2.trans hg.2.2.symm) ?_, fun h => h ▸ rfl⟩
  exact fun i hi => (tupleGraph_eq_iff hn).mp h i (hf.2.2 ▸ hi)

/-- **Source:** Jech, Chapter 1, p. 10, finite product factor agreement.
**Statement:** Factor graphs that agree at every used index have the same product.
**Proof:** Apply the common folding rule to the pointwise equal inputs.
**Formalization:** Values outside the arity play no role. -/
theorem nfoldProdGraph_congr {n A B : V} (hn : n ∈ˢ (omega : V))
    (h : ∀ i, i ∈ˢ vsucc n → value A i = value B i) :
    nfoldProdGraph n A = nfoldProdGraph n B :=
  foldTuple_congr prod hn h

/-- **Source:** Jech, Chapter 1, p. 10, coordinate description of finite products.
**Statement:** A tuple belongs to a finite product precisely when each
coordinate belongs to the corresponding factor.
**Proof:** Use the matching successor equations and binary-product membership.
**Formalization:** Both families supply values at indices in the same internal domain. -/
theorem tupleGraph_mem_nfoldProdGraph {n A f : V} (hn : n ∈ˢ (omega : V)) :
    tupleGraph n f ∈ˢ nfoldProdGraph n A ↔ ∀ i, i ∈ˢ vsucc n → value f i ∈ˢ value A i := by
  refine natural_induction (fun n => tupleGraph n f ∈ˢ nfoldProdGraph n A ↔
    ∀ i, i ∈ˢ vsucc n → value f i ∈ˢ value A i) ?_ ?_ hn
  · rw [tupleGraph_zero, nfoldProdGraph_zero]
    refine ⟨fun h i hi => ?_, fun h => h _ (self_mem_vsucc empty)⟩
    rcases mem_vsucc.mp hi with hi | rfl
    · exact (not_mem_empty _ hi).elim
    · exact h
  · intro k hk ih
    rw [tupleGraph_succ hk, nfoldProdGraph_succ hk, kpair_mem_prod, ih]
    refine ⟨fun h i hi => ?_, fun h => ⟨fun i hi => h i (mem_vsucc.mpr (Or.inl hi)),
      h _ (self_mem_vsucc _)⟩⟩
    rcases mem_vsucc.mp hi with hi | rfl
    · exact h.1 i hi
    · exact h.2

private theorem empty_sequence : IsSequence (empty : V) empty := by
  refine ⟨ordinal_empty, ⟨fun p hp => (not_mem_empty p hp).elim, ?_⟩, ?_⟩
  · exact fun _ _ _ hp _ => (not_mem_empty _ hp).elim
  · apply ext
    intro i
    refine ⟨fun h => ?_, fun h => (not_mem_empty _ h).elim⟩
    obtain ⟨p, hp⟩ := mem_dom.mp h
    exact (not_mem_empty _ hp).elim

private theorem coordinates_of_mem_graph {n A p : V} (hn : n ∈ˢ (omega : V))
    (hp : p ∈ˢ nfoldProdGraph n A) :
    ∃ f, IsSequence f (vsucc n) ∧ (∀ i, i ∈ˢ vsucc n → value f i ∈ˢ value A i) ∧
      p = tupleGraph n f := by
  refine natural_induction (fun n => ∀ p, p ∈ˢ nfoldProdGraph n A →
    ∃ f, IsSequence f (vsucc n) ∧ (∀ i, i ∈ˢ vsucc n → value f i ∈ˢ value A i) ∧
      p = tupleGraph n f) ?_ ?_ hn p hp
  · intro p hp
    rw [nfoldProdGraph_zero] at hp
    let f := sequenceAppend empty empty p
    have hval : value f empty = p := value_sequenceAppend_last empty_sequence p
    refine ⟨f, empty_sequence.append p, ?_, by rw [tupleGraph_zero, hval]⟩
    intro i hi
    rcases mem_vsucc.mp hi with hi | rfl
    · exact (not_mem_empty _ hi).elim
    · exact hval.symm ▸ hp
  · intro k hk ih p hp
    rw [nfoldProdGraph_succ hk] at hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    obtain ⟨f, hf, hc, hx⟩ := ih x hx
    let g := sequenceAppend f (vsucc k) y
    have hval : value g (vsucc k) = y := value_sequenceAppend_last hf y
    refine ⟨g, hf.append y, ?_, ?_⟩
    · intro i hi
      rcases mem_vsucc.mp hi with hi | rfl
      · exact (value_sequenceAppend_of_mem hf y hi).symm ▸ hc i hi
      · exact hval.symm ▸ hy
    · rw [tupleGraph_succ hk, hval, hx, (tupleGraph_eq_iff hk).mpr
        (fun i hi => (value_sequenceAppend_of_mem hf y hi).symm)]

/-- **Source:** Jech, Chapter 1, p. 10, tuple representation of all product members.
**Statement:** A product member has an actual sequence of coordinates, and
any tuple graph with entries in the factors yields a member.
**Proof:** Unpack the last pair and append its last coordinate to the prefix
graph. Conversely, apply the coordinate membership test.
**Formalization:** The witness is an internal function graph of exact length. -/
theorem mem_nfoldProdGraph {n A p : V} (hn : n ∈ˢ (omega : V)) :
    p ∈ˢ nfoldProdGraph n A ↔
      ∃ f, IsSequence f (vsucc n) ∧ (∀ i, i ∈ˢ vsucc n → value f i ∈ˢ value A i) ∧
        p = tupleGraph n f :=
  ⟨coordinates_of_mem_graph hn, fun ⟨_, _, h, e⟩ => e.symm ▸ (tupleGraph_mem_nfoldProdGraph hn).mpr h⟩

end Jech.Chapter02
