import Jech.Chapter03.CanonicalPairing
import Jech.Chapter03.FiniteSequences
import Jech.Chapter02.FiniteSequenceFolds
import Jech.Chapter02.FiniteOrdinalReversal

/-!
# Coding finite ordinal sequences by an internal fold

A finite sequence of ordinals has a set of entries and hence an ordinal
bound. An infinite cardinal above those entries also bounds all recursive
codes obtained from them. With that cardinal as the state set, the code is
the final value of a finite internal history. Reversal supplies the entries
from right to left, so the first entry is paired with the code of the tail.

The history equation uses the same update on overlapping state bounds.
It therefore gives a canonical value independent of the particular
infinite cardinal used to keep the history bounded.
-/

namespace Jech.Chapter03

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p. 34, sequence class.
**Definition:** A finite ordinal sequence is a finite internal function
whose range consists of ordinals.
**Rationale:** The class includes sequences with any ordinal entries.
**Formalization:** The domain is finite and the ordinalhood condition is on the actual range. -/
def IsFiniteOrdinalSequence (f : V) : Prop :=
  IsFiniteSequence f ∧ ∀ x, x ∈ˢ ran f → IsOrdinal x

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p. 34.
**Statement:** A finite sequence in an ordinal is a finite ordinal sequence.
**Proof:** Its finite domain is part of carrier membership, and
each range member of the ordinal is itself an ordinal.
**Formalization:** Connects the bounded set carrier to the global class predicate. -/
theorem finiteOrdinalSequence_of_mem {A f : V} (hA : IsOrdinal A)
    (hf : f ∈ˢ finiteSequences A) : IsFiniteOrdinalSequence f := by
  obtain ⟨n, hn, hfn⟩ := mem_finiteSequences.mp hf
  exact ⟨⟨n, hn, ordinal_natural hn, hfn.1, hfn.2.1⟩, fun x hx => hA.mem (hfn.2.2 x hx)⟩

private theorem finiteSequence_domain {f : V} (hf : IsFiniteSequence f) :
    dom f ∈ˢ (omega : V) ∧ IsFunction f := by
  obtain ⟨n, hn, _, hfn, hd⟩ := hf
  exact ⟨hd.symm ▸ hn, hfn⟩

private theorem ordinalSequence_bounded {f k : V} (hf : IsFiniteOrdinalSequence f)
    (h : ran f ⊆ˢ k) : f ∈ˢ finiteSequences k :=
  let hd := finiteSequence_domain hf.1
  mem_finiteSequences.mpr ⟨dom f, hd.1, hd.2, rfl, h⟩

private theorem finiteSequence_from_domain {f A : V} (hf : f ∈ˢ finiteSequences A) :
    dom f ∈ˢ (omega : V) ∧ IsFunctionFrom f (dom f) A := by
  obtain ⟨n, hn, hfn⟩ := mem_finiteSequences.mp hf
  rw [hfn.2.1]
  exact ⟨hn, hfn⟩

private theorem gamma_mem_cardinal_iff {k p : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hp : IsOrdinalPair p) :
    canonicalGamma p ∈ˢ k ↔ p ∈ˢ prod k k := by
  constructor
  · intro h
    have h' : canonicalGamma p ∈ˢ canonicalSquareType k := by
      rw [canonicalSquareType_infinite_cardinal hk hω]
      exact h
    obtain ⟨q, hq, he⟩ := canonicalGamma_surjective_on_square hk.ordinal h'
    exact canonicalGamma_injective (ordinalPair_of_mem_square hk.ordinal hq) hp he ▸ hq
  · intro hp
    have h := canonicalGamma_mem_squareType hk.ordinal hp
    rwa [canonicalSquareType_infinite_cardinal hk hω] at h

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p. 34.
**Definition:** Remove the first entry of a finite sequence by reading its successor positions.
**Rationale:** The successor of a retained index is its actual position in the original graph.
**Formalization:** The domain is the union of the original domain, which is the predecessor for a nonempty finite sequence. -/
noncomputable def finiteOrdinalSequenceTail (f : V) : V :=
  graph (sUnion (dom f)) (fun i => value f (vsucc i))

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p. 34.
**Statement:** If a sequence has successor domain, its tail has the predecessor as domain.
**Proof:** The graph constructor gives the union of the old domain as the new domain.
**Formalization:** All lengths are internal finite ordinals. -/
theorem dom_finiteOrdinalSequenceTail {f n : V} (hn : n ∈ˢ (omega : V))
    (hd : dom f = vsucc n) : dom (finiteOrdinalSequenceTail f) = n := by
  rw [finiteOrdinalSequenceTail, dom_graph, hd, (ordinal_natural hn).union_succ]

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p. 34.
**Statement:** Each tail value is the original value at the successor of its index.
**Proof:** Evaluate the graph at the indicated retained position.
**Formalization:** The index belongs to the actual domain of the tail. -/
theorem value_finiteOrdinalSequenceTail {f i : V} (hi : i ∈ˢ dom (finiteOrdinalSequenceTail f)) :
    value (finiteOrdinalSequenceTail f) i = value f (vsucc i) := by
  rw [finiteOrdinalSequenceTail, dom_graph] at hi
  exact value_graph_on _ _ hi

private theorem succ_mem_succ {i n : V} (hn : n ∈ˢ (omega : V)) (hi : i ∈ˢ n) :
    vsucc i ∈ˢ vsucc n := by
  have hiO := (ordinal_natural hn).mem hi
  rcases (hiO.succ.subset_iff (ordinal_natural hn)).mp ((ordinal_natural hn).succ_subset_iff.mpr hi) with h | h
  · exact mem_vsucc.mpr (Or.inr h)
  · exact mem_vsucc.mpr (Or.inl h)

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p. 34.
**Statement:** The tail of a bounded finite sequence with successor domain is a bounded finite sequence in the same carrier.
**Proof:** Its length is finite and each retained value comes from the original function.
**Formalization:** No external list is used to form the tail. -/
theorem finiteOrdinalSequenceTail_mem {f k n : V} (hf : f ∈ˢ finiteSequences k)
    (hn : n ∈ˢ (omega : V)) (hd : dom f = vsucc n) :
    finiteOrdinalSequenceTail f ∈ˢ finiteSequences k := by
  have hdom : sUnion (dom f) = n := by rw [hd, (ordinal_natural hn).union_succ]
  have hfun : IsFunctionFrom f (dom f) k := (finiteSequence_from_domain hf).2
  unfold finiteOrdinalSequenceTail
  rw [hdom]
  exact mem_finiteSequences.mpr ⟨n, hn, graph_isFunctionFrom
    (fun _ hi => function_value_mem hfun (hd.symm ▸ succ_mem_succ hn hi))⟩

private noncomputable def ordinalSequenceStep (f k : V) : V :=
  boundedGraph (prod (dom f) k) k (fun p => vsucc (canonicalGamma
    (kpair (value f (value (finiteOrdinalReversal (dom f)) (pairFirst p))) (pairSecond p))))

private theorem ordinalSequenceStep_bound {f k i x : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hf : f ∈ˢ finiteSequences k)
    (hi : i ∈ˢ dom f) (hx : x ∈ˢ k) :
    vsucc (canonicalGamma (kpair (value f (value (finiteOrdinalReversal (dom f)) i)) x)) ∈ˢ k := by
  let l := value f (value (finiteOrdinalReversal (dom f)) i)
  have h := finiteSequence_from_domain hf
  have hl : l ∈ˢ k := function_value_mem h.2 (finiteOrdinalReversal_value h.1 hi).1
  have hlim := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.ordinal).mpr hω)
  exact hlim.succ_mem ((gamma_mem_cardinal_iff hk hω
    (isOrdinalPair_kpair (hk.ordinal.mem hl) (hk.ordinal.mem hx))).mpr (kpair_mem_prod.mpr ⟨hl, hx⟩))

private theorem ordinalSequenceStep_function {f k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hf : f ∈ˢ finiteSequences k) :
    IsFunctionFrom (ordinalSequenceStep f k) (prod (dom f) k) k := by
  apply boundedGraph_isFunctionFrom
  intro p hp
  obtain ⟨i, hi, x, hx, rfl⟩ := mem_prod.mp hp
  rw [pairFirst_kpair, pairSecond_kpair]
  exact ordinalSequenceStep_bound hk hω hf hi hx

private theorem ordinalSequenceStep_value {f k i x : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hf : f ∈ˢ finiteSequences k) (hi : i ∈ˢ dom f) (hx : x ∈ˢ k) :
    value (ordinalSequenceStep f k) (kpair i x) =
      vsucc (canonicalGamma (kpair (value f (value (finiteOrdinalReversal (dom f)) i)) x)) := by
  unfold ordinalSequenceStep
  rw [value_boundedGraph (kpair_mem_prod.mpr ⟨hi, hx⟩) (by
    rw [pairFirst_kpair, pairSecond_kpair]
    exact ordinalSequenceStep_bound hk hω hf hi hx), pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p. 34.
**Definition:** The fold of a finite ordinal sequence starts at zero and pairs its entries in reverse order with the running state.
**Rationale:** The final state is the canonical pairing code of the sequence.
**Formalization:** The operation graph and the finite history are formed within the chosen cardinal bound. -/
noncomputable def finiteOrdinalSequenceFold (f k : V) : V :=
  finiteFold k (ordinalSequenceStep f k) empty (dom f)

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p. 34.
**Statement:** The fold of a sequence in an infinite cardinal stays in that cardinal.
**Proof:** Every reverse update preserves the cardinal bound and the initial state belongs to it.
**Formalization:** Bounded finite recursion gives the exact carrier membership for the final state. -/
theorem finiteOrdinalSequenceFold_mem {f k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hf : f ∈ˢ finiteSequences k) :
    finiteOrdinalSequenceFold f k ∈ˢ k :=
  finiteFold_mem (finiteSequence_from_domain hf).1 (hω _ empty_mem_omega)
    (ordinalSequenceStep_function hk hω hf)

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p. 34.
**Statement:** The fold of an empty-domain sequence is zero.
**Proof:** The empty history returns its initial state.
**Formalization:** The equation is on the final state of the actual history graph. -/
theorem finiteOrdinalSequenceFold_zero {f k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hf : f ∈ˢ finiteSequences k) (hf0 : dom f = empty) :
    finiteOrdinalSequenceFold f k = empty := by
  unfold finiteOrdinalSequenceFold
  rw [hf0]
  exact finiteFold_zero (hω _ empty_mem_omega) (hf0 ▸ ordinalSequenceStep_function hk hω hf)

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p. 34.
**Statement:** For a sequence of successor length, the code pairs the first entry with the tail's fold and takes the successor.
**Proof:** The reversal on the longer domain agrees with the tail's reversal after shifting the indices. The last update reads the first entry.
**Formalization:** The equality compares two actual finite history graphs bounded by the same cardinal. -/
theorem finiteOrdinalSequenceFold_succ {f k n : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hf : f ∈ˢ finiteSequences k)
    (hn : n ∈ˢ (omega : V)) (hdom : dom f = vsucc n) :
    finiteOrdinalSequenceFold f k = vsucc (canonicalGamma
      (kpair (value f empty) (finiteOrdinalSequenceFold (finiteOrdinalSequenceTail f) k))) := by
  let t := finiteOrdinalSequenceTail f
  have ht : t ∈ˢ finiteSequences k := finiteOrdinalSequenceTail_mem hf hn hdom
  have hdt : dom t = n := dom_finiteOrdinalSequenceTail hn hdom
  have hs := ordinalSequenceStep_function hk hω hf
  have hs' := ordinalSequenceStep_function hk hω ht
  have hagree (i : V) (hi : i ∈ˢ n) (x : V) (hx : x ∈ˢ k) :
      value (ordinalSequenceStep t k) (kpair i x) = value (ordinalSequenceStep f k) (kpair i x) := by
    rw [ordinalSequenceStep_value hk hω ht (hdt.symm ▸ hi) hx,
      ordinalSequenceStep_value hk hω hf (hdom.symm ▸ mem_vsucc.mpr (Or.inl hi)) hx,
      hdt, hdom, finiteOrdinalReversal_extend hn hi,
      value_finiteOrdinalSequenceTail (hdt.symm ▸ (finiteOrdinalReversal_value hn hi).1)]
  have hstate := finiteOrdinalSequenceFold_mem hk hω ht
  have hstep : finiteOrdinalSequenceFold f k = value (ordinalSequenceStep f k)
      (kpair n (finiteOrdinalSequenceFold t k)) := by
    unfold finiteOrdinalSequenceFold
    rw [hdom, finiteFold_succ hn (hω _ empty_mem_omega) (hdt ▸ hs') (hdom ▸ hs) hagree, hdt]
  rw [hstep, ordinalSequenceStep_value hk hω hf (hdom.symm ▸ self_mem_vsucc n) hstate,
    hdom, finiteOrdinalReversal_last hn]

private theorem mem_of_succ_mem_succ {i n : V} (hn : n ∈ˢ (omega : V))
    (hi : vsucc i ∈ˢ vsucc n) : i ∈ˢ n := by
  rcases mem_vsucc.mp hi with h | h
  · exact (ordinal_natural hn).transitive _ _ h (self_mem_vsucc i)
  · exact h ▸ self_mem_vsucc i

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p. 34.
**Statement:** Two infinite cardinal state bounds for the same finite sequence give equal final codes.
**Proof:** Compare the histories by natural induction. Equal prior states give the same next code under both bounds.
**Formalization:** Membership in each state set follows from the corresponding internal history function. -/
theorem finiteOrdinalSequenceFold_congr {f k l : V} (hk : IsCardinal k) (hl : IsCardinal l)
    (hωk : (omega : V) ⊆ˢ k) (hωl : (omega : V) ⊆ˢ l)
    (hfk : f ∈ˢ finiteSequences k) (hfl : f ∈ˢ finiteSequences l) :
    finiteOrdinalSequenceFold f k = finiteOrdinalSequenceFold f l := by
  let n := dom f
  let sk := ordinalSequenceStep f k
  let sl := ordinalSequenceStep f l
  have hn : n ∈ˢ (omega : V) := (finiteSequence_from_domain hfk).1
  have hsk : IsFunctionFrom sk (prod n k) k := ordinalSequenceStep_function hk hωk hfk
  have hsl : IsFunctionFrom sl (prod n l) l := ordinalSequenceStep_function hl hωl hfl
  have hzk := hωk _ empty_mem_omega
  have hzl := hωl _ empty_mem_omega
  let fk := finiteRecursionGraph k sk empty n
  let fl := finiteRecursionGraph l sl empty n
  have hfk' : IsFunctionFrom fk (vsucc n) k := finiteRecursionGraph_isFunctionFrom hn hzk hsk
  have hfl' : IsFunctionFrom fl (vsucc n) l := finiteRecursionGraph_isFunctionFrom hn hzl hsl
  change value fk n = value fl n
  refine natural_induction (fun i => i ∈ˢ vsucc n → value fk i = value fl i) ?_ ?_ hn (self_mem_vsucc n)
  · intro _
    exact (value_finiteRecursionGraph_zero hn hzk hsk).trans (value_finiteRecursionGraph_zero hn hzl hsl).symm
  · intro i _ ih hi
    have hin := mem_of_succ_mem_succ hn hi
    have hin' : i ∈ˢ vsucc n := mem_vsucc.mpr (Or.inl hin)
    change value (finiteRecursionGraph k sk empty n) (vsucc i) =
      value (finiteRecursionGraph l sl empty n) (vsucc i)
    rw [value_finiteRecursionGraph_succ hn hzk hsk hin, value_finiteRecursionGraph_succ hn hzl hsl hin]
    change value (ordinalSequenceStep f k) (kpair i (value fk i)) =
      value (ordinalSequenceStep f l) (kpair i (value fl i))
    rw [ordinalSequenceStep_value hk hωk hfk hin (function_value_mem hfk' hin'),
      ordinalSequenceStep_value hl hωl hfl hin (function_value_mem hfl' hin'), ih hin']

private noncomputable def ordinalSequenceBound (f : V) : V :=
  aleph (vsucc (sUnion (ran f)))

private theorem ordinalSequenceBound_cardinal {f : V} (hf : IsFiniteOrdinalSequence f) :
    IsCardinal (ordinalSequenceBound f) :=
  aleph_cardinal (ordinal_union hf.2).succ

private theorem ordinalSequenceBound_infinite {f : V} (hf : IsFiniteOrdinalSequence f) :
    (omega : V) ⊆ˢ ordinalSequenceBound f :=
  omega_subset_aleph (ordinal_union hf.2).succ

private theorem ordinalSequenceBound_valid {f : V} (hf : IsFiniteOrdinalSequence f) :
    f ∈ˢ finiteSequences (ordinalSequenceBound f) := by
  apply ordinalSequence_bounded hf
  intro x hx
  have hU := ordinal_union hf.2
  have hsub : x ⊆ˢ sUnion (ran f) := fun y hy => mem_sUnion.mpr ⟨x, hx, hy⟩
  have hxU : x ∈ˢ vsucc (sUnion (ran f)) := by
    rcases ((hf.2 x hx).subset_iff hU).mp hsub with he | hlt
    · exact mem_vsucc.mpr (Or.inr he)
    · exact mem_vsucc.mpr (Or.inl hlt)
  exact aleph_extensive hU.succ x hxU

/-- **Source:** Jech, Chapter 3, Exercises 3.4 and 3.6, p. 34.
**Definition:** Code a finite ordinal sequence by its fold in an infinite cardinal above its entries.
**Rationale:** The bound chosen from the range lets one formula handle every finite ordinal sequence.
**Formalization:** The bound and all recursion states are internal sets. -/
noncomputable def finiteOrdinalSequenceCode (f : V) : V :=
  finiteOrdinalSequenceFold f (ordinalSequenceBound f)

/-- **Source:** Jech, Chapter 3, Exercises 3.4 and 3.6, p. 34.
**Statement:** Any infinite cardinal containing a finite ordinal sequence suffices to compute its canonical graph code.
**Proof:** Compare the designated fold with the fold at the given bound.
**Formalization:** The equation equates states of actual internal recursions. -/
theorem finiteOrdinalSequenceCode_eq_fold {f k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hf : f ∈ˢ finiteSequences k) :
    finiteOrdinalSequenceCode f = finiteOrdinalSequenceFold f k := by
  have hf' := finiteOrdinalSequence_of_mem hk.ordinal hf
  exact finiteOrdinalSequenceFold_congr (ordinalSequenceBound_cardinal hf') hk
    (ordinalSequenceBound_infinite hf') hω (ordinalSequenceBound_valid hf') hf

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p. 34.
**Statement:** Every finite ordinal sequence has an ordinal graph code.
**Proof:** Its folded value belongs to the designated cardinal, an ordinal.
**Formalization:** Ordinalhood follows from internal state membership. -/
theorem finiteOrdinalSequenceCode_ordinal {f : V} (hf : IsFiniteOrdinalSequence f) :
    IsOrdinal (finiteOrdinalSequenceCode f) := by
  have hk := ordinalSequenceBound_cardinal hf
  exact hk.ordinal.mem (finiteOrdinalSequenceFold_mem hk (ordinalSequenceBound_infinite hf)
    (ordinalSequenceBound_valid hf))

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p. 34.
**Statement:** The graph code of an empty-domain finite ordinal sequence is zero.
**Proof:** Its fold has no updates at the designated cardinal bound.
**Formalization:** The domain is the actual empty set, not a length annotation. -/
theorem finiteOrdinalSequenceCode_zero {f : V} (hf : IsFiniteOrdinalSequence f)
    (hdom : dom f = empty) : finiteOrdinalSequenceCode f = empty :=
  finiteOrdinalSequenceFold_zero (ordinalSequenceBound_cardinal hf) (ordinalSequenceBound_infinite hf)
    (ordinalSequenceBound_valid hf) hdom

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p. 34.
**Statement:** A successor-domain sequence has graph code obtained by pairing its head with the canonical graph code of its tail, then taking the successor.
**Proof:** Compute the head step at the original bound, then use independence of the bound for the tail.
**Formalization:** Both sequence codes are computed by graph recursions. -/
theorem finiteOrdinalSequenceCode_succ {f n : V} (hf : IsFiniteOrdinalSequence f)
    (hn : n ∈ˢ (omega : V)) (hdom : dom f = vsucc n) :
    finiteOrdinalSequenceCode f = vsucc (canonicalGamma
      (kpair (value f empty) (finiteOrdinalSequenceCode (finiteOrdinalSequenceTail f)))) := by
  have hk := ordinalSequenceBound_cardinal hf
  have hω := ordinalSequenceBound_infinite hf
  have hf' := ordinalSequenceBound_valid hf
  rw [finiteOrdinalSequenceCode_eq_fold hk hω (finiteOrdinalSequenceTail_mem hf' hn hdom)]
  change finiteOrdinalSequenceFold f (ordinalSequenceBound f) = _
  exact finiteOrdinalSequenceFold_succ hk hω hf' hn hdom

private theorem graph_eq_empty_of_dom_empty {f : V} (hf : IsFunction f)
    (hd : dom f = empty) : f = empty := by
  apply ConLeche.SetTheory.ext
  intro p
  constructor
  · intro hp
    obtain ⟨a, b, rfl⟩ := hf.1 p hp
    exact (not_mem_empty a (hd ▸ mem_dom.mpr ⟨b, hp⟩)).elim
  · intro hp
    exact (not_mem_empty p hp).elim

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p. 34.
**Statement:** The tail of a finite ordinal sequence is a finite ordinal sequence.
**Proof:** The tail lies in any infinite cardinal containing the original sequence.
**Formalization:** Its entries are those of the actual successor-shifted graph. -/
theorem finiteOrdinalSequenceTail_ordinal {f n : V} (hf : IsFiniteOrdinalSequence f)
    (hn : n ∈ˢ (omega : V)) (hd : dom f = vsucc n) :
    IsFiniteOrdinalSequence (finiteOrdinalSequenceTail f) :=
  finiteOrdinalSequence_of_mem (ordinalSequenceBound_cardinal hf).ordinal
    (finiteOrdinalSequenceTail_mem (ordinalSequenceBound_valid hf) hn hd)

private theorem head_ordinal {f n : V} (hf : IsFiniteOrdinalSequence f)
    (hn : n ∈ˢ (omega : V)) (hd : dom f = vsucc n) : IsOrdinal (value f empty) := by
  have h0 : (empty : V) ∈ˢ vsucc n := (ordinal_natural hn).succ.zero_mem_iff.mpr (vsucc_ne_empty _)
  exact hf.2 _ (value_mem_ran (finiteSequence_domain hf.1).2 (hd.symm ▸ h0))

private theorem ordinalSequence_eq_of_head_tail {f g n m : V} (hf : IsFiniteOrdinalSequence f)
    (hg : IsFiniteOrdinalSequence g) (hn : n ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V))
    (hdf : dom f = vsucc n) (hdg : dom g = vsucc m)
    (h0 : value f empty = value g empty) (ht : finiteOrdinalSequenceTail f = finiteOrdinalSequenceTail g) :
    f = g := by
  have hdtf := dom_finiteOrdinalSequenceTail hn hdf
  have hdtg := dom_finiteOrdinalSequenceTail hm hdg
  have hnm : n = m := hdtf.symm.trans ((congrArg dom ht).trans hdtg)
  apply function_ext (finiteSequence_domain hf.1).2 (finiteSequence_domain hg.1).2
    (hdf.trans ((congrArg vsucc hnm).trans hdg.symm))
  intro i hi
  by_cases h : i = empty
  · exact h.symm ▸ h0
  · have hin := hdf ▸ hi
    have hiω := omega_transitive _ i (vsucc_mem_omega hn) hin
    obtain ⟨j, _, rfl⟩ := natural_is_successor hiω h
    have hj : j ∈ˢ n := mem_of_succ_mem_succ hn hin
    have hjf : j ∈ˢ dom (finiteOrdinalSequenceTail f) := hdtf.symm ▸ hj
    have hjg : j ∈ˢ dom (finiteOrdinalSequenceTail g) := hdtg.symm ▸ hnm ▸ hj
    rw [← value_finiteOrdinalSequenceTail hjf, ← value_finiteOrdinalSequenceTail hjg, ht]

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p. 34.
**Statement:** Equal graph codes of finite ordinal sequences imply equality of their sequence graphs.
**Proof:** The successor marker distinguishes empty from nonempty sequences. In the successor case canonical pairing recovers the first entry and the tail code, and induction recovers the tail.
**Formalization:** The induction is on the source's internal finite ordinal domain. -/
theorem finiteOrdinalSequenceCode_injective {f g : V} (hf : IsFiniteOrdinalSequence f)
    (hg : IsFiniteOrdinalSequence g)
    (he : finiteOrdinalSequenceCode f = finiteOrdinalSequenceCode g) : f = g := by
  let P (n : V) := ∀ f g, IsFiniteOrdinalSequence f → IsFiniteOrdinalSequence g → dom f = n →
    finiteOrdinalSequenceCode f = finiteOrdinalSequenceCode g → f = g
  have hz : P empty := by
    intro f g hf hg hdf he
    have hg0 : finiteOrdinalSequenceCode g = empty :=
      he.symm.trans (finiteOrdinalSequenceCode_zero hf hdf)
    by_cases hdg : dom g = empty
    · exact (graph_eq_empty_of_dom_empty (finiteSequence_domain hf.1).2 hdf).trans
        (graph_eq_empty_of_dom_empty (finiteSequence_domain hg.1).2 hdg).symm
    · obtain ⟨m, hm, hdm⟩ := natural_is_successor (finiteSequence_domain hg.1).1 hdg
      exact (vsucc_ne_empty _ ((finiteOrdinalSequenceCode_succ hg hm hdm).symm.trans hg0)).elim
  have hs : ∀ n, n ∈ˢ (omega : V) → P n → P (vsucc n) := by
    intro n hn ih f g hf hg hdf he
    have hne : dom g ≠ empty := by
      intro hdg
      exact vsucc_ne_empty _ ((finiteOrdinalSequenceCode_succ hf hn hdf).symm.trans
        (he.trans (finiteOrdinalSequenceCode_zero hg hdg)))
    obtain ⟨m, hm, hdg⟩ := natural_is_successor (finiteSequence_domain hg.1).1 hne
    have htF := finiteOrdinalSequenceTail_ordinal hf hn hdf
    have htG := finiteOrdinalSequenceTail_ordinal hg hm hdg
    rw [finiteOrdinalSequenceCode_succ hf hn hdf, finiteOrdinalSequenceCode_succ hg hm hdg] at he
    have hPairF := isOrdinalPair_kpair (head_ordinal hf hn hdf) (finiteOrdinalSequenceCode_ordinal htF)
    have hPairG := isOrdinalPair_kpair (head_ordinal hg hm hdg) (finiteOrdinalSequenceCode_ordinal htG)
    have hu := congrArg sUnion he
    rw [(canonicalGamma_ordinal hPairF).union_succ, (canonicalGamma_ordinal hPairG).union_succ] at hu
    obtain ⟨hhead, htail⟩ := kpair_inj (canonicalGamma_injective hPairF hPairG hu)
    exact ordinalSequence_eq_of_head_tail hf hg hn hm hdf hdg hhead
      (ih _ _ htF htG (dom_finiteOrdinalSequenceTail hn hdf) htail)
  exact natural_induction P hz hs (finiteSequence_domain hf.1).1 f g hf hg rfl he

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p. 34.
**Statement:** A finite ordinal sequence's graph code belongs to an infinite cardinal exactly when the sequence belongs to its finite-sequence set.
**Proof:** In the successor case pairing detects the bound on the head and on the tail code. Induction on the domain then controls every entry. Conversely the fold may be run at any bound containing all entries.
**Formalization:** The induction, range condition, and fold bounds are internal. -/
theorem finiteOrdinalSequenceCode_mem_iff {k f : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hf : IsFiniteOrdinalSequence f) :
    finiteOrdinalSequenceCode f ∈ˢ k ↔ f ∈ˢ finiteSequences k := by
  constructor
  · let P (n : V) := ∀ f, IsFiniteOrdinalSequence f → dom f = n →
      finiteOrdinalSequenceCode f ∈ˢ k → ran f ⊆ˢ k
    have hz : P empty := by
      intro f hf hdom _ y hy
      obtain ⟨x, hx⟩ := mem_ran.mp hy
      exact (not_mem_empty x (hdom ▸ mem_dom.mpr ⟨y, hx⟩)).elim
    have hs : ∀ n, n ∈ˢ (omega : V) → P n → P (vsucc n) := by
      intro n hn ih f hf hdom hc
      have ht := finiteOrdinalSequenceTail_ordinal hf hn hdom
      have hdt := dom_finiteOrdinalSequenceTail hn hdom
      rw [finiteOrdinalSequenceCode_succ hf hn hdom] at hc
      have hp := isOrdinalPair_kpair (head_ordinal hf hn hdom) (finiteOrdinalSequenceCode_ordinal ht)
      have hγ := hk.ordinal.transitive _ _ hc (self_mem_vsucc _)
      obtain ⟨hhead, htail⟩ := kpair_mem_prod.mp ((gamma_mem_cardinal_iff hk hω hp).mp hγ)
      have htailRange := ih (finiteOrdinalSequenceTail f) ht hdt htail
      intro y hy
      obtain ⟨x, hx⟩ := mem_ran.mp hy
      have hxf : IsFunction f := (finiteSequence_domain hf.1).2
      have hxe := value_eq_of_pair hxf hx
      by_cases hx0 : x = empty
      · subst x
        exact hxe ▸ hhead
      · have hxn : x ∈ˢ vsucc n := hdom ▸ mem_dom.mpr ⟨y, hx⟩
        obtain ⟨i, _, rfl⟩ := natural_is_successor
          (omega_transitive _ x (vsucc_mem_omega hn) hxn) hx0
        have hid : i ∈ˢ dom (finiteOrdinalSequenceTail f) := hdt.symm ▸ mem_of_succ_mem_succ hn hxn
        have hye : value (finiteOrdinalSequenceTail f) i = y :=
          (value_finiteOrdinalSequenceTail hid).trans hxe
        exact htailRange _ (hye ▸ value_mem_ran (graph_isFunction _ _) hid)
    intro hc
    exact ordinalSequence_bounded hf (natural_induction P hz hs (finiteSequence_domain hf.1).1 f hf rfl hc)
  · intro h
    rw [finiteOrdinalSequenceCode_eq_fold hk hω h]
    exact finiteOrdinalSequenceFold_mem hk hω h

end Jech.Chapter03
