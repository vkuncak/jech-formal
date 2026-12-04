import Jech.Chapter02.FiniteSequenceFolds
import Jech.Chapter02.FiniteOrdinalReversal
import Jech.Chapter02.FiniteOrdinalArithmetic
import Jech.Chapter05.FieldGraphs

/-!
# Finite sums of field values

Over a coded field, the partial sums of an indexed term graph form a
recursion graph. Its initial value is the field zero. At each step,
apply the field addition graph to the previous sum and the current
term. Since the history depends only on the terms already read, its
last value is unchanged when the term graph is extended past the
given bound.

The algebra of finite sums follows by induction on the bound. Sums
commute with adding corresponding terms and with multiplication by a
fixed field element.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def sumUpdate (F terms key : V) : V :=
  FieldGraph.add F (pairSecond key) (value terms (pairFirst key))

/-- **Source:** Jech, Chapter 5, finite sums for the algebraic-closure application, p. 50.
**Definition:** The finite sum step adds the indexed term to the partial sum.
**Rationale:** The first coordinate names the next term in the graph.
**Formalization:** The step graph is separated from a product of given sets. -/
noncomputable def fieldGraphSumStep (F terms n : V) : V :=
  boundedGraph (prod n (FieldGraph.carrier F)) (FieldGraph.carrier F) (sumUpdate F terms)

/-- **Source:** Jech, Chapter 5, finite sums for the algebraic-closure application, p. 50.
**Statement:** The summation step graph is total on index-state pairs
if the terms are in the field at the given indices.
**Proof:** Field addition preserves the carrier.
**Formalization:** The term graph can have a larger domain. -/
theorem fieldGraphSumStep_isFunctionFrom {F terms n : V}
    (hF : IsFieldGraph F) (ht : ∀ i, i ∈ˢ n → value terms i ∈ˢ FieldGraph.carrier F) :
    IsFunctionFrom (fieldGraphSumStep F terms n) (prod n (FieldGraph.carrier F))
      (FieldGraph.carrier F) := by
  apply boundedGraph_isFunctionFrom
  intro key hkey
  obtain ⟨i, hi, x, hx, rfl⟩ := mem_prod.mp hkey
  simpa only [sumUpdate, pairFirst_kpair, pairSecond_kpair] using hF.add_closed hx (ht i hi)

/-- **Source:** Jech, Chapter 5, finite sums for the algebraic-closure application, p. 50.
**Statement:** The step evaluates to the partial sum plus the current term.
**Proof:** The assigned pair belongs to the bounded graph.
**Formalization:** The index and partial sum are in the specified domain. -/
theorem value_fieldGraphSumStep {F terms n i x : V}
    (hF : IsFieldGraph F) (hi : i ∈ˢ n) (hx : x ∈ˢ FieldGraph.carrier F)
    (ht : value terms i ∈ˢ FieldGraph.carrier F) :
    value (fieldGraphSumStep F terms n) (kpair i x) = FieldGraph.add F x (value terms i) := by
  have hc : sumUpdate F terms (kpair i x) ∈ˢ FieldGraph.carrier F := by
    simpa only [sumUpdate, pairFirst_kpair, pairSecond_kpair] using hF.add_closed hx ht
  unfold fieldGraphSumStep
  rw [value_boundedGraph (kpair_mem_prod.mpr ⟨hi, hx⟩) hc,
    sumUpdate, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 5, finite sums for the algebraic-closure application, p. 50.
**Definition:** Sum the terms below an internal finite ordinal.
**Rationale:** Start at the field zero and apply the sum step at each index.
**Formalization:** The result is the final value of an internal recursion graph. -/
noncomputable def fieldGraphFiniteSum (F terms n : V) : V :=
  finiteFold (FieldGraph.carrier F) (fieldGraphSumStep F terms n) (FieldGraph.zero F) n

/-- **Source:** Jech, Chapter 5, finite sums for the algebraic-closure application, p. 50.
**Statement:** A finite sum of field values is in the field.
**Proof:** Use range preservation for the recursion graph.
**Formalization:** Field membership of the summands is needed only on the index set. -/
theorem fieldGraphFiniteSum_mem {F terms n : V} (hF : IsFieldGraph F)
    (hn : n ∈ˢ (omega : V)) (ht : ∀ i, i ∈ˢ n → value terms i ∈ˢ FieldGraph.carrier F) :
    fieldGraphFiniteSum F terms n ∈ˢ FieldGraph.carrier F :=
  finiteFold_mem hn hF.zero_mem (fieldGraphSumStep_isFunctionFrom hF ht)

/-- **Source:** Jech, Chapter 5, finite sums for the algebraic-closure application, p. 50.
**Statement:** The empty sum is zero.
**Proof:** The recursion has no updates.
**Formalization:** No term is read from the graph. -/
theorem fieldGraphFiniteSum_zero {F : V} (hF : IsFieldGraph F) (terms : V) :
    fieldGraphFiniteSum F terms empty = FieldGraph.zero F :=
  finiteFold_zero hF.zero_mem
    (fieldGraphSumStep_isFunctionFrom hF (fun i hi => (not_mem_empty i hi).elim))

/-- **Source:** Jech, Chapter 5, finite sums for the algebraic-closure application, p. 50.
**Statement:** The sum through index $n$ equals the sum below $n$ plus
the term at $n$.
**Proof:** The step rules agree on the original domain, so use the
successor equation for compatible folds.
**Formalization:** The same term graph supplies both sums. -/
theorem fieldGraphFiniteSum_succ {F terms n : V} (hF : IsFieldGraph F)
    (hn : n ∈ˢ (omega : V))
    (ht : ∀ i, i ∈ˢ vsucc n → value terms i ∈ˢ FieldGraph.carrier F) :
    fieldGraphFiniteSum F terms (vsucc n) =
      FieldGraph.add F (fieldGraphFiniteSum F terms n) (value terms n) := by
  have ht' : ∀ i, i ∈ˢ n → value terms i ∈ˢ FieldGraph.carrier F :=
    fun i hi => ht i (mem_vsucc.mpr (Or.inl hi))
  unfold fieldGraphFiniteSum
  rw [finiteFold_succ hn hF.zero_mem (fieldGraphSumStep_isFunctionFrom hF ht')
    (fieldGraphSumStep_isFunctionFrom hF ht)]
  · exact value_fieldGraphSumStep hF (self_mem_vsucc n)
      (finiteFold_mem hn hF.zero_mem (fieldGraphSumStep_isFunctionFrom hF ht'))
      (ht n (self_mem_vsucc n))
  · intro i hi x hx
    rw [value_fieldGraphSumStep hF hi hx (ht' i hi),
      value_fieldGraphSumStep hF (mem_vsucc.mpr (Or.inl hi)) hx (ht' i hi)]

/-- **Source:** Jech, Chapter 5, finite sums for the algebraic-closure application, p. 50.
**Statement:** Term graphs which agree below the bound have equal sums.
**Proof:** Their update graphs agree at every stage.
**Formalization:** Neither graph is used beyond the bound. -/
theorem fieldGraphFiniteSum_congr {F p q n : V} (hF : IsFieldGraph F)
    (hn : n ∈ˢ (omega : V)) (hp : ∀ i, i ∈ˢ n → value p i ∈ˢ FieldGraph.carrier F)
    (he : ∀ i, i ∈ˢ n → value p i = value q i) :
    fieldGraphFiniteSum F p n = fieldGraphFiniteSum F q n := by
  have hq : ∀ i, i ∈ˢ n → value q i ∈ˢ FieldGraph.carrier F :=
    fun i hi => he i hi ▸ hp i hi
  apply value_finiteRecursionGraph_congr_prefix hn hn hF.zero_mem
    (fieldGraphSumStep_isFunctionFrom hF hp) (fieldGraphSumStep_isFunctionFrom hF hq)
    (Subset.refl n) _ (self_mem_vsucc n)
  intro i hi x hx
  rw [value_fieldGraphSumStep hF hi hx (hp i hi),
    value_fieldGraphSumStep hF hi hx (hq i hi), he i hi]

/-- **Source:** Jech, Chapter 5, finite sums for the algebraic-closure application, p. 50.
**Statement:** A finite sum of zero terms is zero.
**Proof:** Each stage fixes the initial value zero.
**Formalization:** All term equalities refer to indices below the internal bound. -/
theorem fieldGraphFiniteSum_zero_of_values {F terms n : V} (hF : IsFieldGraph F)
    (hn : n ∈ˢ (omega : V)) (ht : ∀ i, i ∈ˢ n → value terms i = FieldGraph.zero F) :
    fieldGraphFiniteSum F terms n = FieldGraph.zero F := by
  have hc : ∀ i, i ∈ˢ n → value terms i ∈ˢ FieldGraph.carrier F :=
    fun i hi => (ht i hi).symm ▸ hF.zero_mem
  apply finiteFold_eq_base_of_step_preserves_base hn hF.zero_mem
    (fieldGraphSumStep_isFunctionFrom hF hc)
  intro i hi
  rw [value_fieldGraphSumStep hF hi hF.zero_mem (hc i hi), ht i hi, hF.add_zero hF.zero_mem]

/-- **Source:** Jech, Chapter 5, finite sums for the algebraic-closure application, p. 50.
**Statement:** A finite sum whose terms vanish off one index equals its
term at that index.
**Proof:** Grow the bound until the designated index is reached, then
observe that the remaining zero terms do not change the sum.
**Formalization:** The designated index is a member of the internal bound. -/
theorem fieldGraphFiniteSum_eq_single {F terms n i : V} (hF : IsFieldGraph F)
    (hn : n ∈ˢ (omega : V)) (hi : i ∈ˢ n)
    (ht : ∀ j, j ∈ˢ n → value terms j ∈ˢ FieldGraph.carrier F)
    (hzero : ∀ j, j ∈ˢ n → j ≠ i → value terms j = FieldGraph.zero F) :
    fieldGraphFiniteSum F terms n = value terms i := by
  revert hi ht hzero
  refine natural_induction (fun n => i ∈ˢ n →
    (∀ j, j ∈ˢ n → value terms j ∈ˢ FieldGraph.carrier F) →
    (∀ j, j ∈ˢ n → j ≠ i → value terms j = FieldGraph.zero F) →
    fieldGraphFiniteSum F terms n = value terms i) ?_ ?_ hn
  · intro hi _ _
    exact (not_mem_empty i hi).elim
  · intro m hm ih hi ht hz
    have hsub : m ⊆ˢ vsucc m := fun _ hi => mem_vsucc.mpr (Or.inl hi)
    rw [fieldGraphFiniteSum_succ hF hm ht]
    rcases mem_vsucc.mp hi with h | rfl
    · have hne : m ≠ i := fun he => not_mem_self m (he.symm ▸ h)
      rw [ih h (fun j hj => ht j (hsub j hj)) (fun j hj => hz j (hsub j hj)),
        hz m (self_mem_vsucc m) hne, hF.add_zero (ht _ hi)]
    · rw [fieldGraphFiniteSum_zero_of_values hF hm, hF.zero_add (ht _ hi)]
      intro j hj
      exact hz j (hsub j hj) (fun he => not_mem_self j (he.symm ▸ hj))

/-- **Source:** Jech, Chapter 5, finite sums for the algebraic-closure application, p. 50.
**Statement:** The sum of a nonempty term graph is its initial term plus
the sum of the shifted tail.
**Proof:** Grow the two sums together by induction and associate the
new term with the tail.
**Formalization:** Shifting is expressed by the values of two set graphs
at an index and its successor. -/
theorem fieldGraphFiniteSum_head {F terms tail n : V} (hF : IsFieldGraph F)
    (hn : n ∈ˢ (omega : V))
    (ht : ∀ i, i ∈ˢ vsucc n → value terms i ∈ˢ FieldGraph.carrier F)
    (hagree : ∀ i, i ∈ˢ n → value tail i = value terms (vsucc i)) :
    fieldGraphFiniteSum F terms (vsucc n) =
      FieldGraph.add F (value terms empty) (fieldGraphFiniteSum F tail n) := by
  revert ht hagree
  refine natural_induction (fun n =>
    (∀ i, i ∈ˢ vsucc n → value terms i ∈ˢ FieldGraph.carrier F) →
    (∀ i, i ∈ˢ n → value tail i = value terms (vsucc i)) →
    fieldGraphFiniteSum F terms (vsucc n) =
      FieldGraph.add F (value terms empty) (fieldGraphFiniteSum F tail n)) ?_ ?_ hn
  · intro ht _
    have h := ht empty (self_mem_vsucc empty)
    rw [fieldGraphFiniteSum_succ hF empty_mem_omega ht]
    simp only [fieldGraphFiniteSum_zero hF, hF.zero_add h, hF.add_zero h]
  · intro m hm ih ht ha
    have ho := (ordinal_natural hm).succ
    have hshort : vsucc m ⊆ˢ vsucc (vsucc m) := fun _ h => mem_vsucc.mpr (Or.inl h)
    have ht' : ∀ i, i ∈ˢ vsucc m → value terms i ∈ˢ FieldGraph.carrier F :=
      fun i hi => ht i (hshort _ hi)
    have htail : ∀ i, i ∈ˢ vsucc m → value tail i ∈ˢ FieldGraph.carrier F := by
      intro i hi
      rw [ha i hi]
      have hle := ho.succ_subset_iff.mpr hi
      rcases (((ho.mem hi).succ.subset_iff ho).mp hle) with hh | hh
      · exact ht _ (mem_vsucc.mpr (Or.inr hh))
      · exact ht _ (mem_vsucc.mpr (Or.inl hh))
    have htail' : ∀ i, i ∈ˢ m → value tail i ∈ˢ FieldGraph.carrier F :=
      fun i hi => htail i (mem_vsucc.mpr (Or.inl hi))
    have hfirst : empty ∈ˢ vsucc m := by
      rcases ordinal_empty.trichotomy (ordinal_natural hm) with h | h | h
      · exact mem_vsucc.mpr (Or.inl h)
      · exact mem_vsucc.mpr (Or.inr h)
      · exact (not_mem_empty _ h).elim
    rw [fieldGraphFiniteSum_succ hF (vsucc_mem_omega hm) ht,
      fieldGraphFiniteSum_succ hF hm htail,
      ih ht' (fun i hi => ha i (mem_vsucc.mpr (Or.inl hi))), ha m (self_mem_vsucc m)]
    exact hF.add_assoc (ht' _ hfirst) (fieldGraphFiniteSum_mem hF hm htail')
      (ht _ (self_mem_vsucc (vsucc m)))

private theorem add_pair_shuffle {F a b c d : V} (hF : IsFieldGraph F)
    (ha : a ∈ˢ FieldGraph.carrier F) (hb : b ∈ˢ FieldGraph.carrier F)
    (hc : c ∈ˢ FieldGraph.carrier F) (hd : d ∈ˢ FieldGraph.carrier F) :
    FieldGraph.add F (FieldGraph.add F a b) (FieldGraph.add F c d) =
      FieldGraph.add F (FieldGraph.add F a c) (FieldGraph.add F b d) := by
  rw [hF.add_assoc ha hb (hF.add_closed hc hd), hF.add_assoc ha hc (hF.add_closed hb hd)]
  apply congrArg (FieldGraph.add F a)
  rw [← hF.add_assoc hb hc hd, hF.add_comm hb hc, hF.add_assoc hc hb hd]

/-- **Source:** Jech, Chapter 5, finite sums for the algebraic-closure application, p. 50.
**Statement:** Summation commutes with addition of corresponding terms.
**Proof:** At a successor, regroup the two partial sums and two new terms
using associativity and commutativity.
**Formalization:** All three term families are given by set graphs. -/
theorem fieldGraphFiniteSum_add {F p q r n : V} (hF : IsFieldGraph F)
    (hn : n ∈ˢ (omega : V))
    (hp : ∀ i, i ∈ˢ n → value p i ∈ˢ FieldGraph.carrier F)
    (hq : ∀ i, i ∈ˢ n → value q i ∈ˢ FieldGraph.carrier F)
    (hr : ∀ i, i ∈ˢ n → value r i = FieldGraph.add F (value p i) (value q i)) :
    fieldGraphFiniteSum F r n = FieldGraph.add F (fieldGraphFiniteSum F p n) (fieldGraphFiniteSum F q n) := by
  revert hp hq hr
  refine natural_induction (fun n =>
    (∀ i, i ∈ˢ n → value p i ∈ˢ FieldGraph.carrier F) →
    (∀ i, i ∈ˢ n → value q i ∈ˢ FieldGraph.carrier F) →
    (∀ i, i ∈ˢ n → value r i = FieldGraph.add F (value p i) (value q i)) →
    fieldGraphFiniteSum F r n =
      FieldGraph.add F (fieldGraphFiniteSum F p n) (fieldGraphFiniteSum F q n)) ?_ ?_ hn
  · intro _ _ _
    simp only [fieldGraphFiniteSum_zero hF, hF.add_zero hF.zero_mem]
  · intro m hm ih hp hq hr
    have hr' : ∀ i, i ∈ˢ vsucc m → value r i ∈ˢ FieldGraph.carrier F :=
      fun i hi => (hr i hi).symm ▸ hF.add_closed (hp i hi) (hq i hi)
    have hp' : ∀ i, i ∈ˢ m → value p i ∈ˢ FieldGraph.carrier F :=
      fun i hi => hp i (mem_vsucc.mpr (Or.inl hi))
    have hq' : ∀ i, i ∈ˢ m → value q i ∈ˢ FieldGraph.carrier F :=
      fun i hi => hq i (mem_vsucc.mpr (Or.inl hi))
    rw [fieldGraphFiniteSum_succ hF hm hr', fieldGraphFiniteSum_succ hF hm hp,
      fieldGraphFiniteSum_succ hF hm hq, hr m (self_mem_vsucc m),
      ih hp' hq' (fun i hi => hr i (mem_vsucc.mpr (Or.inl hi)))]
    exact add_pair_shuffle hF (fieldGraphFiniteSum_mem hF hm hp') (fieldGraphFiniteSum_mem hF hm hq')
      (hp m (self_mem_vsucc m)) (hq m (self_mem_vsucc m))

/-- **Source:** Jech, Chapter 5, finite sums for the algebraic-closure application, p. 50.
**Statement:** Multiplication of every term by a fixed field element
multiplies the whole sum by that element.
**Proof:** Induct on the bound and apply distributivity at each step.
**Formalization:** The product terms are supplied by a set graph. -/
theorem fieldGraphFiniteSum_mul_left {F p r n a : V} (hF : IsFieldGraph F)
    (hn : n ∈ˢ (omega : V)) (ha : a ∈ˢ FieldGraph.carrier F)
    (hp : ∀ i, i ∈ˢ n → value p i ∈ˢ FieldGraph.carrier F)
    (hr : ∀ i, i ∈ˢ n → value r i = FieldGraph.mul F a (value p i)) :
    fieldGraphFiniteSum F r n = FieldGraph.mul F a (fieldGraphFiniteSum F p n) := by
  revert hp hr
  refine natural_induction (fun n =>
    (∀ i, i ∈ˢ n → value p i ∈ˢ FieldGraph.carrier F) →
    (∀ i, i ∈ˢ n → value r i = FieldGraph.mul F a (value p i)) →
    fieldGraphFiniteSum F r n = FieldGraph.mul F a (fieldGraphFiniteSum F p n)) ?_ ?_ hn
  · intro _ _
    simp only [fieldGraphFiniteSum_zero hF, hF.mul_zero ha]
  · intro m hm ih hp hr
    have hr' : ∀ i, i ∈ˢ vsucc m → value r i ∈ˢ FieldGraph.carrier F :=
      fun i hi => (hr i hi).symm ▸ hF.mul_closed ha (hp i hi)
    have hp' : ∀ i, i ∈ˢ m → value p i ∈ˢ FieldGraph.carrier F :=
      fun i hi => hp i (mem_vsucc.mpr (Or.inl hi))
    rw [fieldGraphFiniteSum_succ hF hm hr', fieldGraphFiniteSum_succ hF hm hp,
      hr m (self_mem_vsucc m), ih hp' (fun i hi => hr i (mem_vsucc.mpr (Or.inl hi)))]
    exact (hF.mul_add ha (fieldGraphFiniteSum_mem hF hm hp') (hp m (self_mem_vsucc m))).symm

private theorem empty_mem_successor_of_natural {n : V} (hn : n ∈ˢ (omega : V)) :
    empty ∈ˢ vsucc n := by
  rcases ordinal_empty.trichotomy (ordinal_natural hn) with h | h | h
  · exact mem_vsucc.mpr (Or.inl h)
  · exact mem_vsucc.mpr (Or.inr h)
  · exact (not_mem_empty _ h).elim

private theorem successor_mem_successor_of_mem {i n : V} (hn : n ∈ˢ (omega : V))
    (hi : i ∈ˢ n) : vsucc i ∈ˢ vsucc n := by
  have ho := ordinal_natural hn
  have hle := ho.succ_subset_iff.mpr hi
  rcases (((ho.mem hi).succ.subset_iff ho).mp hle) with h | h
  · exact mem_vsucc.mpr (Or.inr h)
  · exact mem_vsucc.mpr (Or.inl h)

private theorem reversal_succ_zero {n : V} (hn : n ∈ˢ (omega : V)) :
    value (finiteOrdinalReversal (vsucc n)) empty = n := by
  apply value_eq_of_pair (finiteOrdinalReversal_isFunctionFrom (vsucc_mem_omega hn)).1
  exact kpair_mem_finiteOrdinalReversal.mpr ⟨empty_mem_successor_of_natural hn, self_mem_vsucc n,
    (ordinalAdd_zero_left (ordinal_natural hn)).trans (ordinal_natural hn).union_succ.symm⟩

private theorem reversal_succ_succ {n i : V} (hn : n ∈ˢ (omega : V)) (hi : i ∈ˢ n) :
    value (finiteOrdinalReversal (vsucc n)) (vsucc i) = value (finiteOrdinalReversal n) i := by
  have hrev := finiteOrdinalReversal_value hn hi
  have hk := omega_transitive n _ hn hrev.1
  apply value_eq_of_pair (finiteOrdinalReversal_isFunctionFrom (vsucc_mem_omega hn)).1
  refine kpair_mem_finiteOrdinalReversal.mpr
    ⟨successor_mem_successor_of_mem hn hi, mem_vsucc.mpr (Or.inl hrev.1), ?_⟩
  rw [ordinalAdd_succ_left_finite i hk, hrev.2, (ordinal_natural hn).union_succ]
  obtain ⟨m, hm, hnm⟩ := natural_is_successor hn (ne_empty_of_mem hi)
  simp only [hnm, (ordinal_natural hm).union_succ]

/-- **Source:** Jech, Chapter 5, finite sums for the algebraic-closure application, p. 50.
**Statement:** Reading a term graph in reverse order preserves its finite sum.
**Proof:** Separate the first reversed term, which is the original last
term. Apply induction to the reversed tail and commute the last term
with the shorter sum.
**Formalization:** The index transformation and the shifted tail are
set graphs on finite ordinals. -/
theorem fieldGraphFiniteSum_reverse {F p q n : V} (hF : IsFieldGraph F)
    (hn : n ∈ˢ (omega : V))
    (hp : ∀ i, i ∈ˢ n → value p i ∈ˢ FieldGraph.carrier F)
    (hq : ∀ i, i ∈ˢ n → value q i = value p (value (finiteOrdinalReversal n) i)) :
    fieldGraphFiniteSum F q n = fieldGraphFiniteSum F p n := by
  revert q hp hq
  refine natural_induction (fun n => ∀ {q : V},
    (∀ i, i ∈ˢ n → value p i ∈ˢ FieldGraph.carrier F) →
    (∀ i, i ∈ˢ n → value q i = value p (value (finiteOrdinalReversal n) i)) →
    fieldGraphFiniteSum F q n = fieldGraphFiniteSum F p n) ?_ ?_ hn
  · intro q _ _
    rw [fieldGraphFiniteSum_zero hF q, fieldGraphFiniteSum_zero hF p]
  · intro m hm ih q hp hq
    have hqc : ∀ i, i ∈ˢ vsucc m → value q i ∈ˢ FieldGraph.carrier F := by
      intro i hi
      rw [hq i hi]
      exact hp _ (finiteOrdinalReversal_value (vsucc_mem_omega hm) hi).1
    let tail := boundedGraph m (FieldGraph.carrier F) (fun i => value q (vsucc i))
    have ht (i : V) (hi : i ∈ˢ m) : value tail i = value q (vsucc i) :=
      value_boundedGraph hi (hqc _ (successor_mem_successor_of_mem hm hi))
    have hp' : ∀ i, i ∈ˢ m → value p i ∈ˢ FieldGraph.carrier F :=
      fun i hi => hp i (mem_vsucc.mpr (Or.inl hi))
    have htail (i : V) (hi : i ∈ˢ m) :
        value tail i = value p (value (finiteOrdinalReversal m) i) := by
      rw [ht i hi, hq _ (successor_mem_successor_of_mem hm hi), reversal_succ_succ hm hi]
    rw [fieldGraphFiniteSum_head hF hm hqc ht, hq _ (empty_mem_successor_of_natural hm),
      reversal_succ_zero hm, ih (q := tail) hp' htail, fieldGraphFiniteSum_succ hF hm hp]
    exact hF.add_comm (hp _ (self_mem_vsucc m)) (fieldGraphFiniteSum_mem hF hm hp')

end Jech.Chapter05
