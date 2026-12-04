import Jech.Chapter04.ExtendedOrdinalNonnegative

/-!
# Nonnegative series of ordinal rational cuts

Countable additivity compares the measure of a disjoint union with an
infinite sum of nonnegative values. We define that sum as the supremum
of its finite initial sums. No convergence assumption is needed: an
unbounded series has the extended value infinity.

The summands form an actual internal function on omega. A finite sum
of length $n$ adds the values at indices strictly below $n$, so the
length-zero sum is zero and the length-$n+1$ sum adds the value at $n$.
The partial-sum recursion reads earlier values from its internal
history graph.

The partial sums increase, since every added value is nonnegative.
Their internally formed image family therefore has the expected
extended supremum. In particular, any bound on all finite initial sums
bounds the whole series, and every summand lies below the total.

<details class="proof" markdown="1">
<summary>Proof of the elementary series laws</summary>

Induction on finite length proves that each partial sum is a valid
extended value and that extending the length can only increase it.
The universal property of the constructed extended supremum then
proves the characterization by bounds on all partial sums. To bound
an individual summand, include it in the next partial sum and then in
the supremum. A pointwise increase of summands increases each partial
sum by induction, and hence increases the total. Finally, a total of
zero forces each nonnegative summand to lie between zero and zero;
conversely, zero summands give zero partial sums and zero supremum.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def ennOrdinalPartialSumRule (f h : V) : V := by
  classical
  exact if dom h = empty then realOrdinalZero else
    ennOrdinalAdd (value h (sUnion (dom h))) (value f (sUnion (dom h)))

/-- **Source:** Jech, Chapter 4, finite sums prerequisite to countable measure additivity, pp.42,44.
**Definition:** Add the sequence values at the positions of an internal finite ordinal, using zero at a length outside omega.
**Rationale:** Nonnegative series are determined by their finite partial sums.
**Formalization:** Ordinal recursion reads the preceding state from its actual history graph. -/
noncomputable def ennOrdinalPartialSum (f n : V) : V := by
  classical
  exact if n ∈ˢ (omega : V) then ordinalRecursion (ennOrdinalPartialSumRule f) n else realOrdinalZero

/-- **Source:** Jech, Chapter 4, empty finite measure sums, pp.42,44.
**Statement:** A partial sum of length zero is zero.
**Proof:** Evaluate the recursion on the empty history.
**Formalization:** The index is the internal empty ordinal. -/
theorem ennOrdinalPartialSum_zero (f : V) : ennOrdinalPartialSum f empty = realOrdinalZero := by
  classical
  rw [ennOrdinalPartialSum, ite_eq_left empty_mem_omega, ordinalRecursion_equation _ ordinal_empty,
    ennOrdinalPartialSumRule, dom_graph, ite_eq_left rfl]

/-- **Source:** Jech, Chapter 4, finite measure-sum recurrence, pp.42,44.
**Statement:** A successor partial sum adds the value at the previous length.
**Proof:** The last history stage is the predecessor of the successor length.
**Formalization:** All indices and values in the recurrence are internal sets. -/
theorem ennOrdinalPartialSum_succ (f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    ennOrdinalPartialSum f (vsucc n) = ennOrdinalAdd (ennOrdinalPartialSum f n) (value f n) := by
  classical
  have hO := ordinal_natural hn
  rw [ennOrdinalPartialSum, ite_eq_left (vsucc_mem_omega hn), ennOrdinalPartialSum, ite_eq_left hn,
    ordinalRecursion_equation (ennOrdinalPartialSumRule f) hO.succ, ennOrdinalPartialSumRule, dom_graph,
    ite_eq_right (vsucc_ne_empty n), hO.union_succ, value_graph_on _ _ (self_mem_vsucc n)]

/-- **Source:** Jech, Chapter 4, finite nonnegative sum closure,
pp. 42, 44. **Statement:** Every natural-length partial sum of an internal
extended nonnegative sequence is a valid extended value.
**Proof:** Natural induction uses zero membership and addition closure.
**Formalization:** Every summand is justified by the internal function codomain. -/
theorem ennOrdinalPartialSum_mem {f n : V} (hf : IsFunctionFrom f omega ennOrdinalSet)
    (hn : n ∈ˢ (omega : V)) : ennOrdinalPartialSum f n ∈ˢ (ennOrdinalSet : V) := by
  apply natural_induction (fun n => ennOrdinalPartialSum f n ∈ˢ (ennOrdinalSet : V)) _ _ hn
  · rw [ennOrdinalPartialSum_zero]
    exact realOrdinalZero_mem_ennOrdinalSet
  · intro m hm ih
    rw [ennOrdinalPartialSum_succ f hm]
    exact ennOrdinalAdd_mem ih (function_value_mem hf hm)

/-- **Source:** Jech, Chapter 4, the internal sequence of partial sums,
pp. 42, 44. **Statement:** The graph of partial sums is itself an
internal omega-sequence of extended values.
**Proof:** Apply the graph function theorem to partial-sum closure.
**Formalization:** Supplies an actual set-coded partial-sum sequence. -/
theorem ennOrdinalPartialSums_function {f : V} (hf : IsFunctionFrom f omega ennOrdinalSet) :
    IsFunctionFrom (graph omega (ennOrdinalPartialSum f)) omega ennOrdinalSet :=
  graph_isFunctionFrom (fun _ hn => ennOrdinalPartialSum_mem hf hn)

/-- **Source:** Jech, Chapter 4, increasing nonnegative partial sums,
pp. 42, 44. **Statement:** Each partial sum is below its successor.
**Proof:** A nonnegative summand can only enlarge a sum.
**Formalization:** The inequality is lower-cut inclusion. -/
theorem ennOrdinalPartialSum_step {f n : V} (hf : IsFunctionFrom f omega ennOrdinalSet)
    (hn : n ∈ˢ (omega : V)) : ennOrdinalPartialSum f n ⊆ˢ ennOrdinalPartialSum f (vsucc n) := by
  rw [ennOrdinalPartialSum_succ f hn]
  exact subset_ennOrdinalAdd_left (ennOrdinalPartialSum_mem hf hn) (function_value_mem hf hn)

/-- **Source:** Jech, Chapter 4, monotonicity in finite summation length,
pp. 42, 44. **Statement:** Extending a natural summation length cannot
decrease the partial sum.
**Proof:** Natural induction composes the single-step monotonicity bound.
**Formalization:** Both indices and their comparison are internal ordinals. -/
theorem ennOrdinalPartialSum_mono {f m n : V} (hf : IsFunctionFrom f omega ennOrdinalSet)
    (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) (hmn : m ⊆ˢ n) :
    ennOrdinalPartialSum f m ⊆ˢ ennOrdinalPartialSum f n := by
  classical
  have hmain : ∀ n, n ∈ˢ (omega : V) → ∀ m, m ∈ˢ (omega : V) → m ⊆ˢ n →
      ennOrdinalPartialSum f m ⊆ˢ ennOrdinalPartialSum f n := by
    intro n hn
    apply natural_induction (fun n => ∀ m, m ∈ˢ (omega : V) → m ⊆ˢ n →
      ennOrdinalPartialSum f m ⊆ˢ ennOrdinalPartialSum f n) _ _ hn
    · intro m _ hm0
      rw [Subset.antisymm hm0 (empty_subset m)]
      exact Subset.refl _
    · intro k hk ih m hm hmk
      by_cases he : m = vsucc k
      · rw [he]
        exact Subset.refl _
      have hmem := (ordinal_natural hm).mem_of_subset_of_ne
        (ordinal_natural (vsucc_mem_omega hk)) hmk he
      have hmk' : m ⊆ˢ k := by
        rcases mem_vsucc.mp hmem with hlt | heq
        · exact (ordinal_natural hk).subset_of_mem hlt
        · rw [heq]
          exact Subset.refl _
      exact Subset.trans (ih m hm hmk') (ennOrdinalPartialSum_step hf hk)
  exact hmain n hn m hm hmn

/-- **Source:** Jech, Chapter 4, infinite nonnegative sums for measures,
pp. 42, 44. **Definition:** The series total is the extended supremum
of the actual family of all natural-length partial sums.
**Rationale:** Handles convergent and divergent nonnegative series uniformly.
**Formalization:** The index carrier is internal omega and the value family
is its Replacement image. -/
noncomputable def ennOrdinalSum (f : V) : V := ennOrdinalSup (image (ennOrdinalPartialSum f) omega)

/-- **Source:** Jech, Chapter 4, existence of nonnegative series values,
pp. 42, 44. **Statement:** Every internal extended nonnegative sequence
has an extended series total.
**Proof:** Partial sums form a family of valid extended values.
**Formalization:** No finite convergence or summability hypothesis is imposed. -/
theorem ennOrdinalSum_mem {f : V} (hf : IsFunctionFrom f omega ennOrdinalSet) :
    ennOrdinalSum f ∈ˢ (ennOrdinalSet : V) := ennOrdinalSup_image_mem (fun _ hn => ennOrdinalPartialSum_mem hf hn)

/-- **Source:** Jech, Chapter 4, partial sums below the total,
pp. 42, 44. **Statement:** Every partial sum is below the full series.
**Proof:** It is a member of the family defining the supremum.
**Formalization:** The finite length belongs to internal omega. -/
theorem ennOrdinalPartialSum_subset_sum {f n : V} (hn : n ∈ˢ (omega : V)) :
    ennOrdinalPartialSum f n ⊆ˢ ennOrdinalSum f := subset_ennOrdinalSup_image (ennOrdinalPartialSum f) hn

/-- **Source:** Jech, Chapter 4, bounds on infinite measure sums,
pp. 42, 44. **Statement:** A valid extended value bounds the total
exactly when it bounds every finite initial sum.
**Proof:** Apply the indexed-supremum universal property.
**Formalization:** This is the order definition of nonnegative summation. -/
theorem ennOrdinalSum_subset_iff {f b : V} (hb : b ∈ˢ (ennOrdinalSet : V)) :
    ennOrdinalSum f ⊆ˢ b ↔ ∀ n, n ∈ˢ (omega : V) → ennOrdinalPartialSum f n ⊆ˢ b :=
  ennOrdinalSup_image_subset_iff (ennOrdinalPartialSum f) hb

/-- **Source:** Jech, Chapter 4, individual terms below a nonnegative
series, pp. 42, 44. **Statement:** Each summand is below the total.
**Proof:** Include it in the next partial sum and then in the supremum.
**Formalization:** This permits finite-total bounds on all individual costs. -/
theorem ennOrdinalSum_term_subset {f n : V} (hf : IsFunctionFrom f omega ennOrdinalSet)
    (hn : n ∈ˢ (omega : V)) : value f n ⊆ˢ ennOrdinalSum f := by
  have h := subset_ennOrdinalAdd_right (ennOrdinalPartialSum_mem hf hn) (function_value_mem hf hn)
  rw [← ennOrdinalPartialSum_succ f hn] at h
  exact Subset.trans h (ennOrdinalPartialSum_subset_sum (vsucc_mem_omega hn))

/-- **Source:** Jech, Chapter 4, comparison of finite sums,
pp. 42, 44. **Statement:** Pointwise smaller extended summands give
smaller partial sums of every natural length.
**Proof:** Natural induction applies monotonicity of addition.
**Formalization:** The bound is required only at actual natural inputs. -/
theorem ennOrdinalPartialSum_mono_values {f g n : V}
    (hfg : ∀ i, i ∈ˢ (omega : V) → value f i ⊆ˢ value g i)
    (hn : n ∈ˢ (omega : V)) : ennOrdinalPartialSum f n ⊆ˢ ennOrdinalPartialSum g n := by
  apply natural_induction (fun n => ennOrdinalPartialSum f n ⊆ˢ ennOrdinalPartialSum g n) _ _ hn
  · rw [ennOrdinalPartialSum_zero, ennOrdinalPartialSum_zero]
    exact Subset.refl _
  · intro m hm ih
    rw [ennOrdinalPartialSum_succ f hm, ennOrdinalPartialSum_succ g hm]
    exact ennOrdinalAdd_mono ih (hfg m hm)

/-- **Source:** Jech, Chapter 4, comparison of nonnegative series,
pp. 42, 44. **Statement:** Pointwise smaller summands give a smaller total.
**Proof:** Every smaller partial sum is below the corresponding larger
one and hence below the larger total.
**Formalization:** The comparison permits infinite totals. -/
theorem ennOrdinalSum_mono {f g : V} (hg : IsFunctionFrom g omega ennOrdinalSet)
    (hfg : ∀ i, i ∈ˢ (omega : V) → value f i ⊆ˢ value g i) : ennOrdinalSum f ⊆ˢ ennOrdinalSum g := by
  apply (ennOrdinalSum_subset_iff (ennOrdinalSum_mem hg)).mpr
  intro n hn
  exact Subset.trans (ennOrdinalPartialSum_mono_values hfg hn) (ennOrdinalPartialSum_subset_sum hn)

/-- **Source:** Jech, Chapter 4, equality of nonnegative series,
pp. 42, 44. **Statement:** Two valid internal sequences with equal
values at every natural input have equal totals.
**Proof:** Apply series comparison in both directions.
**Formalization:** Values outside the declared domain have no effect. -/
theorem ennOrdinalSum_congr {f g : V} (hf : IsFunctionFrom f omega ennOrdinalSet)
    (hg : IsFunctionFrom g omega ennOrdinalSet)
    (he : ∀ n, n ∈ˢ (omega : V) → value f n = value g n) : ennOrdinalSum f = ennOrdinalSum g := by
  apply Subset.antisymm
  · exact ennOrdinalSum_mono hg (fun n hn => (he n hn) ▸ Subset.refl (value f n))
  · exact ennOrdinalSum_mono hf (fun n hn => (he n hn).symm ▸ Subset.refl (value g n))

/-- **Source:** Jech, Chapter 4, zero nonnegative series,
pp. 42, 44. **Statement:** A nonnegative series has total zero exactly
when every summand is zero.
**Proof:** Each term lies between zero and the total; conversely natural
induction makes all finite sums zero.
**Formalization:** Handles arbitrary internal omega sequences of extended values. -/
theorem ennOrdinalSum_eq_zero_iff {f : V} (hf : IsFunctionFrom f omega ennOrdinalSet) :
    ennOrdinalSum f = realOrdinalZero ↔ ∀ n, n ∈ˢ (omega : V) → value f n = realOrdinalZero := by
  constructor
  · intro he n hn
    have h := ennOrdinalSum_term_subset hf hn
    rw [he] at h
    exact Subset.antisymm h (ennOrdinal_nonnegative (function_value_mem hf hn))
  · intro hzero
    have hp : ∀ n, n ∈ˢ (omega : V) → ennOrdinalPartialSum f n = realOrdinalZero := by
      intro n hn
      apply natural_induction (fun n => ennOrdinalPartialSum f n = realOrdinalZero) (ennOrdinalPartialSum_zero f) _ hn
      intro m hm ih
      rw [ennOrdinalPartialSum_succ f hm, ih, hzero m hm, ennOrdinalAdd_zero realOrdinalZero_mem_ennOrdinalSet]
    apply Subset.antisymm
    · apply (ennOrdinalSum_subset_iff realOrdinalZero_mem_ennOrdinalSet).mpr
      intro n hn
      rw [hp n hn]
      exact Subset.refl _
    · exact ennOrdinal_nonnegative (ennOrdinalSum_mem hf)

/-!
## Adding series and discarding a zero tail

Adding two nonnegative sequences term by term adds their totals,
including infinite totals. At a finite length this is just regrouping
the summands. For the infinite statement, two different finite lengths
can both be enlarged to their larger length. The supremum therefore
captures every mixed pair of finite partial sums.

A series whose values are zero from some natural index onward equals
the partial sum before that index. This connects countable additivity
with finite additivity: a finite family may be regarded as an infinite
sequence padded with empty, zero-measure terms.

<details class="proof" markdown="1">
<summary>Proof of the series addition and finite-tail laws</summary>

For termwise addition, induction gives equality between its finite
partial sum and the sum of the two separate partial sums. This bounds
its total by the sum of the two totals. Conversely, addition preserves
the nonempty suprema of partial sums. It is therefore enough to bound
the sum of an arbitrary partial sum of each sequence. Enlarge both
lengths to their larger length and use the finite identity.

If all terms from a given index onward are zero, induction shows that
every later partial sum equals the one at that index. Earlier partial
sums lie below it by monotonicity. It consequently bounds the entire
series, while belonging to the supremum family itself, proving equality.

</details>
-/

/-- **Source:** Jech, Chapter 4, regrouping finite measure sums,
pp. 42, 44. **Statement:** Four extended summands can be regrouped from
row pairs into column pairs.
**Proof:** Use associativity and commute the two middle summands.
**Formalization:** This is the finite algebraic step in termwise series addition. -/
theorem ennOrdinalAdd_interchange (a b c d : V) :
    ennOrdinalAdd (ennOrdinalAdd a b) (ennOrdinalAdd c d) = ennOrdinalAdd (ennOrdinalAdd a c) (ennOrdinalAdd b d) := by
  rw [ennOrdinalAdd_assoc a b _, ← ennOrdinalAdd_assoc b c d, ennOrdinalAdd_comm b c,
    ennOrdinalAdd_assoc c b d, ← ennOrdinalAdd_assoc a c _]

/-- **Source:** Jech, Chapter 4, termwise sums of internal measure
sequences, pp. 42, 44. **Definition:** The termwise sum is the graph on
omega of the sum of the two evaluated terms.
**Rationale:** Retains an actual internal sequence after addition.
**Formalization:** Uses the proved extended value operation. -/
noncomputable def ennOrdinalSequenceAdd (f g : V) : V :=
  graph omega (fun n => ennOrdinalAdd (value f n) (value g n))

/-- **Source:** Jech, Chapter 4, valid termwise measure sums,
pp. 42, 44. **Statement:** Termwise addition preserves internal omega
sequences of extended nonnegative values.
**Proof:** Every pair of terms has a valid extended sum.
**Formalization:** Proves the exact domain and codomain of the new graph. -/
theorem ennOrdinalSequenceAdd_function {f g : V} (hf : IsFunctionFrom f omega ennOrdinalSet)
    (hg : IsFunctionFrom g omega ennOrdinalSet) :
    IsFunctionFrom (ennOrdinalSequenceAdd f g) omega ennOrdinalSet :=
  graph_isFunctionFrom (fun _ hn => ennOrdinalAdd_mem (function_value_mem hf hn) (function_value_mem hg hn))

/-- **Source:** Jech, Chapter 4, distributivity of finite summation over
termwise addition, pp. 42, 44. **Statement:** A partial sum of the
termwise sum equals the sum of the separate partial sums.
**Proof:** Natural induction uses the four-summand interchange identity.
**Formalization:** Every termwise evaluation is justified on internal omega. -/
theorem ennOrdinalPartialSum_add {f g n : V} (hn : n ∈ˢ (omega : V)) :
    ennOrdinalPartialSum (ennOrdinalSequenceAdd f g) n = ennOrdinalAdd (ennOrdinalPartialSum f n) (ennOrdinalPartialSum g n) := by
  apply natural_induction (fun n =>
    ennOrdinalPartialSum (ennOrdinalSequenceAdd f g) n = ennOrdinalAdd (ennOrdinalPartialSum f n) (ennOrdinalPartialSum g n)) _ _ hn
  · rw [ennOrdinalPartialSum_zero, ennOrdinalPartialSum_zero, ennOrdinalPartialSum_zero,
      ennOrdinalAdd_zero realOrdinalZero_mem_ennOrdinalSet]
  · intro m hm ih
    rw [ennOrdinalPartialSum_succ _ hm, ennOrdinalPartialSum_succ f hm, ennOrdinalPartialSum_succ g hm,
      ih]
    have hvalue : value (ennOrdinalSequenceAdd f g) m = ennOrdinalAdd (value f m) (value g m) :=
      value_graph_on _ _ hm
    rw [hvalue]
    exact ennOrdinalAdd_interchange _ _ _ _

/-- **Source:** Jech, Chapter 4, bounds on a fixed value plus a series,
pp. 42, 44. **Statement:** A value plus a nonnegative series is bounded
exactly when the same value plus every partial sum is bounded.
**Proof:** Addition preserves the nonempty supremum of partial sums.
**Formalization:** The partial-sum family is nonempty because omega contains zero. -/
theorem ennOrdinalAdd_sum_subset_iff {f a b : V} (hf : IsFunctionFrom f omega ennOrdinalSet)
    (ha : a ∈ˢ (ennOrdinalSet : V)) (hb : b ∈ˢ (ennOrdinalSet : V)) :
    ennOrdinalAdd a (ennOrdinalSum f) ⊆ˢ b ↔
      ∀ n, n ∈ˢ (omega : V) → ennOrdinalAdd a (ennOrdinalPartialSum f n) ⊆ˢ b := by
  constructor
  · intro h n hn
    exact Subset.trans (ennOrdinalAdd_mono (Subset.refl a) (ennOrdinalPartialSum_subset_sum hn)) h
  · intro h
    have hfamily : image (ennOrdinalPartialSum f) omega ⊆ˢ (ennOrdinalSet : V) := by
      intro y hy
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
      exact ennOrdinalPartialSum_mem hf hn
    have hne : ∃ y, y ∈ˢ image (ennOrdinalPartialSum f) omega :=
      ⟨ennOrdinalPartialSum f empty, mem_image.mpr ⟨empty, empty_mem_omega, rfl⟩⟩
    rw [ennOrdinalAdd_comm]
    change ennOrdinalAdd (ennOrdinalSup (image (ennOrdinalPartialSum f) omega)) a ⊆ˢ b
    rw [ennOrdinalAdd_sup hfamily hne ha]
    apply (ennOrdinalSup_image_subset_iff _ hb).mpr
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
    rw [ennOrdinalAdd_comm]
    exact h n hn

/-- **Source:** Jech, Chapter 4, addition of nonnegative series,
pp. 42, 44. **Statement:** The total of a termwise sum is the sum of
the two totals.
**Proof:** Finite partial-sum identities give one bound. Preservation of
suprema reduces the reverse bound to two partial lengths, which can
both be enlarged to the larger one.
**Formalization:** The result includes infinite totals without subtraction. -/
theorem ennOrdinalSum_add {f g : V} (hf : IsFunctionFrom f omega ennOrdinalSet)
    (hg : IsFunctionFrom g omega ennOrdinalSet) :
    ennOrdinalSum (ennOrdinalSequenceAdd f g) = ennOrdinalAdd (ennOrdinalSum f) (ennOrdinalSum g) := by
  have hh := ennOrdinalSequenceAdd_function hf hg
  apply Subset.antisymm
  · apply (ennOrdinalSum_subset_iff (ennOrdinalAdd_mem (ennOrdinalSum_mem hf) (ennOrdinalSum_mem hg))).mpr
    intro n hn
    rw [ennOrdinalPartialSum_add hn]
    exact ennOrdinalAdd_mono (ennOrdinalPartialSum_subset_sum hn) (ennOrdinalPartialSum_subset_sum hn)
  · apply (ennOrdinalAdd_sum_subset_iff hg (ennOrdinalSum_mem hf) (ennOrdinalSum_mem hh)).mpr
    intro m hm
    rw [ennOrdinalAdd_comm]
    apply (ennOrdinalAdd_sum_subset_iff hf (ennOrdinalPartialSum_mem hg hm) (ennOrdinalSum_mem hh)).mpr
    intro n hn
    rw [ennOrdinalAdd_comm]
    rcases (ordinal_natural hn).subset_total (ordinal_natural hm) with hnm | hmn
    · have hbound := ennOrdinalAdd_mono (ennOrdinalPartialSum_mono hf hn hm hnm)
        (Subset.refl (ennOrdinalPartialSum g m))
      rw [← ennOrdinalPartialSum_add hm] at hbound
      exact Subset.trans hbound (ennOrdinalPartialSum_subset_sum hm)
    · have hbound := ennOrdinalAdd_mono (Subset.refl (ennOrdinalPartialSum f n))
        (ennOrdinalPartialSum_mono hg hm hn hmn)
      rw [← ennOrdinalPartialSum_add hn] at hbound
      exact Subset.trans hbound (ennOrdinalPartialSum_subset_sum hn)

/-- **Source:** Jech, Chapter 4, finite sums padded by zero terms,
pp. 42, 44. **Statement:** If all terms from index N onward are zero,
every later partial sum equals the length-N partial sum.
**Proof:** Natural induction makes each later successor add zero.
**Formalization:** The tail starts at N itself, matching the strict-below
convention for partial sums. -/
theorem ennOrdinalPartialSum_eq_of_zero_tail {f N n : V} (hf : IsFunctionFrom f omega ennOrdinalSet)
    (hN : N ∈ˢ (omega : V))
    (hzero : ∀ i, i ∈ˢ (omega : V) → N ⊆ˢ i → value f i = realOrdinalZero)
    (hn : n ∈ˢ (omega : V)) (hNn : N ⊆ˢ n) : ennOrdinalPartialSum f n = ennOrdinalPartialSum f N := by
  classical
  have hmain : ∀ n, n ∈ˢ (omega : V) → N ⊆ˢ n → ennOrdinalPartialSum f n = ennOrdinalPartialSum f N := by
    intro n hn
    apply natural_induction (fun n => N ⊆ˢ n → ennOrdinalPartialSum f n = ennOrdinalPartialSum f N) _ _ hn
    · intro hN0
      rw [Subset.antisymm hN0 (empty_subset N)]
    · intro m hm ih hNm
      by_cases he : N = vsucc m
      · rw [he]
      have hmem := (ordinal_natural hN).mem_of_subset_of_ne
        (ordinal_natural (vsucc_mem_omega hm)) hNm he
      have hNm' : N ⊆ˢ m := by
        rcases mem_vsucc.mp hmem with hlt | heq
        · exact (ordinal_natural hm).subset_of_mem hlt
        · rw [heq]
          exact Subset.refl _
      rw [ennOrdinalPartialSum_succ f hm, ih hNm', hzero m hm hNm', ennOrdinalAdd_zero (ennOrdinalPartialSum_mem hf hN)]
  exact hmain n hn hNn

/-- **Source:** Jech, Chapter 4, finite additivity inside countable
additivity, pp. 42, 44. **Statement:** A sequence with zero tail from N
onward has total equal to its length-N partial sum.
**Proof:** All later partial sums equal that value, and all earlier
ones are below it; it also belongs to the supremum family.
**Formalization:** A checked bridge between finite and countable sums. -/
theorem ennOrdinalSum_eq_partial_of_zero_tail {f N : V} (hf : IsFunctionFrom f omega ennOrdinalSet)
    (hN : N ∈ˢ (omega : V))
    (hzero : ∀ i, i ∈ˢ (omega : V) → N ⊆ˢ i → value f i = realOrdinalZero) :
    ennOrdinalSum f = ennOrdinalPartialSum f N := by
  apply Subset.antisymm
  · apply (ennOrdinalSum_subset_iff (ennOrdinalPartialSum_mem hf hN)).mpr
    intro n hn
    rcases (ordinal_natural hn).subset_total (ordinal_natural hN) with hnN | hNn
    · exact ennOrdinalPartialSum_mono hf hn hN hnN
    · rw [ennOrdinalPartialSum_eq_of_zero_tail hf hN hzero hn hNn]
      exact Subset.refl _
  · exact ennOrdinalPartialSum_subset_sum hN

/-!
## Isolating one summand

Deleting a term means replacing that term by zero, keeping the same
internal domain. The original sequence is the termwise sum of this
deleted sequence and a sequence supported at just the deleted index.
Consequently its total is the deleted total plus the deleted value.
This identity remains valid when the total is infinite: it involves
addition and never attempts to subtract infinity.

The identity is useful when enumerations change. A finite list of
distinct selected indices cannot count any target summand twice.
Deleting each selected target term makes this assertion an induction,
and passing to the supremum proves comparison of entire series.

<details class="proof" markdown="1">
<summary>Proof of the one-term decomposition</summary>

The sequence supported at one natural index has partial sum zero
before that index is reached and the specified value afterward. Its
total therefore equals that value. At the distinguished index the
deleted sequence contributes zero; at every other index the supported
sequence contributes zero. Their termwise sum is the original
sequence. Apply the already proved addition theorem for series.

</details>
-/

/-- **Source:** Jech, Chapter 4, reindexing nonnegative measure sums,
pp. 42, 44. **Definition:** Replace the value at a single index by zero.
**Rationale:** Allows a selected term to be isolated without subtraction.
**Formalization:** The result is an actual graph with domain omega. -/
noncomputable def ennOrdinalErase (f j : V) : V := by
  classical
  exact graph omega (fun i => if i = j then realOrdinalZero else value f i)

/-- **Source:** Jech, Chapter 4, one-term measure sums, pp. 42, 44.
**Definition:** The spike at j has value a at j and zero elsewhere.
**Rationale:** Represents the isolated contribution as an internal sequence.
**Formalization:** The graph is defined on all of internal omega. -/
noncomputable def ennOrdinalSpike (j a : V) : V := by
  classical
  exact graph omega (fun i => if i = j then a else realOrdinalZero)

/-- **Source:** Jech, Chapter 4, validity of term deletion, pp. 42, 44.
**Statement:** Replacing one term of an extended nonnegative sequence
by zero preserves its domain and codomain.
**Proof:** Both possible values belong to the extended carrier.
**Formalization:** No restriction on the deleted index is needed. -/
theorem ennOrdinalErase_function {f : V} (hf : IsFunctionFrom f omega ennOrdinalSet) (j : V) :
    IsFunctionFrom (ennOrdinalErase f j) omega ennOrdinalSet := by
  classical
  apply graph_isFunctionFrom
  intro i hi
  by_cases he : i = j
  · simp only [ite_eq_left he]
    exact realOrdinalZero_mem_ennOrdinalSet
  · simp only [ite_eq_right he]
    exact function_value_mem hf hi

/-- **Source:** Jech, Chapter 4, validity of one-term sequences,
pp. 42, 44. **Statement:** A spike with an extended nonnegative value
is an internal sequence of extended nonnegative values.
**Proof:** Every value is either the given value or zero.
**Formalization:** Includes spikes outside omega, which are identically zero. -/
theorem ennOrdinalSpike_function {a : V} (ha : a ∈ˢ (ennOrdinalSet : V)) (j : V) :
    IsFunctionFrom (ennOrdinalSpike j a) omega ennOrdinalSet := by
  classical
  apply graph_isFunctionFrom
  intro i _
  by_cases he : i = j
  · simp only [ite_eq_left he]
    exact ha
  · simp only [ite_eq_right he]
    exact realOrdinalZero_mem_ennOrdinalSet

/-- **Source:** Jech, Chapter 4, finite sums supported at one index,
pp. 42, 44. **Statement:** A spike's partial sum equals its value once
its support is included, and equals zero otherwise.
**Proof:** Natural induction checks whether the next index is the support.
**Formalization:** The support condition uses strict internal membership. -/
theorem ennOrdinalPartialSum_spike {j a n : V} (ha : a ∈ˢ (ennOrdinalSet : V))
    (hn : n ∈ˢ (omega : V)) :
    ennOrdinalPartialSum (ennOrdinalSpike j a) n =
      @ite V (j ∈ˢ n) (Classical.propDecidable _) a realOrdinalZero := by
  classical
  apply natural_induction (fun n =>
    ennOrdinalPartialSum (ennOrdinalSpike j a) n = (if j ∈ˢ n then a else realOrdinalZero)) _ _ hn
  · rw [ennOrdinalPartialSum_zero, ite_eq_right (not_mem_empty j)]
  · intro m hm ih
    rw [ennOrdinalPartialSum_succ _ hm, ih]
    have hv : value (ennOrdinalSpike j a) m = (if m = j then a else realOrdinalZero) :=
      value_graph_on _ _ hm
    rw [hv]
    by_cases hjm : j ∈ˢ m
    · have hmj : m ≠ j := by
        intro he
        exact (ordinal_natural hm).not_mem_self (he.symm ▸ hjm)
      rw [ite_eq_left hjm, ite_eq_right hmj,
        ite_eq_left (mem_vsucc.mpr (Or.inl hjm)), ennOrdinalAdd_zero ha]
    · by_cases hmj : m = j
      · rw [ite_eq_right hjm, ite_eq_left hmj,
          ite_eq_left (mem_vsucc.mpr (Or.inr hmj.symm)), ennOrdinalZero_add ha]
      · have hnot : ¬ j ∈ˢ vsucc m := by
          intro hj
          rcases mem_vsucc.mp hj with hj | he
          · exact hjm hj
          · exact hmj he.symm
        rw [ite_eq_right hjm, ite_eq_right hmj, ite_eq_right hnot, ennOrdinalAdd_zero realOrdinalZero_mem_ennOrdinalSet]

/-- **Source:** Jech, Chapter 4, total of a one-term measure sum,
pp. 42, 44. **Statement:** A spike at a natural index has total equal
to its specified value.
**Proof:** The next partial sum already equals that value and every
partial sum is bounded by it.
**Formalization:** The result also permits an infinite isolated value. -/
theorem ennOrdinalSum_spike {j a : V} (ha : a ∈ˢ (ennOrdinalSet : V))
    (hj : j ∈ˢ (omega : V)) : ennOrdinalSum (ennOrdinalSpike j a) = a := by
  classical
  apply Subset.antisymm
  · apply (ennOrdinalSum_subset_iff ha).mpr
    intro n hn
    rw [ennOrdinalPartialSum_spike ha hn]
    split
    · exact Subset.refl _
    · exact ennOrdinal_nonnegative ha
  · have h := ennOrdinalPartialSum_subset_sum (f := ennOrdinalSpike j a) (vsucc_mem_omega hj)
    rw [ennOrdinalPartialSum_spike ha (vsucc_mem_omega hj), ite_eq_left (mem_vsucc.mpr (Or.inr rfl))] at h
    exact h

/-- **Source:** Jech, Chapter 4, separating a nonnegative summand,
pp. 42, 44. **Statement:** A series is the sum of its total with one
term deleted and the value of that term.
**Proof:** Add the deleted sequence and the one-term spike pointwise,
then apply additivity of series and the spike total.
**Formalization:** Valid for infinite totals without an infinity subtraction. -/
theorem ennOrdinalSum_erase {f j : V} (hf : IsFunctionFrom f omega ennOrdinalSet)
    (hj : j ∈ˢ (omega : V)) :
    ennOrdinalSum f = ennOrdinalAdd (ennOrdinalSum (ennOrdinalErase f j)) (value f j) := by
  classical
  have he := ennOrdinalErase_function hf j
  have hs := ennOrdinalSpike_function (function_value_mem hf hj) j
  have hfg : ennOrdinalSum f = ennOrdinalSum (ennOrdinalSequenceAdd (ennOrdinalErase f j) (ennOrdinalSpike j (value f j))) := by
    apply ennOrdinalSum_congr hf (ennOrdinalSequenceAdd_function he hs)
    intro i hi
    have hv : value (ennOrdinalSequenceAdd (ennOrdinalErase f j) (ennOrdinalSpike j (value f j))) i =
        ennOrdinalAdd (value (ennOrdinalErase f j) i) (value (ennOrdinalSpike j (value f j)) i) :=
      value_graph_on _ _ hi
    rw [hv]
    have hve : value (ennOrdinalErase f j) i = (if i = j then realOrdinalZero else value f i) :=
      value_graph_on _ _ hi
    have hvs : value (ennOrdinalSpike j (value f j)) i = (if i = j then value f j else realOrdinalZero) :=
      value_graph_on _ _ hi
    rw [hve, hvs]
    by_cases hij : i = j
    · rw [ite_eq_left hij, ite_eq_left hij, ennOrdinalZero_add (function_value_mem hf hj), hij]
    · rw [ite_eq_right hij, ite_eq_right hij, ennOrdinalAdd_zero (function_value_mem hf hi)]
  rw [hfg, ennOrdinalSum_add he hs, ennOrdinalSum_spike (function_value_mem hf hj) hj]

end Jech.Chapter04
