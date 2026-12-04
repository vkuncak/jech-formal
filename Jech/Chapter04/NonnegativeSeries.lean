import Jech.Chapter04.ExtendedNonnegative

/-!
# Internal nonnegative series

Countable additivity compares the measure of a disjoint union with an
infinite sum of nonnegative values. We define that sum as the supremum
of its finite initial sums. No convergence assumption is needed: an
unbounded series has the extended value infinity.

The summands form an actual internal function on omega. A finite sum
of length $n$ adds the values at indices strictly below $n$, so the
length-zero sum is zero and the length-$n+1$ sum adds the value at $n$.
The ordinal recursion reads the previous partial sum from the actual
history graph and adds the value of the next index in omega.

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

private noncomputable def ennPartialSumRule (f h : V) : V := by
  classical
  exact if dom h = empty then realZero else
    ennAdd (value h (sUnion (dom h))) (value f (sUnion (dom h)))

/-- **Source:** Jech, Chapter 4, finite sums prerequisite to countable measure additivity, pp.42,44.
**Definition:** Add the sequence values at the positions of an internal finite ordinal, using zero at a length outside omega.
**Rationale:** Nonnegative series are determined by their finite partial sums.
**Formalization:** Ordinal recursion reads the preceding state from its actual history graph. -/
noncomputable def ennPartialSum (f n : V) : V := by
  classical
  exact if n ∈ˢ (omega : V) then ordinalRecursion (ennPartialSumRule f) n else realZero

/-- **Source:** Jech, Chapter 4, empty finite measure sums, pp.42,44.
**Statement:** A partial sum of length zero is zero.
**Proof:** Evaluate the recursion on the empty history.
**Formalization:** The index is the internal empty ordinal. -/
theorem ennPartialSum_zero (f : V) : ennPartialSum f empty = realZero := by
  classical
  rw [ennPartialSum, ite_eq_left empty_mem_omega, ordinalRecursion_equation _ ordinal_empty,
    ennPartialSumRule, dom_graph, ite_eq_left rfl]

/-- **Source:** Jech, Chapter 4, finite measure-sum recurrence, pp.42,44.
**Statement:** A successor partial sum adds the value at the previous length.
**Proof:** The last history stage is the predecessor of the successor length.
**Formalization:** All indices and values in the recurrence are internal sets. -/
theorem ennPartialSum_succ (f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    ennPartialSum f (vsucc n) = ennAdd (ennPartialSum f n) (value f n) := by
  classical
  have hO := ordinal_natural hn
  rw [ennPartialSum, ite_eq_left (vsucc_mem_omega hn), ennPartialSum, ite_eq_left hn,
    ordinalRecursion_equation (ennPartialSumRule f) hO.succ, ennPartialSumRule, dom_graph,
    ite_eq_right (vsucc_ne_empty n), hO.union_succ, value_graph_on _ _ (self_mem_vsucc n)]

/-- **Source:** Jech, Chapter 4, finite nonnegative sum closure,
pp. 42, 44. **Statement:** Every natural-length partial sum of an internal
extended nonnegative sequence is a valid extended value.
**Proof:** Natural induction uses zero membership and addition closure.
**Formalization:** Every summand is justified by the internal function codomain. -/
theorem ennPartialSum_mem {f n : V} (hf : IsFunctionFrom f omega ennrealSet)
    (hn : n ∈ˢ (omega : V)) : ennPartialSum f n ∈ˢ (ennrealSet : V) := by
  apply natural_induction (fun n => ennPartialSum f n ∈ˢ (ennrealSet : V)) _ _ hn
  · rw [ennPartialSum_zero]
    exact realZero_mem_ennrealSet
  · intro m hm ih
    rw [ennPartialSum_succ f hm]
    exact ennAdd_mem ih (function_value_mem hf hm)

/-- **Source:** Jech, Chapter 4, the internal sequence of partial sums,
pp. 42, 44. **Statement:** The graph of partial sums is itself an
internal omega-sequence of extended values.
**Proof:** Apply the graph function theorem to partial-sum closure.
**Formalization:** Supplies an actual set-coded partial-sum sequence. -/
theorem ennPartialSums_function {f : V} (hf : IsFunctionFrom f omega ennrealSet) :
    IsFunctionFrom (graph omega (ennPartialSum f)) omega ennrealSet :=
  graph_isFunctionFrom (fun _ hn => ennPartialSum_mem hf hn)

/-- **Source:** Jech, Chapter 4, increasing nonnegative partial sums,
pp. 42, 44. **Statement:** Each partial sum is below its successor.
**Proof:** A nonnegative summand can only enlarge a sum.
**Formalization:** The inequality is lower-cut inclusion. -/
theorem ennPartialSum_step {f n : V} (hf : IsFunctionFrom f omega ennrealSet)
    (hn : n ∈ˢ (omega : V)) : ennPartialSum f n ⊆ˢ ennPartialSum f (vsucc n) := by
  rw [ennPartialSum_succ f hn]
  exact subset_ennAdd_left (ennPartialSum_mem hf hn) (function_value_mem hf hn)

/-- **Source:** Jech, Chapter 4, monotonicity in finite summation length,
pp. 42, 44. **Statement:** Extending a natural summation length cannot
decrease the partial sum.
**Proof:** Natural induction composes the single-step monotonicity bound.
**Formalization:** Both indices and their comparison are internal ordinals. -/
theorem ennPartialSum_mono {f m n : V} (hf : IsFunctionFrom f omega ennrealSet)
    (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) (hmn : m ⊆ˢ n) :
    ennPartialSum f m ⊆ˢ ennPartialSum f n := by
  classical
  have hmain : ∀ n, n ∈ˢ (omega : V) → ∀ m, m ∈ˢ (omega : V) → m ⊆ˢ n →
      ennPartialSum f m ⊆ˢ ennPartialSum f n := by
    intro n hn
    apply natural_induction (fun n => ∀ m, m ∈ˢ (omega : V) → m ⊆ˢ n →
      ennPartialSum f m ⊆ˢ ennPartialSum f n) _ _ hn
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
      exact Subset.trans (ih m hm hmk') (ennPartialSum_step hf hk)
  exact hmain n hn m hm hmn

/-- **Source:** Jech, Chapter 4, infinite nonnegative sums for measures,
pp. 42, 44. **Definition:** The series total is the extended supremum
of the actual family of all natural-length partial sums.
**Rationale:** Handles convergent and divergent nonnegative series uniformly.
**Formalization:** The index carrier is internal omega and the value family
is its Replacement image. -/
noncomputable def ennSum (f : V) : V := ennSup (image (ennPartialSum f) omega)

/-- **Source:** Jech, Chapter 4, existence of nonnegative series values,
pp. 42, 44. **Statement:** Every internal extended nonnegative sequence
has an extended series total.
**Proof:** Partial sums form a family of valid extended values.
**Formalization:** No finite convergence or summability hypothesis is imposed. -/
theorem ennSum_mem {f : V} (hf : IsFunctionFrom f omega ennrealSet) :
    ennSum f ∈ˢ (ennrealSet : V) := ennSup_image_mem (fun _ hn => ennPartialSum_mem hf hn)

/-- **Source:** Jech, Chapter 4, partial sums below the total,
pp. 42, 44. **Statement:** Every partial sum is below the full series.
**Proof:** It is a member of the family defining the supremum.
**Formalization:** The finite length belongs to internal omega. -/
theorem ennPartialSum_subset_sum {f n : V} (hn : n ∈ˢ (omega : V)) :
    ennPartialSum f n ⊆ˢ ennSum f := subset_ennSup_image (ennPartialSum f) hn

/-- **Source:** Jech, Chapter 4, bounds on infinite measure sums,
pp. 42, 44. **Statement:** A valid extended value bounds the total
exactly when it bounds every finite initial sum.
**Proof:** Apply the indexed-supremum universal property.
**Formalization:** This is the order definition of nonnegative summation. -/
theorem ennSum_subset_iff {f b : V} (hb : b ∈ˢ (ennrealSet : V)) :
    ennSum f ⊆ˢ b ↔ ∀ n, n ∈ˢ (omega : V) → ennPartialSum f n ⊆ˢ b :=
  ennSup_image_subset_iff (ennPartialSum f) hb

/-- **Source:** Jech, Chapter 4, individual terms below a nonnegative
series, pp. 42, 44. **Statement:** Each summand is below the total.
**Proof:** Include it in the next partial sum and then in the supremum.
**Formalization:** This permits finite-total bounds on all individual costs. -/
theorem ennSum_term_subset {f n : V} (hf : IsFunctionFrom f omega ennrealSet)
    (hn : n ∈ˢ (omega : V)) : value f n ⊆ˢ ennSum f := by
  have h := subset_ennAdd_right (ennPartialSum_mem hf hn) (function_value_mem hf hn)
  rw [← ennPartialSum_succ f hn] at h
  exact Subset.trans h (ennPartialSum_subset_sum (vsucc_mem_omega hn))

/-- **Source:** Jech, Chapter 4, comparison of finite sums,
pp. 42, 44. **Statement:** Pointwise smaller extended summands give
smaller partial sums of every natural length.
**Proof:** Natural induction applies monotonicity of addition.
**Formalization:** The bound is required only at actual natural inputs. -/
theorem ennPartialSum_mono_values {f g n : V}
    (hfg : ∀ i, i ∈ˢ (omega : V) → value f i ⊆ˢ value g i)
    (hn : n ∈ˢ (omega : V)) : ennPartialSum f n ⊆ˢ ennPartialSum g n := by
  apply natural_induction (fun n => ennPartialSum f n ⊆ˢ ennPartialSum g n) _ _ hn
  · rw [ennPartialSum_zero, ennPartialSum_zero]
    exact Subset.refl _
  · intro m hm ih
    rw [ennPartialSum_succ f hm, ennPartialSum_succ g hm]
    exact ennAdd_mono ih (hfg m hm)

/-- **Source:** Jech, Chapter 4, comparison of nonnegative series,
pp. 42, 44. **Statement:** Pointwise smaller summands give a smaller total.
**Proof:** Every smaller partial sum is below the corresponding larger
one and hence below the larger total.
**Formalization:** The comparison permits infinite totals. -/
theorem ennSum_mono {f g : V} (hg : IsFunctionFrom g omega ennrealSet)
    (hfg : ∀ i, i ∈ˢ (omega : V) → value f i ⊆ˢ value g i) : ennSum f ⊆ˢ ennSum g := by
  apply (ennSum_subset_iff (ennSum_mem hg)).mpr
  intro n hn
  exact Subset.trans (ennPartialSum_mono_values hfg hn) (ennPartialSum_subset_sum hn)

/-- **Source:** Jech, Chapter 4, equality of nonnegative series,
pp. 42, 44. **Statement:** Two valid internal sequences with equal
values at every natural input have equal totals.
**Proof:** Apply series comparison in both directions.
**Formalization:** Values outside the declared domain have no effect. -/
theorem ennSum_congr {f g : V} (hf : IsFunctionFrom f omega ennrealSet)
    (hg : IsFunctionFrom g omega ennrealSet)
    (he : ∀ n, n ∈ˢ (omega : V) → value f n = value g n) : ennSum f = ennSum g := by
  apply Subset.antisymm
  · exact ennSum_mono hg (fun n hn => (he n hn) ▸ Subset.refl (value f n))
  · exact ennSum_mono hf (fun n hn => (he n hn).symm ▸ Subset.refl (value g n))

/-- **Source:** Jech, Chapter 4, zero nonnegative series,
pp. 42, 44. **Statement:** A nonnegative series has total zero exactly
when every summand is zero.
**Proof:** Each term lies between zero and the total; conversely natural
induction makes all finite sums zero.
**Formalization:** Handles arbitrary internal omega sequences of extended values. -/
theorem ennSum_eq_zero_iff {f : V} (hf : IsFunctionFrom f omega ennrealSet) :
    ennSum f = realZero ↔ ∀ n, n ∈ˢ (omega : V) → value f n = realZero := by
  constructor
  · intro he n hn
    have h := ennSum_term_subset hf hn
    rw [he] at h
    exact Subset.antisymm h (enn_nonnegative (function_value_mem hf hn))
  · intro hzero
    have hp : ∀ n, n ∈ˢ (omega : V) → ennPartialSum f n = realZero := by
      intro n hn
      apply natural_induction (fun n => ennPartialSum f n = realZero) (ennPartialSum_zero f) _ hn
      intro m hm ih
      rw [ennPartialSum_succ f hm, ih, hzero m hm, ennAdd_zero realZero_mem_ennrealSet]
    apply Subset.antisymm
    · apply (ennSum_subset_iff realZero_mem_ennrealSet).mpr
      intro n hn
      rw [hp n hn]
      exact Subset.refl _
    · exact enn_nonnegative (ennSum_mem hf)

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
theorem ennAdd_interchange (a b c d : V) :
    ennAdd (ennAdd a b) (ennAdd c d) = ennAdd (ennAdd a c) (ennAdd b d) := by
  rw [ennAdd_assoc a b _, ← ennAdd_assoc b c d, ennAdd_comm b c,
    ennAdd_assoc c b d, ← ennAdd_assoc a c _]

/-- **Source:** Jech, Chapter 4, termwise sums of internal measure
sequences, pp. 42, 44. **Definition:** The termwise sum is the graph on
omega of the sum of the two evaluated terms.
**Rationale:** Retains an actual internal sequence after addition.
**Formalization:** Uses the proved extended value operation. -/
noncomputable def ennSequenceAdd (f g : V) : V :=
  graph omega (fun n => ennAdd (value f n) (value g n))

/-- **Source:** Jech, Chapter 4, valid termwise measure sums,
pp. 42, 44. **Statement:** Termwise addition preserves internal omega
sequences of extended nonnegative values.
**Proof:** Every pair of terms has a valid extended sum.
**Formalization:** Proves the exact domain and codomain of the new graph. -/
theorem ennSequenceAdd_function {f g : V} (hf : IsFunctionFrom f omega ennrealSet)
    (hg : IsFunctionFrom g omega ennrealSet) :
    IsFunctionFrom (ennSequenceAdd f g) omega ennrealSet :=
  graph_isFunctionFrom (fun _ hn => ennAdd_mem (function_value_mem hf hn) (function_value_mem hg hn))

/-- **Source:** Jech, Chapter 4, distributivity of finite summation over
termwise addition, pp. 42, 44. **Statement:** A partial sum of the
termwise sum equals the sum of the separate partial sums.
**Proof:** Natural induction uses the four-summand interchange identity.
**Formalization:** Every termwise evaluation is justified on internal omega. -/
theorem ennPartialSum_add {f g n : V} (hn : n ∈ˢ (omega : V)) :
    ennPartialSum (ennSequenceAdd f g) n = ennAdd (ennPartialSum f n) (ennPartialSum g n) := by
  apply natural_induction (fun n =>
    ennPartialSum (ennSequenceAdd f g) n = ennAdd (ennPartialSum f n) (ennPartialSum g n)) _ _ hn
  · rw [ennPartialSum_zero, ennPartialSum_zero, ennPartialSum_zero,
      ennAdd_zero realZero_mem_ennrealSet]
  · intro m hm ih
    rw [ennPartialSum_succ _ hm, ennPartialSum_succ f hm, ennPartialSum_succ g hm,
      ih]
    have hvalue : value (ennSequenceAdd f g) m = ennAdd (value f m) (value g m) :=
      value_graph_on _ _ hm
    rw [hvalue]
    exact ennAdd_interchange _ _ _ _

/-- **Source:** Jech, Chapter 4, bounds on a fixed value plus a series,
pp. 42, 44. **Statement:** A value plus a nonnegative series is bounded
exactly when the same value plus every partial sum is bounded.
**Proof:** Addition preserves the nonempty supremum of partial sums.
**Formalization:** The partial-sum family is nonempty because omega contains zero. -/
theorem ennAdd_sum_subset_iff {f a b : V} (hf : IsFunctionFrom f omega ennrealSet)
    (ha : a ∈ˢ (ennrealSet : V)) (hb : b ∈ˢ (ennrealSet : V)) :
    ennAdd a (ennSum f) ⊆ˢ b ↔
      ∀ n, n ∈ˢ (omega : V) → ennAdd a (ennPartialSum f n) ⊆ˢ b := by
  constructor
  · intro h n hn
    exact Subset.trans (ennAdd_mono (Subset.refl a) (ennPartialSum_subset_sum hn)) h
  · intro h
    have hfamily : image (ennPartialSum f) omega ⊆ˢ (ennrealSet : V) := by
      intro y hy
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
      exact ennPartialSum_mem hf hn
    have hne : ∃ y, y ∈ˢ image (ennPartialSum f) omega :=
      ⟨ennPartialSum f empty, mem_image.mpr ⟨empty, empty_mem_omega, rfl⟩⟩
    rw [ennAdd_comm]
    change ennAdd (ennSup (image (ennPartialSum f) omega)) a ⊆ˢ b
    rw [ennAdd_sup hfamily hne ha]
    apply (ennSup_image_subset_iff _ hb).mpr
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
    rw [ennAdd_comm]
    exact h n hn

/-- **Source:** Jech, Chapter 4, addition of nonnegative series,
pp. 42, 44. **Statement:** The total of a termwise sum is the sum of
the two totals.
**Proof:** Finite partial-sum identities give one bound. Preservation of
suprema reduces the reverse bound to two partial lengths, which can
both be enlarged to the larger one.
**Formalization:** The result includes infinite totals without subtraction. -/
theorem ennSum_add {f g : V} (hf : IsFunctionFrom f omega ennrealSet)
    (hg : IsFunctionFrom g omega ennrealSet) :
    ennSum (ennSequenceAdd f g) = ennAdd (ennSum f) (ennSum g) := by
  have hh := ennSequenceAdd_function hf hg
  apply Subset.antisymm
  · apply (ennSum_subset_iff (ennAdd_mem (ennSum_mem hf) (ennSum_mem hg))).mpr
    intro n hn
    rw [ennPartialSum_add hn]
    exact ennAdd_mono (ennPartialSum_subset_sum hn) (ennPartialSum_subset_sum hn)
  · apply (ennAdd_sum_subset_iff hg (ennSum_mem hf) (ennSum_mem hh)).mpr
    intro m hm
    rw [ennAdd_comm]
    apply (ennAdd_sum_subset_iff hf (ennPartialSum_mem hg hm) (ennSum_mem hh)).mpr
    intro n hn
    rw [ennAdd_comm]
    rcases (ordinal_natural hn).subset_total (ordinal_natural hm) with hnm | hmn
    · have hbound := ennAdd_mono (ennPartialSum_mono hf hn hm hnm)
        (Subset.refl (ennPartialSum g m))
      rw [← ennPartialSum_add hm] at hbound
      exact Subset.trans hbound (ennPartialSum_subset_sum hm)
    · have hbound := ennAdd_mono (Subset.refl (ennPartialSum f n))
        (ennPartialSum_mono hg hm hn hmn)
      rw [← ennPartialSum_add hn] at hbound
      exact Subset.trans hbound (ennPartialSum_subset_sum hn)

/-- **Source:** Jech, Chapter 4, finite sums padded by zero terms,
pp. 42, 44. **Statement:** If all terms from index N onward are zero,
every later partial sum equals the length-N partial sum.
**Proof:** Natural induction makes each later successor add zero.
**Formalization:** The tail starts at N itself, matching the strict-below
convention for partial sums. -/
theorem ennPartialSum_eq_of_zero_tail {f N n : V} (hf : IsFunctionFrom f omega ennrealSet)
    (hN : N ∈ˢ (omega : V))
    (hzero : ∀ i, i ∈ˢ (omega : V) → N ⊆ˢ i → value f i = realZero)
    (hn : n ∈ˢ (omega : V)) (hNn : N ⊆ˢ n) : ennPartialSum f n = ennPartialSum f N := by
  classical
  have hmain : ∀ n, n ∈ˢ (omega : V) → N ⊆ˢ n → ennPartialSum f n = ennPartialSum f N := by
    intro n hn
    apply natural_induction (fun n => N ⊆ˢ n → ennPartialSum f n = ennPartialSum f N) _ _ hn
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
      rw [ennPartialSum_succ f hm, ih hNm', hzero m hm hNm', ennAdd_zero (ennPartialSum_mem hf hN)]
  exact hmain n hn hNn

/-- **Source:** Jech, Chapter 4, finite additivity inside countable
additivity, pp. 42, 44. **Statement:** A sequence with zero tail from N
onward has total equal to its length-N partial sum.
**Proof:** All later partial sums equal that value, and all earlier
ones are below it; it also belongs to the supremum family.
**Formalization:** A checked bridge between finite and countable sums. -/
theorem ennSum_eq_partial_of_zero_tail {f N : V} (hf : IsFunctionFrom f omega ennrealSet)
    (hN : N ∈ˢ (omega : V))
    (hzero : ∀ i, i ∈ˢ (omega : V) → N ⊆ˢ i → value f i = realZero) :
    ennSum f = ennPartialSum f N := by
  apply Subset.antisymm
  · apply (ennSum_subset_iff (ennPartialSum_mem hf hN)).mpr
    intro n hn
    rcases (ordinal_natural hn).subset_total (ordinal_natural hN) with hnN | hNn
    · exact ennPartialSum_mono hf hn hN hnN
    · rw [ennPartialSum_eq_of_zero_tail hf hN hzero hn hNn]
      exact Subset.refl _
  · exact ennPartialSum_subset_sum hN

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
noncomputable def ennErase (f j : V) : V := by
  classical
  exact graph omega (fun i => if i = j then realZero else value f i)

/-- **Source:** Jech, Chapter 4, one-term measure sums, pp. 42, 44.
**Definition:** The spike at j has value a at j and zero elsewhere.
**Rationale:** Represents the isolated contribution as an internal sequence.
**Formalization:** The graph is defined on all of internal omega. -/
noncomputable def ennSpike (j a : V) : V := by
  classical
  exact graph omega (fun i => if i = j then a else realZero)

/-- **Source:** Jech, Chapter 4, validity of term deletion, pp. 42, 44.
**Statement:** Replacing one term of an extended nonnegative sequence
by zero preserves its domain and codomain.
**Proof:** Both possible values belong to the extended carrier.
**Formalization:** No restriction on the deleted index is needed. -/
theorem ennErase_function {f : V} (hf : IsFunctionFrom f omega ennrealSet) (j : V) :
    IsFunctionFrom (ennErase f j) omega ennrealSet := by
  classical
  apply graph_isFunctionFrom
  intro i hi
  by_cases he : i = j
  · simp only [ite_eq_left he]
    exact realZero_mem_ennrealSet
  · simp only [ite_eq_right he]
    exact function_value_mem hf hi

/-- **Source:** Jech, Chapter 4, validity of one-term sequences,
pp. 42, 44. **Statement:** A spike with an extended nonnegative value
is an internal sequence of extended nonnegative values.
**Proof:** Every value is either the given value or zero.
**Formalization:** Includes spikes outside omega, which are identically zero. -/
theorem ennSpike_function {a : V} (ha : a ∈ˢ (ennrealSet : V)) (j : V) :
    IsFunctionFrom (ennSpike j a) omega ennrealSet := by
  classical
  apply graph_isFunctionFrom
  intro i _
  by_cases he : i = j
  · simp only [ite_eq_left he]
    exact ha
  · simp only [ite_eq_right he]
    exact realZero_mem_ennrealSet

/-- **Source:** Jech, Chapter 4, finite sums supported at one index,
pp. 42, 44. **Statement:** A spike's partial sum equals its value once
its support is included, and equals zero otherwise.
**Proof:** Natural induction checks whether the next index is the support.
**Formalization:** The support condition uses strict internal membership. -/
theorem ennPartialSum_spike {j a n : V} (ha : a ∈ˢ (ennrealSet : V))
    (hn : n ∈ˢ (omega : V)) :
    ennPartialSum (ennSpike j a) n =
      @ite V (j ∈ˢ n) (Classical.propDecidable _) a realZero := by
  classical
  apply natural_induction (fun n =>
    ennPartialSum (ennSpike j a) n = (if j ∈ˢ n then a else realZero)) _ _ hn
  · rw [ennPartialSum_zero, ite_eq_right (not_mem_empty j)]
  · intro m hm ih
    rw [ennPartialSum_succ _ hm, ih]
    have hv : value (ennSpike j a) m = (if m = j then a else realZero) :=
      value_graph_on _ _ hm
    rw [hv]
    by_cases hjm : j ∈ˢ m
    · have hmj : m ≠ j := by
        intro he
        exact (ordinal_natural hm).not_mem_self (he.symm ▸ hjm)
      rw [ite_eq_left hjm, ite_eq_right hmj,
        ite_eq_left (mem_vsucc.mpr (Or.inl hjm)), ennAdd_zero ha]
    · by_cases hmj : m = j
      · rw [ite_eq_right hjm, ite_eq_left hmj,
          ite_eq_left (mem_vsucc.mpr (Or.inr hmj.symm)), ennZero_add ha]
      · have hnot : ¬ j ∈ˢ vsucc m := by
          intro hj
          rcases mem_vsucc.mp hj with hj | he
          · exact hjm hj
          · exact hmj he.symm
        rw [ite_eq_right hjm, ite_eq_right hmj, ite_eq_right hnot, ennAdd_zero realZero_mem_ennrealSet]

/-- **Source:** Jech, Chapter 4, total of a one-term measure sum,
pp. 42, 44. **Statement:** A spike at a natural index has total equal
to its specified value.
**Proof:** The next partial sum already equals that value and every
partial sum is bounded by it.
**Formalization:** The result also permits an infinite isolated value. -/
theorem ennSum_spike {j a : V} (ha : a ∈ˢ (ennrealSet : V))
    (hj : j ∈ˢ (omega : V)) : ennSum (ennSpike j a) = a := by
  classical
  apply Subset.antisymm
  · apply (ennSum_subset_iff ha).mpr
    intro n hn
    rw [ennPartialSum_spike ha hn]
    split
    · exact Subset.refl _
    · exact enn_nonnegative ha
  · have h := ennPartialSum_subset_sum (f := ennSpike j a) (vsucc_mem_omega hj)
    rw [ennPartialSum_spike ha (vsucc_mem_omega hj), ite_eq_left (mem_vsucc.mpr (Or.inr rfl))] at h
    exact h

/-- **Source:** Jech, Chapter 4, separating a nonnegative summand,
pp. 42, 44. **Statement:** A series is the sum of its total with one
term deleted and the value of that term.
**Proof:** Add the deleted sequence and the one-term spike pointwise,
then apply additivity of series and the spike total.
**Formalization:** Valid for infinite totals without an infinity subtraction. -/
theorem ennSum_erase {f j : V} (hf : IsFunctionFrom f omega ennrealSet)
    (hj : j ∈ˢ (omega : V)) :
    ennSum f = ennAdd (ennSum (ennErase f j)) (value f j) := by
  classical
  have he := ennErase_function hf j
  have hs := ennSpike_function (function_value_mem hf hj) j
  have hfg : ennSum f = ennSum (ennSequenceAdd (ennErase f j) (ennSpike j (value f j))) := by
    apply ennSum_congr hf (ennSequenceAdd_function he hs)
    intro i hi
    have hv : value (ennSequenceAdd (ennErase f j) (ennSpike j (value f j))) i =
        ennAdd (value (ennErase f j) i) (value (ennSpike j (value f j)) i) :=
      value_graph_on _ _ hi
    rw [hv]
    have hve : value (ennErase f j) i = (if i = j then realZero else value f i) :=
      value_graph_on _ _ hi
    have hvs : value (ennSpike j (value f j)) i = (if i = j then value f j else realZero) :=
      value_graph_on _ _ hi
    rw [hve, hvs]
    by_cases hij : i = j
    · rw [ite_eq_left hij, ite_eq_left hij, ennZero_add (function_value_mem hf hj), hij]
    · rw [ite_eq_right hij, ite_eq_right hij, ennAdd_zero (function_value_mem hf hi)]
  rw [hfg, ennSum_add he hs, ennSum_spike (function_value_mem hf hj) hj]

end Jech.Chapter04
