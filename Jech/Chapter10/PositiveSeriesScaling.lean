import Jech.Chapter04.NonnegativeSeries
import Jech.Chapter04.HilbertCube

/-!
# Positive scaling of a finite nonnegative series

## Normalization must respect the infinite sum

To turn the restriction of a probability measure to a positive set
$A$ into a probability measure, divide all its values by $\mu(A)$.
Finite additivity plainly survives multiplication by a fixed factor.
For countable additivity we also need

$$\sum_{n<\omega}c a_n=c\sum_{n<\omega}a_n$$

when $c>0$ and the nonnegative series has finite total. The finiteness
hypothesis is available in the measure argument: the disjoint union
has mass at most one, and countable additivity identifies the original
series with that mass.

Our series is the supremum of its finite initial sums. A finite total
bounds every summand and every partial sum, so all of these are actual
reals. Distributivity moves the factor through each finite sum.
Multiplication by a positive real preserves comparisons, and its
positive reciprocal preserves them too. These two facts let us move
the factor through the supremum without assuming a separate continuity
theorem for multiplication.

<details class="proof" markdown="1">
<summary>Proof by the universal property of the series total</summary>

Write $s$ for the original total and $t$ for the total after scaling.
Every scaled partial sum is $c$ times an original partial sum, hence
is at most $cs$. Thus $t\le cs$, and in particular $t$ is finite.
Conversely, each scaled partial sum is at most $t$. Multiply by
$c^{-1}$ and cancel the positive factors: every original partial sum
is at most $c^{-1}t$. The supremum property gives $s\le c^{-1}t$.
Multiplying by $c$ gives $cs\le t$, and the two comparisons prove
equality. Every cancellation takes place among verified real values;
the proof does not cancel an infinite quantity.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, finite-valued normalization in (10.9), p.128.
**Statement:** A nonnegative series with real total has real-valued terms.
**Proof:** Each term is bounded by the finite total.
**Formalization:** The conclusion concerns the same internal extended-value sequence. -/
theorem finite_ennSum_term_real {f n : V} (hf : IsFunctionFrom f omega ennrealSet)
    (hs : ennSum f ∈ˢ (realSet : V)) (hn : n ∈ˢ omega) :
    value f n ∈ˢ (realSet : V) :=
  enn_finite_of_subset_real (function_value_mem hf hn) hs (ennSum_term_subset hf hn)

/-- **Source:** Jech, Chapter 10, finite partial sums in the normalization argument, p.128.
**Statement:** Every finite partial sum of a nonnegative series with real total is real.
**Proof:** Partial sums are extended nonnegative values below the finite total.
**Formalization:** The natural summation length is internal. -/
theorem finite_ennSum_partial_real {f n : V} (hf : IsFunctionFrom f omega ennrealSet)
    (hs : ennSum f ∈ˢ (realSet : V)) (hn : n ∈ˢ omega) :
    ennPartialSum f n ∈ˢ (realSet : V) :=
  enn_finite_of_subset_real (ennPartialSum_mem hf hn) hs (ennPartialSum_subset_sum hn)

/-- **Source:** Jech, Chapter 10, the rescaled summands in (10.9), p.128.
**Definition:** The scaled sequence graph multiplies each original value by the fixed real factor.
**Rationale:** This is the value sequence appearing after measure normalization.
**Formalization:** Constructs an actual graph on internal omega using the previously constructed real multiplication. -/
noncomputable def realScaledSequence (c f : V) : V :=
  graph omega (fun n => realMul c (value f n))

/-- **Source:** Jech, Chapter 10, evaluation of rescaled summands, p.128.
**Statement:** At a natural index the scaled sequence has the prescribed product value.
**Proof:** Evaluate its graph.
**Formalization:** Records the exact evaluation-domain hypothesis. -/
theorem realScaledSequence_value {c f n : V} (hn : n ∈ˢ omega) :
    value (realScaledSequence c f) n = realMul c (value f n) := value_graph_on _ _ hn

/-- **Source:** Jech, Chapter 10, validity of the rescaled nonnegative sequence in (10.9), p.128.
**Statement:** A nonnegative real factor scales a finite-total nonnegative series to a nonnegative sequence.
**Proof:** All terms are finite reals and products of nonnegative reals are nonnegative.
**Formalization:** Does not yet assume or conclude that the new infinite total is finite. -/
theorem realScaledSequence_function {c f : V} (hc : c ∈ˢ (realSet : V))
    (hc0 : realZero ⊆ˢ c) (hf : IsFunctionFrom f omega ennrealSet)
    (hs : ennSum f ∈ˢ (realSet : V)) :
    IsFunctionFrom (realScaledSequence c f) omega ennrealSet := by
  apply graph_isFunctionFrom
  intro n hn
  have hnR := finite_ennSum_term_real hf hs hn
  exact mem_ennrealSet.mpr (Or.inl ⟨realMul_mem_realSet hc hnR,
    realMul_nonnegative hc hnR hc0 (enn_nonnegative (function_value_mem hf hn))⟩)

/-- **Source:** Jech, Chapter 10, finite-sum normalization underlying (10.9), p.128.
**Statement:** A real scalar factors out of each finite partial sum of a finite-total nonnegative series.
**Proof:** Natural induction uses the zero value and distributivity at the successor step.
**Formalization:** Every partial sum is proved real before the field identity is used. -/
theorem realScaledSequence_partial {c f n : V} (hc : c ∈ˢ (realSet : V))
    (hf : IsFunctionFrom f omega ennrealSet) (hs : ennSum f ∈ˢ (realSet : V))
    (hn : n ∈ˢ omega) :
    ennPartialSum (realScaledSequence c f) n = realMul c (ennPartialSum f n) := by
  apply natural_induction (fun n => ennPartialSum (realScaledSequence c f) n =
    realMul c (ennPartialSum f n)) _ _ hn
  · rw [ennPartialSum_zero, ennPartialSum_zero, realMul_zero hc]
  · intro j hj ih
    rw [ennPartialSum_succ _ hj, realScaledSequence_value hj, ih, ennPartialSum_succ f hj]
    exact (realMul_add hc (finite_ennSum_partial_real hf hs hj)
      (finite_ennSum_term_real hf hs hj)).symm

/-- **Source:** Jech, Chapter 10, boundedness of the normalized series in (10.9), p.128.
**Statement:** Scaling by a nonnegative real bounds the new total by that scalar times the original finite total.
**Proof:** Bound each scaled partial sum and use the supremum property.
**Formalization:** Supplies the finiteness bound needed before any reverse cancellation. -/
theorem realScaledSequence_sum_le {c f : V} (hc : c ∈ˢ (realSet : V))
    (hc0 : realZero ⊆ˢ c) (hf : IsFunctionFrom f omega ennrealSet)
    (hs : ennSum f ∈ˢ (realSet : V)) :
    ennSum (realScaledSequence c f) ⊆ˢ realMul c (ennSum f) := by
  have hb : realMul c (ennSum f) ∈ˢ (ennrealSet : V) := mem_ennrealSet.mpr
    (Or.inl ⟨realMul_mem_realSet hc hs,
      realMul_nonnegative hc hs hc0 (enn_nonnegative (ennSum_mem hf))⟩)
  apply (ennSum_subset_iff hb).mpr
  intro n hn
  rw [realScaledSequence_partial hc hf hs hn]
  exact realMul_mono_left_of_nonneg hc (finite_ennSum_partial_real hf hs hn) hs hc0
    (ennPartialSum_subset_sum hn)

private theorem positive_mul_cancel_pair {a b x : V} (ha : a ∈ˢ realSet)
    (hb : b ∈ˢ realSet) (hx : x ∈ˢ realSet) (hab : realMul a b = realOne) :
    realMul a (realMul b x) = x := by
  rw [← realMul_assoc ha hb hx, hab, realMul_comm real_zero_one_mem.2 hx, realMul_one hx]

/-- **Source:** Jech, Chapter 10, countable-additivity under normalization in (10.9), p.128.
**Statement:** A positive real scalar factors out of a nonnegative series whose total is real.
**Proof:** The upper bound makes the scaled total finite; multiply its partial-sum bounds by the positive reciprocal and use the supremum property for the reverse bound.
**Formalization:** Proves equality of the actual internal series and real product, with finite-total and positive-factor hypotheses explicit.
**Axiom note:** No additional Choice is used. -/
theorem realScaledSequence_sum {c f : V} (hc : c ∈ˢ (realSet : V))
    (hcp : RealLT realZero c) (hf : IsFunctionFrom f omega ennrealSet)
    (hs : ennSum f ∈ˢ (realSet : V)) :
    ennSum (realScaledSequence c f) = realMul c (ennSum f) := by
  have hg := realScaledSequence_function hc hcp.1 hf hs
  have hu := realScaledSequence_sum_le hc hcp.1 hf hs
  have ht := enn_finite_of_subset_real (ennSum_mem hg) (realMul_mem_realSet hc hs) hu
  have hi := realInv_mem_realSet hc
  have hip := realInv_pos hc hcp
  have hcne : c ≠ realZero := fun he => hcp.2 he.symm
  have hci : realMul c (realInv c) = realOne := realMul_inv_cancel hc hcne
  have hic : realMul (realInv c) c = realOne := (realMul_comm hi hc).trans hci
  have hb : realMul (realInv c) (ennSum (realScaledSequence c f)) ∈ˢ (ennrealSet : V) :=
    mem_ennrealSet.mpr (Or.inl ⟨realMul_mem_realSet hi ht,
      realMul_nonnegative hi ht hip.1 (enn_nonnegative (ennSum_mem hg))⟩)
  have hrev : ennSum f ⊆ˢ realMul (realInv c) (ennSum (realScaledSequence c f)) := by
    apply (ennSum_subset_iff hb).mpr
    intro n hn
    have hp := ennPartialSum_subset_sum (f := realScaledSequence c f) hn
    rw [realScaledSequence_partial hc hf hs hn] at hp
    have hm := realMul_mono_left_of_nonneg hi
      (realMul_mem_realSet hc (finite_ennSum_partial_real hf hs hn)) ht hip.1 hp
    rw [positive_mul_cancel_pair hi hc (finite_ennSum_partial_real hf hs hn) hic] at hm
    exact hm
  apply Subset.antisymm hu
  have hm := realMul_mono_left_of_nonneg hc hs (realMul_mem_realSet hi ht) hcp.1 hrev
  rw [positive_mul_cancel_pair hc hi ht hci] at hm
  exact hm

end Jech.Chapter10
