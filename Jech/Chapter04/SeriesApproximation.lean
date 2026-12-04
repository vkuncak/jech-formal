import Jech.Chapter04.SeriesReindexing
import Jech.Chapter04.DyadicOrdinalRadiiBridge
import Jech.Chapter04.OrdinalNonnegativeSeriesBridge
import Jech.Chapter04.OrdinalSeriesApproximation
import Jech.Chapter04.RealOrdinalMultiplicationBridge

/-!
# Summable approximation errors

An infimum need not be attained. When choosing a cover close to the
outer measure of each member of a countable family, we allow a small
error in each row. These errors must have a controlled total. For a
positive real $\varepsilon$, use

$$e_n=\varepsilon\,2^{-(n+1)}.$$

Every error is positive, and their series is bounded by
$\varepsilon$. The bound follows from a finite identity: after the
first $n$ terms, the remaining geometric budget is
$\varepsilon\,2^{-n}$. This proof of the required estimate uses finite
algebra and the supremum definition of a nonnegative series.

The second ingredient removes the budget at the end. If an extended
nonnegative value is at most $b+\varepsilon$ for every positive real
$\varepsilon$, with finite $b$, it is at most $b$. Taking
$\varepsilon=1$ first excludes infinity. A positive gap above $b$
would then admit a strictly smaller positive error, contradicting
the assumed bound.

<details class="proof" markdown="1">
<summary>Proof of the geometric estimate and removal of error</summary>

Twice the next dyadic radius equals the current one. Induction therefore
shows that each finite partial sum plus its remaining dyadic budget
equals the prescribed total budget. The remainder is nonnegative, so
every partial sum is at most that budget. Their supremum has the same
bound. To remove an arbitrary positive error, suppose the proposed
limit bound fails. Both values are finite after the unit-error bound.
Their difference is positive, so choose a positive error smaller than
that difference. Adding it to the smaller value stays strictly below
the larger value, a contradiction.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, summable cover-approximation errors in
the Lebesgue and product-measure construction, pp. 42, 44.
**Definition:** Scale the n-th positive dyadic radius by the error budget.
**Rationale:** Supplies positive row errors with a uniformly bounded sum.
**Formalization:** This is an actual internal omega-sequence of real cuts. -/
noncomputable def ennErrorSequence (e : V) : V :=
  graph omega (fun n => realMul e (dyadicRadius n))

/-- **Source:** Jech, Chapter 4, summable cover-approximation errors, pp. 42, 44.
**Statement:** The ordinal and earlier dyadic error graphs agree for every real budget.
**Proof:** At a natural input the two radii and products coincide.
**Formalization:** Equality is pointwise on omega and then equality of the actual graphs. -/
theorem ennOrdinalErrorSequence_eq (e : V) : ennOrdinalErrorSequence e = ennErrorSequence e := by
  unfold ennOrdinalErrorSequence ennErrorSequence
  apply function_ext (graph_isFunction _ _) (graph_isFunction _ _) (by rw [dom_graph, dom_graph])
  intro n hn
  rw [dom_graph] at hn
  rw [value_graph_on _ _ hn, value_graph_on _ _ hn, realOrdinalMul_eq, dyadicOrdinalRadius_eq hn]

/-- **Source:** Jech, Chapter 4, positivity of chosen approximation
errors, pp. 42, 44. **Statement:** Every error in the scaled dyadic
sequence is a positive finite real and hence an extended nonnegative value.
**Proof:** Both factors are positive finite reals.
**Formalization:** The assertion concerns actual natural sequence positions. -/
theorem ennErrorSequence_term {e n : V} (he : e ∈ˢ (realSet : V))
    (hep : RealLT realZero e) (hn : n ∈ˢ (omega : V)) :
    value (ennErrorSequence e) n ∈ˢ (realSet : V) ∧
      RealLT realZero (value (ennErrorSequence e) n) := by
  rw [← realOrdinalSet_eq_realSet] at he
  have hp : CutLT (realOrdinalZero : V) e := by
    rw [realOrdinalZero_eq]
    exact hep
  have h := ennOrdinalErrorSequence_term he hp hn
  rw [ennOrdinalErrorSequence_eq, realOrdinalSet_eq_realSet, realOrdinalZero_eq] at h
  exact h

/-- **Source:** Jech, Chapter 4, internal error sequences, pp. 42, 44.
**Statement:** A positive finite budget gives an internal sequence
of extended nonnegative errors.
**Proof:** Positive real products belong to the extended carrier.
**Formalization:** Proves the exact domain and codomain needed for series laws. -/
theorem ennErrorSequence_function {e : V} (he : e ∈ˢ (realSet : V))
    (hep : RealLT realZero e) : IsFunctionFrom (ennErrorSequence e) omega ennrealSet := by
  rw [← realOrdinalSet_eq_realSet] at he
  rw [← ennOrdinalErrorSequence_eq, ← ennOrdinalSet_eq]
  apply ennOrdinalErrorSequence_function he
  rw [realOrdinalZero_eq]
  exact hep

/-- **Source:** Jech, Chapter 4, finite geometric error budget,
pp. 42, 44. **Statement:** A partial error sum plus the remaining
dyadic budget equals the original error budget.
**Proof:** Natural induction uses exact dyadic halving and distributivity.
**Formalization:** The finite equality precedes the bound on the infinite sum. -/
theorem ennErrorSequence_partial {e n : V} (he : e ∈ˢ (realSet : V))
    (_hep : RealLT realZero e) (hn : n ∈ˢ (omega : V)) :
    realAdd (ennPartialSum (ennErrorSequence e) n)
      (realMul e (realAdd (dyadicRadius n) (dyadicRadius n))) = e := by
  rw [← realOrdinalSet_eq_realSet] at he
  simpa only [ennOrdinalErrorSequence_eq, ennOrdinalPartialSum_eq, realOrdinalAdd_eq, realOrdinalMul_eq,
    dyadicOrdinalRadius_eq hn] using ennOrdinalErrorSequence_partial he hn

/-- **Source:** Jech, Chapter 4, summable errors for countable cover
selection, pp. 42, 44. **Statement:** The total of the positive dyadic
errors is at most the prescribed finite budget.
**Proof:** The finite budget identity has a nonnegative remainder;
take the supremum of the resulting partial-sum bounds.
**Formalization:** This exact bound is sufficient for near-optimal-cover
arguments; no unproved numerical series formula is used. -/
theorem ennErrorSequence_sum_le {e : V} (he : e ∈ˢ (realSet : V))
    (hep : RealLT realZero e) : ennSum (ennErrorSequence e) ⊆ˢ e := by
  rw [← realOrdinalSet_eq_realSet] at he
  rw [← ennOrdinalErrorSequence_eq, ← ennOrdinalSum_eq]
  apply ennOrdinalErrorSequence_sum_le he
  rw [realOrdinalZero_eq]
  exact hep

/-- **Source:** Jech, Chapter 4, removing an arbitrary outer-measure
approximation error, pp. 42, 44. **Statement:** An extended nonnegative
value bounded by b plus every positive real error is bounded by b,
provided b is finite and nonnegative.
**Proof:** The unit-error bound makes the first value finite. If it
exceeded b, a positive error smaller than their difference would
contradict its own assumed bound.
**Formalization:** The separate finiteness premise is explicit; the
infinite-bound case in later applications is immediate by carrier inclusion. -/
theorem enn_subset_of_forall_pos_add {a b : V} (ha : a ∈ˢ (ennrealSet : V))
    (hb : b ∈ˢ (realSet : V))
    (hbound : ∀ e, e ∈ˢ (realSet : V) → RealLT realZero e → a ⊆ˢ ennAdd b e) : a ⊆ˢ b := by
  rw [← ennOrdinalSet_eq] at ha
  rw [← realOrdinalSet_eq_realSet] at hb
  apply ennOrdinal_subset_of_forall_pos_add ha hb
  simpa only [realOrdinalSet_eq_realSet, realOrdinalZero_eq, ennOrdinalAdd_eq, RealLT] using hbound

end Jech.Chapter04
