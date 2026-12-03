import Jech.Chapter04.SeriesReindexing
import Jech.Chapter04.DyadicRadii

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

/-- **Source:** Jech, Chapter 4, positivity of chosen approximation
errors, pp. 42, 44. **Statement:** Every error in the scaled dyadic
sequence is a positive finite real and hence an extended nonnegative value.
**Proof:** Both factors are positive finite reals.
**Formalization:** The assertion concerns actual natural sequence positions. -/
theorem ennErrorSequence_term {e n : V} (he : e ∈ˢ (realSet : V))
    (hep : RealLT realZero e) (hn : n ∈ˢ (omega : V)) :
    value (ennErrorSequence e) n ∈ˢ (realSet : V) ∧
      RealLT realZero (value (ennErrorSequence e) n) := by
  have hv : value (ennErrorSequence e) n = realMul e (dyadicRadius n) := value_graph_on _ _ hn
  rw [hv]
  exact ⟨realMul_mem_realSet he (dyadicRadius_mem n),
    realMul_pos he (dyadicRadius_mem n) hep (dyadicRadius_pos n)⟩

/-- **Source:** Jech, Chapter 4, internal error sequences, pp. 42, 44.
**Statement:** A positive finite budget gives an internal sequence
of extended nonnegative errors.
**Proof:** Positive real products belong to the extended carrier.
**Formalization:** Proves the exact domain and codomain needed for series laws. -/
theorem ennErrorSequence_function {e : V} (he : e ∈ˢ (realSet : V))
    (hep : RealLT realZero e) : IsFunctionFrom (ennErrorSequence e) omega ennrealSet := by
  apply graph_isFunctionFrom
  intro n _
  exact mem_ennrealSet.mpr (Or.inl ⟨realMul_mem_realSet he (dyadicRadius_mem n),
    (realMul_pos he (dyadicRadius_mem n) hep (dyadicRadius_pos n)).1⟩)

/-- **Source:** Jech, Chapter 4, finite geometric error budget,
pp. 42, 44. **Statement:** A partial error sum plus the remaining
dyadic budget equals the original error budget.
**Proof:** Natural induction uses exact dyadic halving and distributivity.
**Formalization:** The finite equality precedes the bound on the infinite sum. -/
theorem ennErrorSequence_partial {e n : V} (he : e ∈ˢ (realSet : V))
    (_hep : RealLT realZero e) (hn : n ∈ˢ (omega : V)) :
    realAdd (ennPartialSum (ennErrorSequence e) n)
      (realMul e (realAdd (dyadicRadius n) (dyadicRadius n))) = e := by
  apply natural_induction (fun n =>
    realAdd (ennPartialSum (ennErrorSequence e) n)
      (realMul e (realAdd (dyadicRadius n) (dyadicRadius n))) = e) _ _ hn
  · have hunit : realAdd (dyadicRadius (empty : V)) (dyadicRadius empty) = realOne := by
      change realAdd (dyadicRadius (vnat 0 : V)) (dyadicRadius (vnat 0 : V)) = realOfRat 1
      rw [dyadicRadius_vnat, realAdd_realOfRat]
      apply congrArg realOfRat
      unfold dyadicRational
      rw [Nat.zero_add, Rat.pow_one]
      grind
    rw [ennPartialSum_zero, hunit, realMul_one he, realZero_add he]
  · intro n hn ih
    rw [ennPartialSum_succ _ hn, dyadicRadius_double hn]
    have hv : value (ennErrorSequence e) n = realMul e (dyadicRadius n) := value_graph_on _ _ hn
    rw [hv]
    change realAdd (realAdd (ennPartialSum (ennErrorSequence e) n) (realMul e (dyadicRadius n)))
      (realMul e (dyadicRadius n)) = e
    rw [realAdd_assoc, ← realMul_add he (dyadicRadius_mem n) (dyadicRadius_mem n)]
    exact ih

/-- **Source:** Jech, Chapter 4, summable errors for countable cover
selection, pp. 42, 44. **Statement:** The total of the positive dyadic
errors is at most the prescribed finite budget.
**Proof:** The finite budget identity has a nonnegative remainder;
take the supremum of the resulting partial-sum bounds.
**Formalization:** This exact bound is sufficient for near-optimal-cover
arguments; no unproved numerical series formula is used. -/
theorem ennErrorSequence_sum_le {e : V} (he : e ∈ˢ (realSet : V))
    (hep : RealLT realZero e) : ennSum (ennErrorSequence e) ⊆ˢ e := by
  have hee : e ∈ˢ (ennrealSet : V) := mem_ennrealSet.mpr (Or.inl ⟨he, hep.1⟩)
  have hf := ennErrorSequence_function he hep
  apply (ennSum_subset_iff hee).mpr
  intro n hn
  have hterm := ennErrorSequence_term he hep hn
  have htermE : value (ennErrorSequence e) n ∈ˢ (ennrealSet : V) :=
    mem_ennrealSet.mpr (Or.inl ⟨hterm.1, hterm.2.1⟩)
  have htail : realMul e (realAdd (dyadicRadius n) (dyadicRadius n)) ∈ˢ (ennrealSet : V) := by
    rw [realMul_add he (dyadicRadius_mem n) (dyadicRadius_mem n)]
    have hv : value (ennErrorSequence e) n = realMul e (dyadicRadius n) := value_graph_on _ _ hn
    rw [← hv]
    exact ennAdd_mem htermE htermE
  have h := subset_ennAdd_left (ennPartialSum_mem hf hn) htail
  change ennPartialSum (ennErrorSequence e) n ⊆ˢ
    realAdd (ennPartialSum (ennErrorSequence e) n)
      (realMul e (realAdd (dyadicRadius n) (dyadicRadius n))) at h
  rw [ennErrorSequence_partial he hep hn] at h
  exact h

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
  classical
  have haR : a ∈ˢ (realSet : V) := enn_finite_of_subset_real ha
    (realAdd_mem_realSet hb (real_zero_one_mem (V := V)).2)
    (hbound realOne (real_zero_one_mem (V := V)).2 realZero_lt_one)
  apply Classical.byContradiction
  intro hnot
  have hba : b ⊆ˢ a := (real_subset_total hb haR).resolve_right hnot
  have hne : b ≠ a := by
    intro he
    exact hnot (he ▸ Subset.refl b)
  have hlt : RealLT b a := ⟨hba, hne⟩
  have hd := realSub_mem_realSet haR hb
  have hdp := (realSub_pos_iff haR hb).mpr hlt
  obtain ⟨e, he, hep, hee⟩ := real_positive_small_sum hd hdp
  have heE : e ∈ˢ (ennrealSet : V) := mem_ennrealSet.mpr (Or.inl ⟨he, hep.1⟩)
  have hed : RealLT e (realSub a b) := RealLT.of_subset_of_lt
    (subset_ennAdd_left heE heE) hee
  have hsmall := realAdd_lt_add_left he hd hb hed
  rw [realAdd_comm b (realSub a b), realSub_add_cancel haR hb] at hsmall
  exact (hsmall.2 (Subset.antisymm hsmall.1 (hbound e he hep))).elim

end Jech.Chapter04
