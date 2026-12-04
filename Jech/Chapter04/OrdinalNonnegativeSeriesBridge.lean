import Jech.Chapter04.OrdinalNonnegativeSeries
import Jech.Chapter04.NonnegativeSeries
import Jech.Chapter04.ExtendedOrdinalNonnegativeBridge

/-!
# Comparison of extended nonnegative series

Matching zero values and successor equations identify the two partial
sums at every finite ordinal. The two supremum operations then identify
the corresponding series, including unbounded series.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, finite nonnegative sums, pp. 42, 44.
**Statement:** Ordinal extended partial sums agree with the earlier extended partial sums.
**Proof:** For natural lengths, use induction and compare zero and addition.
At other lengths, both definitions take the default zero value.
**Formalization:** The same internal graph supplies the summands in both sums. -/
theorem ennOrdinalPartialSum_eq (f n : V) : ennOrdinalPartialSum f n = ennPartialSum f n := by
  classical
  by_cases hn : n ∈ˢ (omega : V)
  · refine natural_induction (fun m => ennOrdinalPartialSum f m = ennPartialSum f m) ?_ ?_ hn
    · rw [ennOrdinalPartialSum_zero, ennPartialSum_zero, realOrdinalZero_eq]
    · intro m hm ih
      rw [ennOrdinalPartialSum_succ f hm, ennPartialSum_succ f hm, ih, ennOrdinalAdd_eq]
  · rw [ennOrdinalPartialSum, ennPartialSum, ite_eq_right hn, ite_eq_right hn, realOrdinalZero_eq]

/-- **Source:** Jech, Chapter 4, countable measure sums, pp. 42, 44.
**Statement:** Ordinal extended series agree exactly with the earlier series.
**Proof:** Their indexed partial-sum families agree, so their suprema agree.
**Formalization:** The comparison preserves the internal sum and covers infinite values. -/
theorem ennOrdinalSum_eq (f : V) : ennOrdinalSum f = ennSum f := by
  unfold ennOrdinalSum ennSum
  rw [show ennOrdinalPartialSum f = ennPartialSum f from funext (ennOrdinalPartialSum_eq f), ennOrdinalSup_eq]

/-- **Source:** Jech, Chapter 4, countable measure sums, pp. 42, 44.
**Statement:** Coordinatewise addition of two extended sequences agrees
in their two presentations.
**Proof:** The graphs on omega use identical assignments by equality of extended addition.
**Formalization:** Equality includes all pairs of the resulting graph. -/
theorem ennOrdinalSequenceAdd_eq (f g : V) : ennOrdinalSequenceAdd f g = ennSequenceAdd f g := by
  unfold ennOrdinalSequenceAdd ennSequenceAdd
  exact congrArg (graph omega) (funext fun i => ennOrdinalAdd_eq (value f i) (value g i))

/-- **Source:** Jech, Chapter 4, isolating one term in a countable sum, pp. 42, 44.
**Statement:** Deleting a term from an ordinal extended sequence gives the
same graph as in the earlier presentation.
**Proof:** Both assignments retain the original term elsewhere and take the
same zero at the deleted index.
**Formalization:** The whole omega-domain function graph is equal. -/
theorem ennOrdinalErase_eq (f j : V) : ennOrdinalErase f j = ennErase f j := by
  unfold ennOrdinalErase ennErase
  rw [realOrdinalZero_eq]

/-- **Source:** Jech, Chapter 4, isolating one term in a countable sum, pp. 42, 44.
**Statement:** The sequence supported at one index is preserved across the two extended cut presentations.
**Proof:** Both functions retain the indicated value and use equal zeros at the other indices.
**Formalization:** The comparison is equality of the actual graphs. -/
theorem ennOrdinalSpike_eq (j a : V) : ennOrdinalSpike j a = ennSpike j a := by
  unfold ennOrdinalSpike ennSpike
  rw [realOrdinalZero_eq]

end Jech.Chapter04
