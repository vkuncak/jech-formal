import Jech.Chapter04.ExtendedOrdinalNonnegative
import Jech.Chapter04.ExtendedNonnegative
import Jech.Chapter04.RealOrdinalCutsBridge

/-!
# Comparison of extended nonnegative cut operations

The ordinal rational cuts and the earlier cuts have the same carrier,
zero and addition. Adjoining the rational carrier as infinity and
taking unions or bounded lower-bound suprema preserve those exact
equalities.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, infinite measure values, pp. 42, 44.
**Statement:** The two infinite cuts are the same set.
**Proof:** Their rational carriers agree.
**Formalization:** Infinity in either construction is the whole rational carrier. -/
theorem ennOrdinalTop_eq : (ennOrdinalTop : V) = ennTop :=
  rationalOrdinalSet_eq_rationalSet

/-- **Source:** Jech, Chapter 4, finite and infinite measure values, pp. 42, 44.
**Statement:** The extended nonnegative carriers are equal.
**Proof:** The zero and finite cut carriers agree, and the adjoined
infinite cuts also agree.
**Formalization:** The equality compares the original and ordinal subsets as sets. -/
theorem ennOrdinalSet_eq : (ennOrdinalSet : V) = ennrealSet := by
  unfold ennOrdinalSet ennrealSet
  rw [realOrdinalSet_eq_realSet, realOrdinalZero_eq, ennOrdinalTop_eq]

/-- **Source:** Jech, Chapter 4, addition of measure values, pp. 42, 44.
**Statement:** The two extended additions agree on their actual outputs.
**Proof:** They use the two equal real cut addition formulas.
**Formalization:** The equality holds on arbitrary inputs, including infinity. -/
theorem ennOrdinalAdd_eq (a b : V) : ennOrdinalAdd a b = ennAdd a b :=
  realOrdinalAdd_eq a b

/-- **Source:** Jech, Chapter 4, suprema of measure values, pp. 42, 44.
**Statement:** The two extended suprema are the same set.
**Proof:** Each construction adjoins the same zero cut to the same union.
**Formalization:** The equality also holds on the empty family. -/
theorem ennOrdinalSup_eq (S : V) : ennOrdinalSup S = ennSup S := by
  unfold ennOrdinalSup ennSup
  rw [realOrdinalZero_eq]

/-- **Source:** Jech, Chapter 4, infima of measure values, pp. 42, 44.
**Statement:** The two extended infima are the same set.
**Proof:** The two carriers give the same family of common lower
bounds, and the suprema of that family agree.
**Formalization:** The construction includes the infimum of the empty family. -/
theorem ennOrdinalInf_eq (S : V) : ennOrdinalInf S = ennInf S := by
  unfold ennOrdinalInf ennInf
  rw [ennOrdinalSet_eq, ennOrdinalSup_eq]

end Jech.Chapter04
