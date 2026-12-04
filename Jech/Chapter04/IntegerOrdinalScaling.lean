import Jech.Chapter04.RationalOrdinalArithmetic
import Jech.Chapter02.FiniteOrdinalMultiplication

/-!
# Magnitudes of scaled integer codes

A tagged integer has one nonzero magnitude at most. Multiplication
by a nonnegative code scales each magnitude by the same finite ordinal.
A prescribed finite magnitude can be given the sign tag of an existing
integer, with the unique nonnegative tag used for zero.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, integer codes for the rational field, pp. 37–39.
**Statement:** The positive and negative magnitudes determine an integer code.
**Proof:** In a given tag the corresponding magnitude determines the index.
Different tags disagree on the negative magnitude.
**Formalization:** This establishes equality of the original tagged sets. -/
theorem integerOrdinalParts_injective {x y : V} (hx : x ∈ˢ integerSet) (hy : y ∈ˢ integerSet)
    (hp : integerPositiveOrdinal x = integerPositiveOrdinal y)
    (hn : integerNegativeOrdinal x = integerNegativeOrdinal y) : x = y := by
  rcases mem_cardinalSumCarrier.mp hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
    rcases mem_cardinalSumCarrier.mp hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
  · exact congrArg sumLeft ((integerOrdinalParts_left a).1.symm.trans
      (hp.trans (integerOrdinalParts_left b).1))
  · rw [(integerOrdinalParts_left a).2, (integerOrdinalParts_right b).2] at hn
    exact (ne_empty_of_mem (self_mem_vsucc b) hn.symm).elim
  · rw [(integerOrdinalParts_right a).2, (integerOrdinalParts_left b).2] at hn
    exact (ne_empty_of_mem (self_mem_vsucc a) hn).elim
  · rw [(integerOrdinalParts_right a).2, (integerOrdinalParts_right b).2] at hn
    exact congrArg sumRight (by simpa only [(ordinal_natural ha).union_succ,
      (ordinal_natural hb).union_succ] using congrArg sUnion hn)

private theorem finiteOrdinalDifference_zero {n : V} (hn : n ∈ˢ (omega : V)) :
    finiteOrdinalDifference n empty = n := by
  obtain ⟨hd, h⟩ := finiteOrdinalDifference_spec hn empty_mem_omega (empty_subset n)
  rwa [ordinalAdd_zero_left (ordinal_natural hd)] at h

private theorem unsignedDifference {n : V} (hn : n ∈ˢ (omega : V)) :
    integerOfOrdinalDifference n empty = sumLeft n := by
  rw [integerOfOrdinalDifference_nonnegative (empty_subset n), finiteOrdinalDifference_zero hn]

private theorem negativeDifference_parts {n : V} (hn : n ∈ˢ (omega : V)) :
    integerPositiveOrdinal (integerOfOrdinalDifference empty n) = empty ∧
      integerNegativeOrdinal (integerOfOrdinalDifference empty n) = n := by
  by_cases hz : n = empty
  · subst n
    rw [unsignedDifference empty_mem_omega]
    exact integerOrdinalParts_left empty
  · have hnot : ¬ n ⊆ˢ empty := fun h => hz (Subset.antisymm h (empty_subset _))
    obtain ⟨i, hi, he⟩ := natural_is_successor hn hz
    rw [integerOfOrdinalDifference_negative hnot, finiteOrdinalDifference_zero hn, he,
      (ordinal_natural hi).union_succ]
    exact integerOrdinalParts_right i

/-- **Source:** Jech, Chapter 4, rational number prerequisite, pp. 37–39.
**Statement:** Multiplying a tagged integer on the left by a nonnegative
code multiplies both of its magnitudes by the left factor.
**Proof:** The nonnegative left factor has zero negative part. Normalize
the remaining difference on each possible tag of the other factor.
**Formalization:** Magnitudes are multiplied as internal finite ordinals. -/
theorem integerOrdinalParts_nat_mul {x n : V} (hx : x ∈ˢ integerSet) (hn : n ∈ˢ (omega : V)) :
    integerPositiveOrdinal (integerOrdinalMul (sumLeft n) x) = ordinalMul n (integerPositiveOrdinal x) ∧
      integerNegativeOrdinal (integerOrdinalMul (sumLeft n) x) = ordinalMul n (integerNegativeOrdinal x) := by
  rcases mem_cardinalSumCarrier.mp hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · simp only [integerOrdinalMul, (integerOrdinalParts_left n).1, (integerOrdinalParts_left n).2,
      (integerOrdinalParts_left a).1, (integerOrdinalParts_left a).2, ordinalMul_zero,
      ordinalMul_zero_left (ordinal_natural ha), ordinalAdd_zero]
    rw [unsignedDifference (ordinalMul_mem_omega hn ha)]
    exact integerOrdinalParts_left _
  · simp only [integerOrdinalMul, (integerOrdinalParts_left n).1, (integerOrdinalParts_left n).2,
      (integerOrdinalParts_right a).1, (integerOrdinalParts_right a).2, ordinalMul_zero,
      ordinalMul_zero_left (ordinal_natural (vsucc_mem_omega ha)), ordinalAdd_zero]
    exact negativeDifference_parts (ordinalMul_mem_omega hn (vsucc_mem_omega ha))

/-- **Source:** Jech, Chapter 4, rational number prerequisite, pp. 37–39.
**Statement:** Multiplying a tagged integer on the right by a nonnegative
code scales each of its two ordinal magnitudes.
**Proof:** Expand the product of differences and use commutativity of
finite ordinal multiplication on the nonzero term.
**Formalization:** The conclusion describes the actual normalized integer code. -/
theorem integerOrdinalParts_mul_nat {x n : V} (hx : x ∈ˢ integerSet) (hn : n ∈ˢ (omega : V)) :
    integerPositiveOrdinal (integerOrdinalMul x (sumLeft n)) = ordinalMul n (integerPositiveOrdinal x) ∧
      integerNegativeOrdinal (integerOrdinalMul x (sumLeft n)) = ordinalMul n (integerNegativeOrdinal x) := by
  obtain ⟨hP, hN⟩ := integerOrdinalParts_mem hx
  have he : integerOrdinalMul x (sumLeft n) = integerOrdinalMul (sumLeft n) x := by
    simp only [integerOrdinalMul, (integerOrdinalParts_left n).1, (integerOrdinalParts_left n).2,
      ordinalMul_zero, ordinalMul_zero_left (ordinal_natural hN), ordinalMul_zero_left (ordinal_natural hP),
      ordinalAdd_zero, ordinalMul_comm_finite hP hn, ordinalMul_comm_finite hN hn,
      ordinalAdd_zero_left (ordinal_natural (ordinalMul_mem_omega hn hN))]
  rw [he]
  exact integerOrdinalParts_nat_mul hx hn

/-- **Source:** Jech, Chapter 4, rational number prerequisite, pp. 37–39.
**Statement:** Multiplying an integer by a nonnegative ordinal on the left
scales its absolute magnitude by that ordinal.
**Proof:** Add the scaled parts and factor out their common scalar.
**Formalization:** The product and absolute magnitude remain finite ordinals. -/
theorem integerAbsoluteOrdinal_nat_mul {x n : V} (hx : x ∈ˢ integerSet) (hn : n ∈ˢ (omega : V)) :
    integerAbsoluteOrdinal (integerOrdinalMul (sumLeft n) x) = ordinalMul n (integerAbsoluteOrdinal x) := by
  obtain ⟨hp, hm⟩ := integerOrdinalParts_nat_mul hx hn
  rw [integerAbsoluteOrdinal, integerAbsoluteOrdinal, hp, hm,
    ordinalMul_add (ordinal_natural hn) (ordinal_natural (integerOrdinalParts_mem hx).1)
      (ordinal_natural (integerOrdinalParts_mem hx).2)]

/-- **Source:** Jech, Chapter 4, rational number prerequisite, pp. 37–39.
**Statement:** Multiplying an integer by a nonnegative ordinal on the right
scales its absolute magnitude by that ordinal.
**Proof:** Add the scaled parts and factor out their common scalar.
**Formalization:** This is the magnitude equation for the actual normalized product. -/
theorem integerAbsoluteOrdinal_mul_nat {x n : V} (hx : x ∈ˢ integerSet) (hn : n ∈ˢ (omega : V)) :
    integerAbsoluteOrdinal (integerOrdinalMul x (sumLeft n)) = ordinalMul n (integerAbsoluteOrdinal x) := by
  obtain ⟨hp, hm⟩ := integerOrdinalParts_mul_nat hx hn
  rw [integerAbsoluteOrdinal, integerAbsoluteOrdinal, hp, hm,
    ordinalMul_add (ordinal_natural hn) (ordinal_natural (integerOrdinalParts_mem hx).1)
      (ordinal_natural (integerOrdinalParts_mem hx).2)]

/-- **Source:** Jech, Chapter 4, reduced fractions, pp. 37–39.
**Definition:** Give a finite magnitude the sign of an integer code, with
zero always taking the nonnegative tag.
**Rationale:** A reduced numerator keeps the sign of the original fraction.
**Formalization:** A positive negative magnitude is represented by its internal predecessor. -/
noncomputable def integerOrdinalWithMagnitude (x m : V) : V := by
  classical
  exact if pairFirst x = empty ∨ m = empty then sumLeft m else sumRight (sUnion m)

/-- **Source:** Jech, Chapter 4, reduced fractions, pp. 37–39.
**Statement:** The prescribed magnitude has a valid integer code.
**Proof:** The nonnegative tag takes every finite ordinal. A negative
nonzero magnitude has a finite predecessor.
**Formalization:** This gives membership of the resulting tagged set. -/
theorem integerOrdinalWithMagnitude_mem {x m : V} (hm : m ∈ˢ (omega : V)) :
    integerOrdinalWithMagnitude x m ∈ˢ integerSet := by
  classical
  unfold integerOrdinalWithMagnitude
  split
  · exact sumLeft_mem hm
  · rename_i h
    obtain ⟨i, hi, he⟩ := natural_is_successor hm (fun hz => h (Or.inr hz))
    rw [he, (ordinal_natural hi).union_succ]
    exact sumRight_mem hi

/-- **Source:** Jech, Chapter 4, reduced fractions, pp. 37–39.
**Statement:** Changing the magnitude of a nonnegative code leaves the
nonnegative tag and sets the positive magnitude to the prescribed ordinal.
**Proof:** Read the tag and apply the magnitude formulas on that tag.
**Formalization:** The new code and both parts are identified as sets. -/
theorem integerOrdinalWithMagnitude_left (a m : V) :
    integerOrdinalWithMagnitude (sumLeft a) m = sumLeft m := by
  classical
  rw [integerOrdinalWithMagnitude, ite_eq_left (Or.inl (show pairFirst (sumLeft a) = empty from
    pairFirst_kpair empty a))]

/-- **Source:** Jech, Chapter 4, reduced fractions, pp. 37–39.
**Statement:** Giving a negative code a nonzero finite magnitude keeps
the negative tag with the predecessor of that magnitude.
**Proof:** The sign tag differs from zero and the given magnitude is nonzero.
**Formalization:** The predecessor is the union of the ordinal magnitude. -/
theorem integerOrdinalWithMagnitude_right (a : V) {m : V} (hm : m ≠ empty) :
    integerOrdinalWithMagnitude (sumRight a) m = sumRight (sUnion m) := by
  classical
  have htag : pairFirst (sumRight a) ≠ empty := by
    rw [sumRight, pairFirst_kpair]
    exact ne_empty_of_mem (self_mem_vsucc empty)
  rw [integerOrdinalWithMagnitude, ite_eq_right (fun h => h.elim htag hm)]

/-- **Source:** Jech, Chapter 4, reduced fractions, pp. 37–39.
**Statement:** The new integer has exactly the indicated absolute magnitude.
**Proof:** A nonnegative code has zero negative part. A negative code has
zero positive part and negative part equal to the successor of its index.
**Formalization:** The magnitude is evaluated using internal ordinal addition. -/
theorem integerOrdinalWithMagnitude_absolute {x m : V} (hm : m ∈ˢ (omega : V)) :
    integerAbsoluteOrdinal (integerOrdinalWithMagnitude x m) = m := by
  classical
  rw [integerOrdinalWithMagnitude]
  split
  · rw [integerAbsoluteOrdinal, (integerOrdinalParts_left m).1, (integerOrdinalParts_left m).2,
      ordinalAdd_zero]
  · rename_i h
    obtain ⟨i, hi, he⟩ := natural_is_successor hm (fun hz => h (Or.inr hz))
    rw [he, (ordinal_natural hi).union_succ, integerAbsoluteOrdinal,
      (integerOrdinalParts_right i).1, (integerOrdinalParts_right i).2,
      ordinalAdd_zero_left (ordinal_natural (vsucc_mem_omega hi))]

/-- **Source:** Jech, Chapter 4, reduced fractions, pp. 37–39.
**Statement:** The prescribed magnitude preserves the sign tag if a negative
original is assigned a nonzero magnitude.
**Proof:** A nonnegative original always takes the nonnegative branch.
The nonzero condition keeps the negative tag in the other branch.
**Formalization:** Sign is equality of the first coordinates of the tagged sets. -/
theorem integerOrdinalWithMagnitude_sameSign {x m : V} (hx : x ∈ˢ integerSet)
    (hm : pairFirst x ≠ empty → m ≠ empty) :
    pairFirst (integerOrdinalWithMagnitude x m) = pairFirst x := by
  rcases mem_cardinalSumCarrier.mp hx with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩
  · rw [integerOrdinalWithMagnitude_left, sumLeft, sumLeft, pairFirst_kpair, pairFirst_kpair]
  · have htag : pairFirst (sumRight a) ≠ empty := by
      rw [sumRight, pairFirst_kpair]
      exact ne_empty_of_mem (self_mem_vsucc empty)
    rw [integerOrdinalWithMagnitude_right a (hm htag), sumRight, sumRight,
      pairFirst_kpair, pairFirst_kpair]

/-- **Source:** Jech, Chapter 4, rational number prerequisite, pp. 37–39.
**Statement:** A nonnegative tag has absolute magnitude equal to its index.
**Proof:** Its negative part is zero and its positive part is the index.
**Formalization:** The conclusion is equality of internal ordinals. -/
theorem integerAbsoluteOrdinal_left (a : V) : integerAbsoluteOrdinal (sumLeft a) = a := by
  rw [integerAbsoluteOrdinal, (integerOrdinalParts_left a).1, (integerOrdinalParts_left a).2,
    ordinalAdd_zero]

/-- **Source:** Jech, Chapter 4, rational number prerequisite, pp. 37–39.
**Statement:** A negative tag has absolute magnitude equal to the successor of its index.
**Proof:** Its positive part is zero and its negative part is that successor.
**Formalization:** Finite ordinalhood justifies adding zero on the left. -/
theorem integerAbsoluteOrdinal_right {a : V} (ha : a ∈ˢ (omega : V)) :
    integerAbsoluteOrdinal (sumRight a) = vsucc a := by
  rw [integerAbsoluteOrdinal, (integerOrdinalParts_right a).1, (integerOrdinalParts_right a).2,
    ordinalAdd_zero_left (ordinal_natural (vsucc_mem_omega ha))]

/-- **Source:** Jech, Chapter 4, division by common factors of rational codes, pp. 37–39.
**Statement:** If a magnitude multiplied by a finite ordinal gives the
absolute magnitude of an integer, the corresponding signed code times
that ordinal yields the original integer.
**Proof:** On either sign tag the product scales the indicated nonzero part.
A negative original ensures that the divided magnitude still permits a
negative tag. Equality of parts recovers the original code.
**Formalization:** The divisor and both signed codes are actual sets. -/
theorem integerOrdinalWithMagnitude_mul_nat {x m n : V} (hx : x ∈ˢ integerSet)
    (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V))
    (hscale : ordinalMul n m = integerAbsoluteOrdinal x) :
    integerOrdinalMul (integerOrdinalWithMagnitude x m) (sumLeft n) = x := by
  have hy : integerOrdinalWithMagnitude x m ∈ˢ integerSet := integerOrdinalWithMagnitude_mem hm
  have hparts := integerOrdinalParts_mul_nat hy hn
  have he :
      ordinalMul n (integerPositiveOrdinal (integerOrdinalWithMagnitude x m)) = integerPositiveOrdinal x ∧
      ordinalMul n (integerNegativeOrdinal (integerOrdinalWithMagnitude x m)) = integerNegativeOrdinal x := by
    rcases mem_cardinalSumCarrier.mp hx with ⟨a, _, rfl⟩ | ⟨a, ha, rfl⟩
    · rw [integerAbsoluteOrdinal_left] at hscale
      rw [integerOrdinalWithMagnitude_left, (integerOrdinalParts_left m).1,
        (integerOrdinalParts_left m).2, (integerOrdinalParts_left a).1, (integerOrdinalParts_left a).2,
        ordinalMul_zero]
      exact ⟨hscale, rfl⟩
    · rw [integerAbsoluteOrdinal_right ha] at hscale
      have hmne : m ≠ empty := by
        intro he
        rw [he, ordinalMul_zero] at hscale
        exact ne_empty_of_mem (self_mem_vsucc a) hscale.symm
      obtain ⟨i, hi, hmi⟩ := natural_is_successor hm hmne
      rw [integerOrdinalWithMagnitude_right a hmne, hmi, (ordinal_natural hi).union_succ,
        (integerOrdinalParts_right i).1, (integerOrdinalParts_right i).2,
        (integerOrdinalParts_right a).1, (integerOrdinalParts_right a).2, ordinalMul_zero]
      exact ⟨rfl, hmi ▸ hscale⟩
  exact integerOrdinalParts_injective (integerOrdinalMul_mem hy (sumLeft_mem hn)) hx
    (hparts.1.trans he.1) (hparts.2.trans he.2)

/-- **Source:** Jech, Chapter 4, integer negation in rational arithmetic, pp. 37–39.
**Statement:** Negation exchanges the two ordinal magnitudes of a tagged integer.
**Proof:** On either sign tag, one part is zero. The reversed difference
normalizes with just the other part.
**Formalization:** The identities include the canonical nonnegative zero. -/
theorem integerOrdinalNeg_parts {x : V} (hx : x ∈ˢ integerSet) :
    integerPositiveOrdinal (integerOrdinalNeg x) = integerNegativeOrdinal x ∧
      integerNegativeOrdinal (integerOrdinalNeg x) = integerPositiveOrdinal x := by
  rcases mem_cardinalSumCarrier.mp hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · rw [integerOrdinalNeg, (integerOrdinalParts_left a).1, (integerOrdinalParts_left a).2]
    exact negativeDifference_parts ha
  · rw [integerOrdinalNeg, (integerOrdinalParts_right a).1, (integerOrdinalParts_right a).2,
      unsignedDifference (vsucc_mem_omega ha)]
    exact integerOrdinalParts_left _

/-- **Source:** Jech, Chapter 4, integer negation in rational arithmetic, pp. 37–39.
**Statement:** Negation leaves the absolute magnitude unchanged.
**Proof:** The two parts are exchanged and finite ordinal addition commutes.
**Formalization:** The two magnitudes are internal ordinals. -/
theorem integerAbsoluteOrdinal_neg {x : V} (hx : x ∈ˢ integerSet) :
    integerAbsoluteOrdinal (integerOrdinalNeg x) = integerAbsoluteOrdinal x := by
  obtain ⟨hp, hn⟩ := integerOrdinalNeg_parts hx
  obtain ⟨hpω, hnω⟩ := integerOrdinalParts_mem hx
  rw [integerAbsoluteOrdinal, integerAbsoluteOrdinal, hp, hn, ordinalAdd_comm_finite hnω hpω]

/-- **Source:** Jech, Chapter 4, zero numerator in rational arithmetic, pp. 37–39.
**Statement:** An integer code has zero absolute magnitude exactly when it is
the canonical zero code.
**Proof:** A nonnegative tag has magnitude equal to its index, while a negative
tag has a nonempty successor magnitude.
**Formalization:** This characterizes equality to the tagged empty ordinal. -/
theorem integerAbsoluteOrdinal_eq_empty_iff {x : V} (hx : x ∈ˢ integerSet) :
    integerAbsoluteOrdinal x = empty ↔ x = sumLeft empty := by
  constructor
  · intro h
    rcases mem_cardinalSumCarrier.mp hx with ⟨a, _, rfl⟩ | ⟨a, ha, rfl⟩
    · rw [integerAbsoluteOrdinal_left] at h
      exact congrArg sumLeft h
    · rw [integerAbsoluteOrdinal_right ha] at h
      exact (vsucc_ne_empty a h).elim
  · rintro rfl
    exact integerAbsoluteOrdinal_left empty

/-- **Source:** Jech, Chapter 4, sign of the numerator in rational arithmetic, pp. 37–39.
**Statement:** An integer code is strictly negative precisely when its
negative magnitude is nonzero.
**Proof:** Comparing with zero reduces to membership of the positive
magnitude in the negative magnitude. The two possible tags give the criterion.
**Formalization:** Strict negativity is the internal ordinal comparison. -/
theorem integerOrdinalLT_zero_iff_negative {x : V} (hx : x ∈ˢ integerSet) :
    IntegerOrdinalLT x (sumLeft empty) ↔ integerNegativeOrdinal x ≠ empty := by
  rw [IntegerOrdinalLT, (integerOrdinalParts_left (empty : V)).1,
    (integerOrdinalParts_left (empty : V)).2, ordinalAdd_zero,
    ordinalAdd_zero_left (ordinal_natural (integerOrdinalParts_mem hx).2)]
  rcases mem_cardinalSumCarrier.mp hx with ⟨a, _, rfl⟩ | ⟨a, ha, rfl⟩
  · rw [(integerOrdinalParts_left a).1, (integerOrdinalParts_left a).2]
    exact ⟨fun h => (not_mem_empty a h).elim, fun h => (h rfl).elim⟩
  · rw [(integerOrdinalParts_right a).1, (integerOrdinalParts_right a).2]
    exact (ordinal_natural (vsucc_mem_omega ha)).zero_mem_iff

/-- **Source:** Jech, Chapter 4, sign of the numerator in rational arithmetic, pp. 37–39.
**Statement:** An integer code is strictly positive precisely when its
positive magnitude is nonzero.
**Proof:** Comparing zero with the integer gives membership of the negative
magnitude in the positive magnitude. Evaluate on each tag.
**Formalization:** The conclusion concerns two ordinal magnitudes in the same set universe. -/
theorem integerOrdinal_zero_lt_iff_positive {x : V} (hx : x ∈ˢ integerSet) :
    IntegerOrdinalLT (sumLeft empty) x ↔ integerPositiveOrdinal x ≠ empty := by
  rw [IntegerOrdinalLT, (integerOrdinalParts_left (empty : V)).1,
    (integerOrdinalParts_left (empty : V)).2, ordinalAdd_zero,
    ordinalAdd_zero_left (ordinal_natural (integerOrdinalParts_mem hx).2)]
  rcases mem_cardinalSumCarrier.mp hx with ⟨a, ha, rfl⟩ | ⟨a, _, rfl⟩
  · rw [(integerOrdinalParts_left a).1, (integerOrdinalParts_left a).2]
    exact (ordinal_natural ha).zero_mem_iff
  · rw [(integerOrdinalParts_right a).1, (integerOrdinalParts_right a).2]
    exact ⟨fun h => (not_mem_empty _ h).elim, fun h => (h rfl).elim⟩

/-- **Source:** Jech, Chapter 4, sign of the numerator in rational arithmetic, pp. 37–39.
**Statement:** Ordering a tagged integer below zero is equivalent to its
having the negative tag.
**Proof:** The negative tag gives a nonzero negative magnitude, and the
nonnegative tag gives zero negative magnitude.
**Formalization:** The first coordinate of the tagged code records the sign. -/
theorem integerOrdinalLT_zero_iff_tag {x : V} (hx : x ∈ˢ integerSet) :
    IntegerOrdinalLT x (sumLeft empty) ↔ pairFirst x ≠ empty := by
  rw [integerOrdinalLT_zero_iff_negative hx]
  rcases mem_cardinalSumCarrier.mp hx with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩
  · rw [(integerOrdinalParts_left a).2, sumLeft, pairFirst_kpair]
  · rw [(integerOrdinalParts_right a).2, sumRight, pairFirst_kpair]
    exact ⟨fun _ => vsucc_ne_empty _, fun _ => vsucc_ne_empty _⟩

open Classical in
/-- **Source:** Jech, Chapter 4, reciprocal of a rational numerator, pp. 37–39.
**Statement:** Assigning a finite magnitude with the sign of an integer is
equivalent to negating its nonnegative code exactly when the integer is negative.
**Proof:** The sign test reads the tag. For a negative original the
normalization of zero minus the magnitude gives the same new code.
**Formalization:** The order test and the tagged code are internal. -/
theorem integerOrdinalWithMagnitude_sign {x m : V} (hx : x ∈ˢ integerSet)
    (hm : m ∈ˢ (omega : V)) :
    integerOrdinalWithMagnitude x m =
      (if IntegerOrdinalLT x (sumLeft empty) then integerOrdinalNeg (sumLeft m) else sumLeft m) := by
  classical
  rcases mem_cardinalSumCarrier.mp hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · have hnon : ¬ IntegerOrdinalLT (sumLeft a) (sumLeft empty) := by
      rw [integerOrdinalLT_zero_iff_negative (sumLeft_mem ha), (integerOrdinalParts_left a).2]
      exact fun h => h rfl
    rw [ite_eq_right hnon, integerOrdinalWithMagnitude_left]
  · have hneg : IntegerOrdinalLT (sumRight a) (sumLeft empty) :=
      (integerOrdinalLT_zero_iff_negative (sumRight_mem ha)).mpr
        ((integerOrdinalParts_right a).2.symm ▸ vsucc_ne_empty a)
    rw [ite_eq_left hneg, integerOrdinalNeg, (integerOrdinalParts_left m).1,
      (integerOrdinalParts_left m).2]
    by_cases hz : m = empty
    · rw [hz, unsignedDifference empty_mem_omega, integerOrdinalWithMagnitude,
        ite_eq_left (Or.inr rfl)]
    · have hnot : ¬ m ⊆ˢ empty := fun h => hz (Subset.antisymm h (empty_subset _))
      rw [integerOrdinalWithMagnitude_right a hz, integerOfOrdinalDifference_negative hnot,
        finiteOrdinalDifference_zero hm]

end Jech.Chapter04
