import Jech.Chapter04.IntegerOrdinalArithmetic
import Jech.Chapter02.ArithmeticExercises

/-!
# Comparing the two integer arithmetic presentations

Decoding the two finite magnitudes of a tagged integer and subtracting
recovers its former integer value. The unique ordinal remainder yields
the normalization law. This identifies both arithmetic presentations
on the same internal carrier.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem vnat_subset_of_le {a b : Nat} (h : a ≤ b) : (vnat a : V) ⊆ˢ (vnat b : V) := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := mem_finiteOrdinal_iff.mp hx
  exact finiteOrdinal_mem_iff.mpr (Nat.lt_of_lt_of_le hk h)

private theorem naturalValue_ordinalAdd {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    naturalValue (ordinalAdd a b) = naturalValue a + naturalValue b := by
  obtain ⟨m, rfl⟩ := mem_omega_iff.mp ha
  obtain ⟨n, rfl⟩ := mem_omega_iff.mp hb
  rw [ordinalAdd_vnat, naturalValue_vnat, naturalValue_vnat, naturalValue_vnat]

private theorem naturalValue_ordinalMul {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    naturalValue (ordinalMul a b) = naturalValue a * naturalValue b := by
  obtain ⟨m, rfl⟩ := mem_omega_iff.mp ha
  obtain ⟨n, rfl⟩ := mem_omega_iff.mp hb
  rw [ordinalMul_vnat, naturalValue_vnat, naturalValue_vnat, naturalValue_vnat]

private theorem finiteOrdinal_lt_iff {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    a ∈ˢ b ↔ naturalValue a < naturalValue b := by
  obtain ⟨m, rfl⟩ := mem_omega_iff.mp ha
  obtain ⟨n, rfl⟩ := mem_omega_iff.mp hb
  rw [naturalValue_vnat, naturalValue_vnat]
  exact finiteOrdinal_mem_iff

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Statement:** The decoded signed difference of the two finite parts is the original integer value.
**Proof:** Read the first tag as a nonnegative index and the second tag as a negative successor.
**Formalization:** Lean's integer type occurs only in the comparison of the two presentations. -/
theorem integerValue_ordinalParts {x : V} (hx : x ∈ˢ (integerSet : V)) :
    integerValue x = (naturalValue (integerPositiveOrdinal x) : Int) - naturalValue (integerNegativeOrdinal x) := by
  obtain ⟨z, rfl⟩ := mem_integerSet.mp hx
  rw [integerValue_code]
  cases z with
  | ofNat k =>
    change Int.ofNat k = (naturalValue (integerPositiveOrdinal (sumLeft (vnat k : V))) : Int) -
      naturalValue (integerNegativeOrdinal (sumLeft (vnat k : V)))
    rw [(integerOrdinalParts_left _).1, (integerOrdinalParts_left _).2, naturalValue_vnat,
      show naturalValue (empty : V) = 0 from naturalValue_vnat 0]
    change (k : Int) = (k : Int) - 0
    omega
  | negSucc k =>
    change Int.negSucc k = (naturalValue (integerPositiveOrdinal (sumRight (vnat k : V))) : Int) -
      naturalValue (integerNegativeOrdinal (sumRight (vnat k : V)))
    rw [(integerOrdinalParts_right _).1, (integerOrdinalParts_right _).2,
      show naturalValue (empty : V) = 0 from naturalValue_vnat 0,
      show naturalValue (vsucc (vnat k : V)) = k + 1 from naturalValue_vnat (k + 1)]
    omega

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Statement:** The ordinal normalization of two magnitudes decodes to their signed difference.
**Proof:** Use the unique ordinal remainder equation and the exact comparison of finite sums.
**Formalization:** The sign branch uses the original tags, including the stored predecessor of a negative magnitude. -/
theorem integerValue_ofOrdinalDifference {p n : V} (hp : p ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) :
    integerValue (integerOfOrdinalDifference p n) = (naturalValue p : Int) - naturalValue n := by
  obtain ⟨a, rfl⟩ := mem_omega_iff.mp hp
  obtain ⟨b, rfl⟩ := mem_omega_iff.mp hn
  by_cases h : b ≤ a
  · have hsub : (vnat b : V) ⊆ˢ vnat a := vnat_subset_of_le h
    obtain ⟨hrem, he⟩ := finiteOrdinalDifference_spec (vnat_mem_omega a) (vnat_mem_omega b) hsub
    obtain ⟨d, hd⟩ := mem_omega_iff.mp hrem
    rw [hd, ordinalAdd_vnat] at he
    have he' := finiteOrdinal_eq_iff.mp he
    rw [integerOfOrdinalDifference_nonnegative hsub, hd, naturalValue_vnat, naturalValue_vnat]
    change integerValue (integerCode (Int.ofNat d) : V) = _
    rw [integerValue_code]
    change (d : Int) = (a : Int) - (b : Int)
    omega
  · have hlt : a < b := Nat.lt_of_not_ge h
    have hsub : (vnat a : V) ⊆ˢ vnat b := vnat_subset_of_le (Nat.le_of_lt hlt)
    have hnsub : ¬ (vnat b : V) ⊆ˢ vnat a := by
      intro hnsub
      exact not_mem_self (vnat a : V) (hnsub (vnat a) (finiteOrdinal_mem_iff.mpr hlt))
    obtain ⟨hrem, he⟩ := finiteOrdinalDifference_spec (vnat_mem_omega b) (vnat_mem_omega a) hsub
    obtain ⟨d, hd⟩ := mem_omega_iff.mp hrem
    rw [hd, ordinalAdd_vnat] at he
    have he' := finiteOrdinal_eq_iff.mp he
    cases d with
    | zero => omega
    | succ d =>
      have hsucc : finiteOrdinalDifference (vnat b : V) (vnat a) = vsucc (vnat d) := hd
      rw [integerOfOrdinalDifference_negative hnsub, hsucc, (ordinal_natural (vnat_mem_omega d)).union_succ,
        naturalValue_vnat, naturalValue_vnat]
      change integerValue (integerCode (Int.negSucc d) : V) = _
      rw [integerValue_code]
      omega

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Statement:** Ordinal addition agrees with the earlier integer addition on the same codes.
**Proof:** Decode the sum of positive parts and sum of negative parts, then use signed addition.
**Formalization:** Injectivity of decoding on carrier members establishes equality of the output sets. -/
theorem integerOrdinalAdd_eq {x y : V} (hx : x ∈ˢ (integerSet : V)) (hy : y ∈ˢ (integerSet : V)) :
    integerOrdinalAdd x y = integerAdd x y := by
  have ⟨hp, hn⟩ := integerOrdinalParts_mem hx
  have ⟨hq, hm⟩ := integerOrdinalParts_mem hy
  apply integerValue_injective (integerOrdinalAdd_mem hx hy) (integer_arithmetic_closed x y).2.2.1
  rw [show integerValue (integerAdd x y) = integerValue x + integerValue y from integerValue_code _,
    integerOrdinalAdd, integerValue_ofOrdinalDifference (ordinalAdd_mem_omega hp hq) (ordinalAdd_mem_omega hn hm),
    naturalValue_ordinalAdd hp hq, naturalValue_ordinalAdd hn hm, integerValue_ordinalParts hx, integerValue_ordinalParts hy]
  omega

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Statement:** Ordinal multiplication agrees with the earlier integer multiplication on the same codes.
**Proof:** Decode the four finite products and use the expansion of a product of differences.
**Formalization:** All four products occur in the existing internal ordinal construction. -/
theorem integerOrdinalMul_eq {x y : V} (hx : x ∈ˢ (integerSet : V)) (hy : y ∈ˢ (integerSet : V)) :
    integerOrdinalMul x y = integerMul x y := by
  have ⟨hp, hn⟩ := integerOrdinalParts_mem hx
  have ⟨hq, hm⟩ := integerOrdinalParts_mem hy
  have hpq := ordinalMul_mem_omega hp hq
  have hnm := ordinalMul_mem_omega hn hm
  have hpm := ordinalMul_mem_omega hp hm
  have hnq := ordinalMul_mem_omega hn hq
  apply integerValue_injective (integerOrdinalMul_mem hx hy) (integer_arithmetic_closed x y).2.2.2.1
  rw [show integerValue (integerMul x y) = integerValue x * integerValue y from integerValue_code _,
    integerOrdinalMul, integerValue_ofOrdinalDifference (ordinalAdd_mem_omega hpq hnm) (ordinalAdd_mem_omega hpm hnq),
    naturalValue_ordinalAdd hpq hnm, naturalValue_ordinalAdd hpm hnq,
    naturalValue_ordinalMul hp hq, naturalValue_ordinalMul hn hm, naturalValue_ordinalMul hp hm,
    naturalValue_ordinalMul hn hq, integerValue_ordinalParts hx, integerValue_ordinalParts hy]
  simp only [← Int.ofNat_add_ofNat, ← Int.ofNat_mul_ofNat, Int.sub_mul, Int.mul_sub]
  omega

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Statement:** Ordinal negation agrees with the earlier integer negation on the same codes.
**Proof:** Swapping the two magnitudes negates their decoded difference.
**Formalization:** The closure and invertibility facts give equality of the resulting internal codes. -/
theorem integerOrdinalNeg_eq {x : V} (hx : x ∈ˢ (integerSet : V)) : integerOrdinalNeg x = integerNeg x := by
  have ⟨hp, hn⟩ := integerOrdinalParts_mem hx
  apply integerValue_injective (integerOrdinalNeg_mem hx) (integer_arithmetic_closed x x).2.2.2.2
  rw [show integerValue (integerNeg x) = -integerValue x from integerValue_code _,
    integerOrdinalNeg, integerValue_ofOrdinalDifference hn hp, integerValue_ordinalParts hx]
  omega

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Statement:** The ordinal order is precisely the earlier integer order on carrier members.
**Proof:** Decode ordinal membership as strict comparison between the two crossed sums.
**Formalization:** Moving the two negative parts back recovers the comparison of signed differences. -/
theorem integerOrdinalLT_iff {x y : V} (hx : x ∈ˢ (integerSet : V)) (hy : y ∈ˢ (integerSet : V)) :
    IntegerOrdinalLT x y ↔ IntegerLT x y := by
  have ⟨hp, hn⟩ := integerOrdinalParts_mem hx
  have ⟨hq, hm⟩ := integerOrdinalParts_mem hy
  rw [IntegerOrdinalLT, finiteOrdinal_lt_iff (ordinalAdd_mem_omega hp hm) (ordinalAdd_mem_omega hq hn),
    naturalValue_ordinalAdd hp hm, naturalValue_ordinalAdd hq hn, IntegerLT,
    integerValue_ordinalParts hx, integerValue_ordinalParts hy]
  omega

end Jech.Chapter04
