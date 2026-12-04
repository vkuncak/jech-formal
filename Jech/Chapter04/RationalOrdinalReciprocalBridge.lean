import Jech.Chapter04.RationalOrdinalArithmeticBridge

/-!
# Negation and reciprocal of ordinal rational codes

Negating a reduced fraction keeps its denominator. Taking the reciprocal
uses the absolute magnitude of the numerator as the new denominator and
moves its sign to the new numerator. These operations agree on each
internal rational with the existing arithmetic. The reciprocal of zero
is the reduced pair with numerator zero and denominator one.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, rational arithmetic, pp. 37–39.
**Statement:** Negating a rational code gives the code of its additive inverse.
**Proof:** Compare the signed numerators by the integer negation bridge
and retain the same denominator.
**Formalization:** The equality includes zero and needs no normalization step. -/
theorem rationalOrdinalNeg_code (p : Rat) :
    rationalOrdinalNeg (rationalCode p : V) = rationalCode (-p) := by
  unfold rationalOrdinalNeg rationalCode
  rw [pairFirst_kpair, pairSecond_kpair, integerOrdinalNeg_eq (integerCode_mem _),
    integerNeg_code, Rat.neg_num, Rat.neg_den]

/-- **Source:** Jech, Chapter 4, rational arithmetic, pp. 37–39.
**Statement:** Taking the reciprocal of a rational code gives the code
of its reciprocal, with zero sent to zero.
**Proof:** A nonzero reduced numerator gives its absolute magnitude as
denominator and its sign times the old denominator as numerator. Compare
these coordinates with the reciprocal and use the normalization bridge.
**Formalization:** The negative sign remains in the numerator. -/
theorem rationalOrdinalInv_code (p : Rat) :
    rationalOrdinalInv (rationalCode p : V) = rationalCode p⁻¹ := by
  classical
  unfold rationalOrdinalInv
  simp only [rationalCode, pairFirst_kpair, pairSecond_kpair, integerAbsoluteOrdinal_code]
  change (if (vnat p.num.natAbs : V) = empty then kpair (sumLeft empty) (vsucc empty)
    else rationalOrdinalNormalize
      (if IntegerOrdinalLT (integerCode p.num) (integerCode 0)
        then integerOrdinalNeg (integerCode (Int.ofNat p.den)) else integerCode (Int.ofNat p.den))
      (vnat p.num.natAbs)) = kpair (integerCode p⁻¹.num) (vnat p⁻¹.den)
  by_cases h0 : p.num = 0
  · simp only [h0, Int.natAbs_zero, Rat.num_inv, Rat.den_inv, Int.sign_zero, Int.zero_mul, ite_true]
    rw [ite_eq_left (show (vnat 0 : V) = empty from rfl)]
    rfl
  have hmag : p.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h0
  have hden : (p⁻¹).den = p.num.natAbs := by rw [Rat.den_inv, ite_eq_right h0]
  have hsign :
      IntegerOrdinalLT (integerCode p.num : V) (integerCode 0) ↔ p.num < 0 :=
    (integerOrdinalLT_iff (integerCode_mem _) (integerCode_mem _)).trans (integerCode_lt_iff _ _)
  have hnum :
      (if IntegerOrdinalLT (integerCode p.num : V) (integerCode 0)
        then integerOrdinalNeg (integerCode (Int.ofNat p.den)) else (integerCode (Int.ofNat p.den) : V))
        = (integerCode (p⁻¹).num : V) := by
    by_cases hneg : p.num < 0
    · rw [ite_eq_left (hsign.mpr hneg), integerOrdinalNeg_eq (integerCode_mem _),
        integerNeg_code, Rat.num_inv, Int.sign_eq_neg_one_of_neg hneg]
      simp
    · have hpos : 0 < p.num := by omega
      rw [ite_eq_right (fun h => hneg (hsign.mp h)), Rat.num_inv, Int.sign_eq_one_of_pos hpos]
      simp
  have hne : (vnat p.num.natAbs : V) ≠ empty := fun h => hmag (vnat_inj h)
  rw [ite_eq_right hne, hnum, ← hden,
    rationalOrdinalNormalize_code _ _ (p⁻¹).den_nz, Rat.normalize_self]
  rfl

/-- **Source:** Jech, Chapter 4, rational arithmetic, pp. 37–39.
**Statement:** The ordinal reciprocal of a reduced signed division is the reduced division with its arguments exchanged.
**Proof:** Apply the code comparison and the reciprocal formula for signed division.
**Formalization:** The comparison allows either signed argument to be negative or zero. -/
theorem rationalOrdinalInv_divInt_code (numerator denominator : Int) :
    rationalOrdinalInv (rationalCode (Rat.divInt numerator denominator) : V) =
      rationalCode (Rat.divInt denominator numerator) := by
  rw [rationalOrdinalInv_code, Rat.inv_divInt]

/-- **Source:** Jech, Chapter 4, rational arithmetic, pp. 37–39.
**Statement:** Ordinal rational negation agrees with the established
negation on the internal rational carrier.
**Proof:** Read the reduced code and apply the two negation comparisons.
**Formalization:** Both operations yield equal sets for every carrier member. -/
theorem rationalOrdinalNeg_eq {p : V} (hp : p ∈ˢ (rationalSet : V)) :
    rationalOrdinalNeg p = rationalNeg p := by
  obtain ⟨q, rfl⟩ := mem_rationalSet.mp hp
  rw [rationalOrdinalNeg_code, rationalNeg_code]

/-- **Source:** Jech, Chapter 4, rational arithmetic, pp. 37–39.
**Statement:** Ordinal rational reciprocal agrees with the established
reciprocal on the internal rational carrier.
**Proof:** Read the reduced code and apply the two reciprocal comparisons.
**Formalization:** This is equality of the actual reduced codes. -/
theorem rationalOrdinalInv_eq {p : V} (hp : p ∈ˢ (rationalSet : V)) :
    rationalOrdinalInv p = rationalInv p := by
  obtain ⟨q, rfl⟩ := mem_rationalSet.mp hp
  rw [rationalOrdinalInv_code, rationalInv_code]

end Jech.Chapter04
