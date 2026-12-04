import Jech.Chapter04.RealOrdinalReciprocalCancellation
import Jech.Chapter04.RealOrdinalPositiveReciprocal
import Jech.Chapter04.RealOrdinalSignedProducts

/-!
# Reciprocals of signed ordinal real cuts

The reciprocal of a positive real was constructed from excluded
positive rationals. For a negative real take the negative of the
positive reciprocal of its opposite. Multiplication by the resulting
reciprocal gives one in both cases. The total operation sends zero
to zero.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

private theorem positive_opposite {x : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (h : CutLT x realOrdinalZero) : CutLT realOrdinalZero (realOrdinalNeg x) := by
  have h' := realOrdinalNeg_lt hx realOrdinalZero_mem h
  rwa [realOrdinalNeg_zero] at h'

/-- **Source:** Jech, Chapter 4, reciprocals in the real field, pp. 37–39.
**Statement:** The total ordinal real reciprocal stays in the ordinal real carrier.
**Proof:** Apply positive reciprocal closure to the real itself or to its opposite, and use the zero equation in the remaining case.
**Formalization:** The proof concerns the constructed cut and the internal linear order. -/
theorem realOrdinalInv_mem {x : V} (hx : x ∈ˢ (realOrdinalSet : V)) :
    realOrdinalInv x ∈ˢ (realOrdinalSet : V) := by
  have hL := dedekindCuts_linearOrder (rationalOrdinalLT_linearOrder (V := V))
  rcases hL.trichotomy realOrdinalZero_mem hx with hpos | hz | hneg
  · rw [realOrdinalInv_of_pos hpos]
    exact realOrdinalPosInv_mem_realOrdinalSet hx hpos
  · rw [← hz, realOrdinalInv_zero]
    exact realOrdinalZero_mem
  · rw [realOrdinalInv_of_neg hneg]
    exact realOrdinalNeg_mem (realOrdinalPosInv_mem_realOrdinalSet (realOrdinalNeg_mem hx) (positive_opposite hx hneg))

/-- **Source:** Jech, Chapter 4, reciprocals in the real field, pp. 37–39.
**Statement:** An ordinal real and its reciprocal belong to the same constructed carrier.
**Proof:** Use closure of the total reciprocal.
**Formalization:** The codomain is the ordinal real carrier. -/
theorem realOrdinalInv_mem_realOrdinalSet {x : V} (hx : x ∈ˢ (realOrdinalSet : V)) :
    realOrdinalInv x ∈ˢ (realOrdinalSet : V) :=
  realOrdinalInv_mem hx

/-- **Source:** Jech, Chapter 4, multiplicative inverses in the real field, pp. 37–39.
**Statement:** An ordinal real other than zero multiplied by its reciprocal is one.
**Proof:** For a positive real use positive reciprocal cancellation. For a negative real move both signs to the same side of the product and cancel them.
**Formalization:** Multiplication and reciprocity are the native cut operations. -/
theorem realOrdinalMul_inv_cancel {x : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hx0 : x ≠ realOrdinalZero) : realOrdinalMul x (realOrdinalInv x) = realOrdinalOne := by
  have hL := dedekindCuts_linearOrder (rationalOrdinalLT_linearOrder (V := V))
  rcases hL.trichotomy realOrdinalZero_mem hx with hpos | hz | hneg
  · rw [realOrdinalInv_of_pos hpos, realOrdinalMul_of_nonneg hpos.1 (realOrdinalPosInv_nonneg x),
      realOrdinalPosMul_inv_cancel hx hpos]
  · exact (hx0 hz.symm).elim
  · have hnx := realOrdinalNeg_mem hx
    have hnpos := positive_opposite hx hneg
    have hi := realOrdinalPosInv_mem_realOrdinalSet hnx hnpos
    rw [realOrdinalInv_of_neg hneg, realOrdinalMul_neg_right hx hi,
      ← realOrdinalMul_neg_left hx hi, realOrdinalMul_of_nonneg hnpos.1 (realOrdinalPosInv_nonneg _),
      realOrdinalPosMul_inv_cancel hnx hnpos]

end Jech.Chapter04
