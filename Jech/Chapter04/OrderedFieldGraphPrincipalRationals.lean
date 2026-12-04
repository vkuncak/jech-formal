import Jech.Chapter04.OrderedFieldGraphRationalArithmetic
import Jech.Chapter04.RealOrdinalOrderedField
import Jech.Chapter04.RationalOrdinalPrincipalProducts
import Jech.Chapter04.DyadicOrdinalRadii

/-!
# The rational values of the real cut field

The natural values in the real cut field are the principal cuts of
the unit-denominator natural fractions. The signed integer values
follow by negation. A principal rational cut and its evaluated
fraction both give the integer numerator cut after multiplication by
the same nonzero denominator cut.
-/

namespace Jech.Chapter04.OrderedFieldGraph

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, natural numerals in the complete ordered real field, pp. 37–39.
**Statement:** A natural numeral in the real field code is the principal cut of its unit-denominator fraction.
**Proof:** Induct on omega using the successor law for the natural fractions and principal-cut addition.
**Formalization:** The natural numeral is evaluated in the omega recursion graph of the real field code. -/
theorem natValue_real {n : V} (hn : n ∈ˢ (omega : V)) :
    natValue realOrdinalOrderedFieldGraph n = rationalOrdinalReal (rationalOrdinalNat n) := by
  have hF := realOrdinalOrderedFieldGraph_valid (V := V)
  have hunit : rationalOrdinalNat (vsucc (empty : V)) ∈ˢ rationalOrdinalSet :=
    rationalOrdinalNat_mem (vsucc_mem_omega empty_mem_omega)
  refine natural_induction (fun i =>
    natValue realOrdinalOrderedFieldGraph i = rationalOrdinalReal (rationalOrdinalNat i)) ?_ ?_ hn
  · exact (natValue_zero _).trans (realOrdinalOrderedFieldGraph_coordinates (V := V)).2.1
  · intro i hi ih
    have hiMem := rationalOrdinalNat_mem hi
    have hAdd := (realOrdinalOrderedFieldGraph_operations (rationalOrdinalReal_mem hiMem)
      (rationalOrdinalReal_mem hunit)).1
    rw [natValue_succ hF hi, ih, (realOrdinalOrderedFieldGraph_coordinates (V := V)).2.2,
      rationalOrdinalNat_succ hi, rationalOrdinalReal_add hiMem hunit]
    exact hAdd

private theorem neg_left_succ {n : V} (hn : n ∈ˢ (omega : V)) :
    integerOrdinalNeg (sumLeft (vsucc n)) = sumRight n := by
  have hp : sumLeft (vsucc n) ∈ˢ integerSet := sumLeft_mem (vsucc_mem_omega hn)
  obtain ⟨hpos, hneg⟩ := integerOrdinalNeg_parts hp
  apply integerOrdinalParts_injective (integerOrdinalNeg_mem hp) (sumRight_mem hn)
  · exact hpos.trans (((integerOrdinalParts_left (vsucc n)).2).trans (integerOrdinalParts_right n).1.symm)
  · exact hneg.trans (((integerOrdinalParts_left (vsucc n)).1).trans (integerOrdinalParts_right n).2.symm)

/-- **Source:** Jech, Chapter 4, integer numerals in the complete ordered real field, pp. 37–39.
**Statement:** A tagged integer evaluates in the real field code to the principal cut of its unit-denominator fraction.
**Proof:** The nonnegative tag uses the natural numeral equation. The negative tag uses preservation of negation.
**Formalization:** The same internal integer code is sent through the unit-denominator cut graph. -/
theorem ordinalIntegerValue_real {a : V} (ha : a ∈ˢ (integerSet : V)) :
    ordinalIntegerValue realOrdinalOrderedFieldGraph a = value integerOrdinalRealGraph a := by
  have hF := realOrdinalOrderedFieldGraph_valid (V := V)
  rcases mem_cardinalSumCarrier.mp ha with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
  · rw [ordinalIntegerValue_nat hF hn, natValue_real hn, integerOrdinalRealGraph_value (sumLeft_mem hn)]
    rfl
  · have hs := vsucc_mem_omega hn
    have hsI : sumLeft (vsucc n) ∈ˢ integerSet := sumLeft_mem hs
    have hsR := rationalOrdinalReal_mem (rationalOrdinalNat_mem hs)
    rw [← neg_left_succ hn, ordinalIntegerValue_neg hF hsI, ordinalIntegerValue_nat hF hs,
      natValue_real hs, integerOrdinalRealGraph_neg hsI, integerOrdinalRealGraph_value hsI]
    exact (realOrdinalOrderedFieldGraph_operations hsR hsR).2.2.1

/-- **Source:** Jech, Chapter 4, rational numerals in the complete ordered real field, pp. 37–39.
**Statement:** The canonical rational valuation in the real cut field gives exactly the principal cut.
**Proof:** Multiply the principal cut by the nonzero natural denominator cut to obtain the integer
numerator cut. Cancel the denominator with its reciprocal in the real field code.
**Formalization:** The numerator and denominator come from the exact reduced pair. -/
theorem ordinalRationalValue_real {q : V} (hq : q ∈ˢ (rationalOrdinalSet : V)) :
    ordinalRationalValue realOrdinalOrderedFieldGraph q = rationalOrdinalReal q := by
  let F := (realOrdinalOrderedFieldGraph : V)
  have hF : IsOrderedFieldGraph F := realOrdinalOrderedFieldGraph_valid
  obtain ⟨ha, hb, hb₀⟩ := rational_parts hq
  have hQ : rationalOrdinalReal q ∈ˢ carrier F :=
    (realOrdinalOrderedFieldGraph_coordinates (V := V)).1 ▸ rationalOrdinalReal_mem hq
  have hbF := natValue_mem hF hb
  have hInv := hF.inv_closed hbF
  have hbNe := (hF.ne_of_lt hF.zero_mem (positive_natValue hF hb hb₀)).symm
  have hMul := rationalOrdinalReal_mul_denominator hq
  rw [← ordinalIntegerValue_real ha, ← ordinalIntegerValue_real (sumLeft_mem hb),
    ordinalIntegerValue_nat hF hb] at hMul
  have hEq : mul F (rationalOrdinalReal q) (natValue F (pairSecond q)) =
      ordinalIntegerValue F (pairFirst q) := by
    have hSource : natValue F (pairSecond q) ∈ˢ (realOrdinalSet : V) :=
      (realOrdinalOrderedFieldGraph_coordinates (V := V)).1 ▸ hbF
    exact ((realOrdinalOrderedFieldGraph_operations (rationalOrdinalReal_mem hq) hSource).2.1).trans hMul
  have hBack := congrArg (fun t => mul F t (inv F (natValue F (pairSecond q)))) hEq
  change mul F (mul F (rationalOrdinalReal q) (natValue F (pairSecond q))) (inv F (natValue F (pairSecond q))) =
    ordinalRationalValue F q at hBack
  rw [hF.mul_assoc hQ hbF hInv, hF.mul_inv_cancel hbF hbNe, hF.mul_one hQ] at hBack
  exact hBack.symm

/-- **Source:** Jech, Chapter 4, uniqueness of the complete ordered real field, pp. 37–39.
**Statement:** An ordered field embedding out of the real cut field agrees with the canonical evaluation on all principal rational cuts.
**Proof:** Identify each principal cut with its rational value in the source and apply preservation of that value.
**Formalization:** Both evaluations and the embedding are internal graph operations. -/
theorem ordinalRationalValue_real_map {G f q : V} (hG : IsOrderedFieldGraph G)
    (hf : IsOrderedFieldGraphEmbedding realOrdinalOrderedFieldGraph G f)
    (hq : q ∈ˢ (rationalOrdinalSet : V)) :
    value f (rationalOrdinalReal q) = ordinalRationalValue G q := by
  rw [← ordinalRationalValue_real hq]
  exact ordinalRationalValue_map realOrdinalOrderedFieldGraph_valid hG hf hq

end Jech.Chapter04.OrderedFieldGraph
