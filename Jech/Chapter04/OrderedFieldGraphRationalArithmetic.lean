import Jech.Chapter04.OrderedFieldGraphRationals
import Jech.Chapter04.RationalOrdinalRing
import Jech.Chapter04.OrderedFieldGraphMorphisms

/-!
# Rational arithmetic in a coded ordered field

The canonical scalar valuation preserves arithmetic. A tagged
integer evaluates to the difference of its two magnitudes. A reduced
rational evaluates to a quotient, and the field laws allow us to
clear positive denominators before computing the sum or product.
-/

namespace Jech.Chapter04.OrderedFieldGraph

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem add_interchange {F a b c d : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) (hc : c ∈ˢ carrier F) (hd : d ∈ˢ carrier F) :
    add F (add F a b) (add F c d) = add F (add F a c) (add F b d) := by
  rw [hF.add_assoc ha hb (hF.add_closed hc hd), ← hF.add_assoc hb hc hd,
    hF.add_comm hb hc, hF.add_assoc hc hb hd, ← hF.add_assoc ha hc (hF.add_closed hb hd)]

private theorem add_neg_self {F a : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) : add F a (neg F a) = zero F := by
  rw [hF.add_comm ha (hF.neg_closed ha), hF.neg_add_cancel ha]

private theorem neg_add {F a b : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) :
    neg F (add F a b) = add F (neg F a) (neg F b) := by
  have hab := hF.add_closed ha hb
  have hna := hF.neg_closed ha
  have hnb := hF.neg_closed hb
  apply add_left_cancel hF (hF.neg_closed hab) (hF.add_closed hna hnb) hab
  rw [add_neg_self hF hab, add_interchange hF ha hb hna hnb,
    add_neg_self hF ha, add_neg_self hF hb, hF.add_zero hF.zero_mem]

private theorem neg_neg {F a : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) : neg F (neg F a) = a := by
  have hna := hF.neg_closed ha
  apply add_left_cancel hF (hF.neg_closed hna) ha hna
  rw [add_neg_self hF hna, hF.neg_add_cancel ha]

private theorem add_mul {F a b c : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) (hc : c ∈ˢ carrier F) :
    mul F (add F a b) c = add F (mul F a c) (mul F b c) := by
  rw [hF.mul_comm (hF.add_closed ha hb) hc, hF.mul_add hc ha hb,
    hF.mul_comm hc ha, hF.mul_comm hc hb]

private theorem neg_mul {F a b : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) :
    mul F (neg F a) b = neg F (mul F a b) := by
  rw [hF.mul_comm (hF.neg_closed ha) hb, mul_neg_right hF hb ha, hF.mul_comm hb ha]

private theorem mul_differences {F a b c d : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) (hc : c ∈ˢ carrier F) (hd : d ∈ˢ carrier F) :
    mul F (add F a (neg F b)) (add F c (neg F d)) =
      add F (add F (mul F a c) (mul F b d)) (neg F (add F (mul F a d) (mul F b c))) := by
  have hn := hF.neg_closed hb
  have hm := hF.neg_closed hd
  have hac := hF.mul_closed ha hc
  have had := hF.mul_closed ha hd
  have hbc := hF.mul_closed hb hc
  have hbd := hF.mul_closed hb hd
  rw [hF.mul_add (hF.add_closed ha hn) hc hm, add_mul hF ha hn hc, add_mul hF ha hn hm,
    neg_mul hF hb hc, neg_mul hF hb hm, mul_neg_right hF ha hd, mul_neg_right hF hb hd,
    neg_neg hF hbd, hF.add_comm (hF.neg_closed had) hbd,
    add_interchange hF hac (hF.neg_closed hbc) hbd (hF.neg_closed had),
    hF.add_comm (hF.neg_closed hbc) (hF.neg_closed had), ← neg_add hF had hbc]

/-- **Source:** Jech, Chapter 4, arithmetic of field numerals, pp. 37–39.
**Statement:** Addition of tagged integers evaluates to field addition.
**Proof:** Add the two positive magnitudes and the two negative magnitudes and evaluate the difference.
**Formalization:** Magnitudes are internal finite ordinals. -/
theorem ordinalIntegerValue_add {F a b : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ (integerSet : V)) (hb : b ∈ˢ integerSet) :
    ordinalIntegerValue F (integerOrdinalAdd a b) =
      add F (ordinalIntegerValue F a) (ordinalIntegerValue F b) := by
  obtain ⟨hap, han⟩ := integerOrdinalParts_mem ha
  obtain ⟨hbp, hbn⟩ := integerOrdinalParts_mem hb
  rw [integerOrdinalAdd, ordinalIntegerValue_difference hF (ordinalAdd_mem_omega hap hbp)
    (ordinalAdd_mem_omega han hbn), natValue_add hF hap hbp, natValue_add hF han hbn,
    neg_add hF (natValue_mem hF han) (natValue_mem hF hbn), ordinalIntegerValue,
    ordinalIntegerValue,
    add_interchange hF (natValue_mem hF hap) (natValue_mem hF hbp)
      (hF.neg_closed (natValue_mem hF han)) (hF.neg_closed (natValue_mem hF hbn))]

/-- **Source:** Jech, Chapter 4, arithmetic of field numerals, pp. 37–39.
**Statement:** Negating a tagged integer negates its field value.
**Proof:** Exchanging the two magnitudes reverses their difference.
**Formalization:** Negation acts on the set-coded integer. -/
theorem ordinalIntegerValue_neg {F a : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ (integerSet : V)) :
    ordinalIntegerValue F (integerOrdinalNeg a) = neg F (ordinalIntegerValue F a) := by
  obtain ⟨hp, hn⟩ := integerOrdinalParts_mem ha
  have hp' := natValue_mem hF hp
  have hn' := natValue_mem hF hn
  rw [integerOrdinalNeg, ordinalIntegerValue_difference hF hn hp, ordinalIntegerValue,
    neg_add hF hp' (hF.neg_closed hn'), neg_neg hF hn',
    hF.add_comm (hF.neg_closed hp') hn']

/-- **Source:** Jech, Chapter 4, arithmetic of field numerals, pp. 37–39.
**Statement:** Multiplication of tagged integers evaluates to field multiplication.
**Proof:** Distribute the product of two differences into the same-sign and opposite-sign products.
**Formalization:** All four products of magnitudes are computed on finite ordinals. -/
theorem ordinalIntegerValue_mul {F a b : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ (integerSet : V)) (hb : b ∈ˢ integerSet) :
    ordinalIntegerValue F (integerOrdinalMul a b) =
      mul F (ordinalIntegerValue F a) (ordinalIntegerValue F b) := by
  obtain ⟨hap, han⟩ := integerOrdinalParts_mem ha
  obtain ⟨hbp, hbn⟩ := integerOrdinalParts_mem hb
  have hpp := ordinalMul_mem_omega hap hbp
  have hnn := ordinalMul_mem_omega han hbn
  have hpn := ordinalMul_mem_omega hap hbn
  have hnp := ordinalMul_mem_omega han hbp
  rw [integerOrdinalMul, ordinalIntegerValue_difference hF (ordinalAdd_mem_omega hpp hnn)
    (ordinalAdd_mem_omega hpn hnp), natValue_add hF hpp hnn, natValue_add hF hpn hnp,
    natValue_mul hF hap hbp, natValue_mul hF han hbn, natValue_mul hF hap hbn, natValue_mul hF han hbp]
  exact (mul_differences hF (natValue_mem hF hap) (natValue_mem hF han)
    (natValue_mem hF hbp) (natValue_mem hF hbn)).symm

private theorem inv_one {F : V} (hF : IsOrderedFieldGraph F) : inv F (one F) = one F := by
  have h := hF.mul_inv_cancel hF.one_mem (hF.ne_of_lt hF.zero_mem hF.zero_lt_one).symm
  rwa [hF.mul_comm hF.one_mem (hF.inv_closed hF.one_mem), hF.mul_one (hF.inv_closed hF.one_mem)] at h

/-- **Source:** Jech, Chapter 4, arithmetic of rational field numerals, pp. 37–39.
**Statement:** The reduced rational zero evaluates to field zero.
**Proof:** Its numerator is zero and its denominator is one.
**Formalization:** The input is the canonical reduced pair for zero. -/
theorem ordinalRationalValue_zero {F : V} (hF : IsOrderedFieldGraph F) :
    ordinalRationalValue F rationalOrdinalZero = zero F := by
  rw [ordinalRationalValue, rationalOrdinalZero, pairFirst_kpair, pairSecond_kpair,
    ordinalIntegerValue_nat hF empty_mem_omega, natValue_zero, natValue_one hF, inv_one hF,
    hF.mul_one hF.zero_mem]

/-- **Source:** Jech, Chapter 4, arithmetic of rational field numerals, pp. 37–39.
**Statement:** The reduced rational one evaluates to field one.
**Proof:** Its numerator and denominator both evaluate to one.
**Formalization:** The input is the canonical reduced pair for one. -/
theorem ordinalRationalValue_one {F : V} (hF : IsOrderedFieldGraph F) :
    ordinalRationalValue F rationalOrdinalOne = one F := by
  rw [ordinalRationalValue, rationalOrdinalOne, pairFirst_kpair, pairSecond_kpair,
    ordinalIntegerValue_nat hF (vsucc_mem_omega empty_mem_omega), natValue_one hF, inv_one hF,
    hF.mul_one hF.one_mem]

private theorem mul_inv_right_cancel {F a b : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) (hb₀ : b ≠ zero F) :
    mul F (mul F a b) (inv F b) = a := by
  rw [hF.mul_assoc ha hb (hF.inv_closed hb), hF.mul_inv_cancel hb hb₀, hF.mul_one ha]

private theorem mul_inv_pair {F a b : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) (hb₀ : b ≠ zero F) :
    mul F (mul F a (inv F b)) b = a := by
  rw [hF.mul_assoc ha (hF.inv_closed hb) hb, hF.mul_comm (hF.inv_closed hb) hb,
    hF.mul_inv_cancel hb hb₀, hF.mul_one ha]

private theorem mul_right_cancel {F a b c : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) (hc : c ∈ˢ carrier F) (hc₀ : c ≠ zero F)
    (h : mul F a c = mul F b c) : a = b := by
  have he := congrArg (fun t => mul F t (inv F c)) h
  change mul F (mul F a c) (inv F c) = mul F (mul F b c) (inv F c) at he
  rwa [mul_inv_right_cancel hF ha hc hc₀, mul_inv_right_cancel hF hb hc hc₀] at he

private theorem mul_interchange {F a b c d : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) (hc : c ∈ˢ carrier F) (hd : d ∈ˢ carrier F) :
    mul F (mul F a b) (mul F c d) = mul F (mul F a c) (mul F b d) := by
  rw [hF.mul_assoc ha hb (hF.mul_closed hc hd), ← hF.mul_assoc hb hc hd,
    hF.mul_comm hb hc, hF.mul_assoc hc hb hd, ← hF.mul_assoc ha hc (hF.mul_closed hb hd)]

private theorem ratio_add {F a b c d : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) (hc : c ∈ˢ carrier F) (hd : d ∈ˢ carrier F)
    (hbpos : lt F (zero F) b) (hdpos : lt F (zero F) d) :
    mul F (add F (mul F a d) (mul F c b)) (inv F (mul F b d)) =
      add F (mul F a (inv F b)) (mul F c (inv F d)) := by
  have hbd := hF.mul_closed hb hd
  have had := hF.mul_closed ha hd
  have hcb := hF.mul_closed hc hb
  have hab := hF.mul_closed ha (hF.inv_closed hb)
  have hcd := hF.mul_closed hc (hF.inv_closed hd)
  have hb₀ := (hF.ne_of_lt hF.zero_mem hbpos).symm
  have hd₀ := (hF.ne_of_lt hF.zero_mem hdpos).symm
  have hbd₀ := (hF.ne_of_lt hF.zero_mem (hF.mul_pos hb hd hbpos hdpos)).symm
  apply mul_right_cancel hF (hF.mul_closed (hF.add_closed had hcb) (hF.inv_closed hbd))
    (hF.add_closed hab hcd) hbd hbd₀
  rw [mul_inv_pair hF (hF.add_closed had hcb) hbd hbd₀, add_mul hF hab hcd hbd,
    ← hF.mul_assoc hab hb hd, mul_inv_pair hF ha hb hb₀]
  have he : mul F (mul F c (inv F d)) (mul F b d) = mul F c b := by
    rw [hF.mul_comm hb hd, ← hF.mul_assoc hcd hd hb, mul_inv_pair hF hc hd hd₀]
  rw [he]

private theorem ratio_mul {F a b c d : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) (hc : c ∈ˢ carrier F) (hd : d ∈ˢ carrier F)
    (hbpos : lt F (zero F) b) (hdpos : lt F (zero F) d) :
    mul F (mul F a c) (inv F (mul F b d)) = mul F (mul F a (inv F b)) (mul F c (inv F d)) := by
  have hbd := hF.mul_closed hb hd
  have hac := hF.mul_closed ha hc
  have hab := hF.mul_closed ha (hF.inv_closed hb)
  have hcd := hF.mul_closed hc (hF.inv_closed hd)
  have hb₀ := (hF.ne_of_lt hF.zero_mem hbpos).symm
  have hd₀ := (hF.ne_of_lt hF.zero_mem hdpos).symm
  have hbd₀ := (hF.ne_of_lt hF.zero_mem (hF.mul_pos hb hd hbpos hdpos)).symm
  apply mul_right_cancel hF (hF.mul_closed hac (hF.inv_closed hbd))
    (hF.mul_closed hab hcd) hbd hbd₀
  rw [mul_inv_pair hF hac hbd hbd₀, mul_interchange hF hab hcd hb hd,
    mul_inv_pair hF ha hb hb₀, mul_inv_pair hF hc hd hd₀]

/-- **Source:** Jech, Chapter 4, arithmetic of rational field numerals, pp. 37–39.
**Statement:** Rational addition evaluates to field addition.
**Proof:** Multiply by the product of the two positive denominators and use the crossed numerator sum.
**Formalization:** The normalized internal fraction evaluates to the value of the raw pair. -/
theorem ordinalRationalValue_add {F p q : V} (hF : IsOrderedFieldGraph F)
    (hp : p ∈ˢ (rationalOrdinalSet : V)) (hq : q ∈ˢ rationalOrdinalSet) :
    ordinalRationalValue F (rationalOrdinalAdd p q) =
      add F (ordinalRationalValue F p) (ordinalRationalValue F q) := by
  obtain ⟨hpa, hpb, hpb₀⟩ := rational_parts hp
  obtain ⟨hqa, hqb, hqb₀⟩ := rational_parts hq
  have hqNat := ordinalMul_mem_omega hpb hqb
  have hqNe := ordinalMul_ne_zero (ordinal_natural hpb) hpb₀ (ordinal_natural hqb) hqb₀
  have hleft := integerOrdinalMul_mem hpa (sumLeft_mem hqb)
  have hright := integerOrdinalMul_mem hqa (sumLeft_mem hpb)
  rw [rationalOrdinalAdd, ordinalRationalValue_normalize hF (integerOrdinalAdd_mem hleft hright) hqNat hqNe,
    ordinalIntegerValue_add hF hleft hright,
    ordinalIntegerValue_mul_nat hF hpa hqb, ordinalIntegerValue_mul_nat hF hqa hpb, natValue_mul hF hpb hqb]
  exact ratio_add hF (ordinalIntegerValue_mem hF hpa) (natValue_mem hF hpb)
    (ordinalIntegerValue_mem hF hqa) (natValue_mem hF hqb)
    (positive_natValue hF hpb hpb₀) (positive_natValue hF hqb hqb₀)

/-- **Source:** Jech, Chapter 4, arithmetic of rational field numerals, pp. 37–39.
**Statement:** Rational multiplication evaluates to field multiplication.
**Proof:** Clear the product denominator. The remaining factor is the product of the two numerator values.
**Formalization:** Numerator and denominator products are taken on the internal coordinate codes. -/
theorem ordinalRationalValue_mul {F p q : V} (hF : IsOrderedFieldGraph F)
    (hp : p ∈ˢ (rationalOrdinalSet : V)) (hq : q ∈ˢ rationalOrdinalSet) :
    ordinalRationalValue F (rationalOrdinalMul p q) =
      mul F (ordinalRationalValue F p) (ordinalRationalValue F q) := by
  obtain ⟨hpa, hpb, hpb₀⟩ := rational_parts hp
  obtain ⟨hqa, hqb, hqb₀⟩ := rational_parts hq
  rw [rationalOrdinalMul, ordinalRationalValue_normalize hF (integerOrdinalMul_mem hpa hqa)
    (ordinalMul_mem_omega hpb hqb) (ordinalMul_ne_zero (ordinal_natural hpb) hpb₀ (ordinal_natural hqb) hqb₀),
    ordinalIntegerValue_mul hF hpa hqa, natValue_mul hF hpb hqb]
  exact ratio_mul hF (ordinalIntegerValue_mem hF hpa) (natValue_mem hF hpb)
    (ordinalIntegerValue_mem hF hqa) (natValue_mem hF hqb)
    (positive_natValue hF hpb hpb₀) (positive_natValue hF hqb hqb₀)

/-- **Source:** Jech, Chapter 4, arithmetic of rational field numerals, pp. 37–39.
**Statement:** Negating a reduced rational negates its value.
**Proof:** Evaluate the negated numerator and keep the denominator reciprocal fixed.
**Formalization:** The result uses signed integer negation on the first coordinate. -/
theorem ordinalRationalValue_neg {F p : V} (hF : IsOrderedFieldGraph F)
    (hp : p ∈ˢ (rationalOrdinalSet : V)) :
    ordinalRationalValue F (rationalOrdinalNeg p) = neg F (ordinalRationalValue F p) := by
  obtain ⟨ha, hb, _⟩ := rational_parts hp
  rw [ordinalRationalValue, rationalOrdinalNeg, pairFirst_kpair, pairSecond_kpair,
    ordinalIntegerValue_neg hF ha, neg_mul hF (ordinalIntegerValue_mem hF ha) (hF.inv_closed (natValue_mem hF hb))]
  rfl

/-- **Source:** Jech, Chapter 4, arithmetic of rational field numerals, pp. 37–39.
**Statement:** Taking the rational reciprocal takes the reciprocal of the evaluated scalar.
**Proof:** The one identity identifies the reciprocal of a nonzero value. For zero use both zero conventions.
**Formalization:** Injectivity of the internal rational valuation carries the nonzero condition to the field. -/
theorem ordinalRationalValue_inv {F p : V} (hF : IsOrderedFieldGraph F)
    (hp : p ∈ˢ (rationalOrdinalSet : V)) :
    ordinalRationalValue F (rationalOrdinalInv p) = inv F (ordinalRationalValue F p) := by
  classical
  by_cases hp₀ : p = rationalOrdinalZero
  · rw [hp₀, rationalOrdinalInv_zero, ordinalRationalValue_zero hF, hF.inv_zero]
  have hval := ordinalRationalValue_mem hF hp
  have hinv := ordinalRationalValue_mem hF (rationalOrdinalInv_mem hp)
  have hv₀ : ordinalRationalValue F p ≠ zero F := by
    intro he
    apply hp₀
    apply (ordinalRationalGraph_isOrderEmbedding hF).1.value_injective hp rationalOrdinalZero_mem
    rw [ordinalRationalGraph_value hF hp, ordinalRationalGraph_value hF rationalOrdinalZero_mem,
      ordinalRationalValue_zero hF, he]
  have he := congrArg (ordinalRationalValue F) (rationalOrdinalMul_inv_cancel hp hp₀)
  rw [ordinalRationalValue_mul hF hp (rationalOrdinalInv_mem hp), ordinalRationalValue_one hF] at he
  apply mul_right_cancel hF hinv (hF.inv_closed hval) hval hv₀
  rw [hF.mul_comm hinv hval, he, hF.mul_comm (hF.inv_closed hval) hval, hF.mul_inv_cancel hval hv₀]

/-- **Source:** Jech, Chapter 4, natural numerals in a complete ordered field, pp. 37–38.
**Statement:** An ordered field embedding takes each natural numeral to the same numeral in its target.
**Proof:** Induct on omega. The graph preserves zero, one and the addition in the successor step.
**Formalization:** Both numeral functions and the embedding are evaluated as set graphs. -/
theorem natValue_map {F G f n : V} (hF : IsOrderedFieldGraph F) (hG : IsOrderedFieldGraph G)
    (hf : IsOrderedFieldGraphEmbedding F G f) (hn : n ∈ˢ (omega : V)) :
    value f (natValue F n) = natValue G n := by
  refine natural_induction (fun n => value f (natValue F n) = natValue G n) ?_ ?_ hn
  · rw [natValue_zero, natValue_zero, hf.map_zero]
  · intro i hi ih
    rw [natValue_succ hF hi, natValue_succ hG hi, hf.map_add (natValue_mem hF hi) hF.one_mem,
      ih, hf.map_one]

/-- **Source:** Jech, Chapter 4, integer numerals in a complete ordered field, pp. 37–38.
**Statement:** An ordered field embedding commutes with evaluation of a tagged integer.
**Proof:** It preserves both natural magnitudes and the subtraction that combines them.
**Formalization:** The magnitudes are read from the same internal integer code in both fields. -/
theorem ordinalIntegerValue_map {F G f a : V} (hF : IsOrderedFieldGraph F) (hG : IsOrderedFieldGraph G)
    (hf : IsOrderedFieldGraphEmbedding F G f) (ha : a ∈ˢ (integerSet : V)) :
    value f (ordinalIntegerValue F a) = ordinalIntegerValue G a := by
  obtain ⟨hp, hn⟩ := integerOrdinalParts_mem ha
  rw [ordinalIntegerValue, ordinalIntegerValue, hf.map_add (natValue_mem hF hp)
    (hF.neg_closed (natValue_mem hF hn)), hf.map_neg (natValue_mem hF hn),
    natValue_map hF hG hf hp, natValue_map hF hG hf hn]

/-- **Source:** Jech, Chapter 4, canonical rational embedding, pp. 37–38.
**Statement:** An ordered field embedding commutes with evaluation of a reduced rational.
**Proof:** It preserves the numerator's integer value, the denominator's natural value, and division.
**Formalization:** The domain and codomain evaluations use the same reduced pair code. -/
theorem ordinalRationalValue_map {F G f q : V} (hF : IsOrderedFieldGraph F) (hG : IsOrderedFieldGraph G)
    (hf : IsOrderedFieldGraphEmbedding F G f) (hq : q ∈ˢ (rationalOrdinalSet : V)) :
    value f (ordinalRationalValue F q) = ordinalRationalValue G q := by
  obtain ⟨ha, hb, _⟩ := rational_parts hq
  rw [ordinalRationalValue, ordinalRationalValue, hf.map_mul (ordinalIntegerValue_mem hF ha)
    (hF.inv_closed (natValue_mem hF hb)), hf.map_inv (natValue_mem hF hb),
    ordinalIntegerValue_map hF hG hf ha, natValue_map hF hG hf hb]

end Jech.Chapter04.OrderedFieldGraph
