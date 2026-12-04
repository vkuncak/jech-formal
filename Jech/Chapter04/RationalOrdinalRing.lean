import Jech.Chapter04.RationalOrdinalNormalization
import Jech.Chapter04.IntegerOrdinalRing

/-!
# Ring identities for normalized fractions

A raw fraction has a signed integer numerator and a positive finite
ordinal denominator. Multiplying across the denominators tests equality
of the normalized codes. Adding and multiplying raw fractions preserves
that equality, so the ring identities can be checked before reducing.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

noncomputable section

private theorem ordinalCode_mem {n : V} (hn : n ∈ˢ (omega : V)) : sumLeft n ∈ˢ (integerSet : V) :=
  mem_cardinalSumCarrier.mpr (Or.inl ⟨n, hn, rfl⟩)

/-- **Source:** Jech, Chapter 4, rational arithmetic, pp. 37–39.
**Definition:** Ordinal rational zero is the fraction zero over one.
**Rationale:** The unit denominator gives its reduced code.
**Formalization:** Both coordinates are internal ordinal codes. -/
noncomputable def rationalOrdinalZero : V := kpair (sumLeft empty) (vsucc empty)

/-- **Source:** Jech, Chapter 4, rational arithmetic, pp. 37–39.
**Definition:** Ordinal rational one is the fraction one over one.
**Rationale:** The unit denominator gives its reduced code.
**Formalization:** Both coordinates are internal ordinal codes. -/
noncomputable def rationalOrdinalOne : V := kpair (sumLeft (vsucc empty)) (vsucc empty)

/-- **Source:** Jech, Chapter 4, rational arithmetic, pp. 37–39.
**Statement:** The ordinal zero fraction belongs to the reduced carrier.
**Proof:** Its numerator is an integer and its denominator is one.
**Formalization:** The membership proof concerns the internal pair. -/
theorem rationalOrdinalZero_mem : (rationalOrdinalZero : V) ∈ˢ rationalOrdinalSet :=
  kpair_unit_denominator_mem_rationalOrdinalSet (ordinalCode_mem empty_mem_omega)

/-- **Source:** Jech, Chapter 4, rational arithmetic, pp. 37–39.
**Statement:** The ordinal unit fraction belongs to the reduced carrier.
**Proof:** Its numerator is an integer and its denominator is one.
**Formalization:** The membership proof concerns the internal pair. -/
theorem rationalOrdinalOne_mem : (rationalOrdinalOne : V) ∈ˢ rationalOrdinalSet :=
  kpair_unit_denominator_mem_rationalOrdinalSet (ordinalCode_mem (vsucc_mem_omega empty_mem_omega))

private abbrev Numerator (V : Type u) [SetTheory V] := {x : V // x ∈ˢ (integerSet : V)}
private abbrev Denominator (V : Type u) [SetTheory V] := {x : V // x ∈ˢ (omega : V) ∧ x ≠ empty}
private abbrev Fraction (V : Type u) [SetTheory V] := Numerator V × Denominator V

@[instance_reducible] private def numeratorAddition : Add (Numerator V) :=
  ⟨fun a b => ⟨integerOrdinalAdd a.val b.val, integerOrdinalAdd_mem a.property b.property⟩⟩
@[instance_reducible] private def numeratorMultiplication : Mul (Numerator V) :=
  ⟨fun a b => ⟨integerOrdinalMul a.val b.val, integerOrdinalMul_mem a.property b.property⟩⟩
@[instance_reducible] private def numeratorNegation : Neg (Numerator V) :=
  ⟨fun a => ⟨integerOrdinalNeg a.val, integerOrdinalNeg_mem a.property⟩⟩
@[instance_reducible] private def denominatorMultiplication : Mul (Denominator V) :=
  ⟨fun a b => ⟨ordinalMul a.val b.val, ordinalMul_mem_omega a.property.1 b.property.1,
    ordinalMul_ne_zero (ordinal_natural a.property.1) a.property.2
      (ordinal_natural b.property.1) b.property.2⟩⟩

attribute [local instance] numeratorAddition numeratorMultiplication numeratorNegation denominatorMultiplication

private theorem num_add_assoc (a b c : Numerator V) : (a + b) + c = a + (b + c) :=
  Subtype.ext (integerOrdinalAdd_assoc a.property b.property c.property)

private theorem num_add_comm (a b : Numerator V) : a + b = b + a :=
  Subtype.ext (integerOrdinalAdd_comm a.property b.property)

private theorem num_add_left_comm (a b c : Numerator V) : a + (b + c) = b + (a + c) := by
  rw [← num_add_assoc, num_add_comm a b, num_add_assoc]

private theorem num_mul_assoc (a b c : Numerator V) : (a * b) * c = a * (b * c) :=
  Subtype.ext (integerOrdinalMul_assoc a.property b.property c.property)

private theorem num_mul_comm (a b : Numerator V) : a * b = b * a :=
  Subtype.ext (integerOrdinalMul_comm a.property b.property)

private theorem num_mul_left_comm (a b c : Numerator V) : a * (b * c) = b * (a * c) := by
  rw [← num_mul_assoc, num_mul_comm a b, num_mul_assoc]

private theorem num_mul_right_comm (a b c : Numerator V) : (a * b) * c = (a * c) * b := by
  rw [num_mul_assoc, num_mul_comm b c, ← num_mul_assoc]

private theorem num_mul_add (a b c : Numerator V) : a * (b + c) = a * b + a * c :=
  Subtype.ext (integerOrdinalMul_add a.property b.property c.property)

private theorem num_add_mul (a b c : Numerator V) : (a + b) * c = a * c + b * c :=
  Subtype.ext (integerOrdinalAdd_mul a.property b.property c.property)

private theorem num_neg_mul (a b : Numerator V) : (-a) * b = -(a * b) :=
  Subtype.ext (integerOrdinalNeg_mul a.property b.property)

private def denCode (d : Denominator V) : Numerator V := ⟨sumLeft d.val, ordinalCode_mem d.property.1⟩

private theorem denCode_mul (a b : Denominator V) : denCode (a * b) = denCode a * denCode b := by
  apply Subtype.ext
  change sumLeft (ordinalMul a.val b.val) = integerOrdinalMul (sumLeft a.val) (sumLeft b.val)
  symm
  simp only [integerOrdinalMul, (integerOrdinalParts_left a.val).1, (integerOrdinalParts_left a.val).2,
    (integerOrdinalParts_left b.val).1, (integerOrdinalParts_left b.val).2, ordinalMul_zero,
    ordinalMul_zero_left (ordinal_natural b.property.1), ordinalAdd_zero]
  exact integerOfOrdinalDifference_zero_right (ordinalMul_mem_omega a.property.1 b.property.1)

private theorem cancel_denCode {a b : Numerator V} (c : Denominator V) (h : a * denCode c = b * denCode c) :
    a = b := by
  have h' := congrArg Subtype.val h
  have hpa := integerOrdinalParts_mul_nat a.property c.property.1
  have hpb := integerOrdinalParts_mul_nat b.property c.property.1
  have hPa := (integerOrdinalParts_mem a.property).1
  have hPb := (integerOrdinalParts_mem b.property).1
  have hNa := (integerOrdinalParts_mem a.property).2
  have hNb := (integerOrdinalParts_mem b.property).2
  apply Subtype.ext
  apply integerOrdinalParts_injective a.property b.property
  · apply ordinalMul_left_cancel_finite c.property.1 c.property.2 hPa hPb
    exact hpa.1.symm.trans ((congrArg integerPositiveOrdinal h').trans hpb.1)
  · apply ordinalMul_left_cancel_finite c.property.1 c.property.2 hNa hNb
    exact hpa.2.symm.trans ((congrArg integerNegativeOrdinal h').trans hpb.2)

private def FractionEqual (p q : Fraction V) : Prop :=
  p.1 * denCode q.2 = q.1 * denCode p.2

private theorem fractionEqual_symm {p q : Fraction V} (h : FractionEqual p q) : FractionEqual q p := Eq.symm h

private theorem fractionEqual_trans {p q r : Fraction V}
    (hpq : FractionEqual p q) (hqr : FractionEqual q r) : FractionEqual p r := by
  unfold FractionEqual at *
  apply cancel_denCode q.2
  calc
    (p.1 * denCode r.2) * denCode q.2 = (p.1 * denCode q.2) * denCode r.2 := num_mul_right_comm _ _ _
    _ = (q.1 * denCode p.2) * denCode r.2 := by rw [hpq]
    _ = (q.1 * denCode r.2) * denCode p.2 := num_mul_right_comm _ _ _
    _ = (r.1 * denCode q.2) * denCode p.2 := by rw [hqr]
    _ = (r.1 * denCode p.2) * denCode q.2 := num_mul_right_comm _ _ _

private theorem rationalComponents {p : V} (hp : p ∈ˢ (rationalOrdinalSet : V)) :
    pairFirst p ∈ˢ integerSet ∧ (pairSecond p ∈ˢ (omega : V) ∧ pairSecond p ≠ empty) := by
  obtain ⟨a, _, b, _, rfl⟩ := mem_prod.mp (mem_sep.mp hp).1
  obtain ⟨ha, hb, hb0, _⟩ := kpair_mem_rationalOrdinalSet.mp hp
  rw [pairFirst_kpair, pairSecond_kpair]
  exact ⟨ha, hb, hb0⟩

private def fractionParts {p : V} (hp : p ∈ˢ (rationalOrdinalSet : V)) : Fraction V :=
  (⟨pairFirst p, (rationalComponents hp).1⟩, ⟨pairSecond p, (rationalComponents hp).2⟩)

private def normalize (p : Fraction V) : V := rationalOrdinalNormalize p.1.val p.2.val

private theorem normalize_mem (p : Fraction V) : normalize p ∈ˢ rationalOrdinalSet :=
  (rationalOrdinalNormalize_spec p.1.property p.2.property.1 p.2.property.2).1

private theorem normalize_cross (p : Fraction V) : FractionEqual p (fractionParts (normalize_mem p)) :=
  Subtype.ext (rationalOrdinalNormalize_spec p.1.property p.2.property.1 p.2.property.2).2

private theorem normalize_eq_iff {p q : Fraction V} : normalize p = normalize q ↔ FractionEqual p q := by
  constructor
  · intro he
    have h : fractionParts (normalize_mem p) = fractionParts (normalize_mem q) :=
      Prod.ext (Subtype.ext (congrArg pairFirst he)) (Subtype.ext (congrArg pairSecond he))
    exact fractionEqual_trans (normalize_cross p) (h ▸ fractionEqual_symm (normalize_cross q))
  · intro he
    apply rationalOrdinalNormalize_eq_of_reduced p.1.property p.2.property.1 p.2.property.2 (normalize_mem q)
    exact congrArg Subtype.val (fractionEqual_trans he (normalize_cross q))

/-- **Source:** Jech, Chapter 4, reduced rational fractions, pp. 37–39.
**Statement:** Two raw fractions with positive denominators normalize to the same code exactly when their cross products agree.
**Proof:** Each reduction shares the cross products of its raw pair. These equations compose by multiplying and cancelling the intervening denominator.
**Formalization:** Equality refers to actual internal reduced pairs. -/
theorem rationalOrdinalNormalize_eq_iff {a b c d : V} (ha : a ∈ˢ integerSet) (hc : c ∈ˢ integerSet)
    (hb : b ∈ˢ (omega : V)) (hb0 : b ≠ empty) (hd : d ∈ˢ (omega : V)) (hd0 : d ≠ empty) :
    rationalOrdinalNormalize a b = rationalOrdinalNormalize c d ↔
      integerOrdinalMul a (sumLeft d) = integerOrdinalMul c (sumLeft b) := by
  have h := normalize_eq_iff (p := (⟨a, ha⟩, ⟨b, hb, hb0⟩)) (q := (⟨c, hc⟩, ⟨d, hd, hd0⟩))
  exact h.trans ⟨fun h' => congrArg Subtype.val h', fun h' => Subtype.ext h'⟩

/-- **Source:** Jech, Chapter 4, reduced rational fractions, pp. 37–39.
**Statement:** Normalizing a reduced code's coordinates recovers the code.
**Proof:** The reduction condition holds already and the cross-product equality is reflexive.
**Formalization:** Both coordinates stay in the original internal representation. -/
theorem rationalOrdinalNormalize_parts {p : V} (hp : p ∈ˢ (rationalOrdinalSet : V)) :
    rationalOrdinalNormalize (pairFirst p) (pairSecond p) = p := by
  obtain ⟨ha, hb, hb0⟩ := rationalComponents hp
  exact rationalOrdinalNormalize_eq_of_reduced ha hb hb0 hp rfl

private theorem normalize_parts {p : V} (hp : p ∈ˢ (rationalOrdinalSet : V)) : normalize (fractionParts hp) = p :=
  rationalOrdinalNormalize_parts hp

private def fractionAdd (p q : Fraction V) : Fraction V :=
  (p.1 * denCode q.2 + q.1 * denCode p.2, p.2 * q.2)

private def fractionMul (p q : Fraction V) : Fraction V := (p.1 * q.1, p.2 * q.2)

private def fractionNeg (p : Fraction V) : Fraction V := (-p.1, p.2)

private theorem den_mul_comm (a b : Denominator V) : a * b = b * a :=
  Subtype.ext (ordinalMul_comm_finite a.property.1 b.property.1)

private theorem den_mul_assoc (a b c : Denominator V) : (a * b) * c = a * (b * c) :=
  Subtype.ext (ordinalMul_assoc (ordinal_natural a.property.1)
    (ordinal_natural b.property.1) (ordinal_natural c.property.1)).symm

private theorem fractionAdd_comm (p q : Fraction V) : fractionAdd p q = fractionAdd q p :=
  Prod.ext (num_add_comm _ _) (den_mul_comm _ _)

private theorem fractionMul_comm (p q : Fraction V) : fractionMul p q = fractionMul q p :=
  Prod.ext (num_mul_comm _ _) (den_mul_comm _ _)

private theorem fractionAdd_congr_left {p q : Fraction V} (r : Fraction V) (h : FractionEqual p q) :
    FractionEqual (fractionAdd p r) (fractionAdd q r) := by
  unfold FractionEqual at h
  change (p.1 * denCode r.2 + r.1 * denCode p.2) * denCode (q.2 * r.2) =
    (q.1 * denCode r.2 + r.1 * denCode q.2) * denCode (p.2 * r.2)
  calc
    _ = (p.1 * denCode q.2) * (denCode r.2 * denCode r.2) +
        (r.1 * denCode r.2) * (denCode p.2 * denCode q.2) := by
      simp only [denCode_mul, num_add_mul]
      simp only [num_mul_comm, num_mul_left_comm]
    _ = (q.1 * denCode p.2) * (denCode r.2 * denCode r.2) +
        (r.1 * denCode r.2) * (denCode p.2 * denCode q.2) := by rw [h]
    _ = _ := by
      simp only [denCode_mul, num_add_mul]
      simp only [num_mul_comm, num_mul_left_comm]

private theorem fractionMul_congr_left {p q : Fraction V} (r : Fraction V) (h : FractionEqual p q) :
    FractionEqual (fractionMul p r) (fractionMul q r) := by
  unfold FractionEqual at h
  change (p.1 * r.1) * denCode (q.2 * r.2) = (q.1 * r.1) * denCode (p.2 * r.2)
  calc
    _ = (p.1 * denCode q.2) * (r.1 * denCode r.2) := by
      simp only [denCode_mul, num_mul_comm, num_mul_left_comm]
    _ = (q.1 * denCode p.2) * (r.1 * denCode r.2) := by rw [h]
    _ = _ := by simp only [denCode_mul, num_mul_comm, num_mul_left_comm]

private theorem fractionAdd_congr {p q r s : Fraction V} (hpq : FractionEqual p q) (hrs : FractionEqual r s) :
    FractionEqual (fractionAdd p r) (fractionAdd q s) := by
  refine fractionEqual_trans (fractionAdd_congr_left r hpq) ?_
  rw [fractionAdd_comm q r, fractionAdd_comm q s]
  exact fractionAdd_congr_left q hrs

private theorem fractionMul_congr {p q r s : Fraction V} (hpq : FractionEqual p q) (hrs : FractionEqual r s) :
    FractionEqual (fractionMul p r) (fractionMul q s) := by
  refine fractionEqual_trans (fractionMul_congr_left r hpq) ?_
  rw [fractionMul_comm q r, fractionMul_comm q s]
  exact fractionMul_congr_left q hrs

private theorem normalize_add (p q : Fraction V) :
    rationalOrdinalAdd (normalize p) (normalize q) = normalize (fractionAdd p q) := by
  change normalize (fractionAdd (fractionParts (normalize_mem p)) (fractionParts (normalize_mem q))) = _
  apply normalize_eq_iff.mpr
  exact fractionAdd_congr (fractionEqual_symm (normalize_cross p)) (fractionEqual_symm (normalize_cross q))

private theorem normalize_mul (p q : Fraction V) :
    rationalOrdinalMul (normalize p) (normalize q) = normalize (fractionMul p q) := by
  change normalize (fractionMul (fractionParts (normalize_mem p)) (fractionParts (normalize_mem q))) = _
  apply normalize_eq_iff.mpr
  exact fractionMul_congr (fractionEqual_symm (normalize_cross p)) (fractionEqual_symm (normalize_cross q))

/-- **Source:** Jech, Chapter 4, rational addition, pp. 37–39.
**Statement:** Adding two normalized fractions is equivalent to adding their raw presentations over a common denominator before normalizing.
**Proof:** Cross-product equality is preserved by adding fractions.
**Formalization:** The common denominator is the internal ordinal product. -/
theorem rationalOrdinalAdd_normalize {a b c d : V} (ha : a ∈ˢ integerSet) (hc : c ∈ˢ integerSet)
    (hb : b ∈ˢ (omega : V)) (hb0 : b ≠ empty) (hd : d ∈ˢ (omega : V)) (hd0 : d ≠ empty) :
    rationalOrdinalAdd (rationalOrdinalNormalize a b) (rationalOrdinalNormalize c d) =
      rationalOrdinalNormalize (integerOrdinalAdd (integerOrdinalMul a (sumLeft d))
        (integerOrdinalMul c (sumLeft b))) (ordinalMul b d) :=
  normalize_add (⟨a, ha⟩, ⟨b, hb, hb0⟩) (⟨c, hc⟩, ⟨d, hd, hd0⟩)

/-- **Source:** Jech, Chapter 4, rational multiplication, pp. 37–39.
**Statement:** Multiplying two normalized fractions is equivalent to multiplying their raw coordinates before normalizing.
**Proof:** Multiplying fractions preserves the two cross-product equalities.
**Formalization:** The numerator and denominator operations are signed integer multiplication and finite ordinal multiplication respectively. -/
theorem rationalOrdinalMul_normalize {a b c d : V} (ha : a ∈ˢ integerSet) (hc : c ∈ˢ integerSet)
    (hb : b ∈ˢ (omega : V)) (hb0 : b ≠ empty) (hd : d ∈ˢ (omega : V)) (hd0 : d ≠ empty) :
    rationalOrdinalMul (rationalOrdinalNormalize a b) (rationalOrdinalNormalize c d) =
      rationalOrdinalNormalize (integerOrdinalMul a c) (ordinalMul b d) :=
  normalize_mul (⟨a, ha⟩, ⟨b, hb, hb0⟩) (⟨c, hc⟩, ⟨d, hd, hd0⟩)

/-- **Source:** Jech, Chapter 4, rational negation, pp. 37–39.
**Statement:** The negative of a reduced ordinal fraction is reduced.
**Proof:** Integer negation stays in the integer carrier and preserves the absolute magnitude, hence the common divisors.
**Formalization:** The original denominator remains positive. -/
theorem rationalOrdinalNeg_mem {p : V} (hp : p ∈ˢ (rationalOrdinalSet : V)) :
    rationalOrdinalNeg p ∈ˢ (rationalOrdinalSet : V) := by
  obtain ⟨a, _, b, _, rfl⟩ := mem_prod.mp (mem_sep.mp hp).1
  obtain ⟨ha, hb, hb0, hred⟩ := kpair_mem_rationalOrdinalSet.mp hp
  unfold rationalOrdinalNeg
  rw [pairFirst_kpair, pairSecond_kpair, kpair_mem_rationalOrdinalSet, integerAbsoluteOrdinal_neg ha]
  exact ⟨integerOrdinalNeg_mem ha, hb, hb0, hred⟩

private theorem norm_neg (p : Fraction V) : rationalOrdinalNeg (normalize p) = normalize (fractionNeg p) := by
  apply Eq.symm
  apply rationalOrdinalNormalize_eq_of_reduced (integerOrdinalNeg_mem p.1.property)
    p.2.property.1 p.2.property.2 (rationalOrdinalNeg_mem (normalize_mem p))
  unfold rationalOrdinalNeg
  rw [pairFirst_kpair, pairSecond_kpair]
  change ((-p.1) * denCode (fractionParts (normalize_mem p)).2).val =
    ((-(fractionParts (normalize_mem p)).1) * denCode p.2).val
  rw [num_neg_mul, num_neg_mul]
  exact congrArg (fun x : Numerator V => (-x).val) (normalize_cross p)

/-- **Source:** Jech, Chapter 4, rational negation, pp. 37–39.
**Statement:** Negating a normalized fraction is equivalent to negating the raw numerator before normalizing.
**Proof:** Negate both sides of the defining cross-product equation.
**Formalization:** The raw denominator is unchanged. -/
theorem rationalOrdinalNeg_normalize {a b : V} (ha : a ∈ˢ integerSet)
    (hb : b ∈ˢ (omega : V)) (hb0 : b ≠ empty) :
    rationalOrdinalNeg (rationalOrdinalNormalize a b) = rationalOrdinalNormalize (integerOrdinalNeg a) b :=
  norm_neg (⟨a, ha⟩, ⟨b, hb, hb0⟩)

private def denOne : Denominator V := ⟨vsucc empty, vsucc_mem_omega empty_mem_omega, vsucc_ne_empty _⟩

private def numZero : Numerator V := ⟨sumLeft empty, ordinalCode_mem empty_mem_omega⟩

private def zeroFraction : Fraction V := (numZero, denOne)
private def oneFraction : Fraction V := (denCode denOne, denOne)

private theorem normalize_zero : normalize (zeroFraction : Fraction V) = rationalOrdinalZero := by
  simpa only [normalize, zeroFraction, numZero, denOne, fractionParts, rationalOrdinalZero,
    pairFirst_kpair, pairSecond_kpair] using normalize_parts (rationalOrdinalZero_mem (V := V))

private theorem normalize_one : normalize (oneFraction : Fraction V) = rationalOrdinalOne := by
  simpa only [normalize, oneFraction, denCode, denOne, fractionParts, rationalOrdinalOne,
    pairFirst_kpair, pairSecond_kpair] using normalize_parts (rationalOrdinalOne_mem (V := V))

private theorem num_mul_one (a : Numerator V) : a * denCode denOne = a :=
  Subtype.ext (integerOrdinalMul_one a.property)

private theorem num_one_mul (a : Numerator V) : denCode denOne * a = a :=
  Subtype.ext (integerOrdinalOne_mul a.property)

private theorem num_mul_zero (a : Numerator V) : a * numZero = numZero :=
  Subtype.ext (integerOrdinalMul_zero a.property)

private theorem num_zero_mul (a : Numerator V) : numZero * a = numZero :=
  Subtype.ext (integerOrdinalZero_mul a.property)

private theorem num_add_zero (a : Numerator V) : a + numZero = a :=
  Subtype.ext (integerOrdinalAdd_zero a.property)

private theorem num_add_neg (a : Numerator V) : a + (-a) = numZero :=
  Subtype.ext (integerOrdinalAdd_neg a.property)

private theorem den_mul_one (a : Denominator V) : a * denOne = a :=
  Subtype.ext (ordinalMul_one (ordinal_natural a.property.1))

/-- **Source:** Jech, Chapter 4, rational addition, pp. 37–39.
**Statement:** Ordinal rational addition is commutative.
**Proof:** Exchanging the fractions leaves the raw sum unchanged.
**Formalization:** The numerator sum and the denominator product are commutative. -/
theorem rationalOrdinalAdd_comm {p q : V} (hp : p ∈ˢ (rationalOrdinalSet : V)) (hq : q ∈ˢ rationalOrdinalSet) :
    rationalOrdinalAdd p q = rationalOrdinalAdd q p := by
  rw [← normalize_parts hp, ← normalize_parts hq, normalize_add, normalize_add, fractionAdd_comm]

/-- **Source:** Jech, Chapter 4, rational addition, pp. 37–39.
**Statement:** Ordinal rational addition is associative.
**Proof:** Compute each raw sum over the product of the three denominators and compare the three numerator terms.
**Formalization:** Equality of the raw presentations implies equality of their reductions. -/
theorem rationalOrdinalAdd_assoc {p q r : V} (hp : p ∈ˢ (rationalOrdinalSet : V))
    (hq : q ∈ˢ rationalOrdinalSet) (hr : r ∈ˢ rationalOrdinalSet) :
    rationalOrdinalAdd (rationalOrdinalAdd p q) r = rationalOrdinalAdd p (rationalOrdinalAdd q r) := by
  rw [← normalize_parts hp, ← normalize_parts hq, ← normalize_parts hr, normalize_add, normalize_add,
    normalize_add, normalize_add]
  apply congrArg normalize
  apply Prod.ext
  · simp only [fractionAdd, denCode_mul, num_add_mul]
    simp only [num_add_assoc, num_add_comm, num_add_left_comm, num_mul_comm, num_mul_left_comm]
  · exact den_mul_assoc _ _ _

/-- **Source:** Jech, Chapter 4, rational addition, pp. 37–39.
**Statement:** Ordinal rational zero is a right additive identity.
**Proof:** The raw numerator stays the same and the denominator is multiplied by one.
**Formalization:** The normalized output is the original reduced code. -/
theorem rationalOrdinalAdd_zero {p : V} (hp : p ∈ˢ (rationalOrdinalSet : V)) :
    rationalOrdinalAdd p rationalOrdinalZero = p := by
  calc
    _ = rationalOrdinalAdd (normalize (fractionParts hp)) (normalize zeroFraction) := by
      rw [normalize_parts hp, normalize_zero]
    _ = normalize (fractionParts hp) := by
      rw [normalize_add]
      apply congrArg normalize
      apply Prod.ext
      · simp only [fractionAdd, zeroFraction, num_mul_one, num_zero_mul, num_add_zero]
      · exact den_mul_one _
    _ = p := normalize_parts hp

/-- **Source:** Jech, Chapter 4, rational addition, pp. 37–39.
**Statement:** Ordinal rational zero is a left additive identity.
**Proof:** Commute the summands and use the right identity.
**Formalization:** The ordinal zero fraction lies in the reduced carrier. -/
theorem rationalOrdinalZero_add {p : V} (hp : p ∈ˢ (rationalOrdinalSet : V)) :
    rationalOrdinalAdd rationalOrdinalZero p = p := by
  rw [rationalOrdinalAdd_comm rationalOrdinalZero_mem hp, rationalOrdinalAdd_zero hp]

/-- **Source:** Jech, Chapter 4, rational negation, pp. 37–39.
**Statement:** A reduced ordinal fraction added to its negative gives zero.
**Proof:** Over the common denominator the crossed numerator terms cancel. The resulting zero numerator gives the same cross products as canonical zero.
**Formalization:** This proves equality of reduced internal zero codes. -/
theorem rationalOrdinalAdd_neg {p : V} (hp : p ∈ˢ (rationalOrdinalSet : V)) :
    rationalOrdinalAdd p (rationalOrdinalNeg p) = rationalOrdinalZero := by
  rw [← normalize_parts hp, norm_neg, normalize_add, ← normalize_zero]
  apply normalize_eq_iff.mpr
  let a := fractionParts hp
  change (a.1 * denCode a.2 + (-a.1) * denCode a.2) * denCode denOne =
    numZero * denCode (a.2 * a.2)
  rw [num_neg_mul, num_add_neg, num_mul_one, num_zero_mul]

/-- **Source:** Jech, Chapter 4, rational negation, pp. 37–39.
**Statement:** The negative of an ordinal fraction added to the original fraction gives zero.
**Proof:** Commute the summands and use additive cancellation.
**Formalization:** The negation has its own reduced carrier proof. -/
theorem rationalOrdinalNeg_add {p : V} (hp : p ∈ˢ (rationalOrdinalSet : V)) :
    rationalOrdinalAdd (rationalOrdinalNeg p) p = rationalOrdinalZero := by
  rw [rationalOrdinalAdd_comm (rationalOrdinalNeg_mem hp) hp, rationalOrdinalAdd_neg hp]

/-- **Source:** Jech, Chapter 4, rational multiplication, pp. 37–39.
**Statement:** Ordinal rational multiplication is commutative.
**Proof:** Exchange the factors in the raw numerator and denominator products.
**Formalization:** Both products commute on their own internal carriers. -/
theorem rationalOrdinalMul_comm {p q : V} (hp : p ∈ˢ (rationalOrdinalSet : V)) (hq : q ∈ˢ rationalOrdinalSet) :
    rationalOrdinalMul p q = rationalOrdinalMul q p := by
  rw [← normalize_parts hp, ← normalize_parts hq, normalize_mul, normalize_mul, fractionMul_comm]

/-- **Source:** Jech, Chapter 4, rational multiplication, pp. 37–39.
**Statement:** Ordinal rational multiplication is associative.
**Proof:** Both groupings give the same raw products of the three numerators and three denominators.
**Formalization:** Associativity of the signed integer and finite ordinal multiplications suffices. -/
theorem rationalOrdinalMul_assoc {p q r : V} (hp : p ∈ˢ (rationalOrdinalSet : V))
    (hq : q ∈ˢ rationalOrdinalSet) (hr : r ∈ˢ rationalOrdinalSet) :
    rationalOrdinalMul (rationalOrdinalMul p q) r = rationalOrdinalMul p (rationalOrdinalMul q r) := by
  rw [← normalize_parts hp, ← normalize_parts hq, ← normalize_parts hr, normalize_mul, normalize_mul,
    normalize_mul, normalize_mul]
  exact congrArg normalize (Prod.ext (num_mul_assoc _ _ _) (den_mul_assoc _ _ _))

/-- **Source:** Jech, Chapter 4, rational multiplication, pp. 37–39.
**Statement:** Ordinal rational one is a right multiplicative identity.
**Proof:** Multiplying both coordinates by their own unit leaves the raw pair unchanged.
**Formalization:** The unit is the reduced fraction one over one. -/
theorem rationalOrdinalMul_one {p : V} (hp : p ∈ˢ (rationalOrdinalSet : V)) :
    rationalOrdinalMul p rationalOrdinalOne = p := by
  calc
    _ = rationalOrdinalMul (normalize (fractionParts hp)) (normalize oneFraction) := by
      rw [normalize_parts hp, normalize_one]
    _ = normalize (fractionParts hp) := by
      rw [normalize_mul]
      exact congrArg normalize (Prod.ext (num_mul_one _) (den_mul_one _))
    _ = p := normalize_parts hp

/-- **Source:** Jech, Chapter 4, rational multiplication, pp. 37–39.
**Statement:** Ordinal rational one is a left multiplicative identity.
**Proof:** Commute the factors and apply the right identity.
**Formalization:** The ordinal unit fraction lies in the reduced carrier. -/
theorem rationalOrdinalOne_mul {p : V} (hp : p ∈ˢ (rationalOrdinalSet : V)) :
    rationalOrdinalMul rationalOrdinalOne p = p := by
  rw [rationalOrdinalMul_comm rationalOrdinalOne_mem hp, rationalOrdinalMul_one hp]

/-- **Source:** Jech, Chapter 4, rational multiplication, pp. 37–39.
**Statement:** Multiplication by ordinal rational zero gives zero.
**Proof:** The numerator product is zero, so both cross products with canonical zero vanish.
**Formalization:** The product law includes a normalized zero denominator code of one. -/
theorem rationalOrdinalMul_zero {p : V} (hp : p ∈ˢ (rationalOrdinalSet : V)) :
    rationalOrdinalMul p rationalOrdinalZero = rationalOrdinalZero := by
  rw [← normalize_parts hp, ← normalize_zero, normalize_mul]
  apply normalize_eq_iff.mpr
  change ((fractionParts hp).1 * numZero) * denCode denOne =
    numZero * denCode ((fractionParts hp).2 * denOne)
  rw [num_mul_zero, num_mul_one, num_zero_mul]

/-- **Source:** Jech, Chapter 4, rational distributivity, pp. 37–39.
**Statement:** Ordinal rational multiplication distributes over a sum on the right.
**Proof:** Cross-multiply the two raw fractions. Distributing numerator products gives the same signed integer terms on both sides.
**Formalization:** The temporary common denominators need not be reduced. -/
theorem rationalOrdinalMul_add {p q r : V} (hp : p ∈ˢ (rationalOrdinalSet : V))
    (hq : q ∈ˢ rationalOrdinalSet) (hr : r ∈ˢ rationalOrdinalSet) :
    rationalOrdinalMul p (rationalOrdinalAdd q r) =
      rationalOrdinalAdd (rationalOrdinalMul p q) (rationalOrdinalMul p r) := by
  rw [← normalize_parts hp, ← normalize_parts hq, ← normalize_parts hr, normalize_add, normalize_mul,
    normalize_mul, normalize_mul, normalize_add]
  apply normalize_eq_iff.mpr
  simp only [FractionEqual, fractionAdd, fractionMul, denCode_mul, num_add_mul, num_mul_add]
  simp only [num_add_comm, num_mul_comm, num_mul_left_comm]

/-- **Source:** Jech, Chapter 4, rational zero, pp. 37–39.
**Statement:** A reduced ordinal fraction with zero numerator is the canonical zero fraction.
**Proof:** Both cross products with the canonical zero code vanish.
**Formalization:** Equality is of the actual reduced pairs. -/
theorem rationalOrdinal_eq_zero_of_numerator {p : V} (hp : p ∈ˢ (rationalOrdinalSet : V))
    (h : pairFirst p = sumLeft empty) : p = rationalOrdinalZero := by
  rw [← normalize_parts hp, ← normalize_zero]
  apply normalize_eq_iff.mpr
  have he : (fractionParts hp).1 = numZero := Subtype.ext h
  change (fractionParts hp).1 * denCode denOne = numZero * denCode (fractionParts hp).2
  rw [he, num_zero_mul, num_zero_mul]

/-- **Source:** Jech, Chapter 4, rational reciprocal, pp. 37–39.
**Statement:** The ordinal reciprocal sends the canonical zero fraction to itself.
**Proof:** The absolute magnitude of the zero numerator is zero.
**Formalization:** This is the zero case of the internal reciprocal definition. -/
theorem rationalOrdinalInv_zero : rationalOrdinalInv (rationalOrdinalZero : V) = rationalOrdinalZero := by
  classical
  unfold rationalOrdinalInv rationalOrdinalZero
  simp only [pairFirst_kpair, integerAbsoluteOrdinal_left, ite_true]

open Classical in
private theorem numerator_signed_abs (a : Numerator V) (d : Denominator V)
    (hd : d.val = integerAbsoluteOrdinal a.val) :
    a = if IntegerOrdinalLT a.val (sumLeft empty) then -(denCode d) else denCode d := by
  classical
  have ha := integerOrdinalWithMagnitude_mul_nat a.property d.property.1
    (vsucc_mem_omega empty_mem_omega) ((ordinalMul_one_left (ordinal_natural d.property.1)).trans hd)
  rw [integerOrdinalMul_one (integerOrdinalWithMagnitude_mem d.property.1),
    integerOrdinalWithMagnitude_sign a.property d.property.1] at ha
  by_cases h : IntegerOrdinalLT a.val (sumLeft empty)
  · rw [ite_eq_left h] at ha ⊢
    exact Subtype.ext ha.symm
  · rw [ite_eq_right h] at ha ⊢
    exact Subtype.ext ha.symm

private theorem num_mul_neg (a b : Numerator V) : a * (-b) = -(a * b) :=
  Subtype.ext (integerOrdinalMul_neg a.property b.property)

private theorem num_neg_neg (a : Numerator V) : -(-a) = a :=
  Subtype.ext (integerOrdinalNeg_neg a.property)

/-- **Source:** Jech, Chapter 4, reciprocal in the rational field, pp. 37–39.
**Statement:** A nonzero reduced ordinal fraction multiplied by its reciprocal gives one.
**Proof:** The reciprocal denominator is the absolute numerator. It carries the original sign to its numerator so that the two signs cancel in the product.
**Formalization:** The resulting raw numerator is the nonnegative code of the product denominator, hence the fraction reduces to the internal unit. -/
theorem rationalOrdinalMul_inv_cancel {p : V} (hp : p ∈ˢ (rationalOrdinalSet : V))
    (hp0 : p ≠ rationalOrdinalZero) : rationalOrdinalMul p (rationalOrdinalInv p) = rationalOrdinalOne := by
  classical
  let f := fractionParts hp
  have hn : integerAbsoluteOrdinal f.1.val ≠ empty := fun h =>
    hp0 (rationalOrdinal_eq_zero_of_numerator hp ((integerAbsoluteOrdinal_eq_empty_iff f.1.property).mp h))
  let d : Denominator V := ⟨integerAbsoluteOrdinal f.1.val, integerAbsoluteOrdinal_mem f.1.property, hn⟩
  let signed (n : Denominator V) : Numerator V :=
    if IntegerOrdinalLT f.1.val (sumLeft empty) then -(denCode n) else denCode n
  let reciprocal : Fraction V := (signed f.2, d)
  have hinv : rationalOrdinalInv p = normalize reciprocal := by
    unfold rationalOrdinalInv
    dsimp only
    have hn' : integerAbsoluteOrdinal (pairFirst p) ≠ empty := hn
    rw [ite_eq_right hn']
    by_cases h : IntegerOrdinalLT f.1.val (sumLeft empty)
    · have h' : IntegerOrdinalLT (pairFirst p) (sumLeft empty) := h
      rw [ite_eq_left h']
      simp only [normalize, reciprocal, signed, ite_eq_left h]
      rfl
    · have h' : ¬ IntegerOrdinalLT (pairFirst p) (sumLeft empty) := h
      rw [ite_eq_right h']
      simp only [normalize, reciprocal, signed, ite_eq_right h]
      rfl
  have hsigned : f.1 = signed d := numerator_signed_abs f.1 d rfl
  calc
    _ = rationalOrdinalMul (normalize f) (normalize reciprocal) := by
      rw [← hinv]
      exact congrArg (fun a => rationalOrdinalMul a (rationalOrdinalInv p)) (normalize_parts hp).symm
    _ = normalize oneFraction := by
      rw [normalize_mul]
      apply normalize_eq_iff.mpr
      change (f.1 * signed f.2) * denCode denOne = denCode denOne * denCode (f.2 * d)
      rw [num_mul_one, num_one_mul, denCode_mul]
      calc
        f.1 * signed f.2 = signed d * signed f.2 := congrArg (fun a => a * signed f.2) hsigned
        _ = denCode f.2 * denCode d := by
          by_cases h : IntegerOrdinalLT f.1.val (sumLeft empty)
          · simp only [signed, ite_eq_left h, num_neg_mul, num_mul_neg, num_neg_neg]
            exact num_mul_comm _ _
          · simp only [signed, ite_eq_right h]
            exact num_mul_comm _ _
    _ = rationalOrdinalOne := normalize_one

/-- **Source:** Jech, Chapter 4, the rational ordered field, pp. 37–39.
**Statement:** The ordinal rational zero fraction lies strictly below the ordinal unit fraction.
**Proof:** Both denominators are one. The crossed products compare the two integer numerators directly.
**Formalization:** The constants use only first-tag integers and the finite ordinal one. -/
theorem rationalOrdinalZero_lt_one :
    RationalOrdinalLT (rationalOrdinalZero : V) rationalOrdinalOne := by
  simp only [RationalOrdinalLT, rationalOrdinalZero, rationalOrdinalOne, pairFirst_kpair, pairSecond_kpair,
    integerOrdinalMul_one (ordinalCode_mem empty_mem_omega),
    integerOrdinalMul_one (ordinalCode_mem (vsucc_mem_omega empty_mem_omega))]
  exact integerOrdinalZero_lt_one

end

end Jech.Chapter04
