import Jech.Chapter04.FiniteOrdinalGCD
import Jech.Chapter04.IntegerOrdinalScaling

/-!
# Normalization of an ordinal rational pair

Reduce the absolute numerator and positive denominator by their
greatest common divisor, then restore the numerator's sign. Equality
of two cross products gives equality of their positive and negative
magnitudes after scaling. This proves that each fraction has exactly
one reduced code, which bounded Separation recovers.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private def Cross (a b c d : V) : Prop :=
  integerOrdinalMul a (sumLeft d) = integerOrdinalMul c (sumLeft b)

private theorem cross_iff_parts {a b c d : V} (ha : a ∈ˢ integerSet) (hc : c ∈ˢ integerSet)
    (hb : b ∈ˢ (omega : V)) (hd : d ∈ˢ (omega : V)) :
    Cross a b c d ↔
      ordinalMul d (integerPositiveOrdinal a) = ordinalMul b (integerPositiveOrdinal c) ∧
      ordinalMul d (integerNegativeOrdinal a) = ordinalMul b (integerNegativeOrdinal c) := by
  obtain ⟨haP, haN⟩ := integerOrdinalParts_mul_nat ha hd
  obtain ⟨hcP, hcN⟩ := integerOrdinalParts_mul_nat hc hb
  constructor
  · intro h
    exact ⟨haP.symm.trans (congrArg integerPositiveOrdinal h |>.trans hcP),
      haN.symm.trans (congrArg integerNegativeOrdinal h |>.trans hcN)⟩
  · rintro ⟨hP, hN⟩
    have hbd : sumLeft d ∈ˢ (integerSet : V) := mem_cardinalSumCarrier.mpr (Or.inl ⟨d, hd, rfl⟩)
    have hbb : sumLeft b ∈ˢ (integerSet : V) := mem_cardinalSumCarrier.mpr (Or.inl ⟨b, hb, rfl⟩)
    exact integerOrdinalParts_injective (integerOrdinalMul_mem ha hbd) (integerOrdinalMul_mem hc hbb)
      (haP.trans (hP.trans hcP.symm)) (haN.trans (hN.trans hcN.symm))

private theorem crossProducts_trans {a b c d e f : V}
    (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) (hc : c ∈ˢ (omega : V))
    (hd : d ∈ˢ (omega : V)) (he : e ∈ˢ (omega : V)) (hf : f ∈ˢ (omega : V)) (hb0 : b ≠ empty)
    (h₁ : ordinalMul d a = ordinalMul b c) (h₂ : ordinalMul f a = ordinalMul b e) :
    ordinalMul f c = ordinalMul d e := by
  apply ordinalMul_left_cancel_finite hb hb0 (ordinalMul_mem_omega hf hc) (ordinalMul_mem_omega hd he)
  calc
    ordinalMul b (ordinalMul f c) = ordinalMul f (ordinalMul b c) := ordinalMul_left_comm_finite hb hf hc
    _ = ordinalMul f (ordinalMul d a) := congrArg (ordinalMul f) h₁.symm
    _ = ordinalMul d (ordinalMul f a) := ordinalMul_left_comm_finite hf hd ha
    _ = ordinalMul d (ordinalMul b e) := congrArg (ordinalMul d) h₂
    _ = ordinalMul b (ordinalMul d e) := ordinalMul_left_comm_finite hd hb he

private theorem cross_trans {a b c d e f : V} (ha : a ∈ˢ integerSet)
    (hc : c ∈ˢ integerSet) (he : e ∈ˢ integerSet) (hb : b ∈ˢ (omega : V))
    (hd : d ∈ˢ (omega : V)) (hf : f ∈ˢ (omega : V)) (hb0 : b ≠ empty)
    (h₁ : Cross a b c d) (h₂ : Cross a b e f) : Cross c d e f := by
  have h₁' := (cross_iff_parts ha hc hb hd).mp h₁
  have h₂' := (cross_iff_parts ha he hb hf).mp h₂
  refine (cross_iff_parts hc he hd hf).mpr ⟨?_, ?_⟩
  · exact crossProducts_trans (integerOrdinalParts_mem ha).1 hb (integerOrdinalParts_mem hc).1 hd
      (integerOrdinalParts_mem he).1 hf hb0 h₁'.1 h₂'.1
  · exact crossProducts_trans (integerOrdinalParts_mem ha).2 hb (integerOrdinalParts_mem hc).2 hd
      (integerOrdinalParts_mem he).2 hf hb0 h₁'.2 h₂'.2

private theorem reduced_cross_unique {c d e f : V}
    (hc : kpair c d ∈ˢ (rationalOrdinalSet : V)) (he : kpair e f ∈ˢ (rationalOrdinalSet : V))
    (hcross : Cross c d e f) : kpair c d = kpair e f := by
  obtain ⟨hcMem, hd, hd0, hcd⟩ := kpair_mem_rationalOrdinalSet.mp hc
  obtain ⟨heMem, hf, _, hef⟩ := kpair_mem_rationalOrdinalSet.mp he
  have hcAbs := integerAbsoluteOrdinal_mem hcMem
  have heAbs := integerAbsoluteOrdinal_mem heMem
  have hcdG := (finiteOrdinal_reduced_iff_gcd_one hcAbs hd).mp hcd
  have hefG := (finiteOrdinal_reduced_iff_gcd_one heAbs hf).mp hef
  have habs : ordinalMul (integerAbsoluteOrdinal c) f = ordinalMul (integerAbsoluteOrdinal e) d := by
    rw [ordinalMul_comm_finite hcAbs hf, ordinalMul_comm_finite heAbs hd,
      ← integerAbsoluteOrdinal_mul_nat hcMem hf, ← integerAbsoluteOrdinal_mul_nat heMem hd, hcross]
  have hdf := (finiteOrdinal_reduced_eq_of_cross hcAbs hd heAbs hf hd0 hcdG hefG habs).2
  subst f
  have h := (cross_iff_parts hcMem heMem hd hd).mp hcross
  exact congrArg (fun u => kpair u d) (integerOrdinalParts_injective hcMem heMem
    (ordinalMul_left_cancel_finite hd hd0 (integerOrdinalParts_mem hcMem).1 (integerOrdinalParts_mem heMem).1 h.1)
    (ordinalMul_left_cancel_finite hd hd0 (integerOrdinalParts_mem hcMem).2 (integerOrdinalParts_mem heMem).2 h.2))

/-- **Source:** Jech, Chapter 4, normalization of rational numbers,
pp. 37–39. **Statement:** A reduced code with the correct cross
products is the value returned by ordinal normalization.
**Proof:** Any two such codes have equal cross products to each
other and hence coincide. **Formalization:** The separated candidate
set is a singleton whose union is the reduced code. -/
theorem rationalOrdinalNormalize_eq_of_reduced {a b q : V}
    (ha : a ∈ˢ integerSet) (hb : b ∈ˢ (omega : V)) (hb0 : b ≠ empty)
    (hq : q ∈ˢ (rationalOrdinalSet : V))
    (hcross : integerOrdinalMul a (sumLeft (pairSecond q)) = integerOrdinalMul (pairFirst q) (sumLeft b)) :
    rationalOrdinalNormalize a b = q := by
  let S := sep rationalOrdinalSet (fun y => Cross a b (pairFirst y) (pairSecond y))
  change sUnion S = q
  have hsq : S = sing q := by
    apply ext
    intro y
    constructor
    · intro hy
      obtain ⟨hy, hyc⟩ := mem_sep.mp hy
      obtain ⟨c, _, d, _, rfl⟩ := mem_prod.mp (mem_sep.mp hq).1
      obtain ⟨e, _, f, _, rfl⟩ := mem_prod.mp (mem_sep.mp hy).1
      rw [pairFirst_kpair, pairSecond_kpair] at hyc hcross
      obtain ⟨hc, hd, _, _⟩ := kpair_mem_rationalOrdinalSet.mp hq
      obtain ⟨he, hf, _, _⟩ := kpair_mem_rationalOrdinalSet.mp hy
      exact mem_sing.mpr (reduced_cross_unique hq hy (cross_trans ha hc he hb hd hf hb0 hcross hyc)).symm
    · intro hy
      obtain rfl := mem_sing.mp hy
      exact mem_sep.mpr ⟨hq, hcross⟩
  rw [hsq, sUnion_sing]

/-- **Source:** Jech, Chapter 4, normalization of rational numbers,
pp. 37–39. **Statement:** A fraction with a valid numerator and positive
denominator normalizes to a reduced code with the same cross products.
**Proof:** Divide the magnitudes by their greatest common divisor and
restore the numerator's sign. The resulting pair is the unique element
of the bounded candidate set. **Formalization:** The proof constructs
and identifies the reduced pair entirely in the universe. -/
theorem rationalOrdinalNormalize_spec {a b : V} (ha : a ∈ˢ integerSet)
    (hb : b ∈ˢ (omega : V)) (hb0 : b ≠ empty) :
    rationalOrdinalNormalize a b ∈ˢ (rationalOrdinalSet : V) ∧
      integerOrdinalMul a (sumLeft (pairSecond (rationalOrdinalNormalize a b))) =
        integerOrdinalMul (pairFirst (rationalOrdinalNormalize a b)) (sumLeft b) := by
  obtain ⟨g, u, v, hg, _, hu, hv, hv0, hua, hvb, hred⟩ :=
    exists_finiteOrdinal_reduction (integerAbsoluteOrdinal_mem ha) hb hb0
  let c := integerOrdinalWithMagnitude a u
  have hc : c ∈ˢ integerSet := integerOrdinalWithMagnitude_mem hu
  have hcAbs : integerAbsoluteOrdinal c = u := integerOrdinalWithMagnitude_absolute hu
  have hred' : kpair c v ∈ˢ (rationalOrdinalSet : V) := by
    apply kpair_mem_rationalOrdinalSet.mpr
    refine ⟨hc, hv, hv0, (finiteOrdinal_reduced_iff_gcd_one (integerAbsoluteOrdinal_mem hc) hv).mpr ?_⟩
    rw [hcAbs]
    exact hred
  have he : integerOrdinalMul c (sumLeft g) = a := integerOrdinalWithMagnitude_mul_nat ha hu hg hua
  have ha' := (integerOrdinalParts_mul_nat hc hg)
  rw [he] at ha'
  have hcross : Cross a b c v := by
    refine (cross_iff_parts ha hc hb hv).mpr ⟨?_, ?_⟩
    · rw [ha'.1, ← hvb, ordinalMul_left_comm_finite hv hg (integerOrdinalParts_mem hc).1,
        ordinalMul_assoc (ordinal_natural hg) (ordinal_natural hv) (ordinal_natural (integerOrdinalParts_mem hc).1)]
    · rw [ha'.2, ← hvb, ordinalMul_left_comm_finite hv hg (integerOrdinalParts_mem hc).2,
        ordinalMul_assoc (ordinal_natural hg) (ordinal_natural hv) (ordinal_natural (integerOrdinalParts_mem hc).2)]
  have hcross' : integerOrdinalMul a (sumLeft (pairSecond (kpair c v))) =
      integerOrdinalMul (pairFirst (kpair c v)) (sumLeft b) := by
    rw [pairFirst_kpair, pairSecond_kpair]
    exact hcross
  rw [rationalOrdinalNormalize_eq_of_reduced ha hb hb0 hred' hcross']
  exact ⟨hred', hcross'⟩

/-- **Source:** Jech, Chapter 4, normalized fractions, pp. 37–39.
**Statement:** A fraction with denominator one is already reduced.
**Proof:** The numerator belongs to the integer carrier, and only one
divides one. **Formalization:** The denominator is the first successor
ordinal. -/
theorem kpair_unit_denominator_mem_rationalOrdinalSet {a : V} (ha : a ∈ˢ integerSet) :
    kpair a (vsucc empty) ∈ˢ (rationalOrdinalSet : V) :=
  kpair_mem_rationalOrdinalSet.mpr ⟨ha, vsucc_mem_omega empty_mem_omega, vsucc_ne_empty _,
    fun _ hd _ h => finiteOrdinalDivides_one hd h⟩

private theorem rationalOrdinalParts {p : V} (hp : p ∈ˢ (rationalOrdinalSet : V)) :
    pairFirst p ∈ˢ (integerSet : V) ∧ pairSecond p ∈ˢ (omega : V) ∧ pairSecond p ≠ empty := by
  obtain ⟨a, _, b, _, rfl⟩ := mem_prod.mp (mem_sep.mp hp).1
  have h := kpair_mem_rationalOrdinalSet.mp hp
  rw [pairFirst_kpair, pairSecond_kpair]
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem sumLeft_integer_mem {n : V} (hn : n ∈ˢ (omega : V)) : sumLeft n ∈ˢ (integerSet : V) :=
  mem_cardinalSumCarrier.mpr (Or.inl ⟨n, hn, rfl⟩)

/-- **Source:** Jech, Chapter 4, arithmetic of normalized fractions,
pp. 37–39. **Statement:** The sum of ordinal rational codes is a
reduced ordinal rational code. **Proof:** The cross-product numerator
is integral and the product of the denominators is positive, so the
raw fraction has a reduced representative. **Formalization:** The
closure proof uses ordinal normalization directly. -/
theorem rationalOrdinalAdd_mem {p q : V} (hp : p ∈ˢ (rationalOrdinalSet : V))
    (hq : q ∈ˢ (rationalOrdinalSet : V)) : rationalOrdinalAdd p q ∈ˢ (rationalOrdinalSet : V) := by
  obtain ⟨hpN, hpD, hpD0⟩ := rationalOrdinalParts hp
  obtain ⟨hqN, hqD, hqD0⟩ := rationalOrdinalParts hq
  exact (rationalOrdinalNormalize_spec (integerOrdinalAdd_mem
    (integerOrdinalMul_mem hpN (sumLeft_integer_mem hqD))
    (integerOrdinalMul_mem hqN (sumLeft_integer_mem hpD))) (ordinalMul_mem_omega hpD hqD)
    (ordinalMul_ne_zero (ordinal_natural hpD) hpD0 (ordinal_natural hqD) hqD0)).1

/-- **Source:** Jech, Chapter 4, arithmetic of normalized fractions,
pp. 37–39. **Statement:** The product of ordinal rational codes is a
reduced ordinal rational code. **Proof:** Products preserve integer
membership and positivity of denominators, and normalization reduces
the pair. **Formalization:** Use the internal product of finite ordinals. -/
theorem rationalOrdinalMul_mem {p q : V} (hp : p ∈ˢ (rationalOrdinalSet : V))
    (hq : q ∈ˢ (rationalOrdinalSet : V)) : rationalOrdinalMul p q ∈ˢ (rationalOrdinalSet : V) := by
  obtain ⟨hpN, hpD, hpD0⟩ := rationalOrdinalParts hp
  obtain ⟨hqN, hqD, hqD0⟩ := rationalOrdinalParts hq
  exact (rationalOrdinalNormalize_spec (integerOrdinalMul_mem hpN hqN) (ordinalMul_mem_omega hpD hqD)
    (ordinalMul_ne_zero (ordinal_natural hpD) hpD0 (ordinal_natural hqD) hqD0)).1

/-- **Source:** Jech, Chapter 4, arithmetic of normalized fractions,
pp. 37–39. **Statement:** The reciprocal of an ordinal rational code
is an ordinal rational code. **Proof:** In the zero case it is the
zero code. Otherwise, the new numerator is an integer with the
appropriate sign, and its denominator is a nonzero magnitude.
**Formalization:** Both cases construct actual reduced pairs. -/
theorem rationalOrdinalInv_mem {p : V} (hp : p ∈ˢ (rationalOrdinalSet : V)) :
    rationalOrdinalInv p ∈ˢ (rationalOrdinalSet : V) := by
  classical
  obtain ⟨hpN, hpD, _⟩ := rationalOrdinalParts hp
  unfold rationalOrdinalInv
  dsimp only
  by_cases hne : integerAbsoluteOrdinal (pairFirst p) = empty
  · rw [ite_eq_left hne]
    exact kpair_unit_denominator_mem_rationalOrdinalSet (sumLeft_integer_mem empty_mem_omega)
  · rw [ite_eq_right hne]
    apply (rationalOrdinalNormalize_spec _ (integerAbsoluteOrdinal_mem hpN) hne).1
    split
    · exact integerOrdinalNeg_mem (sumLeft_integer_mem hpD)
    · exact sumLeft_integer_mem hpD

end Jech.Chapter04
