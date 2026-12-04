import Jech.Chapter04.RationalOrdinalOrder
import Jech.Chapter04.RationalOrdinalRing

/-!
# Order of products and reciprocals of ordinal rationals

Multiplication by a positive ordinal rational preserves and reflects
strict order. The proof translates an inequality to a positive difference,
then multiplies and translates back. The inverse laws turn comparisons of
positive reciprocals into reversed comparisons of the original fractions.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

private theorem mul_lt_mul_of_pos_left {a b c : V} (ha : a ∈ˢ (rationalOrdinalSet : V))
    (hb : b ∈ˢ rationalOrdinalSet) (hc : c ∈ˢ rationalOrdinalSet)
    (hc0 : RationalOrdinalLT rationalOrdinalZero c) (hab : RationalOrdinalLT a b) :
    RationalOrdinalLT (rationalOrdinalMul c a) (rationalOrdinalMul c b) := by
  let a' := rationalOrdinalNeg a
  have ha' : a' ∈ˢ rationalOrdinalSet := rationalOrdinalNeg_mem ha
  have hz : rationalOrdinalAdd a' a = rationalOrdinalZero := rationalOrdinalNeg_add ha
  have hdiff := (rationalOrdinalAdd_lt_add_left_iff ha hb ha').mpr hab
  rw [hz] at hdiff
  have hm := rationalOrdinalMul_pos hc (rationalOrdinalAdd_mem ha' hb) hc0 hdiff
  rw [rationalOrdinalMul_add hc ha' hb] at hm
  have hz' : rationalOrdinalAdd (rationalOrdinalMul c a') (rationalOrdinalMul c a) = rationalOrdinalZero := by
    rw [← rationalOrdinalMul_add hc ha' ha, hz, rationalOrdinalMul_zero hc]
  change RationalOrdinalLT rationalOrdinalZero _ at hm
  rw [← hz'] at hm
  exact (rationalOrdinalAdd_lt_add_left_iff (rationalOrdinalMul_mem hc ha) (rationalOrdinalMul_mem hc hb)
    (rationalOrdinalMul_mem hc ha')).mp hm

/-- **Source:** Jech, Chapter 4, the ordered rational field, pp. 37–39.
**Statement:** Multiplication on the left by a positive ordinal rational preserves and reflects strict order.
**Proof:** A positive multiple of a positive difference is positive. Trichotomy then reflects the original comparison.
**Formalization:** The factors, arithmetic, and comparisons refer to the internal rational carrier. -/
theorem rationalOrdinalMul_lt_mul_left_iff {a b c : V} (ha : a ∈ˢ (rationalOrdinalSet : V))
    (hb : b ∈ˢ rationalOrdinalSet) (hc : c ∈ˢ rationalOrdinalSet)
    (hc0 : RationalOrdinalLT rationalOrdinalZero c) :
    RationalOrdinalLT (rationalOrdinalMul c a) (rationalOrdinalMul c b) ↔ RationalOrdinalLT a b := by
  constructor
  · intro h
    rcases rationalOrdinalLT_linearOrder.trichotomy ha hb with hab | he | hba
    · exact hab
    · subst b
      exact (rationalOrdinalLT_linearOrder.irrefl (rationalOrdinalMul_mem hc ha) h).elim
    · exact (rationalOrdinalLT_linearOrder.toIsStrictOrderOn.asymm
        (rationalOrdinalMul_mem hc ha) (rationalOrdinalMul_mem hc hb) h
        (mul_lt_mul_of_pos_left hb ha hc hc0 hba)).elim
  · exact mul_lt_mul_of_pos_left ha hb hc hc0

/-- **Source:** Jech, Chapter 4, the ordered rational field, pp. 37–39.
**Statement:** Multiplication on the right by a positive ordinal rational preserves and reflects strict order.
**Proof:** Commute the two products and apply the left multiplication law.
**Formalization:** The same positive internal factor occurs in both products. -/
theorem rationalOrdinalMul_lt_mul_right_iff {a b c : V} (ha : a ∈ˢ (rationalOrdinalSet : V))
    (hb : b ∈ˢ rationalOrdinalSet) (hc : c ∈ˢ rationalOrdinalSet)
    (hc0 : RationalOrdinalLT rationalOrdinalZero c) :
    RationalOrdinalLT (rationalOrdinalMul a c) (rationalOrdinalMul b c) ↔ RationalOrdinalLT a b := by
  rw [rationalOrdinalMul_comm ha hc, rationalOrdinalMul_comm hb hc, rationalOrdinalMul_lt_mul_left_iff ha hb hc hc0]

/-- **Source:** Jech, Chapter 4, the ordered rational field, pp. 37–39.
**Statement:** Negation reverses strict ordinal rational order.
**Proof:** Add the sum of the original inputs to both negatives and cancel opposite summands.
**Formalization:** The arithmetic agrees on the internal rational carrier. -/
theorem rationalOrdinalNeg_lt_neg_iff {a b : V} (ha : a ∈ˢ (rationalOrdinalSet : V))
    (hb : b ∈ˢ rationalOrdinalSet) :
    RationalOrdinalLT (rationalOrdinalNeg a) (rationalOrdinalNeg b) ↔ RationalOrdinalLT b a := by
  have hna := rationalOrdinalNeg_mem ha
  have hnb := rationalOrdinalNeg_mem hb
  have hl : rationalOrdinalAdd (rationalOrdinalAdd a b) (rationalOrdinalNeg a) = b := by
    rw [rationalOrdinalAdd_comm ha hb, rationalOrdinalAdd_assoc hb ha hna,
      rationalOrdinalAdd_neg ha, rationalOrdinalAdd_zero hb]
  have hr : rationalOrdinalAdd (rationalOrdinalAdd a b) (rationalOrdinalNeg b) = a := by
    rw [rationalOrdinalAdd_assoc ha hb hnb, rationalOrdinalAdd_neg hb, rationalOrdinalAdd_zero ha]
  have h := (rationalOrdinalAdd_lt_add_left_iff hna hnb (rationalOrdinalAdd_mem ha hb)).symm
  rw [hl, hr] at h
  exact h

/-- **Source:** Jech, Chapter 4, the ordered rational field, pp. 37–39.
**Statement:** The negative of ordinal rational zero is zero.
**Proof:** Add zero to its negative and apply the additive inverse and identity laws.
**Formalization:** The zero of the actual normalized rational carrier is used. -/
theorem rationalOrdinalNeg_zero : rationalOrdinalNeg (rationalOrdinalZero : V) = rationalOrdinalZero := by
  have h := rationalOrdinalNeg_add (rationalOrdinalZero_mem (V := V))
  rw [rationalOrdinalAdd_zero (rationalOrdinalNeg_mem rationalOrdinalZero_mem)] at h
  exact h

/-- **Source:** Jech, Chapter 4, the ordered rational field, pp. 37–39.
**Statement:** The negative of an ordinal rational is positive exactly when the rational is negative.
**Proof:** Specialize the order reversal of negation at zero.
**Formalization:** Both signs are strict comparisons with the same internal zero. -/
theorem rationalOrdinalNeg_pos_iff {a : V} (ha : a ∈ˢ (rationalOrdinalSet : V)) :
    RationalOrdinalLT rationalOrdinalZero (rationalOrdinalNeg a) ↔ RationalOrdinalLT a rationalOrdinalZero := by
  have h := rationalOrdinalNeg_lt_neg_iff (rationalOrdinalZero_mem (V := V)) ha
  rw [rationalOrdinalNeg_zero] at h
  exact h

/-- **Source:** Jech, Chapter 4, the ordered rational field, pp. 37–39.
**Statement:** The reciprocal of a positive ordinal rational is positive.
**Proof:** Multiply the comparison by the positive input. The resulting comparison is zero below one.
**Formalization:** The reciprocal is the normalized internal fraction. -/
theorem rationalOrdinalInv_pos {a : V} (ha : a ∈ˢ (rationalOrdinalSet : V))
    (ha0 : RationalOrdinalLT rationalOrdinalZero a) : RationalOrdinalLT rationalOrdinalZero (rationalOrdinalInv a) := by
  have hne : a ≠ rationalOrdinalZero := fun he =>
    rationalOrdinalLT_linearOrder.irrefl rationalOrdinalZero_mem (he ▸ ha0)
  apply (rationalOrdinalMul_lt_mul_left_iff rationalOrdinalZero_mem (rationalOrdinalInv_mem ha) ha ha0).mp
  rw [rationalOrdinalMul_zero ha, rationalOrdinalMul_inv_cancel ha hne]
  exact rationalOrdinalZero_lt_one

/-- **Source:** Jech, Chapter 4, the ordered rational field, pp. 37–39.
**Statement:** Taking reciprocals reverses the order of positive ordinal rationals.
**Proof:** Multiply both sides successively by the two positive inputs and use the reciprocal equations.
**Formalization:** The proof uses no auxiliary ordered field outside the internal rational carrier. -/
theorem rationalOrdinalInv_lt_inv_iff {a b : V} (ha : a ∈ˢ (rationalOrdinalSet : V)) (hb : b ∈ˢ rationalOrdinalSet)
    (ha0 : RationalOrdinalLT rationalOrdinalZero a) (hb0 : RationalOrdinalLT rationalOrdinalZero b) :
    RationalOrdinalLT (rationalOrdinalInv a) (rationalOrdinalInv b) ↔ RationalOrdinalLT b a := by
  have hna : a ≠ rationalOrdinalZero := fun he =>
    rationalOrdinalLT_linearOrder.irrefl rationalOrdinalZero_mem (he ▸ ha0)
  have hnb : b ≠ rationalOrdinalZero := fun he =>
    rationalOrdinalLT_linearOrder.irrefl rationalOrdinalZero_mem (he ▸ hb0)
  have hia := rationalOrdinalInv_mem ha
  have hib := rationalOrdinalInv_mem hb
  have h := (rationalOrdinalMul_lt_mul_left_iff (rationalOrdinalMul_mem ha hia) (rationalOrdinalMul_mem ha hib) hb hb0).trans
    (rationalOrdinalMul_lt_mul_left_iff hia hib ha ha0)
  have hright : rationalOrdinalMul b (rationalOrdinalMul a (rationalOrdinalInv b)) = a := by
    rw [← rationalOrdinalMul_assoc hb ha hib, rationalOrdinalMul_comm hb ha,
      rationalOrdinalMul_assoc ha hb hib, rationalOrdinalMul_inv_cancel hb hnb, rationalOrdinalMul_one ha]
  rw [rationalOrdinalMul_inv_cancel ha hna, rationalOrdinalMul_one hb, hright] at h
  exact h.symm

end Jech.Chapter04
