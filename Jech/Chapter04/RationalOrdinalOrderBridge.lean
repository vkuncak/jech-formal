import Jech.Chapter04.RationalOrdinalArithmeticBridge
import Jech.Chapter04.RationalOrdinalOrder

/-!
# Using ordinal order at the previous rational interface

The original comparison uses zero when applied to a malformed code.
Replacing such inputs by the ordinal zero code implements exactly this
same convention. This allows existing predicates to use native order
transitivity and density while preserving their established meanings.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem value_codeOrZero (p : V) : rationalValue (rationalOrdinalCodeOrZero p) = rationalValue p := by
  classical
  by_cases hp : p ∈ˢ (rationalOrdinalSet : V)
  · rw [rationalOrdinalCodeOrZero, ite_eq_left hp]
  · rw [rationalOrdinalCodeOrZero, ite_eq_right hp]
    change rationalValue (rationalCode (0 : Rat) : V) = rationalValue p
    have hnf : ¬ ∃ q : Rat, p = rationalCode q := fun he =>
      hp ((rationalOrdinalSet_eq_rationalSet (V := V)).symm ▸ mem_rationalSet.mpr he)
    rw [rationalValue_code, rationalValue, dite_eq_right hnf]

/-- **Source:** Jech, Chapter 4, rational number representation, pp. 38–39.
**Statement:** Totalizing the ordinal code agrees with decoding and re-encoding it.
**Proof:** The totalized code is a carrier member and decodes to the same rational value.
**Formalization:** This comparison includes malformed inputs.
-/
theorem rationalOrdinalCodeOrZero_eq_code (p : V) :
    rationalOrdinalCodeOrZero p = rationalCode (rationalValue p) := by
  have hp := rationalOrdinalCodeOrZero_mem p
  rw [rationalOrdinalSet_eq_rationalSet] at hp
  exact (rationalCode_value hp).symm.trans (congrArg rationalCode (value_codeOrZero p))

/-- **Source:** Jech, Chapter 4, order of the rational numbers, pp. 38–39.
**Statement:** The earlier totalized rational comparison is the ordinal comparison of the corresponding totalized codes.
**Proof:** On the reduced carrier the order comparison is exact. Both totalizations choose the same zero point when needed.
**Formalization:** The bridge also holds when either input is outside the rational carrier. -/
theorem rationalLT_iff_ordinalCodeOrZero {p q : V} :
    RationalLT p q ↔ RationalOrdinalLT (rationalOrdinalCodeOrZero p) (rationalOrdinalCodeOrZero q) := by
  have hc := rationalOrdinalSet_eq_rationalSet (V := V)
  rw [rationalOrdinalLT_iff (hc ▸ rationalOrdinalCodeOrZero_mem p) (hc ▸ rationalOrdinalCodeOrZero_mem q)]
  unfold RationalLT
  rw [value_codeOrZero, value_codeOrZero]

/-- **Source:** Jech, Chapter 4, order of the rational numbers, pp. 38–39.
**Statement:** The earlier totalized rational comparison is transitive on arbitrary inputs.
**Proof:** Replace both comparisons by the ordinal order on the three totalized codes and use its transitivity.
**Formalization:** The final comparison uses the existing predicate while the order argument uses internal codes. -/
theorem rationalLT_trans_via_ordinal {p q r : V} (hpq : RationalLT p q) (hqr : RationalLT q r) : RationalLT p r :=
  rationalLT_iff_ordinalCodeOrZero.mpr (rationalOrdinalLT_linearOrder.trans
    (rationalOrdinalCodeOrZero_mem p) (rationalOrdinalCodeOrZero_mem q) (rationalOrdinalCodeOrZero_mem r)
    (rationalLT_iff_ordinalCodeOrZero.mp hpq) (rationalLT_iff_ordinalCodeOrZero.mp hqr))

/-- **Source:** Jech, Chapter 4, order of the rational numbers, pp. 38–39.
**Statement:** The earlier totalized rational comparison is irreflexive.
**Proof:** Use irreflexivity of the ordinal order on the totalized code.
**Formalization:** Totalization assigns an internal carrier member even to a malformed input. -/
theorem rationalLT_irrefl_via_ordinal (p : V) : ¬ RationalLT p p :=
  fun h => rationalOrdinalLT_linearOrder.irrefl (rationalOrdinalCodeOrZero_mem p)
    (rationalLT_iff_ordinalCodeOrZero.mp h)

/-- **Source:** Jech, Chapter 4, density of the rational order, pp. 38–39.
**Statement:** The established rational comparison admits an intermediate rational whenever two carrier members are strictly ordered.
**Proof:** The ordinal order supplies the normalized mediant and its two strict comparisons.
**Formalization:** The witness is a member of the same internal rational carrier in both presentations. -/
theorem rational_between_via_ordinal {p q : V} (hp : p ∈ˢ (rationalSet : V)) (hq : q ∈ˢ rationalSet)
    (hpq : RationalLT p q) : ∃ r, r ∈ˢ rationalSet ∧ RationalLT p r ∧ RationalLT r q := by
  have hc := rationalOrdinalSet_eq_rationalSet (V := V)
  obtain ⟨r, hr, hpr, hrq⟩ := rationalOrdinalDenseOrder.between (hc.symm ▸ hp) (hc.symm ▸ hq)
    ((rationalOrdinalLT_iff hp hq).mpr hpq)
  have hr' : r ∈ˢ rationalSet := hc ▸ hr
  exact ⟨r, hr', (rationalOrdinalLT_iff hp hr').mp hpr, (rationalOrdinalLT_iff hr' hq).mp hrq⟩

end Jech.Chapter04
