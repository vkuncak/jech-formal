import Jech.Chapter04.RealOrdinalCuts
import Jech.Chapter04.RationalOrdinalOrderOperations

/-!
# Arithmetic of principal ordinal rational cuts

Principal cuts preserve rational sums and negatives by strict
translation of the rational order. Each tagged integer embeds as the
principal cut of its unit-denominator fraction.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem add_right_lt_iff {a b c : V} (ha : a ∈ˢ rationalOrdinalSet)
    (hb : b ∈ˢ rationalOrdinalSet) (hc : c ∈ˢ rationalOrdinalSet) :
    RationalOrdinalLT (rationalOrdinalAdd a c) (rationalOrdinalAdd b c) ↔ RationalOrdinalLT a b := by
  rw [rationalOrdinalAdd_comm ha hc, rationalOrdinalAdd_comm hb hc]
  exact rationalOrdinalAdd_lt_add_left_iff ha hb hc

/-- **Source:** Jech, Chapter 4, sums of principal real cuts, pp. 37–39.
**Statement:** The sum of the principal cuts of two ordinal rationals is
the principal cut of their sum.
**Proof:** A sum of two strictly smaller rational members is smaller
than the proposed bound. For the reverse inclusion, use density between
the target minus the second bound and the first bound, then subtract
that witness from the target to obtain the second summand.
**Formalization:** All witnesses are normalized ordinal rational codes. -/
theorem rationalOrdinalReal_add {p q : V} (hp : p ∈ˢ rationalOrdinalSet)
    (hq : q ∈ˢ rationalOrdinalSet) :
    rationalOrdinalReal (rationalOrdinalAdd p q) = realOrdinalAdd (rationalOrdinalReal p) (rationalOrdinalReal q) := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hx, hlt⟩ := mem_principalCut.mp hx
    let y := rationalOrdinalAdd x (rationalOrdinalNeg q)
    have hnq := rationalOrdinalNeg_mem hq
    have hy := rationalOrdinalAdd_mem hx hnq
    have hyy : rationalOrdinalAdd y q = x := by
      rw [show y = rationalOrdinalAdd x (rationalOrdinalNeg q) from rfl,
        rationalOrdinalAdd_assoc hx hnq hq, rationalOrdinalNeg_add hq, rationalOrdinalAdd_zero hx]
    have hyp : RationalOrdinalLT y p := (add_right_lt_iff hy hp hq).mp (hyy.symm ▸ hlt)
    obtain ⟨a, ha, hya, hap⟩ := rationalOrdinalDenseOrder.between hy hp hyp
    let b := rationalOrdinalAdd x (rationalOrdinalNeg a)
    have hna := rationalOrdinalNeg_mem ha
    have hb := rationalOrdinalAdd_mem hx hna
    have hba : rationalOrdinalAdd a b = x := by
      rw [show b = rationalOrdinalAdd x (rationalOrdinalNeg a) from rfl,
        rationalOrdinalAdd_comm ha (rationalOrdinalAdd_mem hx hna),
        rationalOrdinalAdd_assoc hx hna ha, rationalOrdinalNeg_add ha, rationalOrdinalAdd_zero hx]
    have hxb : RationalOrdinalLT x (rationalOrdinalAdd a q) := hyy ▸ (add_right_lt_iff hy ha hq).mpr hya
    have hbq : RationalOrdinalLT b q := (rationalOrdinalAdd_lt_add_left_iff hb hq ha).mp (hba.symm ▸ hxb)
    exact mem_realOrdinalAdd.mpr
      ⟨a, ha, mem_principalCut.mpr ⟨ha, hap⟩, b, hb, mem_principalCut.mpr ⟨hb, hbq⟩, hba.symm⟩
  · intro hx
    obtain ⟨a, ha, hax, b, hb, hby, rfl⟩ := mem_realOrdinalAdd.mp hx
    have h₁ := (add_right_lt_iff ha hp hb).mpr (mem_principalCut.mp hax).2
    have h₂ := (rationalOrdinalAdd_lt_add_left_iff hb hq hp).mpr (mem_principalCut.mp hby).2
    exact mem_principalCut.mpr ⟨rationalOrdinalAdd_mem ha hb,
      rationalOrdinalLT_linearOrder.trans (rationalOrdinalAdd_mem ha hb) (rationalOrdinalAdd_mem hp hb)
        (rationalOrdinalAdd_mem hp hq) h₁ h₂⟩

/-- **Source:** Jech, Chapter 4, negatives of principal real cuts, pp. 37–39.
**Statement:** Negation of the principal cut at an ordinal rational is
the principal cut of its negative.
**Proof:** Every excluded rational is at least the original bound, so
its negative is at most the negative bound. The bound itself is an
excluded rational and suffices for the reverse inclusion.
**Formalization:** The comparison is in the internal ordinal rational order. -/
theorem rationalOrdinalReal_neg {p : V} (hp : p ∈ˢ rationalOrdinalSet) :
    rationalOrdinalReal (rationalOrdinalNeg p) = realOrdinalNeg (rationalOrdinalReal p) := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hx, hlt⟩ := mem_principalCut.mp hx
    exact mem_sep.mpr ⟨hx, p, hp, fun h => rationalOrdinalLT_linearOrder.irrefl hp
      (mem_principalCut.mp h).2, hlt⟩
  · intro hx
    obtain ⟨hx, b, hb, hbex, hlt⟩ := mem_sep.mp hx
    refine mem_principalCut.mpr ⟨hx, ?_⟩
    rcases rationalOrdinalLT_linearOrder.trichotomy hp hb with hpb | hpb | hbp
    · exact rationalOrdinalLT_linearOrder.trans hx (rationalOrdinalNeg_mem hb) (rationalOrdinalNeg_mem hp)
        hlt ((rationalOrdinalNeg_lt_neg_iff hb hp).mpr hpb)
    · exact hpb.symm ▸ hlt
    · exact (hbex (mem_principalCut.mpr ⟨hb, hbp⟩)).elim

/-- **Source:** Jech, Chapter 4, integer coefficients in the real field, pp. 37–39 and 44.
**Definition:** The ordinal real integer embedding records the principal cuts
at unit-denominator fractions of the tagged integer carrier.
**Rationale:** Each tagged integer is already reduced over denominator one.
**Formalization:** The embedding is an actual internal function graph. -/
noncomputable def integerOrdinalRealGraph : V :=
  graph integerSet (fun a => rationalOrdinalReal (kpair a (vsucc empty)))

/-- **Source:** Jech, Chapter 4, integer coefficients in the real field, pp. 37–39 and 44.
**Statement:** Each input of the ordinal integer embedding has its principal
unit-denominator cut as its value.
**Proof:** Evaluate the graph on a member of its domain.
**Formalization:** Both the numerator and denominator are internal codes. -/
theorem integerOrdinalRealGraph_value {a : V} (ha : a ∈ˢ integerSet) :
    value integerOrdinalRealGraph a = rationalOrdinalReal (kpair a (vsucc empty)) :=
  value_graph_on _ _ ha

/-- **Source:** Jech, Chapter 4, integer coefficients in the real field, pp. 37–39 and 44.
**Statement:** The ordinal integer embedding is injective into the real cut carrier.
**Proof:** Check reducedness over denominator one. Equality of principal
cuts then gives equality of the two fractions and their numerators.
**Formalization:** The domain, codomain, and injection are internal sets. -/
theorem integerOrdinalRealGraph_isInjectionFrom :
    IsInjectionFrom (integerOrdinalRealGraph : V) integerSet realOrdinalSet := by
  apply graph_isInjectionFrom
  · intro a ha
    exact mem_dedekindCuts.mpr (principalCut_isCut rationalOrdinalDenseOrder
      rationalOrdinalNoEndpoints (kpair_unit_denominator_mem_rationalOrdinalSet ha))
  · intro a b ha hb he
    exact (kpair_inj (principalCut_injective rationalOrdinalLT_linearOrder
      (kpair_unit_denominator_mem_rationalOrdinalSet ha)
      (kpair_unit_denominator_mem_rationalOrdinalSet hb) he)).1

/-- **Source:** Jech, Chapter 4, integer coefficients in the real field, pp. 37–39 and 44.
**Statement:** The integer embedding takes the zero code to the ordinal real zero.
**Proof:** Its unit-denominator fraction is the rational zero.
**Formalization:** Both zero codes are formed with the internal empty ordinal. -/
theorem integerOrdinalRealGraph_zero :
    value (integerOrdinalRealGraph : V) (sumLeft empty) = realOrdinalZero :=
  integerOrdinalRealGraph_value (sumLeft_mem empty_mem_omega)

/-- **Source:** Jech, Chapter 4, integer coefficients in the real field, pp. 37–39 and 44.
**Statement:** The integer embedding takes the unit code to the ordinal real unit.
**Proof:** Its unit-denominator fraction is the rational unit.
**Formalization:** The numeral one is the internal successor of zero. -/
theorem integerOrdinalRealGraph_one :
    value (integerOrdinalRealGraph : V) (sumLeft (vsucc empty)) = realOrdinalOne :=
  integerOrdinalRealGraph_value (sumLeft_mem (vsucc_mem_omega empty_mem_omega))

/-- **Source:** Jech, Chapter 4, integer coefficients in the real field, pp. 37–39 and 44.
**Statement:** The embedding of a negative integer is the negative of its embedded cut.
**Proof:** Rational negation changes only the numerator. Principal cuts preserve negation.
**Formalization:** Both sides are cuts in the same ordinal rational carrier. -/
theorem integerOrdinalRealGraph_neg {a : V} (ha : a ∈ˢ integerSet) :
    value integerOrdinalRealGraph (integerOrdinalNeg a) = realOrdinalNeg (value integerOrdinalRealGraph a) := by
  rw [integerOrdinalRealGraph_value (integerOrdinalNeg_mem ha), integerOrdinalRealGraph_value ha,
    ← rationalOrdinalReal_neg (kpair_unit_denominator_mem_rationalOrdinalSet ha)]
  unfold rationalOrdinalNeg
  rw [pairFirst_kpair, pairSecond_kpair]

end Jech.Chapter04
