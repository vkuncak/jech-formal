import Jech.Chapter04.RationalOrdinalPrincipalCuts
import Jech.Chapter04.RealOrdinalSignedProducts

/-!
# Products of principal ordinal rational cuts

A rational strictly below a positive product can be placed below the
product of two smaller positive rationals. This approximation relates
the rational product to the bounded real cut product exactly.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem positive_between {x y : V} (hx : x ∈ˢ rationalOrdinalSet) (hy : y ∈ˢ rationalOrdinalSet)
    (hpy : RationalOrdinalLT rationalOrdinalZero y) (hxy : RationalOrdinalLT x y) :
    ∃ a, a ∈ˢ rationalOrdinalSet ∧ RationalOrdinalLT rationalOrdinalZero a ∧ RationalOrdinalLT x a ∧
      RationalOrdinalLT a y := by
  rcases rationalOrdinalLT_linearOrder.trichotomy rationalOrdinalZero_mem hx with hzx | hzx | hxz
  · obtain ⟨a, ha, hxa, hay⟩ := rationalOrdinalDenseOrder.between hx hy hxy
    exact ⟨a, ha, rationalOrdinalLT_linearOrder.trans rationalOrdinalZero_mem hx ha hzx hxa, hxa, hay⟩
  · obtain ⟨a, ha, hza, hay⟩ := rationalOrdinalDenseOrder.between rationalOrdinalZero_mem hy hpy
    exact ⟨a, ha, hza, hzx ▸ hza, hay⟩
  · obtain ⟨a, ha, hza, hay⟩ := rationalOrdinalDenseOrder.between rationalOrdinalZero_mem hy hpy
    exact ⟨a, ha, hza, rationalOrdinalLT_linearOrder.trans hx rationalOrdinalZero_mem ha hxz hza, hay⟩

private theorem divided_lt_iff {x a b : V} (hx : x ∈ˢ rationalOrdinalSet) (ha : a ∈ˢ rationalOrdinalSet)
    (hb : b ∈ˢ rationalOrdinalSet) (hbp : RationalOrdinalLT rationalOrdinalZero b) :
    RationalOrdinalLT (rationalOrdinalMul x (rationalOrdinalInv b)) a ↔
      RationalOrdinalLT x (rationalOrdinalMul a b) := by
  have hbne : b ≠ rationalOrdinalZero := fun he =>
    rationalOrdinalLT_linearOrder.irrefl rationalOrdinalZero_mem (he ▸ hbp)
  have hi := rationalOrdinalInv_mem hb
  have h := (rationalOrdinalMul_lt_mul_right_iff (rationalOrdinalMul_mem hx hi) ha hb hbp).symm
  rwa [rationalOrdinalMul_assoc hx hi hb, rationalOrdinalMul_comm hi hb,
    rationalOrdinalMul_inv_cancel hb hbne, rationalOrdinalMul_one hx] at h

/-- **Source:** Jech, Chapter 4, ordered multiplication of real cuts, pp. 37–39.
**Statement:** For two positive ordinal rationals, the positive product
of their principal cuts is the principal cut at their product.
**Proof:** Compare products of smaller positive fractions with the
product of the two bounds. For reverse inclusion, divide a smaller
point by the second bound and choose a smaller positive first factor.
Then divide by that first factor and choose a smaller positive second factor.
**Formalization:** The divisions and interval witnesses use ordinal rationals. -/
theorem rationalOrdinalReal_posMul {p q : V} (hp : p ∈ˢ rationalOrdinalSet) (hq : q ∈ˢ rationalOrdinalSet)
    (hpp : RationalOrdinalLT rationalOrdinalZero p) (hqp : RationalOrdinalLT rationalOrdinalZero q) :
    realOrdinalPosMul (rationalOrdinalReal p) (rationalOrdinalReal q) =
      rationalOrdinalReal (rationalOrdinalMul p q) := by
  apply ext
  intro x
  have hpq := rationalOrdinalMul_mem hp hq
  constructor
  · intro hx
    obtain ⟨hx, hxz | ⟨a, b, ha, hb, hap, hax, hbp, hbx, hxab⟩⟩ := mem_realOrdinalPosMul.mp hx
    · exact mem_principalCut.mpr ⟨hx, rationalOrdinalLT_linearOrder.trans hx rationalOrdinalZero_mem hpq
        hxz (rationalOrdinalMul_pos hp hq hpp hqp)⟩
    · have h₁ := (rationalOrdinalMul_lt_mul_right_iff ha hp hb hbp).mpr (mem_principalCut.mp hax).2
      have h₂ := (rationalOrdinalMul_lt_mul_left_iff hb hq hp hpp).mpr (mem_principalCut.mp hbx).2
      have h₃ := rationalOrdinalLT_linearOrder.trans (rationalOrdinalMul_mem ha hb)
        (rationalOrdinalMul_mem hp hb) hpq h₁ h₂
      exact mem_principalCut.mpr ⟨hx,
        rationalOrdinalLT_linearOrder.trans hx (rationalOrdinalMul_mem ha hb) hpq hxab h₃⟩
  · intro hx
    obtain ⟨hx, hxpq⟩ := mem_principalCut.mp hx
    have hstep := (divided_lt_iff hx hp hq hqp).mpr hxpq
    obtain ⟨a, ha, hap, hxa, hap'⟩ := positive_between
      (rationalOrdinalMul_mem hx (rationalOrdinalInv_mem hq)) hp hpp hstep
    have hxaq := (divided_lt_iff hx ha hq hqp).mp hxa
    rw [rationalOrdinalMul_comm ha hq] at hxaq
    have hstep' := (divided_lt_iff hx hq ha hap).mpr hxaq
    obtain ⟨b, hb, hbp, hxb, hbq⟩ := positive_between
      (rationalOrdinalMul_mem hx (rationalOrdinalInv_mem ha)) hq hqp hstep'
    have hxab := (divided_lt_iff hx hb ha hap).mp hxb
    rw [rationalOrdinalMul_comm hb ha] at hxab
    exact mem_realOrdinalPosMul.mpr ⟨hx, Or.inr
      ⟨a, b, ha, hb, hap, mem_principalCut.mpr ⟨ha, hap'⟩, hbp, mem_principalCut.mpr ⟨hb, hbq⟩, hxab⟩⟩

private theorem cut_nonneg_principal {q : V} (hq : q ∈ˢ rationalOrdinalSet)
    (h : ¬ RationalOrdinalLT q rationalOrdinalZero) : (realOrdinalZero : V) ⊆ˢ rationalOrdinalReal q := by
  rcases rationalOrdinalLT_linearOrder.trichotomy rationalOrdinalZero_mem hq with hz | he | hn
  · exact ((principalCut_order_iff rationalOrdinalLT_linearOrder rationalOrdinalZero_mem hq).mp hz).1
  · exact (congrArg rationalOrdinalReal he) ▸ Subset.refl _
  · exact (h hn).elim

/-- **Source:** Jech, Chapter 4, ordered multiplication of real cuts, pp. 37–39.
**Statement:** Principal cuts preserve products of nonnegative ordinal rationals.
**Proof:** The two nonnegative sign tests select the positive product.
A zero factor gives zero, and otherwise both factors are strictly positive.
**Formalization:** The sign tests are calculated on actual principal cuts. -/
theorem rationalOrdinalReal_mul_nonnegative {p q : V} (hp : p ∈ˢ rationalOrdinalSet) (hq : q ∈ˢ rationalOrdinalSet)
    (hpp : ¬ RationalOrdinalLT p rationalOrdinalZero) (hqp : ¬ RationalOrdinalLT q rationalOrdinalZero) :
    realOrdinalMul (rationalOrdinalReal p) (rationalOrdinalReal q) =
      rationalOrdinalReal (rationalOrdinalMul p q) := by
  rw [realOrdinalMul_of_nonneg (cut_nonneg_principal hp hpp) (cut_nonneg_principal hq hqp)]
  rcases rationalOrdinalLT_linearOrder.trichotomy rationalOrdinalZero_mem hp with hp' | hep | hpn
  · rcases rationalOrdinalLT_linearOrder.trichotomy rationalOrdinalZero_mem hq with hq' | heq | hqn
    · exact rationalOrdinalReal_posMul hp hq hp' hq'
    · subst q
      rw [show rationalOrdinalReal (rationalOrdinalZero : V) = realOrdinalZero from rfl,
        realOrdinalPosMul_zero, rationalOrdinalMul_zero hp]
      rfl
    · exact (hqp hqn).elim
  · subst p
    rw [show rationalOrdinalReal (rationalOrdinalZero : V) = realOrdinalZero from rfl,
      realOrdinalZero_posMul, rationalOrdinalMul_comm rationalOrdinalZero_mem hq, rationalOrdinalMul_zero hq]
    rfl
  · exact (hpp hpn).elim

private theorem rationalNeg_unique {a b : V} (ha : a ∈ˢ rationalOrdinalSet)
    (hb : b ∈ˢ rationalOrdinalSet) (he : rationalOrdinalAdd a b = rationalOrdinalZero) :
    rationalOrdinalNeg a = b := by
  have hn := rationalOrdinalNeg_mem ha
  calc
    rationalOrdinalNeg a = rationalOrdinalAdd (rationalOrdinalNeg a) rationalOrdinalZero :=
      (rationalOrdinalAdd_zero hn).symm
    _ = rationalOrdinalAdd (rationalOrdinalNeg a) (rationalOrdinalAdd a b) :=
      congrArg (rationalOrdinalAdd (rationalOrdinalNeg a)) he.symm
    _ = b := by rw [← rationalOrdinalAdd_assoc hn ha hb, rationalOrdinalNeg_add ha, rationalOrdinalZero_add hb]

private theorem rationalMul_neg_right {a b : V} (ha : a ∈ˢ rationalOrdinalSet) (hb : b ∈ˢ rationalOrdinalSet) :
    rationalOrdinalMul a (rationalOrdinalNeg b) = rationalOrdinalNeg (rationalOrdinalMul a b) := by
  have hn := rationalOrdinalNeg_mem hb
  symm
  apply rationalNeg_unique (rationalOrdinalMul_mem ha hb) (rationalOrdinalMul_mem ha hn)
  rw [← rationalOrdinalMul_add ha hb hn, rationalOrdinalAdd_neg hb, rationalOrdinalMul_zero ha]

private theorem rationalMul_neg_left {a b : V} (ha : a ∈ˢ rationalOrdinalSet) (hb : b ∈ˢ rationalOrdinalSet) :
    rationalOrdinalMul (rationalOrdinalNeg a) b = rationalOrdinalNeg (rationalOrdinalMul a b) := by
  rw [rationalOrdinalMul_comm (rationalOrdinalNeg_mem ha) hb, rationalMul_neg_right hb ha,
    rationalOrdinalMul_comm hb ha]

private theorem rational_signed {p : V} (hp : p ∈ˢ rationalOrdinalSet) :
    ∃ a, a ∈ˢ rationalOrdinalSet ∧ ¬ RationalOrdinalLT a rationalOrdinalZero ∧
      (p = a ∨ p = rationalOrdinalNeg a) := by
  by_cases h : RationalOrdinalLT p rationalOrdinalZero
  · have hn := rationalOrdinalNeg_mem hp
    have hpos := (rationalOrdinalNeg_pos_iff hp).mpr h
    refine ⟨_, hn, ?_, Or.inr (rationalNeg_unique hn hp (rationalOrdinalNeg_add hp)).symm⟩
    exact fun hnz => rationalOrdinalLT_linearOrder.irrefl rationalOrdinalZero_mem
      (rationalOrdinalLT_linearOrder.trans rationalOrdinalZero_mem hn rationalOrdinalZero_mem hpos hnz)
  · exact ⟨p, hp, h, Or.inl rfl⟩

/-- **Source:** Jech, Chapter 4, multiplication of principal real cuts, pp. 37–39.
**Statement:** The product of two ordinal rational principal cuts equals
the principal cut of their rational product.
**Proof:** Represent each rational as a nonnegative rational or the
negative of one, then apply the nonnegative product theorem. The two
types of multiplication and the principal-cut embedding respect signs.
**Formalization:** This is an equality of cuts in the ordinal rational order. -/
theorem rationalOrdinalReal_mul {p q : V} (hp : p ∈ˢ rationalOrdinalSet) (hq : q ∈ˢ rationalOrdinalSet) :
    realOrdinalMul (rationalOrdinalReal p) (rationalOrdinalReal q) =
      rationalOrdinalReal (rationalOrdinalMul p q) := by
  obtain ⟨a, ha, han, hpa | hpa⟩ := rational_signed hp <;>
    obtain ⟨b, hb, hbn, hqb | hqb⟩ := rational_signed hq
  · rw [hpa, hqb, rationalOrdinalReal_mul_nonnegative ha hb han hbn]
  · rw [hpa, hqb, rationalOrdinalReal_neg hb,
      realOrdinalMul_neg_right (rationalOrdinalReal_mem ha) (rationalOrdinalReal_mem hb),
      rationalOrdinalReal_mul_nonnegative ha hb han hbn, rationalMul_neg_right ha hb,
      rationalOrdinalReal_neg (rationalOrdinalMul_mem ha hb)]
  · rw [hpa, hqb, rationalOrdinalReal_neg ha,
      realOrdinalMul_neg_left (rationalOrdinalReal_mem ha) (rationalOrdinalReal_mem hb),
      rationalOrdinalReal_mul_nonnegative ha hb han hbn, rationalMul_neg_left ha hb,
      rationalOrdinalReal_neg (rationalOrdinalMul_mem ha hb)]
  · rw [hpa, hqb, rationalOrdinalReal_neg ha, rationalOrdinalReal_neg hb,
      realOrdinalMul_neg_left (rationalOrdinalReal_mem ha) (realOrdinalNeg_mem (rationalOrdinalReal_mem hb)),
      realOrdinalMul_neg_right (rationalOrdinalReal_mem ha) (rationalOrdinalReal_mem hb),
      rationalOrdinalReal_mul_nonnegative ha hb han hbn,
      rationalMul_neg_left ha (rationalOrdinalNeg_mem hb), rationalMul_neg_right ha hb,
      rationalOrdinalReal_neg (rationalOrdinalNeg_mem (rationalOrdinalMul_mem ha hb)),
      rationalOrdinalReal_neg (rationalOrdinalMul_mem ha hb)]

/-- **Source:** Jech, Chapter 4, ordinal rational linear equations in Exercise 4.3, p. 44.
**Statement:** Multiplying a rational's principal cut by the integer cut
of its denominator gives the integer cut of its numerator.
**Proof:** The raw product fraction has numerator and denominator both
scaled by the denominator. Its normalized code is the given numerator
over one. Principal-cut multiplication transfers the computation to the reals.
**Formalization:** The numerator and denominator are extracted from the actual rational pair. -/
theorem rationalOrdinalReal_mul_denominator {q : V} (hq : q ∈ˢ rationalOrdinalSet) :
    realOrdinalMul (rationalOrdinalReal q) (value integerOrdinalRealGraph (sumLeft (pairSecond q))) =
      value integerOrdinalRealGraph (pairFirst q) := by
  obtain ⟨a, _, d, _, rfl⟩ := mem_prod.mp (mem_sep.mp hq).1
  obtain ⟨ha, hd, hdne, _⟩ := kpair_mem_rationalOrdinalSet.mp hq
  rw [pairFirst_kpair, pairSecond_kpair, integerOrdinalRealGraph_value ha,
    integerOrdinalRealGraph_value (sumLeft_mem hd),
    rationalOrdinalReal_mul hq (kpair_unit_denominator_mem_rationalOrdinalSet (sumLeft_mem hd))]
  apply congrArg rationalOrdinalReal
  unfold rationalOrdinalMul
  rw [pairFirst_kpair, pairSecond_kpair, pairFirst_kpair, pairSecond_kpair, ordinalMul_one (ordinal_natural hd)]
  apply rationalOrdinalNormalize_eq_of_reduced (integerOrdinalMul_mem ha (sumLeft_mem hd)) hd hdne
    (kpair_unit_denominator_mem_rationalOrdinalSet ha)
  rw [pairFirst_kpair, pairSecond_kpair, integerOrdinalMul_one (integerOrdinalMul_mem ha (sumLeft_mem hd))]

end Jech.Chapter04
