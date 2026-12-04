import Jech.Chapter04.ContinuedFractionOrdinalMatrices
import Jech.Chapter04.RealOrdinalMultiplicationBridge
import Jech.Chapter04.RationalOrdinalPrincipalProducts
import Jech.Chapter04.RealOrdinalNaturalGraphs
import Jech.Chapter04.OrderedFieldUniqueness
import Jech.Chapter04.RealOrdinalMetric

/-!
# Continued-fraction action on ordinal rational cuts

The continuant matrix acts on a real tail by dividing two linear
expressions. Each coefficient is a natural ordinal embedded into
the real cut field. Substituting the next digit is exactly the
internal matrix update. The determinant sets the orientation
of the action on nonnegative tails.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private abbrev CutPoint (V : Type u) [SetTheory V] := OrderedFieldPoint (realOrdinal_orderedField (V := V))

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

private theorem cfOrdinalNat_succ {a : V} (ha : a ∈ˢ (omega : V)) :
    realOrdinalNat (vsucc a) = realOrdinalAdd (realOrdinalNat a) realOrdinalOne := by
  change rationalOrdinalReal (rationalOrdinalNat (vsucc a)) = _
  rw [rationalOrdinalNat_succ ha, rationalOrdinalReal_add (rationalOrdinalNat_mem ha)
    (rationalOrdinalNat_mem (vsucc_mem_omega empty_mem_omega))]
  rfl

private theorem cfOrdinalNat_add {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    realOrdinalNat (ordinalAdd a b) = realOrdinalAdd (realOrdinalNat a) (realOrdinalNat b) := by
  refine natural_induction (fun b => realOrdinalNat (ordinalAdd a b) =
    realOrdinalAdd (realOrdinalNat a) (realOrdinalNat b)) ?_ ?_ hb
  · rw [ordinalAdd_zero]
    exact (realOrdinalAdd_zero (rationalOrdinalReal_mem (rationalOrdinalNat_mem ha))).symm
  · intro b hb ih
    rw [ordinalAdd_succ _ (ordinal_natural hb), cfOrdinalNat_succ (ordinalAdd_mem_omega ha hb),
      ih, cfOrdinalNat_succ hb, realOrdinalAdd_assoc]

private theorem cfOrdinalNat_mul {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    realOrdinalNat (ordinalMul a b) = realOrdinalMul (realOrdinalNat a) (realOrdinalNat b) := by
  have hA : realOrdinalNat a ∈ˢ (realOrdinalSet : V) := rationalOrdinalReal_mem (rationalOrdinalNat_mem ha)
  refine natural_induction (fun b => realOrdinalNat (ordinalMul a b) =
    realOrdinalMul (realOrdinalNat a) (realOrdinalNat b)) ?_ ?_ hb
  · rw [ordinalMul_zero]
    exact (realOrdinalMul_zero hA).symm
  · intro b hb ih
    have hB : realOrdinalNat b ∈ˢ (realOrdinalSet : V) := rationalOrdinalReal_mem (rationalOrdinalNat_mem hb)
    rw [ordinalMul_succ _ (ordinal_natural hb), cfOrdinalNat_add (ordinalMul_mem_omega ha hb) ha,
      ih, cfOrdinalNat_succ hb, realOrdinalMul_add hA hB realOrdinalOne_mem, realOrdinalMul_one hA]

private noncomputable def cfPointNat (a : V) (ha : a ∈ˢ (omega : V)) : CutPoint V :=
  ⟨realOrdinalNat a, rationalOrdinalReal_mem (rationalOrdinalNat_mem ha)⟩

private theorem cfPointNat_zero : cfPointNat (empty : V) empty_mem_omega = 0 := rfl

private theorem cfPointNat_one :
    cfPointNat (vsucc (empty : V)) (vsucc_mem_omega empty_mem_omega) = 1 := by
  apply OrderedFieldPoint.ext realOrdinal_orderedField
  exact (OrderedFieldPoint.val_one realOrdinal_orderedField).symm

private theorem cfPointNat_add {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    cfPointNat (ordinalAdd a b) (ordinalAdd_mem_omega ha hb) =
      cfPointNat a ha + cfPointNat b hb :=
  OrderedFieldPoint.ext realOrdinal_orderedField (cfOrdinalNat_add ha hb)

private theorem cfPointNat_mul {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    cfPointNat (ordinalMul a b) (ordinalMul_mem_omega ha hb) =
      cfPointNat a ha * cfPointNat b hb :=
  OrderedFieldPoint.ext realOrdinal_orderedField (cfOrdinalNat_mul ha hb)

private theorem cfPointNat_succ {a : V} (ha : a ∈ˢ (omega : V)) :
    cfPointNat (vsucc a) (vsucc_mem_omega ha) = cfPointNat a ha + 1 := by
  apply OrderedFieldPoint.ext realOrdinal_orderedField
  change realOrdinalNat (vsucc a) =
    realOrdinalAdd (realOrdinalNat a) (1 : CutPoint V).val
  rw [OrderedFieldPoint.val_one, cfOrdinalNat_succ ha]

private theorem cfPointNat_lt {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    cfPointNat a ha < cfPointNat b hb ↔ a ∈ˢ b := realOrdinalNat_order_iff ha hb

private theorem cfPointNat_nonneg {a : V} (ha : a ∈ˢ (omega : V)) : 0 ≤ cfPointNat a ha := by
  rw [← cfPointNat_zero]
  by_cases he : a = empty
  · subst a
    exact Std.le_refl _
  · exact Std.le_of_lt ((cfPointNat_lt empty_mem_omega ha).mpr ((ordinal_natural ha).zero_mem_iff.mpr he))

private theorem cfPointNat_pos {a : V} (ha : a ∈ˢ (omega : V)) (ha0 : a ≠ empty) :
    0 < cfPointNat a ha := by
  rw [← cfPointNat_zero]
  exact (cfPointNat_lt empty_mem_omega ha).mpr ((ordinal_natural ha).zero_mem_iff.mpr ha0)

private noncomputable def cfTailAction (p q r s t : CutPoint V) : CutPoint V :=
  (p * t + q) / (r * t + s)

private theorem cfTailAction_den_pos {r s t : CutPoint V} (hr : 0 ≤ r) (hs : 0 < s) (ht : 0 ≤ t) :
    0 < r * t + s := by
  have hm := Lean.Grind.OrderedRing.mul_nonneg hr ht
  grind

private theorem cfTailAction_div_compare {a b c d : CutPoint V} (hb : 0 < b) (hd : 0 < d) :
    a / b < c / d ↔ a * d < c * b := by
  rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv,
    Lean.Grind.Field.IsOrdered.mul_inv_lt_iff_lt_mul _ _ hb]
  have he : c * d⁻¹ * b = (c * b) * d⁻¹ := by grind
  rw [he, Lean.Grind.Field.IsOrdered.lt_mul_inv_iff_mul_lt _ _ hd]

private theorem cfTailAction_mul_cancel {a b c : CutPoint V} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have he := congrArg (fun x : CutPoint V => x * c⁻¹) h
  simpa only [Lean.Grind.Semiring.mul_assoc, Lean.Grind.Field.mul_inv_cancel hc,
    Lean.Grind.Semiring.mul_one] using he

private theorem cfTailAction_step {p q r s b t : CutPoint V}
    (hr : 0 ≤ r) (hs : 0 < s) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    cfTailAction q (p + q + b * q) s (r + s + b * s) t =
      cfTailAction p q r s (1 / (b + 1 + t)) := by
  let d := b + 1 + t
  have hd : 0 < d := by dsimp [d]; grind
  have hdinv : 0 ≤ 1 / d := by
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Semiring.one_mul]
    exact Std.le_of_lt (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr hd)
  have hden := cfTailAction_den_pos hr hs hdinv
  have hbs := Lean.Grind.OrderedRing.mul_nonneg hb (Std.le_of_lt hs)
  have hstep : 0 < r + s + b * s := by grind
  have hden' := cfTailAction_den_pos (Std.le_of_lt hs) hstep ht
  have hid : 1 / d * d = 1 := Lean.Grind.Field.div_mul_cancel (Lean.Grind.Preorder.ne_of_gt hd)
  have hc : r + s * d = s * t + (r + s + b * s) := by dsimp [d]; grind
  have hmul : (r * (1 / d) + s) * d = s * t + (r + s + b * s) := by rw [← hc]; grind
  have hv := Lean.Grind.Field.div_mul_cancel (x := p * (1 / d) + q) (Lean.Grind.Preorder.ne_of_gt hden)
  have hv' := Lean.Grind.Field.div_mul_cancel (x := q * t + (p + q + b * q))
    (Lean.Grind.Preorder.ne_of_gt hden')
  apply cfTailAction_mul_cancel (Lean.Grind.Preorder.ne_of_gt hden')
  rw [cfTailAction, hv']
  change _ = (p * (1 / d) + q) / (r * (1 / d) + s) * _
  rw [← hmul, ← Lean.Grind.Semiring.mul_assoc, hv]
  dsimp [d] at hid ⊢
  grind

private theorem cfTailAction_increasing {p q r s x y : CutPoint V}
    (hr : 0 ≤ r) (hs : 0 < s) (hdet : q * r + 1 = p * s)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    cfTailAction p q r s x < cfTailAction p q r s y ↔ x < y := by
  have hmul := congrArg (fun z : CutPoint V => z * (y - x)) hdet
  have he : (p * x + q) * (r * y + s) + (y - x) = (p * y + q) * (r * x + s) := by grind
  rw [cfTailAction, cfTailAction, cfTailAction_div_compare
    (cfTailAction_den_pos hr hs hx) (cfTailAction_den_pos hr hs hy)]
  grind

private theorem cfTailAction_decreasing {p q r s x y : CutPoint V}
    (hr : 0 ≤ r) (hs : 0 < s) (hdet : p * s + 1 = q * r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    cfTailAction p q r s x < cfTailAction p q r s y ↔ y < x := by
  have hmul := congrArg (fun z : CutPoint V => z * (y - x)) hdet
  have he : (p * y + q) * (r * x + s) + (y - x) = (p * x + q) * (r * y + s) := by grind
  rw [cfTailAction, cfTailAction, cfTailAction_div_compare
    (cfTailAction_den_pos hr hs hx) (cfTailAction_den_pos hr hs hy)]
  grind

/-- **Source:** Jech, Chapter 4, fractional-linear continued-fraction tail maps, p.42.
**Definition:** A matrix acts on an actual real cut by dividing its numerator row evaluated at the tail by its denominator row evaluated there.
**Rationale:** This evaluates a finite continued-fraction prefix at the remaining tail.
**Formalization:** All four coefficients are internal ordinal numerals embedded as cuts, and all field operations are ordinal rational cut operations. -/
noncomputable def continuedFractionOrdinalAction (M t : V) : V :=
  realOrdinalDiv (realOrdinalAdd (realOrdinalMul (realOrdinalNat (pairFirst (pairFirst M))) t)
    (realOrdinalNat (pairSecond (pairFirst M))))
    (realOrdinalAdd (realOrdinalMul (realOrdinalNat (pairFirst (pairSecond M))) t)
      (realOrdinalNat (pairSecond (pairSecond M))))

private theorem cfOrdinalAction_code (p q r s t : V) :
    continuedFractionOrdinalAction (continuedFractionOrdinalMatrixCode p q r s) t =
      realOrdinalDiv (realOrdinalAdd (realOrdinalMul (realOrdinalNat p) t) (realOrdinalNat q))
        (realOrdinalAdd (realOrdinalMul (realOrdinalNat r) t) (realOrdinalNat s)) := by
  simp only [continuedFractionOrdinalAction, continuedFractionOrdinalMatrixCode, pairFirst_kpair, pairSecond_kpair]

private theorem cfTailAction_val {p q r s t : V} (hp : p ∈ˢ (omega : V)) (hq : q ∈ˢ (omega : V))
    (hr : r ∈ˢ (omega : V)) (hs : s ∈ˢ (omega : V)) (ht : t ∈ˢ (realOrdinalSet : V)) :
    (cfTailAction (cfPointNat p hp) (cfPointNat q hq) (cfPointNat r hr)
      (cfPointNat s hs) ⟨t, ht⟩).val =
      continuedFractionOrdinalAction (continuedFractionOrdinalMatrixCode p q r s) t := by
  rw [cfOrdinalAction_code]
  rfl

private theorem cfOrdinalInv_one : realOrdinalInv (realOrdinalOne : V) = realOrdinalOne := by
  have hmem := realOrdinalInv_mem_realOrdinalSet (realOrdinalOne_mem (V := V))
  have hc := realOrdinalMul_inv_cancel realOrdinalOne_mem (Ne.symm (realOrdinalZero_lt_one (V := V)).2)
  rwa [realOrdinalMul_comm realOrdinalOne_mem hmem, realOrdinalMul_one hmem] at hc

/-- **Source:** Jech, Chapter 4, empty continued-fraction prefix, p.42.
**Statement:** The identity continuant acts as the identity on the real cut carrier.
**Proof:** Its numerator is the tail and its denominator is the unit.
**Formalization:** The constants and the division are ordinal rational cuts. -/
theorem continuedFractionOrdinalAction_identity {t : V} (ht : t ∈ˢ (realOrdinalSet : V)) :
    continuedFractionOrdinalAction
      (continuedFractionOrdinalMatrixCode (vsucc empty) empty empty (vsucc empty)) t = t := by
  rw [cfOrdinalAction_code]
  change realOrdinalMul (realOrdinalAdd (realOrdinalMul realOrdinalOne t) realOrdinalZero)
    (realOrdinalInv (realOrdinalAdd (realOrdinalMul realOrdinalZero t) realOrdinalOne)) = t
  rw [realOrdinalMul_comm realOrdinalOne_mem ht, realOrdinalMul_one ht,
    realOrdinalAdd_zero ht, realOrdinalMul_comm realOrdinalZero_mem ht, realOrdinalMul_zero ht,
    realOrdinalZero_add realOrdinalOne_mem, cfOrdinalInv_one, realOrdinalMul_one ht]

/-- **Source:** Jech, Chapter 4, inverse reconstruction of continued fractions, p.42.
**Statement:** Appending a digit to a finite prefix has the same effect as substituting its reciprocal digit-tail expression.
**Proof:** Clear the two positive denominators and compare the updated coefficients.
**Formalization:** The identity is on actual ordinal cut values and internal natural coefficients. -/
theorem continuedFractionOrdinalAction_step {p q r s b t : V}
    (hp : p ∈ˢ (omega : V)) (hq : q ∈ˢ (omega : V))
    (hr : r ∈ˢ (omega : V)) (hs : s ∈ˢ (omega : V))
    (hs0 : s ≠ empty) (hb : b ∈ˢ (omega : V))
    (ht : t ∈ˢ (realOrdinalSet : V)) (ht0 : realOrdinalZero ⊆ˢ t) :
    continuedFractionOrdinalAction
      (continuedFractionOrdinalStep (continuedFractionOrdinalMatrixCode p q r s) b) t =
      continuedFractionOrdinalAction (continuedFractionOrdinalMatrixCode p q r s)
        (realOrdinalInv (realOrdinalAdd (realOrdinalNat (vsucc b)) t)) := by
  classical
  let T : CutPoint V := ⟨t, ht⟩
  have hT : 0 ≤ T := by
    by_cases he : realOrdinalZero = t
    · exact Or.inl (OrderedFieldPoint.ext realOrdinal_orderedField he)
    · exact Or.inr ⟨ht0, he⟩
  have h := congrArg OrderedFieldPoint.val (cfTailAction_step
    (p := cfPointNat p hp) (q := cfPointNat q hq) (cfPointNat_nonneg hr) (cfPointNat_pos hs hs0)
    (cfPointNat_nonneg hb) hT)
  have hsub : (1 / (cfPointNat b hb + 1 + T)).val =
      realOrdinalInv (realOrdinalAdd (realOrdinalNat (vsucc b)) t) := by
    rw [← cfPointNat_succ hb, Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Semiring.one_mul]
    rfl
  rw [← cfPointNat_mul hb hq, ← cfPointNat_mul hb hs,
    ← cfPointNat_add hp hq, ← cfPointNat_add hr hs,
    ← cfPointNat_add (ordinalAdd_mem_omega hp hq) (ordinalMul_mem_omega hb hq),
    ← cfPointNat_add (ordinalAdd_mem_omega hr hs) (ordinalMul_mem_omega hb hs)] at h
  have hc₁ := cfTailAction_val hq (ordinalAdd_mem_omega (ordinalAdd_mem_omega hp hq) (ordinalMul_mem_omega hb hq))
    hs (ordinalAdd_mem_omega (ordinalAdd_mem_omega hr hs) (ordinalMul_mem_omega hb hs)) ht
  have hc₂ := cfTailAction_val hp hq hr hs (1 / (cfPointNat b hb + 1 + T)).mem
  rw [show T = ⟨t, ht⟩ from rfl, hc₁] at h
  change _ = (cfTailAction (cfPointNat p hp) (cfPointNat q hq)
    (cfPointNat r hr) (cfPointNat s hs)
    ⟨(1 / (cfPointNat b hb + 1 + T)).val, (1 / (cfPointNat b hb + 1 + T)).mem⟩).val at h
  rw [hc₂, hsub] at h
  rwa [continuedFractionOrdinalStep_code]

private theorem cfRealOrdinalRatio {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V))
    (hb0 : b ≠ empty) :
    rationalOrdinalReal (rationalOrdinalNormalize (sumLeft a) b) =
      realOrdinalDiv (realOrdinalNat a) (realOrdinalNat b) := by
  let X := rationalOrdinalReal (rationalOrdinalNormalize (sumLeft a) b)
  let B := realOrdinalNat b
  have h1 : (vsucc empty : V) ∈ˢ omega := vsucc_mem_omega empty_mem_omega
  have hq := (rationalOrdinalNormalize_spec (sumLeft_mem ha) hb hb0).1
  have hX : X ∈ˢ (realOrdinalSet : V) := rationalOrdinalReal_mem hq
  have hB : B ∈ˢ (realOrdinalSet : V) := rationalOrdinalReal_mem (rationalOrdinalNat_mem hb)
  have hB0 : B ≠ realOrdinalZero := by
    have hlt := (realOrdinalNat_order_iff empty_mem_omega hb).mpr ((ordinal_natural hb).zero_mem_iff.mpr hb0)
    exact hlt.2.symm
  have hnorm : rationalOrdinalNormalize (sumLeft b) (vsucc empty) = rationalOrdinalNat b := by
    have h := rationalOrdinalNormalize_parts (rationalOrdinalNat_mem hb)
    rwa [rationalOrdinalNat, pairFirst_kpair, pairSecond_kpair] at h
  have hmul : realOrdinalMul X B = realOrdinalNat a := by
    change realOrdinalMul (rationalOrdinalReal _) (rationalOrdinalReal (rationalOrdinalNat b)) =
      rationalOrdinalReal (rationalOrdinalNat a)
    rw [rationalOrdinalReal_mul hq (rationalOrdinalNat_mem hb), ← hnorm,
      rationalOrdinalMul_normalize (sumLeft_mem ha) (sumLeft_mem hb) hb hb0 h1 (vsucc_ne_empty _),
      ordinalMul_one (ordinal_natural hb)]
    apply congrArg rationalOrdinalReal
    apply rationalOrdinalNormalize_eq_of_reduced (integerOrdinalMul_mem (sumLeft_mem ha) (sumLeft_mem hb))
      hb hb0 (rationalOrdinalNat_mem ha)
    rw [rationalOrdinalNat, pairFirst_kpair, pairSecond_kpair,
      integerOrdinalMul_one (integerOrdinalMul_mem (sumLeft_mem ha) (sumLeft_mem hb))]
  change X = realOrdinalMul (realOrdinalNat a) (realOrdinalInv B)
  rw [← hmul, realOrdinalMul_assoc hX hB (realOrdinalInv_mem_realOrdinalSet hB),
    realOrdinalMul_inv_cancel hB hB0, realOrdinalMul_one hX]

private theorem cfOrdinalAction_endpoints_code {p q r s : V}
    (hp : p ∈ˢ (omega : V)) (hq : q ∈ˢ (omega : V))
    (hr : r ∈ˢ (omega : V)) (hs : s ∈ˢ (omega : V)) (hs0 : s ≠ empty) :
    let M := continuedFractionOrdinalMatrixCode p q r s
    continuedFractionOrdinalAction M realOrdinalZero = rationalOrdinalReal (continuedFractionOrdinalTailZero M) ∧
      continuedFractionOrdinalAction M realOrdinalOne = rationalOrdinalReal (continuedFractionOrdinalTailOne M) := by
  have hP : realOrdinalNat p ∈ˢ (realOrdinalSet : V) := rationalOrdinalReal_mem (rationalOrdinalNat_mem hp)
  have hQ : realOrdinalNat q ∈ˢ (realOrdinalSet : V) := rationalOrdinalReal_mem (rationalOrdinalNat_mem hq)
  have hR : realOrdinalNat r ∈ˢ (realOrdinalSet : V) := rationalOrdinalReal_mem (rationalOrdinalNat_mem hr)
  have hS : realOrdinalNat s ∈ˢ (realOrdinalSet : V) := rationalOrdinalReal_mem (rationalOrdinalNat_mem hs)
  have hsum := ordinalAdd_mem_omega hr hs
  have hsum0 := ne_empty_of_mem (ordinalAdd_right_subset (ordinal_natural hr) (ordinal_natural hs) empty
    ((ordinal_natural hs).zero_mem_iff.mpr hs0))
  let M := continuedFractionOrdinalMatrixCode p q r s
  have ht := continuedFractionOrdinalTails_code p q r s
  change continuedFractionOrdinalAction M realOrdinalZero = rationalOrdinalReal (continuedFractionOrdinalTailZero M) ∧
    continuedFractionOrdinalAction M realOrdinalOne = rationalOrdinalReal (continuedFractionOrdinalTailOne M)
  constructor
  · rw [cfOrdinalAction_code, realOrdinalMul_zero hP, realOrdinalMul_zero hR,
      realOrdinalZero_add hQ, realOrdinalZero_add hS, ht.1, cfRealOrdinalRatio hq hs hs0]
  · rw [cfOrdinalAction_code, realOrdinalMul_one hP, realOrdinalMul_one hR, ht.2,
      cfRealOrdinalRatio (ordinalAdd_mem_omega hp hq) hsum hsum0, cfOrdinalNat_add hp hq,
      cfOrdinalNat_add hr hs]

private def cfActionIncreasing (M : V) : Prop :=
  ∀ {x y}, x ∈ˢ (realOrdinalSet : V) → y ∈ˢ (realOrdinalSet : V) →
    realOrdinalZero ⊆ˢ x → realOrdinalZero ⊆ˢ y → CutLT x y →
      CutLT (continuedFractionOrdinalAction M x) (continuedFractionOrdinalAction M y)

private def cfActionDecreasing (M : V) : Prop :=
  ∀ {x y}, x ∈ˢ (realOrdinalSet : V) → y ∈ˢ (realOrdinalSet : V) →
    realOrdinalZero ⊆ˢ x → realOrdinalZero ⊆ˢ y → CutLT x y →
      CutLT (continuedFractionOrdinalAction M y) (continuedFractionOrdinalAction M x)

private theorem cfCutPoint_nonnegative {x : V} (hx : x ∈ˢ (realOrdinalSet : V)) (h : realOrdinalZero ⊆ˢ x) :
    (0 : CutPoint V) ≤ (⟨x, hx⟩ : CutPoint V) := by
  classical
  by_cases he : realOrdinalZero = x
  · exact Or.inl (OrderedFieldPoint.ext realOrdinal_orderedField he)
  · exact Or.inr ⟨h, he⟩

private theorem cfOrdinalAction_increasing_code {p q r s : V}
    (hp : p ∈ˢ (omega : V)) (hq : q ∈ˢ (omega : V)) (hr : r ∈ˢ (omega : V))
    (hs : s ∈ˢ (omega : V)) (hs0 : s ≠ empty) (hdet : vsucc (ordinalMul q r) = ordinalMul p s) :
    cfActionIncreasing (continuedFractionOrdinalMatrixCode p q r s) := by
  intro x y hx hy hx0 hy0 hxy
  have hdet' : cfPointNat q hq * cfPointNat r hr + 1 = cfPointNat p hp * cfPointNat s hs := by
    rw [← cfPointNat_mul hq hr, ← cfPointNat_mul hp hs, ← cfPointNat_succ (ordinalMul_mem_omega hq hr)]
    congr 1
  have h := (cfTailAction_increasing (cfPointNat_nonneg hr) (cfPointNat_pos hs hs0)
    hdet' (cfCutPoint_nonnegative hx hx0) (cfCutPoint_nonnegative hy hy0)).mpr hxy
  change CutLT (cfTailAction (cfPointNat p hp) (cfPointNat q hq) (cfPointNat r hr) (cfPointNat s hs) ⟨x, hx⟩).val
    (cfTailAction (cfPointNat p hp) (cfPointNat q hq) (cfPointNat r hr) (cfPointNat s hs) ⟨y, hy⟩).val at h
  rwa [cfTailAction_val hp hq hr hs hx, cfTailAction_val hp hq hr hs hy] at h

private theorem cfOrdinalAction_decreasing_code {p q r s : V}
    (hp : p ∈ˢ (omega : V)) (hq : q ∈ˢ (omega : V)) (hr : r ∈ˢ (omega : V))
    (hs : s ∈ˢ (omega : V)) (hs0 : s ≠ empty) (hdet : vsucc (ordinalMul p s) = ordinalMul q r) :
    cfActionDecreasing (continuedFractionOrdinalMatrixCode p q r s) := by
  intro x y hx hy hx0 hy0 hxy
  have hdet' : cfPointNat p hp * cfPointNat s hs + 1 = cfPointNat q hq * cfPointNat r hr := by
    rw [← cfPointNat_mul hp hs, ← cfPointNat_mul hq hr, ← cfPointNat_succ (ordinalMul_mem_omega hp hs)]
    congr 1
  have h := (cfTailAction_decreasing (cfPointNat_nonneg hr) (cfPointNat_pos hs hs0)
    hdet' (cfCutPoint_nonnegative hy hy0) (cfCutPoint_nonnegative hx hx0)).mpr hxy
  change CutLT (cfTailAction (cfPointNat p hp) (cfPointNat q hq) (cfPointNat r hr) (cfPointNat s hs) ⟨y, hy⟩).val
    (cfTailAction (cfPointNat p hp) (cfPointNat q hq) (cfPointNat r hr) (cfPointNat s hs) ⟨x, hx⟩).val at h
  rwa [cfTailAction_val hp hq hr hs hy, cfTailAction_val hp hq hr hs hx] at h

private theorem cfOrdinalAction_orients {a : V → V} (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V))
    {n : V} (hn : n ∈ˢ omega) :
    let M := continuedFractionOrdinalMatrix a n
    cfActionIncreasing M ∨ cfActionDecreasing M := by
  obtain ⟨p, q, r, s, hp, hq, hr, hs, hs0, he⟩ := continuedFractionOrdinalMatrix_valid ha hn
  have hd := continuedFractionOrdinalMatrix_determinant ha hn he
  dsimp only
  rw [he]
  exact hd.elim (fun h => Or.inr (cfOrdinalAction_decreasing_code hp hq hr hs hs0 h))
    (fun h => Or.inl (cfOrdinalAction_increasing_code hp hq hr hs hs0 h))

private theorem cfOrdinalMatrix_action_endpoints {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {n : V} (hn : n ∈ˢ omega) :
    let M := continuedFractionOrdinalMatrix a n
    continuedFractionOrdinalAction M realOrdinalZero = rationalOrdinalReal (continuedFractionOrdinalTailZero M) ∧
      continuedFractionOrdinalAction M realOrdinalOne = rationalOrdinalReal (continuedFractionOrdinalTailOne M) := by
  obtain ⟨p, q, r, s, hp, hq, hr, hs, hs0, he⟩ := continuedFractionOrdinalMatrix_valid ha hn
  dsimp only
  rw [he]
  exact cfOrdinalAction_endpoints_code hp hq hr hs hs0

private theorem cfOrdinalSortedPair {p q : V} (hp : p ∈ˢ (rationalOrdinalSet : V)) (hq : q ∈ˢ rationalOrdinalSet) :
    RationalOrdinalLT q p ↔ CutLT (rationalOrdinalReal q) (rationalOrdinalReal p) :=
  principalCut_order_iff rationalOrdinalLT_linearOrder hq hp

private theorem cfOrdinalEndpoints_increasing {M : V}
    (hp : continuedFractionOrdinalTailZero M ∈ˢ (rationalOrdinalSet : V))
    (hq : continuedFractionOrdinalTailOne M ∈ˢ rationalOrdinalSet)
    (h₀ : continuedFractionOrdinalAction M realOrdinalZero =
      rationalOrdinalReal (continuedFractionOrdinalTailZero M))
    (h₁ : continuedFractionOrdinalAction M realOrdinalOne =
      rationalOrdinalReal (continuedFractionOrdinalTailOne M))
    (ho : cfActionIncreasing M) :
    continuedFractionOrdinalEndpoints M =
      kpair (continuedFractionOrdinalAction M realOrdinalZero) (continuedFractionOrdinalAction M realOrdinalOne) := by
  classical
  have h01 := ho realOrdinalZero_mem realOrdinalOne_mem (Subset.refl _) realOrdinalZero_lt_one.1 realOrdinalZero_lt_one
  have hnot : ¬ RationalOrdinalLT (continuedFractionOrdinalTailOne M) (continuedFractionOrdinalTailZero M) := by
    intro h
    have h10 := (cfOrdinalSortedPair hp hq).mp h
    rw [← h₀, ← h₁] at h10
    exact (CutLT.trans h01 h10).2 rfl
  rw [h₀, h₁]
  unfold continuedFractionOrdinalEndpoints
  dsimp only
  rw [ite_eq_right hnot]
  rfl

private theorem cfOrdinalEndpoints_decreasing {M : V}
    (hp : continuedFractionOrdinalTailZero M ∈ˢ (rationalOrdinalSet : V))
    (hq : continuedFractionOrdinalTailOne M ∈ˢ rationalOrdinalSet)
    (h₀ : continuedFractionOrdinalAction M realOrdinalZero =
      rationalOrdinalReal (continuedFractionOrdinalTailZero M))
    (h₁ : continuedFractionOrdinalAction M realOrdinalOne =
      rationalOrdinalReal (continuedFractionOrdinalTailOne M))
    (ho : cfActionDecreasing M) :
    continuedFractionOrdinalEndpoints M =
      kpair (continuedFractionOrdinalAction M realOrdinalOne) (continuedFractionOrdinalAction M realOrdinalZero) := by
  classical
  have h10 := ho realOrdinalZero_mem realOrdinalOne_mem (Subset.refl _) realOrdinalZero_lt_one.1 realOrdinalZero_lt_one
  rw [h₀, h₁] at h10 ⊢
  have h := (cfOrdinalSortedPair hp hq).mpr h10
  unfold continuedFractionOrdinalEndpoints
  dsimp only
  rw [ite_eq_left h]
  rfl

/-- **Source:** Jech, Chapter 4, irrational tails inside a continued-fraction prefix interval, p.42.
**Statement:** A tail strictly inside the unit interval maps strictly between the ordinal endpoints of its finite prefix.
**Proof:** In the two determinant orientations apply strict monotonicity, respectively antitonicity, to the zero and unit tails.
**Formalization:** The conclusion compares actual real cuts at an internal finite prefix length. -/
theorem continuedFractionOrdinalAction_between {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {n t : V} (hn : n ∈ˢ omega)
    (ht : t ∈ˢ (realOrdinalSet : V)) (ht0 : CutLT realOrdinalZero t) (ht1 : CutLT t realOrdinalOne) :
    let M := continuedFractionOrdinalMatrix a n
    let I := continuedFractionOrdinalEndpoints M
    CutLT (pairFirst I) (continuedFractionOrdinalAction M t) ∧
      CutLT (continuedFractionOrdinalAction M t) (pairSecond I) := by
  have h := cfOrdinalMatrix_action_endpoints ha hn
  have hQ := continuedFractionOrdinalTails_mem ha hn
  rcases cfOrdinalAction_orients ha hn with ho | ho
  · dsimp only
    rw [cfOrdinalEndpoints_increasing hQ.1 hQ.2 h.1 h.2 ho, pairFirst_kpair, pairSecond_kpair]
    exact ⟨ho realOrdinalZero_mem ht (Subset.refl _) ht0.1 ht0,
      ho ht realOrdinalOne_mem ht0.1 realOrdinalZero_lt_one.1 ht1⟩
  · dsimp only
    rw [cfOrdinalEndpoints_decreasing hQ.1 hQ.2 h.1 h.2 ho, pairFirst_kpair, pairSecond_kpair]
    exact ⟨ho ht realOrdinalOne_mem ht0.1 realOrdinalZero_lt_one.1 ht1,
      ho realOrdinalZero_mem ht (Subset.refl _) ht0.1 ht0⟩

private noncomputable def cfDigitTail (b t : V) : V :=
  realOrdinalInv (realOrdinalAdd (realOrdinalNat (vsucc b)) t)

private theorem cfOrdinalNat_mem {n : V} (hn : n ∈ˢ (omega : V)) :
    realOrdinalNat n ∈ˢ (realOrdinalSet : V) := rationalOrdinalReal_mem (rationalOrdinalNat_mem hn)

private theorem cfOrdinalNat_mono {n m : V} (hn : n ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V))
    (h : n ⊆ˢ m) : realOrdinalNat n ⊆ˢ realOrdinalNat m := by
  classical
  by_cases he : n = m
  · rw [he]
    exact Subset.refl _
  · exact ((realOrdinalNat_order_iff hn hm).mpr
      ((((ordinal_natural hn).subset_iff (ordinal_natural hm)).mp h).resolve_left he)).1

private theorem cfDigitTail_spec {b t : V} (hb : b ∈ˢ (omega : V))
    (ht : t ∈ˢ (realOrdinalSet : V)) (ht0 : realOrdinalZero ⊆ˢ t) :
    cfDigitTail b t ∈ˢ (realOrdinalSet : V) ∧ CutLT realOrdinalZero (cfDigitTail b t) ∧
    cfDigitTail b t ⊆ˢ realOrdinalOne ∧ (CutLT realOrdinalZero t → CutLT (cfDigitTail b t) realOrdinalOne) := by
  classical
  let a := realOrdinalNat (vsucc b)
  have ha := cfOrdinalNat_mem (vsucc_mem_omega hb)
  have ha1 : realOrdinalOne ⊆ˢ a := by
    change realOrdinalNat (vsucc empty) ⊆ˢ _
    exact cfOrdinalNat_mono (vsucc_mem_omega empty_mem_omega) (vsucc_mem_omega hb)
      (fun x hx => mem_vsucc.mpr ((mem_vsucc.mp hx).elim (fun he =>
        (not_mem_empty _ he).elim) (fun hm =>
          if h : b = empty then Or.inr (hm.trans h.symm)
          else Or.inl (hm ▸ (ordinal_natural hb).zero_mem_iff.mpr h))))
  have hd := realOrdinalAdd_mem ha ht
  have had : a ⊆ˢ realOrdinalAdd a t := by
    have h := realOrdinalAdd_mono_right (z := a) ht0
    rwa [realOrdinalZero_add ha, realOrdinalAdd_comm t a] at h
  have hd0 := CutLT.of_lt_of_subset realOrdinalZero_lt_one (Subset.trans ha1 had)
  unfold cfDigitTail
  change (realOrdinalInv (realOrdinalAdd a t) ∈ˢ _) ∧ _
  rw [realOrdinalInv_of_pos hd0]
  have h1 : realOrdinalPosInv (realOrdinalOne : V) = realOrdinalOne := by
    rw [← realOrdinalInv_of_pos realOrdinalZero_lt_one, cfOrdinalInv_one]
  refine ⟨realOrdinalPosInv_mem_realOrdinalSet hd hd0, realOrdinalPosInv_pos hd, ?_, ?_⟩
  · rw [← h1]
    exact realOrdinalPosInv_antitone (Subset.trans ha1 had)
  · intro hpos
    have hlt := realOrdinalAdd_lt_add_left realOrdinalZero_mem ht ha hpos
    rw [realOrdinalAdd_zero ha] at hlt
    rw [← h1]
    exact realOrdinalPosInv_lt_of_lt realOrdinalOne_mem hd realOrdinalZero_lt_one
      (CutLT.of_subset_of_lt ha1 hlt)

private theorem cfOrdinalAction_step_at {a : V → V} (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V))
    {n t : V} (hn : n ∈ˢ omega) (ht : t ∈ˢ (realOrdinalSet : V)) (ht0 : realOrdinalZero ⊆ˢ t) :
    continuedFractionOrdinalAction (continuedFractionOrdinalMatrix a (vsucc n)) t =
      continuedFractionOrdinalAction (continuedFractionOrdinalMatrix a n) (cfDigitTail (a n) t) := by
  obtain ⟨p, q, r, s, hp, hq, hr, hs, hs0, he⟩ := continuedFractionOrdinalMatrix_valid ha hn
  rw [continuedFractionOrdinalMatrix_succ a hn, he]
  exact continuedFractionOrdinalAction_step hp hq hr hs hs0 (ha n hn) ht ht0

private theorem cfOrdinalAction_two_between {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {n t : V} (hn : n ∈ˢ omega)
    (ht : t ∈ˢ (realOrdinalSet : V)) (ht0 : realOrdinalZero ⊆ˢ t) :
    let I := continuedFractionOrdinalEndpoints (continuedFractionOrdinalMatrix a n)
    let y := continuedFractionOrdinalAction (continuedFractionOrdinalMatrix a (vsucc (vsucc n))) t
    CutLT (pairFirst I) y ∧ CutLT y (pairSecond I) := by
  have hn' := vsucc_mem_omega hn
  have h' := cfDigitTail_spec (ha _ hn') ht ht0
  have h := cfDigitTail_spec (ha _ hn) h'.1 h'.2.1.1
  dsimp only
  rw [cfOrdinalAction_step_at ha hn' ht ht0, cfOrdinalAction_step_at ha hn h'.1 h'.2.1.1]
  exact continuedFractionOrdinalAction_between ha hn h.1 h.2.1 (h.2.2.2 h'.2.1)

/-- **Source:** Jech, Chapter 4, strict nesting of continued-fraction intervals, p.42.
**Statement:** Two further digits place the closed ordinal prefix interval inside the earlier open interval.
**Proof:** Compose two reciprocal digit tails. The first is positive, making the second strictly between zero and one. Apply the determinant orientation to each endpoint.
**Formalization:** The indices, matrix updates, and endpoint comparisons are internal sets. -/
theorem continuedFractionOrdinalEndpoints_strict_nested {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {n : V} (hn : n ∈ˢ omega) :
    let I := continuedFractionOrdinalEndpoints (continuedFractionOrdinalMatrix a n)
    let J := continuedFractionOrdinalEndpoints (continuedFractionOrdinalMatrix a (vsucc (vsucc n)))
    CutLT (pairFirst I) (pairFirst J) ∧ CutLT (pairSecond J) (pairSecond I) := by
  have hn'' := vsucc_mem_omega (vsucc_mem_omega hn)
  have h₀ := cfOrdinalAction_two_between ha hn realOrdinalZero_mem (Subset.refl _)
  have h₁ := cfOrdinalAction_two_between ha hn realOrdinalOne_mem realOrdinalZero_lt_one.1
  have h := cfOrdinalMatrix_action_endpoints ha hn''
  have hQ := continuedFractionOrdinalTails_mem ha hn''
  dsimp only
  rcases cfOrdinalAction_orients ha hn'' with ho | ho
  · rw [cfOrdinalEndpoints_increasing hQ.1 hQ.2 h.1 h.2 ho, pairFirst_kpair, pairSecond_kpair]
    exact ⟨h₀.1, h₁.2⟩
  · rw [cfOrdinalEndpoints_decreasing hQ.1 hQ.2 h.1 h.2 ho, pairFirst_kpair, pairSecond_kpair]
    exact ⟨h₁.1, h₀.2⟩

private theorem cfActionIncreasing.subset {M x y : V} (ho : cfActionIncreasing M)
    (hx : x ∈ˢ (realOrdinalSet : V)) (hy : y ∈ˢ (realOrdinalSet : V))
    (hx0 : realOrdinalZero ⊆ˢ x) (hy0 : realOrdinalZero ⊆ˢ y) (hxy : x ⊆ˢ y) :
    continuedFractionOrdinalAction M x ⊆ˢ continuedFractionOrdinalAction M y := by
  classical
  by_cases he : x = y
  · subst y
    exact Subset.refl _
  · exact (ho hx hy hx0 hy0 ⟨hxy, he⟩).1

private theorem cfActionDecreasing.subset {M x y : V} (ho : cfActionDecreasing M)
    (hx : x ∈ˢ (realOrdinalSet : V)) (hy : y ∈ˢ (realOrdinalSet : V))
    (hx0 : realOrdinalZero ⊆ˢ x) (hy0 : realOrdinalZero ⊆ˢ y) (hxy : x ⊆ˢ y) :
    continuedFractionOrdinalAction M y ⊆ˢ continuedFractionOrdinalAction M x := by
  classical
  by_cases he : x = y
  · subst y
    exact Subset.refl _
  · exact (ho hx hy hx0 hy0 ⟨hxy, he⟩).1

private theorem cfOrdinalAction_one_between {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {n t : V} (hn : n ∈ˢ omega)
    (ht : t ∈ˢ (realOrdinalSet : V)) (ht0 : realOrdinalZero ⊆ˢ t) :
    let I := continuedFractionOrdinalEndpoints (continuedFractionOrdinalMatrix a n)
    let y := continuedFractionOrdinalAction (continuedFractionOrdinalMatrix a (vsucc n)) t
    pairFirst I ⊆ˢ y ∧ y ⊆ˢ pairSecond I := by
  have hT := cfDigitTail_spec (ha _ hn) ht ht0
  have h := cfOrdinalMatrix_action_endpoints ha hn
  have hQ := continuedFractionOrdinalTails_mem ha hn
  dsimp only
  rw [cfOrdinalAction_step_at ha hn ht ht0]
  rcases cfOrdinalAction_orients ha hn with ho | ho
  · rw [cfOrdinalEndpoints_increasing hQ.1 hQ.2 h.1 h.2 ho, pairFirst_kpair, pairSecond_kpair]
    exact ⟨(ho realOrdinalZero_mem hT.1 (Subset.refl _) hT.2.1.1 hT.2.1).1,
      cfActionIncreasing.subset ho hT.1 realOrdinalOne_mem hT.2.1.1 realOrdinalZero_lt_one.1 hT.2.2.1⟩
  · rw [cfOrdinalEndpoints_decreasing hQ.1 hQ.2 h.1 h.2 ho, pairFirst_kpair, pairSecond_kpair]
    exact ⟨cfActionDecreasing.subset ho hT.1 realOrdinalOne_mem hT.2.1.1 realOrdinalZero_lt_one.1 hT.2.2.1,
      (ho realOrdinalZero_mem hT.1 (Subset.refl _) hT.2.1.1 hT.2.1).1⟩

/-- **Source:** Jech, Chapter 4, nesting of continued-fraction intervals, p.42.
**Statement:** Both endpoints after the next digit are inside the previous closed ordinal interval.
**Proof:** A reciprocal digit tail sends each of the zero and unit tails into the closed unit interval. Apply the parent action in its determinant orientation.
**Formalization:** The comparisons are inclusions between the actual cut endpoints. -/
theorem continuedFractionOrdinalEndpoints_nested {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {n : V} (hn : n ∈ˢ omega) :
    let I := continuedFractionOrdinalEndpoints (continuedFractionOrdinalMatrix a n)
    let J := continuedFractionOrdinalEndpoints (continuedFractionOrdinalMatrix a (vsucc n))
    pairFirst I ⊆ˢ pairFirst J ∧ pairSecond J ⊆ˢ pairSecond I := by
  have hn' := vsucc_mem_omega hn
  have h₀ := cfOrdinalAction_one_between ha hn realOrdinalZero_mem (Subset.refl _)
  have h₁ := cfOrdinalAction_one_between ha hn realOrdinalOne_mem realOrdinalZero_lt_one.1
  have h := cfOrdinalMatrix_action_endpoints ha hn'
  have hQ := continuedFractionOrdinalTails_mem ha hn'
  dsimp only
  rcases cfOrdinalAction_orients ha hn' with ho | ho
  · rw [cfOrdinalEndpoints_increasing hQ.1 hQ.2 h.1 h.2 ho, pairFirst_kpair, pairSecond_kpair]
    exact ⟨h₀.1, h₁.2⟩
  · rw [cfOrdinalEndpoints_decreasing hQ.1 hQ.2 h.1 h.2 ho, pairFirst_kpair, pairSecond_kpair]
    exact ⟨h₁.1, h₀.2⟩

/-- **Source:** Jech, Chapter 4, continued-fraction prefix endpoints, p.42.
**Statement:** The left endpoint at an internal length is strictly below the right endpoint.
**Proof:** The determinant gives one of the two strict orientations of the tail action on zero and one.
**Formalization:** The endpoints and their comparison are actual lower cuts. -/
theorem continuedFractionOrdinalEndpoints_lt {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {n : V} (hn : n ∈ˢ omega) :
    let I := continuedFractionOrdinalEndpoints (continuedFractionOrdinalMatrix a n)
    CutLT (pairFirst I) (pairSecond I) := by
  have h := cfOrdinalMatrix_action_endpoints ha hn
  have hQ := continuedFractionOrdinalTails_mem ha hn
  dsimp only
  rcases cfOrdinalAction_orients ha hn with ho | ho
  · rw [cfOrdinalEndpoints_increasing hQ.1 hQ.2 h.1 h.2 ho, pairFirst_kpair, pairSecond_kpair]
    exact ho realOrdinalZero_mem realOrdinalOne_mem (Subset.refl _) realOrdinalZero_lt_one.1 realOrdinalZero_lt_one
  · rw [cfOrdinalEndpoints_decreasing hQ.1 hQ.2 h.1 h.2 ho, pairFirst_kpair, pairSecond_kpair]
    exact ho realOrdinalZero_mem realOrdinalOne_mem (Subset.refl _) realOrdinalZero_lt_one.1 realOrdinalZero_lt_one

/-- **Source:** Jech, Chapter 4, empty continued-fraction interval, p.42.
**Statement:** The empty internal prefix has zero and one as endpoints.
**Proof:** The identity matrix fixes both unit-interval endpoints.
**Formalization:** The lengths and endpoints are native ordinals and rational cuts. -/
theorem continuedFractionOrdinalEndpoints_zero {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) :
    continuedFractionOrdinalEndpoints (continuedFractionOrdinalMatrix a empty) =
      kpair realOrdinalZero realOrdinalOne := by
  have h := cfOrdinalMatrix_action_endpoints ha empty_mem_omega
  have hQ := continuedFractionOrdinalTails_mem ha empty_mem_omega
  have ho : cfActionIncreasing (continuedFractionOrdinalMatrix a empty) := by
    rw [continuedFractionOrdinalMatrix_zero]
    apply cfOrdinalAction_increasing_code (vsucc_mem_omega empty_mem_omega) empty_mem_omega
      empty_mem_omega (vsucc_mem_omega empty_mem_omega) (vsucc_ne_empty _)
    rw [ordinalMul_zero, ordinalMul_one (ordinal_empty (V := V)).succ]
  rw [cfOrdinalEndpoints_increasing hQ.1 hQ.2 h.1 h.2 ho, continuedFractionOrdinalMatrix_zero,
    continuedFractionOrdinalAction_identity realOrdinalZero_mem,
    continuedFractionOrdinalAction_identity realOrdinalOne_mem]

private theorem cfDigitTail_one_lt_zero {b : V} (hb : b ∈ˢ (omega : V)) :
    CutLT (cfDigitTail b realOrdinalOne) (cfDigitTail b realOrdinalZero) := by
  let D := realOrdinalNat (vsucc b)
  have hD := cfOrdinalNat_mem (vsucc_mem_omega hb)
  have hD0 : CutLT realOrdinalZero D :=
    (realOrdinalNat_order_iff empty_mem_omega (vsucc_mem_omega hb)).mpr
      (((ordinal_natural hb).succ.zero_mem_iff).mpr (vsucc_ne_empty _))
  have hlt := realOrdinalAdd_lt_add_left realOrdinalZero_mem realOrdinalOne_mem hD realOrdinalZero_lt_one
  rw [realOrdinalAdd_zero hD] at hlt
  have hD' := realOrdinalAdd_mem hD realOrdinalOne_mem
  unfold cfDigitTail
  change CutLT (realOrdinalInv (realOrdinalAdd D realOrdinalOne)) (realOrdinalInv (realOrdinalAdd D realOrdinalZero))
  rw [realOrdinalAdd_zero hD, realOrdinalInv_of_pos hD0, realOrdinalInv_of_pos (CutLT.trans hD0 hlt)]
  exact realOrdinalPosInv_lt_of_lt hD hD' hD0 hlt

private theorem cfDigitTail_digit_order {b c : V} (hb : b ∈ˢ (omega : V)) (hc : c ∈ˢ (omega : V))
    (hbc : b ∈ˢ c) : cfDigitTail c realOrdinalZero ⊆ˢ cfDigitTail b realOrdinalOne := by
  have hb' := vsucc_mem_omega hb
  have hc' := vsucc_mem_omega hc
  have hb'' := vsucc_mem_omega hb'
  have hb0 : CutLT realOrdinalZero (realOrdinalNat (vsucc (vsucc b))) :=
    (realOrdinalNat_order_iff empty_mem_omega hb'').mpr
      ((ordinal_natural hb'').zero_mem_iff.mpr (vsucc_ne_empty _))
  have hc0 : CutLT realOrdinalZero (realOrdinalNat (vsucc c)) :=
    (realOrdinalNat_order_iff empty_mem_omega hc').mpr
      ((ordinal_natural hc').zero_mem_iff.mpr (vsucc_ne_empty _))
  have hsub₀ : vsucc b ⊆ˢ c := (ordinal_natural hc).succ_subset_iff.mpr hbc
  have hsub : vsucc (vsucc b) ⊆ˢ vsucc c := (ordinal_natural hc').succ_subset_iff.mpr
    (mem_vsucc.mpr ((((ordinal_natural hb).succ.subset_iff (ordinal_natural hc)).mp hsub₀).elim
      Or.inr Or.inl))
  unfold cfDigitTail
  rw [realOrdinalAdd_zero (cfOrdinalNat_mem hc'), ← cfOrdinalNat_succ hb',
    realOrdinalInv_of_pos hb0, realOrdinalInv_of_pos hc0]
  exact realOrdinalPosInv_antitone (cfOrdinalNat_mono hb'' hc' hsub)

private theorem cfOrdinalChildEndpoints_order {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {n : V} (hn : n ∈ˢ omega) :
    let M := continuedFractionOrdinalMatrix a n
    let J := continuedFractionOrdinalEndpoints (continuedFractionOrdinalMatrix a (vsucc n))
    let x := continuedFractionOrdinalAction M (cfDigitTail (a n) realOrdinalOne)
    let y := continuedFractionOrdinalAction M (cfDigitTail (a n) realOrdinalZero)
    (cfActionIncreasing M → J = kpair x y) ∧ (cfActionDecreasing M → J = kpair y x) := by
  classical
  let M := continuedFractionOrdinalMatrix a n
  let N := continuedFractionOrdinalMatrix a (vsucc n)
  have h₀ := cfDigitTail_spec (ha _ hn) realOrdinalZero_mem (Subset.refl _)
  have h₁ := cfDigitTail_spec (ha _ hn) realOrdinalOne_mem realOrdinalZero_lt_one.1
  have hlt := cfDigitTail_one_lt_zero (ha _ hn)
  have he := cfOrdinalMatrix_action_endpoints ha (vsucc_mem_omega hn)
  have hQ := continuedFractionOrdinalTails_mem ha (vsucc_mem_omega hn)
  have h₀eq := cfOrdinalAction_step_at ha hn realOrdinalZero_mem (Subset.refl _)
  have h₁eq := cfOrdinalAction_step_at ha hn realOrdinalOne_mem realOrdinalZero_lt_one.1
  change continuedFractionOrdinalAction N realOrdinalZero = _ at h₀eq
  change continuedFractionOrdinalAction N realOrdinalOne = _ at h₁eq
  change (cfActionIncreasing M → _) ∧ (cfActionDecreasing M → _)
  constructor
  · intro ho
    have h := ho h₁.1 h₀.1 h₁.2.1.1 h₀.2.1.1 hlt
    rw [← h₀eq, ← h₁eq, he.1, he.2] at h
    have hqp := (cfOrdinalSortedPair hQ.1 hQ.2).mpr h
    rw [← h₀eq, ← h₁eq, he.1, he.2]
    unfold continuedFractionOrdinalEndpoints
    dsimp only
    rw [ite_eq_left hqp]
    rfl
  · intro ho
    have h := ho h₁.1 h₀.1 h₁.2.1.1 h₀.2.1.1 hlt
    rw [← h₀eq, ← h₁eq, he.1, he.2] at h
    have hqp : ¬ RationalOrdinalLT (continuedFractionOrdinalTailOne N) (continuedFractionOrdinalTailZero N) := by
      intro hq
      exact (CutLT.trans h ((cfOrdinalSortedPair hQ.1 hQ.2).mp hq)).2 rfl
    rw [← h₀eq, ← h₁eq, he.1, he.2]
    unfold continuedFractionOrdinalEndpoints
    dsimp only
    rw [ite_eq_right hqp]
    rfl

/-- **Source:** Jech, Chapter 4, separation of sibling continued-fraction intervals, p.42.
**Statement:** If two equal finite prefixes take different next ordinal digits, the upper endpoint of one child is below or equal to the lower endpoint of the other.
**Proof:** The upper tail for the greater digit is below the lower tail for the smaller digit. The parent determinant decides whether to reverse that order.
**Formalization:** Equal prefixes are compared by their internal continuant matrix and the result compares actual cuts. -/
theorem continuedFractionOrdinalSibling_separated {a b : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V))
    (hb : ∀ i, i ∈ˢ (omega : V) → b i ∈ˢ (omega : V)) {n : V} (hn : n ∈ˢ omega)
    (he : continuedFractionOrdinalMatrix a n = continuedFractionOrdinalMatrix b n) (hne : a n ≠ b n) :
    let I := continuedFractionOrdinalEndpoints (continuedFractionOrdinalMatrix a (vsucc n))
    let J := continuedFractionOrdinalEndpoints (continuedFractionOrdinalMatrix b (vsucc n))
    (pairSecond I ⊆ˢ pairFirst J) ∨ (pairSecond J ⊆ˢ pairFirst I) := by
  have hA := cfOrdinalChildEndpoints_order ha hn
  have hB := cfOrdinalChildEndpoints_order hb hn
  have h0a := cfDigitTail_spec (ha _ hn) realOrdinalZero_mem (Subset.refl _)
  have h1a := cfDigitTail_spec (ha _ hn) realOrdinalOne_mem realOrdinalZero_lt_one.1
  have h0b := cfDigitTail_spec (hb _ hn) realOrdinalZero_mem (Subset.refl _)
  have h1b := cfDigitTail_spec (hb _ hn) realOrdinalOne_mem realOrdinalZero_lt_one.1
  rw [← he] at hB
  dsimp only
  rcases cfOrdinalAction_orients ha hn with ho | ho
  · rw [hA.1 ho, hB.1 ho, pairFirst_kpair, pairSecond_kpair, pairFirst_kpair, pairSecond_kpair]
    rcases (ordinal_natural (ha _ hn)).trichotomy (ordinal_natural (hb _ hn)) with h | h | h
    · exact Or.inr (cfActionIncreasing.subset ho h0b.1 h1a.1 h0b.2.1.1 h1a.2.1.1
        (cfDigitTail_digit_order (ha _ hn) (hb _ hn) h))
    · exact (hne h).elim
    · exact Or.inl (cfActionIncreasing.subset ho h0a.1 h1b.1 h0a.2.1.1 h1b.2.1.1
        (cfDigitTail_digit_order (hb _ hn) (ha _ hn) h))
  · rw [hA.2 ho, hB.2 ho, pairFirst_kpair, pairSecond_kpair, pairFirst_kpair, pairSecond_kpair]
    rcases (ordinal_natural (ha _ hn)).trichotomy (ordinal_natural (hb _ hn)) with h | h | h
    · exact Or.inl (cfActionDecreasing.subset ho h0b.1 h1a.1 h0b.2.1.1 h1a.2.1.1
        (cfDigitTail_digit_order (ha _ hn) (hb _ hn) h))
    · exact (hne h).elim
    · exact Or.inr (cfActionDecreasing.subset ho h0a.1 h1b.1 h0a.2.1.1 h1b.2.1.1
        (cfDigitTail_digit_order (hb _ hn) (ha _ hn) h))

end Jech.Chapter04
