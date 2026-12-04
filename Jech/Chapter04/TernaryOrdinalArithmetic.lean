import Jech.Chapter04.DyadicOrdinalRadii
import Jech.Chapter04.RationalOrdinalOrderOperations

/-!
# Trisecting rational interval codes

The width of a third is the difference of the endpoints times the reciprocal
of the ordinal rational numeral three. Two successive additions of this width
produce the inner endpoints without decoding any rational code.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, ternary coding, pp. 37, 44.
**Definition:** Three is the rational numeral at the third successor of zero.
**Rationale:** Its reciprocal scales the width of an interval to a third.
**Formalization:** This is an actual reduced rational code. -/
noncomputable def ternaryOrdinalThree : V := rationalOrdinalNat (vsucc (vsucc (vsucc empty)))

/-- **Source:** Jech, Chapter 4, ternary coding, pp. 37, 44.
**Statement:** The divisor three belongs to the ordinal rational carrier.
**Proof:** Apply rational numeral membership at the third successor.
**Formalization:** Numeral membership is an internal finite ordinal fact. -/
theorem ternaryOrdinalThree_mem : (ternaryOrdinalThree : V) ∈ˢ rationalOrdinalSet :=
  rationalOrdinalNat_mem (vsucc_mem_omega (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega)))

/-- **Source:** Jech, Chapter 4, ternary coding, pp. 37, 44.
**Statement:** The divisor three is positive.
**Proof:** Its numerator is the positive integer tag of a nonempty finite ordinal.
**Formalization:** The comparison is in the ordinal rational order. -/
theorem ternaryOrdinalThree_pos : RationalOrdinalLT (rationalOrdinalZero : V) ternaryOrdinalThree := by
  apply (rationalOrdinal_zero_lt_iff ternaryOrdinalThree_mem).mpr
  rw [ternaryOrdinalThree, rationalOrdinalNat, pairFirst_kpair]
  simp only [IntegerOrdinalLT, (integerOrdinalParts_left _).1, (integerOrdinalParts_left _).2, ordinalAdd_zero]
  exact mem_vsucc.mpr (Or.inl (mem_vsucc.mpr (Or.inl (self_mem_vsucc empty))))

/-- **Source:** Jech, Chapter 4, ternary coding, pp. 37, 44.
**Definition:** The width of each third of the interval with endpoints `a` and `b`.
**Rationale:** Each stage removes the middle third of the parent's width.
**Formalization:** The formula uses operations on reduced ordinal rational codes. -/
noncomputable def ternaryOrdinalThird (a b : V) : V :=
  rationalOrdinalMul (rationalOrdinalInv ternaryOrdinalThree) (rationalOrdinalAdd b (rationalOrdinalNeg a))

/-- **Source:** Jech, Chapter 4, ternary coding, pp. 37, 44.
**Statement:** A third of an ordered rational interval is a positive rational width, and three such
steps reach the right endpoint.
**Proof:** The difference is positive by strict translation, and multiplication by the reciprocal
of three preserves positivity. Distribution and reciprocal cancellation give the endpoint equation.
**Formalization:** The argument uses the ordinal rational field laws on actual endpoint codes. -/
theorem ternaryOrdinalThird_spec {a b : V} (ha : a ∈ˢ (rationalOrdinalSet : V))
    (hb : b ∈ˢ rationalOrdinalSet) (hab : RationalOrdinalLT a b) :
    let t := ternaryOrdinalThird a b
    t ∈ˢ rationalOrdinalSet ∧ RationalOrdinalLT rationalOrdinalZero t ∧
      rationalOrdinalAdd (rationalOrdinalAdd (rationalOrdinalAdd a t) t) t = b := by
  let d := rationalOrdinalAdd b (rationalOrdinalNeg a)
  let i : V := rationalOrdinalInv ternaryOrdinalThree
  let t := rationalOrdinalMul i d
  change t ∈ˢ rationalOrdinalSet ∧ RationalOrdinalLT rationalOrdinalZero t ∧
    rationalOrdinalAdd (rationalOrdinalAdd (rationalOrdinalAdd a t) t) t = b
  have hn := rationalOrdinalNeg_mem ha
  have hd : d ∈ˢ rationalOrdinalSet := rationalOrdinalAdd_mem hb hn
  have hi : i ∈ˢ rationalOrdinalSet := rationalOrdinalInv_mem ternaryOrdinalThree_mem
  have ht : t ∈ˢ rationalOrdinalSet := rationalOrdinalMul_mem hi hd
  have hthree : (ternaryOrdinalThree : V) ≠ rationalOrdinalZero := fun h =>
    rationalOrdinalLT_linearOrder.irrefl rationalOrdinalZero_mem (h ▸ ternaryOrdinalThree_pos)
  have hdp : RationalOrdinalLT rationalOrdinalZero d := by
    have h := (rationalOrdinalAdd_lt_add_left_iff ha hb hn).mpr hab
    rw [rationalOrdinalAdd_comm hn ha, rationalOrdinalAdd_neg ha, rationalOrdinalAdd_comm hn hb] at h
    exact h
  have hthreeAdd : (ternaryOrdinalThree : V) =
      rationalOrdinalAdd (rationalOrdinalAdd rationalOrdinalOne rationalOrdinalOne) rationalOrdinalOne := by
    unfold ternaryOrdinalThree
    rw [rationalOrdinalNat_succ (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega)),
      rationalOrdinalNat_succ (vsucc_mem_omega empty_mem_omega)]
    rfl
  have hthreeTimes : rationalOrdinalMul ternaryOrdinalThree t = d := by
    change rationalOrdinalMul ternaryOrdinalThree (rationalOrdinalMul i d) = d
    rw [← rationalOrdinalMul_assoc ternaryOrdinalThree_mem hi hd]
    change rationalOrdinalMul (rationalOrdinalMul ternaryOrdinalThree (rationalOrdinalInv ternaryOrdinalThree)) d = d
    rw [rationalOrdinalMul_inv_cancel ternaryOrdinalThree_mem hthree, rationalOrdinalOne_mul hd]
  have htSum : rationalOrdinalAdd (rationalOrdinalAdd t t) t = d := by
    rw [← hthreeTimes, rationalOrdinalMul_comm ternaryOrdinalThree_mem ht, hthreeAdd,
      rationalOrdinalMul_add ht (rationalOrdinalAdd_mem rationalOrdinalOne_mem rationalOrdinalOne_mem)
        rationalOrdinalOne_mem,
      rationalOrdinalMul_add ht rationalOrdinalOne_mem rationalOrdinalOne_mem,
      rationalOrdinalMul_one ht]
  refine ⟨ht, rationalOrdinalMul_pos hi hd (rationalOrdinalInv_pos ternaryOrdinalThree_mem ternaryOrdinalThree_pos) hdp, ?_⟩
  rw [rationalOrdinalAdd_assoc (rationalOrdinalAdd_mem ha ht) ht ht,
    rationalOrdinalAdd_assoc ha ht (rationalOrdinalAdd_mem ht ht),
    rationalOrdinalAdd_comm ht (rationalOrdinalAdd_mem ht ht), htSum]
  change rationalOrdinalAdd a (rationalOrdinalAdd b (rationalOrdinalNeg a)) = b
  rw [rationalOrdinalAdd_comm hb hn, ← rationalOrdinalAdd_assoc ha hn hb,
    rationalOrdinalAdd_neg ha, rationalOrdinalZero_add hb]

/-- **Source:** Jech, Chapter 4, ternary coding, pp. 37, 44.
**Statement:** The two inner endpoints lie strictly between the original endpoints, in order.
**Proof:** Translate the positivity of the same third-width from each successive endpoint.
**Formalization:** All comparisons are in the ordinal rational order. -/
theorem ternaryOrdinalThird_bounds {a b : V} (ha : a ∈ˢ (rationalOrdinalSet : V))
    (hb : b ∈ˢ rationalOrdinalSet) (hab : RationalOrdinalLT a b) :
    let t := ternaryOrdinalThird a b
    let l := rationalOrdinalAdd a t
    let r := rationalOrdinalAdd l t
    RationalOrdinalLT a l ∧ RationalOrdinalLT l r ∧ RationalOrdinalLT r b := by
  let t := ternaryOrdinalThird a b
  let l := rationalOrdinalAdd a t
  let r := rationalOrdinalAdd l t
  change RationalOrdinalLT a l ∧ RationalOrdinalLT l r ∧ RationalOrdinalLT r b
  have spec : t ∈ˢ rationalOrdinalSet ∧ RationalOrdinalLT rationalOrdinalZero t ∧
      rationalOrdinalAdd r t = b := ternaryOrdinalThird_spec ha hb hab
  obtain ⟨ht, hp, he⟩ := spec
  have hl : l ∈ˢ rationalOrdinalSet := rationalOrdinalAdd_mem ha ht
  have hr : r ∈ˢ rationalOrdinalSet := rationalOrdinalAdd_mem hl ht
  have step {x : V} (hx : x ∈ˢ rationalOrdinalSet) : RationalOrdinalLT x (rationalOrdinalAdd x t) := by
    simpa only [rationalOrdinalAdd_zero hx] using
      (rationalOrdinalAdd_lt_add_left_iff rationalOrdinalZero_mem ht hx).mpr hp
  have hlast := step hr
  rw [he] at hlast
  exact ⟨step ha, step hl, hlast⟩

/-- **Source:** Jech, Chapter 4, length of the ternary intervals, pp. 37, 44.
**Definition:** The stage width is obtained by internally iterating multiplication by a third, starting at one.
**Rationale:** An ordinal iteration supplies all the widths on one graph.
**Formalization:** The natural index is an element of omega and the multiplication is on ordinal rational codes. -/
noncomputable def ternaryOrdinalScale (n : V) : V :=
  value (omegaIteration (rationalOrdinalMul (rationalOrdinalInv ternaryOrdinalThree)) rationalOrdinalOne) n

/-- **Source:** Jech, Chapter 4, length of the ternary intervals, pp. 37, 44.
**Statement:** The initial ternary width is one.
**Proof:** Evaluate the initial value of the internal iteration.
**Formalization:** Both the index and the width use their ordinal codes. -/
theorem ternaryOrdinalScale_zero : ternaryOrdinalScale (empty : V) = rationalOrdinalOne := by
  rw [ternaryOrdinalScale, omegaIteration_zero]

/-- **Source:** Jech, Chapter 4, length of the ternary intervals, pp. 37, 44.
**Statement:** One step multiplies the previous width by a third.
**Proof:** Evaluate the successor equation of the internal iteration.
**Formalization:** The step works on an arbitrary internal natural index. -/
theorem ternaryOrdinalScale_succ {n : V} (hn : n ∈ˢ (omega : V)) :
    ternaryOrdinalScale (vsucc n) =
      rationalOrdinalMul (rationalOrdinalInv ternaryOrdinalThree) (ternaryOrdinalScale n) := by
  rw [ternaryOrdinalScale, omegaIteration_succ _ _ hn]
  rfl

/-- **Source:** Jech, Chapter 4, length of the ternary intervals, pp. 37, 44.
**Statement:** Each stage width is a positive reduced ordinal rational.
**Proof:** Internally iterate the product of two positive reduced rational codes, starting at one.
**Formalization:** Both the carrier membership and the strict inequality use ordinal rational operations. -/
theorem ternaryOrdinalScale_mem_pos {n : V} (hn : n ∈ˢ (omega : V)) :
    ternaryOrdinalScale n ∈ˢ rationalOrdinalSet ∧ RationalOrdinalLT rationalOrdinalZero (ternaryOrdinalScale n) := by
  apply natural_induction (fun n => ternaryOrdinalScale n ∈ˢ rationalOrdinalSet ∧
    RationalOrdinalLT rationalOrdinalZero (ternaryOrdinalScale n)) ?_ ?_ hn
  · rw [ternaryOrdinalScale_zero]
    exact ⟨rationalOrdinalOne_mem, rationalOrdinalZero_lt_one⟩
  · intro n hn h
    rw [ternaryOrdinalScale_succ hn]
    have hthird := rationalOrdinalInv_mem (V := V) ternaryOrdinalThree_mem
    exact ⟨rationalOrdinalMul_mem hthird h.1, rationalOrdinalMul_pos hthird h.1
      (rationalOrdinalInv_pos ternaryOrdinalThree_mem ternaryOrdinalThree_pos) h.2⟩

private theorem ternaryOrdinalScale_double_lt {n : V} (hn : n ∈ˢ (omega : V)) :
    RationalOrdinalLT (rationalOrdinalAdd (ternaryOrdinalScale (vsucc n)) (ternaryOrdinalScale (vsucc n)))
      (ternaryOrdinalScale n) := by
  have hs := ternaryOrdinalScale_mem_pos hn
  have hz : rationalOrdinalNeg (rationalOrdinalZero : V) = rationalOrdinalZero := by
    have he := rationalOrdinalAdd_neg (V := V) rationalOrdinalZero_mem
    rwa [rationalOrdinalZero_add (rationalOrdinalNeg_mem rationalOrdinalZero_mem)] at he
  have he : ternaryOrdinalThird rationalOrdinalZero (ternaryOrdinalScale n) = ternaryOrdinalScale (vsucc n) := by
    rw [ternaryOrdinalThird, hz, rationalOrdinalAdd_zero hs.1, ternaryOrdinalScale_succ hn]
  have hl := (ternaryOrdinalThird_bounds rationalOrdinalZero_mem hs.1 hs.2).2.2
  change RationalOrdinalLT (rationalOrdinalAdd (rationalOrdinalAdd rationalOrdinalZero
    (ternaryOrdinalThird rationalOrdinalZero (ternaryOrdinalScale n)))
    (ternaryOrdinalThird rationalOrdinalZero (ternaryOrdinalScale n))) (ternaryOrdinalScale n) at hl
  rw [he, rationalOrdinalZero_add (ternaryOrdinalScale_mem_pos (vsucc_mem_omega hn)).1] at hl
  exact hl

private theorem rationalOrdinal_double_reflects_lt {a b : V} (ha : a ∈ˢ (rationalOrdinalSet : V))
    (hb : b ∈ˢ rationalOrdinalSet)
    (h : RationalOrdinalLT (rationalOrdinalAdd a a) (rationalOrdinalAdd b b)) : RationalOrdinalLT a b := by
  rcases rationalOrdinalLT_linearOrder.trichotomy ha hb with hlt | rfl | hgt
  · exact hlt
  · exact False.elim (rationalOrdinalLT_linearOrder.irrefl (rationalOrdinalAdd_mem ha ha) h)
  · have hleft := (rationalOrdinalAdd_lt_add_left_iff hb ha hb).mpr hgt
    have hright := (rationalOrdinalAdd_lt_add_left_iff hb ha ha).mpr hgt
    rw [rationalOrdinalAdd_comm ha hb] at hright
    have hab := rationalOrdinalLT_linearOrder.trans (rationalOrdinalAdd_mem ha ha)
      (rationalOrdinalAdd_mem hb hb) (rationalOrdinalAdd_mem hb ha) h hleft
    exact False.elim (rationalOrdinalLT_linearOrder.irrefl (rationalOrdinalAdd_mem ha ha)
      (rationalOrdinalLT_linearOrder.trans (rationalOrdinalAdd_mem ha ha)
        (rationalOrdinalAdd_mem hb ha) (rationalOrdinalAdd_mem ha ha) hab hright))

/-- **Source:** Jech, Chapter 4, shrinking ternary intervals and dyadic radii, pp. 42, 44.
**Statement:** The ternary width at a successor is strictly below the dyadic weight at its predecessor.
**Proof:** Twice the new ternary width is below the prior ternary width, whereas twice the new dyadic width
is exactly its predecessor. The ordinal rational order reflects the strict comparison of the doubles.
**Formalization:** Induction uses natural ordinals and compares only internal reduced rational codes. -/
theorem ternaryOrdinalScale_lt_dyadic {n : V} (hn : n ∈ˢ (omega : V)) :
    RationalOrdinalLT (ternaryOrdinalScale (vsucc n)) (dyadicOrdinalWeight n) := by
  apply natural_induction (fun n => RationalOrdinalLT (ternaryOrdinalScale (vsucc n)) (dyadicOrdinalWeight n)) ?_ ?_ hn
  · apply rationalOrdinal_double_reflects_lt (ternaryOrdinalScale_mem_pos (vsucc_mem_omega empty_mem_omega)).1
      (dyadicOrdinalWeight_mem empty_mem_omega)
    rw [dyadicOrdinalWeight_first_double]
    change RationalOrdinalLT _ (rationalOrdinalOne : V)
    rw [← ternaryOrdinalScale_zero]
    exact ternaryOrdinalScale_double_lt empty_mem_omega
  · intro n hn ih
    have hs := (ternaryOrdinalScale_mem_pos (vsucc_mem_omega (vsucc_mem_omega hn))).1
    apply rationalOrdinal_double_reflects_lt hs (dyadicOrdinalWeight_mem (vsucc_mem_omega hn))
    rw [dyadicOrdinalWeight_double hn]
    exact rationalOrdinalLT_linearOrder.trans (rationalOrdinalAdd_mem hs hs)
      (ternaryOrdinalScale_mem_pos (vsucc_mem_omega hn)).1 (dyadicOrdinalWeight_mem hn)
      (ternaryOrdinalScale_double_lt (vsucc_mem_omega hn)) ih

end Jech.Chapter04
