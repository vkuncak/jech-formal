import Jech.Chapter04.ContinuedFractions
import Jech.Chapter04.ContinuedFractionOrdinalAction
import Jech.Chapter04.OrderedFieldUniqueness
import Jech.Chapter04.RealOrdinalCutStep
import Jech.Chapter04.RealOrdinalMultiplicationBridge

/-!
# Recovering the continued-fraction digits

## Reciprocal, integer part, and remainder

For an irrational $x$ in $(0,1)$, its reciprocal is greater than
one and is still irrational. There is a unique positive integer
$a$ with

$$a<\frac1x<a+1.$$

The next remainder is $y=1/x-a$, again an irrational in $(0,1)$,
and $x=1/(a+y)$. Repeating this operation recovers the continued
fraction one digit at a time. In Baire-space coordinates we record
$a-1$, a natural number, because the forward construction interprets
entry $b$ as positive digit $b+1$.

The existence of the integer part follows from the already proved
Archimedean integer-bracket theorem for the internal real field.
Irrationality excludes equality with either integer endpoint.
The selected digit is the least natural satisfying the two strict
inequalities. Omega recursion then produces the complete remainder
sequence, and Replacement forms the digit graph. Every object in
this construction belongs to the same internal set universe.

Some arithmetic proofs use the existing faithful typed view of the
real carrier. Its elements are precisely real members of V paired
with membership proofs, and its operations project to the explicit
cut operations. This permits the proved field identities to be
used without introducing a second real-number model.

<details class="proof" markdown="1">
<summary>Why the inverse step stays in the irrational unit interval</summary>

If the reciprocal of an irrational were rational, inverting again
would make the original real rational. Subtracting a rational from
an irrational also preserves irrationality, since adding that
rational back would contradict the original irrationality.

An ordinal rational excluded from the cut gives an internal natural
upper bound for $1/x$. Finite induction then finds neighboring
natural cuts around $1/x$. Neither endpoint equals the irrational
reciprocal. Subtracting the lower endpoint gives a remainder strictly
between zero and one. Adding it back and applying the reciprocal
identity recovers $x$.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-- **Source:** Jech, Chapter 4, irrational numbers in the continued-fraction correspondence, p.42.
**Statement:** An irrational point is a real unequal to every principal rational real.
**Proof:** Expand the rational-image complement and the rational-code representation.
**Formalization:** This characterizes the existing actual irrational carrier. -/
theorem mem_irrationalSet_iff {x : V} : x ∈ˢ (irrationalSet : V) ↔
    x ∈ˢ (realSet : V) ∧ ∀ q : Rat, x ≠ realOfRat q := by
  constructor
  · intro hx
    have h := mem_diff.mp hx
    refine ⟨h.1, ?_⟩
    intro q he
    exact h.2 (mem_image.mpr ⟨rationalCode q, rationalCode_mem q, he⟩)
  · rintro ⟨hx, hnot⟩
    refine mem_diff.mpr ⟨hx, ?_⟩
    intro h
    obtain ⟨q, hq, he⟩ := mem_image.mp h
    obtain ⟨q, rfl⟩ := mem_rationalSet.mp hq
    exact hnot q he

/-- **Source:** Jech, Chapter 4, irrational unit interval, p.42.
**Statement:** Unit-interval irrational membership is irrationality and
the two strict real bounds.
**Proof:** Expand the intersection and interval definitions.
**Formalization:** Retains the actual carrier conventions used by both maps. -/
theorem mem_irrationalUnitInterval_iff {x : V} : x ∈ˢ (irrationalUnitInterval : V) ↔
    x ∈ˢ (irrationalSet : V) ∧ RealLT realZero x ∧ RealLT x realOne := by
  constructor
  · intro hx
    have h := mem_inter.mp hx
    exact ⟨h.1, (mem_orderInterval.mp h.2).2⟩
  · rintro ⟨hx, h0, h1⟩
    exact mem_inter.mpr ⟨hx, mem_orderInterval.mpr
      ⟨(mem_irrationalSet_iff.mp hx).1, h0, h1⟩⟩

private theorem realInv_inv_cut {x : V} (hx : x ∈ˢ (realSet : V)) :
    realInv (realInv x) = x :=
  congrArg OrderedFieldPoint.val (Lean.Grind.Field.inv_inv (⟨x, hx⟩ : RealFieldPoint V))

/-- **Source:** Jech, Chapter 4, irrational numbers for the continued-fraction correspondence, p.42.
**Statement:** An irrational point is a real unequal to the principal cut of every ordinal rational.
**Proof:** The established and ordinal rational carriers have the same principal cuts.
**Formalization:** The quantifier ranges over the actual reduced rational carrier. -/
theorem mem_irrationalSet_iff_ordinal {x : V} : x ∈ˢ (irrationalSet : V) ↔
    x ∈ˢ (realSet : V) ∧ ∀ p, p ∈ˢ (rationalOrdinalSet : V) → x ≠ rationalOrdinalReal p := by
  have hQ := rationalOrdinalSet_eq_rationalSet (V := V)
  constructor
  · intro hx
    have h := mem_diff.mp hx
    refine ⟨h.1, fun p hp he => h.2 (mem_image.mpr ⟨p, hQ ▸ hp, ?_⟩)⟩
    exact he.trans (ordinalRationalPrincipalCut_eq hp)
  · rintro ⟨hx, h⟩
    refine mem_diff.mpr ⟨hx, ?_⟩
    intro he
    obtain ⟨p, hp, hpX⟩ := mem_image.mp he
    have hp' : p ∈ˢ (rationalOrdinalSet : V) := hQ.symm ▸ hp
    exact h p hp' (hpX.trans (ordinalRationalPrincipalCut_eq hp').symm)

/-- **Source:** Jech, Chapter 4, reciprocal step of continued fractions, p.42.
**Statement:** The ordinal cut reciprocal of an irrational is irrational.
**Proof:** Inverting a principal ordinal rational cut gives another principal ordinal rational cut.
**Formalization:** The rational witness for a hypothetical equality is an internal fraction. -/
theorem irrational_ordinal_inverse {x : V} (hx : x ∈ˢ (irrationalSet : V)) :
    realOrdinalInv x ∈ˢ (irrationalSet : V) := by
  have h := mem_irrationalSet_iff_ordinal.mp hx
  have hQ := rationalOrdinalSet_eq_rationalSet (V := V)
  rw [realOrdinalInv_eq]
  refine mem_irrationalSet_iff_ordinal.mpr ⟨realInv_mem_realSet h.1, ?_⟩
  intro q hq he
  have hq' : q ∈ˢ (rationalSet : V) := hQ ▸ hq
  have he' := congrArg (realInv (V := V)) he
  rw [realInv_inv_cut h.1, show rationalOrdinalReal q = rationalReal q from ordinalRationalPrincipalCut_eq hq,
    (rationalReal_mul_inv hq' hq').2, ← rationalOrdinalInv_eq hq'] at he'
  exact h.2 _ (rationalOrdinalInv_mem hq)
    (he'.trans (ordinalRationalPrincipalCut_eq (rationalOrdinalInv_mem hq)).symm)

/-- **Source:** Jech, Chapter 4, reciprocal step of continued fractions, p.42.
**Statement:** The reciprocal of an irrational real is irrational.
**Proof:** The established real reciprocal agrees with the ordinal rational cut operation.
**Formalization:** Both operations act on the same actual real sets. -/
theorem irrational_inverse {x : V} (hx : x ∈ˢ (irrationalSet : V)) :
    realInv x ∈ˢ (irrationalSet : V) := by
  rw [← realOrdinalInv_eq]
  exact irrational_ordinal_inverse hx

/-- **Source:** Jech, Chapter 4, irrational remainders in continued fractions, p.42.
**Statement:** Subtracting the principal cut of an ordinal rational preserves irrationality.
**Proof:** If the difference were rational, adding back the subtracted rational would make the original real rational.
**Formalization:** Closure of ordinal rational addition supplies the resulting internal fraction. -/
theorem irrational_sub_ordinal {x q : V} (hx : x ∈ˢ (irrationalSet : V))
    (hq : q ∈ˢ (rationalOrdinalSet : V)) : realSub x (rationalOrdinalReal q) ∈ˢ (irrationalSet : V) := by
  have h := mem_irrationalSet_iff_ordinal.mp hx
  have hQ := rationalOrdinalSet_eq_rationalSet (V := V)
  have hq' : q ∈ˢ (rationalSet : V) := hQ ▸ hq
  rw [show rationalOrdinalReal q = rationalReal q from ordinalRationalPrincipalCut_eq hq]
  refine mem_irrationalSet_iff_ordinal.mpr
    ⟨realSub_mem_realSet h.1 (rationalReal_mem hq'), ?_⟩
  intro p hp he
  have hp' : p ∈ˢ (rationalSet : V) := hQ ▸ hp
  have he' := congrArg (fun z => realAdd z (rationalReal q)) he
  rw [realSub_add_cancel h.1 (rationalReal_mem hq'),
    show rationalOrdinalReal p = rationalReal p from ordinalRationalPrincipalCut_eq hp,
    (rationalReal_add_neg hp' hq').1, ← rationalOrdinalAdd_eq hp' hq'] at he'
  exact h.2 _ (rationalOrdinalAdd_mem hp hq)
    (he'.trans (ordinalRationalPrincipalCut_eq (rationalOrdinalAdd_mem hp hq)).symm)

/-- **Source:** Jech, Chapter 4, numerical rational subtraction in the continued-fraction inverse, p.42.
**Statement:** Subtracting a numerical rational from an irrational preserves irrationality.
**Proof:** Its rational code gives the same principal cut in the ordinal rational carrier.
**Formalization:** Reduces this compatibility statement to the internal rational witness theorem. -/
theorem irrational_sub_rat {x : V} (hx : x ∈ˢ (irrationalSet : V)) (q : Rat) :
    realSub x (realOfRat q) ∈ˢ (irrationalSet : V) := by
  have hq : rationalCode q ∈ˢ (rationalOrdinalSet : V) :=
    (rationalOrdinalSet_eq_rationalSet (V := V)).symm ▸ rationalCode_mem q
  have h := irrational_sub_ordinal hx hq
  rwa [show rationalOrdinalReal (rationalCode q : V) = realOfRat q from ordinalRationalPrincipalCut_eq hq] at h

private theorem cf_realOrdinalNat_one : realOrdinalNat (vsucc (empty : V)) = realOne := by
  rw [realOrdinalNat_succ empty_mem_omega, realOrdinalNat_zero, realZero_add real_zero_one_mem.2]

private theorem cf_realOrdinalNat_above {x : V} (hx : x ∈ˢ (realSet : V)) :
    ∃ n, n ∈ˢ (omega : V) ∧ RealLT x (realOrdinalNat n) := by
  have hx' : x ∈ˢ (realOrdinalSet : V) := (realOrdinalSet_eq_realSet (V := V)).symm ▸ hx
  have hX : IsDedekindCut RationalOrdinalLT (rationalOrdinalSet : V) x :=
    mem_dedekindCuts.mp hx'
  obtain ⟨b, hb, hbX⟩ := hX.excluded
  obtain ⟨n, hn, hbn⟩ := rationalOrdinal_archimedean hb
  refine ⟨n, hn, ?_, ?_⟩
  · intro q hq
    have hqb := hX.lt_excluded rationalOrdinalLT_linearOrder hq hb hbX
    exact mem_principalCut.mpr ⟨hX.subset _ hq, rationalOrdinalLT_linearOrder.trans
      (hX.subset _ hq) hb (rationalOrdinalNat_mem hn) hqb hbn⟩
  · intro he
    exact hbX (he.symm ▸ mem_principalCut.mpr ⟨hb, hbn⟩)

private theorem cf_realOrdinalNat_rational (n : V) (hn : n ∈ˢ (omega : V)) :
    (realOrdinalNat n : V) ∈ˢ rationalRealImage := by
  have hp := rationalOrdinalNat_mem hn
  exact mem_image.mpr ⟨rationalOrdinalNat n, (rationalOrdinalSet_eq_rationalSet (V := V)) ▸ hp,
    ordinalRationalPrincipalCut_eq hp⟩

/-- **Source:** Jech, Chapter 4, integer part in the continued-fraction inverse, p.42.
**Statement:** The reciprocal of a unit-interval irrational lies strictly between two successive positive natural cuts.
**Proof:** Find an internal natural upper bound and induct down to the first such bound. Irrationality excludes equality with any natural cut, and the reciprocal is greater than one.
**Formalization:** Both bracket endpoints are ordinal rational principal cuts at internal successors. -/
theorem continuedFraction_digit_exists_ordinal {x : V}
    (hx : x ∈ˢ (irrationalUnitInterval : V)) :
    ∃ b, b ∈ˢ (omega : V) ∧ RealLT (realOrdinalNat (vsucc b)) (realOrdinalInv x) ∧
      RealLT (realOrdinalInv x) (realOrdinalNat (vsucc (vsucc b))) := by
  have h := mem_irrationalUnitInterval_iff.mp hx
  have hxR := (mem_diff.mp h.1).1
  let y := realOrdinalInv x
  have hyI : y ∈ˢ irrationalSet := irrational_ordinal_inverse h.1
  have hy := (mem_diff.mp hyI).1
  have hy₁ : RealLT realOne y := by
    rw [show y = realInv x from realOrdinalInv_eq x]
    let X : RealFieldPoint V := ⟨x, hxR⟩
    have hX0 : (0 : RealFieldPoint V) < X := h.2.1
    have hX1 : X < (1 : RealFieldPoint V) := by
      change RealLT x (1 : RealFieldPoint V).val
      rw [OrderedFieldPoint.val_one]
      exact h.2.2
    have he : (1 : RealFieldPoint V) < X⁻¹ := by
      have hh := Lean.Grind.Field.IsOrdered.lt_mul_inv_iff_mul_lt (1 : RealFieldPoint V) 1 hX0
      simpa only [Lean.Grind.Semiring.one_mul] using
        hh.mpr (by simpa only [Lean.Grind.Semiring.one_mul] using hX1)
    change RealLT (1 : RealFieldPoint V).val (realInv x) at he
    rwa [OrderedFieldPoint.val_one] at he
  obtain ⟨n, hn, hny⟩ := cf_realOrdinalNat_above hy
  refine natural_induction (fun n => RealLT y (realOrdinalNat n) →
    ∃ b, b ∈ˢ (omega : V) ∧ RealLT (realOrdinalNat (vsucc b)) y ∧
      RealLT y (realOrdinalNat (vsucc (vsucc b)))) ?_ ?_ hn hny
  · intro hy0
    rw [realOrdinalNat_zero] at hy0
    exact (((real_orderedField (V := V)).zero_lt_one.trans (hy₁.trans hy0)).2 rfl).elim
  · intro i hi ih hyi
    rcases (real_orderedField (V := V)).trichotomy hy (realOrdinalNat_mem hi) with hlt | he | hgt
    · exact ih hlt
    · exact ((mem_diff.mp hyI).2 (he.symm ▸ cf_realOrdinalNat_rational i hi)).elim
    · have hi0 : i ≠ empty := by
        intro he
        rw [he, cf_realOrdinalNat_one] at hyi
        exact (hy₁.trans hyi).2 rfl
      obtain ⟨b, hb, rfl⟩ := natural_is_successor hi hi0
      exact ⟨b, hb, hgt, hyi⟩

private theorem cf_ordinalReal_succ_numerical {b : V} (hb : b ∈ˢ (omega : V)) :
    realOrdinalNat (vsucc b) = realOfRat ((naturalValue b + 1 : Nat) : Rat) := by
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hb
  change realOrdinalNat (vnat (k + 1) : V) = realOfRat ((naturalValue (vnat k : V) + 1 : Nat) : Rat)
  rw [realOrdinalNat_eq (vnat_mem_omega (k + 1)), realNat_vnat, naturalValue_vnat]

private theorem cf_ordinalReal_succ_succ_numerical {b : V} (hb : b ∈ˢ (omega : V)) :
    realOrdinalNat (vsucc (vsucc b)) = realOfRat ((naturalValue b + 2 : Nat) : Rat) := by
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hb
  change realOrdinalNat (vnat (k + 2) : V) = realOfRat ((naturalValue (vnat k : V) + 2 : Nat) : Rat)
  rw [realOrdinalNat_eq (vnat_mem_omega (k + 2)), realNat_vnat, naturalValue_vnat]

/-- **Source:** Jech, Chapter 4, numerical integer part in the continued-fraction inverse, p.42.
**Statement:** The reciprocal lies strictly between the numerical real embeddings of b+1 and b+2.
**Proof:** Compare the actual ordinal bracket to the numerical real embeddings.
**Formalization:** The typed index appears in this representation statement. -/
theorem continuedFraction_digit_exists {x : V}
    (hx : x ∈ˢ (irrationalUnitInterval : V)) :
    ∃ b : Nat, RealLT (realOfRat ((b + 1 : Nat) : Rat)) (realInv x) ∧
      RealLT (realInv x) (realOfRat ((b + 2 : Nat) : Rat)) := by
  obtain ⟨b, hb, hlo, hhi⟩ := continuedFraction_digit_exists_ordinal hx
  rw [cf_ordinalReal_succ_numerical hb, realOrdinalInv_eq] at hlo
  rw [cf_ordinalReal_succ_succ_numerical hb, realOrdinalInv_eq] at hhi
  exact ⟨naturalValue b, hlo, hhi⟩

/-- **Source:** Jech, Chapter 4, canonical inverse continued-fraction digit, p.42.
**Definition:** Select the least internal natural b whose consecutive successor cuts bracket the reciprocal.
**Rationale:** The stored Baire digit is one less than the positive continued-fraction digit.
**Formalization:** Selection and comparisons take place on internal ordinal and real sets. -/
noncomputable def continuedFractionDigit (x : V) : V :=
  ordinalLeast omega (fun b => RealLT (realOrdinalNat (vsucc b)) (realOrdinalInv x) ∧
    RealLT (realOrdinalInv x) (realOrdinalNat (vsucc (vsucc b))))

/-- **Source:** Jech, Chapter 4, successful inverse digit selection, p.42.
**Statement:** For a unit-interval irrational, the chosen digit is natural and its two successor cuts strictly surround the reciprocal.
**Proof:** Apply ordinal leastness to the inhabited internal bracket predicate.
**Formalization:** The value and the bounds are internal sets. -/
theorem continuedFractionDigit_spec_ordinal {x : V}
    (hx : x ∈ˢ (irrationalUnitInterval : V)) :
    continuedFractionDigit x ∈ˢ (omega : V) ∧
      RealLT (realOrdinalNat (vsucc (continuedFractionDigit x))) (realOrdinalInv x) ∧
      RealLT (realOrdinalInv x) (realOrdinalNat (vsucc (vsucc (continuedFractionDigit x)))) := by
  have h := ordinalLeast_spec ordinal_omega _ (continuedFraction_digit_exists_ordinal hx)
  exact ⟨h.1, h.2.1⟩

/-- **Source:** Jech, Chapter 4, numerical comparison for the inverse digit, p.42.
**Statement:** The selected digit satisfies the numerical reciprocal bounds at its successor numerals.
**Proof:** Transfer the ordinal bracket to the numerical principal cuts.
**Formalization:** The comparison preserves the selected internal digit. -/
theorem continuedFractionDigit_spec {x : V}
    (hx : x ∈ˢ (irrationalUnitInterval : V)) :
    continuedFractionDigit x ∈ˢ (omega : V) ∧
      RealLT (realOfRat ((naturalValue (continuedFractionDigit x) + 1 : Nat) : Rat)) (realInv x) ∧
      RealLT (realInv x) (realOfRat ((naturalValue (continuedFractionDigit x) + 2 : Nat) : Rat)) := by
  obtain ⟨h, hlo, hhi⟩ := continuedFractionDigit_spec_ordinal hx
  rw [cf_ordinalReal_succ_numerical h, realOrdinalInv_eq] at hlo
  rw [cf_ordinalReal_succ_succ_numerical h, realOrdinalInv_eq] at hhi
  exact ⟨h, hlo, hhi⟩

/-- **Source:** Jech, Chapter 4, Gauss remainder in continued fractions, p.42.
**Definition:** Subtract the real cut of the selected positive ordinal digit from the ordinal cut reciprocal.
**Rationale:** The result is the tail to which the same inverse step applies.
**Formalization:** Addition, negation, and inversion use the ordinal rational cut operations. -/
noncomputable def continuedFractionRemainder (x : V) : V :=
  realOrdinalAdd (realOrdinalInv x) (realOrdinalNeg (realOrdinalNat (vsucc (continuedFractionDigit x))))

private theorem continuedFractionRemainder_eq_sub (x : V) :
    continuedFractionRemainder x = realSub (realInv x) (realOrdinalNat (vsucc (continuedFractionDigit x))) := by
  rw [continuedFractionRemainder, realOrdinalAdd_eq, realOrdinalInv_eq, realOrdinalNeg_eq]
  rfl

/-- **Source:** Jech, Chapter 4, persistence of the continued-fraction inverse, p.42.
**Statement:** The remainder of a unit-interval irrational is again a unit-interval irrational.
**Proof:** Subtract the lower natural cut in the reciprocal bracket. Its difference is positive and below one, and subtracting a rational cut preserves irrationality.
**Formalization:** The invariant applies at every stage of the internal omega iteration. -/
theorem continuedFractionRemainder_mem {x : V}
    (hx : x ∈ˢ (irrationalUnitInterval : V)) :
    continuedFractionRemainder x ∈ˢ (irrationalUnitInterval : V) := by
  have h := mem_irrationalUnitInterval_iff.mp hx
  have hxR := (mem_diff.mp h.1).1
  obtain ⟨hd, hlo, hhi⟩ := continuedFractionDigit_spec_ordinal hx
  have hd' := vsucc_mem_omega hd
  let u := realOrdinalNat (vsucc (continuedFractionDigit x))
  have hu : u ∈ˢ (realSet : V) := realOrdinalNat_mem hd'
  have hinv := realInv_mem_realSet hxR
  have hirr := irrational_sub_ordinal (irrational_inverse h.1) (rationalOrdinalNat_mem hd')
  rw [continuedFractionRemainder_eq_sub]
  refine mem_irrationalUnitInterval_iff.mpr ⟨hirr, ?_, ?_⟩
  · rw [realOrdinalInv_eq] at hlo
    exact (realSub_pos_iff hinv hu).mpr hlo
  · apply (realSub_lt_iff_add hinv hu real_zero_one_mem.2).mpr
    rw [realOrdinalInv_eq, realOrdinalNat_succ hd', realAdd_comm] at hhi
    exact hhi

/-- **Source:** Jech, Chapter 4, reconstruction from the first digit and remainder, p.42.
**Statement:** Inverting the positive ordinal digit plus its remainder recovers the original irrational.
**Proof:** The sum cancels the defining subtraction, then reciprocal involution recovers the real.
**Formalization:** Both operations in the reconstruction are ordinal rational cut operations. -/
theorem continuedFractionRemainder_reconstruct_ordinal {x : V}
    (hx : x ∈ˢ (irrationalUnitInterval : V)) :
    realOrdinalInv (realOrdinalAdd (realOrdinalNat (vsucc (continuedFractionDigit x)))
      (continuedFractionRemainder x)) = x := by
  have hxR := (mem_diff.mp (mem_irrationalUnitInterval_iff.mp hx).1).1
  have h := (continuedFractionDigit_spec_ordinal hx).1
  rw [realOrdinalInv_eq, realOrdinalAdd_eq, continuedFractionRemainder_eq_sub, realAdd_comm,
    realSub_add_cancel (realInv_mem_realSet hxR) (realOrdinalNat_mem (vsucc_mem_omega h)),
    realInv_inv_cut hxR]

/-- **Source:** Jech, Chapter 4, numerical reconstruction from the first digit and remainder, p.42.
**Statement:** The reciprocal of the numerical positive digit plus its remainder recovers the original irrational.
**Proof:** Compare the numeral and the arithmetic operations to their ordinal cut forms.
**Formalization:** The remainder is the same actual cut in both formulas. -/
theorem continuedFractionRemainder_reconstruct {x : V}
    (hx : x ∈ˢ (irrationalUnitInterval : V)) :
    realInv (realAdd
      (realOfRat ((naturalValue (continuedFractionDigit x) + 1 : Nat) : Rat))
      (continuedFractionRemainder x)) = x := by
  have h := continuedFractionRemainder_reconstruct_ordinal hx
  rwa [realOrdinalInv_eq, realOrdinalAdd_eq, cf_ordinalReal_succ_numerical (continuedFractionDigit_spec_ordinal hx).1] at h

/-!
## Iterating the inverse and verifying reconstruction

The remainder operation is now a fixed rule on the irrational unit
interval. Iterating it on omega gives all successive tails; reading
the selected digit from each tail gives an actual Baire point.
At every finite stage, the original real equals the corresponding
fractional-linear prefix expression evaluated at the current tail.
Since that tail belongs to $(0,1)$, the original real belongs to
every interval of its recovered expansion. Uniqueness of the nested
limit then proves reconstruction by the forward continued-fraction map.

<details class="proof" markdown="1">
<summary>Finite reconstruction along the inverse iteration</summary>

At stage zero the prefix matrix is the identity and the remainder
is the original point. At a successor stage, the one-step identity
expresses the old remainder as the reciprocal of the next positive
digit plus the new remainder. Substitution is exactly the checked
continuant matrix update. Induction gives the finite reconstruction
identity at every stage. The determinant orientation places each
value strictly between the corresponding rational endpoints. The
unique common-point theorem identifies the resulting infinite
continued fraction with the original real.

</details>
-/

/-- **Source:** Jech, Chapter 4, real tails in finite continued fractions, p.42.
**Definition:** Apply a natural continuant matrix to a real tail in
the faithful typed view of the actual real carrier.
**Rationale:** The inverse reconstruction has irrational, rather than rational, remaining tails.
**Formalization:** All operations project to the already proved real cut field operations. -/
noncomputable def continuedFractionFieldAction (M : ContinuedFractionMatrix)
    (t : RealFieldPoint V) : RealFieldPoint V :=
  ((M.p : RealFieldPoint V) * t + M.q) / ((M.r : RealFieldPoint V) * t + M.s)

/-- **Source:** Jech, Chapter 4, agreement of rational and real continued-fraction arithmetic, p.42.
**Statement:** Applying the real tail map to a rational tail equals
the embedded rational tail-map value.
**Proof:** The canonical rational copy preserves addition, multiplication, reciprocal, and numerals.
**Formalization:** This exact bridge identifies the real map's endpoints with the earlier rational intervals. -/
theorem continuedFractionFieldAction_rational (M : ContinuedFractionMatrix) (q : Rat) :
    continuedFractionFieldAction (V := V) M (OrderedFieldPoint.rational real_orderedField q) =
      OrderedFieldPoint.rational real_orderedField (continuedFractionAction M q) := by
  apply OrderedFieldPoint.ext
  change realMul
    (realAdd (realMul (M.p : RealFieldPoint V).val
      (OrderedFieldPoint.rational real_orderedField q).val) (M.q : RealFieldPoint V).val)
    (realInv (realAdd (realMul (M.r : RealFieldPoint V).val
      (OrderedFieldPoint.rational real_orderedField q).val) (M.s : RealFieldPoint V).val)) =
    (OrderedFieldPoint.rational real_orderedField (continuedFractionAction M q)).val
  simp only [realFieldPoint_nat, realFieldPoint_rational, realMul_realOfRat,
    realAdd_realOfRat, realInv_realOfRat]
  rfl

private theorem field_action_den_pos {M : ContinuedFractionMatrix} (hM : 0 < M.s)
    {t : RealFieldPoint V} (ht : 0 ≤ t) : 0 < (M.r : RealFieldPoint V) * t + M.s := by
  have hr : (0 : RealFieldPoint V) ≤ M.r := Lean.Grind.OrderedRing.natCast_nonneg
  have hs : (0 : RealFieldPoint V) < M.s := Lean.Grind.OrderedRing.pos_natCast_of_pos M.s hM
  have hm := Lean.Grind.OrderedRing.mul_nonneg hr ht
  grind

private theorem field_div_compare {a b c d : RealFieldPoint V} (hb : 0 < b) (hd : 0 < d) :
    a / b < c / d ↔ a * d < c * b := by
  rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv,
    Lean.Grind.Field.IsOrdered.mul_inv_lt_iff_lt_mul _ _ hb]
  have he : c * d⁻¹ * b = (c * b) * d⁻¹ := by grind
  rw [he, Lean.Grind.Field.IsOrdered.lt_mul_inv_iff_mul_lt _ _ hd]

private theorem field_mul_cancel_right {a b c : RealFieldPoint V} (hc : c ≠ 0)
    (h : a * c = b * c) : a = b := by
  have h' := congrArg (fun x : RealFieldPoint V => x * c⁻¹) h
  simpa only [Lean.Grind.Semiring.mul_assoc, Lean.Grind.Field.mul_inv_cancel hc,
    Lean.Grind.Semiring.mul_one] using h'

/-- **Source:** Jech, Chapter 4, finite reconstruction of continued fractions, p.42.
**Statement:** The continuant update substitutes the reciprocal digit
tail for every nonnegative real tail.
**Proof:** Clear the positive real denominators and expand the same coefficient update.
**Formalization:** The algebra takes place in the proved faithful carrier view, with no external real type. -/
theorem continuedFractionFieldAction_step {M : ContinuedFractionMatrix} (hM : 0 < M.s)
    (b : Nat) {t : RealFieldPoint V} (ht : 0 ≤ t) :
    continuedFractionFieldAction (continuedFractionStep M b) t =
      continuedFractionFieldAction M (1 / ((b : RealFieldPoint V) + 1 + t)) := by
  let d : RealFieldPoint V := (b : RealFieldPoint V) + 1 + t
  have hb : (0 : RealFieldPoint V) ≤ b := Lean.Grind.OrderedRing.natCast_nonneg
  have hd : 0 < d := by dsimp [d]; grind
  have hdinv : 0 ≤ 1 / d := by
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Semiring.one_mul]
    exact Std.le_of_lt (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr hd)
  have hden := field_action_den_pos hM hdinv
  have hstep : 0 < (continuedFractionStep M b).s := by
    simp only [continuedFractionStep]
    omega
  have hden' := field_action_den_pos hstep ht
  have hid : 1 / d * d = 1 := Lean.Grind.Field.div_mul_cancel (Lean.Grind.Preorder.ne_of_gt hd)
  have hc : (M.r : RealFieldPoint V) + M.s * d =
      ((continuedFractionStep M b).r : RealFieldPoint V) * t + (continuedFractionStep M b).s := by
    simp only [continuedFractionStep, Lean.Grind.Semiring.natCast_add,
      Lean.Grind.Semiring.natCast_mul]
    dsimp [d]
    grind
  have hmul : ((M.r : RealFieldPoint V) * (1 / d) + M.s) * d =
      ((continuedFractionStep M b).r : RealFieldPoint V) * t + (continuedFractionStep M b).s := by
    rw [← hc]
    grind
  have hv := Lean.Grind.Field.div_mul_cancel
    (x := (M.p : RealFieldPoint V) * (1 / d) + M.q) (Lean.Grind.Preorder.ne_of_gt hden)
  have hv' := Lean.Grind.Field.div_mul_cancel
    (x := ((continuedFractionStep M b).p : RealFieldPoint V) * t + (continuedFractionStep M b).q)
    (Lean.Grind.Preorder.ne_of_gt hden')
  apply field_mul_cancel_right (Lean.Grind.Preorder.ne_of_gt hden')
  rw [continuedFractionFieldAction, hv']
  change _ = ((M.p : RealFieldPoint V) * (1 / d) + M.q) /
    ((M.r : RealFieldPoint V) * (1 / d) + M.s) * _
  rw [← hmul, ← Lean.Grind.Semiring.mul_assoc, hv]
  simp only [continuedFractionStep, Lean.Grind.Semiring.natCast_add,
    Lean.Grind.Semiring.natCast_mul]
  dsimp [d] at hid ⊢
  grind

private theorem field_action_increasing {M : ContinuedFractionMatrix}
    (hM : 0 < M.s) (hdet : M.q * M.r + 1 = M.p * M.s)
    {x y : RealFieldPoint V} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    continuedFractionFieldAction M x < continuedFractionFieldAction M y ↔ x < y := by
  have hd := congrArg (fun n : Nat => (n : RealFieldPoint V)) hdet
  simp only [Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_mul,
    Lean.Grind.Semiring.natCast_one] at hd
  have hmul := congrArg (fun z : RealFieldPoint V => z * (y - x)) hd
  have he : ((M.p : RealFieldPoint V) * x + M.q) * ((M.r : RealFieldPoint V) * y + M.s) +
      (y - x) = ((M.p : RealFieldPoint V) * y + M.q) * ((M.r : RealFieldPoint V) * x + M.s) := by grind
  rw [continuedFractionFieldAction, continuedFractionFieldAction,
    field_div_compare (field_action_den_pos hM hx) (field_action_den_pos hM hy)]
  grind

private theorem field_action_decreasing {M : ContinuedFractionMatrix}
    (hM : 0 < M.s) (hdet : M.p * M.s + 1 = M.q * M.r)
    {x y : RealFieldPoint V} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    continuedFractionFieldAction M x < continuedFractionFieldAction M y ↔ y < x := by
  have hd := congrArg (fun n : Nat => (n : RealFieldPoint V)) hdet
  simp only [Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_mul,
    Lean.Grind.Semiring.natCast_one] at hd
  have hmul := congrArg (fun z : RealFieldPoint V => z * (y - x)) hd
  have he : ((M.p : RealFieldPoint V) * y + M.q) * ((M.r : RealFieldPoint V) * x + M.s) +
      (y - x) = ((M.p : RealFieldPoint V) * x + M.q) * ((M.r : RealFieldPoint V) * y + M.s) := by grind
  rw [continuedFractionFieldAction, continuedFractionFieldAction,
    field_div_compare (field_action_den_pos hM hx) (field_action_den_pos hM hy)]
  grind

private theorem field_action_endpoint (M : ContinuedFractionMatrix) :
    (continuedFractionFieldAction M (0 : RealFieldPoint V)).val = realOfRat (continuedFractionAction M 0) ∧
      (continuedFractionFieldAction M (1 : RealFieldPoint V)).val = realOfRat (continuedFractionAction M 1) := by
  constructor
  · rw [← (OrderedFieldPoint.rational_zero_one (real_orderedField (V := V))).1,
      continuedFractionFieldAction_rational, realFieldPoint_rational]
  · rw [← (OrderedFieldPoint.rational_zero_one (real_orderedField (V := V))).2,
      continuedFractionFieldAction_rational, realFieldPoint_rational]

/-- **Source:** Jech, Chapter 4, irrational tails within prefix intervals, p.42.
**Statement:** A real tail strictly between zero and one gives a value
strictly between the rational endpoints of any finite prefix.
**Proof:** Determinant orientation orders its value between the zero-tail and one-tail values;
the rational bridge identifies those endpoints exactly.
**Formalization:** The conclusion is stated in the actual real-cut order. -/
theorem continuedFractionFieldAction_between (b : Nat → Nat) (n : Nat)
    {t : RealFieldPoint V} (h0 : 0 < t) (h1 : t < 1) :
    RealLT (realOfRat (continuedFractionLeft (continuedFractionMatrix b n)))
      (continuedFractionFieldAction (continuedFractionMatrix b n) t).val ∧
    RealLT (continuedFractionFieldAction (continuedFractionMatrix b n) t).val
      (realOfRat (continuedFractionRight (continuedFractionMatrix b n))) := by
  let M := continuedFractionMatrix b n
  have hp : 0 < M.s := continuedFractionMatrix_den_pos b n
  have he := field_action_endpoint (V := V) M
  rcases continuedFractionMatrix_determinant b n with hd | hd
  · have hl := (field_action_decreasing hp hd (x := 1) (by grind) (Std.le_of_lt h0)).mpr h1
    have hu := (field_action_decreasing hp hd (Std.le_of_lt h0) (y := 0) (by grind)).mpr h0
    have ho := (continuedFractionAction_decreasing hp hd (x := 1) (y := 0)
      (by decide) (by decide)).mpr (by decide)
    have hL : continuedFractionLeft M = continuedFractionAction M 1 := by
      unfold continuedFractionLeft
      grind
    have hR : continuedFractionRight M = continuedFractionAction M 0 := by
      unfold continuedFractionRight
      grind
    change RealLT (continuedFractionFieldAction M 1).val (continuedFractionFieldAction M t).val at hl
    change RealLT (continuedFractionFieldAction M t).val (continuedFractionFieldAction M 0).val at hu
    change RealLT (realOfRat (continuedFractionLeft M)) _ ∧
      RealLT _ (realOfRat (continuedFractionRight M))
    rw [he.2] at hl
    rw [he.1] at hu
    rw [hL, hR]
    exact ⟨hl, hu⟩
  · have hl := (field_action_increasing hp hd (x := 0) (by grind) (Std.le_of_lt h0)).mpr h0
    have hu := (field_action_increasing hp hd (Std.le_of_lt h0) (y := 1) (by grind)).mpr h1
    have ho := (continuedFractionAction_increasing hp hd (x := 0) (y := 1)
      (by decide) (by decide)).mpr (by decide)
    have hL : continuedFractionLeft M = continuedFractionAction M 0 := by
      unfold continuedFractionLeft
      grind
    have hR : continuedFractionRight M = continuedFractionAction M 1 := by
      unfold continuedFractionRight
      grind
    change RealLT (continuedFractionFieldAction M 0).val (continuedFractionFieldAction M t).val at hl
    change RealLT (continuedFractionFieldAction M t).val (continuedFractionFieldAction M 1).val at hu
    change RealLT (realOfRat (continuedFractionLeft M)) _ ∧
      RealLT _ (realOfRat (continuedFractionRight M))
    rw [he.1] at hl
    rw [he.2] at hu
    rw [hL, hR]
    exact ⟨hl, hu⟩

/-- **Source:** Jech, Chapter 4, successive continued-fraction remainders, p.42.
**Definition:** Iterate the canonical remainder rule over omega from the original point.
**Rationale:** Each stage supplies one digit and the next residual tail.
**Formalization:** The entire remainder sequence is an actual internal recursion graph. -/
noncomputable def continuedFractionRemainders (x : V) : V :=
  omegaIteration continuedFractionRemainder x

/-- **Source:** Jech, Chapter 4, invariant of the continued-fraction inverse, p.42.
**Statement:** All natural stages of the remainder sequence stay in the irrational unit interval.
**Proof:** Natural induction uses closure of the one-step remainder operation.
**Formalization:** Proves the intended domain condition for every subsequent digit selection. -/
theorem continuedFractionRemainders_mem {x n : V}
    (hx : x ∈ˢ (irrationalUnitInterval : V)) (hn : n ∈ˢ (omega : V)) :
    value (continuedFractionRemainders x) n ∈ˢ (irrationalUnitInterval : V) := by
  apply natural_induction (fun n => value (continuedFractionRemainders x) n ∈ˢ irrationalUnitInterval) _ _ hn
  · rw [continuedFractionRemainders, omegaIteration_zero]
    exact hx
  · intro n hn ih
    rw [continuedFractionRemainders, omegaIteration_succ _ _ hn]
    exact continuedFractionRemainder_mem ih

/-- **Source:** Jech, Chapter 4, recovered continued-fraction digit stream, p.42.
**Definition:** Assign to each natural stage the canonical digit of its current remainder.
**Rationale:** These natural entries encode the positive continued-fraction digits by adding one.
**Formalization:** Replacement forms an actual omega-domain graph. -/
noncomputable def continuedFractionExpansion (x : V) : V :=
  graph omega (fun n => continuedFractionDigit (value (continuedFractionRemainders x) n))

/-- **Source:** Jech, Chapter 4, Baire-valued inverse expansion, p.42.
**Statement:** The recovered expansion of a unit-interval irrational is a Baire point.
**Proof:** Every remainder remains in the domain of the successful natural digit selector.
**Formalization:** Proves exact membership in the internal omega-to-omega function set. -/
theorem continuedFractionExpansion_mem {x : V}
    (hx : x ∈ˢ (irrationalUnitInterval : V)) :
    continuedFractionExpansion x ∈ˢ (baireSpace : V) := by
  apply mem_baireSpace.mpr
  apply graph_isFunctionFrom
  intro n hn
  exact (continuedFractionDigit_spec_ordinal (continuedFractionRemainders_mem hx hn)).1

/-- **Source:** Jech, Chapter 4, recovered continued-fraction coordinates, p.42.
**Statement:** Evaluating the expansion at a natural index gives the
selected digit of the remainder at that stage.
**Proof:** Evaluate the defining graph on its omega domain.
**Formalization:** The coordinate is an actual natural ordinal. -/
theorem continuedFractionExpansion_value (x : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    value (continuedFractionExpansion x) n =
      continuedFractionDigit (value (continuedFractionRemainders x) n) :=
  value_graph_on _ _ hn

/-- **Source:** Jech, Chapter 4, converse continued-fraction representation, p.42.
**Statement:** The continued fraction of the recovered digit stream
equals the original irrational point in the unit interval.
**Proof:** Finite reconstruction expresses the original point as
the prefix tail map at its current remainder, placing it in every
prefix interval; uniqueness of the common real limit gives equality.
**Formalization:** Both the expansion graph and real value are the
specific canonical constructions already defined. -/
theorem continuedFractionExpansion_reconstruct {x : V}
    (hx : x ∈ˢ (irrationalUnitInterval : V)) :
    continuedFractionReal (continuedFractionExpansion x) = x := by
  let F := continuedFractionExpansion x
  let B := continuedFractionOrdinalDigit F
  let T := value (continuedFractionRemainders x)
  have hxR := (mem_diff.mp (mem_irrationalUnitInterval_iff.mp hx).1).1
  have hQ := realOrdinalSet_eq_realSet (V := V)
  have hB (n : V) (_ : n ∈ˢ (omega : V)) : B n ∈ˢ (omega : V) :=
    continuedFractionOrdinalDigit_mem F n
  have hT (n : V) (hn : n ∈ˢ (omega : V)) :
      T n ∈ˢ (realOrdinalSet : V) ∧ CutLT realOrdinalZero (T n) ∧ CutLT (T n) realOrdinalOne := by
    have h := mem_irrationalUnitInterval_iff.mp (continuedFractionRemainders_mem hx hn)
    rw [realOrdinalZero_eq, realOrdinalOne_eq]
    exact ⟨hQ.symm ▸ (mem_diff.mp h.1).1, h.2⟩
  have hstep (n : V) (hn : n ∈ˢ (omega : V)) :
      realOrdinalInv (realOrdinalAdd (realOrdinalNat (vsucc (B n))) (T (vsucc n))) = T n := by
    classical
    have hR := continuedFractionRemainders_mem hx hn
    have hd := (continuedFractionDigit_spec_ordinal hR).1
    have hBn : B n = continuedFractionDigit (T n) := by
      unfold B continuedFractionOrdinalDigit F T
      rw [continuedFractionExpansion_value x hn, ite_eq_left hd]
    have hTn : T (vsucc n) = continuedFractionRemainder (T n) :=
      omegaIteration_succ _ _ hn
    rw [hBn, hTn]
    exact continuedFractionRemainder_reconstruct_ordinal hR
  have heval (n : V) (hn : n ∈ˢ (omega : V)) :
      continuedFractionOrdinalAction (continuedFractionOrdinalMatrix B n) (T n) = x := by
    refine natural_induction (fun n => continuedFractionOrdinalAction
      (continuedFractionOrdinalMatrix B n) (T n) = x) ?_ ?_ hn
    · rw [continuedFractionOrdinalMatrix_zero, continuedFractionOrdinalAction_identity
        (hT empty empty_mem_omega).1]
      exact omegaIteration_zero _ _
    · intro k hk ih
      obtain ⟨p, q, r, s, hp, hq, hr, hs, hs0, hmatrix⟩ :=
        continuedFractionOrdinalMatrix_valid hB hk
      have htail := hT _ (vsucc_mem_omega hk)
      rw [continuedFractionOrdinalMatrix_succ B hk, hmatrix,
        continuedFractionOrdinalAction_step hp hq hr hs hs0 (hB k hk) htail.1 htail.2.1.1,
        hstep k hk, ← hmatrix]
      exact ih
  apply Eq.symm
  apply continuedFractionReal_unique_ordinal hxR
  intro n hn
  have ht := hT n hn
  have hbound := continuedFractionOrdinalAction_between hB hn ht.1 ht.2.1 ht.2.2
  dsimp only at hbound
  rw [heval n hn] at hbound
  rw [continuedFractionOrdinalInterval, continuedFractionEndpoints, value_graph_on _ _ hn]
  exact mem_closedOrderInterval.mpr ⟨hxR, Or.inl hbound.1, Or.inl hbound.2⟩

/-- **Source:** Jech, Chapter 4, surjectivity of the continued-fraction correspondence, p.42.
**Statement:** Every irrational in the unit interval is the continued-fraction value of a Baire point.
**Proof:** Use its canonical recovered expansion and the reconstruction identity.
**Formalization:** Supplies the actual internal sequence graph, not an arbitrary sequence of chosen digits. -/
theorem continuedFraction_surjective {x : V} (hx : x ∈ˢ (irrationalUnitInterval : V)) :
    ∃ f, f ∈ˢ (baireSpace : V) ∧ continuedFractionReal f = x :=
  ⟨continuedFractionExpansion x, continuedFractionExpansion_mem hx,
    continuedFractionExpansion_reconstruct hx⟩

/-- **Source:** Jech, Chapter 4, onto continued-fraction graph, p.42.
**Statement:** The internal continued-fraction function has range
exactly the irrational unit interval.
**Proof:** The forward range theorem and recovered-expansion witnesses give both inclusions.
**Formalization:** This is exact range equality for the set-coded graph. -/
theorem continuedFractionMap_onto :
    IsFunctionOnto (continuedFractionMap : V) baireSpace irrationalUnitInterval := by
  refine ⟨continuedFractionMap_function, Subset.antisymm continuedFractionMap_function.2.2 ?_⟩
  intro x hx
  obtain ⟨f, hf, hfx⟩ := continuedFraction_surjective hx
  exact mem_ran.mpr ⟨f, kpair_mem_graph.mpr ⟨hf, hfx.symm⟩⟩

end Jech.Chapter04
