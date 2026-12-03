import Jech.Chapter04.ContinuedFractions
import Jech.Chapter04.OrderedFieldUniqueness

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

The integer bracket of $1/x$ has positive lower endpoint because
$1/x>1$. Neither bracket endpoint equals $1/x$. Subtracting the
lower endpoint gives a remainder strictly between zero and one.
Adding it back and applying the reciprocal identity recovers $x$.
The least-natural definition specifies this step canonically; no
countable choice principle is used in its iteration.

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

/-- **Source:** Jech, Chapter 4, reciprocal step of continued fractions, p.42.
**Statement:** The reciprocal of an irrational real is irrational.
**Proof:** A rational reciprocal would, upon inversion, make the original value rational.
**Formalization:** Uses the proved total reciprocal on real cuts and its exact rational preservation. -/
theorem irrational_inverse {x : V} (hx : x ∈ˢ (irrationalSet : V)) :
    realInv x ∈ˢ (irrationalSet : V) := by
  have h := mem_irrationalSet_iff.mp hx
  refine mem_irrationalSet_iff.mpr ⟨realInv_mem_realSet h.1, ?_⟩
  intro q he
  have he' := congrArg (realInv (V := V)) he
  rw [realInv_inv_cut h.1, realInv_realOfRat] at he'
  exact h.2 q⁻¹ he'

/-- **Source:** Jech, Chapter 4, irrational remainders in continued fractions, p.42.
**Statement:** Subtracting a rational real from an irrational real preserves irrationality.
**Proof:** A rational difference would make the original point rational after adding the subtrahend back.
**Formalization:** All operations are the existing internal cut operations. -/
theorem irrational_sub_rat {x : V} (hx : x ∈ˢ (irrationalSet : V)) (q : Rat) :
    realSub x (realOfRat q) ∈ˢ (irrationalSet : V) := by
  have h := mem_irrationalSet_iff.mp hx
  refine mem_irrationalSet_iff.mpr ⟨realSub_mem_realSet h.1 (realOfRat_mem q), ?_⟩
  intro r he
  have he' := congrArg (fun z => realAdd z (realOfRat q)) he
  rw [realSub_add_cancel h.1 (realOfRat_mem q), realAdd_realOfRat] at he'
  exact h.2 (r + q) he'

/-- **Source:** Jech, Chapter 4, integer part in the continued-fraction inverse, p.42.
**Statement:** The reciprocal of a unit-interval irrational lies
strictly between consecutive positive natural real numerals.
**Proof:** Apply the complete-field integer bracket; positivity makes
its lower integer positive, and irrationality excludes equality.
**Formalization:** The returned natural b represents positive digit b+1. -/
theorem continuedFraction_digit_exists {x : V}
    (hx : x ∈ˢ (irrationalUnitInterval : V)) :
    ∃ b : Nat, RealLT (realOfRat ((b + 1 : Nat) : Rat)) (realInv x) ∧
      RealLT (realInv x) (realOfRat ((b + 2 : Nat) : Rat)) := by
  have h := mem_irrationalUnitInterval_iff.mp hx
  have hxR := (mem_irrationalSet_iff.mp h.1).1
  let X : RealFieldPoint V := ⟨x, hxR⟩
  have hX0 : (0 : RealFieldPoint V) < X := h.2.1
  have hX1 : X < (1 : RealFieldPoint V) := by
    change RealLT x (1 : RealFieldPoint V).val
    rw [OrderedFieldPoint.val_one]
    exact h.2.2
  have hinv : (1 : RealFieldPoint V) < X⁻¹ := by
    have hh := Lean.Grind.Field.IsOrdered.lt_mul_inv_iff_mul_lt
      (1 : RealFieldPoint V) 1 hX0
    simpa only [Lean.Grind.Semiring.one_mul] using
      hh.mpr (by simpa only [Lean.Grind.Semiring.one_mul] using hX1)
  obtain ⟨k, hk0, hk1⟩ :=
    OrderedFieldPoint.integer_bracket real_orderedField real_complete X⁻¹
  have hkpos : (0 : RealFieldPoint V) < (k : RealFieldPoint V) := by grind
  have hkInt : (0 : Int) < k :=
    Lean.Grind.OrderedRing.lt_of_intCast_lt_intCast (R := RealFieldPoint V) 0 k
      (by simpa only [Lean.Grind.Ring.intCast_zero] using hkpos)
  have hkne : (k : RealFieldPoint V) ≠ X⁻¹ := by
    intro he
    have he' := congrArg OrderedFieldPoint.val he
    rw [realFieldPoint_int] at he'
    exact (mem_irrationalSet_iff.mp (irrational_inverse h.1)).2 (k : Rat) he'.symm
  have hklt : (k : RealFieldPoint V) < X⁻¹ := by grind
  let b := k.toNat - 1
  have hbn : ((b + 1 : Nat) : Int) = k := by dsimp [b]; omega
  have hb1 : ((b + 1 : Nat) : RealFieldPoint V) = (k : RealFieldPoint V) := by
    rw [← hbn, Lean.Grind.Ring.intCast_natCast]
  have hb2 : ((b + 2 : Nat) : RealFieldPoint V) = (k : RealFieldPoint V) + 1 := by
    change (((b + 1) + 1 : Nat) : RealFieldPoint V) = _
    rw [Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_one, hb1]
  refine ⟨b, ?_, ?_⟩
  · rw [← hb1] at hklt
    change RealLT ((b + 1 : Nat) : RealFieldPoint V).val (realInv x) at hklt
    rwa [realFieldPoint_nat] at hklt
  · rw [← hb2] at hk1
    change RealLT (realInv x) ((b + 2 : Nat) : RealFieldPoint V).val at hk1
    rwa [realFieldPoint_nat] at hk1

/-- **Source:** Jech, Chapter 4, canonical inverse continued-fraction digit, p.42.
**Definition:** Select the least natural b for which the reciprocal
lies strictly between the embedded naturals b+1 and b+2.
**Rationale:** The stored Baire digit is one less than the positive continued-fraction digit.
**Formalization:** Ordinal least selection specifies the choice on actual internal omega. -/
noncomputable def continuedFractionDigit (x : V) : V :=
  ordinalLeast omega (fun b =>
    RealLT (realOfRat ((naturalValue b + 1 : Nat) : Rat)) (realInv x) ∧
      RealLT (realInv x) (realOfRat ((naturalValue b + 2 : Nat) : Rat)))

/-- **Source:** Jech, Chapter 4, successful inverse digit selection, p.42.
**Statement:** For a unit-interval irrational, the selected digit is
natural and satisfies both strict reciprocal bounds.
**Proof:** Encode the proved natural witness and apply ordinal leastness.
**Formalization:** No arbitrary selection from a countable family is involved. -/
theorem continuedFractionDigit_spec {x : V}
    (hx : x ∈ˢ (irrationalUnitInterval : V)) :
    continuedFractionDigit x ∈ˢ (omega : V) ∧
      RealLT (realOfRat ((naturalValue (continuedFractionDigit x) + 1 : Nat) : Rat)) (realInv x) ∧
      RealLT (realInv x) (realOfRat ((naturalValue (continuedFractionDigit x) + 2 : Nat) : Rat)) := by
  obtain ⟨b, hb0, hb1⟩ := continuedFraction_digit_exists hx
  have hw : ∃ b, b ∈ˢ (omega : V) ∧
      RealLT (realOfRat ((naturalValue b + 1 : Nat) : Rat)) (realInv x) ∧
        RealLT (realInv x) (realOfRat ((naturalValue b + 2 : Nat) : Rat)) := by
    refine ⟨vnat b, vnat_mem_omega b, ?_⟩
    rw [naturalValue_vnat]
    exact ⟨hb0, hb1⟩
  have hh := ordinalLeast_spec ordinal_omega _ hw
  exact ⟨hh.1, hh.2.1⟩

/-- **Source:** Jech, Chapter 4, Gauss remainder in continued fractions, p.42.
**Definition:** Subtract the selected positive integer digit from the reciprocal.
**Rationale:** The result is the tail to which the same inverse step applies.
**Formalization:** This is an actual real operation on the selected internal natural code. -/
noncomputable def continuedFractionRemainder (x : V) : V :=
  realSub (realInv x)
    (realOfRat ((naturalValue (continuedFractionDigit x) + 1 : Nat) : Rat))

/-- **Source:** Jech, Chapter 4, persistence of the continued-fraction inverse, p.42.
**Statement:** The remainder of a unit-interval irrational is again a unit-interval irrational.
**Proof:** Rational subtraction preserves irrationality, and the selected reciprocal bracket gives bounds zero and one.
**Formalization:** This invariant makes the entire omega iteration valid. -/
theorem continuedFractionRemainder_mem {x : V}
    (hx : x ∈ˢ (irrationalUnitInterval : V)) :
    continuedFractionRemainder x ∈ˢ (irrationalUnitInterval : V) := by
  have h := mem_irrationalUnitInterval_iff.mp hx
  have hxR := (mem_irrationalSet_iff.mp h.1).1
  have hd := continuedFractionDigit_spec hx
  let b := naturalValue (continuedFractionDigit x)
  have hirr := irrational_sub_rat (irrational_inverse h.1) (((b + 1 : Nat) : Rat))
  refine mem_irrationalUnitInterval_iff.mpr ⟨hirr, ?_, ?_⟩
  · exact (realSub_pos_iff (realInv_mem_realSet hxR) (realOfRat_mem _)).mpr hd.2.1
  · let X : RealFieldPoint V := ⟨realInv x, realInv_mem_realSet hxR⟩
    have hb : X < ((b + 2 : Nat) : RealFieldPoint V) := by
      change RealLT (realInv x) ((b + 2 : Nat) : RealFieldPoint V).val
      rw [realFieldPoint_nat]
      exact hd.2.2
    have he : X - ((b + 1 : Nat) : RealFieldPoint V) < (1 : RealFieldPoint V) := by
      change X < (((b + 1) + 1 : Nat) : RealFieldPoint V) at hb
      rw [Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_one] at hb
      grind
    change RealLT (realSub (realInv x) ((b + 1 : Nat) : RealFieldPoint V).val)
      (1 : RealFieldPoint V).val at he
    rw [realFieldPoint_nat, OrderedFieldPoint.val_one] at he
    exact he

/-- **Source:** Jech, Chapter 4, reconstruction from the first digit and remainder, p.42.
**Statement:** Taking the reciprocal of the positive digit plus its
remainder recovers the original irrational.
**Proof:** The sum cancels the defining subtraction, and reciprocal involution recovers the original point.
**Formalization:** This is the exact one-step nested-fraction identity on the actual real carrier. -/
theorem continuedFractionRemainder_reconstruct {x : V}
    (hx : x ∈ˢ (irrationalUnitInterval : V)) :
    realInv (realAdd
      (realOfRat ((naturalValue (continuedFractionDigit x) + 1 : Nat) : Rat))
      (continuedFractionRemainder x)) = x := by
  have hxR := (mem_irrationalSet_iff.mp (mem_irrationalUnitInterval_iff.mp hx).1).1
  rw [continuedFractionRemainder, realAdd_comm,
    realSub_add_cancel (realInv_mem_realSet hxR) (realOfRat_mem _), realInv_inv_cut hxR]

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
  exact (continuedFractionDigit_spec (continuedFractionRemainders_mem hx hn)).1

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
  have hxR := (mem_irrationalSet_iff.mp (mem_irrationalUnitInterval_iff.mp hx).1).1
  let B := continuedFractionDigits (continuedFractionExpansion x)
  let T : Nat → RealFieldPoint V := fun n =>
    ⟨value (continuedFractionRemainders x) (vnat n),
      (mem_irrationalSet_iff.mp (mem_irrationalUnitInterval_iff.mp
        (continuedFractionRemainders_mem hx (vnat_mem_omega n))).1).1⟩
  have hT : ∀ n, (0 : RealFieldPoint V) < T n ∧ T n < 1 := by
    intro n
    have h := mem_irrationalUnitInterval_iff.mp
      (continuedFractionRemainders_mem hx (vnat_mem_omega n))
    refine ⟨h.2.1, ?_⟩
    change RealLT (value (continuedFractionRemainders x) (vnat n)) (1 : RealFieldPoint V).val
    rw [OrderedFieldPoint.val_one]
    exact h.2.2
  have hB : ∀ n, B n = naturalValue (continuedFractionDigit (T n).val) := by
    intro n
    exact congrArg naturalValue (continuedFractionExpansion_value x (vnat_mem_omega n))
  have hTzero : (T 0).val = x := omegaIteration_zero _ _
  have hTsucc : ∀ n, (T (n + 1)).val = continuedFractionRemainder (T n).val := by
    intro n
    exact omegaIteration_succ _ _ (vnat_mem_omega n)
  have hstep : ∀ n, T n = 1 / ((B n : RealFieldPoint V) + 1 + T (n + 1)) := by
    intro n
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Semiring.one_mul]
    have hcast : (B n : RealFieldPoint V) + 1 = ((B n + 1 : Nat) : RealFieldPoint V) := by
      rw [Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_one]
    rw [hcast]
    apply OrderedFieldPoint.ext
    change (T n).val = realInv (realAdd ((B n + 1 : Nat) : RealFieldPoint V).val (T (n + 1)).val)
    rw [realFieldPoint_nat, hTsucc, hB]
    exact (continuedFractionRemainder_reconstruct
      (continuedFractionRemainders_mem hx (vnat_mem_omega n))).symm
  have heval : ∀ n, continuedFractionFieldAction (continuedFractionMatrix B n) (T n) =
      (⟨x, hxR⟩ : RealFieldPoint V) := by
    intro n
    induction n with
    | zero =>
      change ((1 : RealFieldPoint V) * T 0 + 0) / (0 * T 0 + 1) = _
      simp only [Lean.Grind.Semiring.one_mul, Lean.Grind.Semiring.add_zero,
        Lean.Grind.Semiring.zero_mul, Lean.Grind.AddCommMonoid.zero_add,
        Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.inv_one,
        Lean.Grind.Semiring.mul_one]
      exact OrderedFieldPoint.ext real_orderedField hTzero
    | succ n ih =>
      change continuedFractionFieldAction (continuedFractionStep (continuedFractionMatrix B n) (B n))
        (T (n + 1)) = _
      rw [continuedFractionFieldAction_step (continuedFractionMatrix_den_pos B n)
        (B n) (Std.le_of_lt (hT (n + 1)).1), ← hstep n]
      exact ih
  apply Eq.symm
  apply continuedFractionReal_unique hxR
  intro n
  have hbound := continuedFractionFieldAction_between B n (hT n).1 (hT n).2
  rw [heval n] at hbound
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
