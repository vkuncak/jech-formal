import Jech.Chapter04.IntegerOrdinalArithmetic
import Jech.Chapter02.FiniteOrdinalMultiplication

/-!
# Ring laws for signed finite ordinals

Two finite-ordinal differences represent the same integer precisely
when adding their crossed magnitudes gives the same sum. Equality is
preserved by adding, multiplying, or negating differences. The ring
laws then reduce to the corresponding equations for finite ordinals
before normalization.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

noncomputable section

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Statement:** Normalizing a finite-ordinal difference preserves its crossed sum with the original magnitudes.
**Proof:** If the positive magnitude is larger, its remainder is the first-tag value. Otherwise the negative magnitude is the successor of the second-tag value.
**Formalization:** The two cases use internal additive remainders. -/
theorem integerOfOrdinalDifference_cross_sum {p n : V} (hp : p ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) :
    ordinalAdd (integerPositiveOrdinal (integerOfOrdinalDifference p n)) n =
      ordinalAdd p (integerNegativeOrdinal (integerOfOrdinalDifference p n)) := by
  classical
  by_cases h : n ⊆ˢ p
  · obtain ⟨hd, he⟩ := finiteOrdinalDifference_spec hp hn h
    rw [integerOfOrdinalDifference_nonnegative h, (integerOrdinalParts_left _).1,
      (integerOrdinalParts_left _).2, ordinalAdd_zero, ordinalAdd_comm_finite hd hn, he]
  · have hlt : p ∈ˢ n := by
      rcases (ordinal_natural hn).trichotomy (ordinal_natural hp) with h' | he | h'
      · exact (h ((ordinal_natural hp).subset_of_mem h')).elim
      · exact (h (he.symm ▸ Subset.refl p)).elim
      · exact h'
    obtain ⟨hd, he⟩ := finiteOrdinalDifference_spec hn hp ((ordinal_natural hn).subset_of_mem hlt)
    have hne : finiteOrdinalDifference n p ≠ empty := by
      intro hzero
      rw [hzero, ordinalAdd_zero] at he
      exact not_mem_self n (he ▸ hlt)
    obtain ⟨k, hk, hk'⟩ := natural_is_successor hd hne
    rw [integerOfOrdinalDifference_negative h, hk', (ordinal_natural hk).union_succ,
      (integerOrdinalParts_right _).1, (integerOrdinalParts_right _).2,
      ordinalAdd_zero_left (ordinal_natural hn), ← hk', he]

/-- **Source:** Jech, Chapter 4, equality of signed integer magnitudes, pp. 37–39.
**Statement:** Two integer codes are equal exactly when their crossed sums are equal.
**Proof:** The strict linear order compares precisely the two crossed sums, so equality excludes both strict comparisons.
**Formalization:** The equality is of the original tagged internal sets. -/
theorem integerOrdinal_eq_iff_cross_sum {x y : V} (hx : x ∈ˢ (integerSet : V)) (hy : y ∈ˢ integerSet) :
    x = y ↔ ordinalAdd (integerPositiveOrdinal x) (integerNegativeOrdinal y) =
      ordinalAdd (integerPositiveOrdinal y) (integerNegativeOrdinal x) := by
  constructor
  · rintro rfl
    rfl
  · intro h
    rcases integerOrdinalLT_linearOrder.trichotomy hx hy with hxy | hxy | hyx
    · unfold IntegerOrdinalLT at hxy
      rw [h] at hxy
      exact (not_mem_self _ hxy).elim
    · exact hxy
    · unfold IntegerOrdinalLT at hyx
      rw [← h] at hyx
      exact (not_mem_self _ hyx).elim

-- Finite-ordinal membership witnesses allow associativity and commutativity
-- to be used without repeating closure arguments in the polynomial equations.
private abbrev Magnitude (V : Type u) [SetTheory V] := {x : V // x ∈ˢ (omega : V)}

@[instance_reducible] private def magnitudeAddition : Add (Magnitude V) :=
  ⟨fun a b => ⟨ordinalAdd a.val b.val, ordinalAdd_mem_omega a.property b.property⟩⟩

@[instance_reducible] private def magnitudeMultiplication : Mul (Magnitude V) :=
  ⟨fun a b => ⟨ordinalMul a.val b.val, ordinalMul_mem_omega a.property b.property⟩⟩

attribute [local instance] magnitudeAddition magnitudeMultiplication

private theorem magnitude_add_assoc (a b c : Magnitude V) : (a + b) + c = a + (b + c) :=
  Subtype.ext (ordinalAdd_assoc (ordinal_natural a.property)
    (ordinal_natural b.property) (ordinal_natural c.property)).symm

private theorem magnitude_add_comm (a b : Magnitude V) : a + b = b + a :=
  Subtype.ext (ordinalAdd_comm_finite a.property b.property)

private theorem magnitude_add_left_comm (a b c : Magnitude V) : a + (b + c) = b + (a + c) := by
  rw [← magnitude_add_assoc, magnitude_add_comm a b, magnitude_add_assoc]

private theorem magnitude_mul_assoc (a b c : Magnitude V) : (a * b) * c = a * (b * c) :=
  Subtype.ext (ordinalMul_assoc (ordinal_natural a.property)
    (ordinal_natural b.property) (ordinal_natural c.property)).symm

private theorem magnitude_mul_comm (a b : Magnitude V) : a * b = b * a :=
  Subtype.ext (ordinalMul_comm_finite a.property b.property)

private theorem magnitude_mul_left_comm (a b c : Magnitude V) : a * (b * c) = b * (a * c) := by
  rw [← magnitude_mul_assoc, magnitude_mul_comm a b, magnitude_mul_assoc]

private theorem magnitude_add_mul (a b c : Magnitude V) : (a + b) * c = a * c + b * c :=
  Subtype.ext (ordinalMul_add_left_finite a.property b.property c.property)

private theorem magnitude_mul_add (a b c : Magnitude V) : a * (b + c) = a * b + a * c :=
  Subtype.ext (ordinalMul_add (ordinal_natural a.property)
    (ordinal_natural b.property) (ordinal_natural c.property))

private theorem magnitude_add_cancel {a b c : Magnitude V} (h : a + c = b + c) : a = b := by
  have h' : c + a = c + b :=
    (Subtype.ext (ordinalAdd_comm_finite c.property a.property)).trans
      (h.trans (Subtype.ext (ordinalAdd_comm_finite b.property c.property)))
  exact Subtype.ext (ordinalAdd_left_cancel (ordinal_natural c.property)
    (ordinal_natural a.property) (ordinal_natural b.property) (congrArg Subtype.val h'))

private abbrev Difference (V : Type u) [SetTheory V] := Magnitude V × Magnitude V

private def CrossEqual (a b : Difference V) : Prop := a.1 + b.2 = b.1 + a.2

private theorem crossEqual_symm {a b : Difference V} (h : CrossEqual a b) : CrossEqual b a :=
  Eq.symm h

private theorem crossEqual_trans {a b c : Difference V} (hab : CrossEqual a b) (hbc : CrossEqual b c) :
    CrossEqual a c := by
  unfold CrossEqual at *
  apply magnitude_add_cancel (c := b.1 + b.2)
  calc
    (a.1 + c.2) + (b.1 + b.2) = (a.1 + b.2) + (b.1 + c.2) := by simp only [magnitude_add_comm,
      magnitude_add_left_comm]
    _ = (b.1 + a.2) + (c.1 + b.2) := by rw [hab, hbc]
    _ = (c.1 + a.2) + (b.1 + b.2) := by simp only [magnitude_add_comm, magnitude_add_left_comm]

private noncomputable def parts {x : V} (hx : x ∈ˢ integerSet) : Difference V :=
  (⟨integerPositiveOrdinal x, (integerOrdinalParts_mem hx).1⟩,
    ⟨integerNegativeOrdinal x, (integerOrdinalParts_mem hx).2⟩)

private noncomputable def normalize (a : Difference V) : V :=
  integerOfOrdinalDifference a.1.val a.2.val

private theorem normalize_mem (a : Difference V) : normalize a ∈ˢ integerSet :=
  integerOfOrdinalDifference_mem a.1.property a.2.property

private theorem parts_normalize (a : Difference V) : CrossEqual (parts (normalize_mem a)) a :=
  Subtype.ext (integerOfOrdinalDifference_cross_sum a.1.property a.2.property)

private theorem normalize_eq_iff_crossEqual {a b : Difference V} :
    normalize a = normalize b ↔ CrossEqual a b := by
  constructor
  · intro e
    have h : parts (normalize_mem a) = parts (normalize_mem b) :=
      Prod.ext (Subtype.ext (congrArg integerPositiveOrdinal e))
        (Subtype.ext (congrArg integerNegativeOrdinal e))
    exact crossEqual_trans (crossEqual_symm (parts_normalize a)) (h ▸ parts_normalize b)
  · intro h
    apply (integerOrdinal_eq_iff_cross_sum (normalize_mem a) (normalize_mem b)).mpr
    exact congrArg Subtype.val (crossEqual_trans (parts_normalize a)
      (crossEqual_trans h (crossEqual_symm (parts_normalize b))))

/-- **Source:** Jech, Chapter 4, equality of signed integer magnitudes, pp. 37–39.
**Statement:** Two raw finite-ordinal differences give equal normalized codes exactly when the sums of their crossed magnitudes agree.
**Proof:** Move between a pair of raw magnitudes and the magnitudes of its normal form, cancelling the common summands.
**Formalization:** The condition involves only internal finite ordinal sums. -/
theorem integerOfOrdinalDifference_eq_iff {p n q m : V}
    (hp : p ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V))
    (hq : q ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V)) :
    integerOfOrdinalDifference p n = integerOfOrdinalDifference q m ↔ ordinalAdd p m = ordinalAdd q n := by
  have h := normalize_eq_iff_crossEqual
    (a := (⟨p, hp⟩, ⟨n, hn⟩)) (b := (⟨q, hq⟩, ⟨m, hm⟩))
  exact h.trans ⟨fun h' => congrArg Subtype.val h', fun h' => Subtype.ext h'⟩

private theorem normalize_parts {x : V} (hx : x ∈ˢ integerSet) : normalize (parts hx) = x := by
  apply (integerOrdinal_eq_iff_cross_sum (normalize_mem (parts hx)) hx).mpr
  exact congrArg Subtype.val (parts_normalize (parts hx))

/-- **Source:** Jech, Chapter 4, signed finite ordinal arithmetic, pp. 37–39.
**Statement:** Normalizing the two magnitudes of an integer recovers its original code.
**Proof:** The crossed sums agree, so the original code and the normalization coincide.
**Formalization:** This recovers the exact tagged set. -/
theorem integerOfOrdinalDifference_parts {x : V} (hx : x ∈ˢ (integerSet : V)) :
    integerOfOrdinalDifference (integerPositiveOrdinal x) (integerNegativeOrdinal x) = x :=
  normalize_parts hx

private def addDifference (a b : Difference V) : Difference V := (a.1 + b.1, a.2 + b.2)

private def mulDifference (a b : Difference V) : Difference V :=
  (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def negDifference (a : Difference V) : Difference V := (a.2, a.1)

private theorem addDifference_congr {a b c d : Difference V} (hab : CrossEqual a b) (hcd : CrossEqual c d) :
    CrossEqual (addDifference a c) (addDifference b d) := by
  unfold CrossEqual at *
  change (a.1 + c.1) + (b.2 + d.2) = (b.1 + d.1) + (a.2 + c.2)
  calc
    (a.1 + c.1) + (b.2 + d.2) = (a.1 + b.2) + (c.1 + d.2) := by simp only [magnitude_add_comm,
      magnitude_add_left_comm]
    _ = (b.1 + a.2) + (d.1 + c.2) := by rw [hab, hcd]
    _ = (b.1 + d.1) + (a.2 + c.2) := by simp only [magnitude_add_comm, magnitude_add_left_comm]

private theorem mulDifference_comm (a b : Difference V) : mulDifference a b = mulDifference b a := by
  apply Prod.ext <;> simp only [mulDifference] <;> simp only [magnitude_add_comm, magnitude_mul_comm]

private theorem mulDifference_congr_left {a b : Difference V} (c : Difference V) (h : CrossEqual a b) :
    CrossEqual (mulDifference a c) (mulDifference b c) := by
  unfold CrossEqual at *
  change (a.1 * c.1 + a.2 * c.2) + (b.1 * c.2 + b.2 * c.1) =
    (b.1 * c.1 + b.2 * c.2) + (a.1 * c.2 + a.2 * c.1)
  calc
    (a.1 * c.1 + a.2 * c.2) + (b.1 * c.2 + b.2 * c.1) =
        (a.1 + b.2) * c.1 + (b.1 + a.2) * c.2 := by simp only [magnitude_add_mul]; simp only [magnitude_add_assoc,
          magnitude_add_comm, magnitude_add_left_comm, magnitude_mul_comm]
    _ = (b.1 + a.2) * c.1 + (a.1 + b.2) * c.2 := by
      calc
        (a.1 + b.2) * c.1 + (b.1 + a.2) * c.2 =
            (b.1 + a.2) * c.1 + (b.1 + a.2) * c.2 :=
          congrArg (fun x => x * c.1 + (b.1 + a.2) * c.2) h
        _ = (b.1 + a.2) * c.1 + (a.1 + b.2) * c.2 :=
          congrArg (fun y => (b.1 + a.2) * c.1 + y * c.2) h.symm
    _ = (b.1 * c.1 + b.2 * c.2) + (a.1 * c.2 + a.2 * c.1) := by simp only [magnitude_add_mul]; simp only [magnitude_add_assoc,
      magnitude_add_comm, magnitude_add_left_comm, magnitude_mul_comm]

private theorem mulDifference_congr {a b c d : Difference V} (hab : CrossEqual a b) (hcd : CrossEqual c d) :
    CrossEqual (mulDifference a c) (mulDifference b d) := by
  refine crossEqual_trans (mulDifference_congr_left c hab) ?_
  rw [mulDifference_comm b c, mulDifference_comm b d]
  exact mulDifference_congr_left b hcd

private theorem negDifference_congr {a b : Difference V} (h : CrossEqual a b) :
    CrossEqual (negDifference a) (negDifference b) := by
  unfold CrossEqual at h
  change a.2 + b.1 = b.2 + a.1
  calc
    a.2 + b.1 = b.1 + a.2 := by simp only [magnitude_add_comm]
    _ = a.1 + b.2 := h.symm
    _ = b.2 + a.1 := by simp only [magnitude_add_comm]

private theorem normalize_add (a b : Difference V) :
    integerOrdinalAdd (normalize a) (normalize b) = normalize (addDifference a b) :=
  normalize_eq_iff_crossEqual.mpr (addDifference_congr (parts_normalize a) (parts_normalize b))

private theorem normalize_mul (a b : Difference V) :
    integerOrdinalMul (normalize a) (normalize b) = normalize (mulDifference a b) :=
  normalize_eq_iff_crossEqual.mpr (mulDifference_congr (parts_normalize a) (parts_normalize b))

private theorem normalize_neg (a : Difference V) :
    integerOrdinalNeg (normalize a) = normalize (negDifference a) :=
  normalize_eq_iff_crossEqual.mpr (negDifference_congr (parts_normalize a))

/-- **Source:** Jech, Chapter 4, integer addition underlying rational arithmetic, pp. 37–39.
**Statement:** Adding normalized differences gives the normalization of the separate sums of their magnitudes.
**Proof:** Crossed-sum equality is preserved by adding two differences.
**Formalization:** The intermediate additions take place in the internal omega. -/
theorem integerOrdinalAdd_differences {p n q m : V}
    (hp : p ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V))
    (hq : q ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V)) :
    integerOrdinalAdd (integerOfOrdinalDifference p n) (integerOfOrdinalDifference q m) =
      integerOfOrdinalDifference (ordinalAdd p q) (ordinalAdd n m) :=
  normalize_add (⟨p, hp⟩, ⟨n, hn⟩) (⟨q, hq⟩, ⟨m, hm⟩)

/-- **Source:** Jech, Chapter 4, integer multiplication underlying rational arithmetic, pp. 37–39.
**Statement:** Multiplying normalized differences gives the normalization of their like-sign and opposite-sign products.
**Proof:** Distribute finite ordinal multiplication over crossed sums in both sign positions.
**Formalization:** The products and their sums belong to the internal omega. -/
theorem integerOrdinalMul_differences {p n q m : V}
    (hp : p ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V))
    (hq : q ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V)) :
    integerOrdinalMul (integerOfOrdinalDifference p n) (integerOfOrdinalDifference q m) =
      integerOfOrdinalDifference (ordinalAdd (ordinalMul p q) (ordinalMul n m))
        (ordinalAdd (ordinalMul p m) (ordinalMul n q)) :=
  normalize_mul (⟨p, hp⟩, ⟨n, hn⟩) (⟨q, hq⟩, ⟨m, hm⟩)

/-- **Source:** Jech, Chapter 4, integer negation underlying rational arithmetic, pp. 37–39.
**Statement:** Negating a normalized difference gives the normalization of its reversed magnitudes.
**Proof:** Exchanging both pairs of magnitudes preserves crossed-sum equality.
**Formalization:** The reversed difference has the same two finite-ordinal inputs. -/
theorem integerOrdinalNeg_difference {p n : V}
    (hp : p ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) :
    integerOrdinalNeg (integerOfOrdinalDifference p n) = integerOfOrdinalDifference n p :=
  normalize_neg (⟨p, hp⟩, ⟨n, hn⟩)

private def zeroMagnitude : Magnitude V := ⟨empty, empty_mem_omega⟩
private def oneMagnitude : Magnitude V := ⟨vsucc empty, vsucc_mem_omega empty_mem_omega⟩

private theorem magnitude_add_zero (a : Magnitude V) : a + zeroMagnitude = a :=
  Subtype.ext (ordinalAdd_zero _)

private theorem magnitude_zero_add (a : Magnitude V) : zeroMagnitude + a = a :=
  Subtype.ext (ordinalAdd_zero_left (ordinal_natural a.property))

private theorem magnitude_mul_one (a : Magnitude V) : a * oneMagnitude = a :=
  Subtype.ext (ordinalMul_one (ordinal_natural a.property))

private theorem magnitude_mul_zero (a : Magnitude V) : a * zeroMagnitude = zeroMagnitude :=
  Subtype.ext (ordinalMul_zero _)

private theorem normalize_nonnegative (a : Magnitude V) : normalize (a, zeroMagnitude) = sumLeft a.val := by
  have ⟨hd, h⟩ := finiteOrdinalDifference_spec a.property empty_mem_omega (empty_subset a.val)
  rw [ordinalAdd_zero_left (ordinal_natural hd)] at h
  change integerOfOrdinalDifference a.val empty = sumLeft a.val
  rw [integerOfOrdinalDifference_nonnegative (empty_subset _), h]

/-- **Source:** Jech, Chapter 4, the nonnegative integers, pp. 37–39.
**Statement:** Normalizing an ordinal minus zero gives its first-tag code.
**Proof:** The remainder after subtracting zero is the ordinal itself.
**Formalization:** This includes the canonical code for zero. -/
theorem integerOfOrdinalDifference_zero_right {a : V} (ha : a ∈ˢ (omega : V)) :
    integerOfOrdinalDifference a empty = sumLeft a :=
  normalize_nonnegative ⟨a, ha⟩

/-- **Source:** Jech, Chapter 4, integer addition, pp. 37–39.
**Statement:** Addition of ordinal integer codes is associative.
**Proof:** Expand both sides as normalized sums of three pairs of magnitudes and reassociate each component.
**Formalization:** Associativity on the magnitudes uses the native ordinal theorem. -/
theorem integerOrdinalAdd_assoc {x y z : V} (hx : x ∈ˢ integerSet) (hy : y ∈ˢ integerSet) (hz : z ∈ˢ integerSet) :
    integerOrdinalAdd (integerOrdinalAdd x y) z = integerOrdinalAdd x (integerOrdinalAdd y z) := by
  rw [← normalize_parts hx, ← normalize_parts hy, ← normalize_parts hz, normalize_add,
    normalize_add, normalize_add, normalize_add]
  apply congrArg normalize
  apply Prod.ext <;> simp only [addDifference] <;> simp only [magnitude_add_comm, magnitude_add_left_comm]

/-- **Source:** Jech, Chapter 4, integer addition, pp. 37–39.
**Statement:** Addition of ordinal integer codes is commutative.
**Proof:** Exchange the two summands in both raw magnitudes.
**Formalization:** Their finite ordinal sums are commutative. -/
theorem integerOrdinalAdd_comm {x y : V} (hx : x ∈ˢ integerSet) (hy : y ∈ˢ integerSet) :
    integerOrdinalAdd x y = integerOrdinalAdd y x := by
  rw [← normalize_parts hx, ← normalize_parts hy, normalize_add, normalize_add]
  apply congrArg normalize
  apply Prod.ext <;> simp only [addDifference] <;> simp only [magnitude_add_comm]

/-- **Source:** Jech, Chapter 4, integer addition, pp. 37–39.
**Statement:** The first-tag zero is a right additive identity.
**Proof:** Both magnitudes of the zero code vanish.
**Formalization:** The identity holds on the integer carrier. -/
theorem integerOrdinalAdd_zero {x : V} (hx : x ∈ˢ integerSet) :
    integerOrdinalAdd x (sumLeft empty) = x := by
  calc
    integerOrdinalAdd x (sumLeft empty) =
        integerOrdinalAdd (normalize (parts hx)) (normalize (zeroMagnitude, zeroMagnitude)) := by
      rw [normalize_parts hx, normalize_nonnegative]
      rfl
    _ = normalize (parts hx) := by
      rw [normalize_add]
      apply congrArg normalize
      apply Prod.ext <;> simp only [addDifference, magnitude_add_zero]
    _ = x := normalize_parts hx

/-- **Source:** Jech, Chapter 4, integer addition, pp. 37–39.
**Statement:** The first-tag zero is a left additive identity.
**Proof:** Commute the summands and apply the right identity.
**Formalization:** First-tag zero lies in the internal integer carrier. -/
theorem integerOrdinalZero_add {x : V} (hx : x ∈ˢ integerSet) :
    integerOrdinalAdd (sumLeft empty) x = x := by
  rw [integerOrdinalAdd_comm (mem_cardinalSumCarrier.mpr (Or.inl ⟨empty, empty_mem_omega, rfl⟩)) hx,
    integerOrdinalAdd_zero hx]

/-- **Source:** Jech, Chapter 4, integer addition and negation, pp. 37–39.
**Statement:** An ordinal integer and its negative sum to zero.
**Proof:** Swapping the signs and adding makes the two raw magnitudes equal.
**Formalization:** A difference of equal finite ordinals normalizes to the first-tag zero. -/
theorem integerOrdinalAdd_neg {x : V} (hx : x ∈ˢ integerSet) :
    integerOrdinalAdd x (integerOrdinalNeg x) = sumLeft empty := by
  have hz : normalize (zeroMagnitude, zeroMagnitude) = sumLeft (empty : V) :=
    normalize_nonnegative zeroMagnitude
  rw [← normalize_parts hx, normalize_neg, normalize_add, ← hz]
  apply normalize_eq_iff_crossEqual.mpr
  change ((parts hx).1 + (parts hx).2) + zeroMagnitude = zeroMagnitude + ((parts hx).2 + (parts hx).1)
  rw [magnitude_add_zero, magnitude_zero_add]
  simp only [magnitude_add_comm]

/-- **Source:** Jech, Chapter 4, integer addition and negation, pp. 37–39.
**Statement:** The negative of an ordinal integer added to the original integer gives zero.
**Proof:** Use commutativity and cancellation in the other order.
**Formalization:** The negation operation stays on the integer carrier. -/
theorem integerOrdinalNeg_add {x : V} (hx : x ∈ˢ integerSet) :
    integerOrdinalAdd (integerOrdinalNeg x) x = sumLeft empty := by
  rw [integerOrdinalAdd_comm (integerOrdinalNeg_mem hx) hx, integerOrdinalAdd_neg hx]

/-- **Source:** Jech, Chapter 4, integer negation, pp. 37–39.
**Statement:** Negating an ordinal integer twice recovers its code.
**Proof:** The two sign exchanges restore the original magnitudes.
**Formalization:** The recovered code is equal as an internal set. -/
theorem integerOrdinalNeg_neg {x : V} (hx : x ∈ˢ integerSet) :
    integerOrdinalNeg (integerOrdinalNeg x) = x := by
  calc
    _ = integerOrdinalNeg (integerOrdinalNeg (normalize (parts hx))) := by rw [normalize_parts hx]
    _ = normalize (parts hx) := by rw [normalize_neg, normalize_neg]; rfl
    _ = x := normalize_parts hx

/-- **Source:** Jech, Chapter 4, integer multiplication, pp. 37–39.
**Statement:** Multiplication of ordinal integer codes is commutative.
**Proof:** The like-sign and opposite-sign expressions are unchanged on exchanging the two factors.
**Formalization:** Products of finite ordinal magnitudes commute. -/
theorem integerOrdinalMul_comm {x y : V} (hx : x ∈ˢ integerSet) (hy : y ∈ˢ integerSet) :
    integerOrdinalMul x y = integerOrdinalMul y x := by
  rw [← normalize_parts hx, ← normalize_parts hy, normalize_mul, normalize_mul, mulDifference_comm]

/-- **Source:** Jech, Chapter 4, integer multiplication, pp. 37–39.
**Statement:** Multiplication of ordinal integer codes is associative.
**Proof:** Distribute all products in each magnitude. Associativity and commutativity give the same terms for the two groupings.
**Formalization:** Every expanded term is a product of internal finite ordinals. -/
theorem integerOrdinalMul_assoc {x y z : V} (hx : x ∈ˢ integerSet) (hy : y ∈ˢ integerSet) (hz : z ∈ˢ integerSet) :
    integerOrdinalMul (integerOrdinalMul x y) z = integerOrdinalMul x (integerOrdinalMul y z) := by
  rw [← normalize_parts hx, ← normalize_parts hy, ← normalize_parts hz, normalize_mul,
    normalize_mul, normalize_mul, normalize_mul]
  apply congrArg normalize
  apply Prod.ext <;> simp only [mulDifference, magnitude_mul_add, magnitude_add_mul] <;> simp only [magnitude_add_assoc,
    magnitude_add_comm, magnitude_add_left_comm, magnitude_mul_comm, magnitude_mul_left_comm]

/-- **Source:** Jech, Chapter 4, integer multiplication, pp. 37–39.
**Statement:** The first-tag successor of zero is a right multiplicative identity.
**Proof:** Products with its positive magnitude are unchanged, and the negative magnitude contributes zero.
**Formalization:** The unit is the first-tag internal finite ordinal one. -/
theorem integerOrdinalMul_one {x : V} (hx : x ∈ˢ integerSet) :
    integerOrdinalMul x (sumLeft (vsucc empty)) = x := by
  calc
    integerOrdinalMul x (sumLeft (vsucc empty)) =
        integerOrdinalMul (normalize (parts hx)) (normalize (oneMagnitude, zeroMagnitude)) := by
      rw [normalize_parts hx, normalize_nonnegative]
      rfl
    _ = normalize (parts hx) := by
      rw [normalize_mul]
      apply congrArg normalize
      apply Prod.ext <;> simp only [mulDifference, magnitude_mul_one, magnitude_mul_zero,
        magnitude_add_zero, magnitude_zero_add]
    _ = x := normalize_parts hx

/-- **Source:** Jech, Chapter 4, integer multiplication, pp. 37–39.
**Statement:** The first-tag successor of zero is a left multiplicative identity.
**Proof:** Commute the factors and apply the right identity.
**Formalization:** The unit belongs to the integer carrier. -/
theorem integerOrdinalOne_mul {x : V} (hx : x ∈ˢ integerSet) :
    integerOrdinalMul (sumLeft (vsucc empty)) x = x := by
  rw [integerOrdinalMul_comm
    (mem_cardinalSumCarrier.mpr (Or.inl ⟨vsucc empty, vsucc_mem_omega empty_mem_omega, rfl⟩)) hx,
    integerOrdinalMul_one hx]

/-- **Source:** Jech, Chapter 4, integer multiplication, pp. 37–39.
**Statement:** Multiplying an ordinal integer by zero on the right gives zero.
**Proof:** Every product with a zero magnitude vanishes.
**Formalization:** The normalized output is the first-tag zero. -/
theorem integerOrdinalMul_zero {x : V} (hx : x ∈ˢ integerSet) :
    integerOrdinalMul x (sumLeft empty) = sumLeft empty := by
  calc
    integerOrdinalMul x (sumLeft empty) =
        integerOrdinalMul (normalize (parts hx)) (normalize (zeroMagnitude, zeroMagnitude)) := by
      rw [normalize_parts hx, normalize_nonnegative]
      rfl
    _ = normalize (zeroMagnitude, zeroMagnitude) := by
      rw [normalize_mul]
      apply congrArg normalize
      apply Prod.ext <;> simp only [mulDifference, magnitude_mul_zero, magnitude_add_zero]
    _ = sumLeft empty := normalize_nonnegative zeroMagnitude

/-- **Source:** Jech, Chapter 4, integer multiplication, pp. 37–39.
**Statement:** Multiplying an ordinal integer by zero on the left gives zero.
**Proof:** Commute the factors and use the right zero law.
**Formalization:** The zero code is a member of the internal carrier. -/
theorem integerOrdinalZero_mul {x : V} (hx : x ∈ˢ integerSet) :
    integerOrdinalMul (sumLeft empty) x = sumLeft empty := by
  rw [integerOrdinalMul_comm (mem_cardinalSumCarrier.mpr (Or.inl ⟨empty, empty_mem_omega, rfl⟩)) hx,
    integerOrdinalMul_zero hx]

/-- **Source:** Jech, Chapter 4, integer arithmetic, pp. 37–39.
**Statement:** Ordinal integer multiplication distributes over addition of the right factor.
**Proof:** Distribute each sum of magnitudes and collect the same terms in both sign positions.
**Formalization:** Distributivity is verified in the internal finite ordinals before normalization. -/
theorem integerOrdinalMul_add {x y z : V} (hx : x ∈ˢ integerSet) (hy : y ∈ˢ integerSet) (hz : z ∈ˢ integerSet) :
    integerOrdinalMul x (integerOrdinalAdd y z) =
      integerOrdinalAdd (integerOrdinalMul x y) (integerOrdinalMul x z) := by
  rw [← normalize_parts hx, ← normalize_parts hy, ← normalize_parts hz, normalize_add,
    normalize_mul, normalize_mul, normalize_mul, normalize_add]
  apply congrArg normalize
  apply Prod.ext <;> simp only [mulDifference, addDifference, magnitude_mul_add] <;> simp only [magnitude_add_assoc,
    magnitude_add_left_comm]

/-- **Source:** Jech, Chapter 4, integer arithmetic, pp. 37–39.
**Statement:** Ordinal integer multiplication distributes over addition of the left factor.
**Proof:** Commute the factors in the right distributive law.
**Formalization:** The factors and the intermediate sum stay on the internal integer carrier. -/
theorem integerOrdinalAdd_mul {x y z : V} (hx : x ∈ˢ integerSet) (hy : y ∈ˢ integerSet) (hz : z ∈ˢ integerSet) :
    integerOrdinalMul (integerOrdinalAdd x y) z =
      integerOrdinalAdd (integerOrdinalMul x z) (integerOrdinalMul y z) := by
  rw [integerOrdinalMul_comm (integerOrdinalAdd_mem hx hy) hz, integerOrdinalMul_add hz hx hy,
    integerOrdinalMul_comm hz hx, integerOrdinalMul_comm hz hy]

/-- **Source:** Jech, Chapter 4, integer arithmetic, pp. 37–39.
**Statement:** Multiplying by the negative of the right factor negates the product.
**Proof:** Exchanging the signs of one factor exchanges the like-sign and opposite-sign sums.
**Formalization:** The finite ordinal products are unchanged. -/
theorem integerOrdinalMul_neg {x y : V} (hx : x ∈ˢ integerSet) (hy : y ∈ˢ integerSet) :
    integerOrdinalMul x (integerOrdinalNeg y) = integerOrdinalNeg (integerOrdinalMul x y) := by
  rw [← normalize_parts hx, ← normalize_parts hy, normalize_neg, normalize_mul, normalize_mul, normalize_neg]
  rfl

/-- **Source:** Jech, Chapter 4, integer arithmetic, pp. 37–39.
**Statement:** Negating the left factor negates the product.
**Proof:** Use commutativity and the right negation law.
**Formalization:** The original and negated factors belong to the same integer carrier. -/
theorem integerOrdinalNeg_mul {x y : V} (hx : x ∈ˢ integerSet) (hy : y ∈ˢ integerSet) :
    integerOrdinalMul (integerOrdinalNeg x) y = integerOrdinalNeg (integerOrdinalMul x y) := by
  rw [integerOrdinalMul_comm (integerOrdinalNeg_mem hx) hy, integerOrdinalMul_neg hy hx,
    integerOrdinalMul_comm hy hx]

private theorem magnitude_add_mem_iff (a b c : Magnitude V) :
    (a + c).val ∈ˢ (b + c).val ↔ a.val ∈ˢ b.val := by
  constructor
  · intro h
    change ordinalAdd a.val c.val ∈ˢ ordinalAdd b.val c.val at h
    rcases (ordinal_natural a.property).trichotomy (ordinal_natural b.property) with hab | e | hba
    · exact hab
    · rw [e] at h
      exact (not_mem_self _ h).elim
    · have hsub := ordinalAdd_mono_left (ordinal_natural b.property) (ordinal_natural a.property)
        (ordinal_natural c.property) ((ordinal_natural a.property).subset_of_mem hba)
      exact (not_mem_self _ (hsub _ h)).elim
  · exact ordinalAdd_strictMono_left_finite a.property b.property c.property

private def CrossLess (a b : Difference V) : Prop := (a.1 + b.2).val ∈ˢ (b.1 + a.2).val

private theorem crossLess_congr {a b c d : Difference V} (hab : CrossEqual a b) (hcd : CrossEqual c d) :
    CrossLess a c ↔ CrossLess b d := by
  unfold CrossEqual at hab hcd
  have hl : (a.1 + c.2) + (b.2 + d.2) = (b.1 + d.2) + (a.2 + c.2) := by
    calc
      _ = (a.1 + b.2) + (c.2 + d.2) := by simp only [magnitude_add_comm, magnitude_add_left_comm]
      _ = (b.1 + d.2) + (a.2 + c.2) := by rw [hab]; simp only [magnitude_add_comm,
        magnitude_add_left_comm]
  have hr : (c.1 + a.2) + (b.2 + d.2) = (d.1 + b.2) + (a.2 + c.2) := by
    calc
      _ = (c.1 + d.2) + (a.2 + b.2) := by simp only [magnitude_add_comm, magnitude_add_left_comm]
      _ = (d.1 + b.2) + (a.2 + c.2) := by rw [hcd]; simp only [magnitude_add_comm,
        magnitude_add_left_comm]
  unfold CrossLess
  exact (magnitude_add_mem_iff (a.1 + c.2) (c.1 + a.2) (b.2 + d.2)).symm.trans
    (by rw [hl, hr, magnitude_add_mem_iff])

private theorem normalize_lt_iff (a b : Difference V) :
    IntegerOrdinalLT (normalize a) (normalize b) ↔ CrossLess a b :=
  crossLess_congr (parts_normalize a) (parts_normalize b)

/-- **Source:** Jech, Chapter 4, strict order of ordinal integers, pp. 37–39.
**Statement:** Order of normalized finite-ordinal differences is strict order of their crossed sums.
**Proof:** Comparing after normalization adds and cancels the same finite ordinal on both sides.
**Formalization:** The comparison is membership between internal ordinals. -/
theorem integerOfOrdinalDifference_lt_iff {p n q m : V}
    (hp : p ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V))
    (hq : q ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V)) :
    IntegerOrdinalLT (integerOfOrdinalDifference p n) (integerOfOrdinalDifference q m) ↔
      ordinalAdd p m ∈ˢ ordinalAdd q n :=
  normalize_lt_iff (⟨p, hp⟩, ⟨n, hn⟩) (⟨q, hq⟩, ⟨m, hm⟩)

/-- **Source:** Jech, Chapter 4, ordered integer addition, pp. 37–39.
**Statement:** Adding a common right summand preserves and reflects strict order of ordinal integer codes.
**Proof:** Each crossed sum gains the positive and negative magnitudes of the third integer.
**Formalization:** Cancellation uses finite ordinal order. -/
theorem integerOrdinalAdd_lt_add_right_iff {x y z : V} (hx : x ∈ˢ integerSet) (hy : y ∈ˢ integerSet)
    (hz : z ∈ˢ integerSet) :
    IntegerOrdinalLT (integerOrdinalAdd x z) (integerOrdinalAdd y z) ↔ IntegerOrdinalLT x y := by
  let a := parts hx
  let b := parts hy
  let c := parts hz
  rw [← normalize_parts hx, ← normalize_parts hy, ← normalize_parts hz, normalize_add, normalize_add,
    normalize_lt_iff, normalize_lt_iff]
  change ((a.1 + c.1) + (b.2 + c.2)).val ∈ˢ ((b.1 + c.1) + (a.2 + c.2)).val ↔
    (a.1 + b.2).val ∈ˢ (b.1 + a.2).val
  have hl : (a.1 + c.1) + (b.2 + c.2) = (a.1 + b.2) + (c.1 + c.2) := by simp only [magnitude_add_comm,
    magnitude_add_left_comm]
  have hr : (b.1 + c.1) + (a.2 + c.2) = (b.1 + a.2) + (c.1 + c.2) := by simp only [magnitude_add_comm,
    magnitude_add_left_comm]
  rw [hl, hr, magnitude_add_mem_iff]

/-- **Source:** Jech, Chapter 4, ordered integer addition, pp. 37–39.
**Statement:** Adding a common left summand preserves and reflects strict order of ordinal integer codes.
**Proof:** Commute the summands and use cancellation on the right.
**Formalization:** All arguments are internal integer codes. -/
theorem integerOrdinalAdd_lt_add_left_iff {x y z : V} (hx : x ∈ˢ integerSet) (hy : y ∈ˢ integerSet)
    (hz : z ∈ˢ integerSet) :
    IntegerOrdinalLT (integerOrdinalAdd z x) (integerOrdinalAdd z y) ↔ IntegerOrdinalLT x y := by
  rw [integerOrdinalAdd_comm hz hx, integerOrdinalAdd_comm hz hy, integerOrdinalAdd_lt_add_right_iff hx hy hz]

/-- **Source:** Jech, Chapter 4, signed integer comparisons, pp. 37–39.
**Statement:** Negating both ordinal integers reverses their strict order.
**Proof:** The two sign exchanges interchange the crossed sums.
**Formalization:** The comparisons are in the internal linear order of tagged integers. -/
theorem integerOrdinalNeg_lt_neg_iff {x y : V} (hx : x ∈ˢ integerSet) (hy : y ∈ˢ integerSet) :
    IntegerOrdinalLT (integerOrdinalNeg x) (integerOrdinalNeg y) ↔ IntegerOrdinalLT y x := by
  let a := parts hx
  let b := parts hy
  rw [← normalize_parts hx, ← normalize_parts hy, normalize_neg, normalize_neg, normalize_lt_iff, normalize_lt_iff]
  change (a.2 + b.1).val ∈ˢ (b.2 + a.1).val ↔ (b.1 + a.2).val ∈ˢ (a.1 + b.2).val
  have hl : a.2 + b.1 = b.1 + a.2 := by simp only [magnitude_add_comm]
  have hr : b.2 + a.1 = a.1 + b.2 := by simp only [magnitude_add_comm]
  rw [hl, hr]

private theorem positive_unsigned {a : V} (ha : a ∈ˢ (omega : V)) (ha0 : a ≠ empty) :
    IntegerOrdinalLT (sumLeft empty) (sumLeft a) := by
  rw [IntegerOrdinalLT, (integerOrdinalParts_left (empty : V)).1, (integerOrdinalParts_left (empty : V)).2,
    (integerOrdinalParts_left a).1, (integerOrdinalParts_left a).2, ordinalAdd_zero, ordinalAdd_zero]
  exact (ordinal_natural ha).zero_mem_iff.mpr ha0

private theorem positive_has_unsigned_code {x : V} (hx : x ∈ˢ integerSet)
    (h : IntegerOrdinalLT (sumLeft empty) x) : ∃ a, a ∈ˢ (omega : V) ∧ a ≠ empty ∧ x = sumLeft a := by
  rcases mem_cardinalSumCarrier.mp hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · refine ⟨a, ha, ?_, rfl⟩
    intro he
    subst a
    exact integerOrdinalLT_linearOrder.irrefl
      (mem_cardinalSumCarrier.mpr (Or.inl ⟨empty, empty_mem_omega, rfl⟩)) h
  · rw [IntegerOrdinalLT, (integerOrdinalParts_left (empty : V)).1,
      (integerOrdinalParts_left (empty : V)).2, (integerOrdinalParts_right a).1, (integerOrdinalParts_right a).2,
      ordinalAdd_zero, ordinalAdd_zero_left (ordinal_natural (vsucc_mem_omega ha))] at h
    exact (not_mem_empty _ h).elim

/-- **Source:** Jech, Chapter 4, ordered integer multiplication, pp. 37–39.
**Statement:** The first-tag zero is strictly less than the first-tag unit.
**Proof:** The finite ordinal one is a nonempty positive magnitude.
**Formalization:** The comparison uses the canonical internal constants. -/
theorem integerOrdinalZero_lt_one : IntegerOrdinalLT (sumLeft (empty : V)) (sumLeft (vsucc empty)) :=
  positive_unsigned (vsucc_mem_omega empty_mem_omega) (vsucc_ne_empty _)

/-- **Source:** Jech, Chapter 4, ordered integer multiplication, pp. 37–39.
**Statement:** The product of two strictly positive ordinal integers is strictly positive.
**Proof:** Positive codes have the first tag. Their product has positive magnitude by the ordinal product theorem.
**Formalization:** The positive product is an internal finite ordinal with the first tag. -/
theorem integerOrdinalMul_pos {x y : V} (hx : x ∈ˢ integerSet) (hy : y ∈ˢ integerSet)
    (hpx : IntegerOrdinalLT (sumLeft empty) x) (hpy : IntegerOrdinalLT (sumLeft empty) y) :
    IntegerOrdinalLT (sumLeft empty) (integerOrdinalMul x y) := by
  obtain ⟨a, ha, ha0, rfl⟩ := positive_has_unsigned_code hx hpx
  obtain ⟨b, hb, hb0, rfl⟩ := positive_has_unsigned_code hy hpy
  rw [← integerOfOrdinalDifference_zero_right ha, ← integerOfOrdinalDifference_zero_right hb,
    integerOrdinalMul_differences ha empty_mem_omega hb empty_mem_omega]
  simp only [ordinalMul_zero, ordinalMul_zero_left (ordinal_natural hb), ordinalAdd_zero,
    integerOfOrdinalDifference_zero_right (ordinalMul_mem_omega ha hb)]
  exact positive_unsigned (ordinalMul_mem_omega ha hb)
    (ordinalMul_ne_zero (ordinal_natural ha) ha0 (ordinal_natural hb) hb0)

end

end Jech.Chapter04
