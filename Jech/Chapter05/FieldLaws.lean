import Lean

namespace Jech.Chapter05

universe u

/-- **Source:** Jech, Chapter 5, field extensions in the algebraic-closure application, p.50.
**Definition:** The elementary operations and laws of a field on a type.
**Rationale:** A newly constructed field already has these operations, while numerals and
powers are derived by recursion.
**Formalization:** The operations here are shared by the internal carrier and its typed field view. -/
structure FieldLaws (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  neg : K → K
  inv : K → K
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_mul : ∀ a, mul zero a = zero
  add_neg : ∀ a, add a (neg a) = zero
  zero_ne_one : zero ≠ one
  inv_zero : inv zero = zero
  mul_inv_cancel : ∀ {a}, a ≠ zero → mul a (inv a) = one

namespace FieldLaws

variable {K : Type u} (L : FieldLaws K)

private theorem zero_add (a : K) : L.add L.zero a = a := by rw [L.add_comm, L.add_zero]

private theorem neg_add (a : K) : L.add (L.neg a) a = L.zero := by rw [L.add_comm, L.add_neg]

private theorem add_left_cancel {a b c : K} (h : L.add a b = L.add a c) : b = c := by
  have he := congrArg (L.add (L.neg a)) h
  rw [← L.add_assoc, ← L.add_assoc, L.neg_add, L.zero_add, L.zero_add] at he
  exact he

private theorem neg_eq_of_add_eq_zero {a b : K} (h : L.add a b = L.zero) : L.neg a = b :=
  L.add_left_cancel ((L.add_neg a).trans h.symm)

private theorem neg_neg (a : K) : L.neg (L.neg a) = a := L.neg_eq_of_add_eq_zero (L.neg_add a)

private theorem neg_zero : L.neg L.zero = L.zero := L.neg_eq_of_add_eq_zero (L.add_zero L.zero)

private theorem neg_mul (a b : K) : L.mul (L.neg a) b = L.neg (L.mul a b) := by
  symm
  apply L.neg_eq_of_add_eq_zero
  rw [L.mul_comm a b, L.mul_comm (L.neg a) b, ← L.mul_add, L.add_neg, L.mul_comm, L.zero_mul]

private theorem inverse_unique {a b c : K} (hb : L.mul a b = L.one) (hc : L.mul a c = L.one) :
    b = c := by
  calc
    b = L.mul b L.one := (L.mul_one b).symm
    _ = L.mul b (L.mul a c) := by rw [hc]
    _ = L.mul (L.mul b a) c := (L.mul_assoc b a c).symm
    _ = L.mul L.one c := by rw [L.mul_comm b a, hb]
    _ = c := by rw [L.mul_comm, L.mul_one]

private theorem inv_one : L.inv L.one = L.one :=
  L.inverse_unique (L.mul_inv_cancel L.zero_ne_one.symm) (L.mul_one L.one)

private theorem inv_inv (a : K) : L.inv (L.inv a) = a := by
  by_cases ha : a = L.zero
  · rw [ha, L.inv_zero, L.inv_zero]
  · have h := L.mul_inv_cancel ha
    have hai : L.inv a ≠ L.zero := by
      intro he
      rw [he, L.mul_comm, L.zero_mul] at h
      exact L.zero_ne_one h
    apply L.inverse_unique (L.mul_inv_cancel hai)
    rw [L.mul_comm, h]

private def natural : Nat → K
  | 0 => L.zero
  | n + 1 => L.add (natural n) L.one

private theorem natural_one : L.natural 1 = L.one := L.zero_add L.one

private def integer : Int → K
  | .ofNat n => L.natural n
  | .negSucc n => L.neg (L.natural (n + 1))

private theorem integer_neg (n : Int) : L.integer (-n) = L.neg (L.integer n) := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact L.neg_zero.symm
    | succ n => rfl
  | negSucc n => exact (L.neg_neg _).symm

private def naturalPower (a : K) : Nat → K
  | 0 => L.one
  | n + 1 => L.mul (naturalPower a n) a

private def integerPower (a : K) : Int → K
  | .ofNat n => L.naturalPower a n
  | .negSucc n => L.inv (L.naturalPower a (n + 1))

private theorem integerPower_neg (a : K) (n : Int) :
    L.integerPower a (-n) = L.inv (L.integerPower a n) := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact L.inv_one.symm
    | succ n => rfl
  | negSucc n => exact (L.inv_inv _).symm

/-- **Source:** Jech, Chapter 5, field-extension algebra, p.50.
**Definition:** The typed field view on the given operations.
**Rationale:** Natural numerals and powers are their finite recursions, and negative integers
and powers use negation and reciprocal.
**Formalization:** This is the algebraic interface provided by Lean itself. -/
@[implicit_reducible] def toField : Lean.Grind.Field K where
  add := L.add
  mul := L.mul
  neg := L.neg
  sub a b := L.add a (L.neg b)
  inv := L.inv
  div a b := L.mul a (L.inv b)
  natCast := ⟨L.natural⟩
  ofNat n := ⟨L.natural n⟩
  nsmul := ⟨fun n a => L.mul (L.natural n) a⟩
  npow := ⟨L.naturalPower⟩
  intCast := ⟨L.integer⟩
  zsmul := ⟨fun n a => L.mul (L.integer n) a⟩
  zpow := ⟨L.integerPower⟩
  add_zero := L.add_zero
  add_comm := L.add_comm
  add_assoc := L.add_assoc
  mul_assoc := L.mul_assoc
  mul_one a := by change L.mul a (L.natural 1) = a; rw [L.natural_one, L.mul_one]
  one_mul a := by change L.mul (L.natural 1) a = a; rw [L.natural_one, L.mul_comm, L.mul_one]
  mul_comm := L.mul_comm
  left_distrib := L.mul_add
  right_distrib a b c := by
    change L.mul (L.add a b) c = L.add (L.mul a c) (L.mul b c)
    rw [L.mul_comm (L.add a b) c, L.mul_add, L.mul_comm c a, L.mul_comm c b]
  zero_mul := L.zero_mul
  mul_zero a := by change L.mul a L.zero = L.zero; rw [L.mul_comm, L.zero_mul]
  pow_zero _ := L.natural_one.symm
  pow_succ _ _ := rfl
  ofNat_succ n := by change L.add (L.natural n) L.one = L.add (L.natural n) (L.natural 1); rw [L.natural_one]
  ofNat_eq_natCast _ := rfl
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel := L.neg_add
  sub_eq_add_neg _ _ := rfl
  neg_zsmul n a := by change L.mul (L.integer (-n)) a = L.neg (L.mul (L.integer n) a); rw [L.integer_neg, L.neg_mul]
  zsmul_natCast_eq_nsmul _ _ := rfl
  intCast_ofNat _ := rfl
  intCast_neg := L.integer_neg
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := by change L.zero ≠ L.natural 1; rw [L.natural_one]; exact L.zero_ne_one
  inv_zero := L.inv_zero
  mul_inv_cancel h := (L.mul_inv_cancel h).trans L.natural_one.symm
  zpow_zero _ := L.natural_one.symm
  zpow_succ _ _ := rfl
  zpow_neg := L.integerPower_neg

/-- **Source:** Jech, Chapter 5, constants of a field extension, p.50.
**Statement:** The unit in the typed view is the chosen unit.
**Proof:** The numeral one is obtained by adding the unit to zero.
**Formalization:** This identifies the typed numeral with the original unit. -/
theorem toField_one : @OfNat.ofNat K 1 (L.toField.toSemiring.ofNat 1) = L.one := L.natural_one

end FieldLaws

end Jech.Chapter05
