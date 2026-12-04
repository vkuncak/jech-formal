import Jech.Chapter05.AdjoinFieldMap

/-!
# Polynomials over a field

A polynomial has one coefficient at each natural-number index, with all
coefficients eventually zero. Polynomial multiplication sums the finitely
many terms whose two indices add to the desired index. Finite coefficient
lists give representatives, with trailing zero entries allowed.
-/

namespace Jech.Chapter05
open Lean.Grind

universe u v w

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** A polynomial is an eventually zero sequence of coefficients.
**Rationale:** Its finite coefficient descriptions do not depend on trailing zeroes.
**Formalization:** A support bound is a proposition, so it adds no data to equality. -/
structure FieldPolynomial (K : Type u) [OfNat K 0] where
  coeff : Nat → K
  bounded : ∃ n : Nat, ∀ i ≥ n, coeff i = 0

namespace FieldPolynomial

variable {K : Type u} [CommRing K]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Coefficients determine a polynomial.
**Proof idea:** The finite support witness is a proposition.
**Formalization:** Uses ordinary function extensionality and proof irrelevance for the support witness. -/
theorem ext {p q : FieldPolynomial K} (h : ∀ i, p.coeff i = q.coeff i) : p = q := by
  cases p
  cases q
  cases funext h
  rfl

private def tail (p : Nat → K) : Nat → K := fun n => p (n + 1)

private def prepend (a : K) (p : Nat → K) : Nat → K
  | 0 => a
  | n + 1 => p n

private def zshift (p : Nat → K) : Nat → K := prepend 0 p

private def conv (p q : Nat → K) : Nat → K
  | 0 => p 0 * q 0
  | n + 1 => p 0 * q (n + 1) + conv (tail p) q n

private theorem conv_zero (q : Nat → K) (n : Nat) : conv (fun _ => 0) q n = 0 := by
  induction n with
  | zero => simp [conv, Semiring.zero_mul]
  | succ n ih =>
      change (0 : K) * q (n + 1) + conv (fun _ => 0) q n = 0
      rw [ih, Semiring.zero_mul, Semiring.add_zero]

private theorem conv_add (p q r : Nat → K) (n : Nat) :
    conv (fun i => p i + q i) r n = conv p r n + conv q r n := by
  induction n generalizing p q with
  | zero => simp [conv, Semiring.right_distrib]
  | succ n ih =>
      simp only [conv, Semiring.right_distrib]
      change p 0 * r (n + 1) + q 0 * r (n + 1) + conv (fun i => tail p i + tail q i) r n = _
      rw [ih (tail p) (tail q)]
      grind

private theorem conv_scale (a : K) (p q : Nat → K) (n : Nat) :
    conv (fun i => a * p i) q n = a * conv p q n := by
  induction n generalizing p with
  | zero => simp [conv, Semiring.mul_assoc]
  | succ n ih =>
      simp only [conv, Semiring.mul_assoc, Semiring.left_distrib]
      change a * (p 0 * q (n + 1)) + conv (fun i => a * tail p i) q n = _
      rw [ih (tail p)]

private theorem conv_zshift (p q : Nat → K) (n : Nat) :
    conv (zshift p) q n = zshift (conv p q) n := by
  cases n
  · exact Semiring.zero_mul _
  · change (0 : K) * q (_ + 1) + conv p q _ = conv p q _
    grind

private theorem conv_head_last (p q : Nat → K) (n : Nat) :
    conv p q (n + 1) = p (n + 1) * q 0 + conv p (tail q) n := by
  induction n generalizing p with
  | zero => simp only [conv, tail]; rw [Semiring.add_comm]
  | succ n ih =>
      rw [conv.eq_2 p q (n + 1), ih (tail p), conv.eq_2 p (tail q) n]
      change p 0 * q (n + 1 + 1) + (p (n + 1 + 1) * q 0 + conv (tail p) (tail q) n) =
        p (n + 1 + 1) * q 0 + (p 0 * q (n + 1 + 1) + conv (tail p) (tail q) n)
      grind

private theorem conv_comm (p q : Nat → K) (n : Nat) : conv p q n = conv q p n := by
  induction n generalizing p q with
  | zero => exact CommSemiring.mul_comm _ _
  | succ n ih =>
      rw [conv, conv_head_last, ih (tail p) q, CommSemiring.mul_comm (p 0)]

private theorem conv_decompose (p q : Nat → K) :
    conv p q = fun i => p 0 * q i + zshift (conv (tail p) q) i := by
  funext i
  cases i
  · exact (Semiring.add_zero _).symm
  · rfl

private theorem conv_assoc (p q r : Nat → K) (n : Nat) :
    conv (conv p q) r n = conv p (conv q r) n := by
  induction n generalizing p with
  | zero => exact Semiring.mul_assoc _ _ _
  | succ n ih =>
      rw [conv_decompose p q, conv_add, conv_scale, conv_zshift]
      change p 0 * conv q r (n + 1) + conv (conv (tail p) q) r n =
        p 0 * conv q r (n + 1) + conv (tail p) (conv q r) n
      rw [ih (tail p)]

private theorem conv_bound (p q : Nat → K) {a b : Nat}
    (hp : ∀ i ≥ a, p i = 0) (hq : ∀ i ≥ b, q i = 0) :
    ∀ n ≥ a + b, conv p q n = 0 := by
  induction a generalizing p with
  | zero =>
      have he : p = fun _ => 0 := funext fun i => hp i (Nat.zero_le i)
      intro n _
      rw [he, conv_zero]
  | succ a ih =>
      intro n hn
      cases n with
      | zero => omega
      | succ n =>
          rw [conv, hq _ (by omega), Semiring.mul_zero]
          rw [ih (tail p) (fun i hi => hp (i + 1) (by omega)) n (by omega)]
          exact Semiring.add_zero _

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** A constant polynomial has its indicated constant term and zero higher terms.
**Rationale:** Constants give the canonical copy of the base ring.
**Formalization:** Only index zero can carry the given value. -/
def C (a : K) : FieldPolynomial K :=
  ⟨prepend a (fun _ => 0), ⟨1, fun i hi => match i with
    | 0 => absurd hi (by decide)
    | _ + 1 => rfl⟩⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** The variable has coefficient one in degree one and zero elsewhere.
**Rationale:** Multiplication by the variable shifts the coefficient sequence.
**Formalization:** The coefficient sequence is the unit constant shifted by one index. -/
def X : FieldPolynomial K :=
  ⟨zshift (C (1 : K)).coeff, ⟨2, fun i hi => match i with
    | 0 => absurd hi (by decide)
    | 1 => absurd hi (by decide)
    | _ + 2 => rfl⟩⟩

private def addPoly (p q : FieldPolynomial K) : FieldPolynomial K :=
  ⟨fun i => p.coeff i + q.coeff i, by
    obtain ⟨a, ha⟩ := p.bounded
    obtain ⟨b, hb⟩ := q.bounded
    exact ⟨a + b, fun _ hi => by rw [ha _ (by omega), hb _ (by omega), Semiring.add_zero]⟩⟩

private def mulPoly (p q : FieldPolynomial K) : FieldPolynomial K :=
  ⟨conv p.coeff q.coeff, by
    obtain ⟨a, ha⟩ := p.bounded
    obtain ⟨b, hb⟩ := q.bounded
    exact ⟨a + b, conv_bound _ _ ha hb⟩⟩

private def negPoly (p : FieldPolynomial K) : FieldPolynomial K :=
  ⟨fun i => -p.coeff i, by
    obtain ⟨a, ha⟩ := p.bounded
    exact ⟨a, fun i hi => by rw [ha i hi]; grind⟩⟩

private def polyPow (p : FieldPolynomial K) : Nat → FieldPolynomial K
  | 0 => C 1
  | n + 1 => mulPoly (polyPow p n) p

private theorem conv_const (a : K) (p : Nat → K) (n : Nat) :
    conv (C a).coeff p n = a * p n := by
  cases n
  · rfl
  · change a * p (_ + 1) + conv (fun _ => 0) p _ = a * p (_ + 1)
    rw [conv_zero, Semiring.add_zero]

attribute [local instance] Semiring.natCast Ring.intCast

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** Polynomials form a commutative ring with pointwise addition and convolution product.
**Rationale:** Convolution enforces the exponents' addition rule.
**Formalization:** The operations use the finite support proofs attached to their coefficient functions. -/
private instance instCommRing : CommRing (FieldPolynomial K) where
  add := addPoly
  mul := mulPoly
  neg := negPoly
  sub p q := addPoly p (negPoly q)
  natCast := ⟨fun n => C (n : K)⟩
  intCast := ⟨fun n => C (n : K)⟩
  ofNat := fun n => ⟨C (OfNat.ofNat n : K)⟩
  nsmul := ⟨fun n p => mulPoly (C (n : K)) p⟩
  zsmul := ⟨fun n p => mulPoly (C (n : K)) p⟩
  npow := ⟨polyPow⟩
  add_zero p := ext fun i => by
    cases i <;> exact Semiring.add_zero _
  add_comm p q := ext fun _ => Semiring.add_comm _ _
  add_assoc p q r := ext fun _ => Semiring.add_assoc _ _ _
  mul_assoc p q r := ext (conv_assoc p.coeff q.coeff r.coeff)
  mul_comm p q := ext (conv_comm p.coeff q.coeff)
  mul_one p := ext fun i =>
    (conv_comm p.coeff (C 1).coeff i).trans ((conv_const 1 p.coeff i).trans (Semiring.one_mul _))
  left_distrib p q r := ext fun i => by
    change conv p.coeff (fun j => q.coeff j + r.coeff j) i =
      conv p.coeff q.coeff i + conv p.coeff r.coeff i
    rw [conv_comm p.coeff, conv_add, conv_comm q.coeff, conv_comm r.coeff]
  one_mul p := ext fun i => (conv_const 1 p.coeff i).trans (Semiring.one_mul _)
  right_distrib p q r := ext (conv_add p.coeff q.coeff r.coeff)
  zero_mul p := ext fun i => by
    cases i
    · exact Semiring.zero_mul _
    · exact (conv_const 0 p.coeff (_ + 1)).trans (Semiring.zero_mul _)
  mul_zero p := ext fun i => by
    cases i
    · exact Semiring.mul_zero _
    · exact (conv_comm p.coeff (C 0).coeff (_ + 1)).trans
        ((conv_const 0 p.coeff (_ + 1)).trans (Semiring.zero_mul _))
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := ext fun i => by
    cases i with
    | zero => exact Semiring.ofNat_succ n
    | succ _ => exact (Semiring.add_zero _).symm
  ofNat_eq_natCast n := congrArg C (Semiring.ofNat_eq_natCast n)
  neg_add_cancel p := ext fun i => by
    cases i <;> exact Ring.neg_add_cancel _
  sub_eq_add_neg _ _ := rfl
  neg_zsmul n p := ext fun i => by
    change conv (C ((-n : Int) : K)).coeff p.coeff i = -conv (C (n : K)).coeff p.coeff i
    rw [conv_const, conv_const, Ring.intCast_neg]
    grind
  zsmul_natCast_eq_nsmul n p := congrArg (fun a : K => mulPoly (C a) p) ((Ring.intCast_ofNat n).trans (Semiring.ofNat_eq_natCast n))
  intCast_ofNat n := congrArg C (Ring.intCast_ofNat n)
  intCast_neg n := ext fun i => by
    cases i with
    | zero => exact Ring.intCast_neg n
    | succ _ => change (0 : K) = -0; grind


/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Every coefficient of the zero polynomial is zero.
**Proof idea:** The zero polynomial is the constant zero.
**Formalization:** The natural-number cast at zero is the constant polynomial at zero. -/
@[simp] theorem coeff_zero (i : Nat) : (0 : FieldPolynomial K).coeff i = 0 := by
  cases i <;> rfl

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Polynomial addition adds corresponding coefficients.
**Proof idea:** Unfold the coefficientwise construction.
**Formalization:** This is a definitional equality of coefficients at every natural index. -/
@[simp] theorem coeff_add (p q : FieldPolynomial K) (i : Nat) :
    (p + q).coeff i = p.coeff i + q.coeff i := rfl

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Polynomial negation negates each coefficient.
**Proof idea:** Unfold the coefficientwise construction.
**Formalization:** This is a definitional equality of coefficients at every natural index. -/
@[simp] theorem coeff_neg (p : FieldPolynomial K) (i : Nat) :
    (-p).coeff i = -p.coeff i := rfl

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The degree-zero coefficient of a constant polynomial is its defining constant.
**Proof idea:** Evaluate the coefficient sequence at zero.
**Formalization:** No field hypothesis beyond a commutative ring is needed. -/
@[simp] theorem coeff_C_zero (a : K) : (C a).coeff 0 = a := rfl

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The positive-degree coefficients of a constant polynomial vanish.
**Proof idea:** All terms after the constant term were set to zero.
**Formalization:** The successor form avoids a separate positive-index proof. -/
@[simp] theorem coeff_C_succ (a : K) (i : Nat) : (C a).coeff (i + 1) = 0 := rfl

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Multiplying by a constant scales every coefficient.
**Proof idea:** Only one term of the convolution can contribute.
**Formalization:** The convolution recurrence eliminates the tail of the constant polynomial. -/
@[simp] theorem coeff_C_mul (a : K) (p : FieldPolynomial K) (i : Nat) :
    (C a * p).coeff i = a * p.coeff i :=
  conv_const a p.coeff i

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The variable has constant coefficient zero.
**Proof idea:** Its coefficient sequence starts with zero.
**Formalization:** This reads the initial zero before the shifted unit constant. -/
@[simp] theorem coeff_X_zero : (X : FieldPolynomial K).coeff 0 = 0 := rfl

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The variable has first-degree coefficient one.
**Proof idea:** Its shifted coefficient sequence has one at the next index.
**Formalization:** Index one is the zero index of the shifted unit constant. -/
@[simp] theorem coeff_X_one : (X : FieldPolynomial K).coeff 1 = 1 := rfl

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Coefficients of the variable beyond degree one vanish.
**Proof idea:** Its remaining coefficient sequence consists of zeroes.
**Formalization:** The index form covers all degrees greater than one. -/
@[simp] theorem coeff_X_two_add (i : Nat) : (X : FieldPolynomial K).coeff (i + 2) = 0 := rfl

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The variable has precisely a unit first-degree coefficient.
**Proof idea:** Split the coefficient index into zero, one, and larger indices.
**Formalization:** The conditional formula works without a lower bound on the index. -/
theorem coeff_X (i : Nat) : (X : FieldPolynomial K).coeff i = if i = 1 then 1 else 0 := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | i + 2 => simp [coeff_X_two_add]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Multiplication by the variable makes the constant coefficient zero.
**Proof idea:** The constant convolution term contains the zero constant of the variable.
**Formalization:** Only the factors’ constant terms occur at index zero. -/
@[simp] theorem coeff_X_mul_zero (p : FieldPolynomial K) :
    (X * p).coeff 0 = 0 := Semiring.zero_mul _

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Multiplication by the variable shifts each coefficient one index higher.
**Proof idea:** The only contributing term is the product by its first-degree coefficient.
**Formalization:** The coefficient at the successor index recovers the original index. -/
@[simp] theorem coeff_X_mul_succ (p : FieldPolynomial K) (i : Nat) :
    (X * p).coeff (i + 1) = p.coeff i := by
  change (0 : K) * p.coeff (i + 1) + conv (C 1).coeff p.coeff i = p.coeff i
  rw [conv_const]
  grind

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The constant-polynomial map preserves the commutative-ring operations.
**Proof idea:** For multiplication only the two degree-zero coefficients can contribute.
**Formalization:** Uses the same five preservation laws as maps of fields. -/
theorem C_isFieldMap : FieldMap (C (K := K)) where
  map_zero := rfl
  map_one := rfl
  map_add a b := ext fun i => by cases i <;> simp [Semiring.add_zero]
  map_mul a b := ext fun i => by cases i <;> simp [Semiring.mul_zero]
  map_neg a := ext fun i => by cases i <;> simp; grind

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Constant zero is the zero polynomial.
**Proof idea:** The polynomial ring uses the constant embedding to cast numerals.
**Formalization:** Equality follows definitionally from the numeral convention. -/
@[simp] theorem C_zero : C (0 : K) = 0 := rfl

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Constant one is the unit polynomial.
**Proof idea:** The polynomial ring uses the constant embedding to cast numerals.
**Formalization:** Equality follows definitionally from the numeral convention. -/
@[simp] theorem C_one : C (1 : K) = 1 := rfl

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The sum of two constant polynomials is constant.
**Proof idea:** Apply the addition law for the constant embedding.
**Formalization:** Both constants may have arbitrary values in the base ring. -/
theorem C_add (a b : K) : C (a + b) = C a + C b := C_isFieldMap.map_add a b

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The product of two constant polynomials is constant.
**Proof idea:** Apply the multiplication law for the constant embedding.
**Formalization:** The statement uses the previously defined convolution product. -/
theorem C_mul (a b : K) : C (a * b) = C a * C b := C_isFieldMap.map_mul a b

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The negation of a constant polynomial is constant.
**Proof idea:** Apply the negation law for the constant embedding.
**Formalization:** Negation in the coefficient ring is transported by the same constant map. -/
theorem C_neg (a : K) : C (-a) = -C a := C_isFieldMap.map_neg a

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** Horner construction of a polynomial from a finite coefficient list.
**Rationale:** Every finitely supported polynomial has such a list.
**Formalization:** The list begins with the coefficient of degree zero. -/
def ofList : List K → FieldPolynomial K
  | [] => 0
  | a :: l => C a + X * ofList l

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The empty list represents the zero polynomial.
**Proof idea:** This is the base of Horner construction.
**Formalization:** The polynomial ring zero supplies the empty-list value. -/
@[simp] theorem ofList_nil : ofList ([] : List K) = 0 := rfl

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** A list head is the constant and its tail is multiplied by the variable.
**Proof idea:** This is the recursive step of Horner construction.
**Formalization:** The multiplication is the actual polynomial product by the variable. -/
theorem ofList_cons (a : K) (l : List K) : ofList (a :: l) = C a + X * ofList l := rfl

private def listCoeffs (p : Nat → K) : Nat → List K
  | 0 => []
  | n + 1 => p 0 :: listCoeffs (tail p) n

private theorem ofList_listCoeffs (p : Nat → K) (n : Nat) (h : ∀ i ≥ n, p i = 0) :
    (ofList (listCoeffs p n)).coeff = p := by
  funext i
  induction n generalizing p i with
  | zero => exact (coeff_zero i).trans (h i (Nat.zero_le _)).symm
  | succ n ih =>
      cases i with
      | zero => simp [listCoeffs, ofList, Semiring.add_zero]
      | succ i =>
          simp only [listCoeffs, ofList, coeff_add, coeff_C_succ, coeff_X_mul_succ]
          rw [Semiring.add_comm, Semiring.add_zero]
          exact ih (tail p) (fun j hj => h (j + 1) (by omega)) i

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Every polynomial is represented by a finite coefficient list.
**Proof idea:** Choose a bound on the support and list the coefficients below it.
**Formalization:** The list need not be minimal, so trailing zeroes may remain. -/
theorem ofList_surjective : Function.Surjective (ofList (K := K)) := by
  intro p
  obtain ⟨n, hn⟩ := p.bounded
  exact ⟨listCoeffs p.coeff n, ext (congrFun (ofList_listCoeffs p.coeff n hn))⟩


section Evaluation

variable {L : Type v} [CommRing L] {f : K → L} (x : L)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** Evaluate a finite coefficient list by Horner recursion after mapping its coefficients.
**Rationale:** The recursion computes the value at the image of the variable.
**Formalization:** This recursion is defined on ordinary finite lists of coefficients. -/
def listEvalMap (f : K → L) (x : L) : List K → L
  | [] => 0
  | a :: l => f a + x * listEvalMap f x l

private def evalN (f : K → L) (x : L) (p : Nat → K) : Nat → L
  | 0 => 0
  | n + 1 => f (p 0) + x * evalN f x (tail p) n

private theorem evalN_congr_zero (hf : FieldMap f) (p : Nat → K)
    (hp : ∀ i, p i = 0) (n : Nat) : evalN f x p n = 0 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
      rw [evalN, hp 0, hf.map_zero, ih (tail p) (fun i => hp (i + 1))]
      grind

private theorem evalN_stable (hf : FieldMap f) (p : Nat → K) (n m : Nat)
    (hp : ∀ i ≥ n, p i = 0) (hnm : n ≤ m) : evalN f x p n = evalN f x p m := by
  induction n generalizing p m with
  | zero =>
      exact (evalN_congr_zero x hf p (fun i => hp i (Nat.zero_le _)) m).symm
  | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
          rw [evalN, evalN, ih (tail p) m (fun i hi => hp (i + 1) (by omega)) (by omega)]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** Evaluate an eventually zero polynomial after applying the coefficient map.
**Rationale:** Horner evaluation uses finitely many coefficients, through a chosen support bound.
**Formalization:** The value is independent of the chosen bound for a map preserving the ring operations. -/
noncomputable def evalMap (f : K → L) (x : L) (p : FieldPolynomial K) : L :=
  evalN f x p.coeff (Classical.choose p.bounded)

private theorem evalMap_at_bound (hf : FieldMap f) (p : FieldPolynomial K) (n : Nat)
    (hp : ∀ i ≥ n, p.coeff i = 0) :
    evalMap f x p = evalN f x p.coeff n := by
  unfold evalMap
  rcases Nat.le_total (Classical.choose p.bounded) n with h | h
  · exact evalN_stable x hf p.coeff _ _ (Classical.choose_spec p.bounded) h
  · exact (evalN_stable x hf p.coeff _ _ hp h).symm

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Evaluating a constant polynomial returns the image of the constant.
**Proof idea:** Its only contributing coefficient is the zeroth coefficient.
**Formalization:** The support bound one also works for the zero constant. -/
@[simp] theorem evalMap_C (hf : FieldMap f) (a : K) : evalMap f x (C a) = f a := by
  rw [evalMap_at_bound x hf (C a) 1 (fun i hi => by cases i with
    | zero => omega
    | succ _ => rfl)]
  change f a + x * 0 = f a
  grind

private theorem evalN_add (hf : FieldMap f) (p q : Nat → K) (n : Nat) :
    evalN f x (fun i => p i + q i) n = evalN f x p n + evalN f x q n := by
  induction n generalizing p q with
  | zero => exact (Semiring.add_zero (0 : L)).symm
  | succ n ih =>
      simp only [evalN, hf.map_add]
      change f (p 0) + f (q 0) + x * evalN f x (fun i => tail p i + tail q i) n = _
      rw [ih (tail p) (tail q)]
      grind

private theorem evalMap_add (hf : FieldMap f) (p q : FieldPolynomial K) :
    evalMap f x (p + q) = evalMap f x p + evalMap f x q := by
  obtain ⟨a, ha⟩ := p.bounded
  obtain ⟨b, hb⟩ := q.bounded
  have hp : ∀ i ≥ a + b, p.coeff i = 0 := fun i hi => ha i (by omega)
  have hq : ∀ i ≥ a + b, q.coeff i = 0 := fun i hi => hb i (by omega)
  have hs : ∀ i ≥ a + b, (p + q).coeff i = 0 := by
    intro i hi
    rw [coeff_add, hp i hi, hq i hi, Semiring.add_zero]
  rw [evalMap_at_bound x hf _ _ hs, evalMap_at_bound x hf _ _ hp, evalMap_at_bound x hf _ _ hq]
  exact evalN_add x hf p.coeff q.coeff _

private theorem evalN_scale (hf : FieldMap f) (a : K) (p : Nat → K) (n : Nat) :
    evalN f x (fun i => a * p i) n = f a * evalN f x p n := by
  induction n generalizing p with
  | zero => exact (Semiring.mul_zero (f a)).symm
  | succ n ih =>
      simp only [evalN, hf.map_mul]
      change f a * f (p 0) + x * evalN f x (fun i => a * tail p i) n = _
      rw [ih (tail p)]
      grind

private theorem evalMap_C_mul (hf : FieldMap f) (a : K) (p : FieldPolynomial K) :
    evalMap f x (C a * p) = f a * evalMap f x p := by
  obtain ⟨n, hn⟩ := p.bounded
  have hc : ∀ i ≥ n, (C a * p).coeff i = 0 := by
    intro i hi
    rw [coeff_C_mul, hn i hi, Semiring.mul_zero]
  rw [evalMap_at_bound x hf _ _ hc, evalMap_at_bound x hf _ _ hn]
  have he : (C a * p).coeff = fun i => a * p.coeff i := funext (coeff_C_mul a p)
  rw [he, evalN_scale x hf]

private theorem evalMap_X_mul (hf : FieldMap f) (p : FieldPolynomial K) :
    evalMap f x (X * p) = x * evalMap f x p := by
  obtain ⟨n, hn⟩ := p.bounded
  have hc : ∀ i ≥ n + 1, (X * p).coeff i = 0 := by
    intro i hi
    cases i with
    | zero => exact coeff_X_mul_zero p
    | succ i => rw [coeff_X_mul_succ, hn i (by omega)]
  rw [evalMap_at_bound x hf _ _ hc, evalMap_at_bound x hf _ _ hn, evalN, coeff_X_mul_zero, hf.map_zero]
  have he : tail (X * p).coeff = p.coeff := funext (coeff_X_mul_succ p)
  rw [he, Semiring.add_comm, Semiring.add_zero]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Evaluating the variable returns the chosen evaluation point.
**Proof idea:** Apply the variable shift rule to the unit polynomial.
**Formalization:** The proof uses preservation of the coefficient-ring unit. -/
@[simp] theorem evalMap_X (hf : FieldMap f) : evalMap f x X = x := by
  calc
    evalMap f x X = evalMap f x (X * 1) := by rw [Semiring.mul_one]
    _ = x := by rw [evalMap_X_mul x hf, ← C_one, evalMap_C x hf, hf.map_one, Semiring.mul_one]

private theorem evalMap_mul (hf : FieldMap f) (p q : FieldPolynomial K) :
    evalMap f x (p * q) = evalMap f x p * evalMap f x q := by
  obtain ⟨l, rfl⟩ := ofList_surjective p
  induction l with
  | nil =>
      rw [ofList_nil, Semiring.zero_mul, ← C_zero, evalMap_C x hf, hf.map_zero, Semiring.zero_mul]
  | cons a l ih =>
      rw [ofList_cons, Semiring.right_distrib, Semiring.mul_assoc, evalMap_add x hf,
        evalMap_C_mul x hf, evalMap_X_mul x hf, ih, evalMap_add x hf, evalMap_C x hf,
        evalMap_X_mul x hf]
      grind

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Evaluation preserves all ring operations when the coefficient map does.
**Proof idea:** Use the coefficientwise addition law and Horner recursion for multiplication.
**Formalization:** The resulting map has target the evaluation ring. -/
theorem evalMap_isFieldMap (hf : FieldMap f) : FieldMap (evalMap f x) where
  map_zero := by rw [← C_zero, evalMap_C x hf, hf.map_zero]
  map_one := by rw [← C_one, evalMap_C x hf, hf.map_one]
  map_add := evalMap_add x hf
  map_mul := evalMap_mul x hf
  map_neg p := by
    have he := evalMap_add x hf (-p) p
    rw [Ring.neg_add_cancel, ← C_zero, evalMap_C x hf, hf.map_zero] at he
    grind

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Evaluating the polynomial represented by a list agrees with evaluating the list.
**Proof idea:** Induct on the coefficient list and use evaluation of constants and variable shifts.
**Formalization:** The statement keeps the exact input list, including any trailing zeroes. -/
theorem evalMap_ofList (hf : FieldMap f) (l : List K) :
    evalMap f x (ofList l) = listEvalMap f x l := by
  induction l with
  | nil => exact (evalMap_isFieldMap x hf).map_zero
  | cons a l ih =>
      rw [ofList_cons, evalMap_add x hf, evalMap_C x hf, evalMap_X_mul x hf, ih, listEvalMap]


/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** Transport polynomial coefficients along a ring map.
**Rationale:** An embedding of fields gives the same polynomial over the larger field.
**Formalization:** Preservation of zero keeps the original finite support bound valid. -/
def map (hf : FieldMap f) (p : FieldPolynomial K) : FieldPolynomial L :=
  ⟨fun i => f (p.coeff i), by
    obtain ⟨n, hn⟩ := p.bounded
    exact ⟨n, fun i hi => (congrArg f (hn i hi)).trans hf.map_zero⟩⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Transporting a polynomial maps each coefficient separately.
**Proof idea:** Read off the defining coefficient function.
**Formalization:** The statement includes every natural-numbered coefficient. -/
@[simp] theorem coeff_map (hf : FieldMap f) (p : FieldPolynomial K) (i : Nat) :
    (map hf p).coeff i = f (p.coeff i) := rfl

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Under an injection of the coefficient rings, the transported polynomial vanishes
exactly when the original does.
**Proof idea:** Use injectivity on the equality between each mapped coefficient and zero.
**Formalization:** The coefficient map is only assumed injective and operation preserving. -/
theorem map_eq_zero_iff (hf : FieldMap f) (hinj : Function.Injective f)
    (p : FieldPolynomial K) : map hf p = 0 ↔ p = 0 := by
  constructor
  · intro h
    refine ext fun i => hinj ?_
    rw [coeff_zero, hf.map_zero]
    exact (coeff_map hf p i).symm.trans ((congrArg (fun q => q.coeff i) h).trans (coeff_zero i))
  · rintro rfl
    exact ext fun i => by rw [coeff_map, coeff_zero, coeff_zero, hf.map_zero]

variable {M : Type w} [CommRing M] {g : L → M}

omit [CommRing K] [CommRing L] in
private theorem evalN_comp_map (y : M) (p : Nat → K) (n : Nat) :
    evalN g y (fun i => f (p i)) n = evalN (g ∘ f) y p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
      change g (f (p 0)) + y * evalN g y (fun i => f (tail p i)) n =
        g (f (p 0)) + y * evalN (g ∘ f) y (tail p) n
      rw [ih]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Evaluation after coefficient transport uses the composite map.
**Proof idea:** Horner evaluation with both maps uses the same coefficients at each step.
**Formalization:** Both evaluations use the same finite support bound. -/
theorem evalMap_map (y : M) (hg : FieldMap g) (hf : FieldMap f) (p : FieldPolynomial K) :
    evalMap g y (map hf p) = evalMap (g ∘ f) y p := by
  obtain ⟨n, hn⟩ := p.bounded
  have hm : ∀ i ≥ n, (map hf p).coeff i = 0 := fun i hi => by
    rw [coeff_map, hn i hi, hf.map_zero]
  rw [evalMap_at_bound y hg _ _ hm, evalMap_at_bound y (hg.comp hf) _ _ hn]
  exact evalN_comp_map y p.coeff n

omit [CommRing K] in
private theorem map_evalN (hf : FieldMap g) (p : Nat → K) (n : Nat) :
    g (evalN f x p n) = evalN (g ∘ f) (g x) p n := by
  induction n generalizing p with
  | zero => exact hf.map_zero
  | succ n ih => rw [evalN, hf.map_add, hf.map_mul, ih (tail p), evalN, Function.comp_apply]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** A ring map sends a polynomial value to the value at the mapped argument
under the composite coefficient map.
**Proof idea:** Map the Horner evaluation step by step.
**Formalization:** The conclusion transports both the coefficients and the value of the variable. -/
theorem map_evalMap (hg : FieldMap g) (hf : FieldMap f) (p : FieldPolynomial K) :
    g (evalMap f x p) = evalMap (g ∘ f) (g x) p := by
  obtain ⟨n, hn⟩ := p.bounded
  rw [evalMap_at_bound x hf _ _ hn, evalMap_at_bound (g x) (hg.comp hf) _ _ hn]
  exact map_evalN x hg p.coeff n

end Evaluation
end FieldPolynomial
end Jech.Chapter05
