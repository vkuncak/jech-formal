import Jech.Chapter05.FieldPolynomialRing

/-!
# Polynomial division over a field

A polynomial has a least bound on the indices of its nonzero
coefficients. Above this bound every coefficient vanishes. If both
factors are nonzero, their top coefficients multiply to the top
coefficient of the product.

To divide by a nonzero polynomial, cancel the highest term with
a suitable scalar multiple of a shifted copy of the divisor, then
repeat. The same division argument proves Bézout's identity and
the basic minimal-polynomial property.
-/

namespace Jech.Chapter05.FieldPolynomial

open Lean.Grind

universe u v
variable {K : Type u} [Field K]

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Statement:** A nonempty predicate on natural numbers has a least witness.
**Proof idea:** Use strong induction on any witness.
**Formalization:** The induction bound and the resulting witness are ordinary natural numbers. -/
theorem exists_leastNat {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  classical
  obtain ⟨n, hn⟩ := h
  suffices ∀ k, P k → ∃ m, P m ∧ ∀ l, P l → m ≤ l from this n hn
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases hs : ∃ l, l < k ∧ P l
    · obtain ⟨l, hlt, hl⟩ := hs
      exact ih l hlt hl
    · exact ⟨k, hk, fun l hl => Nat.le_of_not_gt fun hlt => hs ⟨l, hlt, hl⟩⟩

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Definition:** The size of a polynomial is the least bound on its support.
**Rationale:** This is zero for the zero polynomial and one more than the
degree otherwise.
**Formalization:** Uses the finite support witness attached to the polynomial. -/
noncomputable def size (p : FieldPolynomial K) : Nat :=
  Classical.choose (exists_leastNat p.bounded)

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Statement:** A bound on polynomial size means precisely that all coefficients
at or above it vanish.
**Proof idea:** Use the defining minimality of the size.
**Formalization:** All indices are zero-based. -/
theorem size_le_iff {p : FieldPolynomial K} {n : Nat} :
    p.size ≤ n ↔ ∀ i ≥ n, p.coeff i = 0 := by
  have h := Classical.choose_spec (exists_leastNat p.bounded)
  exact ⟨fun hn i hi => h.1 i (Nat.le_trans hn hi), h.2 n⟩

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Statement:** Coefficients at or above the size of a polynomial vanish.
**Proof idea:** Apply the support bound to the size itself.
**Formalization:** The statement is valid for the zero polynomial too. -/
theorem coeff_eq_zero_of_size_le {p : FieldPolynomial K} {n : Nat}
    (h : p.size ≤ n) : p.coeff n = 0 :=
  size_le_iff.mp (Nat.le_refl p.size) n h

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Statement:** Only the zero polynomial has size zero.
**Proof idea:** The size-zero bound forces all coefficients to vanish.
**Formalization:** Polynomial equality is extensional in the coefficient function. -/
theorem size_eq_zero_iff {p : FieldPolynomial K} : p.size = 0 ↔ p = 0 := by
  constructor
  · intro h
    apply ext
    intro n
    rw [coeff_zero, coeff_eq_zero_of_size_le (by omega : p.size ≤ n)]
  · rintro rfl
    exact Nat.eq_zero_of_le_zero (size_le_iff.mpr fun i _ => coeff_zero i)

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Statement:** The top coefficient of a nonzero polynomial is nonzero.
**Proof idea:** A zero coefficient there would improve the support bound.
**Formalization:** The index is the predecessor of the size, so nonzeroness is required. -/
theorem top_ne_zero {p : FieldPolynomial K} (hp : p ≠ 0) :
    p.coeff (p.size - 1) ≠ 0 := by
  intro hz
  have hpos : 0 < p.size := Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp hp)
  have h : p.size ≤ p.size - 1 := size_le_iff.mpr fun i hi => by
    by_cases he : i = p.size - 1
    · simpa only [he] using hz
    · exact coeff_eq_zero_of_size_le (by omega)
  omega

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Statement:** Constant polynomials have size at most one.
**Proof idea:** Their coefficients at positive indices vanish.
**Formalization:** The constant zero polynomial has size zero. -/
theorem size_C_le_one (a : K) : (C a).size ≤ 1 := by
  apply size_le_iff.mpr
  intro i hi
  cases i with
  | zero => omega
  | succ i => exact coeff_C_succ a i

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Statement:** A polynomial of size at most one equals its constant term.
**Proof idea:** All positive coefficients are zero.
**Formalization:** Includes the zero polynomial as the constant polynomial at zero. -/
theorem eq_C_of_size_le_one {p : FieldPolynomial K} (h : p.size ≤ 1) :
    p = C (p.coeff 0) := by
  apply ext
  intro n
  cases n with
  | zero => rw [coeff_C_zero]
  | succ n =>
    rw [coeff_C_succ, coeff_eq_zero_of_size_le (by omega : p.size ≤ n + 1)]

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Statement:** The indeterminate has size two.
**Proof idea:** Its sole nonzero coefficient is at index one.
**Formalization:** Nontriviality of the coefficient field makes the coefficient one nonzero. -/
theorem size_X : (X : FieldPolynomial K).size = 2 := by
  apply Nat.le_antisymm
  · apply size_le_iff.mpr
    intro n hn
    rw [coeff_X]
    simp [show n ≠ 1 by omega]
  · apply Classical.byContradiction
    intro h
    have hz : (X : FieldPolynomial K).coeff 1 = 0 :=
      coeff_eq_zero_of_size_le (by omega)
    rw [coeff_X, ite_eq_left rfl] at hz
    exact Field.zero_ne_one hz.symm

private theorem coeff_sub (p q : FieldPolynomial K) (i : Nat) :
    (p - q).coeff i = p.coeff i - q.coeff i := by
  simp only [Ring.sub_eq_add_neg, coeff_add, coeff_neg]

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Statement:** The constant polynomial one has size one.
**Proof idea:** Its constant coefficient is nonzero and all others vanish.
**Formalization:** The units at the base and polynomial levels are related by the constant-polynomial map. -/
theorem size_one : (1 : FieldPolynomial K).size = 1 := by
  have hle : (1 : FieldPolynomial K).size ≤ 1 := by rw [← C_one]; exact size_C_le_one 1
  have hne : (1 : FieldPolynomial K) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : FieldPolynomial K => p.coeff 0) h
    rw [← C_one, coeff_C_zero, coeff_zero] at hc
    exact Field.zero_ne_one hc.symm
  have hpos : 0 < (1 : FieldPolynomial K).size :=
    Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp hne)
  omega

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Statement:** The factor $X-C(a)$ has size two, regardless of the root.
**Proof idea:** Subtracting a constant leaves the leading term unchanged.
**Formalization:** The coefficient at index one stays equal to the field unit. -/
theorem size_X_sub_C (a : K) : (X - C a).size = 2 := by
  have hx : (X : FieldPolynomial K).size ≤ 2 := Nat.le_of_eq size_X
  have hc := size_C_le_one a
  apply Nat.le_antisymm
  · apply size_le_iff.mpr
    intro n hn
    rw [coeff_sub, coeff_eq_zero_of_size_le (by omega : (X : FieldPolynomial K).size ≤ n),
      coeff_eq_zero_of_size_le (by omega : (C a).size ≤ n)]
    grind
  · apply Classical.byContradiction
    intro hn
    have hz := coeff_eq_zero_of_size_le (p := X - C a) (n := 1) (by omega)
    rw [coeff_sub, coeff_X_one, coeff_C_succ] at hz
    have he : (1 : K) = 0 := by grind
    exact Field.zero_ne_one he.symm

private def tail (p : FieldPolynomial K) : FieldPolynomial K where
  coeff i := p.coeff (i + 1)
  bounded := ⟨p.size, fun _ hi => coeff_eq_zero_of_size_le (by omega)⟩

private theorem eq_C_add_X_tail (p : FieldPolynomial K) :
    p = C (p.coeff 0) + X * tail p := by
  apply ext
  intro i
  rw [coeff_add]
  cases i with
  | zero => rw [coeff_C_zero, coeff_X_mul_zero, Semiring.add_zero]
  | succ i => rw [coeff_C_succ, coeff_X_mul_succ, AddCommMonoid.zero_add]; rfl

private theorem mul_top_and_above (d : Nat) :
    ∀ (p q : FieldPolynomial K) (e : Nat),
      (∀ i > d, p.coeff i = 0) → (∀ i > e, q.coeff i = 0) →
      (p * q).coeff (d + e) = p.coeff d * q.coeff e ∧
        ∀ i > d + e, (p * q).coeff i = 0 := by
  induction d with
  | zero =>
    intro p q e hp hq
    have hpc : p = C (p.coeff 0) := eq_C_of_size_le_one (size_le_iff.mpr fun i hi =>
      hp i (by omega))
    have heq : ∀ i, (p * q).coeff i = p.coeff 0 * q.coeff i := by
      intro i
      conv => lhs; rw [hpc, coeff_C_mul]
    refine ⟨by simpa only [Nat.zero_add] using heq e, ?_⟩
    intro i hi
    rw [heq, hq i (by omega), Semiring.mul_zero]
  | succ d ih =>
    intro p q e hp hq
    have htail : ∀ i > d, (tail p).coeff i = 0 :=
      fun i hi => hp (i + 1) (by omega)
    have hind := ih (tail p) q e htail hq
    have hstep : ∀ i, (p * q).coeff (i + 1) =
        p.coeff 0 * q.coeff (i + 1) + (tail p * q).coeff i := by
      intro i
      conv => lhs; rw [eq_C_add_X_tail p, Semiring.right_distrib, Semiring.mul_assoc,
        coeff_add, coeff_C_mul, coeff_X_mul_succ]
    refine ⟨?_, ?_⟩
    · rw [show d + 1 + e = d + e + 1 by omega, hstep, hq _ (by omega),
        Semiring.mul_zero, AddCommMonoid.zero_add, hind.1]
      rfl
    · intro i hi
      have hi' := hstep (i - 1)
      rw [show i - 1 + 1 = i by omega] at hi'
      rw [hi', hq i (by omega), Semiring.mul_zero, AddCommMonoid.zero_add,
        hind.2 (i - 1) (by omega)]

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Statement:** Degrees add when two nonzero polynomials are multiplied.
**Proof idea:** Multiply the highest coefficients and show that all higher
coefficients vanish.
**Formalization:** The formula uses sizes equal to one more than the conventional degrees. -/
theorem size_mul {p q : FieldPolynomial K} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).size = p.size + q.size - 1 := by
  have hp0 : 0 < p.size := Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp hp)
  have hq0 : 0 < q.size := Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp hq)
  have h := mul_top_and_above (p.size - 1) p q (q.size - 1)
    (fun i hi => coeff_eq_zero_of_size_le (by omega))
    (fun i hi => coeff_eq_zero_of_size_le (by omega))
  apply Nat.le_antisymm
  · exact size_le_iff.mpr fun i hi => h.2 i (by omega)
  · apply Classical.byContradiction
    intro hn
    have hz := coeff_eq_zero_of_size_le
      (p := p * q) (n := p.size - 1 + (q.size - 1)) (by omega)
    rw [h.1] at hz
    exact (Field.of_mul_eq_zero hz).elim (top_ne_zero hp) (top_ne_zero hq)

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Definition:** A monomial with its sole possible nonzero coefficient at index $n$.
**Rationale:** Monomials allow cancellation of the highest term during division.
**Formalization:** Every coefficient away from the indicated index is zero. -/
def monomial (n : Nat) (a : K) : FieldPolynomial K where
  coeff i := if i = n then a else 0
  bounded := ⟨n + 1, fun i hi => ite_eq_right (by omega)⟩

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Statement:** Division by a nonzero polynomial gives a quotient and a
remainder of smaller size than the divisor.
**Proof idea:** Cancel the top term and apply induction to the strictly
smaller difference.
**Formalization:** The proof has no nonzero premise on the dividend. -/
theorem divRem (a b : FieldPolynomial K) (hb : b ≠ 0) :
    ∃ q r, a = b * q + r ∧ r.size < b.size := by
  classical
  have hb0 : 0 < b.size := Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp hb)
  suffices ∀ n (p : FieldPolynomial K), p.size = n →
      ∃ q r, p = b * q + r ∧ r.size < b.size from this a.size a rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p hpn
    by_cases hsmall : p.size < b.size
    · exact ⟨0, p, by rw [Semiring.mul_zero, AddCommMonoid.zero_add], hsmall⟩
    let d := p.size - b.size
    let c := b.coeff (b.size - 1)
    let t := monomial d (p.coeff (p.size - 1) * c⁻¹)
    have ht : ∀ i > d, t.coeff i = 0 := fun i hi => ite_eq_right (by omega)
    have hm := mul_top_and_above (b.size - 1) b t d
      (fun i hi => coeff_eq_zero_of_size_le (by omega)) ht
    have hd : b.size - 1 + d = p.size - 1 := by dsimp [d]; omega
    have htop : (b * t).coeff (p.size - 1) = p.coeff (p.size - 1) := by
      conv => lhs; rw [← hd, hm.1]
      change c * (if d = d then p.coeff (p.size - 1) * c⁻¹ else 0) = _
      rw [ite_eq_left rfl]
      calc
        c * (p.coeff (p.size - 1) * c⁻¹) =
            p.coeff (p.size - 1) * (c * c⁻¹) := by grind
        _ = _ := by rw [Field.mul_inv_cancel (top_ne_zero hb), Semiring.mul_one]
    let s := p - b * t
    have hs : s.size ≤ p.size - 1 := by
      apply size_le_iff.mpr
      intro i hi
      change (p - b * t).coeff i = 0
      rw [coeff_sub]
      by_cases he : i = p.size - 1
      · rw [he, htop]
        grind
      · rw [coeff_eq_zero_of_size_le (by omega : p.size ≤ i), hm.2 i (by omega)]
        grind
    have hlt : s.size < n := by omega
    obtain ⟨q, r, he, hr⟩ := ih s.size hlt s rfl
    refine ⟨q + t, r, ?_, hr⟩
    have hx : p - b * t = b * q + r := he
    grind

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Definition:** An irreducible polynomial is nonconstant and every
factorization has a constant factor.
**Rationale:** A nonzero constant is a unit over the coefficient field.
**Formalization:** The definition is for univariate polynomials over a field. -/
def Irreducible (p : FieldPolynomial K) : Prop :=
  1 < p.size ∧ ∀ a b, p = a * b → a.size ≤ 1 ∨ b.size ≤ 1

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Statement:** An irreducible polynomial cannot divide one.
**Proof idea:** A nonzero multiple has at least the size of the divisor.
**Formalization:** Divisibility is expressed using an actual quotient polynomial. -/
theorem irreducible_not_dvd_one {p : FieldPolynomial K} (hp : Irreducible p) :
    ¬ ∃ r, (1 : FieldPolynomial K) = p * r := by
  intro h
  obtain ⟨r, hr⟩ := h
  have hp0 : p ≠ 0 := fun he => by have := size_eq_zero_iff.mpr he; have := hp.1; omega
  have hr0 : r ≠ 0 := by
    intro he
    have hz : (1 : FieldPolynomial K) = 0 := by simpa only [he, Semiring.mul_zero] using hr
    have h₀ := size_eq_zero_iff.mpr hz
    rw [size_one] at h₀
    omega
  have hpos : 0 < r.size := Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp hr0)
  have hm := size_mul hp0 hr0
  rw [← hr, size_one] at hm
  have := hp.1
  omega

private theorem unit_of_size_le_one {p : FieldPolynomial K} (hp : p ≠ 0) (h : p.size ≤ 1) :
    ∃ u, p * u = 1 := by
  have he := eq_C_of_size_le_one h
  have hc : p.coeff 0 ≠ 0 := by
    intro hz
    apply hp
    rw [he, hz, C_zero]
  refine ⟨C (p.coeff 0)⁻¹, ?_⟩
  conv => lhs; rw [he]
  rw [coeff_C_zero, ← C_mul, Field.mul_inv_cancel hc, C_one]

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Statement:** If an irreducible polynomial does not divide another polynomial,
their polynomial linear combinations include one.
**Proof idea:** A least-size nonzero linear combination divides both inputs.
Irreducibility then makes it a nonzero constant.
**Formalization:** Produces both polynomial coefficients of the identity. -/
theorem bezout_of_irreducible {p a : FieldPolynomial K}
    (hp : Irreducible p) (hndvd : ¬ ∃ q, a = p * q) : ∃ s t, s * a + t * p = 1 := by
  have hp0 : p ≠ 0 := fun he => by
    have h := size_eq_zero_iff.mpr he
    have := hp.1
    omega
  let P := fun n => ∃ w s t : FieldPolynomial K,
    w ≠ 0 ∧ w.size = n ∧ w = s * a + t * p
  have hP : ∃ n, P n := ⟨p.size, p, 0, 1, hp0, rfl,
    by rw [Semiring.zero_mul, Semiring.one_mul, AddCommMonoid.zero_add]⟩
  obtain ⟨n, ⟨w, s, t, hw0, hws, hw⟩, hmin⟩ := exists_leastNat hP
  have hdiv : ∀ b c : FieldPolynomial K, ∃ q, b * a + c * p = w * q := by
    intro b c
    obtain ⟨q, r, hr, hrs⟩ := divRem (b * a + c * p) w hw0
    by_cases hr0 : r = 0
    · exact ⟨q, by simpa only [hr0, Semiring.add_zero] using hr⟩
    have hre : r = (b - s * q) * a + (c - t * q) * p := by
      rw [hw] at hr
      grind
    have hle := hmin r.size ⟨r, _, _, hr0, rfl, hre⟩
    omega
  obtain ⟨q, hq⟩ := hdiv 0 1
  rw [Semiring.zero_mul, Semiring.one_mul, AddCommMonoid.zero_add] at hq
  obtain ⟨r, hr⟩ := hdiv 1 0
  rw [Semiring.one_mul, Semiring.zero_mul, Semiring.add_zero] at hr
  rcases hp.2 w q hq with hw1 | hq1
  · obtain ⟨u, hu⟩ := unit_of_size_le_one hw0 hw1
    rw [hw] at hu
    exact ⟨s * u, t * u, by grind⟩
  · have hq0 : q ≠ 0 := by
      intro he
      exact hp0 (by simpa only [he, Semiring.mul_zero] using hq)
    obtain ⟨u, hu⟩ := unit_of_size_le_one hq0 hq1
    exfalso
    apply hndvd
    exact ⟨u * r, by grind⟩

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Statement:** Every nonconstant polynomial has an irreducible divisor.
**Proof idea:** Choose a nonconstant divisor of least degree. A proper
factorization into two nonconstant polynomials would reduce that degree.
**Formalization:** The cofactor is part of the conclusion. -/
theorem exists_irreducible_factor {p : FieldPolynomial K} (hp : 1 < p.size) :
    ∃ q t, Irreducible q ∧ p = q * t := by
  let P := fun n => ∃ q t : FieldPolynomial K, 1 < q.size ∧ q.size = n ∧ p = q * t
  have hP : ∃ n, P n := ⟨p.size, p, 1, hp, rfl, (Semiring.mul_one p).symm⟩
  obtain ⟨n, ⟨q, t, hq, hqs, hqt⟩, hmin⟩ := exists_leastNat hP
  refine ⟨q, t, ⟨hq, ?_⟩, hqt⟩
  intro a b hab
  apply Classical.byContradiction
  intro hn
  have ha : 1 < a.size := by omega
  have hb : 1 < b.size := by omega
  have ha0 : a ≠ 0 := fun he => by have := size_eq_zero_iff.mpr he; omega
  have hb0 : b ≠ 0 := fun he => by have := size_eq_zero_iff.mpr he; omega
  have hs := size_mul ha0 hb0
  rw [← hab] at hs
  have hle := hmin a.size ⟨a, b * t, ha, rfl, by rw [hqt, hab, Semiring.mul_assoc]⟩
  omega

end Jech.Chapter05.FieldPolynomial
