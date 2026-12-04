import Jech.Chapter04.RationalOrdinalArithmetic
import Jech.Chapter04.Rationals
import Jech.Chapter04.IntegerOrdinalArithmeticBridge
import Jech.Chapter02.ArithmeticExercises

/-!
# Comparing the reduced rational carriers

When the numerator and denominator are read as Lean numerals, a
finite ordinal divides another exactly when the corresponding natural
number divides the other. Thus the internal definition of a reduced
pair selects the same carrier as the previous coprimality test.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, rational number prerequisite, pp. 37–39.
**Statement:** The ordinal absolute magnitude of an encoded integer is
the ordinal for its ordinary absolute value. **Proof:** Read the two
tags and discard the zero magnitude. **Formalization:** The statement
is a comparison with the typed integer representation. -/
theorem integerAbsoluteOrdinal_code (a : Int) :
    integerAbsoluteOrdinal (integerCode a : V) = vnat a.natAbs := by
  cases a with
  | ofNat n =>
    change integerAbsoluteOrdinal (sumLeft (vnat n) : V) = vnat n
    rw [integerAbsoluteOrdinal, (integerOrdinalParts_left _).1, (integerOrdinalParts_left _).2,
      ordinalAdd_zero]
  | negSucc n =>
    change integerAbsoluteOrdinal (sumRight (vnat n) : V) = vsucc (vnat n)
    rw [integerAbsoluteOrdinal, (integerOrdinalParts_right _).1, (integerOrdinalParts_right _).2,
      ordinalAdd_zero_left (ordinal_natural (vsucc_mem_omega (vnat_mem_omega n)))]

/-- **Source:** Jech, Chapter 4, normalized fractions, pp. 37–39.
**Statement:** Divisibility of two numeral ordinals agrees with
ordinary divisibility. **Proof:** Translate the internal multiplier
in either direction and use multiplication of numeral ordinals.
**Formalization:** The comparison is quantified over Lean numerals. -/
theorem finiteOrdinalDivides_vnat_iff (d a : Nat) :
    FiniteOrdinalDivides (vnat d : V) (vnat a) ↔ d ∣ a := by
  constructor
  · rintro ⟨k, hk, he⟩
    obtain ⟨m, rfl⟩ := mem_omega_iff.mp hk
    rw [ordinalMul_vnat] at he
    exact ⟨m, (vnat_inj he).symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨vnat k, vnat_mem_omega k, ?_⟩
    rw [ordinalMul_vnat]

private theorem commonDivisors_iff_coprime (a b : Nat) :
    (∀ d, d ∈ˢ (omega : V) → FiniteOrdinalDivides d (vnat a) →
      FiniteOrdinalDivides d (vnat b) → d = vsucc empty) ↔ Nat.Coprime a b := by
  constructor
  · intro h
    apply vnat_inj (V := V)
    exact h (vnat (a.gcd b)) (vnat_mem_omega _)
      ((finiteOrdinalDivides_vnat_iff (V := V) _ _).mpr (Nat.gcd_dvd_left a b))
      ((finiteOrdinalDivides_vnat_iff (V := V) _ _).mpr (Nat.gcd_dvd_right a b))
  · intro hab d hd ha hb
    obtain ⟨k, rfl⟩ := mem_omega_iff.mp hd
    have h := Nat.dvd_gcd ((finiteOrdinalDivides_vnat_iff k a).mp ha)
      ((finiteOrdinalDivides_vnat_iff k b).mp hb)
    rw [hab.gcd_eq_one] at h
    exact congrArg (vnat (V := V)) (Nat.dvd_one.mp h)

private theorem pair_reduced_iff (a : Int) (b : Nat) :
    kpair (integerCode a) (vnat b) ∈ˢ (rationalOrdinalSet : V) ↔ b ≠ 0 ∧ Nat.Coprime a.natAbs b := by
  rw [kpair_mem_rationalOrdinalSet, integerAbsoluteOrdinal_code, commonDivisors_iff_coprime]
  constructor
  · rintro ⟨_, _, h, hc⟩
    exact ⟨fun he => h (congrArg vnat he), hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨integerCode_mem a, vnat_mem_omega b, fun he => h (vnat_inj he), hc⟩

/-- **Source:** Jech, Chapter 4, normalized fractions, pp. 37–39.
**Statement:** The ordinal coprimality predicate gives the same set of
reduced fractions as the existing carrier. **Proof:** Compare the
divisor condition on the numerator and denominator in both encodings.
**Formalization:** The equality holds for the full internal carriers. -/
theorem rationalOrdinalSet_eq_rationalSet : (rationalOrdinalSet : V) = rationalSet := by
  apply ext
  intro q
  constructor
  · intro hq
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp (mem_sep.mp hq).1
    obtain ⟨n, rfl⟩ := mem_integerSet.mp ha
    obtain ⟨d, rfl⟩ := mem_omega_iff.mp hb
    obtain ⟨hd, hc⟩ := (pair_reduced_iff n d).mp hq
    exact rationalCode_mem ⟨n, d, hd, hc⟩
  · intro hq
    obtain ⟨p, rfl⟩ := mem_rationalSet.mp hq
    exact (pair_reduced_iff p.num p.den).mpr ⟨p.den_nz, p.reduced⟩

private theorem integerOrdinalMul_of_codes (a b : Int) :
    integerOrdinalMul (integerCode a : V) (integerCode b) = integerCode (a * b) :=
  (integerOrdinalMul_eq (integerCode_mem a) (integerCode_mem b)).trans (integerMul_code a b)

private theorem integerOrdinalAdd_of_codes (a b : Int) :
    integerOrdinalAdd (integerCode a : V) (integerCode b) = integerCode (a + b) :=
  (integerOrdinalAdd_eq (integerCode_mem a) (integerCode_mem b)).trans (integerAdd_code a b)

private theorem crossProduct_iff (a c : Int) (b d : Nat) :
    integerOrdinalMul (integerCode a : V) (sumLeft (vnat d)) =
      integerOrdinalMul (integerCode c) (sumLeft (vnat b)) ↔ a * d = c * b := by
  change integerOrdinalMul (integerCode a : V) (integerCode (Int.ofNat d)) =
    integerOrdinalMul (integerCode c) (integerCode (Int.ofNat b)) ↔ a * d = c * b
  rw [integerOrdinalMul_of_codes, integerOrdinalMul_of_codes]
  exact ⟨integerCode_injective, congrArg integerCode⟩

/-- **Source:** Jech, Chapter 4, normalized fractions, pp. 37–39.
**Statement:** The unique reduced code found by cross multiplication
agrees with normalization of the typed numerator and denominator.
**Proof:** The reduced carrier equality and the cross-product theorem
identify the selected set as a singleton. **Formalization:** The
comparison also certifies existence and uniqueness for the lookup. -/
theorem rationalOrdinalNormalize_code (a : Int) (b : Nat) (hb : b ≠ 0) :
    rationalOrdinalNormalize (integerCode a : V) (vnat b) = rationalCode (Rat.normalize a b hb) := by
  let p := Rat.normalize a b hb
  let S := sep (rationalOrdinalSet : V) (fun q =>
    integerOrdinalMul (integerCode a) (sumLeft (pairSecond q)) =
      integerOrdinalMul (pairFirst q) (sumLeft (vnat b)))
  have hcross (q : Rat) : rationalCode q ∈ˢ S ↔ p = q := by
    have hq : rationalCode q ∈ˢ (rationalOrdinalSet : V) :=
      (rationalOrdinalSet_eq_rationalSet (V := V)).symm ▸ rationalCode_mem q
    have he := Rat.normalize_eq_iff (n₁ := a) (n₂ := q.num) hb q.den_nz
    rw [Rat.normalize_self] at he
    unfold S
    rw [mem_sep, and_iff_right hq]
    change (integerOrdinalMul (integerCode a : V) (sumLeft (pairSecond (kpair (integerCode q.num) (vnat q.den)))) =
      integerOrdinalMul (pairFirst (kpair (integerCode q.num) (vnat q.den))) (sumLeft (vnat b))) ↔ p = q
    rw [pairSecond_kpair, pairFirst_kpair, crossProduct_iff]
    exact he.symm
  have hs : S = sing (rationalCode p) := by
    apply ext
    intro y
    constructor
    · intro hy
      have hcarrier : y ∈ˢ (rationalSet : V) :=
        (rationalOrdinalSet_eq_rationalSet (V := V)) ▸ (mem_sep.mp hy).1
      obtain ⟨q, rfl⟩ := mem_rationalSet.mp hcarrier
      exact mem_sing.mpr (congrArg rationalCode ((hcross q).mp hy).symm)
    · intro hy
      rw [mem_sing.mp hy]
      exact (hcross p).mpr rfl
  change sUnion S = rationalCode p
  rw [hs, sUnion_sing]

/-- **Source:** Jech, Chapter 4, rational arithmetic, pp. 37–39.
**Statement:** The ordinal rational sum agrees with the sum of the
typed rational names. **Proof:** Compare the new cross-product
numerator and denominator and use the normalization comparison.
**Formalization:** The construction computes its raw fraction in V. -/
theorem rationalOrdinalAdd_code (p q : Rat) :
    rationalOrdinalAdd (rationalCode p : V) (rationalCode q) = rationalCode (p + q) := by
  unfold rationalOrdinalAdd rationalCode
  rw [pairFirst_kpair, pairFirst_kpair, pairSecond_kpair, pairSecond_kpair]
  change rationalOrdinalNormalize
    (integerOrdinalAdd (integerOrdinalMul (integerCode p.num) (integerCode (Int.ofNat q.den)))
      (integerOrdinalMul (integerCode q.num) (integerCode (Int.ofNat p.den))))
    (ordinalMul (vnat p.den) (vnat q.den)) = rationalCode (p + q)
  rw [integerOrdinalMul_of_codes, integerOrdinalMul_of_codes, integerOrdinalAdd_of_codes, ordinalMul_vnat,
    rationalOrdinalNormalize_code _ _ (Nat.mul_ne_zero p.den_nz q.den_nz)]
  exact congrArg rationalCode ((Rat.normalize_add_normalize p.num q.num p.den_nz q.den_nz).symm.trans
    (by rw [Rat.normalize_self, Rat.normalize_self]))

/-- **Source:** Jech, Chapter 4, rational arithmetic, pp. 37–39.
**Statement:** The ordinal rational product agrees with the product
of the typed rational names. **Proof:** Compare the multiplied
coordinates and use normalization. **Formalization:** Both results
are read as equal reduced pairs. -/
theorem rationalOrdinalMul_code (p q : Rat) :
    rationalOrdinalMul (rationalCode p : V) (rationalCode q) = rationalCode (p * q) := by
  unfold rationalOrdinalMul rationalCode
  rw [pairFirst_kpair, pairFirst_kpair, pairSecond_kpair, pairSecond_kpair]
  change rationalOrdinalNormalize (integerOrdinalMul (integerCode p.num) (integerCode q.num))
    (ordinalMul (vnat p.den) (vnat q.den)) = rationalCode (p * q)
  rw [integerOrdinalMul_of_codes, ordinalMul_vnat,
    rationalOrdinalNormalize_code _ _ (Nat.mul_ne_zero p.den_nz q.den_nz),
    ← Rat.normalize_mul_normalize p.num q.num p.den_nz q.den_nz,
    Rat.normalize_self, Rat.normalize_self]

/-- **Source:** Jech, Chapter 4, rational order, pp. 37–39.
**Statement:** The ordinal cross-product order agrees with the existing
rational order on all reduced pairs. **Proof:** The signed integer
products and order agree with their typed counterparts, whose positive
denominators give exactly the rational comparison.
**Formalization:** This is an order comparison on the same carrier. -/
theorem rationalOrdinalLT_iff {p q : V} (hp : p ∈ˢ (rationalSet : V))
    (hq : q ∈ˢ (rationalSet : V)) : RationalOrdinalLT p q ↔ RationalLT p q := by
  obtain ⟨p, rfl⟩ := mem_rationalSet.mp hp
  obtain ⟨q, rfl⟩ := mem_rationalSet.mp hq
  rw [rationalCode_lt_iff, Rat.lt_iff]
  unfold RationalOrdinalLT rationalCode
  rw [pairFirst_kpair, pairFirst_kpair, pairSecond_kpair, pairSecond_kpair]
  change IntegerOrdinalLT
    (integerOrdinalMul (integerCode p.num : V) (integerCode (Int.ofNat q.den)))
    (integerOrdinalMul (integerCode q.num) (integerCode (Int.ofNat p.den))) ↔ _
  rw [integerOrdinalMul_of_codes, integerOrdinalMul_of_codes,
    integerOrdinalLT_iff (integerCode_mem _) (integerCode_mem _), integerCode_lt_iff]
  exact Iff.rfl

end Jech.Chapter04
