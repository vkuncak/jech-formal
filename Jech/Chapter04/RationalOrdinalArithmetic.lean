import Jech.Chapter04.IntegerOrdinalArithmetic

/-!
# Reduced rational codes using finite ordinals

A fraction has an integer numerator and a nonzero finite ordinal
denominator. It is reduced when every common divisor of the numerator's
absolute value and denominator is one. To normalize a fraction, look
in the reduced carrier for a code with equal cross products. Addition
and multiplication construct the new numerator and denominator in the
integer and finite ordinal arithmetic before performing this lookup.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, rational number prerequisite, pp. 37–39.
**Definition:** The absolute magnitude of a tagged integer code is
the sum of its two ordinal magnitudes. **Rationale:** On the carrier,
one of the two magnitudes is zero. **Formalization:** The result is a
finite ordinal. -/
noncomputable def integerAbsoluteOrdinal (x : V) : V :=
  ordinalAdd (integerPositiveOrdinal x) (integerNegativeOrdinal x)

/-- **Source:** Jech, Chapter 4, rational number prerequisite, pp. 37–39.
**Statement:** The absolute magnitude of an integer code belongs to
omega. **Proof:** The magnitudes are finite and so is their sum.
**Formalization:** Both operations use finite ordinals as sets. -/
theorem integerAbsoluteOrdinal_mem {x : V} (hx : x ∈ˢ (integerSet : V)) :
    integerAbsoluteOrdinal x ∈ˢ (omega : V) :=
  ordinalAdd_mem_omega (integerOrdinalParts_mem hx).1 (integerOrdinalParts_mem hx).2

/-- **Source:** Jech, Chapter 4, normalized fractions, pp. 37–39.
**Definition:** A finite ordinal divides another if an internal natural
multiple of it is the latter. **Rationale:** Divisibility is expressed
by multiplication in omega. **Formalization:** The multiplier is
quantified over a set. -/
def FiniteOrdinalDivides (d a : V) : Prop :=
  ∃ k, k ∈ˢ (omega : V) ∧ ordinalMul d k = a

/-- **Source:** Jech, Chapter 4, normalized fractions, pp. 37–39.
**Definition:** Reduced pairs have a tagged integer numerator, a
nonzero denominator in omega, and no common divisor other than one.
**Rationale:** The coprimality condition selects normalized codes.
**Formalization:** All candidate pairs are bounded by the product of
the integer carrier with omega. -/
noncomputable def rationalOrdinalSet : V :=
  sep (prod integerSet omega) (fun q => pairSecond q ≠ empty ∧
    ∀ d, d ∈ˢ (omega : V) →
      FiniteOrdinalDivides d (integerAbsoluteOrdinal (pairFirst q)) →
      FiniteOrdinalDivides d (pairSecond q) → d = vsucc empty)

/-- **Source:** Jech, Chapter 4, normalized fractions, pp. 37–39.
**Statement:** A pair belongs to the normalized ordinal carrier when
its coordinates have the required types and are reduced.
**Proof:** Unpack the product and Separation conditions.
**Formalization:** This is a statement about membership of pairs. -/
theorem kpair_mem_rationalOrdinalSet {a b : V} :
    kpair a b ∈ˢ (rationalOrdinalSet : V) ↔
      a ∈ˢ (integerSet : V) ∧ b ∈ˢ (omega : V) ∧ b ≠ empty ∧
      ∀ d, d ∈ˢ (omega : V) → FiniteOrdinalDivides d (integerAbsoluteOrdinal a) →
        FiniteOrdinalDivides d b → d = vsucc empty := by
  unfold rationalOrdinalSet
  rw [mem_sep, kpair_mem_prod, pairFirst_kpair, pairSecond_kpair]
  exact and_assoc

/-- **Source:** Jech, Chapter 4, normalized fractions, pp. 37–39.
**Definition:** Take the union of the reduced codes with equal cross
products to the given fraction. **Rationale:** The union of a singleton
of codes is its unique code. **Formalization:** The search is a bounded
Separation on the reduced carrier. Its use as normalization calls for
the existence and uniqueness of a reduced representative. -/
noncomputable def rationalOrdinalNormalize (a b : V) : V :=
  sUnion (sep rationalOrdinalSet (fun q =>
    integerOrdinalMul a (sumLeft (pairSecond q)) = integerOrdinalMul (pairFirst q) (sumLeft b)))

/-- **Source:** Jech, Chapter 4, rational arithmetic, pp. 37–39.
**Definition:** Add the pair fractions by putting them over the
product denominator and normalizing. **Rationale:** The new numerator
is the sum of the two cross products. **Formalization:** Arithmetic of
the signed numerators uses the ordinal integer operations. -/
noncomputable def rationalOrdinalAdd (p q : V) : V :=
  rationalOrdinalNormalize
    (integerOrdinalAdd (integerOrdinalMul (pairFirst p) (sumLeft (pairSecond q)))
      (integerOrdinalMul (pairFirst q) (sumLeft (pairSecond p))))
    (ordinalMul (pairSecond p) (pairSecond q))

/-- **Source:** Jech, Chapter 4, rational arithmetic, pp. 37–39.
**Definition:** Multiply the numerator and denominator coordinates
separately and normalize. **Rationale:** The raw product fraction
represents the desired product. **Formalization:** The denominator
product uses finite ordinal multiplication. -/
noncomputable def rationalOrdinalMul (p q : V) : V :=
  rationalOrdinalNormalize (integerOrdinalMul (pairFirst p) (pairFirst q))
    (ordinalMul (pairSecond p) (pairSecond q))

/-- **Source:** Jech, Chapter 4, rational arithmetic, pp. 37–39.
**Definition:** Negate the numerator while retaining the denominator.
**Rationale:** Negation preserves the numerator's absolute magnitude.
**Formalization:** The output uses the internal signed integer negation. -/
noncomputable def rationalOrdinalNeg (p : V) : V :=
  kpair (integerOrdinalNeg (pairFirst p)) (pairSecond p)

/-- **Source:** Jech, Chapter 4, rational arithmetic, pp. 37–39.
**Definition:** The reciprocal of a nonzero numerator uses its absolute
magnitude as denominator and transfers its sign to the old denominator.
**Rationale:** This keeps the denominator positive. **Formalization:**
The empty magnitude gives the convention that zero has reciprocal zero. -/
noncomputable def rationalOrdinalInv (p : V) : V := by
  classical
  let a := pairFirst p
  let b := pairSecond p
  let m := integerAbsoluteOrdinal a
  exact if m = empty then kpair (sumLeft empty) (vsucc empty)
    else rationalOrdinalNormalize
      (if IntegerOrdinalLT a (sumLeft empty) then integerOrdinalNeg (sumLeft b) else sumLeft b) m

/-- **Source:** Jech, Chapter 4, order of rational numbers, pp. 37–39.
**Definition:** Compare the cross products of the numerators and the
opposite denominators. **Rationale:** The positive denominators
preserve a strict comparison. **Formalization:** Comparison uses the
order on ordinal integer codes. -/
def RationalOrdinalLT (p q : V) : Prop :=
  IntegerOrdinalLT (integerOrdinalMul (pairFirst p) (sumLeft (pairSecond q)))
    (integerOrdinalMul (pairFirst q) (sumLeft (pairSecond p)))

end Jech.Chapter04
