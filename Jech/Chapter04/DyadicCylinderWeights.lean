import Jech.Chapter04.DyadicOrdinalRadii

/-!
# Ordinal dyadic weights for cylinder lengths

A prefix of internal length $n$ has weight $1/2^n$. The denominator
is ordinal exponentiation on finite ordinals. The numerator one
makes the fraction reduced, including at length zero.
Multiplying two weights adds their length exponents.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, binary cylinder weights used in equation (4.10), p.44.
**Definition:** The weight at length n is the fraction with numerator one and denominator two to the power n.
**Rationale:** Each specified binary coordinate contributes one factor of one half.
**Formalization:** The denominator is an internal ordinal power and the fraction is a reduced rational pair. -/
noncomputable def dyadicCylinderWeight (n : V) : V :=
  kpair (sumLeft (vsucc empty)) (ordinalPower (vsucc (vsucc empty)) n)

/-- **Source:** Jech, Chapter 4, binary cylinder weights used in equation (4.10), p.44.
**Statement:** A cylinder of length zero has rational weight one.
**Proof:** The zero power of two is one.
**Formalization:** Both sides are the same reduced rational code. -/
theorem dyadicCylinderWeight_zero :
    dyadicCylinderWeight (empty : V) = rationalOrdinalNat (vsucc empty) := by
  rw [dyadicCylinderWeight, ordinalPower_zero, rationalOrdinalNat]

/-- **Source:** Jech, Chapter 4, cylinder weights and the dyadic scale, pp.42,44.
**Statement:** The cylinder weight at successor length is the dyadic weight at its predecessor index.
**Proof:** Both denominators are two to that successor power.
**Formalization:** This identifies the two rational codes exactly. -/
theorem dyadicCylinderWeight_succ (n : V) : dyadicCylinderWeight (vsucc n) = dyadicOrdinalWeight n := rfl

/-- **Source:** Jech, Chapter 4, binary cylinder weights used in equation (4.10), p.44.
**Statement:** The cylinder weight at a finite ordinal is a reduced rational.
**Proof:** The zero case is the rational one and each successor case is an ordinal dyadic weight.
**Formalization:** The result belongs to the internal ordinal rational carrier. -/
theorem dyadicCylinderWeight_mem {n : V} (hn : n ∈ˢ (omega : V)) :
    dyadicCylinderWeight n ∈ˢ (rationalOrdinalSet : V) := by
  by_cases he : n = empty
  · rw [he, dyadicCylinderWeight_zero]
    exact rationalOrdinalNat_mem (vsucc_mem_omega empty_mem_omega)
  · obtain ⟨k, hk, rfl⟩ := natural_is_successor hn he
    exact dyadicOrdinalWeight_mem hk

private theorem ordinalIntegerOne_mul_one :
    integerOrdinalMul (sumLeft (vsucc (empty : V))) (sumLeft (vsucc empty)) =
      sumLeft (vsucc empty) := by
  have h1 : (vsucc empty : V) ∈ˢ omega := vsucc_mem_omega empty_mem_omega
  have hi : sumLeft (vsucc empty) ∈ˢ (integerSet : V) := sumLeft_mem h1
  obtain ⟨hp, hn⟩ := integerOrdinalParts_nat_mul hi h1
  apply integerOrdinalParts_injective (integerOrdinalMul_mem hi hi) hi
  · rw [hp, (integerOrdinalParts_left (vsucc (empty : V))).1, ordinalMul_one ordinal_empty.succ]
  · rw [hn, (integerOrdinalParts_left (vsucc (empty : V))).2, ordinalMul_zero]

/-- **Source:** Jech, Chapter 4, finite dyadic products in equation (4.10), p.44.
**Statement:** Multiplying the weights of two finite lengths gives the weight of their ordinal sum.
**Proof:** Multiplication preserves numerator one and multiplies the denominators. Adding the exponents gives exactly that denominator power.
**Formalization:** The rational product is evaluated by ordinal normalization on internal coordinates. -/
theorem dyadicCylinderWeight_mul {m n : V} (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) :
    rationalOrdinalMul (dyadicCylinderWeight m) (dyadicCylinderWeight n) =
      dyadicCylinderWeight (ordinalAdd m n) := by
  let two := vsucc (vsucc (empty : V))
  let d := ordinalPower two (ordinalAdd m n)
  have ht : IsOrdinal two := ordinal_empty.succ.succ
  have hs := ordinalAdd_mem_omega hm hn
  have hd : d ∈ˢ (omega : V) :=
    ordinalPower_mem_omega (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega)) hs
  have hd0 : d ≠ empty :=
    ordinalPower_ne_zero ht (vsucc_ne_empty _) (ordinal_natural hs)
  have h1 : sumLeft (vsucc empty) ∈ˢ (integerSet : V) := sumLeft_mem (vsucc_mem_omega empty_mem_omega)
  have hp := ordinalPower_add ht (ordinal_natural hm) (ordinal_natural hn)
  change rationalOrdinalMul (kpair (sumLeft (vsucc empty)) (ordinalPower two m))
    (kpair (sumLeft (vsucc empty)) (ordinalPower two n)) = dyadicCylinderWeight (ordinalAdd m n)
  rw [rationalOrdinalMul, pairFirst_kpair, pairFirst_kpair, pairSecond_kpair, pairSecond_kpair,
    ordinalIntegerOne_mul_one, ← hp]
  apply rationalOrdinalNormalize_eq_of_reduced h1 hd hd0 (dyadicCylinderWeight_mem hs)
  change integerOrdinalMul (sumLeft (vsucc empty)) (sumLeft (pairSecond (kpair (sumLeft (vsucc empty)) d))) =
    integerOrdinalMul (pairFirst (kpair (sumLeft (vsucc empty)) d)) (sumLeft d)
  rw [pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, binary cylinder splitting, p.44.
**Statement:** Two weights at successor length sum to the weight at the preceding length.
**Proof:** The exponent successor doubles the denominator, so the unit-fraction doubling law applies.
**Formalization:** This is an equality of normalized internal rational codes. -/
theorem dyadicCylinderWeight_double {n : V} (hn : n ∈ˢ (omega : V)) :
    rationalOrdinalAdd (dyadicCylinderWeight (vsucc n)) (dyadicCylinderWeight (vsucc n)) =
      dyadicCylinderWeight n := by
  let t := vsucc (vsucc (empty : V))
  let d := ordinalPower t n
  have ht : t ∈ˢ (omega : V) := vsucc_mem_omega (vsucc_mem_omega empty_mem_omega)
  have hd := ordinalPower_mem_omega ht hn
  have hd0 := ordinalPower_ne_zero (ordinal_natural ht) (vsucc_ne_empty _) (ordinal_natural hn)
  unfold dyadicCylinderWeight
  rw [ordinalPower_succ _ (ordinal_natural hn)]
  exact rationalOrdinalUnitFraction_double hd hd0

/-- **Source:** Jech, Chapter 4, real cylinder weights for equation (4.10), p.44.
**Definition:** Regard the rational cylinder weight as its principal cut.
**Rationale:** Cylinder probabilities are real values.
**Formalization:** The cut is formed in the internal ordinal rational order. -/
noncomputable def dyadicCylinderCut (n : V) : V :=
  principalCut RationalOrdinalLT rationalOrdinalSet (dyadicCylinderWeight n)

/-- **Source:** Jech, Chapter 4, cylinder weights and the dyadic scale, pp.42,44.
**Statement:** The cylinder cut at a successor length equals the dyadic radius at the preceding index.
**Proof:** Both cuts use the same reduced fraction.
**Formalization:** This identifies the actual lower sets. -/
theorem dyadicCylinderCut_succ (n : V) : dyadicCylinderCut (vsucc n) = dyadicOrdinalRadius n := rfl

end Jech.Chapter04
