import Jech.Chapter04.DyadicOrdinalRadii
import Jech.Chapter04.DyadicRadii
import Jech.Chapter04.RationalOrdinalArithmeticBridge

/-!
# Comparing the ordinal dyadic and numeral constructions

The ordinal weights give the same reduced fractions and principal cuts
as the earlier dyadic scale. The comparison transfers metric estimates
to the scale constructed from ordinal powers. Natural numerals likewise
give the same rational and real points in both presentations.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, rational principal cuts, pp. 37–39.
**Statement:** The principal cut of an ordinal rational member equals its original principal rational cut.
**Proof:** The reduced carriers agree and both strict orders agree on their members.
**Formalization:** The entire set of smaller rationals is preserved. -/
theorem ordinalRationalPrincipalCut_eq {q : V} (hq : q ∈ˢ (rationalOrdinalSet : V)) :
    principalCut RationalOrdinalLT rationalOrdinalSet q = rationalReal q := by
  have hc := rationalOrdinalSet_eq_rationalSet (V := V)
  have hq' : q ∈ˢ (rationalSet : V) := hc ▸ hq
  apply ext
  intro x
  rw [mem_principalCut, mem_rationalReal, hc]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, (rationalOrdinalLT_iff hx hq').mp h⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, (rationalOrdinalLT_iff hx hq').mpr h⟩

/-- **Source:** Jech, Chapter 4, natural embedding into the rational field, pp. 37–39.
**Statement:** An ordinal rational numeral agrees with the rational point encoded from its natural index.
**Proof:** Read the numerator and denominator coordinates of the rational numeral.
**Formalization:** This comparison uses a typed numeral only at the representation boundary. -/
theorem rationalOrdinalNat_vnat (n : Nat) : rationalOrdinalNat (vnat n : V) = rationalCode (n : Rat) := rfl

/-- **Source:** Jech, Chapter 4, natural embedding into the rational field, pp. 37–39.
**Statement:** The two embeddings of an internal natural index into the rational carrier agree.
**Proof:** Name the index by its numeral and use the pair-coordinate comparison.
**Formalization:** The result is equality of two actual rational codes. -/
theorem rationalOrdinalNat_eq {n : V} (hn : n ∈ˢ (omega : V)) : rationalOrdinalNat n = rationalNat n := by
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
  exact (rationalOrdinalNat_vnat k).trans (rationalNat_vnat k).symm

/-- **Source:** Jech, Chapter 4, natural embedding into the real field, pp. 37–39.
**Statement:** Both real embeddings give the same cut for a finite ordinal.
**Proof:** Compare the rational numeral and then its principal cut.
**Formalization:** The actual set of smaller rational points is preserved. -/
theorem realOrdinalNat_eq {n : V} (hn : n ∈ˢ (omega : V)) : realOrdinalNat n = realNat n := by
  unfold realOrdinalNat realNat
  rw [ordinalRationalPrincipalCut_eq (rationalOrdinalNat_mem hn), rationalOrdinalNat_eq hn]

/-- **Source:** Jech, Chapter 4, natural embedding into the real field, pp. 37–39.
**Statement:** Every ordinal real numeral belongs to the real carrier.
**Proof:** Take the principal cut of the corresponding reduced ordinal rational.
**Formalization:** The result is the original internal real cut. -/
theorem realOrdinalNat_mem {n : V} (hn : n ∈ˢ (omega : V)) : realOrdinalNat n ∈ˢ (realSet : V) := by
  unfold realOrdinalNat
  rw [ordinalRationalPrincipalCut_eq (rationalOrdinalNat_mem hn)]
  exact rationalReal_mem ((rationalOrdinalSet_eq_rationalSet (V := V)) ▸ rationalOrdinalNat_mem hn)

/-- **Source:** Jech, Chapter 4, natural embedding into the real field, pp. 37–39.
**Statement:** The ordinal real numeral at the empty ordinal is the real zero.
**Proof:** The pair for zero is the fraction zero over one, and taking its principal cut gives real zero.
**Formalization:** Both descriptions yield the same set of negative rational numbers. -/
theorem realOrdinalNat_zero : realOrdinalNat (empty : V) = realZero := by
  unfold realOrdinalNat
  rw [ordinalRationalPrincipalCut_eq (rationalOrdinalNat_mem empty_mem_omega)]
  rfl

/-- **Source:** Jech, Chapter 4, natural embedding into the real field, pp. 37–39.
**Statement:** The ordinal numeral at the successor of zero is the real unit.
**Proof:** Compare the principal cut at the fraction one over one with the real unit.
**Formalization:** Both descriptions are equal as sets of rational codes. -/
theorem realOrdinalNat_one : realOrdinalNat (vsucc (empty : V)) = realOne := by
  unfold realOrdinalNat
  rw [ordinalRationalPrincipalCut_eq (rationalOrdinalNat_mem (vsucc_mem_omega empty_mem_omega))]
  rfl

private theorem add_eq_on_rationals {p q : V} (hp : p ∈ˢ (rationalSet : V)) (hq : q ∈ˢ (rationalSet : V)) :
    rationalOrdinalAdd p q = rationalAdd p q := by
  obtain ⟨a, rfl⟩ := mem_rationalSet.mp hp
  obtain ⟨b, rfl⟩ := mem_rationalSet.mp hq
  exact (rationalOrdinalAdd_code a b).trans (rationalAdd_code a b).symm

/-- **Source:** Jech, Chapter 4, natural embedding into the real field, pp. 37–39.
**Statement:** The real ordinal numeral of a successor is the numeral of its predecessor plus the real unit.
**Proof:** Apply the native ordinal rational successor equation and use preservation of sums by principal cuts.
**Formalization:** The numeral is constructed as a cut of a reduced ordinal rational pair. -/
theorem realOrdinalNat_succ {n : V} (hn : n ∈ˢ (omega : V)) :
    realOrdinalNat (vsucc n) = realAdd (realOrdinalNat n) realOne := by
  have h1 := vsucc_mem_omega (empty_mem_omega (V := V))
  have hc := rationalOrdinalSet_eq_rationalSet (V := V)
  have hp : rationalOrdinalNat n ∈ˢ (rationalSet : V) := hc ▸ rationalOrdinalNat_mem hn
  have hq : rationalOrdinalNat (vsucc empty) ∈ˢ (rationalSet : V) := hc ▸ rationalOrdinalNat_mem h1
  unfold realOrdinalNat
  rw [ordinalRationalPrincipalCut_eq (rationalOrdinalNat_mem (vsucc_mem_omega hn)),
    ordinalRationalPrincipalCut_eq (rationalOrdinalNat_mem hn), rationalOrdinalNat_succ hn,
    add_eq_on_rationals hp hq, ← (rationalReal_add_neg hp hq).1]
  rfl

/-- **Source:** Jech, Chapter 4, natural embedding into the real field, pp. 37–39.
**Statement:** The successor equation holds for the original real numeral embedding.
**Proof:** Relate those numerals to the ordinal principal cuts and apply their successor equation.
**Formalization:** Both equations concern the same internal real cuts. -/
theorem realNat_succ {n : V} (hn : n ∈ˢ (omega : V)) : realNat (vsucc n) = realAdd (realNat n) realOne := by
  rw [← realOrdinalNat_eq hn, ← realOrdinalNat_eq (vsucc_mem_omega hn), realOrdinalNat_succ hn]

/-- **Source:** Jech, Chapter 4, dyadic metric scale, p. 42.
**Statement:** The ordinal dyadic weight on a numeral is the reduced code of its earlier rational weight.
**Proof:** Compare the ordinal power with the corresponding natural power and use reduced numerator one.
**Formalization:** The actual pair of internal numerator and denominator codes agrees. -/
theorem dyadicOrdinalWeight_vnat (n : Nat) : dyadicOrdinalWeight (vnat n : V) = rationalCode (dyadicRational n) := by
  let d := 2 ^ (n + 1)
  have hd : d ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
  let q : Rat := ⟨1, d, hd, by simp⟩
  have hq : q = dyadicRational n := by
    rw [show q = Rat.divInt 1 (d : Int) from Rat.mk_eq_divInt, Rat.divInt_eq_div, dyadicRational]
    change (1 : Rat) / ((d : Nat) : Rat) = _
    simp only [d, Rat.natCast_pow, Rat.natCast_ofNat]
  rw [← hq]
  change kpair (sumLeft (vsucc (empty : V))) (ordinalPower (vnat 2) (vnat (n + 1))) = rationalCode q
  rw [ordinalPower_vnat]
  rfl

/-- **Source:** Jech, Chapter 4, dyadic metric scale, p. 42.
**Statement:** The ordinal dyadic radius equals the established radius at every natural index.
**Proof:** Compare the rational weight at its numeral and use exact equality of the principal cuts.
**Formalization:** This is equality in the real set, not an approximation of distances. -/
theorem dyadicOrdinalRadius_eq {n : V} (hn : n ∈ˢ (omega : V)) : dyadicOrdinalRadius n = dyadicRadius n := by
  unfold dyadicOrdinalRadius
  rw [ordinalRationalPrincipalCut_eq (dyadicOrdinalWeight_mem hn)]
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
  rw [dyadicOrdinalWeight_vnat, dyadicRadius_vnat]
  rfl

/-- **Source:** Jech, Chapter 4, dyadic metric scale, p. 42.
**Statement:** The ordinal dyadic radius belongs to the real carrier.
**Proof:** The principal cut of its reduced rational weight belongs to the real carrier.
**Formalization:** The input is a member of the internal omega. -/
theorem dyadicOrdinalRadius_mem {n : V} (hn : n ∈ˢ (omega : V)) : dyadicOrdinalRadius n ∈ˢ (realSet : V) := by
  unfold dyadicOrdinalRadius
  rw [ordinalRationalPrincipalCut_eq (dyadicOrdinalWeight_mem hn)]
  exact rationalReal_mem ((rationalOrdinalSet_eq_rationalSet (V := V)) ▸ dyadicOrdinalWeight_mem hn)

/-- **Source:** Jech, Chapter 4, dyadic metric scale, p. 42.
**Statement:** The ordinal dyadic radius is strictly positive.
**Proof:** Pass positivity of the ordinal rational weight to its principal cut.
**Formalization:** Strict comparison is between actual real cuts. -/
theorem dyadicOrdinalRadius_pos {n : V} (hn : n ∈ˢ (omega : V)) : RealLT realZero (dyadicOrdinalRadius n) := by
  have hc := rationalOrdinalSet_eq_rationalSet (V := V)
  have h0 : rationalOrdinalNat empty ∈ˢ (rationalSet : V) := hc ▸ rationalOrdinalNat_mem empty_mem_omega
  have hw : dyadicOrdinalWeight n ∈ˢ (rationalSet : V) := hc ▸ dyadicOrdinalWeight_mem hn
  unfold dyadicOrdinalRadius
  rw [ordinalRationalPrincipalCut_eq (dyadicOrdinalWeight_mem hn)]
  exact (rationalReal_lt_iff h0 hw).mpr ((rationalOrdinalLT_iff h0 hw).mp (dyadicOrdinalWeight_pos hn))

/-- **Source:** Jech, Chapter 4, shrinking Baire radii, p. 42.
**Statement:** The ordinal dyadic radius strictly decreases with its index.
**Proof:** Compare the ordinal weights and then their principal cuts.
**Formalization:** Index order is membership of finite ordinals. -/
theorem dyadicOrdinalRadius_strict {m n : V} (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V))
    (hmn : m ∈ˢ n) : RealLT (dyadicOrdinalRadius n) (dyadicOrdinalRadius m) := by
  have hc := rationalOrdinalSet_eq_rationalSet (V := V)
  have hm' : dyadicOrdinalWeight m ∈ˢ (rationalSet : V) := hc ▸ dyadicOrdinalWeight_mem hm
  have hn' : dyadicOrdinalWeight n ∈ˢ (rationalSet : V) := hc ▸ dyadicOrdinalWeight_mem hn
  unfold dyadicOrdinalRadius
  rw [ordinalRationalPrincipalCut_eq (dyadicOrdinalWeight_mem hm),
    ordinalRationalPrincipalCut_eq (dyadicOrdinalWeight_mem hn)]
  exact (rationalReal_lt_iff hn' hm').mpr ((rationalOrdinalLT_iff hn' hm').mp (dyadicOrdinalWeight_strict hm hn hmn))

/-- **Source:** Jech, Chapter 4, shrinking Baire radii, p. 42.
**Statement:** Increasing an ordinal index weakly decreases the radius.
**Proof:** Read an ordinal inclusion as equality or membership and use strict decrease in the latter case.
**Formalization:** The resulting non-strict comparison is cut inclusion. -/
theorem dyadicOrdinalRadius_antitone {m n : V} (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V))
    (hmn : m ⊆ˢ n) : dyadicOrdinalRadius n ⊆ˢ dyadicOrdinalRadius m := by
  rcases ((ordinal_natural hm).subset_iff (ordinal_natural hn)).mp hmn with he | hlt
  · exact he ▸ Subset.refl _
  · exact (dyadicOrdinalRadius_strict hm hn hlt).1

/-- **Source:** Jech, Chapter 4, dyadic metric scale, p. 42.
**Statement:** Every ordinal dyadic radius is bounded above by the real unit.
**Proof:** Compare the weight with the ordinal rational unit and transport strict order through principal cuts.
**Formalization:** The result is inclusion between the two cuts. -/
theorem dyadicOrdinalRadius_le_one {n : V} (hn : n ∈ˢ (omega : V)) : dyadicOrdinalRadius n ⊆ˢ realOne := by
  have hw := dyadicOrdinalWeight_mem hn
  have h1 := rationalOrdinalNat_mem (vsucc_mem_omega (empty_mem_omega (V := V)))
  have hc := rationalOrdinalSet_eq_rationalSet (V := V)
  have hw' : dyadicOrdinalWeight n ∈ˢ (rationalSet : V) := hc ▸ hw
  have h1' : rationalOrdinalNat (vsucc empty) ∈ˢ (rationalSet : V) := hc ▸ h1
  have hr := (rationalReal_lt_iff hw' h1').mpr ((rationalOrdinalLT_iff hw' h1').mp (dyadicOrdinalWeight_lt_one hn))
  unfold dyadicOrdinalRadius
  rw [ordinalRationalPrincipalCut_eq hw]
  exact hr.1

/-- **Source:** Jech, Chapter 4, principal rational reals and dyadic radii, pp. 39–42.
**Statement:** The ordinal dyadic radius is in the image of the rational embedding into the real field.
**Proof:** Use the reduced ordinal dyadic weight as its preimage.
**Formalization:** The image is the actual set of principal rational cuts. -/
theorem dyadicOrdinalRadius_rationalRealImage {n : V} (hn : n ∈ˢ (omega : V)) :
    dyadicOrdinalRadius n ∈ˢ (rationalRealImage : V) := by
  unfold dyadicOrdinalRadius
  rw [ordinalRationalPrincipalCut_eq (dyadicOrdinalWeight_mem hn)]
  exact mem_image.mpr ⟨dyadicOrdinalWeight n,
    (rationalOrdinalSet_eq_rationalSet (V := V)) ▸ dyadicOrdinalWeight_mem hn, rfl⟩

/-- **Source:** Jech, Chapter 4, dyadic halving for metric constructions, pp. 40–44.
**Statement:** Adding two ordinal real radii at the next index gives the current radius.
**Proof:** Principal cuts preserve rational sums, so apply the internal rational doubling equation.
**Formalization:** The resulting equality is equality of the real cuts. -/
theorem dyadicOrdinalRadius_double {n : V} (hn : n ∈ˢ (omega : V)) :
    realAdd (dyadicOrdinalRadius (vsucc n)) (dyadicOrdinalRadius (vsucc n)) = dyadicOrdinalRadius n := by
  have hs := dyadicOrdinalWeight_mem (vsucc_mem_omega hn)
  have hs' : dyadicOrdinalWeight (vsucc n) ∈ˢ (rationalSet : V) :=
    (rationalOrdinalSet_eq_rationalSet (V := V)) ▸ hs
  unfold dyadicOrdinalRadius
  rw [ordinalRationalPrincipalCut_eq hs, ordinalRationalPrincipalCut_eq (dyadicOrdinalWeight_mem hn),
    (rationalReal_add_neg hs' hs').1, ← add_eq_on_rationals hs' hs', dyadicOrdinalWeight_double hn]

/-- **Source:** Jech, Chapter 4, dyadic halving for metric constructions, pp. 40–44.
**Statement:** The first ordinal dyadic radius added to itself is the real unit.
**Proof:** Principal cuts preserve rational sums and the first ordinal rational weight doubles to one.
**Formalization:** The equality compares the actual lower cuts. -/
theorem dyadicOrdinalRadius_first_double :
    realAdd (dyadicOrdinalRadius (empty : V)) (dyadicOrdinalRadius empty) = realOne := by
  have hw := dyadicOrdinalWeight_mem (empty_mem_omega (V := V))
  have hw' : dyadicOrdinalWeight (empty : V) ∈ˢ rationalSet :=
    (rationalOrdinalSet_eq_rationalSet (V := V)) ▸ hw
  unfold dyadicOrdinalRadius
  rw [ordinalRationalPrincipalCut_eq hw, (rationalReal_add_neg hw' hw').1,
    ← add_eq_on_rationals hw' hw', dyadicOrdinalWeight_first_double]
  rfl

/-- **Source:** Jech, Chapter 4, dyadic metric scale, p. 42.
**Statement:** For a positive real cut there is a smaller ordinal radius on omega.
**Proof:** Choose a positive principal cut below the given cut using rational density,
then use the ordinal denominator of that rational to find a smaller dyadic cut.
**Formalization:** The witness is an actual rational denominator in omega. -/
theorem dyadicOrdinalRadius_small {e : V} (he : e ∈ˢ (realSet : V)) (hpos : RealLT realZero e) :
    ∃ n, n ∈ˢ (omega : V) ∧ RealLT (dyadicOrdinalRadius n) e := by
  obtain ⟨y, hy, hzy, hye⟩ := rationalRealImage_dense.2 realZero real_zero_one_mem.1 e he hpos
  have hy' : y ∈ˢ image rationalReal (rationalSet : V) := hy
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hy'
  have hc := rationalOrdinalSet_eq_rationalSet (V := V)
  have h0 : rationalOrdinalNat empty ∈ˢ (rationalSet : V) := hc ▸ rationalOrdinalNat_mem empty_mem_omega
  have hqpos := (rationalOrdinalLT_iff h0 hq).mpr ((rationalReal_lt_iff h0 hq).mp hzy)
  obtain ⟨n, hn, hlt⟩ := dyadicOrdinalWeight_small (hc.symm ▸ hq) hqpos
  have hw := dyadicOrdinalWeight_mem hn
  have hw' : dyadicOrdinalWeight n ∈ˢ (rationalSet : V) := hc ▸ hw
  refine ⟨n, hn, ?_⟩
  unfold dyadicOrdinalRadius
  rw [ordinalRationalPrincipalCut_eq hw]
  exact ((rationalReal_lt_iff hw' hq).mpr ((rationalOrdinalLT_iff hw' hq).mp hlt)).trans hye

/-- **Source:** Jech, Chapter 4, vanishing metric scales, pp. 40–44.
**Statement:** Eventually every ordinal dyadic radius lies below a prescribed positive real cut.
**Proof:** Find a smaller radius, then apply the antitone comparison at every later index.
**Formalization:** The tail has an internal natural bound. -/
theorem dyadicOrdinalRadius_small_tail {e : V} (he : e ∈ˢ (realSet : V)) (hpos : RealLT realZero e) :
    ∃ N, N ∈ˢ (omega : V) ∧ ∀ n, n ∈ˢ (omega : V) → N ⊆ˢ n → RealLT (dyadicOrdinalRadius n) e := by
  obtain ⟨N, hN, hs⟩ := dyadicOrdinalRadius_small he hpos
  exact ⟨N, hN, fun n hn hsub => RealLT.of_subset_of_lt (dyadicOrdinalRadius_antitone hN hn hsub) hs⟩

end Jech.Chapter04
