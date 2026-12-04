import Jech.Chapter02.ArithmeticExercises
import Jech.Chapter02.FiniteOrdinalMultiplication
import Jech.Chapter04.DedekindCompletion
import Jech.Chapter04.IntegerOrdinalRing
import Jech.Chapter04.RationalOrdinalNormalization

/-!
# Dyadic weights and radii on the internal naturals

The weight at an internal natural ordinal is the reduced fraction with
numerator one and denominator the corresponding successor power of two.
The radius is its principal cut in the rational ordinal order. This
construction uses the actual finite ordinal index throughout.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, natural embedding into the rational field, pp. 37–39.
**Definition:** Embed a finite ordinal as the rational pair with that nonnegative numerator and denominator one.
**Rationale:** Every integer numerator is already reduced with denominator one.
**Formalization:** The pair uses the first tag of the existing integer carrier. -/
noncomputable def rationalOrdinalNat (n : V) : V := kpair (sumLeft n) (vsucc empty)

/-- **Source:** Jech, Chapter 4, natural embedding into the reals, pp. 37–39.
**Definition:** A real natural numeral is the principal ordinal rational cut of its fraction over one.
**Rationale:** The principal cut embeds the ordinal rational numeral into the constructed order.
**Formalization:** Both the rational order and its bounding carrier come from the ordinal rational construction. -/
noncomputable def realOrdinalNat (n : V) : V :=
  principalCut RationalOrdinalLT rationalOrdinalSet (rationalOrdinalNat n)

/-- **Source:** Jech, Chapter 4, Baire metric scale, p. 42.
**Definition:** The dyadic denominator is two to the successor of the given finite ordinal.
**Rationale:** This makes the first weight one half and halves each succeeding weight.
**Formalization:** Power and successor are internal ordinal operations. -/
noncomputable def dyadicOrdinalDenominator (n : V) : V := ordinalPower (vsucc (vsucc empty)) (vsucc n)

/-- **Source:** Jech, Chapter 4, Baire metric scale, p. 42.
**Definition:** The dyadic weight is the rational pair with numerator one and the ordinal dyadic denominator.
**Rationale:** Numerator one makes the pair reduced.
**Formalization:** The actual internal fraction code is given directly. -/
noncomputable def dyadicOrdinalWeight (n : V) : V := kpair (sumLeft (vsucc empty)) (dyadicOrdinalDenominator n)

/-- **Source:** Jech, Chapter 4, Baire metric scale, p. 42.
**Definition:** The dyadic radius is the principal ordinal rational cut of its dyadic weight.
**Rationale:** This realizes the metric scale as a real set.
**Formalization:** The cut is separated from the ordinal rational carrier. -/
noncomputable def dyadicOrdinalRadius (n : V) : V := principalCut RationalOrdinalLT rationalOrdinalSet (dyadicOrdinalWeight n)

private theorem sumLeft_mem_integerSet {n : V} (hn : n ∈ˢ (omega : V)) : sumLeft n ∈ˢ (integerSet : V) :=
  mem_cardinalSumCarrier.mpr (Or.inl ⟨n, hn, rfl⟩)

/-- **Source:** Jech, Chapter 4, natural embedding into the rational field, pp. 37–39.
**Statement:** A finite ordinal over one is a reduced rational code.
**Proof:** Every divisor of the denominator one equals one.
**Formalization:** Both divisor and denominator are internal finite ordinals. -/
theorem rationalOrdinalNat_mem {n : V} (hn : n ∈ˢ (omega : V)) : rationalOrdinalNat n ∈ˢ (rationalOrdinalSet : V) :=
  kpair_mem_rationalOrdinalSet.mpr ⟨sumLeft_mem_integerSet hn, vsucc_mem_omega empty_mem_omega,
    vsucc_ne_empty empty, fun _ hd _ h => finiteOrdinalDivides_one hd h⟩

/-- **Source:** Jech, Chapter 4, Baire metric scale, p. 42.
**Statement:** Every dyadic denominator at a natural index is a finite ordinal.
**Proof:** The exponent is finite and finite ordinal powers remain finite.
**Formalization:** No conversion of the index is required. -/
theorem dyadicOrdinalDenominator_mem {n : V} (hn : n ∈ˢ (omega : V)) :
    dyadicOrdinalDenominator n ∈ˢ (omega : V) :=
  ordinalPower_mem_omega (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega)) (vsucc_mem_omega hn)

/-- **Source:** Jech, Chapter 4, Baire metric scale, p. 42.
**Statement:** Every dyadic denominator at a natural index is greater than one.
**Proof:** A successor exponent exceeds zero, and powers of two strictly increase.
**Formalization:** The inequality is membership of the ordinal one. -/
theorem one_mem_dyadicOrdinalDenominator {n : V} (hn : n ∈ˢ (omega : V)) :
    vsucc empty ∈ˢ dyadicOrdinalDenominator n := by
  have h := ordinalPower_strictMono ordinal_empty.succ.succ (self_mem_vsucc (vsucc (empty : V)))
    (ordinal_natural hn).succ ((ordinal_natural hn).succ.zero_mem_iff.mpr (vsucc_ne_empty n))
  rwa [ordinalPower_zero] at h

/-- **Source:** Jech, Chapter 4, Baire metric scale, p. 42.
**Statement:** Dyadic weights at natural indices are reduced ordinal rational codes.
**Proof:** The power denominator is positive and the numerator has absolute magnitude one.
**Formalization:** The rational code stays in the actual reduced carrier. -/
theorem dyadicOrdinalWeight_mem {n : V} (hn : n ∈ˢ (omega : V)) :
    dyadicOrdinalWeight n ∈ˢ (rationalOrdinalSet : V) := by
  apply kpair_mem_rationalOrdinalSet.mpr
  refine ⟨sumLeft_mem_integerSet (vsucc_mem_omega empty_mem_omega), dyadicOrdinalDenominator_mem hn,
    ne_empty_of_mem (one_mem_dyadicOrdinalDenominator hn), ?_⟩
  intro d hd h _
  rw [integerAbsoluteOrdinal_left] at h
  exact finiteOrdinalDivides_one hd h

private theorem integerOrdinalAdd_sumLeft {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    integerOrdinalAdd (sumLeft a) (sumLeft b) = sumLeft (ordinalAdd a b) := by
  simp only [integerOrdinalAdd, (integerOrdinalParts_left a).1, (integerOrdinalParts_left a).2,
    (integerOrdinalParts_left b).1, (integerOrdinalParts_left b).2, ordinalAdd_zero]
  exact integerOfOrdinalDifference_zero_right (ordinalAdd_mem_omega ha hb)

private theorem integerOrdinalMul_sumLeft {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    integerOrdinalMul (sumLeft a) (sumLeft b) = sumLeft (ordinalMul a b) := by
  simp only [integerOrdinalMul, (integerOrdinalParts_left a).1, (integerOrdinalParts_left a).2,
    (integerOrdinalParts_left b).1, (integerOrdinalParts_left b).2, ordinalMul_zero,
    ordinalMul_zero_left (ordinal_natural hb), ordinalAdd_zero]
  exact integerOfOrdinalDifference_zero_right (ordinalMul_mem_omega ha hb)

private theorem integerOrdinalLT_sumLeft {a b : V} : IntegerOrdinalLT (sumLeft a) (sumLeft b) ↔ a ∈ˢ b := by
  simp only [IntegerOrdinalLT, (integerOrdinalParts_left a).1, (integerOrdinalParts_left a).2,
    (integerOrdinalParts_left b).1, (integerOrdinalParts_left b).2, ordinalAdd_zero]

private theorem rationalOrdinalNormalize_nat {n : V} (hn : n ∈ˢ (omega : V)) :
    rationalOrdinalNormalize (sumLeft n) (vsucc empty) = rationalOrdinalNat n := by
  apply rationalOrdinalNormalize_eq_of_reduced (sumLeft_mem_integerSet hn)
    (vsucc_mem_omega empty_mem_omega) (vsucc_ne_empty empty) (rationalOrdinalNat_mem hn)
  rw [rationalOrdinalNat, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, natural embedding into the rational field, pp. 37–39.
**Statement:** The rational numeral of an ordinal successor is its predecessor's numeral plus one.
**Proof:** Add the numerators over the common unit denominator. Reducedness forces every
equivalent reduced fraction to retain that denominator.
**Formalization:** Normalization and the successor equation use only the ordinal rational operations. -/
theorem rationalOrdinalNat_succ {n : V} (hn : n ∈ˢ (omega : V)) :
    rationalOrdinalNat (vsucc n) = rationalOrdinalAdd (rationalOrdinalNat n) (rationalOrdinalNat (vsucc empty)) := by
  have h1 := vsucc_mem_omega (empty_mem_omega (V := V))
  unfold rationalOrdinalAdd
  simp only [rationalOrdinalNat, pairFirst_kpair, pairSecond_kpair]
  rw [integerOrdinalMul_sumLeft hn h1, integerOrdinalMul_sumLeft h1 h1,
    ordinalMul_one (ordinal_natural hn), ordinalMul_one ordinal_empty.succ, integerOrdinalAdd_sumLeft hn h1,
    ordinalAdd_one]
  exact (rationalOrdinalNormalize_nat (vsucc_mem_omega hn)).symm

/-- **Source:** Jech, Chapter 4, positive Baire metric weights, p. 42.
**Statement:** Every dyadic weight at an internal natural index is strictly positive in the ordinal rational order.
**Proof:** Its comparison with zero reduces to the comparison of the cross products zero and one.
**Formalization:** The computation uses tagged integer multiplication and ordinal membership. -/
theorem dyadicOrdinalWeight_pos {n : V} (hn : n ∈ˢ (omega : V)) :
    RationalOrdinalLT (rationalOrdinalNat empty) (dyadicOrdinalWeight n) := by
  have h1 := vsucc_mem_omega (empty_mem_omega (V := V))
  unfold RationalOrdinalLT rationalOrdinalNat dyadicOrdinalWeight
  rw [pairFirst_kpair, pairFirst_kpair, pairSecond_kpair, pairSecond_kpair,
    integerOrdinalMul_sumLeft empty_mem_omega (dyadicOrdinalDenominator_mem hn),
    integerOrdinalMul_sumLeft h1 h1, ordinalMul_zero_left (ordinal_natural (dyadicOrdinalDenominator_mem hn)),
    ordinalMul_one ordinal_empty.succ, integerOrdinalLT_sumLeft]
  exact self_mem_vsucc empty

/-- **Source:** Jech, Chapter 4, positive Baire metric weights, p. 42.
**Statement:** Every dyadic weight at an internal natural index is strictly less than one.
**Proof:** Cross multiplication reduces the comparison to one belonging to the denominator.
**Formalization:** Both rational inputs are internal reduced pairs. -/
theorem dyadicOrdinalWeight_lt_one {n : V} (hn : n ∈ˢ (omega : V)) :
    RationalOrdinalLT (dyadicOrdinalWeight n) (rationalOrdinalNat (vsucc empty)) := by
  have h1 := vsucc_mem_omega (empty_mem_omega (V := V))
  unfold RationalOrdinalLT rationalOrdinalNat dyadicOrdinalWeight
  rw [pairFirst_kpair, pairFirst_kpair, pairSecond_kpair, pairSecond_kpair,
    integerOrdinalMul_sumLeft h1 h1, integerOrdinalMul_sumLeft h1 (dyadicOrdinalDenominator_mem hn),
    ordinalMul_one ordinal_empty.succ, ordinalMul_one_left (ordinal_natural (dyadicOrdinalDenominator_mem hn)),
    integerOrdinalLT_sumLeft]
  exact one_mem_dyadicOrdinalDenominator hn

/-- **Source:** Jech, Chapter 4, shrinking Baire metric weights, p. 42.
**Statement:** Increasing an internal natural index strictly decreases its ordinal rational dyadic weight.
**Proof:** Cross multiplication reduces the claim to strict increase of the power denominators.
**Formalization:** Both index and denominator comparisons are ordinal membership. -/
theorem dyadicOrdinalWeight_strict {m n : V} (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V))
    (hmn : m ∈ˢ n) : RationalOrdinalLT (dyadicOrdinalWeight n) (dyadicOrdinalWeight m) := by
  have h1 := vsucc_mem_omega (empty_mem_omega (V := V))
  have hmn' : vsucc m ∈ˢ vsucc n := by
    have h := (ordinal_natural hn).succ_subset_iff.mpr hmn
    rcases ((ordinal_natural hm).succ.subset_iff (ordinal_natural hn)).mp h with he | hl
    · exact mem_vsucc.mpr (Or.inr he)
    · exact mem_vsucc.mpr (Or.inl hl)
  unfold RationalOrdinalLT dyadicOrdinalWeight
  rw [pairFirst_kpair, pairFirst_kpair, pairSecond_kpair, pairSecond_kpair,
    integerOrdinalMul_sumLeft h1 (dyadicOrdinalDenominator_mem hm),
    integerOrdinalMul_sumLeft h1 (dyadicOrdinalDenominator_mem hn),
    ordinalMul_one_left (ordinal_natural (dyadicOrdinalDenominator_mem hm)),
    ordinalMul_one_left (ordinal_natural (dyadicOrdinalDenominator_mem hn)), integerOrdinalLT_sumLeft]
  exact ordinalPower_strictMono ordinal_empty.succ.succ (self_mem_vsucc (vsucc empty)) (ordinal_natural hn).succ hmn'

private theorem ordinalMul_internalTwo {a : V} (ha : IsOrdinal a) :
    ordinalMul a (vsucc (vsucc empty)) = ordinalAdd a a := by
  rw [ordinalMul_succ _ ordinal_empty.succ, ordinalMul_one ha]

private theorem dyadicOrdinalDenominator_above {n : V} (hn : n ∈ˢ (omega : V)) :
    n ∈ˢ dyadicOrdinalDenominator n := by
  refine natural_induction (fun i => i ∈ˢ dyadicOrdinalDenominator i) ?_ ?_ hn
  · exact (ordinal_natural (dyadicOrdinalDenominator_mem empty_mem_omega)).transitive _ _
      (one_mem_dyadicOrdinalDenominator empty_mem_omega) (self_mem_vsucc empty)
  · intro i hi ih
    let d := dyadicOrdinalDenominator i
    have hd := ordinal_natural (dyadicOrdinalDenominator_mem hi)
    have hd0 : d ≠ empty := ne_empty_of_mem (one_mem_dyadicOrdinalDenominator hi)
    have hg : d ∈ˢ ordinalAdd d d := ordinalAdd_lt_of_ne_zero hd hd hd0
    have hsub : vsucc i ⊆ˢ d := hd.succ_subset_iff.mpr ih
    have hnext : dyadicOrdinalDenominator (vsucc i) = ordinalAdd d d :=
      (ordinalPower_succ (vsucc (vsucc empty)) (ordinal_natural hi).succ).trans (ordinalMul_internalTwo hd)
    rw [hnext]
    rcases ((ordinal_natural hi).succ.subset_iff hd).mp hsub with he | hl
    · exact he.symm ▸ hg
    · exact (ordinal_add hd hd).transitive _ _ hg hl

private theorem positiveInteger_sumLeft {a : V} (ha : a ∈ˢ (integerSet : V))
    (h : IntegerOrdinalLT (sumLeft empty) a) : ∃ n, n ∈ˢ (omega : V) ∧ n ≠ empty ∧ a = sumLeft n := by
  rcases mem_cardinalSumCarrier.mp ha with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
  · exact ⟨n, hn, ne_empty_of_mem (integerOrdinalLT_sumLeft.mp h), rfl⟩
  · unfold IntegerOrdinalLT at h
    rw [(integerOrdinalParts_left (empty : V)).1, (integerOrdinalParts_left (empty : V)).2,
      (integerOrdinalParts_right n).1, (integerOrdinalParts_right n).2,
      ordinalAdd_zero, ordinalAdd_zero_left (ordinal_natural hn).succ] at h
    exact (not_mem_empty _ h).elim

/-- **Source:** Jech, Chapter 4, arbitrarily small metric scales, pp. 40–44.
**Statement:** Some dyadic weight is below each positive ordinal rational.
**Proof:** Use its denominator as the index. The dyadic power exceeds that denominator,
and multiplying the power by the positive numerator can only increase it.
**Formalization:** The resulting index is the actual denominator, an element of omega. -/
theorem dyadicOrdinalWeight_small {q : V} (hq : q ∈ˢ (rationalOrdinalSet : V))
    (hpos : RationalOrdinalLT (rationalOrdinalNat empty) q) :
    ∃ n, n ∈ˢ (omega : V) ∧ RationalOrdinalLT (dyadicOrdinalWeight n) q := by
  obtain ⟨a, _, b, _, rfl⟩ := mem_prod.mp (mem_sep.mp hq).1
  obtain ⟨ha, hb, _, _⟩ := kpair_mem_rationalOrdinalSet.mp hq
  unfold RationalOrdinalLT rationalOrdinalNat at hpos
  rw [pairFirst_kpair, pairFirst_kpair, pairSecond_kpair, pairSecond_kpair,
    integerOrdinalMul_sumLeft empty_mem_omega hb, ordinalMul_zero_left (ordinal_natural hb),
    integerOrdinalMul_one ha] at hpos
  obtain ⟨p, hp, hp0, hsign⟩ := positiveInteger_sumLeft ha hpos
  subst a
  refine ⟨b, hb, ?_⟩
  let d := dyadicOrdinalDenominator b
  have hd := dyadicOrdinalDenominator_mem hb
  have h1 := vsucc_mem_omega (empty_mem_omega (V := V))
  have hsub : vsucc empty ⊆ˢ p := (ordinal_natural hp).succ_subset_iff.mpr
    ((ordinal_natural hp).zero_mem_iff.mpr hp0)
  have hm := ordinalMul_mono_left ordinal_empty.succ (ordinal_natural hp) (ordinal_natural hd) hsub
  rw [ordinalMul_one_left (ordinal_natural hd)] at hm
  unfold RationalOrdinalLT dyadicOrdinalWeight
  rw [pairFirst_kpair, pairFirst_kpair, pairSecond_kpair, pairSecond_kpair,
    integerOrdinalMul_sumLeft h1 hb, ordinalMul_one_left (ordinal_natural hb),
    integerOrdinalMul_sumLeft hp hd, integerOrdinalLT_sumLeft]
  exact hm b (dyadicOrdinalDenominator_above hb)

/-- **Source:** Jech, Chapter 4, Baire metric weights, p. 42.
**Definition:** The dyadic weight graph assigns a normalized ordinal rational weight to each finite ordinal.
**Rationale:** The same graph can supply weights for finite sums or cut-valued radii.
**Formalization:** Separation is bounded by the product of omega and the reduced rational carrier. -/
noncomputable def dyadicOrdinalWeightGraph : V := boundedGraph omega rationalOrdinalSet dyadicOrdinalWeight

/-- **Source:** Jech, Chapter 4, Baire metric weights, p. 42.
**Statement:** The dyadic weight graph is a total function on omega into the reduced rational carrier.
**Proof:** The preceding closure theorem bounds every graph value.
**Formalization:** Its domain and codomain are the stated internal sets. -/
theorem dyadicOrdinalWeightGraph_isFunction :
    IsFunctionFrom (dyadicOrdinalWeightGraph : V) omega rationalOrdinalSet :=
  boundedGraph_isFunctionFrom (fun _ => dyadicOrdinalWeight_mem)

/-- **Source:** Jech, Chapter 4, Baire metric weights, p. 42.
**Statement:** The graph value at a natural index is its normalized dyadic weight.
**Proof:** Evaluate the bounded graph at the given index.
**Formalization:** The result is a rational pair in the internal carrier. -/
theorem dyadicOrdinalWeightGraph_value {n : V} (hn : n ∈ˢ (omega : V)) :
    value dyadicOrdinalWeightGraph n = dyadicOrdinalWeight n := value_boundedGraph hn (dyadicOrdinalWeight_mem hn)

/-- **Source:** Jech, Chapter 4, dyadic weights for binary cylinders, pp.42,44.
**Statement:** Two copies of the unit fraction with twice a positive natural denominator sum to the original unit fraction.
**Proof:** The raw sum has the same cross product as the reduced fraction with the original denominator.
**Formalization:** Internal ordinal multiplication and rational normalization compute the exact reduced pair. -/
theorem rationalOrdinalUnitFraction_double {d : V} (hd : d ∈ˢ (omega : V)) (hd0 : d ≠ empty) :
    let e := ordinalMul d (vsucc (vsucc empty))
    rationalOrdinalAdd (kpair (sumLeft (vsucc empty)) e) (kpair (sumLeft (vsucc empty)) e) =
      kpair (sumLeft (vsucc empty)) d := by
  let e := ordinalMul d (vsucc (vsucc empty))
  let a := ordinalAdd e e
  let b := ordinalMul e e
  let t := vsucc (vsucc (empty : V))
  have h1 := vsucc_mem_omega (empty_mem_omega (V := V))
  have ht : t ∈ˢ (omega : V) := vsucc_mem_omega h1
  have he : e ∈ˢ (omega : V) := ordinalMul_mem_omega hd ht
  have ha : a ∈ˢ (omega : V) := ordinalAdd_mem_omega he he
  have hb : b ∈ˢ (omega : V) := ordinalMul_mem_omega he he
  have he0 : e ≠ empty := ordinalMul_ne_zero (ordinal_natural hd) hd0 (ordinal_natural ht) (vsucc_ne_empty _)
  have hb0 : b ≠ empty := ordinalMul_ne_zero (ordinal_natural he) he0 (ordinal_natural he) he0
  have hnext : e = ordinalMul d t := rfl
  have htwice : ordinalMul e t = a := ordinalMul_internalTwo (ordinal_natural he)
  have hprod : b = ordinalMul a d := by
    calc
      b = ordinalMul e (ordinalMul d t) := congrArg (ordinalMul e) hnext
      _ = ordinalMul e (ordinalMul t d) := congrArg (ordinalMul e) (ordinalMul_comm_finite hd ht)
      _ = ordinalMul (ordinalMul e t) d := ordinalMul_assoc (ordinal_natural he) (ordinal_natural ht)
        (ordinal_natural hd)
      _ = ordinalMul a d := congrArg (fun q => ordinalMul q d) htwice
  have hexp : rationalOrdinalAdd (kpair (sumLeft (vsucc empty)) e) (kpair (sumLeft (vsucc empty)) e) =
      rationalOrdinalNormalize (sumLeft a) b := by
    change rationalOrdinalAdd (kpair (sumLeft (vsucc empty)) e) (kpair (sumLeft (vsucc empty)) e) = _
    simp only [rationalOrdinalAdd, pairFirst_kpair, pairSecond_kpair, integerOrdinalMul_sumLeft h1 he,
      ordinalMul_one_left (ordinal_natural he), integerOrdinalAdd_sumLeft he he]
    rfl
  change rationalOrdinalAdd (kpair (sumLeft (vsucc empty)) e) (kpair (sumLeft (vsucc empty)) e) = _
  rw [hexp]
  apply rationalOrdinalNormalize_eq_of_reduced (sumLeft_mem_integerSet ha) hb hb0
  · refine kpair_mem_rationalOrdinalSet.mpr ⟨sumLeft_mem_integerSet h1, hd, hd0, ?_⟩
    intro i hi h _
    rw [integerAbsoluteOrdinal_left] at h
    exact finiteOrdinalDivides_one hi h
  · change integerOrdinalMul (sumLeft a) (sumLeft (pairSecond (kpair (sumLeft (vsucc empty)) d))) =
    integerOrdinalMul (pairFirst (kpair (sumLeft (vsucc empty)) d)) (sumLeft b)
    rw [pairSecond_kpair, pairFirst_kpair, integerOrdinalMul_sumLeft ha hd, integerOrdinalMul_sumLeft h1 hb,
      ordinalMul_one_left (ordinal_natural hb), hprod]

/-- **Source:** Jech, Chapter 4, dyadic metric scale, p. 42.
**Statement:** Adding the next ordinal rational weight to itself yields the current weight.
**Proof:** The next denominator is twice the current one, and the unit-fraction doubling identity gives the result.
**Formalization:** The equality concerns the actual reduced ordinal rational weights. -/
theorem dyadicOrdinalWeight_double {n : V} (hn : n ∈ˢ (omega : V)) :
    rationalOrdinalAdd (dyadicOrdinalWeight (vsucc n)) (dyadicOrdinalWeight (vsucc n)) = dyadicOrdinalWeight n := by
  have hnext : dyadicOrdinalDenominator (vsucc n) =
      ordinalMul (dyadicOrdinalDenominator n) (vsucc (vsucc empty)) :=
    ordinalPower_succ _ (ordinal_natural hn).succ
  unfold dyadicOrdinalWeight
  rw [hnext]
  exact rationalOrdinalUnitFraction_double (dyadicOrdinalDenominator_mem hn)
    (ne_empty_of_mem (one_mem_dyadicOrdinalDenominator hn))

/-- **Source:** Jech, Chapter 4, the first Baire metric weight, p. 42.
**Statement:** Doubling the first ordinal rational dyadic weight gives the unit fraction.
**Proof:** The first denominator is the unit ordinal multiplied by two. Apply unit-fraction doubling.
**Formalization:** The numerator and the two denominators are internal ordinal codes. -/
theorem dyadicOrdinalWeight_first_double :
    rationalOrdinalAdd (dyadicOrdinalWeight (empty : V)) (dyadicOrdinalWeight empty) =
      rationalOrdinalNat (vsucc empty) := by
  have hden : dyadicOrdinalDenominator (empty : V) = ordinalMul (vsucc empty) (vsucc (vsucc empty)) := by
    unfold dyadicOrdinalDenominator
    rw [ordinalPower_succ _ ordinal_empty, ordinalPower_zero]
  unfold dyadicOrdinalWeight
  rw [hden]
  exact rationalOrdinalUnitFraction_double (vsucc_mem_omega empty_mem_omega) (vsucc_ne_empty empty)

end Jech.Chapter04
