import Jech.Chapter04.DenseOrders
import Jech.Chapter04.IntegerOrdinalRing
import Jech.Chapter04.RationalOrdinalNormalization

/-!
# The order of the ordinal rational field

Multiplying a tagged integer by a positive natural scales its positive
and negative magnitudes by the same factor. Distribution rewrites the
new crossed sums as products by this factor. Strict ordinal product
comparison then preserves and reflects the original order. This allows
comparison of rational fractions using only their integer cross products.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem ordinalMul_lt_iff {k a b : V} (hk : k ∈ˢ (omega : V)) (hk0 : k ≠ empty)
    (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    ordinalMul k a ∈ˢ ordinalMul k b ↔ a ∈ˢ b := by
  have hko := ordinal_natural hk
  have hao := ordinal_natural ha
  have hbo := ordinal_natural hb
  constructor
  · intro h
    rcases hao.trichotomy hbo with hab | he | hba
    · exact hab
    · exact (not_mem_self _ (he ▸ h)).elim
    · have h' := ordinalMul_strictMono hko hk0 hao hba
      exact ((ordinal_mul hko hbo).mem_asymm h h').elim
  · exact ordinalMul_strictMono hko hk0 hbo

/-- **Source:** Jech, Chapter 4, rational order from positive denominators, pp. 37–39.
**Statement:** Multiplication by a nonzero nonnegative ordinal code preserves and reflects strict integer order.
**Proof:** Scale each positive and negative part, distribute the common ordinal factor, and cancel it in the two products.
**Formalization:** The factor is a member of omega and its sign is fixed by the first integer tag. -/
theorem integerOrdinalLT_mul_nat_iff {x y n : V} (hx : x ∈ˢ (integerSet : V)) (hy : y ∈ˢ integerSet)
    (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) :
    IntegerOrdinalLT (integerOrdinalMul x (sumLeft n)) (integerOrdinalMul y (sumLeft n)) ↔ IntegerOrdinalLT x y := by
  obtain ⟨hp, hna⟩ := integerOrdinalParts_mem hx
  obtain ⟨hq, hnb⟩ := integerOrdinalParts_mem hy
  obtain ⟨hxp, hxn⟩ := integerOrdinalParts_mul_nat hx hn
  obtain ⟨hyp, hyn⟩ := integerOrdinalParts_mul_nat hy hn
  unfold IntegerOrdinalLT
  rw [hxp, hxn, hyp, hyn,
    ← ordinalMul_add (ordinal_natural hn) (ordinal_natural hp) (ordinal_natural hnb),
    ← ordinalMul_add (ordinal_natural hn) (ordinal_natural hq) (ordinal_natural hna)]
  exact ordinalMul_lt_iff hn hn0 (ordinalAdd_mem_omega hp hnb) (ordinalAdd_mem_omega hq hna)

private theorem sumLeft_integer_mem {a : V} (ha : a ∈ˢ (omega : V)) : sumLeft a ∈ˢ (integerSet : V) :=
  mem_cardinalSumCarrier.mpr (Or.inl ⟨a, ha, rfl⟩)

private theorem integerOrdinalMul_swap_nat {x a b : V} (hx : x ∈ˢ integerSet)
    (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    integerOrdinalMul (integerOrdinalMul x (sumLeft a)) (sumLeft b) =
      integerOrdinalMul (integerOrdinalMul x (sumLeft b)) (sumLeft a) := by
  have hxa := integerOrdinalMul_mem hx (sumLeft_integer_mem ha)
  have hxb := integerOrdinalMul_mem hx (sumLeft_integer_mem hb)
  have ⟨hp, hn⟩ := integerOrdinalParts_mem hx
  apply integerOrdinalParts_injective (integerOrdinalMul_mem hxa (sumLeft_integer_mem hb))
    (integerOrdinalMul_mem hxb (sumLeft_integer_mem ha))
  · rw [(integerOrdinalParts_mul_nat hxa hb).1, (integerOrdinalParts_mul_nat hxb ha).1,
      (integerOrdinalParts_mul_nat hx ha).1, (integerOrdinalParts_mul_nat hx hb).1,
      ordinalMul_left_comm_finite hb ha hp]
  · rw [(integerOrdinalParts_mul_nat hxa hb).2, (integerOrdinalParts_mul_nat hxb ha).2,
      (integerOrdinalParts_mul_nat hx ha).2, (integerOrdinalParts_mul_nat hx hb).2,
      ordinalMul_left_comm_finite hb ha hn]

private theorem rationalOrdinal_parts_mem {p : V} (hp : p ∈ˢ (rationalOrdinalSet : V)) :
    pairFirst p ∈ˢ (integerSet : V) ∧ pairSecond p ∈ˢ (omega : V) ∧ pairSecond p ≠ empty := by
  obtain ⟨a, _, b, _, rfl⟩ := mem_prod.mp (mem_sep.mp hp).1
  obtain ⟨ha, hb, hne, _⟩ := kpair_mem_rationalOrdinalSet.mp hp
  simpa only [pairFirst_kpair, pairSecond_kpair] using And.intro ha (And.intro hb hne)

private theorem equivalent_fraction_order {a b A B c d : V}
    (ha : a ∈ˢ (integerSet : V)) (hA : A ∈ˢ integerSet) (hc : c ∈ˢ integerSet)
    (hb : b ∈ˢ (omega : V)) (hb0 : b ≠ empty) (hB : B ∈ˢ (omega : V)) (hB0 : B ≠ empty)
    (hd : d ∈ˢ (omega : V))
    (he : integerOrdinalMul a (sumLeft B) = integerOrdinalMul A (sumLeft b)) :
    (IntegerOrdinalLT (integerOrdinalMul a (sumLeft d)) (integerOrdinalMul c (sumLeft b)) ↔
      IntegerOrdinalLT (integerOrdinalMul A (sumLeft d)) (integerOrdinalMul c (sumLeft B))) ∧
    (IntegerOrdinalLT (integerOrdinalMul c (sumLeft b)) (integerOrdinalMul a (sumLeft d)) ↔
      IntegerOrdinalLT (integerOrdinalMul c (sumLeft B)) (integerOrdinalMul A (sumLeft d))) := by
  have hAD := integerOrdinalMul_mem hA (sumLeft_integer_mem hd)
  have hCB := integerOrdinalMul_mem hc (sumLeft_integer_mem hB)
  have had := integerOrdinalMul_mem ha (sumLeft_integer_mem hd)
  have hcb := integerOrdinalMul_mem hc (sumLeft_integer_mem hb)
  have h₁ : integerOrdinalMul (integerOrdinalMul a (sumLeft d)) (sumLeft B) =
      integerOrdinalMul (integerOrdinalMul A (sumLeft d)) (sumLeft b) := by
    rw [integerOrdinalMul_swap_nat ha hd hB, he, integerOrdinalMul_swap_nat hA hb hd]
  have h₂ := integerOrdinalMul_swap_nat hc hb hB
  constructor
  · rw [← integerOrdinalLT_mul_nat_iff had hcb hB hB0, ← integerOrdinalLT_mul_nat_iff hAD hCB hb hb0, h₁, h₂]
  · rw [← integerOrdinalLT_mul_nat_iff hcb had hB hB0, ← integerOrdinalLT_mul_nat_iff hCB hAD hb hb0, h₁, h₂]

/-- **Source:** Jech, Chapter 4, rational order from positive denominators, pp. 37–39.
**Statement:** Comparing two normalized ordinal fractions is equivalent to comparing the cross products of their raw pairs.
**Proof:** Replace each fraction by its reduced code in turn. Multiply both sides by the other
denominator and identify the resulting products, then cancel that positive factor.
**Formalization:** Both the comparisons and the normalization equations use internal integer multiplication. -/
theorem rationalOrdinalNormalize_lt_iff {a b c d : V} (ha : a ∈ˢ (integerSet : V)) (hc : c ∈ˢ integerSet)
    (hb : b ∈ˢ (omega : V)) (hb0 : b ≠ empty) (hd : d ∈ˢ (omega : V)) (hd0 : d ≠ empty) :
    RationalOrdinalLT (rationalOrdinalNormalize a b) (rationalOrdinalNormalize c d) ↔
      IntegerOrdinalLT (integerOrdinalMul a (sumLeft d)) (integerOrdinalMul c (sumLeft b)) := by
  obtain ⟨hp, hp_eq⟩ := rationalOrdinalNormalize_spec ha hb hb0
  obtain ⟨hq, hq_eq⟩ := rationalOrdinalNormalize_spec hc hd hd0
  obtain ⟨hA, hB, hB0⟩ := rationalOrdinal_parts_mem hp
  obtain ⟨hC, hD, hD0⟩ := rationalOrdinal_parts_mem hq
  exact ((equivalent_fraction_order ha hA hc hb hb0 hB hB0 hd hp_eq).1.trans
    (equivalent_fraction_order hc hC hA hd hd0 hD hD0 hB hq_eq).2).symm

/-- **Source:** Jech, Chapter 4, normalized rationals and their order, pp. 37–39.
**Statement:** Two reduced ordinal rational pairs with equal crossed products coincide.
**Proof:** Normalize either pair and apply the unique reduced representative theorem to both candidates.
**Formalization:** The equality compares the original internal rational sets. -/
theorem rationalOrdinal_eq_of_cross {p q : V} (hp : p ∈ˢ (rationalOrdinalSet : V))
    (hq : q ∈ˢ (rationalOrdinalSet : V))
    (he : integerOrdinalMul (pairFirst p) (sumLeft (pairSecond q)) =
      integerOrdinalMul (pairFirst q) (sumLeft (pairSecond p))) : p = q := by
  obtain ⟨ha, hb, hb0⟩ := rationalOrdinal_parts_mem hp
  exact (rationalOrdinalNormalize_eq_of_reduced ha hb hb0 hp rfl).symm.trans
    (rationalOrdinalNormalize_eq_of_reduced ha hb hb0 hq he)

private theorem rationalOrdinalLT_trans {p q r : V} (hp : p ∈ˢ (rationalOrdinalSet : V))
    (hq : q ∈ˢ (rationalOrdinalSet : V)) (hr : r ∈ˢ (rationalOrdinalSet : V))
    (hpq : RationalOrdinalLT p q) (hqr : RationalOrdinalLT q r) : RationalOrdinalLT p r := by
  obtain ⟨ha, hb, hb0⟩ := rationalOrdinal_parts_mem hp
  obtain ⟨hc, hd, hd0⟩ := rationalOrdinal_parts_mem hq
  obtain ⟨he, hf, hf0⟩ := rationalOrdinal_parts_mem hr
  have hab := integerOrdinalMul_mem ha (sumLeft_integer_mem hd)
  have hcb := integerOrdinalMul_mem hc (sumLeft_integer_mem hb)
  have hcf := integerOrdinalMul_mem hc (sumLeft_integer_mem hf)
  have hed := integerOrdinalMul_mem he (sumLeft_integer_mem hd)
  have haf := integerOrdinalMul_mem ha (sumLeft_integer_mem hf)
  have heb := integerOrdinalMul_mem he (sumLeft_integer_mem hb)
  have hpq' := (integerOrdinalLT_mul_nat_iff hab hcb hf hf0).mpr hpq
  have hqr' := (integerOrdinalLT_mul_nat_iff hcf hed hb hb0).mpr hqr
  rw [integerOrdinalMul_swap_nat ha hd hf] at hpq'
  rw [integerOrdinalMul_swap_nat hc hf hb, integerOrdinalMul_swap_nat he hd hb] at hqr'
  have h₁ := integerOrdinalMul_mem haf (sumLeft_integer_mem hd)
  have h₂ := integerOrdinalMul_mem hcb (sumLeft_integer_mem hf)
  have h₃ := integerOrdinalMul_mem heb (sumLeft_integer_mem hd)
  exact (integerOrdinalLT_mul_nat_iff haf heb hd hd0).mp
    (integerOrdinalLT_linearOrder.trans h₁ h₂ h₃ hpq' hqr')

/-- **Source:** Jech, Chapter 4, the strict linear order of the rationals, pp. 37–39.
**Statement:** Comparison of integer cross products strictly linearly orders the reduced ordinal rational carrier.
**Proof:** Positive denominator multiplication transfers the two comparisons to common
products and then cancels from the endpoints. Integer trichotomy proves comparability,
and equal cross products identify the two reduced codes.
**Formalization:** The construction and proof use the internal finite ordinals, integers, and rational codes. -/
theorem rationalOrdinalLT_linearOrder : IsLinearOrderOn (RationalOrdinalLT (V := V)) rationalOrdinalSet where
  irrefl hp := integerOrdinalLT_linearOrder.irrefl (integerOrdinalMul_mem (rationalOrdinal_parts_mem hp).1
    (sumLeft_integer_mem (rationalOrdinal_parts_mem hp).2.1))
  trans := rationalOrdinalLT_trans
  trichotomy hp hq := by
    obtain ⟨ha, hb, _⟩ := rationalOrdinal_parts_mem hp
    obtain ⟨hc, hd, _⟩ := rationalOrdinal_parts_mem hq
    have hap := integerOrdinalMul_mem ha (sumLeft_integer_mem hd)
    have hcq := integerOrdinalMul_mem hc (sumLeft_integer_mem hb)
    exact (integerOrdinalLT_linearOrder.trichotomy hap hcq).imp id (Or.imp (rationalOrdinal_eq_of_cross hp hq) id)

private theorem integerOrdinalMul_nat_product {x a b : V} (hx : x ∈ˢ (integerSet : V))
    (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    integerOrdinalMul (integerOrdinalMul x (sumLeft a)) (sumLeft b) =
      integerOrdinalMul x (sumLeft (ordinalMul a b)) := by
  have he : integerOrdinalMul (sumLeft a) (sumLeft b) = sumLeft (ordinalMul a b) := by
    rw [← integerOfOrdinalDifference_zero_right ha, ← integerOfOrdinalDifference_zero_right hb,
      integerOrdinalMul_differences ha empty_mem_omega hb empty_mem_omega]
    simp only [ordinalMul_zero, ordinalMul_zero_left (ordinal_natural hb), ordinalAdd_zero]
    exact integerOfOrdinalDifference_zero_right (ordinalMul_mem_omega ha hb)
  rw [integerOrdinalMul_assoc hx (sumLeft_integer_mem ha) (sumLeft_integer_mem hb), he]

private theorem addCross_common {x a b d : V} (hx : x ∈ˢ (integerSet : V))
    (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) (hd : d ∈ˢ (omega : V)) :
    integerOrdinalMul (integerOrdinalMul x (sumLeft a)) (sumLeft (ordinalMul d b)) =
      integerOrdinalMul (integerOrdinalMul x (sumLeft b)) (sumLeft (ordinalMul d a)) := by
  have hxa := integerOrdinalMul_mem hx (sumLeft_integer_mem ha)
  have hxb := integerOrdinalMul_mem hx (sumLeft_integer_mem hb)
  rw [← integerOrdinalMul_nat_product hxa hd hb, ← integerOrdinalMul_nat_product hxb hd ha,
    integerOrdinalMul_swap_nat hxa hd hb, integerOrdinalMul_swap_nat hx ha hb,
    integerOrdinalMul_swap_nat hxb ha hd]

private theorem addCross_variable {x a d : V} (hx : x ∈ˢ (integerSet : V))
    (ha : a ∈ˢ (omega : V)) (hd : d ∈ˢ (omega : V)) :
    integerOrdinalMul (integerOrdinalMul x (sumLeft d)) (sumLeft (ordinalMul d a)) =
      integerOrdinalMul (integerOrdinalMul x (sumLeft a)) (sumLeft (ordinalMul d d)) := by
  have hxd := integerOrdinalMul_mem hx (sumLeft_integer_mem hd)
  have hxa := integerOrdinalMul_mem hx (sumLeft_integer_mem ha)
  rw [← integerOrdinalMul_nat_product hxd hd ha, ← integerOrdinalMul_nat_product hxa hd hd,
    integerOrdinalMul_swap_nat hxd hd ha, integerOrdinalMul_swap_nat hx hd ha]

/-- **Source:** Jech, Chapter 4, the ordered rational field, pp. 37–39.
**Statement:** Adding a common rational left summand preserves and reflects strict ordinal rational order.
**Proof:** Expand the raw cross products of the sums. Their common summand comes from the
added fraction. Their remaining terms are the original cross products scaled by the square
of its denominator, so cancellation gives the original comparison.
**Formalization:** Both cancellations use internal integer and finite ordinal order laws. -/
theorem rationalOrdinalAdd_lt_add_left_iff {p q r : V} (hp : p ∈ˢ (rationalOrdinalSet : V))
    (hq : q ∈ˢ (rationalOrdinalSet : V)) (hr : r ∈ˢ (rationalOrdinalSet : V)) :
    RationalOrdinalLT (rationalOrdinalAdd r p) (rationalOrdinalAdd r q) ↔ RationalOrdinalLT p q := by
  obtain ⟨ha, hb, hb0⟩ := rationalOrdinal_parts_mem hp
  obtain ⟨he, hf, hf0⟩ := rationalOrdinal_parts_mem hq
  obtain ⟨hc, hd, hd0⟩ := rationalOrdinal_parts_mem hr
  have hdf := ordinalMul_mem_omega hd hf
  have hdb := ordinalMul_mem_omega hd hb
  have hdd := ordinalMul_mem_omega hd hd
  have hdf0 := ordinalMul_ne_zero (ordinal_natural hd) hd0 (ordinal_natural hf) hf0
  have hdb0 := ordinalMul_ne_zero (ordinal_natural hd) hd0 (ordinal_natural hb) hb0
  have hdd0 := ordinalMul_ne_zero (ordinal_natural hd) hd0 (ordinal_natural hd) hd0
  have hcb := integerOrdinalMul_mem hc (sumLeft_integer_mem hb)
  have hcf := integerOrdinalMul_mem hc (sumLeft_integer_mem hf)
  have had := integerOrdinalMul_mem ha (sumLeft_integer_mem hd)
  have hed := integerOrdinalMul_mem he (sumLeft_integer_mem hd)
  have haf := integerOrdinalMul_mem ha (sumLeft_integer_mem hf)
  have heb := integerOrdinalMul_mem he (sumLeft_integer_mem hb)
  have ht := integerOrdinalMul_mem hcf (sumLeft_integer_mem hdb)
  have hL := integerOrdinalMul_mem haf (sumLeft_integer_mem hdd)
  have hR := integerOrdinalMul_mem heb (sumLeft_integer_mem hdd)
  unfold rationalOrdinalAdd
  rw [rationalOrdinalNormalize_lt_iff (integerOrdinalAdd_mem hcb had) (integerOrdinalAdd_mem hcf hed)
    hdb hdb0 hdf hdf0, integerOrdinalAdd_mul hcb had (sumLeft_integer_mem hdf),
    integerOrdinalAdd_mul hcf hed (sumLeft_integer_mem hdb), addCross_common hc hb hf hd,
    addCross_variable ha hf hd, addCross_variable he hb hd,
    integerOrdinalAdd_lt_add_left_iff hL hR ht]
  exact integerOrdinalLT_mul_nat_iff haf heb hdd hdd0

/-- **Source:** Jech, Chapter 4, the ordered rational field, pp. 37–39.
**Statement:** A reduced rational code exceeds zero exactly when its numerator is positive.
**Proof:** Cross-multiply the comparison with the zero-over-one pair and simplify the two products.
**Formalization:** The signed numerator is read from the original internal fraction. -/
theorem rationalOrdinal_zero_lt_iff {p : V} (hp : p ∈ˢ (rationalOrdinalSet : V)) :
    RationalOrdinalLT (kpair (sumLeft empty) (vsucc empty)) p ↔ IntegerOrdinalLT (sumLeft empty) (pairFirst p) := by
  obtain ⟨ha, hb, _⟩ := rationalOrdinal_parts_mem hp
  simp only [RationalOrdinalLT, pairFirst_kpair, pairSecond_kpair, integerOrdinalZero_mul (sumLeft_integer_mem hb),
    integerOrdinalMul_one ha]

/-- **Source:** Jech, Chapter 4, the ordered rational field, pp. 37–39.
**Statement:** A product of strictly positive ordinal rationals is strictly positive.
**Proof:** Their integer numerators are positive, so the raw product has positive numerator and denominator.
Comparison with zero is preserved under normalization.
**Formalization:** Both positivity conditions use internal strict order. -/
theorem rationalOrdinalMul_pos {p q : V} (hp : p ∈ˢ (rationalOrdinalSet : V)) (hq : q ∈ˢ rationalOrdinalSet)
    (hp0 : RationalOrdinalLT (kpair (sumLeft empty) (vsucc empty)) p)
    (hq0 : RationalOrdinalLT (kpair (sumLeft empty) (vsucc empty)) q) :
    RationalOrdinalLT (kpair (sumLeft empty) (vsucc empty)) (rationalOrdinalMul p q) := by
  obtain ⟨ha, hb, hb0⟩ := rationalOrdinal_parts_mem hp
  obtain ⟨hc, hd, hd0⟩ := rationalOrdinal_parts_mem hq
  have h0 : sumLeft (empty : V) ∈ˢ integerSet := sumLeft_integer_mem empty_mem_omega
  have h1 := vsucc_mem_omega (empty_mem_omega (V := V))
  have h00 : rationalOrdinalNormalize (sumLeft (empty : V)) (vsucc empty) = kpair (sumLeft empty) (vsucc empty) := by
    apply rationalOrdinalNormalize_eq_of_reduced h0 h1 (vsucc_ne_empty empty)
      (kpair_unit_denominator_mem_rationalOrdinalSet h0)
    rw [pairFirst_kpair, pairSecond_kpair]
  unfold rationalOrdinalMul
  rw [← h00, rationalOrdinalNormalize_lt_iff h0 (integerOrdinalMul_mem ha hc) h1 (vsucc_ne_empty empty)
    (ordinalMul_mem_omega hb hd) (ordinalMul_ne_zero (ordinal_natural hb) hb0 (ordinal_natural hd) hd0),
    integerOrdinalZero_mul (sumLeft_integer_mem (ordinalMul_mem_omega hb hd)),
    integerOrdinalMul_one (integerOrdinalMul_mem ha hc)]
  exact integerOrdinalMul_pos ha hc ((rationalOrdinal_zero_lt_iff hp).mp hp0) ((rationalOrdinal_zero_lt_iff hq).mp hq0)

private theorem integerOrdinalAdd_sumLeft {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    integerOrdinalAdd (sumLeft a) (sumLeft b) = sumLeft (ordinalAdd a b) := by
  rw [← integerOfOrdinalDifference_zero_right ha, ← integerOfOrdinalDifference_zero_right hb,
    integerOrdinalAdd_differences ha empty_mem_omega hb empty_mem_omega, ordinalAdd_zero]
  exact integerOfOrdinalDifference_zero_right (ordinalAdd_mem_omega ha hb)

/-- **Source:** Jech, Chapter 4, density of the rational order, pp. 38–39.
**Statement:** The strict ordinal rational order is dense.
**Proof:** Take the fraction whose numerator and denominator are the sums of those of the two inputs.
Cross multiplication shows both strict comparisons by adding the appropriate common summand.
**Formalization:** The mediant is normalized into the actual reduced rational carrier. -/
theorem rationalOrdinalDenseOrder : IsDenseOrderOn (RationalOrdinalLT (V := V)) rationalOrdinalSet where
  toIsLinearOrderOn := rationalOrdinalLT_linearOrder
  between {p q} hp hq hpq := by
    obtain ⟨ha, hb, hb0⟩ := rationalOrdinal_parts_mem hp
    obtain ⟨hc, hd, hd0⟩ := rationalOrdinal_parts_mem hq
    let a := pairFirst p
    let b := pairSecond p
    let c := pairFirst q
    let d := pairSecond q
    have hs := ordinalAdd_mem_omega hb hd
    have hs0 : ordinalAdd b d ≠ empty := by
      intro he
      have hsub := ordinalAdd_left_subset (ordinal_natural hb) (ordinal_natural hd)
      rw [he] at hsub
      exact hb0 (Subset.antisymm hsub (empty_subset b))
    have hn := integerOrdinalAdd_mem ha hc
    have hab := integerOrdinalMul_mem ha (sumLeft_integer_mem hb)
    have had := integerOrdinalMul_mem ha (sumLeft_integer_mem hd)
    have hcb := integerOrdinalMul_mem hc (sumLeft_integer_mem hb)
    have hcd := integerOrdinalMul_mem hc (sumLeft_integer_mem hd)
    let s := rationalOrdinalNormalize (integerOrdinalAdd a c) (ordinalAdd b d)
    have hpEq := rationalOrdinalNormalize_eq_of_reduced ha hb hb0 hp rfl
    have hqEq := rationalOrdinalNormalize_eq_of_reduced hc hd hd0 hq rfl
    have hps : RationalOrdinalLT (rationalOrdinalNormalize a b) s := by
      apply (rationalOrdinalNormalize_lt_iff ha hn hb hb0 hs hs0).mpr
      rw [← integerOrdinalAdd_sumLeft hb hd, integerOrdinalMul_add ha (sumLeft_integer_mem hb) (sumLeft_integer_mem hd),
        integerOrdinalAdd_mul ha hc (sumLeft_integer_mem hb), integerOrdinalAdd_lt_add_left_iff had hcb hab]
      exact hpq
    have hsq : RationalOrdinalLT s (rationalOrdinalNormalize c d) := by
      apply (rationalOrdinalNormalize_lt_iff hn hc hs hs0 hd hd0).mpr
      rw [← integerOrdinalAdd_sumLeft hb hd, integerOrdinalMul_add hc (sumLeft_integer_mem hb) (sumLeft_integer_mem hd),
        integerOrdinalAdd_mul ha hc (sumLeft_integer_mem hd), integerOrdinalAdd_lt_add_right_iff had hcb hcd]
      exact hpq
    exact ⟨s, (rationalOrdinalNormalize_spec hn hs hs0).1, hpEq ▸ hps, hqEq ▸ hsq⟩

/-- **Source:** Jech, Chapter 4, absence of rational endpoints, pp. 38–39.
**Statement:** Each reduced ordinal rational has a smaller and a larger member of the carrier.
**Proof:** Subtract or add the positive denominator to the numerator before normalizing.
The two denominators are the same in each comparison, so strict integer translation and
positive integer scaling prove the desired inequalities.
**Formalization:** The two witnesses are actual reduced rational codes. -/
theorem rationalOrdinalNoEndpoints : HasNoEndpoints (RationalOrdinalLT (V := V)) rationalOrdinalSet where
  below p hp := by
    obtain ⟨ha, hb, hb0⟩ := rationalOrdinal_parts_mem hp
    let a := pairFirst p
    let b := pairSecond p
    let n := sumLeft b
    have hn := sumLeft_integer_mem hb
    have hz := sumLeft_integer_mem (empty_mem_omega (V := V))
    have hpos : IntegerOrdinalLT (sumLeft empty) n :=
      (integerOrdinal_zero_lt_iff_positive hn).mpr (by rw [(integerOrdinalParts_left b).1]; exact hb0)
    have hneg : IntegerOrdinalLT (integerOrdinalNeg n) (sumLeft empty) := by
      have hzero : integerOrdinalNeg (sumLeft (empty : V)) = sumLeft empty := by
        unfold integerOrdinalNeg
        rw [(integerOrdinalParts_left (empty : V)).1, (integerOrdinalParts_left (empty : V)).2]
        exact integerOfOrdinalDifference_zero_right empty_mem_omega
      have h := (integerOrdinalNeg_lt_neg_iff hn hz).mpr hpos
      rw [hzero] at h
      exact h
    let u := integerOrdinalAdd a (integerOrdinalNeg n)
    have hne := integerOrdinalNeg_mem hn
    have hu := integerOrdinalAdd_mem ha hne
    have hlu : IntegerOrdinalLT u a := by
      have h := (integerOrdinalAdd_lt_add_left_iff hne hz ha).mpr hneg
      rw [integerOrdinalAdd_zero ha] at h
      exact h
    have hlt := (integerOrdinalLT_mul_nat_iff hu ha hb hb0).mpr hlu
    have h := (rationalOrdinalNormalize_lt_iff hu ha hb hb0 hb hb0).mpr hlt
    have hpEq := rationalOrdinalNormalize_eq_of_reduced ha hb hb0 hp rfl
    exact ⟨rationalOrdinalNormalize u b, (rationalOrdinalNormalize_spec hu hb hb0).1, hpEq ▸ h⟩
  above p hp := by
    obtain ⟨ha, hb, hb0⟩ := rationalOrdinal_parts_mem hp
    let a := pairFirst p
    let b := pairSecond p
    let n := sumLeft b
    have hn := sumLeft_integer_mem hb
    have hz := sumLeft_integer_mem (empty_mem_omega (V := V))
    have hpos : IntegerOrdinalLT (sumLeft empty) n :=
      (integerOrdinal_zero_lt_iff_positive hn).mpr (by rw [(integerOrdinalParts_left b).1]; exact hb0)
    let u := integerOrdinalAdd a n
    have hu := integerOrdinalAdd_mem ha hn
    have hlu : IntegerOrdinalLT a u := by
      have h := (integerOrdinalAdd_lt_add_left_iff hz hn ha).mpr hpos
      rw [integerOrdinalAdd_zero ha] at h
      exact h
    have hlt := (integerOrdinalLT_mul_nat_iff ha hu hb hb0).mpr hlu
    have h := (rationalOrdinalNormalize_lt_iff ha hu hb hb0 hb hb0).mpr hlt
    have hpEq := rationalOrdinalNormalize_eq_of_reduced ha hb hb0 hp rfl
    exact ⟨rationalOrdinalNormalize u b, (rationalOrdinalNormalize_spec hu hb hb0).1, hpEq ▸ h⟩

/-- **Source:** Jech, Chapter 4, reduced rational codes, pp. 37–39.
**Definition:** Read a rational code as itself on the reduced carrier and as its zero code outside the carrier.
**Rationale:** This totalizes comparison for earlier interfaces that may evaluate a set outside the rational carrier.
**Formalization:** The carrier test and its fallback are both defined by internal codes. -/
noncomputable def rationalOrdinalCodeOrZero (p : V) : V := by
  classical
  exact if p ∈ˢ rationalOrdinalSet then p else kpair (sumLeft empty) (vsucc empty)

/-- **Source:** Jech, Chapter 4, reduced rational codes, pp. 37–39.
**Statement:** The totalized rational code lies in the reduced ordinal rational carrier.
**Proof:** The selected value is either the input member or the reduced zero-over-one pair.
**Formalization:** Both branches return actual members of one internal set. -/
theorem rationalOrdinalCodeOrZero_mem (p : V) : rationalOrdinalCodeOrZero p ∈ˢ (rationalOrdinalSet : V) := by
  classical
  unfold rationalOrdinalCodeOrZero
  split
  · assumption
  · exact kpair_unit_denominator_mem_rationalOrdinalSet (sumLeft_integer_mem empty_mem_omega)

end Jech.Chapter04
