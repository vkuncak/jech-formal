import Jech.Chapter04.OrderedFieldGraphNaturals
import Jech.Chapter04.RationalOrdinalOrder

/-!
# The rational order in a coded ordered field

A signed integer contributes the difference of its two natural
magnitudes. A reduced rational pair contributes the quotient of the
integer numerator by the positive natural denominator. Comparing two
of these quotients after multiplying by both denominators recovers
exactly the crossed-product order on the rational codes. Thus the
canonical assignment gives an internal order embedding into any valid
ordered field code.

In a complete ordered field, shift a scalar by a large natural numeral
and use consecutive natural numerals to bracket the shifted value.
Subtracting the shift gives consecutive integer values. Scaling an
interval so that its width exceeds one then places a rational value
strictly inside it.
-/

namespace Jech.Chapter04.OrderedFieldGraph

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem add_lt_add_iff_left {F a b c : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) (hc : c ∈ˢ carrier F) :
    lt F (add F c a) (add F c b) ↔ lt F a b := by
  refine ⟨?_, hF.add_lt_add_left ha hb hc⟩
  intro h
  have hca := hF.add_closed hc ha
  have hcb := hF.add_closed hc hb
  rcases hF.trichotomy ha hb with h' | rfl | h'
  · exact h'
  · exact (hF.irrefl hca h).elim
  · exact (hF.asymm hca hcb h (hF.add_lt_add_left hb ha hc h')).elim

/-- **Source:** Jech, Chapter 4, arithmetic in an ordered field, pp. 37–38.
**Statement:** Equality of two sums with the same left summand implies equality of their right summands.
**Proof:** A strict comparison in either direction would persist after translation.
**Formalization:** All operations and values are taken on the indicated internal carriers. -/
theorem add_left_cancel {F a b c : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) (hc : c ∈ˢ carrier F)
    (h : add F c a = add F c b) : a = b := by
  rcases hF.trichotomy ha hb with h' | he | h'
  · have hh := hF.add_lt_add_left ha hb hc h'
    rw [h] at hh
    exact (hF.irrefl (hF.add_closed hc hb) hh).elim
  · exact he
  · have hh := hF.add_lt_add_left hb ha hc h'
    rw [h] at hh
    exact (hF.irrefl (hF.add_closed hc hb) hh).elim

/-- **Source:** Jech, Chapter 4, arithmetic in an ordered field, pp. 37–38.
**Statement:** Multiplication by the negative of a field member gives the negative of the original product.
**Proof:** Distribute the product over the sum with its negative and cancel.
**Formalization:** All operations and values are taken on the indicated internal carriers. -/
theorem mul_neg_right {F a b : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) :
    mul F a (neg F b) = neg F (mul F a b) := by
  have hnb := hF.neg_closed hb
  have hab := hF.mul_closed ha hb
  have h := hF.mul_add ha hb hnb
  rw [hF.add_comm hb hnb, hF.neg_add_cancel hb, mul_zero hF ha] at h
  apply add_left_cancel hF (hF.mul_closed ha hnb) (hF.neg_closed hab) hab
  rw [← h, hF.add_comm hab (hF.neg_closed hab), hF.neg_add_cancel hab]

/-- **Source:** Jech, Chapter 4, arithmetic in an ordered field, pp. 37–38.
**Statement:** Multiplication on the left by a positive member preserves strict comparisons.
**Proof:** Multiply the positive difference by the positive member and then translate.
**Formalization:** All operations and values are taken on the indicated internal carriers. -/
theorem mul_lt_mul_pos {F a b c : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) (hc : c ∈ˢ carrier F)
    (hp : lt F (zero F) c) (hab : lt F a b) : lt F (mul F c a) (mul F c b) := by
  have hna := hF.neg_closed ha
  have hd := hF.add_lt_add_left ha hb hna hab
  rw [hF.neg_add_cancel ha] at hd
  have hd' := hF.mul_pos hc (hF.add_closed hna hb) hp hd
  rw [hF.mul_add hc hna hb, mul_neg_right hF hc ha] at hd'
  have hca := hF.mul_closed hc ha
  have hcb := hF.mul_closed hc hb
  have hneg := hF.neg_closed hca
  have hh := hF.add_lt_add_left hF.zero_mem (hF.add_closed hneg hcb) hca hd'
  rw [hF.add_zero hca, ← hF.add_assoc hca hneg hcb, hF.add_comm hca hneg,
    hF.neg_add_cancel hca, hF.add_comm hF.zero_mem hcb, hF.add_zero hcb] at hh
  exact hh

private theorem mul_lt_mul_iff_pos {F a b c : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) (hc : c ∈ˢ carrier F)
    (hp : lt F (zero F) c) : lt F (mul F c a) (mul F c b) ↔ lt F a b := by
  refine ⟨?_, mul_lt_mul_pos hF ha hb hc hp⟩
  intro h
  have hca := hF.mul_closed hc ha
  have hcb := hF.mul_closed hc hb
  rcases hF.trichotomy ha hb with h' | rfl | h'
  · exact h'
  · exact (hF.irrefl hca h).elim
  · exact (hF.asymm hca hcb h (mul_lt_mul_pos hF hb ha hc hp h')).elim

private theorem sum_cancel_middle {F a b c : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) (hc : c ∈ˢ carrier F) :
    add F (add F b c) (add F a (neg F b)) = add F a c := by
  have hnb := hF.neg_closed hb
  rw [hF.add_comm (hF.add_closed hb hc) (hF.add_closed ha hnb),
    hF.add_assoc ha hnb (hF.add_closed hb hc), ← hF.add_assoc hnb hb hc,
    hF.neg_add_cancel hb, hF.add_comm hF.zero_mem hc, hF.add_zero hc]

/-- **Source:** Jech, Chapter 4, integer numerals in an ordered field, pp. 37–38.
**Definition:** Evaluate a tagged integer as its positive natural magnitude minus its negative magnitude.
**Rationale:** The two parts of the integer code specify its signed value.
**Formalization:** Both naturals are evaluated in the omega numeral graph. -/
noncomputable def ordinalIntegerValue (F z : V) : V :=
  add F (natValue F (integerPositiveOrdinal z)) (neg F (natValue F (integerNegativeOrdinal z)))

/-- **Source:** Jech, Chapter 4, integer numerals in an ordered field, pp. 37–38.
**Statement:** Every tagged integer has a value in the field carrier.
**Proof:** Its two magnitudes are finite ordinals, and their values are closed under subtraction.
**Formalization:** The numerator is an internal integer code. -/
theorem ordinalIntegerValue_mem {F z : V} (hF : IsOrderedFieldGraph F) (hz : z ∈ˢ (integerSet : V)) :
    ordinalIntegerValue F z ∈ˢ carrier F :=
  hF.add_closed (natValue_mem hF (integerOrdinalParts_mem hz).1)
    (hF.neg_closed (natValue_mem hF (integerOrdinalParts_mem hz).2))

/-- **Source:** Jech, Chapter 4, integer numerals in an ordered field, pp. 37–38.
**Statement:** The integer value of a first-tag natural code is the field numeral of that ordinal.
**Proof:** Its negative magnitude vanishes, and zero is its own additive inverse.
**Formalization:** The equality compares two evaluations in the same field code. -/
theorem ordinalIntegerValue_nat {F n : V} (hF : IsOrderedFieldGraph F) (hn : n ∈ˢ (omega : V)) :
    ordinalIntegerValue F (sumLeft n) = natValue F n := by
  have hz : neg F (zero F) = zero F := by
    have hz := hF.neg_add_cancel hF.zero_mem
    rwa [hF.add_zero (hF.neg_closed hF.zero_mem)] at hz
  rw [ordinalIntegerValue, (integerOrdinalParts_left n).1, (integerOrdinalParts_left n).2,
    natValue_zero, hz, hF.add_zero (natValue_mem hF hn)]

/-- **Source:** Jech, Chapter 4, integer numerals in an ordered field, pp. 37–38.
**Statement:** Multiplying a tagged integer by a tagged natural scales its evaluated value by the corresponding field numeral.
**Proof:** Integer multiplication scales both magnitudes. Evaluate the two finite products and distribute.
**Formalization:** This covers the products by positive denominators used in rational comparisons. -/
theorem ordinalIntegerValue_mul_nat {F z n : V} (hF : IsOrderedFieldGraph F)
    (hz : z ∈ˢ (integerSet : V)) (hn : n ∈ˢ (omega : V)) :
    ordinalIntegerValue F (integerOrdinalMul z (sumLeft n)) =
      mul F (ordinalIntegerValue F z) (natValue F n) := by
  obtain ⟨hp, hq⟩ := integerOrdinalParts_mem hz
  obtain ⟨he, he'⟩ := integerOrdinalParts_mul_nat hz hn
  have hn' := natValue_mem hF hn
  have hp' := natValue_mem hF hp
  have hq' := natValue_mem hF hq
  rw [hF.mul_comm (ordinalIntegerValue_mem hF hz) hn']
  unfold ordinalIntegerValue
  rw [he, he', natValue_mul hF hn hp, natValue_mul hF hn hq,
    hF.mul_add hn' hp' (hF.neg_closed hq'), mul_neg_right hF hn' hq']

/-- **Source:** Jech, Chapter 4, order of integer numerals, pp. 37–38.
**Statement:** The integer evaluation preserves and reflects the strict order on tagged integers.
**Proof:** Translate both field differences by the sum of the negative magnitudes, then compare the resulting natural sums.
**Formalization:** The comparisons use the evaluated field operations and ordinal membership. -/
theorem ordinalIntegerValue_lt_iff {F x y : V} (hF : IsOrderedFieldGraph F)
    (hx : x ∈ˢ (integerSet : V)) (hy : y ∈ˢ (integerSet : V)) :
    lt F (ordinalIntegerValue F x) (ordinalIntegerValue F y) ↔ IntegerOrdinalLT x y := by
  obtain ⟨hxp, hxn⟩ := integerOrdinalParts_mem hx
  obtain ⟨hyp, hyn⟩ := integerOrdinalParts_mem hy
  let a := natValue F (integerPositiveOrdinal x)
  let b := natValue F (integerNegativeOrdinal x)
  let c := natValue F (integerPositiveOrdinal y)
  let d := natValue F (integerNegativeOrdinal y)
  have ha : a ∈ˢ carrier F := natValue_mem hF hxp
  have hb : b ∈ˢ carrier F := natValue_mem hF hxn
  have hc : c ∈ˢ carrier F := natValue_mem hF hyp
  have hd : d ∈ˢ carrier F := natValue_mem hF hyn
  have h := add_lt_add_iff_left hF (hF.add_closed ha (hF.neg_closed hb))
    (hF.add_closed hc (hF.neg_closed hd)) (hF.add_closed hb hd)
  change lt F (add F (add F b d) (add F a (neg F b))) (add F (add F b d) (add F c (neg F d))) ↔
    lt F (ordinalIntegerValue F x) (ordinalIntegerValue F y) at h
  rw [sum_cancel_middle hF ha hb hd, hF.add_comm hb hd, sum_cancel_middle hF hc hd hb] at h
  apply h.symm.trans
  unfold IntegerOrdinalLT
  rw [show add F a d = natValue F (ordinalAdd (integerPositiveOrdinal x) (integerNegativeOrdinal y))
    from (natValue_add hF hxp hyn).symm,
    show add F c b = natValue F (ordinalAdd (integerPositiveOrdinal y) (integerNegativeOrdinal x))
    from (natValue_add hF hyp hxn).symm]
  exact natValue_lt_iff hF (ordinalAdd_mem_omega hxp hyn) (ordinalAdd_mem_omega hyp hxn)

/-- **Source:** Jech, Chapter 4, arithmetic in an ordered field, pp. 37–38.
**Statement:** A normalized ordinal fraction has a tagged integer numerator and a nonzero finite ordinal denominator.
**Proof:** Read both projections of its ordered pair.
**Formalization:** All operations and values are taken on the indicated internal carriers. -/
theorem rational_parts {q : V} (hq : q ∈ˢ (rationalOrdinalSet : V)) :
    pairFirst q ∈ˢ integerSet ∧ pairSecond q ∈ˢ (omega : V) ∧ pairSecond q ≠ empty := by
  obtain ⟨a, _, b, _, rfl⟩ := mem_prod.mp (mem_sep.mp hq).1
  obtain ⟨ha, hb, hb₀, _⟩ := kpair_mem_rationalOrdinalSet.mp hq
  rw [pairFirst_kpair, pairSecond_kpair]
  exact ⟨ha, hb, hb₀⟩

private theorem sumLeft_mem_integerSet {n : V} (hn : n ∈ˢ (omega : V)) : sumLeft n ∈ˢ (integerSet : V) :=
  mem_cardinalSumCarrier.mpr (Or.inl ⟨n, hn, rfl⟩)

/-- **Source:** Jech, Chapter 4, rational numerals in an ordered field, pp. 37–38.
**Definition:** Evaluate a reduced rational code by dividing the value of its tagged numerator by the value of its natural denominator.
**Rationale:** The code represents this fraction in the field.
**Formalization:** The two coordinates are sets and division uses the field's product and reciprocal graphs. -/
noncomputable def ordinalRationalValue (F q : V) : V :=
  mul F (ordinalIntegerValue F (pairFirst q)) (inv F (natValue F (pairSecond q)))

/-- **Source:** Jech, Chapter 4, rational numerals in an ordered field, pp. 37–38.
**Statement:** The value of each reduced rational code belongs to the ordered field carrier.
**Proof:** The numerator and denominator have carrier values, so the reciprocal and product laws give closure.
**Formalization:** The input belongs to the internal reduced rational carrier. -/
theorem ordinalRationalValue_mem {F q : V} (hF : IsOrderedFieldGraph F) (hq : q ∈ˢ rationalOrdinalSet) :
    ordinalRationalValue F q ∈ˢ carrier F :=
  hF.mul_closed (ordinalIntegerValue_mem hF (rational_parts hq).1)
    (hF.inv_closed (natValue_mem hF (rational_parts hq).2.1))

/-- **Source:** Jech, Chapter 4, arithmetic in an ordered field, pp. 37–38.
**Statement:** The field value of any nonzero finite ordinal is positive.
**Proof:** Compare its ordinal numeral with the value of the empty ordinal.
**Formalization:** All operations and values are taken on the indicated internal carriers. -/
theorem positive_natValue {F n : V} (hF : IsOrderedFieldGraph F)
    (hn : n ∈ˢ (omega : V)) (hne : n ≠ empty) : lt F (zero F) (natValue F n) := by
  rw [← natValue_zero F]
  exact natValue_strictMono hF empty_mem_omega hn ((ordinal_natural hn).zero_mem_iff.mpr hne)

private theorem cross_multiply {F a b c d : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) (hc : c ∈ˢ carrier F) (hd : d ∈ˢ carrier F)
    (hbpos : lt F (zero F) b) (hdpos : lt F (zero F) d) :
    (lt F (mul F a (inv F b)) (mul F c (inv F d))) ↔ lt F (mul F a d) (mul F c b) := by
  have hbi := hF.inv_closed hb
  have hdi := hF.inv_closed hd
  have hab := hF.mul_closed ha hbi
  have hcd := hF.mul_closed hc hdi
  have hbd := hF.mul_closed hb hd
  have hbne := (hF.ne_of_lt hF.zero_mem hbpos).symm
  have hdne := (hF.ne_of_lt hF.zero_mem hdpos).symm
  have hh := mul_lt_mul_iff_pos hF hab hcd hbd (hF.mul_pos hb hd hbpos hdpos)
  have he₁ : mul F (mul F b d) (mul F a (inv F b)) = mul F a d := by
    rw [hF.mul_comm hbd hab, hF.mul_assoc ha hbi hbd, ← hF.mul_assoc hbi hb hd, hF.mul_comm hbi hb,
      hF.mul_inv_cancel hb hbne, hF.mul_comm hF.one_mem hd, hF.mul_one hd]
  have he₂ : mul F (mul F b d) (mul F c (inv F d)) = mul F c b := by
    rw [hF.mul_comm hb hd, hF.mul_comm (hF.mul_closed hd hb) hcd, hF.mul_assoc hc hdi (hF.mul_closed hd hb),
      ← hF.mul_assoc hdi hd hb, hF.mul_comm hdi hd, hF.mul_inv_cancel hd hdne,
      hF.mul_comm hF.one_mem hb, hF.mul_one hb]
  rw [he₁, he₂] at hh
  exact hh.symm

/-- **Source:** Jech, Chapter 4, rational comparison in an ordered field, pp. 37–38.
**Statement:** Evaluation of reduced rational codes preserves and reflects strict comparison.
**Proof:** Both denominator values are positive. Cross multiplication gives the comparison
of the integer products that define the rational order.
**Formalization:** The crossed products are of internal integer and natural ordinals. -/
theorem ordinalRationalValue_lt_iff {F p q : V} (hF : IsOrderedFieldGraph F)
    (hp : p ∈ˢ rationalOrdinalSet) (hq : q ∈ˢ rationalOrdinalSet) :
    lt F (ordinalRationalValue F p) (ordinalRationalValue F q) ↔ RationalOrdinalLT p q := by
  obtain ⟨ha, hb, hb₀⟩ := rational_parts hp
  obtain ⟨hc, hd, hd₀⟩ := rational_parts hq
  unfold ordinalRationalValue RationalOrdinalLT
  rw [cross_multiply hF (ordinalIntegerValue_mem hF ha) (natValue_mem hF hb)
    (ordinalIntegerValue_mem hF hc) (natValue_mem hF hd)
    (positive_natValue hF hb hb₀) (positive_natValue hF hd hd₀),
    ← ordinalIntegerValue_mul_nat hF ha hd, ← ordinalIntegerValue_mul_nat hF hc hb]
  exact ordinalIntegerValue_lt_iff hF (integerOrdinalMul_mem ha (sumLeft_mem_integerSet hd))
    (integerOrdinalMul_mem hc (sumLeft_mem_integerSet hb))

/-- **Source:** Jech, Chapter 4, rational numerals in an ordered field, pp. 37–38.
**Definition:** Form the canonical graph of rational evaluation into the ordered field.
**Rationale:** Its range supplies the rational suborder for completion.
**Formalization:** Separation bounds the graph by the internal rational and ordered field carriers. -/
noncomputable def ordinalRationalGraph (F : V) : V :=
  boundedGraph rationalOrdinalSet (carrier F) (ordinalRationalValue F)

/-- **Source:** Jech, Chapter 4, rational numerals in an ordered field, pp. 37–38.
**Statement:** The rational embedding graph has the prescribed numerator/denominator value.
**Proof:** Evaluate the bounded graph on the rational code.
**Formalization:** The rational carrier hypothesis ensures the value is in the graph's codomain. -/
theorem ordinalRationalGraph_value {F q : V} (hF : IsOrderedFieldGraph F) (hq : q ∈ˢ rationalOrdinalSet) :
    value (ordinalRationalGraph F) q = ordinalRationalValue F q :=
  value_boundedGraph hq (ordinalRationalValue_mem hF hq)

/-- **Source:** Jech, Chapter 4, rational numerals in an ordered field, pp. 37–38.
**Statement:** The canonical graph embeds the ordinal rational order into the ordered field.
**Proof:** Exact graph evaluation and preservation and reflection of comparisons give the embedding.
Strict linearity gives injectivity.
**Formalization:** The same internal graph witnesses the carrier and order conditions. -/
theorem ordinalRationalGraph_isOrderEmbedding {F : V} (hF : IsOrderedFieldGraph F) :
    IsOrderEmbeddingFrom RationalOrdinalLT (lt F) rationalOrdinalSet (carrier F) (ordinalRationalGraph F) := by
  have hfn : IsFunctionFrom (ordinalRationalGraph F) rationalOrdinalSet (carrier F) :=
    boundedGraph_isFunctionFrom (fun _ hx => ordinalRationalValue_mem hF hx)
  have hval {x : V} (hx : x ∈ˢ rationalOrdinalSet) :
      value (ordinalRationalGraph F) x = ordinalRationalValue F x :=
    value_boundedGraph hx (ordinalRationalValue_mem hF hx)
  refine ⟨⟨hfn, ?_⟩, ?_⟩
  · intro p q x hp hx
    have hp' : p ∈ˢ rationalOrdinalSet := hfn.2.1 ▸ mem_dom.mpr ⟨x, hp⟩
    have hq' : q ∈ˢ rationalOrdinalSet := hfn.2.1 ▸ mem_dom.mpr ⟨x, hx⟩
    have he : ordinalRationalValue F p = ordinalRationalValue F q :=
      (hval hp').symm.trans ((value_eq_of_pair hfn.1 hp).trans ((value_eq_of_pair hfn.1 hx).symm.trans (hval hq')))
    rcases rationalOrdinalLT_linearOrder.trichotomy hp' hq' with h | h | h
    · have hh := (ordinalRationalValue_lt_iff hF hp' hq').mpr h
      rw [he] at hh
      exact (hF.irrefl (ordinalRationalValue_mem hF hq') hh).elim
    · exact h
    · have hh := (ordinalRationalValue_lt_iff hF hq' hp').mpr h
      rw [he] at hh
      exact (hF.irrefl (ordinalRationalValue_mem hF hq') hh).elim
  · intro p hp q hq
    rw [hval hp, hval hq]
    exact (ordinalRationalValue_lt_iff hF hp hq).symm

/-- **Source:** Jech, Chapter 4, arithmetic in an ordered field, pp. 37–38.
**Statement:** Adding a member and then its negative restores the original summand.
**Proof:** Use associativity and the additive inverse law.
**Formalization:** All operations and values are taken on the indicated internal carriers. -/
theorem add_neg_cancel_right {F a b : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) : add F (add F a b) (neg F b) = a := by
  rw [hF.add_assoc ha hb (hF.neg_closed hb), hF.add_comm hb (hF.neg_closed hb),
    hF.neg_add_cancel hb, hF.add_zero ha]

private theorem neg_add_cancel_right {F a b : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) : add F (add F a (neg F b)) b = a := by
  rw [hF.add_assoc ha (hF.neg_closed hb) hb, hF.neg_add_cancel hb, hF.add_zero ha]

private theorem difference_of_sum {F a b : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) : add F a (neg F (add F a b)) = neg F b := by
  have hab := hF.add_closed ha hb
  have hn := hF.neg_closed hab
  have hnb := hF.neg_closed hb
  apply add_left_cancel hF (hF.add_closed ha hn) hnb hab
  rw [hF.add_comm hab (hF.add_closed ha hn), neg_add_cancel_right hF ha hab, add_neg_cancel_right hF ha hb]

private theorem ordinalIntegerValue_sumRight {F n : V} (hF : IsOrderedFieldGraph F)
    (hn : n ∈ˢ (omega : V)) : ordinalIntegerValue F (sumRight n) = neg F (natValue F (vsucc n)) := by
  have hm := hF.neg_closed (natValue_mem hF (vsucc_mem_omega hn))
  rw [ordinalIntegerValue, (integerOrdinalParts_right n).1, (integerOrdinalParts_right n).2,
    natValue_zero, hF.add_comm hF.zero_mem hm, hF.add_zero hm]

/-- **Source:** Jech, Chapter 4, approximation by integer numerals in a complete ordered field, p. 37.
**Statement:** Evaluating the integer obtained from two natural magnitudes gives the
difference of the corresponding field numerals.
**Proof:** In each sign case evaluate the ordinal remainder equation and cancel the smaller magnitude.
**Formalization:** The normalization and both evaluations use internal ordinals and field operations. -/
theorem ordinalIntegerValue_difference {F p n : V} (hF : IsOrderedFieldGraph F)
    (hp : p ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) :
    ordinalIntegerValue F (integerOfOrdinalDifference p n) =
      add F (natValue F p) (neg F (natValue F n)) := by
  classical
  have hp' := natValue_mem hF hp
  have hn' := natValue_mem hF hn
  by_cases h : n ⊆ˢ p
  · obtain ⟨hd, he⟩ := finiteOrdinalDifference_spec hp hn h
    have he' := (natValue_add hF hn hd)
    rw [he] at he'
    rw [integerOfOrdinalDifference_nonnegative h, ordinalIntegerValue_nat hF hd, he',
      hF.add_comm hn' (natValue_mem hF hd), add_neg_cancel_right hF (natValue_mem hF hd) hn']
  · have hsub : p ⊆ˢ n := ((ordinal_natural hp).subset_total (ordinal_natural hn)).resolve_right h
    obtain ⟨hd, he⟩ := finiteOrdinalDifference_spec hn hp hsub
    have hnz : finiteOrdinalDifference n p ≠ empty := by
      intro h0
      rw [h0, ordinalAdd_zero] at he
      exact h (he ▸ Subset.refl p)
    obtain ⟨i, hi, hi'⟩ := natural_is_successor hd hnz
    have he' := natValue_add hF hp hd
    rw [he] at he'
    rw [integerOfOrdinalDifference_negative h, hi', (ordinal_natural hi).union_succ,
      ordinalIntegerValue_sumRight hF hi, he', difference_of_sum hF hp' (natValue_mem hF hd), hi']

private theorem add_right_le {F a b c : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) (hc : c ∈ˢ carrier F)
    (h : OrderLE (lt F) a b) : OrderLE (lt F) (add F a c) (add F b c) := by
  rcases h with h | rfl
  · rw [hF.add_comm ha hc, hF.add_comm hb hc]
    exact Or.inl (hF.add_lt_add_left ha hb hc h)
  · exact Or.inr rfl

private theorem add_right_lt {F a b c : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) (hc : c ∈ˢ carrier F)
    (h : lt F a b) : lt F (add F a c) (add F b c) := by
  rw [hF.add_comm ha hc, hF.add_comm hb hc]
  exact hF.add_lt_add_left ha hb hc h

/-- **Source:** Jech, Chapter 4, approximation by integer numerals in a complete ordered field, p. 37.
**Statement:** Every carrier member lies at or above one integer value and strictly below the next.
**Proof:** Translate it above zero by a natural numeral, bracket the translated point by
successive naturals, and undo the translation using the integer-difference codes.
**Formalization:** Both endpoints are evaluated from actual tagged integers. -/
theorem integer_interval {F x : V} (hF : IsOrderedFieldGraph F)
    (hC : IsCompleteOrderOn (lt F) (carrier F)) (hx : x ∈ˢ carrier F) :
    ∃ a b, a ∈ˢ (integerSet : V) ∧ b ∈ˢ integerSet ∧
      ordinalIntegerValue F b = add F (ordinalIntegerValue F a) (one F) ∧
      OrderLE (lt F) (ordinalIntegerValue F a) x ∧ lt F x (ordinalIntegerValue F b) := by
  obtain ⟨k, hk, hlt⟩ := archimedean hF hC (hF.neg_closed hx)
  have hk' := natValue_mem hF hk
  have hpos := hF.add_lt_add_left (hF.neg_closed hx) hk' hx hlt
  rw [hF.add_comm hx (hF.neg_closed hx), hF.neg_add_cancel hx] at hpos
  obtain ⟨n, hn, hle, hlt'⟩ := nonnegative_between_naturals hF hC (hF.add_closed hx hk') (Or.inl hpos)
  let a := integerOfOrdinalDifference n k
  let b := integerOfOrdinalDifference (vsucc n) k
  have hn' := natValue_mem hF hn
  have hsucc := vsucc_mem_omega hn
  have hshift := hF.neg_closed hk'
  refine ⟨a, b, integerOfOrdinalDifference_mem hn hk, integerOfOrdinalDifference_mem hsucc hk, ?_, ?_, ?_⟩
  · change ordinalIntegerValue F (integerOfOrdinalDifference (vsucc n) k) =
      add F (ordinalIntegerValue F (integerOfOrdinalDifference n k)) (one F)
    rw [ordinalIntegerValue_difference hF hsucc hk, ordinalIntegerValue_difference hF hn hk,
      natValue_succ hF hn, hF.add_assoc hn' hF.one_mem hshift, hF.add_comm hF.one_mem hshift,
      ← hF.add_assoc hn' hshift hF.one_mem]
  · have hh := add_right_le hF hn' (hF.add_closed hx hk') hshift hle
    rw [add_neg_cancel_right hF hx hk', ← ordinalIntegerValue_difference hF hn hk] at hh
    exact hh
  · have hh := add_right_lt hF (hF.add_closed hx hk') (natValue_mem hF hsucc) hshift hlt'
    rw [add_neg_cancel_right hF hx hk', ← ordinalIntegerValue_difference hF hsucc hk] at hh
    exact hh

private theorem cross_multiply_eq {F a b c d : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) (hc : c ∈ˢ carrier F) (hd : d ∈ˢ carrier F)
    (hbpos : lt F (zero F) b) (hdpos : lt F (zero F) d) (he : mul F a d = mul F c b) :
    mul F a (inv F b) = mul F c (inv F d) := by
  rcases hF.trichotomy (hF.mul_closed ha (hF.inv_closed hb)) (hF.mul_closed hc (hF.inv_closed hd)) with h | h | h
  · have h' := (cross_multiply hF ha hb hc hd hbpos hdpos).mp h
    rw [he] at h'
    exact (hF.irrefl (hF.mul_closed hc hb) h').elim
  · exact h
  · have h' := (cross_multiply hF hc hd ha hb hdpos hbpos).mp h
    rw [he] at h'
    exact (hF.irrefl (hF.mul_closed hc hb) h').elim

/-- **Source:** Jech, Chapter 4, rational numerals in an ordered field, pp. 37–38.
**Statement:** Evaluating a normalized fraction gives the quotient of the original numerator and denominator values.
**Proof:** Normalization preserves cross products, and evaluation preserves the
integer products by natural denominators. Cancel the two positive denominators.
**Formalization:** Normalization is the internal bounded lookup of the reduced pair. -/
theorem ordinalRationalValue_normalize {F a b : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ (integerSet : V)) (hb : b ∈ˢ (omega : V)) (hb₀ : b ≠ empty) :
    ordinalRationalValue F (rationalOrdinalNormalize a b) =
      mul F (ordinalIntegerValue F a) (inv F (natValue F b)) := by
  let q := rationalOrdinalNormalize a b
  obtain ⟨hq, hc⟩ := rationalOrdinalNormalize_spec ha hb hb₀
  obtain ⟨hq₁, hq₂, hq₀⟩ := rational_parts hq
  have he := congrArg (ordinalIntegerValue F) hc
  rw [ordinalIntegerValue_mul_nat hF ha hq₂, ordinalIntegerValue_mul_nat hF hq₁ hb] at he
  exact cross_multiply_eq hF (ordinalIntegerValue_mem hF hq₁) (natValue_mem hF hq₂)
    (ordinalIntegerValue_mem hF ha) (natValue_mem hF hb) (positive_natValue hF hq₂ hq₀)
    (positive_natValue hF hb hb₀) he.symm

/-- **Source:** Jech, Chapter 4, density of the rational numerals in a complete ordered field, pp. 37–38.
**Statement:** Strictly between any two distinct comparable field members is the value of a reduced rational code.
**Proof:** Multiply the interval by a natural numeral large enough that its length exceeds one.
An integer lies inside the enlarged interval. Divide its value by that natural numeral.
**Formalization:** The natural and integer bounds and the reduced rational witness are actual internal sets. -/
theorem ordinalRational_between {F x y : V} (hF : IsOrderedFieldGraph F)
    (hC : IsCompleteOrderOn (lt F) (carrier F)) (hx : x ∈ˢ carrier F) (hy : y ∈ˢ carrier F)
    (hxy : lt F x y) :
    ∃ q, q ∈ˢ (rationalOrdinalSet : V) ∧
      lt F x (ordinalRationalValue F q) ∧ lt F (ordinalRationalValue F q) y := by
  let d := add F (neg F x) y
  have hnx := hF.neg_closed hx
  have hd : d ∈ˢ carrier F := hF.add_closed hnx hy
  have hdpos : lt F (zero F) d := by
    have h := hF.add_lt_add_left hx hy hnx hxy
    rwa [hF.neg_add_cancel hx] at h
  have hd₀ := (hF.ne_of_lt hF.zero_mem hdpos).symm
  obtain ⟨n, hn, hnlarge⟩ := archimedean hF hC (hF.inv_closed hd)
  have hn' := natValue_mem hF hn
  have hwidth := mul_lt_mul_pos hF (hF.inv_closed hd) hn' hd hdpos hnlarge
  rw [hF.mul_inv_cancel hd hd₀, hF.mul_comm hd hn'] at hwidth
  have hn₀ : n ≠ empty := by
    intro he
    rw [he, natValue_zero, hF.mul_comm hF.zero_mem hd, mul_zero hF hd] at hwidth
    exact hF.asymm hF.zero_mem hF.one_mem hF.zero_lt_one hwidth
  have hnpos := positive_natValue hF hn hn₀
  let l := mul F (natValue F n) x
  let u := mul F (natValue F n) y
  have hl : l ∈ˢ carrier F := hF.mul_closed hn' hx
  have hu : u ∈ˢ carrier F := hF.mul_closed hn' hy
  have hwidth' : lt F (add F l (one F)) u := by
    change lt F (one F) (mul F (natValue F n) (add F (neg F x) y)) at hwidth
    rw [hF.mul_add hn' hnx hy, mul_neg_right hF hn' hx] at hwidth
    have hh := hF.add_lt_add_left hF.one_mem (hF.add_closed (hF.neg_closed hl) hu) hl hwidth
    rw [← hF.add_assoc hl (hF.neg_closed hl) hu, hF.add_comm hl (hF.neg_closed hl),
      hF.neg_add_cancel hl, hF.add_comm hF.zero_mem hu, hF.add_zero hu] at hh
    exact hh
  obtain ⟨a, b, ha, hb, hv, hal, hlb⟩ := integer_interval hF hC hl
  have hb' := ordinalIntegerValue_mem hF hb
  have hbu : lt F (ordinalIntegerValue F b) u := by
    rcases add_right_le hF (ordinalIntegerValue_mem hF ha) hl hF.one_mem hal with h | h
    · rw [← hv] at h
      exact hF.trans hb' (hF.add_closed hl hF.one_mem) hu h hwidth'
    · rw [← hv] at h
      exact h.symm ▸ hwidth'
  let q := rationalOrdinalNormalize b n
  have hq : q ∈ˢ (rationalOrdinalSet : V) := (rationalOrdinalNormalize_spec hb hn hn₀).1
  have hq' := ordinalRationalValue_mem hF hq
  have hval : mul F (natValue F n) (ordinalRationalValue F q) = ordinalIntegerValue F b := by
    rw [show ordinalRationalValue F q = mul F (ordinalIntegerValue F b) (inv F (natValue F n)) from
      ordinalRationalValue_normalize hF hb hn hn₀,
      hF.mul_comm hn' (hF.mul_closed hb' (hF.inv_closed hn')), hF.mul_assoc hb' (hF.inv_closed hn') hn',
      hF.mul_comm (hF.inv_closed hn') hn', hF.mul_inv_cancel hn' (hF.ne_of_lt hF.zero_mem hnpos).symm,
      hF.mul_one hb']
  refine ⟨q, hq, (mul_lt_mul_iff_pos hF hx hq' hn' hnpos).mp ?_,
    (mul_lt_mul_iff_pos hF hq' hy hn' hnpos).mp ?_⟩
  · simpa only [hval] using hlb
  · simpa only [hval] using hbu

end Jech.Chapter04.OrderedFieldGraph
