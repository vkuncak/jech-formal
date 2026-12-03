import Jech.Chapter04.Reals

/-!
# Multiplication and reciprocals of real cuts

## Positive products

For nonnegative reals, multiplication has a particularly direct lower-cut
formula. A positive rational lower bound $a<x$ and another $b<y$ give
$a b<xy$. We include all rational numbers below such products, together
with every negative rational. The latter clause makes the same formula
work when one factor is zero: the resulting lower cut is exactly zero.

We first establish the arithmetic of these nonnegative cuts. Signed
multiplication can then be assembled using the additive-group operations
already proved. This order of construction keeps the field laws as
consequences of the definitions rather than assumptions about the
completed order.

<details class="proof" markdown="1">
<summary>Why the positive-product formula is a cut</summary>

Negative rationals make the lower part nonempty. Each input cut has a
positive excluded rational. Their product bounds all products of positive
lower members, so it is excluded from the output. Downward closure is
built into the strict inequalities. If a rational lies below zero or
below one of the witness products, the midpoint with that upper endpoint
is a larger rational still satisfying the same clause.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, positive real arithmetic underlying the
ordered-field construction, pp. 37–39.
**Statement:** A positive real cut has a positive rational member.
**Proof:** Rational zero is a member, and roundedness provides a larger member.
**Formalization:** The witness is named in the internal rational carrier. -/
theorem real_positive_member {x : V} (hx : x ∈ˢ (realSet : V))
    (hp : RealLT realZero x) : ∃ a : Rat, 0 < a ∧ rationalCode a ∈ˢ x := by
  obtain ⟨a, ha, hpos⟩ := real_rat_rounded hx ((real_pos_iff hx).mp hp)
  exact ⟨a, hpos, ha⟩

/-- **Source:** Jech, Chapter 4, boundedness of real cuts, pp. 37–39.
**Statement:** Every real cut excludes some positive rational.
**Proof:** An excluded rational may be replaced by any larger rational;
use one if the chosen excluded rational is nonpositive.
**Formalization:** Supplies a strictly positive arithmetic upper bound. -/
theorem real_positive_excluded {x : V} (hx : x ∈ˢ (realSet : V)) :
    ∃ b : Rat, 0 < b ∧ ¬ rationalCode b ∈ˢ x := by
  classical
  obtain ⟨b, hb⟩ := real_rat_excluded hx
  by_cases hpos : 0 < b
  · exact ⟨b, hpos, hb⟩
  · refine ⟨1, by decide, ?_⟩
    intro h1
    exact hb (real_rat_downward hx (by grind) h1)

/-- **Source:** Jech, Chapter 4, rational approximation within a real cut,
pp. 37–39. **Statement:** Two rational members have a common larger rational member.
**Proof:** Choose the larger of the two and then use roundedness.
**Formalization:** A finite comparison, with no family of choices. -/
theorem real_rat_common_upper {x : V} (hx : x ∈ˢ (realSet : V)) {a b : Rat}
    (ha : rationalCode a ∈ˢ x) (hb : rationalCode b ∈ˢ x) :
    ∃ c : Rat, rationalCode c ∈ˢ x ∧ a < c ∧ b < c := by
  classical
  by_cases hab : a < b
  · obtain ⟨c, hc, hbc⟩ := real_rat_rounded hx hb
    exact ⟨c, hc, by grind, hbc⟩
  · obtain ⟨c, hc, hac⟩ := real_rat_rounded hx ha
    exact ⟨c, hc, hac, by grind⟩

/-- **Source:** Jech, Chapter 4, nonnegative real addition, pp. 37–39.
**Statement:** A sum of nonnegative reals is nonnegative.
**Proof:** Monotonicity makes the sum at least its second summand, which is at least zero.
**Formalization:** Nonnegative comparison is actual lower-cut inclusion. -/
theorem realAdd_nonneg {x y : V} (_hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hxp : (realZero : V) ⊆ˢ x) (hyp : (realZero : V) ⊆ˢ y) :
    (realZero : V) ⊆ˢ realAdd x y := by
  have h := realAdd_mono_right (z := y) hxp
  rw [realZero_add hy] at h
  exact fun q hq => h q (hyp q hq)

/-- **Source:** Jech, Chapter 4, multiplication of nonnegative real cuts,
pp. 37–39. **Definition:** The positive product contains negative rationals
and rationals below products of positive members of the two cuts.
**Rationale:** The negative clause gives zero when either nonnegative input is zero.
**Formalization:** Separation constructs a subset of the existing rational carrier. -/
noncomputable def realPosMul (x y : V) : V :=
  rationalCutSet (fun q => q < 0 ∨ ∃ a b : Rat,
    0 < a ∧ rationalCode a ∈ˢ x ∧ 0 < b ∧ rationalCode b ∈ˢ y ∧ q < a * b)

/-- **Source:** Jech, Chapter 4, positive-product membership, pp. 37–39.
**Statement:** Membership has exactly the defining two-clause rational formula.
**Proof:** Apply the bounded rational-predicate membership bridge.
**Formalization:** An exact specification for the constructed operation. -/
theorem mem_realPosMul {x y : V} {q : Rat} :
    rationalCode q ∈ˢ realPosMul x y ↔ q < 0 ∨ ∃ a b : Rat,
      0 < a ∧ rationalCode a ∈ˢ x ∧ 0 < b ∧ rationalCode b ∈ˢ y ∧ q < a * b :=
  rationalCode_mem_cutSet

/-- **Source:** Jech, Chapter 4, closure of real multiplication, pp. 37–39.
**Statement:** The positive-product construction always produces a real from real inputs.
**Proof:** Positive excluded bounds bound all positive witness products;
downward closure and roundedness follow from strict rational inequalities.
**Formalization:** Closure is proved before any arithmetic law is assumed. -/
theorem realPosMul_mem_realSet {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) : realPosMul x y ∈ˢ (realSet : V) := by
  apply rationalCutSet_mem_realSet
  · exact ⟨-1, Or.inl (by decide)⟩
  · obtain ⟨a, ha, hax⟩ := real_positive_excluded hx
    obtain ⟨b, hb, hby⟩ := real_positive_excluded hy
    refine ⟨a * b, ?_⟩
    rintro (hneg | ⟨c, d, hc, hcx, hd, hdy, hprod⟩)
    · have := Rat.mul_pos ha hb
      grind
    · have hca := real_rat_lt_excluded hx hcx hax
      have hdb := real_rat_lt_excluded hy hdy hby
      have h1 := Rat.mul_lt_mul_of_pos_right hca hd
      have h2 := Rat.mul_lt_mul_of_pos_left hdb ha
      grind
  · intro a b hab hb
    rcases hb with hneg | ⟨c, d, hc, hcx, hd, hdy, hprod⟩
    · exact Or.inl (by grind)
    · exact Or.inr ⟨c, d, hc, hcx, hd, hdy, by grind⟩
  · intro a ha
    rcases ha with hneg | ⟨c, d, hc, hcx, hd, hdy, hprod⟩
    · exact ⟨a / 2, Or.inl (by grind), by grind⟩
    · exact ⟨(a + c * d) / 2, Or.inr ⟨c, d, hc, hcx, hd, hdy, by grind⟩, by grind⟩

/-- **Source:** Jech, Chapter 4, nonnegative real multiplication, pp. 37–39.
**Statement:** Every positive product is nonnegative.
**Proof:** Every negative rational is included by its first membership clause.
**Formalization:** Valid directly for the construction on arbitrary inputs. -/
theorem realPosMul_nonneg (x y : V) : (realZero : V) ⊆ˢ realPosMul x y := by
  intro q hq
  obtain ⟨a, rfl⟩ := mem_rationalSet.mp ((mem_realSet.mp real_zero_one_mem.1).subset q hq)
  exact mem_realPosMul.mpr (Or.inl (mem_realOfRat.mp hq))

/-- **Source:** Jech, Chapter 4, commutativity of positive real multiplication,
pp. 37–39. **Statement:** Positive-product cuts are symmetric in their inputs.
**Proof:** Exchange the rational witnesses and commute their product.
**Formalization:** An identity of the concrete bounded definitions. -/
theorem realPosMul_comm (x y : V) : realPosMul x y = realPosMul y x := by
  apply rationalCutSet_ext
  intro q
  constructor <;> intro h
  · rcases h with h | ⟨a, b, ha, hax, hb, hby, hq⟩
    · exact Or.inl h
    · exact Or.inr ⟨b, a, hb, hby, ha, hax, by simpa only [Rat.mul_comm] using hq⟩
  · rcases h with h | ⟨a, b, ha, hay, hb, hbx, hq⟩
    · exact Or.inl h
    · exact Or.inr ⟨b, a, hb, hbx, ha, hay, by simpa only [Rat.mul_comm] using hq⟩

/-- **Source:** Jech, Chapter 4, zero product, pp. 37–39.
**Statement:** Multiplication by real zero gives zero in the positive-product construction.
**Proof:** No positive rational belongs to the zero cut, leaving exactly the negative clause.
**Formalization:** Proves the absorbing law from membership. -/
theorem realPosMul_zero {x : V} (hx : x ∈ˢ (realSet : V)) :
    realPosMul x realZero = realZero := by
  apply real_ext_rat (realPosMul_mem_realSet hx real_zero_one_mem.1) real_zero_one_mem.1
  intro q
  rw [mem_realPosMul]
  change _ ↔ rationalCode q ∈ˢ (realOfRat 0 : V)
  rw [mem_realOfRat]
  constructor
  · rintro (h | ⟨a, b, ha, hax, hb, hby, hq⟩)
    · exact h
    · have hbn := mem_realOfRat.mp hby
      grind
  · exact Or.inl

/-- **Source:** Jech, Chapter 4, zero product, pp. 37–39.
**Statement:** Zero on the left also gives a zero positive product.
**Proof:** Commute and use the right absorbing law.
**Formalization:** The symmetric typed zero law. -/
theorem realZero_posMul {x : V} (hx : x ∈ˢ (realSet : V)) :
    realPosMul realZero x = realZero := by
  rw [realPosMul_comm, realPosMul_zero hx]

/-- **Source:** Jech, Chapter 4, positive multiplication, pp. 37–39.
**Statement:** The product of two strictly positive reals is strictly positive.
**Proof:** Positive rational members witness that rational zero belongs to the product cut.
**Formalization:** Positivity is checked by the exact real sign characterization. -/
theorem realPosMul_pos {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hxp : RealLT realZero x) (hyp : RealLT realZero y) :
    RealLT realZero (realPosMul x y) := by
  apply (real_pos_iff (realPosMul_mem_realSet hx hy)).mpr
  obtain ⟨a, ha, hax⟩ := real_positive_member hx hxp
  obtain ⟨b, hb, hby⟩ := real_positive_member hy hyp
  exact mem_realPosMul.mpr (Or.inr ⟨a, b, ha, hax, hb, hby, Rat.mul_pos ha hb⟩)

/-- **Source:** Jech, Chapter 4, positive-product approximation, pp. 37–39.
**Statement:** With two positive inputs every product-cut member has positive rational
factor witnesses; the separate negative clause is redundant.
**Proof:** For a negative member use any positive rational member of each input.
**Formalization:** The equivalence simplifies associativity and distributivity proofs. -/
theorem mem_realPosMul_of_pos {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hxp : RealLT realZero x) (hyp : RealLT realZero y) {q : Rat} :
    rationalCode q ∈ˢ realPosMul x y ↔ ∃ a b : Rat,
      0 < a ∧ rationalCode a ∈ˢ x ∧ 0 < b ∧ rationalCode b ∈ˢ y ∧ q < a * b := by
  rw [mem_realPosMul]
  constructor
  · rintro (hq | h)
    · obtain ⟨a, ha, hax⟩ := real_positive_member hx hxp
      obtain ⟨b, hb, hby⟩ := real_positive_member hy hyp
      have hprod := Rat.mul_pos ha hb
      exact ⟨a, b, ha, hax, hb, hby, by grind⟩
    · exact h
  · exact Or.inr

/-- **Source:** Jech, Chapter 4, monotonicity of nonnegative multiplication,
pp. 37–39. **Statement:** Enlarging either lower input can only enlarge a positive product.
**Proof:** Reuse the rational witnesses in the larger cut.
**Formalization:** Direct non-strict order preservation by set inclusion. -/
theorem realPosMul_mono {x y z : V} (hxy : x ⊆ˢ y) : realPosMul x z ⊆ˢ realPosMul y z := by
  intro q hq
  obtain ⟨r, rfl⟩ := mem_rationalSet.mp (mem_sep.mp hq).1
  rcases mem_realPosMul.mp hq with hneg | ⟨a, b, ha, hax, hb, hbz, hprod⟩
  · exact mem_realPosMul.mpr (Or.inl hneg)
  · exact mem_realPosMul.mpr (Or.inr ⟨a, b, ha, hxy _ hax, hb, hbz, hprod⟩)


/-!
## The nonnegative arithmetic laws

Associativity and distributivity express facts about rational lower
approximations. A witness for $(xy)z$ gives positive rationals with a
strict gap below their triple product. A rational inserted inside that
gap supplies the intermediate witness for $x(yz)$.

For distributivity, the two approximations to the repeated factor can
be replaced by a single larger rational member of that cut. The two
resulting lower product bounds then add. In the reverse direction, a
strict lower bound for $a(b+c)$ splits into lower bounds for $ab$ and
$ac$ by sharing its positive margin between the summands.

<details class="proof" markdown="1">
<summary>Why strict rational margins suffice</summary>

All witnesses lie strictly inside their cuts. Consequently each finite
algebraic rearrangement leaves room to choose an intermediate rational.
Midpoints provide those choices explicitly. Zero cases are handled by
the already proved absorbing law, so the arguments with division use
only strictly positive rational denominators.

</details>
-/

/-- **Source:** Jech, Chapter 4, positivity of real addition, pp. 37–39.
**Statement:** A positive real plus a nonnegative real is positive.
**Proof:** Pair a positive member of the first cut with its negative in the second cut.
**Formalization:** Rational zero then belongs to the constructed sum. -/
theorem realAdd_pos_of_pos_nonneg {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hxp : RealLT realZero x) (hyp : (realZero : V) ⊆ˢ y) :
    RealLT realZero (realAdd x y) := by
  obtain ⟨a, ha, hax⟩ := real_positive_member hx hxp
  apply (real_pos_iff (realAdd_mem_realSet hx hy)).mpr
  exact mem_realAdd.mpr ⟨a, -a, hax, hyp _ (mem_realOfRat.mpr (by grind)), by grind⟩

private theorem posMul_assoc_subset {x y z : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hz : z ∈ˢ (realSet : V))
    (hxp : RealLT realZero x) (hyp : RealLT realZero y) (hzp : RealLT realZero z) :
    realPosMul (realPosMul x y) z ⊆ˢ realPosMul x (realPosMul y z) := by
  classical
  intro p hp
  obtain ⟨q, rfl⟩ := mem_rationalSet.mp (mem_sep.mp hp).1
  by_cases hqneg : q < 0
  · exact mem_realPosMul.mpr (Or.inl hqneg)
  obtain ⟨d, c, hd, hdxy, hc, hcz, hqdc⟩ :=
    (mem_realPosMul_of_pos (realPosMul_mem_realSet hx hy) hz
      (realPosMul_pos hx hy hxp hyp) hzp).mp hp
  obtain ⟨a, b, ha, hax, hb, hby, hdab⟩ := (mem_realPosMul_of_pos hx hy hxp hyp).mp hdxy
  have hmult := Rat.mul_lt_mul_of_pos_right hdab hc
  have hbound : q < a * (b * c) := by grind
  have hdiv : q / a < b * c := (Rat.div_lt_iff' ha).mpr hbound
  have hdiv0 : 0 ≤ q / a := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.not_lt.mp hqneg) (Rat.le_of_lt (Rat.inv_pos.mpr ha))
  let e : Rat := (q / a + b * c) / 2
  have hbc := Rat.mul_pos hb hc
  have he0 : 0 < e := by dsimp [e]; grind
  have heupper : e < b * c := by dsimp [e]; grind
  have helower : q / a < e := by dsimp [e]; grind
  exact mem_realPosMul.mpr (Or.inr ⟨a, e, ha, hax, he0,
    mem_realPosMul.mpr (Or.inr ⟨b, c, hb, hby, hc, hcz, heupper⟩),
    (Rat.div_lt_iff' ha).mp helower⟩)

/-- **Source:** Jech, Chapter 4, associativity of positive real products, pp. 37–39.
**Statement:** Positive multiplication is associative on strictly positive reals.
**Proof:** Interpolate a rational intermediate product in a strict triple-product gap;
commutativity gives the reverse inclusion.
**Formalization:** Equality follows from membership in the actual product cuts. -/
theorem realPosMul_assoc_of_pos {x y z : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hz : z ∈ˢ (realSet : V))
    (hxp : RealLT realZero x) (hyp : RealLT realZero y) (hzp : RealLT realZero z) :
    realPosMul (realPosMul x y) z = realPosMul x (realPosMul y z) := by
  have hleft := posMul_assoc_subset hx hy hz hxp hyp hzp
  have hright := posMul_assoc_subset hz hy hx hzp hyp hxp
  rw [realPosMul_comm z y, realPosMul_comm y x,
    realPosMul_comm (realPosMul y z) x, realPosMul_comm z (realPosMul x y)] at hright
  exact ext (fun q => ⟨hleft q, hright q⟩)

/-- **Source:** Jech, Chapter 4, associativity of nonnegative real multiplication,
pp. 37–39. **Statement:** Positive multiplication is associative on all nonnegative reals.
**Proof:** Reduce zero factors with the absorbing law; otherwise use the positive case.
**Formalization:** Includes the boundary cases required for nonnegative arithmetic. -/
theorem realPosMul_assoc {x y z : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hz : z ∈ˢ (realSet : V))
    (hxp : (realZero : V) ⊆ˢ x) (hyp : (realZero : V) ⊆ˢ y) (hzp : (realZero : V) ⊆ˢ z) :
    realPosMul (realPosMul x y) z = realPosMul x (realPosMul y z) := by
  rcases cut_le_iff.mpr hxp with he | hxp
  · rw [← he, realZero_posMul hy, realZero_posMul hz,
      realZero_posMul (realPosMul_mem_realSet hy hz)]
  rcases cut_le_iff.mpr hyp with he | hyp
  · rw [← he, realPosMul_zero hx, realZero_posMul hz, realPosMul_zero hx]
  rcases cut_le_iff.mpr hzp with he | hzp
  · rw [← he, realPosMul_zero (realPosMul_mem_realSet hx hy), realPosMul_zero hy, realPosMul_zero hx]
  exact realPosMul_assoc_of_pos hx hy hz hxp hyp hzp

/-- **Source:** Jech, Chapter 4, multiplicative identity for nonnegative reals,
pp. 37–39. **Statement:** Positive multiplication by real one fixes a nonnegative real.
**Proof:** Every witness product is below its first factor; conversely a rational
strict margin below a cut member admits a positive rational factor below one.
**Formalization:** Uses division only by a proved positive rational member. -/
theorem realPosMul_one {x : V} (hx : x ∈ˢ (realSet : V)) (hxp : (realZero : V) ⊆ˢ x) :
    realPosMul x realOne = x := by
  classical
  apply real_ext_rat (realPosMul_mem_realSet hx real_zero_one_mem.2) hx
  intro q
  constructor
  · intro hq
    rcases mem_realPosMul.mp hq with hneg | ⟨a, b, ha, hax, hb, hbone, hqab⟩
    · exact hxp _ (mem_realOfRat.mpr hneg)
    · have hb1 := mem_realOfRat.mp hbone
      have hprod := Rat.mul_lt_mul_of_pos_left hb1 ha
      rw [Rat.mul_one] at hprod
      exact real_rat_downward hx (by grind) hax
  · intro hq
    by_cases hqneg : q < 0
    · exact mem_realPosMul.mpr (Or.inl hqneg)
    obtain ⟨a, hax, hqa⟩ := real_rat_rounded hx hq
    have ha : 0 < a := by grind
    have hdiv : q / a < 1 := (Rat.div_lt_iff' ha).mpr (by simpa only [Rat.mul_one] using hqa)
    have hdiv0 : 0 ≤ q / a := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.not_lt.mp hqneg) (Rat.le_of_lt (Rat.inv_pos.mpr ha))
    let b : Rat := (q / a + 1) / 2
    have hb : 0 < b := by dsimp [b]; grind
    have hb1 : b < 1 := by dsimp [b]; grind
    have hqb : q / a < b := by dsimp [b]; grind
    exact mem_realPosMul.mpr (Or.inr ⟨a, b, ha, hax, hb, mem_realOfRat.mpr hb1,
      (Rat.div_lt_iff' ha).mp hqb⟩)

/-- **Source:** Jech, Chapter 4, distributivity of positive real multiplication,
pp. 37–39. **Statement:** Positive multiplication distributes across sums of strictly positive reals.
**Proof:** Share a strict rational margin in one direction; enlarge the repeated
factor's two lower witnesses to a common member in the other.
**Formalization:** Both inclusions are witnessed by explicit rational arithmetic. -/
theorem realPosMul_add_of_pos {x y z : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hz : z ∈ˢ (realSet : V))
    (hxp : RealLT realZero x) (hyp : RealLT realZero y) (hzp : RealLT realZero z) :
    realPosMul x (realAdd y z) = realAdd (realPosMul x y) (realPosMul x z) := by
  have hyz := realAdd_mem_realSet hy hz
  have hyzp := realAdd_pos_of_pos_nonneg hy hz hyp hzp.1
  apply real_ext_rat (realPosMul_mem_realSet hx hyz)
    (realAdd_mem_realSet (realPosMul_mem_realSet hx hy) (realPosMul_mem_realSet hx hz))
  intro q
  constructor
  · intro hq
    obtain ⟨a, d, ha, hax, hd, hdyz, hqad⟩ :=
      (mem_realPosMul_of_pos hx hyz hxp hyzp).mp hq
    obtain ⟨b, c, hby, hcz, he⟩ := mem_realAdd.mp hdyz
    obtain ⟨b0, hb0, hb0y⟩ := real_positive_member hy hyp
    obtain ⟨c0, hc0, hc0z⟩ := real_positive_member hz hzp
    obtain ⟨b1, hb1y, hbb1, hb0b1⟩ := real_rat_common_upper hy hby hb0y
    obtain ⟨c1, hc1z, hcc1, hc0c1⟩ := real_rat_common_upper hz hcz hc0z
    have hb1 : 0 < b1 := by grind
    have hc1 : 0 < c1 := by grind
    have hdsum : d < b1 + c1 := by grind
    have hmult := Rat.mul_lt_mul_of_pos_left hdsum ha
    have hmargin : q < a * b1 + a * c1 := by grind
    let e : Rat := (a * b1 + a * c1 - q) / 2
    have hepos : 0 < e := by dsimp [e]; grind
    refine mem_realAdd.mpr ⟨a * b1 - e, a * c1 - e,
      mem_realPosMul.mpr (Or.inr ⟨a, b1, ha, hax, hb1, hb1y, ?_⟩),
      mem_realPosMul.mpr (Or.inr ⟨a, c1, ha, hax, hc1, hc1z, ?_⟩), ?_⟩
    · grind
    · grind
    · dsimp [e]; grind
  · intro hq
    obtain ⟨u, v, huxy, hvxz, he⟩ := mem_realAdd.mp hq
    obtain ⟨a, b, ha, hax, hb, hby, huab⟩ := (mem_realPosMul_of_pos hx hy hxp hyp).mp huxy
    obtain ⟨c, d, hc, hcx, hd, hdz, hvcd⟩ := (mem_realPosMul_of_pos hx hz hxp hzp).mp hvxz
    obtain ⟨e, hex, hae, hce⟩ := real_rat_common_upper hx hax hcx
    have hepos : 0 < e := by grind
    have h1 := Rat.mul_lt_mul_of_pos_right hae hb
    have h2 := Rat.mul_lt_mul_of_pos_right hce hd
    refine mem_realPosMul.mpr (Or.inr ⟨e, b + d, hepos, hex, by grind,
      mem_realAdd.mpr ⟨b, d, hby, hdz, rfl⟩, ?_⟩)
    grind

/-- **Source:** Jech, Chapter 4, distributivity of nonnegative real multiplication,
pp. 37–39. **Statement:** Positive multiplication distributes across sums of nonnegative reals.
**Proof:** Remove zero inputs with the identity and absorbing laws, then use positive distributivity.
**Formalization:** Completes the nonnegative semiring laws on the actual cut carrier. -/
theorem realPosMul_add {x y z : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hz : z ∈ˢ (realSet : V))
    (hxp : (realZero : V) ⊆ˢ x) (hyp : (realZero : V) ⊆ˢ y) (hzp : (realZero : V) ⊆ˢ z) :
    realPosMul x (realAdd y z) = realAdd (realPosMul x y) (realPosMul x z) := by
  rcases cut_le_iff.mpr hxp with he | hxp
  · rw [← he, realZero_posMul (realAdd_mem_realSet hy hz), realZero_posMul hy,
      realZero_posMul hz, realAdd_zero real_zero_one_mem.1]
  rcases cut_le_iff.mpr hyp with he | hyp
  · rw [← he, realZero_add hz, realPosMul_zero hx,
      realZero_add (realPosMul_mem_realSet hx hz)]
  rcases cut_le_iff.mpr hzp with he | hzp
  · rw [← he, realAdd_zero hy, realPosMul_zero hx,
      realAdd_zero (realPosMul_mem_realSet hx hy)]
  exact realPosMul_add_of_pos hx hy hz hxp hyp hzp


/-!
## Passing from nonnegative products to signed products

Every real is either nonnegative or the negative of a nonnegative real.
For a fixed nonnegative factor, extend positive multiplication to the
whole line by the familiar sign rule. Its additivity is not automatic:
when summands have opposite signs, the positive-product distributive law
must be combined with cancellation.

The useful intermediate statement concerns a difference $a-b$ of two
nonnegative reals. If $b\leq a$, write $a=(a-b)+b$ and distribute the
nonnegative product. If $a\leq b$, apply the same argument to $b-a$ and
negate. This proves the signed rule respects every difference, and hence
every sum. Applying the sign rule to the other factor then defines full
multiplication.

<details class="proof" markdown="1">
<summary>The role of cancellation in the signed extension</summary>

The two cases compare actual real cuts by inclusion. Translating that
inclusion by a negative proves that the appropriate difference is
nonnegative. The already proved nonnegative distributive equality has
a common summand; additive cancellation removes it. No field law for
signed products is used before it has been established this way.

</details>
-/

/-- **Source:** Jech, Chapter 4, signs of real numbers, pp. 37–39.
**Statement:** A real's negative is nonnegative exactly when the real is nonpositive.
**Proof:** Apply order reversal and double negation.
**Formalization:** Non-strict signs are inclusion relations between actual cuts. -/
theorem realNeg_nonneg_iff {x : V} (hx : x ∈ˢ (realSet : V)) :
    (realZero : V) ⊆ˢ realNeg x ↔ x ⊆ˢ realZero := by
  constructor
  · intro h
    have hn := realNeg_mono h
    rw [realNeg_zero, realNeg_neg hx] at hn
    exact hn
  · intro h
    have hn := realNeg_mono h
    rw [realNeg_zero] at hn
    exact hn

/-- **Source:** Jech, Chapter 4, positive and negative signs, pp. 37–39.
**Statement:** Every real is a nonnegative real or the negative of a nonnegative real.
**Proof:** Compare its cut with zero and use order reversal.
**Formalization:** The witness remains a member of the same real carrier. -/
theorem real_signed_nonnegative {x : V} (hx : x ∈ˢ (realSet : V)) :
    ∃ a, a ∈ˢ (realSet : V) ∧ (realZero : V) ⊆ˢ a ∧ (x = a ∨ x = realNeg a) := by
  rcases (mem_realSet.mp hx).subset_total rational_linearOrder
      (mem_realSet.mp (real_zero_one_mem (V := V)).1) with hx0 | h0x
  · exact ⟨realNeg x, realNeg_mem_realSet hx, (realNeg_nonneg_iff hx).mpr hx0,
      Or.inr (realNeg_neg hx).symm⟩
  · exact ⟨x, hx, h0x, Or.inl rfl⟩

/-- **Source:** Jech, Chapter 4, subtraction and real comparison, pp. 37–39.
**Statement:** A difference is nonnegative exactly when its minuend is at least its subtrahend.
**Proof:** Translate the inclusion by the negative subtrahend and use the inverse law.
**Formalization:** The derived subtraction is the actual cut sum with a negative. -/
theorem realSub_nonneg_iff {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) : (realZero : V) ⊆ˢ realSub x y ↔ y ⊆ˢ x := by
  have h := realAdd_subset_iff hy hx (realNeg_mem_realSet hy)
  rw [realAdd_neg_cancel hy] at h
  exact h

/-- **Source:** Jech, Chapter 4, subtraction cancellation, pp. 37–39.
**Statement:** Adding back a subtracted real recovers the minuend.
**Proof:** Reassociate and cancel the negative with the original subtrahend.
**Formalization:** A consequence of the constructed additive-group laws. -/
theorem realSub_add_cancel {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) : realAdd (realSub x y) y = x := by
  unfold realSub
  rw [realAdd_assoc, realNeg_add_cancel hy, realAdd_zero hx]

/-- **Source:** Jech, Chapter 4, negative differences, pp. 37–39.
**Statement:** Negating a difference reverses its two entries.
**Proof:** Distribute negation, cancel double negation, and commute the sum.
**Formalization:** A typed identity of the concrete cut operations. -/
theorem realNeg_sub {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) : realNeg (realSub x y) = realSub y x := by
  unfold realSub
  rw [realNeg_add hx (realNeg_mem_realSet hy), realNeg_neg hy, realAdd_comm]

/-- **Source:** Jech, Chapter 4, multiplication by a nonnegative real, pp. 37–39.
**Definition:** Extend the positive product to a signed first factor by negation.
**Rationale:** This intermediate operation permits a direct cancellation proof of additivity.
**Formalization:** The sign is determined by inclusion of the zero cut. -/
noncomputable def realScale (x y : V) : V := by
  classical
  exact if (realZero : V) ⊆ˢ x then realPosMul x y else realNeg (realPosMul (realNeg x) y)

/-- **Source:** Jech, Chapter 4, signed-product closure, pp. 37–39.
**Statement:** Signed scaling sends real inputs to a real output.
**Proof:** Both sign branches use closed cut operations.
**Formalization:** No nonnegative premise is needed merely for closure. -/
theorem realScale_mem_realSet {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) : realScale x y ∈ˢ (realSet : V) := by
  classical
  unfold realScale
  split
  · exact realPosMul_mem_realSet hx hy
  · exact realNeg_mem_realSet (realPosMul_mem_realSet (realNeg_mem_realSet hx) hy)

/-- **Source:** Jech, Chapter 4, nonnegative branch of signed multiplication,
pp. 37–39. **Statement:** Signed scaling agrees with the positive product on a nonnegative first input.
**Proof:** Evaluate the defining inclusion test.
**Formalization:** The exact branch formula for the constructed operation. -/
theorem realScale_of_nonneg {x y : V} (hxp : (realZero : V) ⊆ˢ x) :
    realScale x y = realPosMul x y := by
  classical
  exact ite_eq_left hxp

/-- **Source:** Jech, Chapter 4, sign rule at a nonnegative input, pp. 37–39.
**Statement:** Scaling the negative of a nonnegative real negates its positive product.
**Proof:** If both signs are nonnegative the input is zero; otherwise evaluate the negative branch.
**Formalization:** The zero boundary is proved explicitly. -/
theorem realScale_neg_of_nonneg {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hxp : (realZero : V) ⊆ˢ x) :
    realScale (realNeg x) y = realNeg (realPosMul x y) := by
  classical
  by_cases hnp : (realZero : V) ⊆ˢ realNeg x
  · have hx0 : x = realZero := ext (fun q =>
      ⟨((realNeg_nonneg_iff hx).mp hnp) q, hxp q⟩)
    rw [hx0, realNeg_zero, realScale_of_nonneg (Subset.refl _), realZero_posMul hy, realNeg_zero]
  · unfold realScale
    rw [ite_eq_right hnp, realNeg_neg hx]

/-- **Source:** Jech, Chapter 4, signed zero product, pp. 37–39.
**Statement:** Signed scaling by zero is zero.
**Proof:** Either sign branch reduces to a positive zero product and negation fixes zero.
**Formalization:** Includes arbitrary real first inputs. -/
theorem realScale_zero {x : V} (hx : x ∈ˢ (realSet : V)) : realScale x realZero = realZero := by
  classical
  unfold realScale
  split
  · exact realPosMul_zero hx
  · rw [realPosMul_zero (realNeg_mem_realSet hx), realNeg_zero]

/-- **Source:** Jech, Chapter 4, left distributivity for nonnegative products,
pp. 37–39. **Statement:** A nonnegative sum in the first factor distributes as well.
**Proof:** Commute products and use the proved right-sum formula.
**Formalization:** A symmetric form used by the signed-extension argument. -/
theorem realPosMul_add_left {a b c : V} (ha : a ∈ˢ (realSet : V))
    (hb : b ∈ˢ (realSet : V)) (hc : c ∈ˢ (realSet : V))
    (hap : (realZero : V) ⊆ˢ a) (hbp : (realZero : V) ⊆ˢ b) (hcp : (realZero : V) ⊆ˢ c) :
    realPosMul (realAdd a b) c = realAdd (realPosMul a c) (realPosMul b c) := by
  rw [realPosMul_comm (realAdd a b) c, realPosMul_add hc ha hb hcp hap hbp,
    realPosMul_comm c a, realPosMul_comm c b]

private theorem scale_sub_nonneg_difference {a b c : V} (ha : a ∈ˢ (realSet : V))
    (hb : b ∈ˢ (realSet : V)) (hc : c ∈ˢ (realSet : V))
    (_hap : (realZero : V) ⊆ˢ a) (hbp : (realZero : V) ⊆ˢ b) (hcp : (realZero : V) ⊆ˢ c)
    (hba : b ⊆ˢ a) :
    realPosMul (realSub a b) c = realSub (realPosMul a c) (realPosMul b c) := by
  have hs : realSub a b ∈ˢ (realSet : V) := realAdd_mem_realSet ha (realNeg_mem_realSet hb)
  have hsp := (realSub_nonneg_iff ha hb).mpr hba
  have he := realPosMul_add_left hs hb hc hsp hbp hcp
  rw [realSub_add_cancel ha hb] at he
  apply realAdd_right_cancel (realPosMul_mem_realSet hs hc)
    (realAdd_mem_realSet (realPosMul_mem_realSet ha hc)
      (realNeg_mem_realSet (realPosMul_mem_realSet hb hc)))
    (realPosMul_mem_realSet hb hc)
  change realAdd (realPosMul (realSub a b) c) (realPosMul b c) =
    realAdd (realSub (realPosMul a c) (realPosMul b c)) (realPosMul b c)
  rw [realSub_add_cancel (realPosMul_mem_realSet ha hc) (realPosMul_mem_realSet hb hc)]
  exact he.symm

/-- **Source:** Jech, Chapter 4, signed scaling of differences, pp. 37–39.
**Statement:** Scaling a difference of nonnegative reals gives the difference of their positive products.
**Proof:** Compare the two inputs; distribute a nonnegative difference plus its subtrahend,
cancel, and negate in the reverse case.
**Formalization:** This is the substantive compatibility needed for signed distributivity. -/
theorem realScale_sub {a b c : V} (ha : a ∈ˢ (realSet : V))
    (hb : b ∈ˢ (realSet : V)) (hc : c ∈ˢ (realSet : V))
    (hap : (realZero : V) ⊆ˢ a) (hbp : (realZero : V) ⊆ˢ b) (hcp : (realZero : V) ⊆ˢ c) :
    realScale (realSub a b) c = realSub (realPosMul a c) (realPosMul b c) := by
  rcases (mem_realSet.mp hb).subset_total rational_linearOrder (mem_realSet.mp ha) with hba | hab
  · rw [realScale_of_nonneg ((realSub_nonneg_iff ha hb).mpr hba)]
    exact scale_sub_nonneg_difference ha hb hc hap hbp hcp hba
  · have hs : realSub b a ∈ˢ (realSet : V) := realAdd_mem_realSet hb (realNeg_mem_realSet ha)
    have hsp := (realSub_nonneg_iff hb ha).mpr hab
    have he := scale_sub_nonneg_difference hb ha hc hbp hap hcp hab
    rw [← realNeg_sub hb ha, realScale_neg_of_nonneg hs hc hsp, he,
      realNeg_sub (realPosMul_mem_realSet hb hc) (realPosMul_mem_realSet ha hc)]

/-- **Source:** Jech, Chapter 4, additivity of signed scaling, pp. 37–39.
**Statement:** For a nonnegative second factor, signed scaling preserves addition of arbitrary reals.
**Proof:** Represent each input by a sign and a nonnegative cut; use nonnegative distributivity,
the difference formula, and negation of sums in the four sign cases.
**Formalization:** Proves signed distributivity without assuming a real ring. -/
theorem realScale_add {x y z : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hz : z ∈ˢ (realSet : V)) (hzp : (realZero : V) ⊆ˢ z) :
    realScale (realAdd x y) z = realAdd (realScale x z) (realScale y z) := by
  obtain ⟨a, ha, hap, hxa | hxa⟩ := real_signed_nonnegative hx <;>
    obtain ⟨b, hb, hbp, hyb | hyb⟩ := real_signed_nonnegative hy
  · rw [hxa, hyb, realScale_of_nonneg (realAdd_nonneg ha hb hap hbp),
      realScale_of_nonneg hap, realScale_of_nonneg hbp]
    exact realPosMul_add_left ha hb hz hap hbp hzp
  · rw [hxa, hyb, realScale_of_nonneg hap, realScale_neg_of_nonneg hb hz hbp]
    exact realScale_sub ha hb hz hap hbp hzp
  · rw [hxa, hyb, realAdd_comm (realNeg a) b,
      realScale_neg_of_nonneg ha hz hap, realScale_of_nonneg hbp,
      realAdd_comm (realNeg (realPosMul a z)) (realPosMul b z)]
    exact realScale_sub hb ha hz hbp hap hzp
  · rw [hxa, hyb, ← realNeg_add ha hb,
      realScale_neg_of_nonneg (realAdd_mem_realSet ha hb) hz (realAdd_nonneg ha hb hap hbp),
      realScale_neg_of_nonneg ha hz hap, realScale_neg_of_nonneg hb hz hbp,
      realPosMul_add_left ha hb hz hap hbp hzp,
      realNeg_add (realPosMul_mem_realSet ha hz) (realPosMul_mem_realSet hb hz)]


/-- **Source:** Jech, Chapter 4, multiplication of arbitrary real cuts, pp. 37–39.
**Definition:** Apply signed scaling to a nonnegative second factor, and negate
when that second factor is negative.
**Rationale:** The two sign extensions recover the usual four sign rules.
**Formalization:** Built solely from the previously constructed cut operations. -/
noncomputable def realMul (x y : V) : V := by
  classical
  exact if (realZero : V) ⊆ˢ y then realScale x y else realNeg (realScale x (realNeg y))

/-- **Source:** Jech, Chapter 4, closure of real multiplication, pp. 37–39.
**Statement:** The full signed product of real cuts is a real cut.
**Proof:** Both sign branches use signed scaling and negation, already proved closed.
**Formalization:** Establishes an actual binary operation on the real carrier. -/
theorem realMul_mem_realSet {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) : realMul x y ∈ˢ (realSet : V) := by
  classical
  unfold realMul
  split
  · exact realScale_mem_realSet hx hy
  · exact realNeg_mem_realSet (realScale_mem_realSet hx (realNeg_mem_realSet hy))

/-- **Source:** Jech, Chapter 4, sign branches of real multiplication, pp. 37–39.
**Statement:** A nonnegative second factor selects signed scaling directly.
**Proof:** Evaluate the defining sign test.
**Formalization:** An exact equality between the constructed operations. -/
theorem realMul_of_nonneg_right {x y : V} (hyp : (realZero : V) ⊆ˢ y) :
    realMul x y = realScale x y := by
  classical
  exact ite_eq_left hyp

/-- **Source:** Jech, Chapter 4, agreement of signed and nonnegative products,
pp. 37–39. **Statement:** The full product agrees with positive multiplication on nonnegative inputs.
**Proof:** Evaluate both sign tests.
**Formalization:** Connects the full operation to its proved nonnegative arithmetic. -/
theorem realMul_of_nonneg {x y : V} (hxp : (realZero : V) ⊆ˢ x) (hyp : (realZero : V) ⊆ˢ y) :
    realMul x y = realPosMul x y := by
  rw [realMul_of_nonneg_right hyp, realScale_of_nonneg hxp]

/-- **Source:** Jech, Chapter 4, zero law for real multiplication, pp. 37–39.
**Statement:** Every real multiplied by zero is zero.
**Proof:** Select the nonnegative second-factor branch and use the signed scaling zero law.
**Formalization:** The right absorbing law for the full multiplication. -/
theorem realMul_zero {x : V} (hx : x ∈ˢ (realSet : V)) : realMul x realZero = realZero := by
  rw [realMul_of_nonneg_right (Subset.refl _), realScale_zero hx]

/-- **Source:** Jech, Chapter 4, negative-factor rule, pp. 37–39.
**Statement:** Negating a nonnegative second factor negates the corresponding scaling.
**Proof:** The only overlap of nonnegative signs is zero; otherwise use the negative branch.
**Formalization:** Treats the zero boundary explicitly rather than using a strict-sign shortcut. -/
theorem realMul_neg_of_nonneg {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hyp : (realZero : V) ⊆ˢ y) :
    realMul x (realNeg y) = realNeg (realScale x y) := by
  classical
  by_cases hnp : (realZero : V) ⊆ˢ realNeg y
  · have hy0 : y = realZero := ext (fun q =>
      ⟨((realNeg_nonneg_iff hy).mp hnp) q, hyp q⟩)
    rw [hy0, realNeg_zero, realMul_zero hx, realScale_zero hx, realNeg_zero]
  · unfold realMul
    rw [ite_eq_right hnp, realNeg_neg hy]

/-- **Source:** Jech, Chapter 4, commutativity of real multiplication, pp. 37–39.
**Statement:** Full signed multiplication is commutative.
**Proof:** Write both inputs as signed nonnegative reals and apply the four sign rules
and commutativity of the positive product.
**Formalization:** Covers all real inputs of the concrete construction. -/
theorem realMul_comm {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) : realMul x y = realMul y x := by
  obtain ⟨a, ha, hap, hxa | hxa⟩ := real_signed_nonnegative hx <;>
    obtain ⟨b, hb, hbp, hyb | hyb⟩ := real_signed_nonnegative hy
  · rw [hxa, hyb, realMul_of_nonneg hap hbp, realMul_of_nonneg hbp hap, realPosMul_comm]
  · rw [hxa, hyb, realMul_neg_of_nonneg ha hb hbp, realScale_of_nonneg hap,
      realMul_of_nonneg_right hap, realScale_neg_of_nonneg hb ha hbp, realPosMul_comm]
  · rw [hxa, hyb, realMul_of_nonneg_right hbp, realScale_neg_of_nonneg ha hb hap,
      realMul_neg_of_nonneg hb ha hap, realScale_of_nonneg hbp, realPosMul_comm]
  · rw [hxa, hyb, realMul_neg_of_nonneg (realNeg_mem_realSet ha) hb hbp,
      realScale_neg_of_nonneg ha hb hap,
      realMul_neg_of_nonneg (realNeg_mem_realSet hb) ha hap,
      realScale_neg_of_nonneg hb ha hbp, realPosMul_comm]

/-- **Source:** Jech, Chapter 4, distributivity of real multiplication, pp. 37–39.
**Statement:** A sum in the first factor distributes for arbitrary real inputs.
**Proof:** If the second factor is nonnegative use signed scaling additivity;
otherwise use that additivity for its negative and distribute negation.
**Formalization:** The full distributive law follows from the proved cut formulas. -/
theorem realMul_add_left {x y z : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hz : z ∈ˢ (realSet : V)) :
    realMul (realAdd x y) z = realAdd (realMul x z) (realMul y z) := by
  classical
  by_cases hzp : (realZero : V) ⊆ˢ z
  · rw [realMul_of_nonneg_right hzp, realMul_of_nonneg_right hzp, realMul_of_nonneg_right hzp]
    exact realScale_add hx hy hz hzp
  · have hz0 : z ⊆ˢ (realZero : V) := by
      rcases (mem_realSet.mp hz).subset_total rational_linearOrder
          (mem_realSet.mp (real_zero_one_mem (V := V)).1) with h | h
      · exact h
      · exact False.elim (hzp h)
    have hnzp := (realNeg_nonneg_iff hz).mpr hz0
    simp only [realMul, ite_eq_right hzp]
    rw [realScale_add hx hy (realNeg_mem_realSet hz) hnzp,
      realNeg_add (realScale_mem_realSet hx (realNeg_mem_realSet hz))
        (realScale_mem_realSet hy (realNeg_mem_realSet hz))]

/-- **Source:** Jech, Chapter 4, right distributivity of real multiplication,
pp. 37–39. **Statement:** Multiplication distributes across a sum in the second factor.
**Proof:** Commute products and apply first-factor distributivity.
**Formalization:** Matches the distributive field axiom used by the rational field package. -/
theorem realMul_add {x y z : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hz : z ∈ˢ (realSet : V)) :
    realMul x (realAdd y z) = realAdd (realMul x y) (realMul x z) := by
  rw [realMul_comm hx (realAdd_mem_realSet hy hz), realMul_add_left hy hz hx,
    realMul_comm hy hx, realMul_comm hz hx]

/-- **Source:** Jech, Chapter 4, multiplication and negatives, pp. 37–39.
**Statement:** Negating the second factor negates the full product.
**Proof:** Represent the second input by a nonnegative magnitude and use double negation.
**Formalization:** A general sign identity for later ring-law proofs. -/
theorem realMul_neg_right {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) : realMul x (realNeg y) = realNeg (realMul x y) := by
  obtain ⟨a, ha, hap, hya | hya⟩ := real_signed_nonnegative hy
  · rw [hya, realMul_neg_of_nonneg hx ha hap, realMul_of_nonneg_right hap]
  · rw [hya, realNeg_neg ha, realMul_neg_of_nonneg hx ha hap,
      realNeg_neg (realScale_mem_realSet hx ha), realMul_of_nonneg_right hap]

/-- **Source:** Jech, Chapter 4, multiplication and negatives, pp. 37–39.
**Statement:** Negating the first factor negates the full product.
**Proof:** Commute and use the second-factor sign identity.
**Formalization:** The symmetric general sign law. -/
theorem realMul_neg_left {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) : realMul (realNeg x) y = realNeg (realMul x y) := by
  rw [realMul_comm (realNeg_mem_realSet hx) hy, realMul_neg_right hy hx, realMul_comm hy hx]

/-- **Source:** Jech, Chapter 4, zero multiplication, pp. 37–39.
**Statement:** Zero multiplied by any real is zero.
**Proof:** Commute and apply the right zero law.
**Formalization:** The left absorbing law for full multiplication. -/
theorem realZero_mul {x : V} (hx : x ∈ˢ (realSet : V)) : realMul realZero x = realZero := by
  rw [realMul_comm real_zero_one_mem.1 hx, realMul_zero hx]

/-- **Source:** Jech, Chapter 4, multiplicative identity in the real construction,
pp. 37–39. **Statement:** Full multiplication by real one fixes every real.
**Proof:** Write the input as a signed nonnegative cut and use the nonnegative identity law.
**Formalization:** The identity is the principal rational cut already named real one. -/
theorem realMul_one {x : V} (hx : x ∈ˢ (realSet : V)) : realMul x realOne = x := by
  rw [realMul_of_nonneg_right realZero_lt_one.1]
  obtain ⟨a, ha, hap, hxa | hxa⟩ := real_signed_nonnegative hx
  · rw [hxa, realScale_of_nonneg hap, realPosMul_one ha hap]
  · rw [hxa, realScale_neg_of_nonneg ha real_zero_one_mem.2 hap, realPosMul_one ha hap]

private theorem mul_assoc_neg_first {x y z : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hz : z ∈ˢ (realSet : V))
    (he : realMul (realMul x y) z = realMul x (realMul y z)) :
    realMul (realMul (realNeg x) y) z = realMul (realNeg x) (realMul y z) := by
  rw [realMul_neg_left hx hy, realMul_neg_left (realMul_mem_realSet hx hy) hz,
    realMul_neg_left hx (realMul_mem_realSet hy hz), he]

private theorem mul_assoc_neg_second {x y z : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hz : z ∈ˢ (realSet : V))
    (he : realMul (realMul x y) z = realMul x (realMul y z)) :
    realMul (realMul x (realNeg y)) z = realMul x (realMul (realNeg y) z) := by
  rw [realMul_neg_right hx hy, realMul_neg_left (realMul_mem_realSet hx hy) hz,
    realMul_neg_left hy hz, realMul_neg_right hx (realMul_mem_realSet hy hz), he]

private theorem mul_assoc_neg_third {x y z : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hz : z ∈ˢ (realSet : V))
    (he : realMul (realMul x y) z = realMul x (realMul y z)) :
    realMul (realMul x y) (realNeg z) = realMul x (realMul y (realNeg z)) := by
  rw [realMul_neg_right (realMul_mem_realSet hx hy) hz, realMul_neg_right hy hz,
    realMul_neg_right hx (realMul_mem_realSet hy hz), he]

/-- **Source:** Jech, Chapter 4, associativity of real multiplication, pp. 37–39.
**Statement:** Full signed multiplication is associative on the real carrier.
**Proof:** Prove the nonnegative instance and propagate it through negation in each factor.
**Formalization:** Every sign case reduces to already established cut identities. -/
theorem realMul_assoc {x y z : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hz : z ∈ˢ (realSet : V)) :
    realMul (realMul x y) z = realMul x (realMul y z) := by
  obtain ⟨a, ha, hap, hxa⟩ := real_signed_nonnegative hx
  obtain ⟨b, hb, hbp, hyb⟩ := real_signed_nonnegative hy
  obtain ⟨c, hc, hcp, hzc⟩ := real_signed_nonnegative hz
  have he : realMul (realMul a b) c = realMul a (realMul b c) := by
    rw [realMul_of_nonneg hap hbp, realMul_of_nonneg hbp hcp,
      realMul_of_nonneg (realPosMul_nonneg a b) hcp,
      realMul_of_nonneg hap (realPosMul_nonneg b c)]
    exact realPosMul_assoc ha hb hc hap hbp hcp
  rcases hxa with rfl | rfl <;> rcases hyb with rfl | rfl <;> rcases hzc with rfl | rfl
  · exact he
  · exact mul_assoc_neg_third ha hb hc he
  · exact mul_assoc_neg_second ha hb hc he
  · exact mul_assoc_neg_third ha (realNeg_mem_realSet hb) hc (mul_assoc_neg_second ha hb hc he)
  · exact mul_assoc_neg_first ha hb hc he
  · exact mul_assoc_neg_third (realNeg_mem_realSet ha) hb hc (mul_assoc_neg_first ha hb hc he)
  · exact mul_assoc_neg_second (realNeg_mem_realSet ha) hb hc (mul_assoc_neg_first ha hb hc he)
  · exact mul_assoc_neg_third (realNeg_mem_realSet ha) (realNeg_mem_realSet hb) hc
      (mul_assoc_neg_second (realNeg_mem_realSet ha) hb hc (mul_assoc_neg_first ha hb hc he))

/-- **Source:** Jech, Chapter 4, positivity of the real product, pp. 37–39.
**Statement:** The full product of two positive reals is positive.
**Proof:** It agrees with the positive product in these sign branches.
**Formalization:** Establishes the multiplicative order axiom directly on the cut carrier. -/
theorem realMul_pos {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hxp : RealLT realZero x) (hyp : RealLT realZero y) :
    RealLT realZero (realMul x y) := by
  rw [realMul_of_nonneg hxp.1 hyp.1]
  exact realPosMul_pos hx hy hxp hyp

/-- **Source:** Jech, Chapter 4, internal multiplication operation, pp. 37–39.
**Statement:** Real multiplication has an internal function graph on the real square.
**Proof:** Decode a pair in the product and use multiplication closure.
**Formalization:** Replacement is over the constructed internal real domain. -/
theorem realMul_graph :
    IsFunctionFrom
      (graph (prod (realSet : V) realSet) (fun p => realMul (pairFirst p) (pairSecond p)))
      (prod realSet realSet) realSet := by
  apply graph_isFunctionFrom
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
  rw [pairFirst_kpair, pairSecond_kpair]
  exact realMul_mem_realSet hx hy


/-!
## Rational products inside the completion

The cut multiplication is compatible with rational arithmetic. For
nonnegative rational endpoints $p,q$, its lower part is exactly the
rationals below $pq$. To see the less immediate inclusion, start with
$r<pq$. A positive rational $a<p$ can be chosen so that $r<aq$,
and then a positive rational $b<q$ so that $r<ab$. Midpoints after
dividing by the positive endpoints make these choices explicit.

The sign rules extend the conclusion to all rational inputs. This is
an arithmetic preservation theorem for the already constructed rational
embedding, so the order completion and the number-system construction
refer to the same copy of the rationals.

<details class="proof" markdown="1">
<summary>The explicit positive rational witnesses</summary>

If $r$ is negative, the negative clause already includes it. Otherwise,
with $p,q>0$, take $a=(r/q+p)/2$. Then $0<a<p$ and $r<aq$.
Next take $b=(r/a+q)/2$. It satisfies $0<b<q$ and $r<ab$.
The converse inclusion follows by multiplying the two strict positive
upper comparisons. The cases with a zero endpoint use the absorbing law.

</details>
-/

/-- **Source:** Jech, Chapter 4, signs of embedded rationals, pp. 37–39.
**Statement:** A nonnegative rational has a nonnegative principal real cut.
**Proof:** Every negative rational is strictly below its endpoint.
**Formalization:** Direct inclusion of zero's lower cut. -/
theorem realOfRat_nonneg {p : Rat} (hp : 0 ≤ p) : (realZero : V) ⊆ˢ realOfRat p := by
  intro q hq
  obtain ⟨a, rfl⟩ := mem_rationalSet.mp ((mem_realSet.mp (real_zero_one_mem (V := V)).1).subset q hq)
  have ha := mem_realOfRat.mp hq
  exact mem_realOfRat.mpr (by grind)

/-- **Source:** Jech, Chapter 4, multiplication of principal rational cuts,
pp. 37–39. **Statement:** Nonnegative rational cuts multiply to the cut of their rational product.
**Proof:** Bound positive rational witnesses for one inclusion and choose two successive
midpoint witnesses for the other.
**Formalization:** Establishes exact equality of the internal lower-cut sets. -/
theorem realPosMul_realOfRat {p q : Rat} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    realPosMul (realOfRat p : V) (realOfRat q) = realOfRat (p * q) := by
  classical
  by_cases hp0 : p = 0
  · subst p
    change realPosMul realZero (realOfRat q : V) = realOfRat (0 * q)
    rw [realZero_posMul (realOfRat_mem q), Rat.zero_mul]
    rfl
  by_cases hq0 : q = 0
  · subst q
    change realPosMul (realOfRat p : V) realZero = realOfRat (p * 0)
    rw [realPosMul_zero (realOfRat_mem p), Rat.mul_zero]
    rfl
  have hpp : 0 < p := by grind
  have hqp : 0 < q := by grind
  apply real_ext_rat (realPosMul_mem_realSet (realOfRat_mem p) (realOfRat_mem q)) (realOfRat_mem (p * q))
  intro r
  rw [mem_realPosMul, mem_realOfRat]
  constructor
  · rintro (hr | ⟨a, b, ha, hap, hb, hbq, hrab⟩)
    · have := Rat.mul_pos hpp hqp
      grind
    · have hap' := mem_realOfRat.mp hap
      have hbq' := mem_realOfRat.mp hbq
      have h1 := Rat.mul_lt_mul_of_pos_right hap' hb
      have h2 := Rat.mul_lt_mul_of_pos_left hbq' hpp
      grind
  · intro hr
    by_cases hrneg : r < 0
    · exact Or.inl hrneg
    have hrq : r / q < p := (Rat.div_lt_iff hqp).mpr hr
    have hrq0 : 0 ≤ r / q := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.not_lt.mp hrneg) (Rat.le_of_lt (Rat.inv_pos.mpr hqp))
    let a : Rat := (r / q + p) / 2
    have ha : 0 < a := by dsimp [a]; grind
    have hap : a < p := by dsimp [a]; grind
    have hrl : r / q < a := by dsimp [a]; grind
    have hraq : r < a * q := (Rat.div_lt_iff hqp).mp hrl
    have hra : r / a < q := (Rat.div_lt_iff' ha).mpr hraq
    have hra0 : 0 ≤ r / a := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.not_lt.mp hrneg) (Rat.le_of_lt (Rat.inv_pos.mpr ha))
    let b : Rat := (r / a + q) / 2
    have hb : 0 < b := by dsimp [b]; grind
    have hbq : b < q := by dsimp [b]; grind
    have hrb : r / a < b := by dsimp [b]; grind
    exact Or.inr ⟨a, b, ha, mem_realOfRat.mpr hap, hb, mem_realOfRat.mpr hbq,
      (Rat.div_lt_iff' ha).mp hrb⟩

private theorem rat_signed_nonnegative (p : Rat) : ∃ a : Rat, 0 ≤ a ∧ (p = a ∨ p = -a) := by
  rcases (Rat.le_total (a := 0) (b := p)) with h | h
  · exact ⟨p, h, Or.inl rfl⟩
  · exact ⟨-p, by grind, Or.inr (by grind)⟩

private theorem mul_realOfRat_nonneg {p q : Rat} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    realMul (realOfRat p : V) (realOfRat q) = realOfRat (p * q) := by
  rw [realMul_of_nonneg (realOfRat_nonneg hp) (realOfRat_nonneg hq)]
  exact realPosMul_realOfRat hp hq

/-- **Source:** Jech, Chapter 4, arithmetic-preserving rational embedding,
pp. 37–39. **Statement:** Multiplication of any principal rational reals agrees with rational multiplication.
**Proof:** Use the nonnegative formula and the sign identities in the four sign cases.
**Formalization:** Preserves multiplication through the exact rational-code/principal-cut bridge. -/
theorem realMul_realOfRat (p q : Rat) :
    realMul (realOfRat p : V) (realOfRat q) = realOfRat (p * q) := by
  obtain ⟨a, ha, hpa | hpa⟩ := rat_signed_nonnegative p <;>
    obtain ⟨b, hb, hqb | hqb⟩ := rat_signed_nonnegative q
  · rw [hpa, hqb]
    exact mul_realOfRat_nonneg ha hb
  · rw [hpa, hqb, ← realNeg_realOfRat b, realMul_neg_right (realOfRat_mem a) (realOfRat_mem b),
      mul_realOfRat_nonneg ha hb, realNeg_realOfRat, Rat.mul_neg]
  · rw [hpa, hqb, ← realNeg_realOfRat a, realMul_neg_left (realOfRat_mem a) (realOfRat_mem b),
      mul_realOfRat_nonneg ha hb, realNeg_realOfRat, Rat.neg_mul]
  · rw [hpa, hqb, ← realNeg_realOfRat a, ← realNeg_realOfRat b,
      realMul_neg_left (realOfRat_mem a) (realNeg_mem_realSet (realOfRat_mem b)),
      realMul_neg_right (realOfRat_mem a) (realOfRat_mem b),
      mul_realOfRat_nonneg ha hb, realNeg_realOfRat, realNeg_realOfRat, Rat.neg_mul, Rat.mul_neg]

/-- **Source:** Jech, Chapter 4, faithful rational-real inclusion, pp. 37–39.
**Statement:** Equal principal rational reals have equal rational values.
**Proof:** Principal-cut injectivity and rational-code injectivity compose.
**Formalization:** The bridge identifies no distinct rational values. -/
theorem realOfRat_injective {p q : Rat} (he : (realOfRat p : V) = realOfRat q) : p = q :=
  rationalCode_injective (principalCut_injective rational_linearOrder
    (rationalCode_mem p) (rationalCode_mem q) he)


/-!
## Reciprocals

For a positive cut $x$, an excluded positive rational $b$ is an upper
bound for $x$, so $1/b$ is a lower bound for $1/x$. The reciprocal cut
contains every negative rational and all rationals strictly below one
of these reciprocal upper bounds. A positive rational already inside
$x$ supplies an upper bound for this new cut.

The main point is to prove that multiplying these two constructed cuts
gives one. Every product witness is below one by lower/upper separation.
Conversely, if $0\leq r<1$, a sufficiently small rational step crossing
$x$ gives a lower member $a$ and an excluded member $a+\varepsilon$
with $r<a/(a+\varepsilon)$. A rational between $r/a$ and
$1/(a+\varepsilon)$ then witnesses that $r$ belongs to the product.

<details class="proof" markdown="1">
<summary>Choosing the reciprocal approximation quantitatively</summary>

Fix a positive rational $a_0$ inside $x$ and let
$\varepsilon=(1-r)a_0/2$. This step is positive and at most $a_0/2$.
Choose $a$ inside the cut with $a+\varepsilon$ excluded. Since the
excluded point is above $a_0$, we have $a>a_0/2>0$. It follows that
$\varepsilon<(1-r)a$, whereas $r\varepsilon<\varepsilon$.
Thus $r(a+\varepsilon)<a$, which is the required strict reciprocal
margin. The argument uses the earlier finite cut-crossing lemma, not
a presumed inverse operation on the completed order.

</details>
-/

private theorem rat_inv_strict {a b : Rat} (ha : 0 < a) (hb : 0 < b) (hab : a < b) :
    b⁻¹ < a⁻¹ := by
  have hm := Rat.mul_lt_mul_of_pos_right hab (Rat.inv_pos.mpr hb)
  rw [Rat.mul_inv_cancel b (Rat.ne_of_gt hb)] at hm
  have hh : b⁻¹ < 1 / a := (Rat.lt_div_iff ha).mpr (by simpa only [Rat.mul_comm] using hm)
  simpa only [Rat.div_def, Rat.one_mul] using hh

/-- **Source:** Jech, Chapter 4, reciprocal of a positive real cut, pp. 37–39.
**Definition:** The reciprocal lower part contains negative rationals and
rationals below reciprocals of positive excluded rationals of the input.
**Rationale:** Upper bounds reverse to lower bounds under positive inversion.
**Formalization:** A bounded subset of the existing internal rational set. -/
noncomputable def realPosInv (x : V) : V :=
  rationalCutSet (fun q => q < 0 ∨ ∃ b : Rat,
    0 < b ∧ ¬ rationalCode b ∈ˢ x ∧ q < b⁻¹)

/-- **Source:** Jech, Chapter 4, reciprocal-cut membership, pp. 37–39.
**Statement:** Reciprocal membership has exactly its two-clause rational formula.
**Proof:** Apply the bounded rational-subset membership theorem.
**Formalization:** Specifies the constructed inverse without an assumed field. -/
theorem mem_realPosInv {x : V} {q : Rat} : rationalCode q ∈ˢ realPosInv x ↔
    q < 0 ∨ ∃ b : Rat, 0 < b ∧ ¬ rationalCode b ∈ˢ x ∧ q < b⁻¹ := rationalCode_mem_cutSet

/-- **Source:** Jech, Chapter 4, reciprocal closure, pp. 37–39.
**Statement:** A positive real's positive-reciprocal construction is a real cut.
**Proof:** A positive lower member bounds all reciprocal witnesses above;
negative members give nonemptiness, and strict inequalities give downward closure and roundedness.
**Formalization:** The strict positivity premise is needed for boundedness. -/
theorem realPosInv_mem_realSet {x : V} (hx : x ∈ˢ (realSet : V))
    (hxp : RealLT realZero x) : realPosInv x ∈ˢ (realSet : V) := by
  apply rationalCutSet_mem_realSet
  · exact ⟨-1, Or.inl (by decide)⟩
  · obtain ⟨a, ha, hax⟩ := real_positive_member hx hxp
    refine ⟨a⁻¹, ?_⟩
    rintro (hneg | ⟨b, hb, hbx, hab⟩)
    · have := Rat.inv_pos.mpr ha
      grind
    · have hlt := rat_inv_strict ha hb (real_rat_lt_excluded hx hax hbx)
      grind
  · intro a b hab hb
    rcases hb with hneg | ⟨c, hc, hcx, hbc⟩
    · exact Or.inl (by grind)
    · exact Or.inr ⟨c, hc, hcx, by grind⟩
  · intro a ha
    rcases ha with hneg | ⟨b, hb, hbx, hab⟩
    · exact ⟨a / 2, Or.inl (by grind), by grind⟩
    · exact ⟨(a + b⁻¹) / 2, Or.inr ⟨b, hb, hbx, by grind⟩, by grind⟩

/-- **Source:** Jech, Chapter 4, sign of a reciprocal, pp. 37–39.
**Statement:** The constructed reciprocal of a positive real is positive.
**Proof:** A positive excluded rational has a positive reciprocal, placing zero in the new cut.
**Formalization:** Positivity belongs to the actual completed real order. -/
theorem realPosInv_pos {x : V} (hx : x ∈ˢ (realSet : V)) (hxp : RealLT realZero x) :
    RealLT realZero (realPosInv x) := by
  apply (real_pos_iff (realPosInv_mem_realSet hx hxp)).mpr
  obtain ⟨b, hb, hbx⟩ := real_positive_excluded hx
  exact mem_realPosInv.mpr (Or.inr ⟨b, hb, hbx, Rat.inv_pos.mpr hb⟩)

/-- **Source:** Jech, Chapter 4, multiplicative inverse construction, pp. 37–39.
**Statement:** A positive real multiplied by its positive reciprocal gives one.
**Proof:** Separation bounds every product witness below one; a sufficiently small
cut-crossing step supplies witnesses for every rational below one.
**Formalization:** Proves the inverse equation from the explicit reciprocal-cut membership law. -/
theorem realPosMul_inv_cancel {x : V} (hx : x ∈ˢ (realSet : V)) (hxp : RealLT realZero x) :
    realPosMul x (realPosInv x) = realOne := by
  classical
  have hi := realPosInv_mem_realSet hx hxp
  have hip := realPosInv_pos hx hxp
  apply real_ext_rat (realPosMul_mem_realSet hx hi) real_zero_one_mem.2
  intro q
  change _ ↔ rationalCode q ∈ˢ (realOfRat 1 : V)
  rw [mem_realOfRat]
  constructor
  · intro hq
    obtain ⟨a, b, ha, hax, hb, hbi, hqab⟩ := (mem_realPosMul_of_pos hx hi hxp hip).mp hq
    rcases mem_realPosInv.mp hbi with hbneg | ⟨c, hc, hcx, hbc⟩
    · grind
    · have hac := real_rat_lt_excluded hx hax hcx
      have h1 := Rat.mul_lt_mul_of_pos_left hbc ha
      have h2 := Rat.mul_lt_mul_of_pos_right hac (Rat.inv_pos.mpr hc)
      rw [Rat.mul_inv_cancel c (Rat.ne_of_gt hc)] at h2
      grind
  · intro hq
    by_cases hqneg : q < 0
    · exact mem_realPosMul.mpr (Or.inl hqneg)
    obtain ⟨a0, ha0, ha0x⟩ := real_positive_member hx hxp
    have hgap0 : (0 : Rat) < 1 - q := by grind
    let e : Rat := (1 - q) * a0 / 2
    have hmul0 := Rat.mul_pos hgap0 ha0
    have he : 0 < e := by dsimp [e]; grind
    have hsmall : e ≤ a0 / 2 := by
      have hm := Rat.mul_le_mul_of_nonneg_right (show 1 - q ≤ (1 : Rat) by grind)
        (Rat.le_of_lt ha0)
      dsimp [e]
      grind
    obtain ⟨a, hax, hupper⟩ := real_cut_step hx he
    have ha0upper := real_rat_lt_excluded hx ha0x hupper
    have halower : a0 / 2 < a := by grind
    have ha : 0 < a := by grind
    have hc : 0 < a + e := by grind
    have h1 := Rat.mul_lt_mul_of_pos_left halower hgap0
    have h2 := Rat.mul_lt_mul_of_pos_right hq he
    have hmargin : q * (a + e) < a := by
      dsimp [e] at h1 ⊢
      dsimp [e] at h2
      grind
    have hrecip : q < a * (a + e)⁻¹ := by
      have h := (Rat.lt_div_iff hc).mpr hmargin
      simpa only [Rat.div_def] using h
    have hdiv : q / a < (a + e)⁻¹ := (Rat.div_lt_iff' ha).mpr hrecip
    have hdiv0 : 0 ≤ q / a := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.not_lt.mp hqneg) (Rat.le_of_lt (Rat.inv_pos.mpr ha))
    let b : Rat := (q / a + (a + e)⁻¹) / 2
    have hcInv := Rat.inv_pos.mpr hc
    have hb : 0 < b := by dsimp [b]; grind
    have hbupper : b < (a + e)⁻¹ := by dsimp [b]; grind
    have hblower : q / a < b := by dsimp [b]; grind
    exact mem_realPosMul.mpr (Or.inr ⟨a, b, ha, hax, hb,
      mem_realPosInv.mpr (Or.inr ⟨a + e, hc, hupper, hbupper⟩),
      (Rat.div_lt_iff' ha).mp hblower⟩)


/-!
## The complete ordered field

Set the reciprocal of zero equal to zero, and define the reciprocal of
a negative real by negating the reciprocal of its positive negative.
This convention makes reciprocal a total operation on the real carrier;
the inverse equation itself is asserted precisely for nonzero inputs.

We can now collect the results: the real cuts form an ordered field,
the rational embedding preserves its operations, and the order is
complete by the union construction proved earlier. These are properties
of the same internal set throughout the development.

<details class="proof" markdown="1">
<summary>Negative reciprocals and preservation of rational inverses</summary>

For a negative input, the two negative signs in the product cancel,
reducing the inverse equation to the positive case. In an associative
commutative multiplication with unit, an inverse is unique: if $xy=1$
and $xz=1$, then $y=y(xz)=(yx)z=z$. The embedded rational reciprocal
and the constructed real reciprocal both satisfy the same inverse
equation, so they agree. Zero is checked separately from the total
operation definitions.

</details>
-/

/-- **Source:** Jech, Chapter 4, sign of the negative of a negative real,
pp. 37–39. **Statement:** Negating a strictly negative real gives a positive real.
**Proof:** Reverse the strict comparison with zero and simplify negative zero.
**Formalization:** A sign fact used to justify the reciprocal branch domain. -/
theorem realNeg_pos_of_neg {x : V} (hx : x ∈ˢ (realSet : V)) (hxn : RealLT x realZero) :
    RealLT realZero (realNeg x) := by
  have h := realNeg_lt hx real_zero_one_mem.1 hxn
  rw [realNeg_zero] at h
  exact h

/-- **Source:** Jech, Chapter 4, real reciprocal operation, pp. 37–39.
**Definition:** Use the positive reciprocal for positive inputs, its negative
for negative inputs, and zero at zero.
**Rationale:** This makes reciprocal total while retaining the nonzero inverse law.
**Formalization:** Each nonzero branch is justified by its exact strict sign test. -/
noncomputable def realInv (x : V) : V := by
  classical
  exact if RealLT realZero x then realPosInv x
    else if RealLT x realZero then realNeg (realPosInv (realNeg x)) else realZero

/-- **Source:** Jech, Chapter 4, reciprocal closure, pp. 37–39.
**Statement:** Every real has a real reciprocal under the total zero convention.
**Proof:** Each positive-reciprocal branch receives a proved positive cut.
**Formalization:** Establishes reciprocal as an operation on the actual real set. -/
theorem realInv_mem_realSet {x : V} (hx : x ∈ˢ (realSet : V)) : realInv x ∈ˢ (realSet : V) := by
  classical
  unfold realInv
  split
  · rename_i hp
    exact realPosInv_mem_realSet hx hp
  · split
    · rename_i hn
      exact realNeg_mem_realSet (realPosInv_mem_realSet (realNeg_mem_realSet hx) (realNeg_pos_of_neg hx hn))
    · exact real_zero_one_mem.1

/-- **Source:** Jech, Chapter 4, reciprocal sign branches, pp. 37–39.
**Statement:** At positive inputs the full reciprocal is the positive-cut construction.
**Proof:** Evaluate the first defining branch.
**Formalization:** An exact identity on the positive domain. -/
theorem realInv_of_pos {x : V} (hxp : RealLT realZero x) : realInv x = realPosInv x := by
  classical
  exact ite_eq_left hxp

/-- **Source:** Jech, Chapter 4, reciprocal sign branches, pp. 37–39.
**Statement:** At negative inputs the full reciprocal is the negative reciprocal of the negative input.
**Proof:** Asymmetry rules out the positive branch, and the negative branch applies.
**Formalization:** Uses the proved strict real order. -/
theorem realInv_of_neg {x : V} (hx : x ∈ˢ (realSet : V)) (hxn : RealLT x realZero) :
    realInv x = realNeg (realPosInv (realNeg x)) := by
  classical
  have hxp : ¬ RealLT realZero x :=
    fun h => real_complete.toIsLinearOrderOn.toIsStrictOrderOn.asymm hx real_zero_one_mem.1 hxn h
  unfold realInv
  rw [ite_eq_right hxp, ite_eq_left hxn]

/-- **Source:** Jech, Chapter 4, zero reciprocal convention, pp. 37–39.
**Statement:** The reciprocal of zero is zero.
**Proof:** Neither strict sign comparison can hold at zero.
**Formalization:** States the total-operation convention separately from nonzero cancellation. -/
theorem realInv_zero : realInv (realZero : V) = realZero := by
  classical
  have h : ¬ RealLT (realZero : V) realZero := real_complete.irrefl real_zero_one_mem.1
  unfold realInv
  rw [ite_eq_right h, ite_eq_right h]

/-- **Source:** Jech, Chapter 4, inverse equation in the real field, pp. 37–39.
**Statement:** Every nonzero real multiplied by its constructed reciprocal equals one.
**Proof:** Use positive cancellation, or negate the positive inverse equation for the negative input.
**Formalization:** The hypothesis excludes precisely the total-operation zero case. -/
theorem realMul_inv_cancel {x : V} (hx : x ∈ˢ (realSet : V)) (hxn : x ≠ realZero) :
    realMul x (realInv x) = realOne := by
  rcases real_complete.trichotomy real_zero_one_mem.1 hx with hp | he | hn
  · rw [realInv_of_pos hp, realMul_of_nonneg hp.1 (realPosInv_pos hx hp).1]
    exact realPosMul_inv_cancel hx hp
  · exact False.elim (hxn he.symm)
  · have hnx := realNeg_mem_realSet hx
    have hnp := realNeg_pos_of_neg hx hn
    have hni := realPosInv_mem_realSet hnx hnp
    have hprod : realMul (realNeg x) (realPosInv (realNeg x)) = realOne := by
      rw [realMul_of_nonneg hnp.1 (realPosInv_pos hnx hnp).1]
      exact realPosMul_inv_cancel hnx hnp
    have hneg := congrArg (realNeg (V := V)) hprod
    rw [← realMul_neg_left hnx hni, realNeg_neg hx] at hneg
    rw [realInv_of_neg hx hn, realMul_neg_right hx hni, hneg, realNeg_neg real_zero_one_mem.2]

/-- **Source:** Jech, Chapter 4, uniqueness of a multiplicative inverse,
pp. 37–39. **Statement:** Two real right inverses of the same real are equal.
**Proof:** Insert one inverse equation into the other and reassociate the product.
**Formalization:** Uses only proved multiplication identities, without assuming cancellation. -/
theorem real_inverse_unique {x y z : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hz : z ∈ˢ (realSet : V))
    (hxy : realMul x y = realOne) (hxz : realMul x z = realOne) : y = z := by
  calc
    y = realMul y realOne := (realMul_one hy).symm
    _ = realMul y (realMul x z) := by rw [hxz]
    _ = realMul (realMul y x) z := (realMul_assoc hy hx hz).symm
    _ = realMul realOne z := by rw [realMul_comm hy hx, hxy]
    _ = z := by rw [realMul_comm real_zero_one_mem.2 hz, realMul_one hz]

/-- **Source:** Jech, Chapter 4, rational reciprocal preservation, pp. 37–39.
**Statement:** The reciprocal of a principal rational real is the principal real of the rational reciprocal.
**Proof:** Zero follows from the conventions; otherwise uniqueness identifies the two inverse witnesses.
**Formalization:** Completes preservation of the rational field operations. -/
theorem realInv_realOfRat (p : Rat) : realInv (realOfRat p : V) = realOfRat p⁻¹ := by
  classical
  by_cases hp : p = 0
  · subst p
    rw [Rat.inv_zero]
    exact realInv_zero
  · have hpn : (realOfRat p : V) ≠ realZero := fun he => hp (realOfRat_injective he)
    apply real_inverse_unique (realOfRat_mem p) (realInv_mem_realSet (realOfRat_mem p)) (realOfRat_mem p⁻¹)
    · exact realMul_inv_cancel (realOfRat_mem p) hpn
    · rw [realMul_realOfRat, Rat.mul_inv_cancel p hp]
      rfl

/-- **Source:** Jech, Chapter 4, internal real reciprocal, pp. 37–39.
**Statement:** Reciprocal has an internal function graph on the real set.
**Proof:** Use the proved closure of the total reciprocal operation.
**Formalization:** The graph is constructed by Replacement over the real carrier. -/
theorem realInv_graph : IsFunctionFrom (graph (realSet : V) realInv) realSet realSet :=
  graph_isFunctionFrom (fun _ hx => realInv_mem_realSet hx)

/-- **Source:** Jech, Chapter 4, arithmetic-preserving rational-real inclusion,
pp. 37–39. **Statement:** The internal rational embedding preserves multiplication and reciprocal.
**Proof:** Decode the rational inputs and transfer the two principal-cut formulas.
**Formalization:** Expresses the laws for the canonical internal rational operations. -/
theorem rationalReal_mul_inv {p q : V} (hp : p ∈ˢ (rationalSet : V))
    (hq : q ∈ˢ (rationalSet : V)) :
    realMul (rationalReal p) (rationalReal q) = rationalReal (rationalMul p q) ∧
      realInv (rationalReal p) = rationalReal (rationalInv p) := by
  obtain ⟨a, rfl⟩ := mem_rationalSet.mp hp
  obtain ⟨b, rfl⟩ := mem_rationalSet.mp hq
  rw [rationalMul_code, rationalInv_code]
  exact ⟨realMul_realOfRat a b, realInv_realOfRat a⟩

/-- **Source:** Jech, Chapter 4, the ordered-field construction of the reals,
pp. 37–39. **Statement:** The rational Dedekind-cut carrier, with its explicitly constructed operations,
is an ordered field.
**Proof:** Assemble the previously proved closure, additive, multiplicative, inverse, and order laws.
**Formalization:** This is a theorem about the actual cut set, not an assumed real-field instance. -/
theorem real_orderedField :
    IsOrderedFieldOn (RealLT (V := V)) realSet realZero realOne realAdd realMul realNeg realInv := by
  exact {
    toIsLinearOrderOn := real_complete.toIsLinearOrderOn
    zero_mem := real_zero_one_mem.1
    one_mem := real_zero_one_mem.2
    add_closed := realAdd_mem_realSet
    mul_closed := realMul_mem_realSet
    neg_closed := realNeg_mem_realSet
    inv_closed := realInv_mem_realSet
    add_assoc := fun {_ _ _} _ _ _ => realAdd_assoc _ _ _
    add_comm := fun {_ _} _ _ => realAdd_comm _ _
    add_zero := realAdd_zero
    neg_add_cancel := realNeg_add_cancel
    mul_assoc := realMul_assoc
    mul_comm := realMul_comm
    mul_one := realMul_one
    mul_add := realMul_add
    inv_zero := realInv_zero
    mul_inv_cancel := realMul_inv_cancel
    zero_lt_one := realZero_lt_one
    add_lt_add_left := realAdd_lt_add_left
    mul_pos := realMul_pos }

/-- **Source:** Jech, Chapter 4, complete ordered-field description of the real line,
pp. 37–39. **Statement:** The constructed real carrier is both an ordered field and a complete order.
**Proof:** Combine the arithmetic construction with the earlier union-supremum theorem.
**Formalization:** Both structures use the identical carrier and strict comparison. -/
theorem real_completeOrderedField :
    IsOrderedFieldOn (RealLT (V := V)) realSet realZero realOne realAdd realMul realNeg realInv ∧
      IsCompleteOrderOn (RealLT (V := V)) realSet := ⟨real_orderedField, real_complete⟩


/-!
## Comparisons and small positive scales

The ordered-field package makes the usual comparison rules available
for the constructed reals. A difference is positive precisely when its
first entry exceeds its second. Multiplication by a positive real
preserves strict comparison, since it sends a positive difference to a
positive product.

These rules strengthen the earlier Archimedean bound. Positive multiples
of any fixed positive real eventually exceed a given real. In the other
direction, the reciprocals of positive natural numbers become smaller
than any prescribed positive real. A simple rational approximation also
gives a positive radius whose doubled value is still below a prescribed
positive bound; this is the form used when constructing metric balls.

<details class="proof" markdown="1">
<summary>From rational approximations to real scales</summary>

For an upper bound on positive multiples of $y$, first bound $x/y$ by
a natural number and then multiply the strict comparison by $y$.
For a small reciprocal, choose a positive rational member of the desired
real cut and apply the rational reciprocal estimate below that rational.
The embedding preserves reciprocals and strict order, so the same
inequality holds among the real cuts. For the doubled-radius estimate,
one third of a positive rational lower member is enough.

</details>
-/

/-- **Source:** Jech, Chapter 4, translation invariance of real comparison,
pp. 37–39. **Statement:** A common real summand can be removed from a strict comparison.
**Proof:** Translate by the negative summand, then use associativity and cancellation.
**Formalization:** Gives preservation and reflection of the actual cut order. -/
theorem realAdd_lt_iff {x y z : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hz : z ∈ˢ (realSet : V)) :
    RealLT (realAdd x z) (realAdd y z) ↔ RealLT x y := by
  constructor
  · intro h
    have h' := realAdd_lt_add_right (realAdd_mem_realSet hx hz) (realAdd_mem_realSet hy hz)
      (realNeg_mem_realSet hz) h
    rw [realAdd_assoc, realAdd_assoc, realAdd_neg_cancel hz, realAdd_zero hx, realAdd_zero hy] at h'
    exact h'
  · exact realAdd_lt_add_right hx hy hz

/-- **Source:** Jech, Chapter 4, positive differences, pp. 37–39.
**Statement:** A difference is positive exactly when the minuend exceeds the subtrahend.
**Proof:** Translate the comparison by the subtrahend or its negative and cancel.
**Formalization:** The strict counterpart of the proved nonnegative difference criterion. -/
theorem realSub_pos_iff {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) : RealLT realZero (realSub x y) ↔ RealLT y x := by
  constructor
  · intro h
    have hs : realSub x y ∈ˢ (realSet : V) := realAdd_mem_realSet hx (realNeg_mem_realSet hy)
    have h' := realAdd_lt_add_right real_zero_one_mem.1 hs hy h
    rw [realZero_add hy, realSub_add_cancel hx hy] at h'
    exact h'
  · intro h
    have h' := realAdd_lt_add_right hy hx (realNeg_mem_realSet hy) h
    rw [realAdd_neg_cancel hy] at h'
    exact h'

/-- **Source:** Jech, Chapter 4, multiplication and real order, pp. 37–39.
**Statement:** Multiplication on the left by a positive real preserves strict comparison.
**Proof:** Multiply the positive difference and distribute, then use the positive difference criterion.
**Formalization:** Derived from the proved ordered-field laws on cuts. -/
theorem realMul_lt_mul_left {x y z : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hz : z ∈ˢ (realSet : V))
    (hxp : RealLT realZero x) (hyz : RealLT y z) : RealLT (realMul x y) (realMul x z) := by
  have hd : realSub z y ∈ˢ (realSet : V) := realAdd_mem_realSet hz (realNeg_mem_realSet hy)
  have hdp := (realSub_pos_iff hz hy).mpr hyz
  have h := realMul_pos hx hd hxp hdp
  change RealLT realZero (realMul x (realAdd z (realNeg y))) at h
  rw [realMul_add hx hz (realNeg_mem_realSet hy), realMul_neg_right hx hy] at h
  exact (realSub_pos_iff (realMul_mem_realSet hx hz) (realMul_mem_realSet hx hy)).mp h

/-- **Source:** Jech, Chapter 4, multiplication and real order, pp. 37–39.
**Statement:** Multiplication on the right by a positive real preserves strict comparison.
**Proof:** Commute both products and apply left multiplication preservation.
**Formalization:** A symmetric typed comparison rule. -/
theorem realMul_lt_mul_right {x y z : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hz : z ∈ˢ (realSet : V))
    (hzp : RealLT realZero z) (hxy : RealLT x y) : RealLT (realMul x z) (realMul y z) := by
  rw [realMul_comm hx hz, realMul_comm hy hz]
  exact realMul_lt_mul_left hz hx hy hzp hxy

/-- **Source:** Jech, Chapter 4, positive reciprocals, pp. 37–39.
**Statement:** The full reciprocal of a positive real is positive.
**Proof:** Use the positive branch and the positive reciprocal-cut theorem.
**Formalization:** The sign refers to the same total reciprocal used by the field package. -/
theorem realInv_pos {x : V} (hx : x ∈ˢ (realSet : V)) (hxp : RealLT realZero x) :
    RealLT realZero (realInv x) := by
  rw [realInv_of_pos hxp]
  exact realPosInv_pos hx hxp

/-- **Source:** Jech, Chapter 4, division of real numbers, pp. 37–39.
**Definition:** Division is multiplication by the total reciprocal.
**Rationale:** Nonzero cancellation gives the expected quotient law.
**Formalization:** A derived operation on the constructed real carrier. -/
noncomputable def realDiv (x y : V) : V := realMul x (realInv y)

/-- **Source:** Jech, Chapter 4, division closure, pp. 37–39.
**Statement:** A quotient of two reals is a real under the total zero convention.
**Proof:** Combine reciprocal and multiplication closure.
**Formalization:** Nonzero hypotheses are reserved for cancellation equations. -/
theorem realDiv_mem_realSet {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) : realDiv x y ∈ˢ (realSet : V) :=
  realMul_mem_realSet hx (realInv_mem_realSet hy)

/-- **Source:** Jech, Chapter 4, quotient cancellation, pp. 37–39.
**Statement:** Multiplying a quotient by its nonzero denominator recovers the numerator.
**Proof:** Reassociate, commute the reciprocal pair, and cancel it to one.
**Formalization:** The nonzero premise is explicit. -/
theorem realDiv_mul_cancel {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hyn : y ≠ realZero) : realMul (realDiv x y) y = x := by
  unfold realDiv
  rw [realMul_assoc hx (realInv_mem_realSet hy) hy,
    realMul_comm (realInv_mem_realSet hy) hy, realMul_inv_cancel hy hyn, realMul_one hx]

/-- **Source:** Jech, Chapter 4, natural real bounds, pp. 37–39.
**Statement:** Every member of internal omega has a real representative.
**Proof:** Decode the finite ordinal and use its principal rational real.
**Formalization:** The domain is canonical internal omega. -/
theorem realNat_mem {n : V} (hn : n ∈ˢ (omega : V)) : realNat n ∈ˢ (realSet : V) := by
  obtain ⟨N, rfl⟩ := mem_omega_iff.mp hn
  rw [realNat_vnat]
  exact realOfRat_mem _

/-- **Source:** Jech, Chapter 4, Archimedean real arithmetic, pp. 37–39.
**Statement:** Positive natural multiples of any fixed positive real exceed every given real.
**Proof:** Bound the quotient by a natural and multiply the comparison by the positive denominator.
**Formalization:** The multiplier is an element of the canonical internal omega. -/
theorem real_archimedean_multiples {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hyp : RealLT realZero y) :
    ∃ n, n ∈ˢ (omega : V) ∧ RealLT x (realMul (realNat n) y) := by
  obtain ⟨n, hn, hbound⟩ := real_archimedean (realDiv_mem_realSet hx hy)
  have h := realMul_lt_mul_right (realDiv_mem_realSet hx hy) (realNat_mem hn) hy hyp hbound
  rw [realDiv_mul_cancel hx hy (fun he => hyp.2 he.symm)] at h
  exact ⟨n, hn, h⟩

/-- **Source:** Jech, Chapter 4, small reciprocal real scales, pp. 37–39.
**Statement:** Below every positive real is the positive reciprocal of some positive embedded natural.
**Proof:** Choose a positive rational lower member, use the rational estimate,
and preserve its reciprocal and comparisons under the real embedding.
**Formalization:** Supplies actual internal natural and real witnesses without countable choice. -/
theorem real_small_reciprocal {x : V} (hx : x ∈ˢ (realSet : V)) (hxp : RealLT realZero x) :
    ∃ n, n ∈ˢ (omega : V) ∧ RealLT realZero (realNat n) ∧
      RealLT realZero (realInv (realNat n)) ∧ RealLT (realInv (realNat n)) x := by
  obtain ⟨e, he, hex⟩ := real_positive_member hx hxp
  obtain ⟨n, hn, hnp, hip, hie⟩ := rational_small_reciprocal
    (rationalCode_mem e (V := V)) ((rationalCode_lt_iff 0 e).mpr he)
  obtain ⟨N, rfl⟩ := mem_omega_iff.mp hn
  rw [rationalNat_vnat] at hnp hip hie
  rw [rationalInv_code] at hip hie
  have hnRat := (rationalCode_lt_iff 0 (N : Rat)).mp hnp
  have hiRat := (rationalCode_lt_iff 0 (N : Rat)⁻¹).mp hip
  have heRat := (rationalCode_lt_iff (N : Rat)⁻¹ e).mp hie
  refine ⟨vnat N, vnat_mem_omega N, ?_⟩
  rw [realNat_vnat, realInv_realOfRat]
  refine ⟨(realOfRat_lt_iff 0 (N : Rat)).mpr hnRat,
    (realOfRat_lt_iff 0 (N : Rat)⁻¹).mpr hiRat, ?_⟩
  have hei : RealLT (realOfRat e) x := (rationalReal_lt_real_iff (rationalCode_mem e) hx).mpr hex
  exact real_complete.trans (realOfRat_mem _) (realOfRat_mem e) hx
    ((realOfRat_lt_iff (N : Rat)⁻¹ e).mpr heRat) hei

/-- **Source:** Jech, Chapter 4, small positive radii used in metric arguments,
pp. 40–44. **Statement:** Every positive real bound exceeds the sum of two copies of a positive real radius.
**Proof:** Choose a positive rational lower member and use one third of that rational.
**Formalization:** An explicit rational witness suffices, without invoking a choice of arbitrary real roots. -/
theorem real_positive_small_sum {x : V} (hx : x ∈ˢ (realSet : V)) (hxp : RealLT realZero x) :
    ∃ r, r ∈ˢ (realSet : V) ∧ RealLT realZero r ∧ RealLT (realAdd r r) x := by
  obtain ⟨a, ha, hax⟩ := real_positive_member hx hxp
  refine ⟨realOfRat (a / 3), realOfRat_mem _, (realOfRat_lt_iff 0 (a / 3)).mpr (by grind), ?_⟩
  rw [realAdd_realOfRat]
  have har : RealLT (realOfRat a) x := (rationalReal_lt_real_iff (rationalCode_mem a) hx).mpr hax
  exact real_complete.trans (realOfRat_mem _) (realOfRat_mem a) hx
    ((realOfRat_lt_iff (a / 3 + a / 3) a).mpr (by grind)) har

end Jech.Chapter04
