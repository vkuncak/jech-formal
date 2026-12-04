import Jech.Chapter04.RealOrdinalPositiveProducts
import Jech.Chapter04.RealOrdinalAdditiveLaws

/-!
# Signed multiplication of ordinal rational cuts

Scale the first factor with its sign, then extend over the sign of the
second. The nonnegative laws give distributivity by comparing and
subtracting nonnegative inputs. The two negation laws reduce all signs
in the associative equation to nonnegative cuts.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, subtraction in the real field, pp. 37–39.
**Definition:** Subtract an ordinal rational cut by adding its opposite.
**Rationale:** The difference is used to extend distributivity to all signs.
**Formalization:** Both operations are cut operations on the ordinal rational carrier. -/
noncomputable def realOrdinalSub (x y : V) : V := realOrdinalAdd x (realOrdinalNeg y)

/-- **Source:** Jech, Chapter 4, signs of real numbers, pp. 37–39.
**Statement:** A real's negative is nonnegative exactly when the real is nonpositive.
**Proof:** Apply order reversal and double negation.
**Formalization:** Non-strict signs are inclusion relations between actual cuts. -/
theorem realOrdinalNeg_nonneg_iff {x : V} (hx : x ∈ˢ (realOrdinalSet : V)) :
    (realOrdinalZero : V) ⊆ˢ realOrdinalNeg x ↔ x ⊆ˢ realOrdinalZero := by
  constructor
  · intro h
    have hn := realOrdinalNeg_mono h
    rw [realOrdinalNeg_zero, realOrdinalNeg_neg hx] at hn
    exact hn
  · intro h
    have hn := realOrdinalNeg_mono h
    rw [realOrdinalNeg_zero] at hn
    exact hn

/-- **Source:** Jech, Chapter 4, positive and negative signs, pp. 37–39.
**Statement:** Every real is a nonnegative real or the negative of a nonnegative real.
**Proof:** Compare its cut with zero and use order reversal.
**Formalization:** The witness remains a member of the same real carrier. -/
theorem realOrdinal_signed_nonnegative {x : V} (hx : x ∈ˢ (realOrdinalSet : V)) :
    ∃ a, a ∈ˢ (realOrdinalSet : V) ∧ (realOrdinalZero : V) ⊆ˢ a ∧ (x = a ∨ x = realOrdinalNeg a) := by
  rcases (mem_dedekindCuts.mp hx).subset_total rationalOrdinalLT_linearOrder
      (mem_dedekindCuts.mp (realOrdinalZero_mem (V := V))) with hx0 | h0x
  · exact ⟨realOrdinalNeg x, realOrdinalNeg_mem hx, (realOrdinalNeg_nonneg_iff hx).mpr hx0,
      Or.inr (realOrdinalNeg_neg hx).symm⟩
  · exact ⟨x, hx, h0x, Or.inl rfl⟩

/-- **Source:** Jech, Chapter 4, subtraction and real comparison, pp. 37–39.
**Statement:** A difference is nonnegative exactly when its minuend is at least its subtrahend.
**Proof:** Translate the inclusion by the negative subtrahend and use the inverse law.
**Formalization:** The derived subtraction is the actual cut sum with a negative. -/
theorem realOrdinalSub_nonneg_iff {x y : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hy : y ∈ˢ (realOrdinalSet : V)) : (realOrdinalZero : V) ⊆ˢ realOrdinalSub x y ↔ y ⊆ˢ x := by
  have h := realOrdinalAdd_subset_iff hy hx (realOrdinalNeg_mem hy)
  rw [realOrdinalAdd_neg_cancel hy] at h
  exact h

/-- **Source:** Jech, Chapter 4, subtraction cancellation, pp. 37–39.
**Statement:** Adding back a subtracted real recovers the minuend.
**Proof:** Reassociate and cancel the negative with the original subtrahend.
**Formalization:** A consequence of the constructed additive-group laws. -/
theorem realOrdinalSub_add_cancel {x y : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hy : y ∈ˢ (realOrdinalSet : V)) : realOrdinalAdd (realOrdinalSub x y) y = x := by
  unfold realOrdinalSub
  rw [realOrdinalAdd_assoc, realOrdinalNeg_add_cancel hy, realOrdinalAdd_zero hx]

/-- **Source:** Jech, Chapter 4, negative differences, pp. 37–39.
**Statement:** Negating a difference reverses its two entries.
**Proof:** Distribute negation, cancel double negation, and commute the sum.
**Formalization:** This is an identity of the concrete cut operations. -/
theorem realOrdinalNeg_sub {x y : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hy : y ∈ˢ (realOrdinalSet : V)) : realOrdinalNeg (realOrdinalSub x y) = realOrdinalSub y x := by
  unfold realOrdinalSub
  rw [realOrdinalNeg_add hx (realOrdinalNeg_mem hy), realOrdinalNeg_neg hy, realOrdinalAdd_comm]

/-- **Source:** Jech, Chapter 4, signed-product closure, pp. 37–39.
**Statement:** Signed scaling sends real inputs to a real output.
**Proof:** Both sign branches use closed cut operations.
**Formalization:** No nonnegative premise is needed merely for closure. -/
theorem realOrdinalScale_mem_realOrdinalSet {x y : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hy : y ∈ˢ (realOrdinalSet : V)) : realOrdinalScale x y ∈ˢ (realOrdinalSet : V) := by
  classical
  unfold realOrdinalScale
  split
  · exact realOrdinalPosMul_mem_native hx hy
  · exact realOrdinalNeg_mem (realOrdinalPosMul_mem_native (realOrdinalNeg_mem hx) hy)

/-- **Source:** Jech, Chapter 4, nonnegative branch of signed multiplication,
pp. 37–39. **Statement:** Signed scaling agrees with the positive product on a nonnegative first input.
**Proof:** Evaluate the defining inclusion test.
**Formalization:** The exact branch formula for the constructed operation. -/
theorem realOrdinalScale_of_nonneg {x y : V} (hxp : (realOrdinalZero : V) ⊆ˢ x) :
    realOrdinalScale x y = realOrdinalPosMul x y := by
  classical
  exact ite_eq_left hxp

/-- **Source:** Jech, Chapter 4, sign rule at a nonnegative input, pp. 37–39.
**Statement:** Scaling the negative of a nonnegative real negates its positive product.
**Proof:** If both signs are nonnegative the input is zero; otherwise evaluate the negative branch.
**Formalization:** The zero boundary is proved explicitly. -/
theorem realOrdinalScale_neg_of_nonneg {x y : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (_hy : y ∈ˢ (realOrdinalSet : V)) (hxp : (realOrdinalZero : V) ⊆ˢ x) :
    realOrdinalScale (realOrdinalNeg x) y = realOrdinalNeg (realOrdinalPosMul x y) := by
  classical
  by_cases hnp : (realOrdinalZero : V) ⊆ˢ realOrdinalNeg x
  · have hx0 : x = realOrdinalZero := ext (fun q =>
      ⟨((realOrdinalNeg_nonneg_iff hx).mp hnp) q, hxp q⟩)
    rw [hx0, realOrdinalNeg_zero, realOrdinalScale_of_nonneg (Subset.refl _), realOrdinalZero_posMul y,
      realOrdinalNeg_zero]
  · unfold realOrdinalScale
    rw [ite_eq_right hnp, realOrdinalNeg_neg hx]

/-- **Source:** Jech, Chapter 4, signed zero product, pp. 37–39.
**Statement:** Signed scaling by zero is zero.
**Proof:** Either sign branch reduces to a positive zero product and negation fixes zero.
**Formalization:** Includes arbitrary real first inputs. -/
theorem realOrdinalScale_zero {x : V} (_hx : x ∈ˢ (realOrdinalSet : V)) : realOrdinalScale x realOrdinalZero = realOrdinalZero := by
  classical
  unfold realOrdinalScale
  split
  · exact realOrdinalPosMul_zero x
  · rw [realOrdinalPosMul_zero (realOrdinalNeg x), realOrdinalNeg_zero]

/-- **Source:** Jech, Chapter 4, left distributivity for nonnegative products,
pp. 37–39. **Statement:** A nonnegative sum in the first factor distributes as well.
**Proof:** Commute products and use the proved right-sum formula.
**Formalization:** A symmetric form used by the signed-extension argument. -/
theorem realOrdinalPosMul_add_left {a b c : V} (ha : a ∈ˢ (realOrdinalSet : V))
    (hb : b ∈ˢ (realOrdinalSet : V)) (hc : c ∈ˢ (realOrdinalSet : V))
    (hap : (realOrdinalZero : V) ⊆ˢ a) (hbp : (realOrdinalZero : V) ⊆ˢ b) (hcp : (realOrdinalZero : V) ⊆ˢ c) :
    realOrdinalPosMul (realOrdinalAdd a b) c = realOrdinalAdd (realOrdinalPosMul a c) (realOrdinalPosMul b c) := by
  rw [realOrdinalPosMul_comm (realOrdinalAdd a b) c, realOrdinalPosMul_add hc ha hb hcp hap hbp,
    realOrdinalPosMul_comm c a, realOrdinalPosMul_comm c b]

private theorem scale_sub_nonneg_difference {a b c : V} (ha : a ∈ˢ (realOrdinalSet : V))
    (hb : b ∈ˢ (realOrdinalSet : V)) (hc : c ∈ˢ (realOrdinalSet : V))
    (_hap : (realOrdinalZero : V) ⊆ˢ a) (hbp : (realOrdinalZero : V) ⊆ˢ b) (hcp : (realOrdinalZero : V) ⊆ˢ c)
    (hba : b ⊆ˢ a) :
    realOrdinalPosMul (realOrdinalSub a b) c = realOrdinalSub (realOrdinalPosMul a c) (realOrdinalPosMul b c) := by
  have hs : realOrdinalSub a b ∈ˢ (realOrdinalSet : V) := realOrdinalAdd_mem ha (realOrdinalNeg_mem hb)
  have hsp := (realOrdinalSub_nonneg_iff ha hb).mpr hba
  have he := realOrdinalPosMul_add_left hs hb hc hsp hbp hcp
  rw [realOrdinalSub_add_cancel ha hb] at he
  apply realOrdinalAdd_right_cancel (realOrdinalPosMul_mem_native hs hc)
    (realOrdinalAdd_mem (realOrdinalPosMul_mem_native ha hc)
      (realOrdinalNeg_mem (realOrdinalPosMul_mem_native hb hc)))
    (realOrdinalPosMul_mem_native hb hc)
  change realOrdinalAdd (realOrdinalPosMul (realOrdinalSub a b) c) (realOrdinalPosMul b c) =
    realOrdinalAdd (realOrdinalSub (realOrdinalPosMul a c) (realOrdinalPosMul b c)) (realOrdinalPosMul b c)
  rw [realOrdinalSub_add_cancel (realOrdinalPosMul_mem_native ha hc) (realOrdinalPosMul_mem_native hb hc)]
  exact he.symm

/-- **Source:** Jech, Chapter 4, signed scaling of differences, pp. 37–39.
**Statement:** Scaling a difference of nonnegative reals gives the difference of their positive products.
**Proof:** Compare the two inputs; distribute a nonnegative difference plus its subtrahend,
cancel, and negate in the reverse case.
**Formalization:** This is the substantive compatibility needed for signed distributivity. -/
theorem realOrdinalScale_sub {a b c : V} (ha : a ∈ˢ (realOrdinalSet : V))
    (hb : b ∈ˢ (realOrdinalSet : V)) (hc : c ∈ˢ (realOrdinalSet : V))
    (hap : (realOrdinalZero : V) ⊆ˢ a) (hbp : (realOrdinalZero : V) ⊆ˢ b) (hcp : (realOrdinalZero : V) ⊆ˢ c) :
    realOrdinalScale (realOrdinalSub a b) c = realOrdinalSub (realOrdinalPosMul a c) (realOrdinalPosMul b c) := by
  rcases (mem_dedekindCuts.mp hb).subset_total rationalOrdinalLT_linearOrder (mem_dedekindCuts.mp ha) with hba | hab
  · rw [realOrdinalScale_of_nonneg ((realOrdinalSub_nonneg_iff ha hb).mpr hba)]
    exact scale_sub_nonneg_difference ha hb hc hap hbp hcp hba
  · have hs : realOrdinalSub b a ∈ˢ (realOrdinalSet : V) := realOrdinalAdd_mem hb (realOrdinalNeg_mem ha)
    have hsp := (realOrdinalSub_nonneg_iff hb ha).mpr hab
    have he := scale_sub_nonneg_difference hb ha hc hbp hap hcp hab
    rw [← realOrdinalNeg_sub hb ha, realOrdinalScale_neg_of_nonneg hs hc hsp, he,
      realOrdinalNeg_sub (realOrdinalPosMul_mem_native hb hc) (realOrdinalPosMul_mem_native ha hc)]

/-- **Source:** Jech, Chapter 4, additivity of signed scaling, pp. 37–39.
**Statement:** For a nonnegative second factor, signed scaling preserves addition of arbitrary reals.
**Proof:** Represent each input by a sign and a nonnegative cut; use nonnegative distributivity,
the difference formula, and negation of sums in the four sign cases.
**Formalization:** Proves signed distributivity without assuming a real ring. -/
theorem realOrdinalScale_add {x y z : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hy : y ∈ˢ (realOrdinalSet : V)) (hz : z ∈ˢ (realOrdinalSet : V)) (hzp : (realOrdinalZero : V) ⊆ˢ z) :
    realOrdinalScale (realOrdinalAdd x y) z = realOrdinalAdd (realOrdinalScale x z) (realOrdinalScale y z) := by
  obtain ⟨a, ha, hap, hxa | hxa⟩ := realOrdinal_signed_nonnegative hx <;>
    obtain ⟨b, hb, hbp, hyb | hyb⟩ := realOrdinal_signed_nonnegative hy
  · rw [hxa, hyb, realOrdinalScale_of_nonneg (realOrdinalAdd_nonneg ha hb hap hbp),
      realOrdinalScale_of_nonneg hap, realOrdinalScale_of_nonneg hbp]
    exact realOrdinalPosMul_add_left ha hb hz hap hbp hzp
  · rw [hxa, hyb, realOrdinalScale_of_nonneg hap, realOrdinalScale_neg_of_nonneg hb hz hbp]
    exact realOrdinalScale_sub ha hb hz hap hbp hzp
  · rw [hxa, hyb, realOrdinalAdd_comm (realOrdinalNeg a) b,
      realOrdinalScale_neg_of_nonneg ha hz hap, realOrdinalScale_of_nonneg hbp,
      realOrdinalAdd_comm (realOrdinalNeg (realOrdinalPosMul a z)) (realOrdinalPosMul b z)]
    exact realOrdinalScale_sub hb ha hz hbp hap hzp
  · rw [hxa, hyb, ← realOrdinalNeg_add ha hb,
      realOrdinalScale_neg_of_nonneg (realOrdinalAdd_mem ha hb) hz (realOrdinalAdd_nonneg ha hb hap hbp),
      realOrdinalScale_neg_of_nonneg ha hz hap, realOrdinalScale_neg_of_nonneg hb hz hbp,
      realOrdinalPosMul_add_left ha hb hz hap hbp hzp,
      realOrdinalNeg_add (realOrdinalPosMul_mem_native ha hz) (realOrdinalPosMul_mem_native hb hz)]

/-- **Source:** Jech, Chapter 4, closure of real multiplication, pp. 37–39.
**Statement:** The full signed product of real cuts is a real cut.
**Proof:** Both sign branches use signed scaling and negation, already proved closed.
**Formalization:** Establishes an actual binary operation on the real carrier. -/
theorem realOrdinalMul_mem_realOrdinalSet {x y : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hy : y ∈ˢ (realOrdinalSet : V)) : realOrdinalMul x y ∈ˢ (realOrdinalSet : V) := by
  classical
  unfold realOrdinalMul
  split
  · exact realOrdinalScale_mem_realOrdinalSet hx hy
  · exact realOrdinalNeg_mem (realOrdinalScale_mem_realOrdinalSet hx (realOrdinalNeg_mem hy))

/-- **Source:** Jech, Chapter 4, sign branches of real multiplication, pp. 37–39.
**Statement:** A nonnegative second factor selects signed scaling directly.
**Proof:** Evaluate the defining sign test.
**Formalization:** An exact equality between the constructed operations. -/
theorem realOrdinalMul_of_nonneg_right {x y : V} (hyp : (realOrdinalZero : V) ⊆ˢ y) :
    realOrdinalMul x y = realOrdinalScale x y := by
  classical
  exact ite_eq_left hyp

/-- **Source:** Jech, Chapter 4, zero law for real multiplication, pp. 37–39.
**Statement:** Every real multiplied by zero is zero.
**Proof:** Select the nonnegative second-factor branch and use the signed scaling zero law.
**Formalization:** The right absorbing law for the full multiplication. -/
theorem realOrdinalMul_zero {x : V} (hx : x ∈ˢ (realOrdinalSet : V)) : realOrdinalMul x realOrdinalZero = realOrdinalZero := by
  rw [realOrdinalMul_of_nonneg_right (Subset.refl _), realOrdinalScale_zero hx]

/-- **Source:** Jech, Chapter 4, negative-factor rule, pp. 37–39.
**Statement:** Negating a nonnegative second factor negates the corresponding scaling.
**Proof:** The only overlap of nonnegative signs is zero; otherwise use the negative branch.
**Formalization:** Treats the zero boundary explicitly rather than using a strict-sign shortcut. -/
theorem realOrdinalMul_neg_of_nonneg {x y : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hy : y ∈ˢ (realOrdinalSet : V)) (hyp : (realOrdinalZero : V) ⊆ˢ y) :
    realOrdinalMul x (realOrdinalNeg y) = realOrdinalNeg (realOrdinalScale x y) := by
  classical
  by_cases hnp : (realOrdinalZero : V) ⊆ˢ realOrdinalNeg y
  · have hy0 : y = realOrdinalZero := ext (fun q =>
      ⟨((realOrdinalNeg_nonneg_iff hy).mp hnp) q, hyp q⟩)
    rw [hy0, realOrdinalNeg_zero, realOrdinalMul_zero hx, realOrdinalScale_zero hx, realOrdinalNeg_zero]
  · unfold realOrdinalMul
    rw [ite_eq_right hnp, realOrdinalNeg_neg hy]

/-- **Source:** Jech, Chapter 4, commutativity of real multiplication, pp. 37–39.
**Statement:** Full signed multiplication is commutative.
**Proof:** Write both inputs as signed nonnegative reals and apply the four sign rules
and commutativity of the positive product.
**Formalization:** Covers all real inputs of the concrete construction. -/
theorem realOrdinalMul_comm {x y : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hy : y ∈ˢ (realOrdinalSet : V)) : realOrdinalMul x y = realOrdinalMul y x := by
  obtain ⟨a, ha, hap, hxa | hxa⟩ := realOrdinal_signed_nonnegative hx <;>
    obtain ⟨b, hb, hbp, hyb | hyb⟩ := realOrdinal_signed_nonnegative hy
  · rw [hxa, hyb, realOrdinalMul_of_nonneg hap hbp, realOrdinalMul_of_nonneg hbp hap, realOrdinalPosMul_comm]
  · rw [hxa, hyb, realOrdinalMul_neg_of_nonneg ha hb hbp, realOrdinalScale_of_nonneg hap,
      realOrdinalMul_of_nonneg_right hap, realOrdinalScale_neg_of_nonneg hb ha hbp, realOrdinalPosMul_comm]
  · rw [hxa, hyb, realOrdinalMul_of_nonneg_right hbp, realOrdinalScale_neg_of_nonneg ha hb hap,
      realOrdinalMul_neg_of_nonneg hb ha hap, realOrdinalScale_of_nonneg hbp, realOrdinalPosMul_comm]
  · rw [hxa, hyb, realOrdinalMul_neg_of_nonneg (realOrdinalNeg_mem ha) hb hbp,
      realOrdinalScale_neg_of_nonneg ha hb hap,
      realOrdinalMul_neg_of_nonneg (realOrdinalNeg_mem hb) ha hap,
      realOrdinalScale_neg_of_nonneg hb ha hbp, realOrdinalPosMul_comm]

/-- **Source:** Jech, Chapter 4, distributivity of real multiplication, pp. 37–39.
**Statement:** A sum in the first factor distributes for arbitrary real inputs.
**Proof:** If the second factor is nonnegative use signed scaling additivity;
otherwise use that additivity for its negative and distribute negation.
**Formalization:** The full distributive law follows from the proved cut formulas. -/
theorem realOrdinalMul_add_left {x y z : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hy : y ∈ˢ (realOrdinalSet : V)) (hz : z ∈ˢ (realOrdinalSet : V)) :
    realOrdinalMul (realOrdinalAdd x y) z = realOrdinalAdd (realOrdinalMul x z) (realOrdinalMul y z) := by
  classical
  by_cases hzp : (realOrdinalZero : V) ⊆ˢ z
  · rw [realOrdinalMul_of_nonneg_right hzp, realOrdinalMul_of_nonneg_right hzp, realOrdinalMul_of_nonneg_right hzp]
    exact realOrdinalScale_add hx hy hz hzp
  · have hz0 : z ⊆ˢ (realOrdinalZero : V) := by
      rcases (mem_dedekindCuts.mp hz).subset_total rationalOrdinalLT_linearOrder
          (mem_dedekindCuts.mp (realOrdinalZero_mem (V := V))) with h | h
      · exact h
      · exact False.elim (hzp h)
    have hnzp := (realOrdinalNeg_nonneg_iff hz).mpr hz0
    simp only [realOrdinalMul, ite_eq_right hzp]
    rw [realOrdinalScale_add hx hy (realOrdinalNeg_mem hz) hnzp,
      realOrdinalNeg_add (realOrdinalScale_mem_realOrdinalSet hx (realOrdinalNeg_mem hz))
        (realOrdinalScale_mem_realOrdinalSet hy (realOrdinalNeg_mem hz))]

/-- **Source:** Jech, Chapter 4, right distributivity of real multiplication,
pp. 37–39. **Statement:** Multiplication distributes across a sum in the second factor.
**Proof:** Commute products and apply first-factor distributivity.
**Formalization:** Matches the distributive field axiom used by the rational field package. -/
theorem realOrdinalMul_add {x y z : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hy : y ∈ˢ (realOrdinalSet : V)) (hz : z ∈ˢ (realOrdinalSet : V)) :
    realOrdinalMul x (realOrdinalAdd y z) = realOrdinalAdd (realOrdinalMul x y) (realOrdinalMul x z) := by
  rw [realOrdinalMul_comm hx (realOrdinalAdd_mem hy hz), realOrdinalMul_add_left hy hz hx,
    realOrdinalMul_comm hy hx, realOrdinalMul_comm hz hx]

/-- **Source:** Jech, Chapter 4, multiplication and negatives, pp. 37–39.
**Statement:** Negating the second factor negates the full product.
**Proof:** Represent the second input by a nonnegative magnitude and use double negation.
**Formalization:** A general sign identity for later ring-law proofs. -/
theorem realOrdinalMul_neg_right {x y : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hy : y ∈ˢ (realOrdinalSet : V)) : realOrdinalMul x (realOrdinalNeg y) = realOrdinalNeg (realOrdinalMul x y) := by
  obtain ⟨a, ha, hap, hya | hya⟩ := realOrdinal_signed_nonnegative hy
  · rw [hya, realOrdinalMul_neg_of_nonneg hx ha hap, realOrdinalMul_of_nonneg_right hap]
  · rw [hya, realOrdinalNeg_neg ha, realOrdinalMul_neg_of_nonneg hx ha hap,
      realOrdinalNeg_neg (realOrdinalScale_mem_realOrdinalSet hx ha), realOrdinalMul_of_nonneg_right hap]

/-- **Source:** Jech, Chapter 4, multiplication and negatives, pp. 37–39.
**Statement:** Negating the first factor negates the full product.
**Proof:** Commute and use the second-factor sign identity.
**Formalization:** The symmetric general sign law. -/
theorem realOrdinalMul_neg_left {x y : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hy : y ∈ˢ (realOrdinalSet : V)) : realOrdinalMul (realOrdinalNeg x) y = realOrdinalNeg (realOrdinalMul x y) := by
  rw [realOrdinalMul_comm (realOrdinalNeg_mem hx) hy, realOrdinalMul_neg_right hy hx, realOrdinalMul_comm hy hx]

/-- **Source:** Jech, Chapter 4, zero multiplication, pp. 37–39.
**Statement:** Zero multiplied by any real is zero.
**Proof:** Commute and apply the right zero law.
**Formalization:** The left absorbing law for full multiplication. -/
theorem realOrdinalZero_mul {x : V} (hx : x ∈ˢ (realOrdinalSet : V)) : realOrdinalMul realOrdinalZero x = realOrdinalZero := by
  rw [realOrdinalMul_comm realOrdinalZero_mem hx, realOrdinalMul_zero hx]

/-- **Source:** Jech, Chapter 4, multiplicative identity in the real construction,
pp. 37–39. **Statement:** Full multiplication by real one fixes every real.
**Proof:** Write the input as a signed nonnegative cut and use the nonnegative identity law.
**Formalization:** The identity is the principal rational cut already named real one. -/
theorem realOrdinalMul_one {x : V} (hx : x ∈ˢ (realOrdinalSet : V)) : realOrdinalMul x realOrdinalOne = x := by
  rw [realOrdinalMul_of_nonneg_right realOrdinalZero_lt_one.1]
  obtain ⟨a, ha, hap, hxa | hxa⟩ := realOrdinal_signed_nonnegative hx
  · rw [hxa, realOrdinalScale_of_nonneg hap, realOrdinalPosMul_one ha hap]
  · rw [hxa, realOrdinalScale_neg_of_nonneg ha realOrdinalOne_mem hap, realOrdinalPosMul_one ha hap]

private theorem mul_assoc_neg_first {x y z : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hy : y ∈ˢ (realOrdinalSet : V)) (hz : z ∈ˢ (realOrdinalSet : V))
    (he : realOrdinalMul (realOrdinalMul x y) z = realOrdinalMul x (realOrdinalMul y z)) :
    realOrdinalMul (realOrdinalMul (realOrdinalNeg x) y) z = realOrdinalMul (realOrdinalNeg x) (realOrdinalMul y z) := by
  rw [realOrdinalMul_neg_left hx hy, realOrdinalMul_neg_left (realOrdinalMul_mem_realOrdinalSet hx hy) hz,
    realOrdinalMul_neg_left hx (realOrdinalMul_mem_realOrdinalSet hy hz), he]

private theorem mul_assoc_neg_second {x y z : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hy : y ∈ˢ (realOrdinalSet : V)) (hz : z ∈ˢ (realOrdinalSet : V))
    (he : realOrdinalMul (realOrdinalMul x y) z = realOrdinalMul x (realOrdinalMul y z)) :
    realOrdinalMul (realOrdinalMul x (realOrdinalNeg y)) z = realOrdinalMul x (realOrdinalMul (realOrdinalNeg y) z) := by
  rw [realOrdinalMul_neg_right hx hy, realOrdinalMul_neg_left (realOrdinalMul_mem_realOrdinalSet hx hy) hz,
    realOrdinalMul_neg_left hy hz, realOrdinalMul_neg_right hx (realOrdinalMul_mem_realOrdinalSet hy hz), he]

private theorem mul_assoc_neg_third {x y z : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hy : y ∈ˢ (realOrdinalSet : V)) (hz : z ∈ˢ (realOrdinalSet : V))
    (he : realOrdinalMul (realOrdinalMul x y) z = realOrdinalMul x (realOrdinalMul y z)) :
    realOrdinalMul (realOrdinalMul x y) (realOrdinalNeg z) = realOrdinalMul x (realOrdinalMul y (realOrdinalNeg z)) := by
  rw [realOrdinalMul_neg_right (realOrdinalMul_mem_realOrdinalSet hx hy) hz, realOrdinalMul_neg_right hy hz,
    realOrdinalMul_neg_right hx (realOrdinalMul_mem_realOrdinalSet hy hz), he]

/-- **Source:** Jech, Chapter 4, associativity of real multiplication, pp. 37–39.
**Statement:** Full signed multiplication is associative on the real carrier.
**Proof:** Prove the nonnegative instance and propagate it through negation in each factor.
**Formalization:** Every sign case reduces to already established cut identities. -/
theorem realOrdinalMul_assoc {x y z : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hy : y ∈ˢ (realOrdinalSet : V)) (hz : z ∈ˢ (realOrdinalSet : V)) :
    realOrdinalMul (realOrdinalMul x y) z = realOrdinalMul x (realOrdinalMul y z) := by
  obtain ⟨a, ha, hap, hxa⟩ := realOrdinal_signed_nonnegative hx
  obtain ⟨b, hb, hbp, hyb⟩ := realOrdinal_signed_nonnegative hy
  obtain ⟨c, hc, hcp, hzc⟩ := realOrdinal_signed_nonnegative hz
  have he : realOrdinalMul (realOrdinalMul a b) c = realOrdinalMul a (realOrdinalMul b c) := by
    rw [realOrdinalMul_of_nonneg hap hbp, realOrdinalMul_of_nonneg hbp hcp,
      realOrdinalMul_of_nonneg (realOrdinalPosMul_nonneg a b) hcp,
      realOrdinalMul_of_nonneg hap (realOrdinalPosMul_nonneg b c)]
    exact realOrdinalPosMul_assoc ha hb hc hap hbp hcp
  rcases hxa with rfl | rfl <;> rcases hyb with rfl | rfl <;> rcases hzc with rfl | rfl
  · exact he
  · exact mul_assoc_neg_third ha hb hc he
  · exact mul_assoc_neg_second ha hb hc he
  · exact mul_assoc_neg_third ha (realOrdinalNeg_mem hb) hc (mul_assoc_neg_second ha hb hc he)
  · exact mul_assoc_neg_first ha hb hc he
  · exact mul_assoc_neg_third (realOrdinalNeg_mem ha) hb hc (mul_assoc_neg_first ha hb hc he)
  · exact mul_assoc_neg_second (realOrdinalNeg_mem ha) hb hc (mul_assoc_neg_first ha hb hc he)
  · exact mul_assoc_neg_third (realOrdinalNeg_mem ha) (realOrdinalNeg_mem hb) hc
      (mul_assoc_neg_second (realOrdinalNeg_mem ha) hb hc (mul_assoc_neg_first ha hb hc he))

/-- **Source:** Jech, Chapter 4, positivity of the real product, pp. 37–39.
**Statement:** The full product of two positive reals is positive.
**Proof:** It agrees with the positive product in these sign branches.
**Formalization:** Establishes the multiplicative order axiom directly on the cut carrier. -/
theorem realOrdinalMul_pos {x y : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hy : y ∈ˢ (realOrdinalSet : V)) (hxp : CutLT realOrdinalZero x) (hyp : CutLT realOrdinalZero y) :
    CutLT realOrdinalZero (realOrdinalMul x y) := by
  rw [realOrdinalMul_of_nonneg hxp.1 hyp.1]
  exact realOrdinalPosMul_pos hx hy hxp hyp

end Jech.Chapter04
