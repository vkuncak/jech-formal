import Jech.Chapter02.BoundedGraphs
import Jech.Chapter04.RationalOrdinalRing
import Jech.Chapter04.RealOrdinalCuts

/-!
# Multiplication and reciprocal of ordinal rational cuts

A positive product contains the negative rationals and all rationals
strictly below a product of positive members of the two cuts. A positive
reciprocal contains the negative rationals and all rationals below the
reciprocal of a positive rational excluded from the input. The witnesses
and their arithmetic are reduced ordinal rational codes.

The sign branches extend these formulas to arbitrary real cuts. The
operation graphs are bounded by the actual real carrier and its square.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, real multiplication, pp. 37–39.
**Definition:** The positive product consists of negative rational codes and
of codes below products of two positive cut members.
**Rationale:** Positive rational lower bounds give rational lower bounds on the product.
**Formalization:** Separation and its witnesses are bounded by the ordinal rational carrier. -/
noncomputable def realOrdinalPosMul (x y : V) : V :=
  sep rationalOrdinalSet (fun q =>
    RationalOrdinalLT q rationalOrdinalZero ∨
      ∃ a b : V, a ∈ˢ rationalOrdinalSet ∧ b ∈ˢ rationalOrdinalSet ∧
        RationalOrdinalLT rationalOrdinalZero a ∧ a ∈ˢ x ∧
        RationalOrdinalLT rationalOrdinalZero b ∧ b ∈ˢ y ∧
        RationalOrdinalLT q (rationalOrdinalMul a b))

/-- **Source:** Jech, Chapter 4, real multiplication, pp. 37–39.
**Statement:** Positive product membership is exactly the two-clause lower-bound formula.
**Proof:** Unpack bounded Separation.
**Formalization:** The output and both factor witnesses are internal rational codes. -/
theorem mem_realOrdinalPosMul {x y q : V} :
    q ∈ˢ realOrdinalPosMul x y ↔ q ∈ˢ rationalOrdinalSet ∧
      (RationalOrdinalLT q rationalOrdinalZero ∨
        ∃ a b : V, a ∈ˢ rationalOrdinalSet ∧ b ∈ˢ rationalOrdinalSet ∧
          RationalOrdinalLT rationalOrdinalZero a ∧ a ∈ˢ x ∧
          RationalOrdinalLT rationalOrdinalZero b ∧ b ∈ˢ y ∧
          RationalOrdinalLT q (rationalOrdinalMul a b)) :=
  mem_sep

/-- **Source:** Jech, Chapter 4, real multiplication, pp. 37–39.
**Statement:** Enlarging the two inputs preserves positive product membership.
**Proof:** Keep the rational factor witnesses and enlarge their membership bounds.
**Formalization:** The monotonicity statement is actual set inclusion. -/
theorem realOrdinalPosMul_mono {x y u v : V} (hx : x ⊆ˢ u) (hy : y ⊆ˢ v) :
    realOrdinalPosMul x y ⊆ˢ realOrdinalPosMul u v := by
  intro q hq
  obtain ⟨hqr, hneg | ⟨a, b, ha, hb, hap, hax, hbp, hby, hab⟩⟩ := mem_realOrdinalPosMul.mp hq
  · exact mem_realOrdinalPosMul.mpr ⟨hqr, Or.inl hneg⟩
  · exact mem_realOrdinalPosMul.mpr ⟨hqr, Or.inr ⟨a, b, ha, hb, hap, hx a hax, hbp, hy b hby, hab⟩⟩

/-- **Source:** Jech, Chapter 4, real multiplication, pp. 37–39.
**Statement:** The positive product is commutative.
**Proof:** Interchange the two rational witnesses and commute their product.
**Formalization:** Commutativity of the rational witness product follows from
the native ordinal rational multiplication laws. -/
theorem realOrdinalPosMul_comm (x y : V) : realOrdinalPosMul x y = realOrdinalPosMul y x := by
  have swap (u v : V) : realOrdinalPosMul u v ⊆ˢ realOrdinalPosMul v u := by
    intro q hq
    obtain ⟨hqr, hneg | ⟨a, b, ha, hb, hap, hau, hbp, hbv, hab⟩⟩ := mem_realOrdinalPosMul.mp hq
    · exact mem_realOrdinalPosMul.mpr ⟨hqr, Or.inl hneg⟩
    · exact mem_realOrdinalPosMul.mpr
        ⟨hqr, Or.inr ⟨b, a, hb, ha, hbp, hbv, hap, hau, rationalOrdinalMul_comm ha hb ▸ hab⟩⟩
  exact Subset.antisymm (swap x y) (swap y x)

/-- **Source:** Jech, Chapter 4, nonnegative multiplication, pp. 37–39.
**Statement:** Every positive product contains the zero cut.
**Proof:** Each member of the zero cut is a negative ordinal rational and enters
through the first clause of the product definition.
**Formalization:** The lower bound is inclusion of actual principal cuts. -/
theorem realOrdinalPosMul_nonneg (x y : V) : (realOrdinalZero : V) ⊆ˢ realOrdinalPosMul x y := by
  intro q hq
  have h : q ∈ˢ rationalOrdinalSet ∧ RationalOrdinalLT q rationalOrdinalZero := mem_principalCut.mp hq
  exact mem_realOrdinalPosMul.mpr ⟨h.1, Or.inl h.2⟩

private theorem zero_code_mem_of_pos {x : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hp : CutLT realOrdinalZero x) : rationalOrdinalZero ∈ˢ x := by
  apply Classical.byContradiction
  intro hzero
  have hcut := mem_dedekindCuts.mp hx
  apply hp.2
  apply Subset.antisymm hp.1
  intro q hq
  have hqR := hcut.subset q hq
  rcases rationalOrdinalLT_linearOrder.trichotomy hqR rationalOrdinalZero_mem with hlt | he | hgt
  · exact mem_principalCut.mpr ⟨hqR, hlt⟩
  · exact (hzero (he ▸ hq)).elim
  · exact (hzero (hcut.downward _ rationalOrdinalZero_mem _ hq hgt)).elim

/-- **Source:** Jech, Chapter 4, positive rational approximations, pp. 37–39.
**Statement:** Every positive real cut has a positive member of the ordinal rational carrier.
**Proof:** Rational zero belongs to the cut, and roundedness gives a larger member.
**Formalization:** The witness is a reduced ordinal rational code. -/
theorem realOrdinal_positive_member {x : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hp : CutLT realOrdinalZero x) :
    ∃ a, a ∈ˢ (rationalOrdinalSet : V) ∧ RationalOrdinalLT rationalOrdinalZero a ∧ a ∈ˢ x := by
  have hcut := mem_dedekindCuts.mp hx
  obtain ⟨a, ha, hap⟩ := hcut.rounded _ (zero_code_mem_of_pos hx hp)
  exact ⟨a, hcut.subset _ ha, hap, ha⟩

/-- **Source:** Jech, Chapter 4, rational bounds of real cuts, pp. 37–39.
**Statement:** A rational member of an ordinal cut is below every excluded rational.
**Proof:** Downward closure and linear comparison strictly separate the lower and upper parts.
**Formalization:** Both points belong to the actual ordinal rational carrier. -/
theorem realOrdinal_lt_excluded {x a b : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (ha : a ∈ˢ x) (hb : b ∈ˢ (rationalOrdinalSet : V)) (hbx : ¬ b ∈ˢ x) : RationalOrdinalLT a b :=
  (mem_dedekindCuts.mp hx).lt_excluded rationalOrdinalLT_linearOrder ha hb hbx

/-- **Source:** Jech, Chapter 4, rational upper bounds of real cuts, pp. 37–39.
**Statement:** Every ordinal real cut excludes a positive rational.
**Proof:** If a given excluded rational is at most zero, rational one is also excluded.
**Formalization:** The excluded point and sign comparison use ordinal rational codes. -/
theorem realOrdinal_positive_excluded {x : V} (hx : x ∈ˢ (realOrdinalSet : V)) :
    ∃ a, a ∈ˢ (rationalOrdinalSet : V) ∧ RationalOrdinalLT rationalOrdinalZero a ∧ ¬ a ∈ˢ x := by
  have hcut := mem_dedekindCuts.mp hx
  obtain ⟨a, ha, hax⟩ := hcut.excluded
  rcases rationalOrdinalLT_linearOrder.trichotomy rationalOrdinalZero_mem ha with hap | he | han
  · exact ⟨a, ha, hap, hax⟩
  · refine ⟨rationalOrdinalOne, rationalOrdinalOne_mem, rationalOrdinalZero_lt_one, fun h => ?_⟩
    exact hax (hcut.downward a ha _ h (he ▸ rationalOrdinalZero_lt_one))
  · refine ⟨rationalOrdinalOne, rationalOrdinalOne_mem, rationalOrdinalZero_lt_one, fun h => ?_⟩
    exact hax (hcut.downward a ha _ h (rationalOrdinalLT_linearOrder.trans ha rationalOrdinalZero_mem
      rationalOrdinalOne_mem han rationalOrdinalZero_lt_one))

/-- **Source:** Jech, Chapter 4, multiplication of positive reals, pp. 37–39.
**Statement:** The positive product of two positive cuts properly contains the zero cut.
**Proof:** Roundedness supplies positive members of both cuts. Their product is positive,
so rational zero enters the product and witnesses properness.
**Formalization:** Positivity of the witness product uses the ordinal rational order. -/
theorem realOrdinalPosMul_pos {x y : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hy : y ∈ˢ (realOrdinalSet : V)) (hp : CutLT realOrdinalZero x) (hq : CutLT realOrdinalZero y) :
    CutLT realOrdinalZero (realOrdinalPosMul x y) := by
  obtain ⟨a, haR, hap, ha⟩ := realOrdinal_positive_member hx hp
  obtain ⟨b, hbR, hbp, hb⟩ := realOrdinal_positive_member hy hq
  have hz : rationalOrdinalZero ∈ˢ realOrdinalPosMul x y := mem_realOrdinalPosMul.mpr
    ⟨rationalOrdinalZero_mem, Or.inr ⟨a, b, haR, hbR, hap, ha, hbp, hb,
      rationalOrdinalMul_pos haR hbR hap hbp⟩⟩
  refine ⟨realOrdinalPosMul_nonneg x y, fun he => ?_⟩
  have hz' : rationalOrdinalZero ∈ˢ (realOrdinalZero : V) := he.symm ▸ hz
  have h : RationalOrdinalLT (rationalOrdinalZero : V) rationalOrdinalZero := (mem_principalCut.mp hz').2
  exact rationalOrdinalLT_linearOrder.irrefl rationalOrdinalZero_mem h

/-- **Source:** Jech, Chapter 4, signed real multiplication, pp. 37–39.
**Definition:** Extend the positive product to a signed first factor.
**Rationale:** Negating a negative factor reduces its arithmetic to a positive product.
**Formalization:** The sign test compares the input and the zero cut by inclusion. -/
noncomputable def realOrdinalScale (x y : V) : V := by
  classical
  exact if (realOrdinalZero : V) ⊆ˢ x then realOrdinalPosMul x y
    else realOrdinalNeg (realOrdinalPosMul (realOrdinalNeg x) y)

/-- **Source:** Jech, Chapter 4, signed real multiplication, pp. 37–39.
**Definition:** Extend signed scaling to a signed second factor.
**Rationale:** The two sign tests handle all real inputs, including zero.
**Formalization:** Every branch uses bounded cut operations on ordinal rational codes. -/
noncomputable def realOrdinalMul (x y : V) : V := by
  classical
  exact if (realOrdinalZero : V) ⊆ˢ y then realOrdinalScale x y
    else realOrdinalNeg (realOrdinalScale x (realOrdinalNeg y))

/-- **Source:** Jech, Chapter 4, signed real multiplication, pp. 37–39.
**Statement:** For two nonnegative inputs the full product is the positive product.
**Proof:** Both inclusion tests select their nonnegative branches.
**Formalization:** The statement compares the constructed lower sets directly. -/
theorem realOrdinalMul_of_nonneg {x y : V} (hx : (realOrdinalZero : V) ⊆ˢ x)
    (hy : (realOrdinalZero : V) ⊆ˢ y) : realOrdinalMul x y = realOrdinalPosMul x y := by
  classical
  rw [realOrdinalMul, ite_eq_left hy, realOrdinalScale, ite_eq_left hx]

/-- **Source:** Jech, Chapter 4, real reciprocal, pp. 37–39.
**Definition:** The positive reciprocal consists of negative rational codes and of
codes below reciprocals of positive rational codes excluded from the input.
**Rationale:** Positive upper bounds give lower bounds on the reciprocal.
**Formalization:** The excluded rational and the reciprocal arithmetic are internal. -/
noncomputable def realOrdinalPosInv (x : V) : V :=
  sep rationalOrdinalSet (fun q =>
    RationalOrdinalLT q rationalOrdinalZero ∨
      ∃ b : V, b ∈ˢ rationalOrdinalSet ∧ RationalOrdinalLT rationalOrdinalZero b ∧
        (¬ b ∈ˢ x) ∧ RationalOrdinalLT q (rationalOrdinalInv b))

/-- **Source:** Jech, Chapter 4, real reciprocal, pp. 37–39.
**Statement:** The positive reciprocal has exactly the specified rational members.
**Proof:** Unpack bounded Separation.
**Formalization:** The output and excluded witness belong to the actual rational carrier. -/
theorem mem_realOrdinalPosInv {x q : V} :
    q ∈ˢ realOrdinalPosInv x ↔ q ∈ˢ rationalOrdinalSet ∧
      (RationalOrdinalLT q rationalOrdinalZero ∨
        ∃ b : V, b ∈ˢ rationalOrdinalSet ∧ RationalOrdinalLT rationalOrdinalZero b ∧
          (¬ b ∈ˢ x) ∧ RationalOrdinalLT q (rationalOrdinalInv b)) :=
  mem_sep

/-- **Source:** Jech, Chapter 4, real reciprocal, pp. 37–39.
**Statement:** Enlarging the input shrinks the positive reciprocal.
**Proof:** A rational excluded from the larger input is also excluded from the smaller.
**Formalization:** The same internal positive reciprocal witness works after restriction. -/
theorem realOrdinalPosInv_antitone {x y : V} (h : x ⊆ˢ y) :
    realOrdinalPosInv y ⊆ˢ realOrdinalPosInv x := by
  intro q hq
  obtain ⟨hqr, hneg | ⟨b, hb, hbp, hby, hqb⟩⟩ := mem_realOrdinalPosInv.mp hq
  · exact mem_realOrdinalPosInv.mpr ⟨hqr, Or.inl hneg⟩
  · exact mem_realOrdinalPosInv.mpr ⟨hqr, Or.inr ⟨b, hb, hbp, fun hbx => hby (h b hbx), hqb⟩⟩

/-- **Source:** Jech, Chapter 4, real reciprocal, pp. 37–39.
**Definition:** Use positive reciprocal at positive inputs, reflect it at negative inputs,
and return zero otherwise.
**Rationale:** This defines a total reciprocal with the usual sign rules.
**Formalization:** Both strict comparisons are proper inclusions of the cuts. -/
noncomputable def realOrdinalInv (x : V) : V := by
  classical
  exact if CutLT realOrdinalZero x then realOrdinalPosInv x
    else if CutLT x realOrdinalZero
      then realOrdinalNeg (realOrdinalPosInv (realOrdinalNeg x)) else realOrdinalZero

/-- **Source:** Jech, Chapter 4, reciprocal sign branches, pp. 37–39.
**Statement:** A strictly positive cut has the positive reciprocal.
**Proof:** The first sign test selects this branch.
**Formalization:** Strict comparison is proper inclusion of the cuts. -/
theorem realOrdinalInv_of_pos {x : V} (h : CutLT realOrdinalZero x) : realOrdinalInv x = realOrdinalPosInv x := by
  classical
  exact ite_eq_left h

/-- **Source:** Jech, Chapter 4, reciprocal sign branches, pp. 37–39.
**Statement:** A strictly negative cut has the negative of the positive reciprocal of its opposite.
**Proof:** The two directions of inclusion would contradict properness, so the negative
sign test selects the second branch.
**Formalization:** The sign decision uses inclusion of internal sets. -/
theorem realOrdinalInv_of_neg {x : V} (h : CutLT x realOrdinalZero) :
    realOrdinalInv x = realOrdinalNeg (realOrdinalPosInv (realOrdinalNeg x)) := by
  classical
  have hn : ¬ CutLT realOrdinalZero x := fun hp => h.2 (Subset.antisymm h.1 hp.1)
  rw [realOrdinalInv, ite_eq_right hn, ite_eq_left h]

/-- **Source:** Jech, Chapter 4, total real reciprocal, pp. 37–39.
**Statement:** The reciprocal of the zero cut is the zero cut.
**Proof:** Neither strict comparison is possible at zero.
**Formalization:** This is the zero case of the total real operation. -/
theorem realOrdinalInv_zero : realOrdinalInv (realOrdinalZero : V) = realOrdinalZero := by
  classical
  simp [realOrdinalInv, CutLT]

/-- **Source:** Jech, Chapter 4, real quotient operation, pp. 37–39.
**Definition:** Divide by multiplying by the total reciprocal.
**Rationale:** This uses the same reciprocal convention at zero.
**Formalization:** The quotient combines the two native cut operations. -/
noncomputable def realOrdinalDiv (x y : V) : V := realOrdinalMul x (realOrdinalInv y)

/-- **Source:** Jech, Chapter 4, multiplication in the real ordered field, pp. 37–39.
**Definition:** Form the bounded graph of multiplication.
**Rationale:** The two inputs arrive as members of the square of the real carrier.
**Formalization:** Separate the graph pairs from the product with the real codomain. -/
noncomputable def realOrdinalMulGraph : V :=
  boundedGraph (prod realOrdinalSet realOrdinalSet) realOrdinalSet
    (fun p => realOrdinalMul (pairFirst p) (pairSecond p))

/-- **Source:** Jech, Chapter 4, reciprocal in the real ordered field, pp. 37–39.
**Definition:** Form the bounded graph of reciprocal.
**Rationale:** The operation has one real argument.
**Formalization:** Separate the graph pairs from the square of the real carrier. -/
noncomputable def realOrdinalInvGraph : V :=
  boundedGraph realOrdinalSet realOrdinalSet realOrdinalInv

end Jech.Chapter04
