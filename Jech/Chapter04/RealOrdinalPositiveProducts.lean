import Jech.Chapter04.RealOrdinalMultiplication
import Jech.Chapter04.RationalOrdinalOrderOperations
import Jech.Chapter04.RealOrdinalAdditiveLaws

/-!
# Nonnegative products of ordinal rational cuts

Positive rational upper bounds give an upper bound on the new
product cut. Density allows rational interpolation in the product
formulas. For distributivity, a strict bound below a sum of products
splits into two strict lower bounds, and repeated factors can be
replaced by a common larger rational member of their cut.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

local notation "Q" => (rationalOrdinalSet : V)
local notation "R" => (realOrdinalSet : V)
local notation "zQ" => (rationalOrdinalZero : V)
local notation "oQ" => (rationalOrdinalOne : V)
local notation "zR" => (realOrdinalZero : V)
local notation "oR" => (realOrdinalOne : V)
local notation "qlt" => RationalOrdinalLT
local notation "qmul" => rationalOrdinalMul
local notation "qadd" => rationalOrdinalAdd
local notation "qneg" => rationalOrdinalNeg
local notation "qinv" => rationalOrdinalInv

private theorem mul_lt_right {a b c : V} (ha : a ∈ˢ Q) (hb : b ∈ˢ Q) (hc : c ∈ˢ Q)
    (hp : qlt zQ c) (h : qlt a b) : qlt (qmul a c) (qmul b c) :=
  (rationalOrdinalMul_lt_mul_right_iff ha hb hc hp).mpr h

private theorem mul_lt_left {a b c : V} (ha : a ∈ˢ Q) (hb : b ∈ˢ Q) (hc : c ∈ˢ Q)
    (hp : qlt zQ c) (h : qlt a b) : qlt (qmul c a) (qmul c b) :=
  (rationalOrdinalMul_lt_mul_left_iff ha hb hc hp).mpr h

private theorem lt_trans {a b c : V} (ha : a ∈ˢ Q) (hb : b ∈ˢ Q) (hc : c ∈ˢ Q)
    (hab : qlt a b) (hbc : qlt b c) : qlt a c :=
  rationalOrdinalLT_linearOrder.trans ha hb hc hab hbc

/-- **Source:** Jech, Chapter 4, closure of real multiplication, pp. 37–39.
**Statement:** The positive-product operation produces an ordinal rational cut.
**Proof:** The product of two positive excluded bounds is excluded, and density
inserts larger lower bounds under either witness formula.
**Formalization:** All order comparisons and witness products are on the ordinal rational carrier. -/
theorem realOrdinalPosMul_isCut {x y : V} (hx : x ∈ˢ R) (hy : y ∈ˢ R) :
    IsDedekindCut qlt Q (realOrdinalPosMul x y) := by
  refine ⟨sep_subset, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha, haz⟩ := rationalOrdinalNoEndpoints.below zQ rationalOrdinalZero_mem
    exact ⟨a, mem_realOrdinalPosMul.mpr ⟨ha, Or.inl haz⟩⟩
  · obtain ⟨a, ha, hap, hax⟩ := realOrdinal_positive_excluded hx
    obtain ⟨b, hb, hbp, hby⟩ := realOrdinal_positive_excluded hy
    have hab := rationalOrdinalMul_mem ha hb
    refine ⟨qmul a b, hab, ?_⟩
    intro h
    obtain ⟨_, hneg | ⟨c, d, hc, hd, _, hcx, hdp, hdy, hprod⟩⟩ := mem_realOrdinalPosMul.mp h
    · exact rationalOrdinalLT_linearOrder.irrefl hab
        (lt_trans hab rationalOrdinalZero_mem hab hneg (rationalOrdinalMul_pos ha hb hap hbp))
    · have hca := realOrdinal_lt_excluded hx hcx ha hax
      have hdb := realOrdinal_lt_excluded hy hdy hb hby
      have had := rationalOrdinalMul_mem ha hd
      have hcd := rationalOrdinalMul_mem hc hd
      have h1 := mul_lt_right hc ha hd hdp hca
      have h2 := mul_lt_left hd hb ha hap hdb
      exact rationalOrdinalLT_linearOrder.irrefl hab
        (lt_trans hab hcd hab hprod (lt_trans hcd had hab h1 h2))
  · intro a ha b hb hab
    obtain ⟨hbR, hneg | ⟨c, d, hc, hd, hcp, hcx, hdp, hdy, hprod⟩⟩ := mem_realOrdinalPosMul.mp hb
    · exact mem_realOrdinalPosMul.mpr ⟨ha, Or.inl (lt_trans ha hbR rationalOrdinalZero_mem hab hneg)⟩
    · exact mem_realOrdinalPosMul.mpr ⟨ha, Or.inr
        ⟨c, d, hc, hd, hcp, hcx, hdp, hdy, lt_trans ha hbR (rationalOrdinalMul_mem hc hd) hab hprod⟩⟩
  · intro a ha
    obtain ⟨haR, hneg | ⟨c, d, hc, hd, hcp, hcx, hdp, hdy, hprod⟩⟩ := mem_realOrdinalPosMul.mp ha
    · obtain ⟨b, hb, hab, hbz⟩ := rationalOrdinalDenseOrder.between haR rationalOrdinalZero_mem hneg
      exact ⟨b, mem_realOrdinalPosMul.mpr ⟨hb, Or.inl hbz⟩, hab⟩
    · obtain ⟨b, hb, hab, hbd⟩ := rationalOrdinalDenseOrder.between haR (rationalOrdinalMul_mem hc hd) hprod
      exact ⟨b, mem_realOrdinalPosMul.mpr ⟨hb, Or.inr ⟨c, d, hc, hd, hcp, hcx, hdp, hdy, hbd⟩⟩, hab⟩

/-- **Source:** Jech, Chapter 4, closure of real multiplication, pp. 37–39.
**Statement:** The positive-product operation stays in the ordinal real carrier.
**Proof:** Apply the membership criterion for the collection of cuts.
**Formalization:** The bound is the actual set of ordinal rational Dedekind cuts. -/
theorem realOrdinalPosMul_mem_native {x y : V} (hx : x ∈ˢ R) (hy : y ∈ˢ R) :
    realOrdinalPosMul x y ∈ˢ R :=
  mem_dedekindCuts.mpr (realOrdinalPosMul_isCut hx hy)

/-- **Source:** Jech, Chapter 4, positive-product approximation, pp. 37–39.
**Statement:** For positive inputs every member of the product has two positive factor witnesses.
**Proof:** If a member is negative, choose arbitrary positive cut members and use
positivity of their product.
**Formalization:** The product point and both factors are ordinal rational codes. -/
theorem mem_realOrdinalPosMul_of_pos {x y q : V} (hx : x ∈ˢ R) (hy : y ∈ˢ R)
    (hxp : CutLT zR x) (hyp : CutLT zR y) :
    q ∈ˢ realOrdinalPosMul x y ↔ q ∈ˢ Q ∧
      ∃ a b, a ∈ˢ Q ∧ b ∈ˢ Q ∧ qlt zQ a ∧ a ∈ˢ x ∧ qlt zQ b ∧ b ∈ˢ y ∧ qlt q (qmul a b) := by
  constructor
  · intro h
    obtain ⟨hq, hn | hw⟩ := mem_realOrdinalPosMul.mp h
    · obtain ⟨a, ha, hap, hax⟩ := realOrdinal_positive_member hx hxp
      obtain ⟨b, hb, hbp, hby⟩ := realOrdinal_positive_member hy hyp
      exact ⟨hq, a, b, ha, hb, hap, hax, hbp, hby, lt_trans hq rationalOrdinalZero_mem
        (rationalOrdinalMul_mem ha hb) hn (rationalOrdinalMul_pos ha hb hap hbp)⟩
    · exact ⟨hq, hw⟩
  · exact fun ⟨hq, hw⟩ => mem_realOrdinalPosMul.mpr ⟨hq, Or.inr hw⟩

/-- **Source:** Jech, Chapter 4, zero product of real cuts, pp. 37–39.
**Statement:** A zero right factor gives the zero cut in the positive-product formula.
**Proof:** Positive rational witnesses cannot belong to the zero cut.
**Formalization:** The first clause then selects exactly the negative rationals. -/
theorem realOrdinalPosMul_zero (x : V) : realOrdinalPosMul x zR = zR := by
  apply Subset.antisymm _ (realOrdinalPosMul_nonneg x zR)
  intro q hq
  obtain ⟨hqR, hneg | ⟨_, b, _, hb, _, _, hbp, hbz, _⟩⟩ := mem_realOrdinalPosMul.mp hq
  · exact mem_principalCut.mpr ⟨hqR, hneg⟩
  · have hbz' : qlt b zQ := (mem_principalCut.mp hbz).2
    exact (rationalOrdinalLT_linearOrder.irrefl hb (lt_trans hb rationalOrdinalZero_mem hb hbz' hbp)).elim

/-- **Source:** Jech, Chapter 4, zero product of real cuts, pp. 37–39.
**Statement:** A zero left factor gives the zero cut in the positive-product formula.
**Proof:** Commute the factors and use the zero right factor law.
**Formalization:** The result applies to the set operation on arbitrary inputs. -/
theorem realOrdinalZero_posMul (x : V) : realOrdinalPosMul zR x = zR := by
  rw [realOrdinalPosMul_comm, realOrdinalPosMul_zero]

/-- **Source:** Jech, Chapter 4, rational approximations to multiplication, pp. 37–39.
**Statement:** A strict lower bound on a product has a witness obtained by decreasing
its positive second factor.
**Proof:** Divide the bound by the positive first factor. Density gives a positive
point above that quotient and below the original second factor.
**Formalization:** Division uses the ordinal rational reciprocal and all witnesses
belong to the ordinal rational carrier. -/
theorem exists_rationalOrdinal_scaled_between {a b q : V} (ha : a ∈ˢ Q) (hb : b ∈ˢ Q) (hq : q ∈ˢ Q)
    (hap : qlt zQ a) (hbp : qlt zQ b) (h : qlt q (qmul a b)) :
    ∃ e, e ∈ˢ Q ∧ qlt zQ e ∧ qlt e b ∧ qlt q (qmul a e) := by
  let d := qmul (qinv a) q
  have hi := rationalOrdinalInv_mem ha
  have hd := rationalOrdinalMul_mem hi hq
  have ha0 : a ≠ zQ := fun he => rationalOrdinalLT_linearOrder.irrefl rationalOrdinalZero_mem (he ▸ hap)
  have hcancel : qmul a d = q := by
    unfold d
    rw [← rationalOrdinalMul_assoc ha hi hq, rationalOrdinalMul_inv_cancel ha ha0, rationalOrdinalOne_mul hq]
  have hscale {u v : V} (hu : u ∈ˢ Q) (hv : v ∈ˢ Q) : qlt (qmul a u) (qmul a v) ↔ qlt u v :=
    rationalOrdinalMul_lt_mul_left_iff hu hv ha hap
  have hdb : qlt d b := (hscale hd hb).mp (hcancel.symm ▸ h)
  have hpositive : ∃ e, e ∈ˢ Q ∧ qlt zQ e ∧ qlt d e ∧ qlt e b := by
    rcases rationalOrdinalLT_linearOrder.trichotomy rationalOrdinalZero_mem hd with hdp | hde | hdn
    · obtain ⟨e, he, hde, heb⟩ := rationalOrdinalDenseOrder.between hd hb hdb
      exact ⟨e, he, lt_trans rationalOrdinalZero_mem hd he hdp hde, hde, heb⟩
    · obtain ⟨e, he, hze, heb⟩ := rationalOrdinalDenseOrder.between rationalOrdinalZero_mem hb hbp
      have hde' : zQ = d := hde
      exact ⟨e, he, hze, by rwa [← hde'], heb⟩
    · obtain ⟨e, he, hze, heb⟩ := rationalOrdinalDenseOrder.between rationalOrdinalZero_mem hb hbp
      exact ⟨e, he, hze, lt_trans hd rationalOrdinalZero_mem he hdn hze, heb⟩
  obtain ⟨e, he, hep, hde, heb⟩ := hpositive
  exact ⟨e, he, hep, heb, hcancel ▸ (hscale hd he).mpr hde⟩

private theorem posMul_assoc_subset {x y z : V} (hx : x ∈ˢ R) (hy : y ∈ˢ R) (hz : z ∈ˢ R)
    (hxp : CutLT zR x) (hyp : CutLT zR y) (hzp : CutLT zR z) :
    realOrdinalPosMul (realOrdinalPosMul x y) z ⊆ˢ realOrdinalPosMul x (realOrdinalPosMul y z) := by
  intro q hq
  obtain ⟨hqR, d, c, hd, hc, hdp, hdxy, hcp, hcz, hqdc⟩ :=
    (mem_realOrdinalPosMul_of_pos (realOrdinalPosMul_mem_native hx hy) hz
      (realOrdinalPosMul_pos hx hy hxp hyp) hzp).mp hq
  obtain ⟨_, a, b, ha, hb, hap, hax, hbp, hby, hdab⟩ :=
    (mem_realOrdinalPosMul_of_pos hx hy hxp hyp).mp hdxy
  have hab := rationalOrdinalMul_mem ha hb
  have hbc := rationalOrdinalMul_mem hb hc
  have hdc := rationalOrdinalMul_mem hd hc
  have hbd : qlt q (qmul a (qmul b c)) := by
    rw [← rationalOrdinalMul_assoc ha hb hc]
    exact lt_trans hqR hdc (rationalOrdinalMul_mem hab hc) hqdc (mul_lt_right hd hab hc hcp hdab)
  obtain ⟨e, he, hep, hebc, hqe⟩ := exists_rationalOrdinal_scaled_between ha hbc hqR hap
    (rationalOrdinalMul_pos hb hc hbp hcp) hbd
  have heyz : e ∈ˢ realOrdinalPosMul y z := mem_realOrdinalPosMul.mpr
    ⟨he, Or.inr ⟨b, c, hb, hc, hbp, hby, hcp, hcz, hebc⟩⟩
  exact mem_realOrdinalPosMul.mpr ⟨hqR, Or.inr ⟨a, e, ha, he, hap, hax, hep, heyz, hqe⟩⟩

/-- **Source:** Jech, Chapter 4, associativity of nonnegative real multiplication, pp. 37–39.
**Statement:** Positive cut multiplication is associative on nonnegative ordinal reals.
**Proof:** In the positive case interpolate between rational bounds of a triple product.
**Formalization:** The zero cases use the exact absorbing law for the product cuts. -/
theorem realOrdinalPosMul_assoc {x y z : V} (hx : x ∈ˢ R) (hy : y ∈ˢ R) (hz : z ∈ˢ R)
    (hxp : zR ⊆ˢ x) (hyp : zR ⊆ˢ y) (hzp : zR ⊆ˢ z) :
    realOrdinalPosMul (realOrdinalPosMul x y) z = realOrdinalPosMul x (realOrdinalPosMul y z) := by
  rcases cut_le_iff.mpr hxp with he | hxp
  · simp only [← he, realOrdinalZero_posMul]
  rcases cut_le_iff.mpr hyp with he | hyp
  · simp only [← he, realOrdinalPosMul_zero, realOrdinalZero_posMul]
  rcases cut_le_iff.mpr hzp with he | hzp
  · simp only [← he, realOrdinalPosMul_zero]
  have hleft := posMul_assoc_subset hx hy hz hxp hyp hzp
  have hright := posMul_assoc_subset hz hy hx hzp hyp hxp
  rw [realOrdinalPosMul_comm z y, realOrdinalPosMul_comm y x, realOrdinalPosMul_comm (realOrdinalPosMul y z) x,
    realOrdinalPosMul_comm z (realOrdinalPosMul x y)] at hright
  exact Subset.antisymm hleft hright

/-- **Source:** Jech, Chapter 4, multiplicative identity of the real field, pp. 37–39.
**Statement:** Multiplying a nonnegative cut by the unit cut fixes it.
**Proof:** Products of positive lower witnesses with a rational below one are below
the first witness. Conversely, a strict margin allows decreasing the unit factor.
**Formalization:** The unit is the principal cut at the ordinal rational one. -/
theorem realOrdinalPosMul_one {x : V} (hx : x ∈ˢ R) (hxp : zR ⊆ˢ x) : realOrdinalPosMul x oR = x := by
  have hcut := mem_dedekindCuts.mp hx
  apply Subset.antisymm
  · intro q hq
    obtain ⟨hqR, hneg | ⟨a, b, ha, hb, hap, hax, _, hb1, hqab⟩⟩ := mem_realOrdinalPosMul.mp hq
    · exact hxp _ (mem_principalCut.mpr ⟨hqR, hneg⟩)
    · have h := mul_lt_left hb rationalOrdinalOne_mem ha hap (mem_principalCut.mp hb1).2
      rw [rationalOrdinalMul_one ha] at h
      exact hcut.downward _ hqR _ hax (lt_trans hqR (rationalOrdinalMul_mem ha hb) ha hqab h)
  · intro q hq
    have hqR := hcut.subset _ hq
    classical
    by_cases hneg : qlt q zQ
    · exact mem_realOrdinalPosMul.mpr ⟨hqR, Or.inl hneg⟩
    obtain ⟨a, hax, hqa⟩ := hcut.rounded _ hq
    have ha := hcut.subset _ hax
    have hap : qlt zQ a := by
      rcases rationalOrdinalLT_linearOrder.trichotomy hqR rationalOrdinalZero_mem with hqz | he | hqp
      · exact (hneg hqz).elim
      · exact he ▸ hqa
      · exact lt_trans rationalOrdinalZero_mem hqR ha hqp hqa
    have hproof : qlt q (qmul a oQ) := by simpa only [rationalOrdinalMul_one ha] using hqa
    obtain ⟨b, hb, hbp, hb1, hqab⟩ := exists_rationalOrdinal_scaled_between ha rationalOrdinalOne_mem hqR
      hap rationalOrdinalZero_lt_one hproof
    exact mem_realOrdinalPosMul.mpr ⟨hqR, Or.inr ⟨a, b, ha, hb, hap, hax, hbp,
      mem_principalCut.mpr ⟨hb, hb1⟩, hqab⟩⟩

private theorem common_upper {x a b : V} (hx : x ∈ˢ R) (ha : a ∈ˢ x) (hb : b ∈ˢ x) :
    ∃ c, c ∈ˢ x ∧ qlt a c ∧ qlt b c := by
  have hcut := mem_dedekindCuts.mp hx
  have haR := hcut.subset a ha
  have hbR := hcut.subset b hb
  rcases rationalOrdinalLT_linearOrder.trichotomy haR hbR with hab | he | hba
  · obtain ⟨c, hcx, hbc⟩ := hcut.rounded b hb
    exact ⟨c, hcx, lt_trans haR hbR (hcut.subset c hcx) hab hbc, hbc⟩
  · obtain ⟨c, hcx, hbc⟩ := hcut.rounded b hb
    exact ⟨c, hcx, he.symm ▸ hbc, hbc⟩
  · obtain ⟨c, hcx, hac⟩ := hcut.rounded a ha
    exact ⟨c, hcx, hac, lt_trans hbR haR (hcut.subset c hcx) hba hac⟩

private theorem add_lt_add {a b c d : V} (ha : a ∈ˢ Q) (hb : b ∈ˢ Q) (hc : c ∈ˢ Q) (hd : d ∈ˢ Q)
    (hab : qlt a b) (hcd : qlt c d) : qlt (qadd a c) (qadd b d) := by
  have h1 := (rationalOrdinalAdd_lt_add_left_iff ha hb hc).mpr hab
  rw [rationalOrdinalAdd_comm hc ha, rationalOrdinalAdd_comm hc hb] at h1
  have h2 := (rationalOrdinalAdd_lt_add_left_iff hc hd hb).mpr hcd
  exact lt_trans (rationalOrdinalAdd_mem ha hc) (rationalOrdinalAdd_mem hb hc)
    (rationalOrdinalAdd_mem hb hd) h1 h2

private theorem sub_add_cancel {a b : V} (ha : a ∈ˢ Q) (hb : b ∈ˢ Q) :
    qadd (qadd a (qneg b)) b = a := by
  rw [rationalOrdinalAdd_assoc ha (rationalOrdinalNeg_mem hb) hb, rationalOrdinalNeg_add hb,
    rationalOrdinalAdd_zero ha]

private theorem split_sum_lower_bound {q a b : V} (hq : q ∈ˢ Q) (ha : a ∈ˢ Q) (hb : b ∈ˢ Q)
    (h : qlt q (qadd a b)) : ∃ u v, u ∈ˢ Q ∧ v ∈ˢ Q ∧ qlt u a ∧ qlt v b ∧ qadd u v = q := by
  let low := qadd q (qneg b)
  have hl : low ∈ˢ Q := rationalOrdinalAdd_mem hq (rationalOrdinalNeg_mem hb)
  have hlb : qadd low b = q := sub_add_cancel hq hb
  have hla : qlt low a := by
    apply (rationalOrdinalAdd_lt_add_left_iff hl ha hb).mp
    rw [rationalOrdinalAdd_comm hb hl, hlb, rationalOrdinalAdd_comm hb ha]
    exact h
  obtain ⟨u, hu, hlu, hua⟩ := rationalOrdinalDenseOrder.between hl ha hla
  let v := qadd q (qneg u)
  have hv : v ∈ˢ Q := rationalOrdinalAdd_mem hq (rationalOrdinalNeg_mem hu)
  have hvu : qadd v u = q := sub_add_cancel hq hu
  have huv : qadd u v = q := (rationalOrdinalAdd_comm hu hv).trans hvu
  have hqub : qlt q (qadd u b) := by
    have hh := (rationalOrdinalAdd_lt_add_left_iff hl hu hb).mpr hlu
    rwa [rationalOrdinalAdd_comm hb hl, hlb, rationalOrdinalAdd_comm hb hu] at hh
  have hvb : qlt v b := by
    apply (rationalOrdinalAdd_lt_add_left_iff hv hb hu).mp
    rwa [huv]
  exact ⟨u, v, hu, hv, hua, hvb, huv⟩

private theorem zero_mem_posMul {x y : V} (hx : x ∈ˢ R) (hy : y ∈ˢ R)
    (hxp : CutLT zR x) (hyp : CutLT zR y) : zQ ∈ˢ realOrdinalPosMul x y := by
  obtain ⟨a, ha, hap, hax⟩ := realOrdinal_positive_member hx hxp
  obtain ⟨b, hb, hbp, hby⟩ := realOrdinal_positive_member hy hyp
  exact mem_realOrdinalPosMul.mpr ⟨rationalOrdinalZero_mem, Or.inr
    ⟨a, b, ha, hb, hap, hax, hbp, hby, rationalOrdinalMul_pos ha hb hap hbp⟩⟩

private theorem posMul_add_of_pos {x y z : V} (hx : x ∈ˢ R) (hy : y ∈ˢ R) (hz : z ∈ˢ R)
    (hxp : CutLT zR x) (hyp : CutLT zR y) (hzp : CutLT zR z) :
    realOrdinalPosMul x (realOrdinalAdd y z) = realOrdinalAdd (realOrdinalPosMul x y) (realOrdinalPosMul x z) := by
  apply ext
  intro q
  constructor
  · intro hq
    obtain ⟨hqR, hneg | ⟨a, d, ha, hd, hap, hax, _, hdyz, hqad⟩⟩ := mem_realOrdinalPosMul.mp hq
    · have hqxy : q ∈ˢ realOrdinalPosMul x y := mem_realOrdinalPosMul.mpr ⟨hqR, Or.inl hneg⟩
      exact mem_realOrdinalAdd.mpr ⟨q, hqR, hqxy, zQ, rationalOrdinalZero_mem,
        zero_mem_posMul hx hz hxp hzp, (rationalOrdinalAdd_zero hqR).symm⟩
    · obtain ⟨b, hb, hby, c, hc, hcz, rfl⟩ := mem_realOrdinalAdd.mp hdyz
      obtain ⟨b₀, hb₀, hb₀y, hb₀mem⟩ := realOrdinal_positive_member hy hyp
      obtain ⟨c₀, hc₀, hc₀z, hc₀mem⟩ := realOrdinal_positive_member hz hzp
      obtain ⟨b₁, hb₁y, hbb₁, hb₀b₁⟩ := common_upper hy hby hb₀mem
      obtain ⟨c₁, hc₁z, hcc₁, hc₀c₁⟩ := common_upper hz hcz hc₀mem
      have hb₁ := (mem_dedekindCuts.mp hy).subset _ hb₁y
      have hc₁ := (mem_dedekindCuts.mp hz).subset _ hc₁z
      have hb₁p := lt_trans rationalOrdinalZero_mem hb₀ hb₁ hb₀y hb₀b₁
      have hc₁p := lt_trans rationalOrdinalZero_mem hc₀ hc₁ hc₀z hc₀c₁
      have hadd := add_lt_add hb hb₁ hc hc₁ hbb₁ hcc₁
      have hprod := mul_lt_left hd (rationalOrdinalAdd_mem hb₁ hc₁) ha hap hadd
      have hab₁ := rationalOrdinalMul_mem ha hb₁
      have hac₁ := rationalOrdinalMul_mem ha hc₁
      have hm := lt_trans hqR (rationalOrdinalMul_mem ha hd)
        (rationalOrdinalMul_mem ha (rationalOrdinalAdd_mem hb₁ hc₁)) hqad hprod
      rw [rationalOrdinalMul_add ha hb₁ hc₁] at hm
      obtain ⟨u, v, hu, hv, huab, hvac, hqeq⟩ := split_sum_lower_bound hqR hab₁ hac₁ hm
      exact mem_realOrdinalAdd.mpr ⟨u, hu,
        mem_realOrdinalPosMul.mpr ⟨hu, Or.inr ⟨a, b₁, ha, hb₁, hap, hax, hb₁p, hb₁y, huab⟩⟩,
        v, hv, mem_realOrdinalPosMul.mpr ⟨hv, Or.inr ⟨a, c₁, ha, hc₁, hap, hax, hc₁p, hc₁z, hvac⟩⟩,
        hqeq.symm⟩
  · intro hq
    obtain ⟨u, hu, huxy, v, hv, hvxz, rfl⟩ := mem_realOrdinalAdd.mp hq
    obtain ⟨_, a, b, ha, hb, hap, hax, hbp, hby, huab⟩ := (mem_realOrdinalPosMul_of_pos hx hy hxp hyp).mp huxy
    obtain ⟨_, c, d, hc, hd, _, hcx, hdp, hdz, hvcd⟩ := (mem_realOrdinalPosMul_of_pos hx hz hxp hzp).mp hvxz
    obtain ⟨e, hex, hae, hce⟩ := common_upper hx hax hcx
    have he := (mem_dedekindCuts.mp hx).subset _ hex
    have hep := lt_trans rationalOrdinalZero_mem ha he hap hae
    have hbd := rationalOrdinalAdd_mem hb hd
    have hbdp : qlt zQ (qadd b d) := by
      have hadd := (rationalOrdinalAdd_lt_add_left_iff rationalOrdinalZero_mem hd hb).mpr hdp
      rw [rationalOrdinalAdd_zero hb] at hadd
      exact lt_trans rationalOrdinalZero_mem hb hbd hbp hadd
    have hu' := lt_trans hu (rationalOrdinalMul_mem ha hb) (rationalOrdinalMul_mem he hb) huab
      (mul_lt_right ha he hb hbp hae)
    have hv' := lt_trans hv (rationalOrdinalMul_mem hc hd) (rationalOrdinalMul_mem he hd) hvcd
      (mul_lt_right hc he hd hdp hce)
    have hsum := add_lt_add hu (rationalOrdinalMul_mem he hb) hv (rationalOrdinalMul_mem he hd) hu' hv'
    rw [← rationalOrdinalMul_add he hb hd] at hsum
    exact mem_realOrdinalPosMul.mpr ⟨rationalOrdinalAdd_mem hu hv, Or.inr ⟨e, qadd b d, he, hbd,
      hep, hex, hbdp, mem_realOrdinalAdd.mpr ⟨b, hb, hby, d, hd, hdz, rfl⟩, hsum⟩⟩

/-- **Source:** Jech, Chapter 4, distributivity of real multiplication, pp. 37–39.
**Statement:** Positive cut multiplication distributes over addition of nonnegative cuts.
**Proof:** For positive inputs share a rational margin between the two products,
and in the other direction bound the common factor by a larger cut member.
**Formalization:** The zero cases use the additive identity and product absorbing laws on cuts. -/
theorem realOrdinalPosMul_add {x y z : V} (hx : x ∈ˢ R) (hy : y ∈ˢ R) (hz : z ∈ˢ R)
    (hxp : zR ⊆ˢ x) (hyp : zR ⊆ˢ y) (hzp : zR ⊆ˢ z) :
    realOrdinalPosMul x (realOrdinalAdd y z) = realOrdinalAdd (realOrdinalPosMul x y) (realOrdinalPosMul x z) := by
  rcases cut_le_iff.mpr hxp with he | hxp
  · simp only [← he, realOrdinalZero_posMul, realOrdinalAdd_zero realOrdinalZero_mem]
  rcases cut_le_iff.mpr hyp with he | hyp
  · simp only [← he, realOrdinalZero_add hz, realOrdinalPosMul_zero,
      realOrdinalZero_add (realOrdinalPosMul_mem_native hx hz)]
  rcases cut_le_iff.mpr hzp with he | hzp
  · simp only [← he, realOrdinalAdd_zero hy, realOrdinalPosMul_zero,
      realOrdinalAdd_zero (realOrdinalPosMul_mem_native hx hy)]
  exact posMul_add_of_pos hx hy hz hxp hyp hzp

end Jech.Chapter04
