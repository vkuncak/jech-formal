import Jech.Chapter04.RealOrdinalCutStep
import Jech.Chapter04.RationalOrdinalNativeField

/-!
# Closure of ordinal cut addition and negation

For a sum, an excluded bound from each input gives an excluded bound
for the result. To represent a rational strictly below a proposed sum,
subtract its second summand and use downward closure of the first cut.
Negation uses order reversal in the rational field and the density of
that order to keep the lower part rounded.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

local notation "Q" => (rationalOrdinalSet : V)
local notation "add" => rationalOrdinalAdd
local notation "neg" => rationalOrdinalNeg
local notation "lt" => RationalOrdinalLT

private theorem cutSubset_antisymm {a b : V} (hab : a ⊆ˢ b) (hba : b ⊆ˢ a) : a = b :=
  ext (fun q => ⟨hab q, hba q⟩)

private theorem rationalSum_lt_sum {a b c d : V} (ha : a ∈ˢ Q) (hb : b ∈ˢ Q)
    (hc : c ∈ˢ Q) (hd : d ∈ˢ Q) (hab : lt a b) (hcd : lt c d) : lt (add a c) (add b d) := by
  let hR := rationalOrdinalNativeOrderedField (V := V)
  have hh := hR.add_lt_add_left ha hb hc hab
  rw [hR.add_comm hc ha, hR.add_comm hc hb] at hh
  exact hR.trans (hR.add_closed ha hc) (hR.add_closed hb hc) (hR.add_closed hb hd) hh
    (hR.add_lt_add_left hc hd hb hcd)

private theorem rationalNeg_lt_neg {a b : V} (ha : a ∈ˢ Q) (hb : b ∈ˢ Q)
    (hab : lt a b) : lt (neg b) (neg a) := by
  let hR := rationalOrdinalNativeOrderedField (V := V)
  have hna := hR.neg_closed ha
  have hnb := hR.neg_closed hb
  have hh := hR.add_lt_add_left ha hb hnb hab
  rw [hR.neg_add_cancel hb] at hh
  have hh' := hR.add_lt_add_left (hR.add_closed hnb ha) hR.zero_mem hna hh
  rwa [← hR.add_assoc hna hnb ha, hR.add_comm hna hnb, hR.add_assoc hnb hna ha,
    hR.neg_add_cancel ha, hR.add_zero hnb, hR.add_zero hna] at hh'

/-- **Source:** Jech, Chapter 4, addition of real cuts, pp. 37–39.
**Statement:** The sum of two ordinal rational cuts is an ordinal
rational cut. **Proof:** Add excluded bounds, subtract the second
summand to verify downward closure, and increase the first summand to
verify rounding. **Formalization:** All rational witnesses are sets
belonging to the ordinal rational carrier. -/
theorem realOrdinalAdd_isCut {x y : V} (hx : IsDedekindCut lt Q x) (hy : IsDedekindCut lt Q y) :
    IsDedekindCut lt Q (realOrdinalAdd x y) := by
  let hR := rationalOrdinalNativeOrderedField (V := V)
  refine ⟨sep_subset, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hx.inhabited
    obtain ⟨b, hb⟩ := hy.inhabited
    exact ⟨add a b, mem_realOrdinalAdd.mpr ⟨a, hx.subset _ ha, ha, b, hy.subset _ hb, hb, rfl⟩⟩
  · obtain ⟨a, ha, hax⟩ := hx.excluded
    obtain ⟨b, hb, hby⟩ := hy.excluded
    refine ⟨add a b, hR.add_closed ha hb, ?_⟩
    intro h
    obtain ⟨c, hc, hcx, d, hd, hdy, he⟩ := mem_realOrdinalAdd.mp h
    have hca := hx.lt_excluded hR.toIsLinearOrderOn hcx ha hax
    have hdb := hy.lt_excluded hR.toIsLinearOrderOn hdy hb hby
    have hin := rationalSum_lt_sum hc ha hd hb hca hdb
    rw [← he] at hin
    exact hR.irrefl (hR.add_closed ha hb) hin
  · intro p hp q hq hpq
    obtain ⟨a, ha, hax, b, hb, hby, rfl⟩ := mem_realOrdinalAdd.mp hq
    let d := add (neg b) p
    have hnb := hR.neg_closed hb
    have hd : d ∈ˢ Q := hR.add_closed hnb hp
    have hda : lt d a := by
      have h := hR.add_lt_add_left hp (hR.add_closed ha hb) hnb hpq
      rw [hR.add_comm ha hb, ← hR.add_assoc hnb hb ha, hR.neg_add_cancel hb,
        hR.add_comm hR.zero_mem ha, hR.add_zero ha] at h
      exact h
    have hdx := hx.downward _ hd _ hax hda
    refine mem_realOrdinalAdd.mpr ⟨d, hd, hdx, b, hb, hby, ?_⟩
    unfold d
    rw [hR.add_comm hnb hp, hR.add_assoc hp hnb hb, hR.neg_add_cancel hb, hR.add_zero hp]
  · intro p hp
    obtain ⟨a, ha, hax, b, hb, hby, rfl⟩ := mem_realOrdinalAdd.mp hp
    obtain ⟨c, hcx, hac⟩ := hx.rounded a hax
    have hc := hx.subset _ hcx
    have hc' := hR.add_lt_add_left ha hc hb hac
    rw [hR.add_comm hb ha, hR.add_comm hb hc] at hc'
    exact ⟨add c b, mem_realOrdinalAdd.mpr ⟨c, hc, hcx, b, hb, hby, rfl⟩, hc'⟩

/-- **Source:** Jech, Chapter 4, negation of real cuts, pp. 37–39.
**Statement:** The negative of an ordinal rational cut is a cut
when the ground order is dense and has no endpoints.
**Proof:** Negatives of excluded rational points bound the lower part
of the new cut. Order reversal gives an excluded point from any old
member, and density gives the rounding witness.
**Formalization:** The order acts on the actual rational carrier. -/
theorem realOrdinalNeg_isCut {x : V} (hDense : IsDenseOrderOn lt Q) (hNo : HasNoEndpoints lt Q)
    (hx : IsDedekindCut lt Q x) : IsDedekindCut lt Q (realOrdinalNeg x) := by
  let hR := rationalOrdinalNativeOrderedField (V := V)
  refine ⟨sep_subset, ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb, hbx⟩ := hx.excluded
    obtain ⟨a, ha, hab⟩ := hNo.below (neg b) (hR.neg_closed hb)
    exact ⟨a, mem_sep.mpr ⟨ha, b, hb, hbx, hab⟩⟩
  · obtain ⟨a, hax⟩ := hx.inhabited
    have ha := hx.subset _ hax
    have hna := hR.neg_closed ha
    refine ⟨neg a, hna, ?_⟩
    intro h
    obtain ⟨_, b, hb, hbx, hab⟩ := mem_sep.mp h
    have hba := rationalNeg_lt_neg ha hb (hx.lt_excluded hR.toIsLinearOrderOn hax hb hbx)
    exact hR.irrefl hna (hR.trans hna (hR.neg_closed hb) hna hab hba)
  · intro q hq p hp hqp
    obtain ⟨hpQ, b, hb, hbx, hpb⟩ := mem_sep.mp hp
    exact mem_sep.mpr ⟨hq, b, hb, hbx, hR.trans hq hpQ (hR.neg_closed hb) hqp hpb⟩
  · intro p hp
    obtain ⟨hpQ, b, hb, hbx, hpb⟩ := mem_sep.mp hp
    obtain ⟨q, hq, hpq, hqb⟩ := hDense.between hpQ (hR.neg_closed hb) hpb
    exact ⟨q, mem_sep.mpr ⟨hq, b, hb, hbx, hqb⟩, hpq⟩


/-- **Source:** Jech, Chapter 4, rational embedding into the reals, pp. 37–39.
**Statement:** The principal cut of an ordinal rational belongs to the real carrier.
**Proof:** Use density and the absence of endpoints in the ordinal rational order.
**Formalization:** The fraction and its principal cut both belong to `V`. -/
theorem rationalOrdinalReal_mem {q : V} (hq : q ∈ˢ Q) :
    rationalOrdinalReal q ∈ˢ realOrdinalSet :=
  mem_dedekindCuts.mpr (principalCut_isCut rationalOrdinalDenseOrder rationalOrdinalNoEndpoints hq)

/-- **Source:** Jech, Chapter 4, rational embedding into the reals, pp. 37–39.
**Statement:** The principal cut at the ordinal fraction zero is a real.
**Proof:** Apply the principal cut criterion to zero.
**Formalization:** Zero is the reduced fraction with denominator one. -/
theorem realOrdinalZero_mem : (realOrdinalZero : V) ∈ˢ realOrdinalSet :=
  rationalOrdinalReal_mem rationalOrdinalZero_mem

/-- **Source:** Jech, Chapter 4, rational embedding into the reals, pp. 37–39.
**Statement:** The principal cut at the ordinal fraction one is a real.
**Proof:** Apply the principal cut criterion to one.
**Formalization:** Both coordinates of one use finite ordinals. -/
theorem realOrdinalOne_mem : (realOrdinalOne : V) ∈ˢ realOrdinalSet :=
  rationalOrdinalReal_mem rationalOrdinalOne_mem

/-- **Source:** Jech, Chapter 4, zero and one in the real field, pp. 37–39.
**Statement:** The real zero cut is properly contained in the real unit cut.
**Proof:** Apply the order comparison of principal cuts to the rational inequality.
**Formalization:** Both comparisons act on internal set codes. -/
theorem realOrdinalZero_lt_one : CutLT (realOrdinalZero : V) realOrdinalOne :=
  (principalCut_order_iff rationalOrdinalLT_linearOrder rationalOrdinalZero_mem
    rationalOrdinalOne_mem).mp rationalOrdinalZero_lt_one

/-- **Source:** Jech, Chapter 4, arithmetic of real cuts, pp. 37–39.
**Statement:** The ordinal real carrier is closed under addition.
**Proof:** Apply the cut criterion for sums.
**Formalization:** Both operands are members of the internal carrier. -/
theorem realOrdinalAdd_mem {x y : V} (hx : x ∈ˢ realOrdinalSet) (hy : y ∈ˢ realOrdinalSet) :
    realOrdinalAdd x y ∈ˢ realOrdinalSet :=
  mem_dedekindCuts.mpr (realOrdinalAdd_isCut (mem_dedekindCuts.mp hx) (mem_dedekindCuts.mp hy))

/-- **Source:** Jech, Chapter 4, arithmetic of real cuts, pp. 37–39.
**Statement:** The ordinal real carrier is closed under negation.
**Proof:** Apply the cut criterion for negation in the dense rational order.
**Formalization:** The result is a member of the same internal carrier. -/
theorem realOrdinalNeg_mem {x : V} (hx : x ∈ˢ realOrdinalSet) :
    realOrdinalNeg x ∈ˢ realOrdinalSet :=
  mem_dedekindCuts.mpr (realOrdinalNeg_isCut rationalOrdinalDenseOrder rationalOrdinalNoEndpoints
    (mem_dedekindCuts.mp hx))

/-- **Source:** Jech, Chapter 4, real additive laws, pp. 37–39.
**Statement:** Addition of ordinal rational cuts commutes.
**Proof:** Exchange the rational summands and commute their sum.
**Formalization:** The equality holds for the bounded operation on arbitrary input sets. -/
theorem realOrdinalAdd_comm (x y : V) : realOrdinalAdd x y = realOrdinalAdd y x := by
  apply cutSubset_antisymm <;> intro p hp
  all_goals
    obtain ⟨a, ha, hax, b, hb, hby, rfl⟩ := mem_realOrdinalAdd.mp hp
    exact mem_realOrdinalAdd.mpr ⟨b, hb, hby, a, ha, hax, rationalOrdinalAdd_comm ha hb⟩

/-- **Source:** Jech, Chapter 4, real additive laws, pp. 37–39.
**Statement:** Addition of ordinal rational cuts associates.
**Proof:** Regroup the three ordinal rational witnesses using the rational addition law.
**Formalization:** The equality is between actual sets of rational witnesses. -/
theorem realOrdinalAdd_assoc (x y z : V) :
    realOrdinalAdd (realOrdinalAdd x y) z = realOrdinalAdd x (realOrdinalAdd y z) := by
  apply cutSubset_antisymm
  · intro q hq
    obtain ⟨ab, _, hab, c, hc, hcz, rfl⟩ := mem_realOrdinalAdd.mp hq
    obtain ⟨a, ha, hax, b, hb, hby, rfl⟩ := mem_realOrdinalAdd.mp hab
    exact mem_realOrdinalAdd.mpr ⟨a, ha, hax, add b c, rationalOrdinalAdd_mem hb hc,
      mem_realOrdinalAdd.mpr ⟨b, hb, hby, c, hc, hcz, rfl⟩, rationalOrdinalAdd_assoc ha hb hc⟩
  · intro q hq
    obtain ⟨a, ha, hax, bc, _, hbc, rfl⟩ := mem_realOrdinalAdd.mp hq
    obtain ⟨b, hb, hby, c, hc, hcz, rfl⟩ := mem_realOrdinalAdd.mp hbc
    exact mem_realOrdinalAdd.mpr ⟨add a b, rationalOrdinalAdd_mem ha hb,
      mem_realOrdinalAdd.mpr ⟨a, ha, hax, b, hb, hby, rfl⟩, c, hc, hcz,
      (rationalOrdinalAdd_assoc ha hb hc).symm⟩

/-- **Source:** Jech, Chapter 4, real additive identity, pp. 37–39.
**Statement:** Adding the ordinal real zero leaves a real unchanged.
**Proof:** A negative second summand moves a point down in the original cut.
For the reverse inclusion use rounding and the negative difference.
**Formalization:** Zero membership is compared in the ordinal rational order. -/
theorem realOrdinalAdd_zero {x : V} (hx : x ∈ˢ realOrdinalSet) : realOrdinalAdd x realOrdinalZero = x := by
  let hR := rationalOrdinalNativeOrderedField (V := V)
  have hX := mem_dedekindCuts.mp hx
  apply cutSubset_antisymm
  · intro p hp
    obtain ⟨a, ha, hax, b, hb, hbz, rfl⟩ := mem_realOrdinalAdd.mp hp
    have h := hR.add_lt_add_left hb hR.zero_mem ha (mem_principalCut.mp hbz).2
    rw [hR.add_zero ha] at h
    exact hX.downward _ (hR.add_closed ha hb) _ hax h
  · intro p hp
    obtain ⟨a, hax, hpa⟩ := hX.rounded p hp
    have ha := hX.subset _ hax
    have hpQ := hX.subset _ hp
    have hna := hR.neg_closed ha
    have h := hR.add_lt_add_left hpQ ha hna hpa
    rw [hR.neg_add_cancel ha] at h
    refine mem_realOrdinalAdd.mpr ⟨a, ha, hax, add (neg a) p, hR.add_closed hna hpQ,
      mem_principalCut.mpr ⟨hR.add_closed hna hpQ, h⟩, ?_⟩
    rw [← hR.add_assoc ha hna hpQ, rationalOrdinalAdd_neg ha, rationalOrdinalZero_add hpQ]

/-- **Source:** Jech, Chapter 4, real additive identity, pp. 37–39.
**Statement:** The ordinal real zero is a left additive identity.
**Proof:** Commute the terms and apply the right identity.
**Formalization:** Closure and equality refer to the internal real carrier. -/
theorem realOrdinalZero_add {x : V} (hx : x ∈ˢ realOrdinalSet) : realOrdinalAdd realOrdinalZero x = x := by
  rw [realOrdinalAdd_comm, realOrdinalAdd_zero hx]

private theorem ratNegNeg {p : V} (hp : p ∈ˢ Q) : neg (neg p) = p := by
  let hR := rationalOrdinalNativeOrderedField (V := V)
  have hn := hR.neg_closed hp
  calc
    neg (neg p) = add (neg (neg p)) rationalOrdinalZero := (hR.add_zero (hR.neg_closed hn)).symm
    _ = add (neg (neg p)) (add (neg p) p) := by rw [hR.neg_add_cancel hp]
    _ = p := by rw [← hR.add_assoc (hR.neg_closed hn) hn hp, hR.neg_add_cancel hn, rationalOrdinalZero_add hp]

private theorem ratNegZero : neg (rationalOrdinalZero : V) = rationalOrdinalZero := by
  rw [← rationalOrdinalAdd_zero (rationalOrdinalNeg_mem rationalOrdinalZero_mem),
    rationalOrdinalNeg_add rationalOrdinalZero_mem]

/-- **Source:** Jech, Chapter 4, real negation, pp. 37–39.
**Statement:** Negation takes the zero cut to itself.
**Proof:** The ordinal fraction zero is excluded from its principal cut.
Negatives of any excluded bounds are at most zero.
**Formalization:** The proof compares the members of two bounded sets. -/
theorem realOrdinalNeg_zero : realOrdinalNeg (realOrdinalZero : V) = realOrdinalZero := by
  let hR := rationalOrdinalNativeOrderedField (V := V)
  apply cutSubset_antisymm
  · intro p hp
    obtain ⟨hpQ, b, hb, hbz, hpb⟩ := mem_sep.mp hp
    rcases hR.trichotomy hb hR.zero_mem with h | rfl | h
    · exact False.elim (hbz (mem_principalCut.mpr ⟨hb, h⟩))
    · rw [ratNegZero] at hpb
      exact mem_principalCut.mpr ⟨hpQ, hpb⟩
    · have h' := rationalNeg_lt_neg hR.zero_mem hb h
      rw [ratNegZero] at h'
      exact mem_principalCut.mpr ⟨hpQ, hR.trans hpQ (hR.neg_closed hb) hR.zero_mem hpb h'⟩
  · intro p hp
    have ⟨hpQ, hpz⟩ := mem_principalCut.mp hp
    exact mem_sep.mpr ⟨hpQ, rationalOrdinalZero, hR.zero_mem,
      fun h => hR.irrefl hR.zero_mem (mem_principalCut.mp h).2, by rwa [ratNegZero]⟩

/-- **Source:** Jech, Chapter 4, real negation, pp. 37–39.
**Statement:** Applying ordinal real negation twice recovers the original cut.
**Proof:** In one direction an excluded rational would contradict the outer exclusion.
In the reverse direction use rounding and reversal of rational order.
**Formalization:** Both directions use rational witnesses inside the carrier. -/
theorem realOrdinalNeg_neg {x : V} (hx : x ∈ˢ realOrdinalSet) : realOrdinalNeg (realOrdinalNeg x) = x := by
  let hR := rationalOrdinalNativeOrderedField (V := V)
  have hX := mem_dedekindCuts.mp hx
  apply cutSubset_antisymm
  · intro p hp
    obtain ⟨hpQ, b, hb, hbn, hpb⟩ := mem_sep.mp hp
    apply Classical.byContradiction
    intro hpx
    have hn := rationalNeg_lt_neg hpQ (hR.neg_closed hb) hpb
    rw [ratNegNeg hb] at hn
    exact hbn (mem_sep.mpr ⟨hb, p, hpQ, hpx, hn⟩)
  · intro p hp
    obtain ⟨a, hax, hpa⟩ := hX.rounded p hp
    have ha := hX.subset _ hax
    refine mem_sep.mpr ⟨hX.subset _ hp, neg a, hR.neg_closed ha, ?_, by rwa [ratNegNeg ha]⟩
    intro h
    obtain ⟨_, b, hb, hbx, hab⟩ := mem_sep.mp h
    have hn := rationalNeg_lt_neg (hR.neg_closed ha) (hR.neg_closed hb) hab
    rw [ratNegNeg ha, ratNegNeg hb] at hn
    exact hbx (hX.downward _ hb _ hax hn)

/-- **Source:** Jech, Chapter 4, translation of real cuts, pp. 37–39.
**Statement:** Adding a common cut on the right preserves inclusion.
**Proof:** Reuse the same rational witnesses with the first membership enlarged.
**Formalization:** The non-strict order is actual set inclusion. -/
theorem realOrdinalAdd_mono_right {x y z : V} (hxy : x ⊆ˢ y) :
    realOrdinalAdd x z ⊆ˢ realOrdinalAdd y z := by
  intro p hp
  obtain ⟨a, ha, hax, b, hb, hbz, hp⟩ := mem_realOrdinalAdd.mp hp
  exact mem_realOrdinalAdd.mpr ⟨a, ha, hxy _ hax, b, hb, hbz, hp⟩

/-- **Source:** Jech, Chapter 4, order reversal by real negation, pp. 37–39.
**Statement:** Negation reverses inclusion of ordinal real cuts.
**Proof:** An excluded rational for a larger cut is excluded for the smaller cut.
**Formalization:** The proof uses inclusion directly on the lower cuts. -/
theorem realOrdinalNeg_mono {x y : V} (hxy : x ⊆ˢ y) : realOrdinalNeg y ⊆ˢ realOrdinalNeg x := by
  intro p hp
  obtain ⟨hpQ, b, hb, hby, hpb⟩ := mem_sep.mp hp
  exact mem_sep.mpr ⟨hpQ, b, hb, fun h => hby (hxy _ h), hpb⟩

/-- **Source:** Jech, Chapter 4, nonnegative real addition, pp. 37–39.
**Statement:** The sum of nonnegative ordinal real cuts is nonnegative.
**Proof:** Monotonicity makes the sum at least its second summand.
**Formalization:** Nonnegativity is inclusion of the zero cut. -/
theorem realOrdinalAdd_nonneg {x y : V} (_hx : x ∈ˢ realOrdinalSet) (hy : y ∈ˢ realOrdinalSet)
    (hxp : (realOrdinalZero : V) ⊆ˢ x) (hyp : (realOrdinalZero : V) ⊆ˢ y) :
    (realOrdinalZero : V) ⊆ˢ realOrdinalAdd x y := by
  have h := realOrdinalAdd_mono_right (z := y) hxp
  rw [realOrdinalZero_add hy] at h
  exact fun q hq => h q (hyp q hq)


/-- **Source:** Jech, Chapter 4, real additive inverses, pp. 37–39.
**Statement:** A cut and its negative add to the ordinal real zero.
**Proof:** A cut member lies below any excluded rational. Conversely,
take a step across the cut whose size is smaller than the shortfall
of the target point below zero.
**Formalization:** The approximation uses finite ordinal iteration on reduced rational codes. -/
theorem realOrdinalAdd_neg_cancel {x : V} (hx : x ∈ˢ realOrdinalSet) :
    realOrdinalAdd x (realOrdinalNeg x) = realOrdinalZero := by
  let hR := rationalOrdinalNativeOrderedField (V := V)
  have hX := mem_dedekindCuts.mp hx
  apply cutSubset_antisymm
  · intro p hp
    obtain ⟨a, ha, hax, b, hb, hbn, rfl⟩ := mem_realOrdinalAdd.mp hp
    obtain ⟨_, c, hc, hcx, hbc⟩ := mem_sep.mp hbn
    have hac := hX.lt_excluded hR.toIsLinearOrderOn hax hc hcx
    have h := rationalSum_lt_sum ha hc hb (hR.neg_closed hc) hac hbc
    rw [rationalOrdinalAdd_neg hc] at h
    exact mem_principalCut.mpr ⟨hR.add_closed ha hb, h⟩
  · intro p hp
    have ⟨hpQ, hp0⟩ := mem_principalCut.mp hp
    obtain ⟨r, hr, hpr, hr0⟩ := rationalOrdinalDenseOrder.between hpQ hR.zero_mem hp0
    let e := neg r
    have he := hR.neg_closed hr
    have he0 := rationalNeg_lt_neg hr hR.zero_mem hr0
    rw [ratNegZero] at he0
    obtain ⟨a, ha, hax, hax'⟩ := realOrdinal_cut_step hX he he0
    have hna := hR.neg_closed ha
    have hae := hR.add_closed ha he
    let b := add (neg a) p
    have hb := hR.add_closed hna hpQ
    have hsum := hR.add_lt_add_left hpQ hr he hpr
    rw [hR.neg_add_cancel hr] at hsum
    have hab : add a b = p := by
      unfold b
      rw [← hR.add_assoc ha hna hpQ, rationalOrdinalAdd_neg ha, rationalOrdinalZero_add hpQ]
    have hb' : lt b (neg (add a e)) := by
      apply (rationalOrdinalAdd_lt_add_left_iff hb (hR.neg_closed hae) hae).mp
      rw [rationalOrdinalAdd_neg hae, hR.add_comm ha he, hR.add_assoc he ha hb, hab]
      exact hsum
    have hbn : b ∈ˢ realOrdinalNeg x := mem_sep.mpr ⟨hb, add a e, hae, hax', hb'⟩
    exact mem_realOrdinalAdd.mpr ⟨a, ha, hax, b, hb, hbn, hab.symm⟩

/-- **Source:** Jech, Chapter 4, real additive inverses, pp. 37–39.
**Statement:** A negative ordinal real plus the original real is zero.
**Proof:** Commute the proved inverse equality.
**Formalization:** The operands are the actual cuts. -/
theorem realOrdinalNeg_add_cancel {x : V} (hx : x ∈ˢ realOrdinalSet) :
    realOrdinalAdd (realOrdinalNeg x) x = realOrdinalZero := by
  rw [realOrdinalAdd_comm, realOrdinalAdd_neg_cancel hx]

/-- **Source:** Jech, Chapter 4, real cancellation, pp. 37–39.
**Statement:** A common right summand cancels from an equality of real sums.
**Proof:** Add its negative to both sides and use associativity and identity.
**Formalization:** The resulting equality is of internal cuts. -/
theorem realOrdinalAdd_right_cancel {x y z : V} (hx : x ∈ˢ realOrdinalSet) (hy : y ∈ˢ realOrdinalSet)
    (hz : z ∈ˢ realOrdinalSet) (he : realOrdinalAdd x z = realOrdinalAdd y z) : x = y := by
  have h := congrArg (fun a => realOrdinalAdd a (realOrdinalNeg z)) he
  rw [realOrdinalAdd_assoc, realOrdinalAdd_assoc, realOrdinalAdd_neg_cancel hz,
    realOrdinalAdd_zero hx, realOrdinalAdd_zero hy] at h
  exact h

/-- **Source:** Jech, Chapter 4, real translation, pp. 37–39.
**Statement:** Adding a common ordinal real reflects and preserves inclusion.
**Proof:** To reflect inclusion, add the negative of the common summand.
**Formalization:** Inclusion is the non-strict order on the actual cuts. -/
theorem realOrdinalAdd_subset_iff {x y z : V} (hx : x ∈ˢ realOrdinalSet)
    (hy : y ∈ˢ realOrdinalSet) (hz : z ∈ˢ realOrdinalSet) :
    realOrdinalAdd x z ⊆ˢ realOrdinalAdd y z ↔ x ⊆ˢ y := by
  constructor
  · intro h
    have h' := realOrdinalAdd_mono_right (z := realOrdinalNeg z) h
    rw [realOrdinalAdd_assoc, realOrdinalAdd_assoc, realOrdinalAdd_neg_cancel hz,
      realOrdinalAdd_zero hx, realOrdinalAdd_zero hy] at h'
    exact h'
  · exact realOrdinalAdd_mono_right

/-- **Source:** Jech, Chapter 4, strict real translation, pp. 37–39.
**Statement:** Adding a common real on the left preserves proper cut inclusion.
**Proof:** Monotonicity gives inclusion and cancellation rules out equality.
**Formalization:** The strict order is proper inclusion of lower cuts. -/
theorem realOrdinalAdd_lt_add_left {x y z : V} (hx : x ∈ˢ realOrdinalSet)
    (hy : y ∈ˢ realOrdinalSet) (hz : z ∈ˢ realOrdinalSet) (hxy : CutLT x y) :
    CutLT (realOrdinalAdd z x) (realOrdinalAdd z y) := by
  rw [realOrdinalAdd_comm z x, realOrdinalAdd_comm z y]
  exact ⟨realOrdinalAdd_mono_right hxy.1, fun h => hxy.2 (realOrdinalAdd_right_cancel hx hy hz h)⟩

private theorem realOrdinalAdd_add_add (a b c d : V) :
    realOrdinalAdd (realOrdinalAdd a b) (realOrdinalAdd c d) =
      realOrdinalAdd (realOrdinalAdd a c) (realOrdinalAdd b d) := by
  rw [realOrdinalAdd_assoc, ← realOrdinalAdd_assoc b c d, realOrdinalAdd_comm b c,
    realOrdinalAdd_assoc c b d, ← realOrdinalAdd_assoc]

/-- **Source:** Jech, Chapter 4, negation of a real sum, pp. 37–39.
**Statement:** The negative of a real sum is the sum of the negative cuts.
**Proof:** Both candidates cancel the original sum.
**Formalization:** The equality uses the additive group laws of ordinal rational cuts. -/
theorem realOrdinalNeg_add {x y : V} (hx : x ∈ˢ realOrdinalSet) (hy : y ∈ˢ realOrdinalSet) :
    realOrdinalNeg (realOrdinalAdd x y) = realOrdinalAdd (realOrdinalNeg x) (realOrdinalNeg y) := by
  have hxy := realOrdinalAdd_mem hx hy
  apply realOrdinalAdd_right_cancel (realOrdinalNeg_mem hxy)
    (realOrdinalAdd_mem (realOrdinalNeg_mem hx) (realOrdinalNeg_mem hy)) hxy
  rw [realOrdinalNeg_add_cancel hxy, realOrdinalAdd_add_add,
    realOrdinalNeg_add_cancel hx, realOrdinalNeg_add_cancel hy, realOrdinalAdd_zero realOrdinalZero_mem]

/-- **Source:** Jech, Chapter 4, order reversal by real negation, pp. 37–39.
**Statement:** Negation reverses the strict order on the ordinal real cuts.
**Proof:** Inclusion reverses, and double negation rules out equality.
**Formalization:** The order compares the lower cuts by proper inclusion. -/
theorem realOrdinalNeg_lt {x y : V} (hx : x ∈ˢ realOrdinalSet) (hy : y ∈ˢ realOrdinalSet)
    (hxy : CutLT x y) : CutLT (realOrdinalNeg y) (realOrdinalNeg x) := by
  refine ⟨realOrdinalNeg_mono hxy.1, ?_⟩
  intro he
  have h := congrArg (realOrdinalNeg (V := V)) he
  rw [realOrdinalNeg_neg hy, realOrdinalNeg_neg hx] at h
  exact hxy.2 h.symm

end Jech.Chapter04
