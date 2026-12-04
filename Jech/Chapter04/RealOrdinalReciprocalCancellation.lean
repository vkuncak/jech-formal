import Jech.Chapter04.RealOrdinalCutStep
import Jech.Chapter04.RealOrdinalPositiveProducts

/-!
# Cancellation of the positive reciprocal of a cut

A positive rational in a cut is below every positive rational excluded
from it. After inverting an excluded rational, this bounds every
positive product witness by one.

Conversely, for a rational below one choose a positive step small
enough to cross the cut with a strict margin. If the crossing is
between the member $a$ and the excluded point $a+e$, the margin makes
the given rational smaller than $a/(a+e)$. Density gives a witness in
the reciprocal cut and hence a witness in the product.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

local notation "Q" => (rationalOrdinalSet : V)
local notation "zero" => (rationalOrdinalZero : V)
local notation "one" => (rationalOrdinalOne : V)
local notation "add" => @rationalOrdinalAdd V _
local notation "mul" => @rationalOrdinalMul V _
local notation "neg" => @rationalOrdinalNeg V _
local notation "inv" => @rationalOrdinalInv V _
local notation "lt" => @RationalOrdinalLT V _

private theorem rationalOrdinalLt_two_positive_bounds {b c : V} (hb : b ∈ˢ Q) (hc : c ∈ˢ Q)
    (hb0 : lt zero b) (hc0 : lt zero c) : ∃ e, e ∈ˢ Q ∧ lt zero e ∧ lt e b ∧ lt e c := by
  have hL := rationalOrdinalLT_linearOrder (V := V)
  rcases hL.trichotomy hb hc with hbc | he | hcb
  · obtain ⟨e, he, he0, heb⟩ := rationalOrdinalDenseOrder.between rationalOrdinalZero_mem hb hb0
    exact ⟨e, he, he0, heb, hL.trans he hb hc heb hbc⟩
  · subst c
    obtain ⟨e, he, he0, heb⟩ := rationalOrdinalDenseOrder.between rationalOrdinalZero_mem hb hb0
    exact ⟨e, he, he0, heb, heb⟩
  · obtain ⟨e, he, he0, hec⟩ := rationalOrdinalDenseOrder.between rationalOrdinalZero_mem hc hc0
    exact ⟨e, he, he0, hL.trans he hc hb hec hcb, hec⟩

private theorem rationalOrdinalPositive_ne_zero {b : V} (hb : lt zero b) : b ≠ zero :=
  fun h => rationalOrdinalLT_linearOrder.irrefl rationalOrdinalZero_mem (h ▸ hb)

private theorem rationalOrdinalRight_distrib {a b c : V} (ha : a ∈ˢ Q) (hb : b ∈ˢ Q) (hc : c ∈ˢ Q) :
    mul (add a b) c = add (mul a c) (mul b c) := by
  rw [rationalOrdinalMul_comm (rationalOrdinalAdd_mem ha hb) hc, rationalOrdinalMul_add hc ha hb,
    rationalOrdinalMul_comm hc ha, rationalOrdinalMul_comm hc hb]

private theorem positive_reciprocal_approximation {x q : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hx0 : CutLT realOrdinalZero x) (hq : q ∈ˢ Q) (hq1 : lt q one) :
    ∃ a u, a ∈ˢ Q ∧ u ∈ˢ Q ∧ lt zero a ∧ a ∈ˢ x ∧ lt zero u ∧ ¬ u ∈ˢ x ∧ lt q (mul a (inv u)) := by
  have hL := rationalOrdinalLT_linearOrder (V := V)
  obtain ⟨a0, ha0, ha00, ha0x⟩ := realOrdinal_positive_member hx hx0
  obtain ⟨b, hb, hb0, hba0⟩ := rationalOrdinalDenseOrder.between rationalOrdinalZero_mem ha0 ha00
  let k := add (neg b) a0
  have hnb := rationalOrdinalNeg_mem hb
  have hk : k ∈ˢ Q := rationalOrdinalAdd_mem hnb ha0
  have hk0 : lt zero k := by
    have h := (rationalOrdinalAdd_lt_add_left_iff hb ha0 hnb).mpr hba0
    rw [rationalOrdinalNeg_add hb] at h
    exact h
  let g := add (neg q) one
  have hnq := rationalOrdinalNeg_mem hq
  have hg : g ∈ˢ Q := rationalOrdinalAdd_mem hnq rationalOrdinalOne_mem
  have hg0 : lt zero g := by
    have h := (rationalOrdinalAdd_lt_add_left_iff hq rationalOrdinalOne_mem hnq).mpr hq1
    rw [rationalOrdinalNeg_add hq] at h
    exact h
  let t := mul g b
  have ht : t ∈ˢ Q := rationalOrdinalMul_mem hg hb
  have ht0 : lt zero t := rationalOrdinalMul_pos hg hb hg0 hb0
  obtain ⟨e, he, he0, hek, het⟩ := rationalOrdinalLt_two_positive_bounds hk ht hk0 ht0
  obtain ⟨a, ha, hax, hux⟩ := realOrdinal_cut_step (mem_dedekindCuts.mp hx) he he0
  let u := add a e
  have hu : u ∈ˢ Q := rationalOrdinalAdd_mem ha he
  have ha0u := realOrdinal_lt_excluded hx ha0x hu hux
  have huak : lt u (add a k) := (rationalOrdinalAdd_lt_add_left_iff he hk ha).mpr hek
  have hbak : add b k = a0 := by
    unfold k
    rw [← rationalOrdinalAdd_assoc hb hnb ha0, rationalOrdinalAdd_neg hb, rationalOrdinalZero_add ha0]
  have hba : lt b a := by
    have h := hL.trans ha0 hu (rationalOrdinalAdd_mem ha hk) ha0u huak
    rw [← hbak, rationalOrdinalAdd_comm hb hk, rationalOrdinalAdd_comm ha hk] at h
    exact (rationalOrdinalAdd_lt_add_left_iff hb ha hk).mp h
  have ha0' := hL.trans rationalOrdinalZero_mem hb ha hb0 hba
  have hu0 := hL.trans rationalOrdinalZero_mem ha0 hu ha00 ha0u
  have hgm := (rationalOrdinalMul_lt_mul_left_iff hb ha hg hg0).mpr hba
  have hega := hL.trans he ht (rationalOrdinalMul_mem hg ha) het hgm
  have hqmul := (rationalOrdinalMul_lt_mul_right_iff hq rationalOrdinalOne_mem he he0).mpr hq1
  rw [rationalOrdinalOne_mul he] at hqmul
  have hterm := hL.trans (rationalOrdinalMul_mem hq he) he (rationalOrdinalMul_mem hg ha) hqmul hega
  have hqg : add q g = one := by
    unfold g
    rw [← rationalOrdinalAdd_assoc hq hnq rationalOrdinalOne_mem, rationalOrdinalAdd_neg hq,
      rationalOrdinalZero_add rationalOrdinalOne_mem]
  have hmargin := (rationalOrdinalAdd_lt_add_left_iff (rationalOrdinalMul_mem hq he)
    (rationalOrdinalMul_mem hg ha) (rationalOrdinalMul_mem hq ha)).mpr hterm
  rw [← rationalOrdinalMul_add hq ha he, ← rationalOrdinalRight_distrib hq hg ha, hqg,
    rationalOrdinalOne_mul ha] at hmargin
  have hi := rationalOrdinalInv_mem hu
  have hgoal : lt q (mul a (inv u)) := by
    apply (rationalOrdinalMul_lt_mul_right_iff hq (rationalOrdinalMul_mem ha hi) hu hu0).mp
    rw [rationalOrdinalMul_assoc ha hi hu, rationalOrdinalMul_comm hi hu,
      rationalOrdinalMul_inv_cancel hu (rationalOrdinalPositive_ne_zero hu0), rationalOrdinalMul_one ha]
    exact hmargin
  exact ⟨a, u, ha, hu, ha0', hax, hu0, hux, hgoal⟩

/-- **Source:** Jech, Chapter 4, multiplicative inverse construction, pp. 37–39.
**Statement:** A positive ordinal real cut multiplied by its positive reciprocal gives the real unit cut.
**Proof:** Lower and excluded rational witnesses bound every product member below one. The cut-crossing approximation gives a reciprocal witness for every rational below one.
**Formalization:** The product, reciprocal, interpolation and both inclusions use the internal ordinal rational carrier. -/
theorem realOrdinalPosMul_inv_cancel {x : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hx0 : CutLT realOrdinalZero x) : realOrdinalPosMul x (realOrdinalPosInv x) = realOrdinalOne := by
  apply ext
  intro q
  change (q ∈ˢ realOrdinalPosMul x (realOrdinalPosInv x)) ↔
    q ∈ˢ principalCut RationalOrdinalLT rationalOrdinalSet one
  rw [mem_realOrdinalPosMul, mem_principalCut]
  have hL := rationalOrdinalLT_linearOrder (V := V)
  constructor
  · rintro ⟨hq, hneg | ⟨a, b, ha, hb, ha0, hax, hb0, hbi, hqab⟩⟩
    · exact ⟨hq, hL.trans hq rationalOrdinalZero_mem rationalOrdinalOne_mem hneg rationalOrdinalZero_lt_one⟩
    rcases (mem_realOrdinalPosInv.mp hbi).2 with hneg | ⟨c, hc, hc0, hcx, hbc⟩
    · exact (hL.toIsStrictOrderOn.asymm hb rationalOrdinalZero_mem hneg hb0).elim
    have hac := realOrdinal_lt_excluded hx hax hc hcx
    have hi := rationalOrdinalInv_mem hc
    have hi0 := rationalOrdinalInv_pos hc hc0
    have hstep1 := (rationalOrdinalMul_lt_mul_left_iff hb hi ha ha0).mpr hbc
    have hstep2 := (rationalOrdinalMul_lt_mul_right_iff ha hc hi hi0).mpr hac
    rw [rationalOrdinalMul_inv_cancel hc (rationalOrdinalPositive_ne_zero hc0)] at hstep2
    exact ⟨hq, hL.trans hq (rationalOrdinalMul_mem ha hb) rationalOrdinalOne_mem hqab
      (hL.trans (rationalOrdinalMul_mem ha hb) (rationalOrdinalMul_mem ha hi)
        rationalOrdinalOne_mem hstep1 hstep2)⟩
  · rintro ⟨hq, hq1⟩
    classical
    by_cases hneg : lt q zero
    · exact ⟨hq, Or.inl hneg⟩
    obtain ⟨a, u, ha, hu, ha0, hax, hu0, hux, h⟩ := positive_reciprocal_approximation hx hx0 hq hq1
    have hi := rationalOrdinalInv_mem hu
    have hi0 := rationalOrdinalInv_pos hu hu0
    obtain ⟨b, hb, hb0, hbupper, hqb⟩ := exists_rationalOrdinal_scaled_between ha hi hq ha0 hi0 h
    have hbi : b ∈ˢ realOrdinalPosInv x :=
      mem_realOrdinalPosInv.mpr ⟨hb, Or.inr ⟨u, hu, hu0, hux, hbupper⟩⟩
    exact ⟨hq, Or.inr ⟨a, b, ha, hb, ha0, hax, hb0, hbi, hqb⟩⟩

end Jech.Chapter04
