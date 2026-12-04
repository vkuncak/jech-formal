import Jech.Chapter04.DyadicOrdinalRadii
import Jech.Chapter04.RationalOrdinalOrderOperations
import Jech.Chapter04.RealOrdinalCuts

/-!
# A positive rational step across a cut

A reduced fraction lies below a natural rational numeral. Starting from
a rational in a cut, finitely many additions of any positive rational
step therefore pass an excluded rational. Inducting on the internal
natural stage finds consecutive points on opposite sides of the cut.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem taggedFinite_mem {n : V} (hn : n ∈ˢ (omega : V)) : sumLeft n ∈ˢ (integerSet : V) :=
  mem_cardinalSumCarrier.mpr (Or.inl ⟨n, hn, rfl⟩)

private theorem ordinalInt_mul_tagged {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    integerOrdinalMul (sumLeft a) (sumLeft b) = sumLeft (ordinalMul a b) := by
  simp only [integerOrdinalMul, (integerOrdinalParts_left a).1, (integerOrdinalParts_left a).2,
    (integerOrdinalParts_left b).1, (integerOrdinalParts_left b).2, ordinalMul_zero,
    ordinalMul_zero_left (ordinal_natural hb), ordinalAdd_zero]
  exact integerOfOrdinalDifference_zero_right (ordinalMul_mem_omega ha hb)

/-- **Source:** Jech, Chapter 4, the Archimedean property of the rational order, pp. 37–39.
**Statement:** Every reduced ordinal rational is strictly bounded above by a natural rational numeral.
**Proof:** Take the successor of its positive numerator magnitude. Multiplying this bound by the positive denominator cannot decrease it.
**Formalization:** The numeral and denominator are finite ordinals in the internal omega. -/
theorem rationalOrdinal_archimedean {p : V} (hp : p ∈ˢ (rationalOrdinalSet : V)) :
    ∃ n, n ∈ˢ (omega : V) ∧ RationalOrdinalLT p (rationalOrdinalNat n) := by
  obtain ⟨a, _, b, _, rfl⟩ := mem_prod.mp (mem_sep.mp hp).1
  obtain ⟨ha, hb, hb0, _⟩ := kpair_mem_rationalOrdinalSet.mp hp
  let n := vsucc (integerPositiveOrdinal a)
  have hn := vsucc_mem_omega (integerOrdinalParts_mem ha).1
  have hbn := ordinal_natural hb
  have hnn := ordinal_natural hn
  have hOneSub : vsucc empty ⊆ˢ b := by
    intro t ht
    rcases mem_vsucc.mp ht with ht | rfl
    · exact (not_mem_empty t ht).elim
    · exact hbn.zero_mem_iff.mpr hb0
  have hnsub : n ⊆ˢ ordinalMul n b := by
    have h := ordinalMul_mono_right hnn (ordinal_empty (V := V)).succ hbn hOneSub
    rwa [ordinalMul_one hnn] at h
  refine ⟨n, hn, ?_⟩
  rw [RationalOrdinalLT, rationalOrdinalNat, pairFirst_kpair, pairFirst_kpair,
    pairSecond_kpair, pairSecond_kpair, integerOrdinalMul_one ha, ordinalInt_mul_tagged hn hb,
    IntegerOrdinalLT, (integerOrdinalParts_left _).1, (integerOrdinalParts_left _).2, ordinalAdd_zero]
  have hprod := ordinal_mul hnn hbn
  exact ordinalAdd_left_subset hprod (ordinal_natural (integerOrdinalParts_mem ha).2) _
    (hnsub _ (self_mem_vsucc _))

private theorem rationalOrdinalAdd_mul_local {a b c : V} (ha : a ∈ˢ (rationalOrdinalSet : V))
    (hb : b ∈ˢ rationalOrdinalSet) (hc : c ∈ˢ rationalOrdinalSet) :
    rationalOrdinalMul (rationalOrdinalAdd a b) c =
      rationalOrdinalAdd (rationalOrdinalMul a c) (rationalOrdinalMul b c) := by
  rw [rationalOrdinalMul_comm (rationalOrdinalAdd_mem ha hb) hc, rationalOrdinalMul_add hc ha hb,
    rationalOrdinalMul_comm hc ha, rationalOrdinalMul_comm hc hb]

/-- **Source:** Jech, Chapter 4, arithmetic of rational cuts, pp. 37–39.
**Statement:** Every positive ordinal rational step crosses a cut between some member and its translate by that step.
**Proof:** A sufficiently large natural multiple carries an initial member above an excluded rational. Internal natural induction finds a crossing.
**Formalization:** The progression uses the ordinal rational field and the natural induction theorem on omega. -/
theorem realOrdinal_cut_step {x e : V} (hx : IsDedekindCut RationalOrdinalLT (rationalOrdinalSet : V) x)
    (he : e ∈ˢ rationalOrdinalSet) (he0 : RationalOrdinalLT rationalOrdinalZero e) :
    ∃ a, a ∈ˢ rationalOrdinalSet ∧ a ∈ˢ x ∧ ¬ rationalOrdinalAdd a e ∈ˢ x := by
  classical
  obtain ⟨a, hax⟩ := hx.inhabited
  obtain ⟨b, hb, hbx⟩ := hx.excluded
  have ha := hx.subset _ hax
  have hna := rationalOrdinalNeg_mem ha
  have hi := rationalOrdinalInv_mem he
  have he_ne : e ≠ rationalOrdinalZero := fun h =>
    rationalOrdinalLT_linearOrder.irrefl rationalOrdinalZero_mem (h ▸ he0)
  let gap := rationalOrdinalAdd b (rationalOrdinalNeg a)
  have hgap : gap ∈ˢ rationalOrdinalSet := rationalOrdinalAdd_mem hb hna
  let q := rationalOrdinalMul gap (rationalOrdinalInv e)
  have hq : q ∈ˢ rationalOrdinalSet := rationalOrdinalMul_mem hgap hi
  obtain ⟨N, hN, hbound⟩ := rationalOrdinal_archimedean hq
  let f := fun n => rationalOrdinalAdd a (rationalOrdinalMul (rationalOrdinalNat n) e)
  have hf (n : V) (hn : n ∈ˢ (omega : V)) : f n ∈ˢ rationalOrdinalSet :=
    rationalOrdinalAdd_mem ha (rationalOrdinalMul_mem (rationalOrdinalNat_mem hn) he)
  have hqmul : rationalOrdinalMul q e = gap := by
    unfold q
    rw [rationalOrdinalMul_assoc hgap hi he, rationalOrdinalMul_comm hi he,
      rationalOrdinalMul_inv_cancel he he_ne, rationalOrdinalMul_one hgap]
  have hhigh := (rationalOrdinalMul_lt_mul_right_iff hq (rationalOrdinalNat_mem hN) he he0).mpr hbound
  rw [hqmul] at hhigh
  have hlast : RationalOrdinalLT b (f N) := by
    have h := (rationalOrdinalAdd_lt_add_left_iff hgap
      (rationalOrdinalMul_mem (rationalOrdinalNat_mem hN) he) ha).mpr hhigh
    unfold gap at h
    rw [rationalOrdinalAdd_comm hb hna, ← rationalOrdinalAdd_assoc ha hna hb,
      rationalOrdinalAdd_neg ha, rationalOrdinalZero_add hb] at h
    exact h
  have hstop : ¬ f N ∈ˢ x := fun h => hbx (hx.downward _ hb _ h hlast)
  have fzero : f empty = a := by
    change rationalOrdinalAdd a (rationalOrdinalMul rationalOrdinalZero e) = a
    rw [rationalOrdinalMul_comm rationalOrdinalZero_mem he, rationalOrdinalMul_zero he, rationalOrdinalAdd_zero ha]
  have fsucc (n : V) (hn : n ∈ˢ (omega : V)) : f (vsucc n) = rationalOrdinalAdd (f n) e := by
    have hnQ := rationalOrdinalNat_mem hn
    change rationalOrdinalAdd a (rationalOrdinalMul (rationalOrdinalNat (vsucc n)) e) =
      rationalOrdinalAdd (rationalOrdinalAdd a (rationalOrdinalMul (rationalOrdinalNat n) e)) e
    rw [rationalOrdinalNat_succ hn,
      show rationalOrdinalNat (vsucc (empty : V)) = rationalOrdinalOne from rfl,
      rationalOrdinalAdd_mul_local hnQ rationalOrdinalOne_mem he,
      rationalOrdinalOne_mul he, rationalOrdinalAdd_assoc ha (rationalOrdinalMul_mem hnQ he) he]
  refine natural_induction (fun n => (¬ f n ∈ˢ x) →
    ∃ c, c ∈ˢ rationalOrdinalSet ∧ c ∈ˢ x ∧ ¬ rationalOrdinalAdd c e ∈ˢ x) ?_ ?_ hN hstop
  · intro h
    exact (h (fzero.symm ▸ hax)).elim
  · intro n hn ih hnext
    by_cases h : f n ∈ˢ x
    · exact ⟨f n, hf n hn, h, fun he' => hnext ((fsucc n hn).symm ▸ he')⟩
    · exact ih h

end Jech.Chapter04
