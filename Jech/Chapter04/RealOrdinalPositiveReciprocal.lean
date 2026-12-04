import Jech.Chapter04.RationalOrdinalOrderOperations
import Jech.Chapter04.RealOrdinalMultiplication

/-!
# Reciprocal of a positive ordinal rational cut

The reciprocals of positive excluded rational points bound the new lower
part from below. A positive member of the original cut has a reciprocal
above all of these reciprocals. The resulting lower subset is therefore
proper. Density of the ordinal rational order gives its roundedness.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, reciprocal of a positive rational cut, pp. 37–39.
**Statement:** The positive reciprocal lower subset contains every negative rational, hence contains the zero cut.
**Proof:** A member of the zero cut satisfies the negative clause of the construction.
**Formalization:** The comparison is inclusion of actual lower sets. -/
theorem realOrdinalPosInv_nonneg (x : V) : (realOrdinalZero : V) ⊆ˢ realOrdinalPosInv x := by
  intro q hq
  have h : q ∈ˢ rationalOrdinalSet ∧ RationalOrdinalLT q rationalOrdinalZero := mem_principalCut.mp hq
  exact mem_realOrdinalPosInv.mpr ⟨h.1, Or.inl h.2⟩

/-- **Source:** Jech, Chapter 4, reciprocal of a positive rational cut, pp. 37–39.
**Statement:** The reciprocal of a positive rational member of a cut is excluded from its positive reciprocal lower subset.
**Proof:** The member lies below every excluded rational, so its reciprocal is larger than their reciprocals.
It is positive and cannot enter through the negative clause.
**Formalization:** The contradiction uses the strict order of ordinal rational reciprocals. -/
theorem rationalOrdinalInv_not_mem_realOrdinalPosInv {x a : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (ha : a ∈ˢ rationalOrdinalSet) (ha0 : RationalOrdinalLT rationalOrdinalZero a) (hax : a ∈ˢ x) :
    ¬ rationalOrdinalInv a ∈ˢ realOrdinalPosInv x := by
  intro h
  obtain ⟨har, han | ⟨b, hb, hb0, hbx, hab⟩⟩ := mem_realOrdinalPosInv.mp h
  · exact rationalOrdinalLT_linearOrder.toIsStrictOrderOn.asymm
      rationalOrdinalZero_mem har (rationalOrdinalInv_pos ha ha0) han
  · have hba := (rationalOrdinalInv_lt_inv_iff hb ha hb0 ha0).mpr (realOrdinal_lt_excluded hx hax hb hbx)
    exact rationalOrdinalLT_linearOrder.toIsStrictOrderOn.asymm har (rationalOrdinalInv_mem hb) hab hba

/-- **Source:** Jech, Chapter 4, reciprocal of a positive rational cut, pp. 37–39.
**Statement:** Rational zero belongs to the positive reciprocal lower subset of a real cut.
**Proof:** The cut has a positive excluded rational and its reciprocal is positive.
**Formalization:** The excluded witness lies in the internal rational carrier. -/
theorem realOrdinalPosInv_contains_zero {x : V} (hx : x ∈ˢ (realOrdinalSet : V)) :
    rationalOrdinalZero ∈ˢ realOrdinalPosInv x := by
  obtain ⟨b, hb, hb0, hbx⟩ := realOrdinal_positive_excluded hx
  exact mem_realOrdinalPosInv.mpr ⟨rationalOrdinalZero_mem, Or.inr ⟨b, hb, hb0, hbx, rationalOrdinalInv_pos hb hb0⟩⟩

/-- **Source:** Jech, Chapter 4, reciprocal of a positive rational cut, pp. 37–39.
**Statement:** The positive reciprocal lower subset of a positive real is a Dedekind cut.
**Proof:** Rational zero belongs, and the reciprocal of a positive member is excluded.
The defining strict bounds give downward closure and roundedness by rational density.
**Formalization:** The verified cut is the subset separated from the ordinal rational carrier. -/
theorem realOrdinalPosInv_isCut {x : V} (hx : x ∈ˢ (realOrdinalSet : V)) (hp : CutLT realOrdinalZero x) :
    IsDedekindCut RationalOrdinalLT rationalOrdinalSet (realOrdinalPosInv x) where
  subset _ h := (mem_realOrdinalPosInv.mp h).1
  inhabited := ⟨rationalOrdinalZero, realOrdinalPosInv_contains_zero hx⟩
  excluded := by
    obtain ⟨a, ha, ha0, hax⟩ := realOrdinal_positive_member hx hp
    exact ⟨rationalOrdinalInv a, rationalOrdinalInv_mem ha, rationalOrdinalInv_not_mem_realOrdinalPosInv hx ha ha0 hax⟩
  downward q hq r hr hqr := by
    obtain ⟨hrr, hneg | ⟨b, hb, hb0, hbx, hrb⟩⟩ := mem_realOrdinalPosInv.mp hr
    · exact mem_realOrdinalPosInv.mpr ⟨hq, Or.inl
        (rationalOrdinalLT_linearOrder.trans hq hrr rationalOrdinalZero_mem hqr hneg)⟩
    · exact mem_realOrdinalPosInv.mpr ⟨hq, Or.inr ⟨b, hb, hb0, hbx,
        rationalOrdinalLT_linearOrder.trans hq hrr (rationalOrdinalInv_mem hb) hqr hrb⟩⟩
  rounded q hq := by
    obtain ⟨hqr, hneg | ⟨b, hb, hb0, hbx, hqb⟩⟩ := mem_realOrdinalPosInv.mp hq
    · obtain ⟨a, ha, hqa, ha0⟩ := rationalOrdinalDenseOrder.between hqr rationalOrdinalZero_mem hneg
      exact ⟨a, mem_realOrdinalPosInv.mpr ⟨ha, Or.inl ha0⟩, hqa⟩
    · obtain ⟨a, ha, hqa, hab⟩ := rationalOrdinalDenseOrder.between hqr (rationalOrdinalInv_mem hb) hqb
      exact ⟨a, mem_realOrdinalPosInv.mpr ⟨ha, Or.inr ⟨b, hb, hb0, hbx, hab⟩⟩, hqa⟩

/-- **Source:** Jech, Chapter 4, reciprocal of a positive rational cut, pp. 37–39.
**Statement:** The positive reciprocal of a positive ordinal real belongs to the ordinal real carrier.
**Proof:** Its lower set satisfies all the Dedekind cut conditions.
**Formalization:** The value is a member of the actual carrier of internal cuts. -/
theorem realOrdinalPosInv_mem_realOrdinalSet {x : V} (hx : x ∈ˢ (realOrdinalSet : V)) (hp : CutLT realOrdinalZero x) :
    realOrdinalPosInv x ∈ˢ (realOrdinalSet : V) := mem_dedekindCuts.mpr (realOrdinalPosInv_isCut hx hp)

/-- **Source:** Jech, Chapter 4, positive reciprocals, pp. 37–39.
**Statement:** The positive reciprocal lower subset of any ordinal real properly contains the zero cut.
**Proof:** Rational zero enters the reciprocal and is excluded from its own principal cut by irreflexivity.
**Formalization:** Proper inclusion expresses positivity for positive inputs, where the reciprocal is a cut. -/
theorem realOrdinalPosInv_pos {x : V} (hx : x ∈ˢ (realOrdinalSet : V)) : CutLT realOrdinalZero (realOrdinalPosInv x) := by
  refine ⟨realOrdinalPosInv_nonneg x, fun he => ?_⟩
  have hz : rationalOrdinalZero ∈ˢ (realOrdinalZero : V) := he.symm ▸ realOrdinalPosInv_contains_zero hx
  exact rationalOrdinalLT_linearOrder.irrefl rationalOrdinalZero_mem (mem_principalCut.mp hz).2

/-- **Source:** Jech, Chapter 4, order of positive reciprocals, pp. 37–39.
**Statement:** A strict comparison of positive ordinal real cuts reverses strictly under reciprocal.
**Proof:** From the difference of the inputs take a rational, then round upward in the larger cut.
The reciprocal of the rounded point lies below the reciprocal of the first, so it belongs
to the reciprocal of the smaller cut and is excluded from the other reciprocal.
**Formalization:** A rational member of the set difference proves proper inclusion. -/
theorem realOrdinalPosInv_lt_of_lt {x y : V} (hx : x ∈ˢ (realOrdinalSet : V)) (hy : y ∈ˢ realOrdinalSet)
    (hp : CutLT realOrdinalZero x) (hxy : CutLT x y) : CutLT (realOrdinalPosInv y) (realOrdinalPosInv x) := by
  have ⟨b, hby, hbx⟩ : ∃ b, b ∈ˢ y ∧ ¬ b ∈ˢ x := by
    classical
    apply Classical.byContradiction
    intro h
    exact hxy.2 (Subset.antisymm hxy.1 (fun b hb => Classical.byContradiction (fun h' => h ⟨b, hb, h'⟩)))
  have hyc := mem_dedekindCuts.mp hy
  have hb := hyc.subset _ hby
  have hb0 : RationalOrdinalLT rationalOrdinalZero b := by
    obtain ⟨a, ha, ha0, hax⟩ := realOrdinal_positive_member hx hp
    exact rationalOrdinalLT_linearOrder.trans rationalOrdinalZero_mem ha hb ha0 (realOrdinal_lt_excluded hx hax hb hbx)
  obtain ⟨c, hcy, hbc⟩ := hyc.rounded _ hby
  have hc := hyc.subset _ hcy
  have hc0 := rationalOrdinalLT_linearOrder.trans rationalOrdinalZero_mem hb hc hb0 hbc
  have hcx : rationalOrdinalInv c ∈ˢ realOrdinalPosInv x := mem_realOrdinalPosInv.mpr
    ⟨rationalOrdinalInv_mem hc, Or.inr ⟨b, hb, hb0, hbx, (rationalOrdinalInv_lt_inv_iff hc hb hc0 hb0).mpr hbc⟩⟩
  refine ⟨realOrdinalPosInv_antitone hxy.1, fun he => ?_⟩
  exact rationalOrdinalInv_not_mem_realOrdinalPosInv hy hc hc0 hcy (he.symm ▸ hcx)

end Jech.Chapter04
