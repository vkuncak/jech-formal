import Jech.Chapter04.RealOrdinalCuts
import Jech.Chapter04.RationalOrdinalOrderedField
import Jech.Chapter04.Reals

/-!
# Comparing the two rational cut constructions

The ordinal rational order agrees with the previous rational order on
their common carrier. This identifies all the lower cuts and also
identifies the principal cut, sum and negative constructions.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem ordinalCut_iff (C : V) :
    IsDedekindCut RationalOrdinalLT (rationalOrdinalSet : V) C ↔ IsDedekindCut RationalLT rationalSet C := by
  rw [rationalOrdinalSet_eq_rationalSet]
  constructor
  · intro h
    refine ⟨h.subset, h.inhabited, h.excluded, ?_, ?_⟩
    · intro a ha b hb hab
      exact h.downward a ha b hb ((rationalOrdinalLT_iff ha (h.subset _ hb)).mpr hab)
    · intro a ha
      obtain ⟨b, hb, hab⟩ := h.rounded a ha
      exact ⟨b, hb, (rationalOrdinalLT_iff (h.subset _ ha) (h.subset _ hb)).mp hab⟩
  · intro h
    refine ⟨h.subset, h.inhabited, h.excluded, ?_, ?_⟩
    · intro a ha b hb hab
      exact h.downward a ha b hb ((rationalOrdinalLT_iff ha (h.subset _ hb)).mp hab)
    · intro a ha
      obtain ⟨b, hb, hab⟩ := h.rounded a ha
      exact ⟨b, hb, (rationalOrdinalLT_iff (h.subset _ ha) (h.subset _ hb)).mpr hab⟩

/-- **Source:** Jech, Chapter 4, Dedekind completion, pp. 37–39.
**Statement:** The ordinal rational cuts are exactly the earlier real
cuts. **Proof:** Transfer downward closure and roundedness through the
rational order comparison. **Formalization:** The conclusion is equality
of the two internal carriers. -/
theorem realOrdinalSet_eq_realSet : (realOrdinalSet : V) = realSet := by
  apply ext
  intro C
  rw [realOrdinalSet, mem_dedekindCuts, mem_realSet]
  exact ordinalCut_iff C

/-- **Source:** Jech, Chapter 4, Dedekind completion, pp. 37–39.
**Statement:** Each ordinal rational principal cut equals the earlier
principal cut at the same rational. **Proof:** Compare membership in
the two lower sets through rational order agreement.
**Formalization:** The rational parameter is a member of the common carrier. -/
theorem rationalOrdinalReal_eq_rationalReal {q : V} (hq : q ∈ˢ (rationalSet : V)) :
    rationalOrdinalReal q = rationalReal q := by
  apply ext
  intro p
  rw [rationalOrdinalReal, principalCut, mem_initialSegment, rationalOrdinalSet_eq_rationalSet, mem_rationalReal]
  exact ⟨fun h => ⟨h.1, (rationalOrdinalLT_iff h.1 hq).mp h.2⟩,
    fun h => ⟨h.1, (rationalOrdinalLT_iff h.1 hq).mpr h.2⟩⟩

/-- **Source:** Jech, Chapter 4, real additive identity, pp. 37–39.
**Statement:** The ordinal zero cut agrees with the earlier zero cut.
**Proof:** Both are principal cuts of the same rational zero.
**Formalization:** The equality concerns the full cuts. -/
theorem realOrdinalZero_eq : (realOrdinalZero : V) = realZero :=
  rationalOrdinalReal_eq_rationalReal (rationalCode_mem 0)

/-- **Source:** Jech, Chapter 4, real multiplicative identity, pp. 37–39.
**Statement:** The ordinal unit cut agrees with the earlier unit cut.
**Proof:** Both are principal cuts of the same rational one.
**Formalization:** The equality concerns the full cuts. -/
theorem realOrdinalOne_eq : (realOrdinalOne : V) = realOne :=
  rationalOrdinalReal_eq_rationalReal (rationalCode_mem 1)

/-- **Source:** Jech, Chapter 4, arithmetic of real cuts, pp. 37–39.
**Statement:** The ordinal sum cut equals the earlier sum cut.
**Proof:** Rational sum comparison transfers both membership formulas.
**Formalization:** No carrier assumption on the two operands is needed
for this equality of separated subsets. -/
theorem realOrdinalAdd_eq (x y : V) : realOrdinalAdd x y = realAdd x y := by
  apply ext
  intro q
  constructor
  · intro hq
    obtain ⟨a, ha, hax, b, hb, hby, rfl⟩ := mem_realOrdinalAdd.mp hq
    rw [rationalOrdinalSet_eq_rationalSet] at ha hb
    obtain ⟨p, rfl⟩ := mem_rationalSet.mp ha
    obtain ⟨r, rfl⟩ := mem_rationalSet.mp hb
    rw [rationalOrdinalAdd_code]
    exact mem_realAdd.mpr ⟨p, r, hax, hby, rfl⟩
  · intro hq
    have hqR : q ∈ˢ (rationalSet : V) := (mem_sep.mp hq).1
    obtain ⟨q, rfl⟩ := mem_rationalSet.mp hqR
    obtain ⟨p, r, hpx, hry, he⟩ := mem_realAdd.mp hq
    apply mem_realOrdinalAdd.mpr
    rw [rationalOrdinalSet_eq_rationalSet]
    exact ⟨rationalCode p, rationalCode_mem p, hpx, rationalCode r, rationalCode_mem r, hry,
      (congrArg rationalCode he).trans (rationalOrdinalAdd_code p r).symm⟩

/-- **Source:** Jech, Chapter 4, arithmetic of real cuts, pp. 37–39.
**Statement:** The ordinal negative cut equals the earlier negative cut.
**Proof:** Transfer membership through rational negation and strict
order comparison. **Formalization:** The comparison holds for every
input set and preserves the exact rational lower bound. -/
theorem realOrdinalNeg_eq (x : V) : realOrdinalNeg x = realNeg x := by
  apply ext
  intro q
  constructor
  · intro hq
    obtain ⟨hqR, b, hbR, hbx, hb⟩ := mem_sep.mp hq
    rw [rationalOrdinalSet_eq_rationalSet] at hqR hbR
    obtain ⟨p, rfl⟩ := mem_rationalSet.mp hqR
    obtain ⟨r, rfl⟩ := mem_rationalSet.mp hbR
    rw [rationalOrdinalNeg_code] at hb
    exact mem_realNeg.mpr ⟨r, hbx, (rationalCode_lt_iff p (-r)).mp
      ((rationalOrdinalLT_iff (rationalCode_mem p) (rationalCode_mem (-r))).mp hb)⟩
  · intro hq
    have hqR : q ∈ˢ (rationalSet : V) := (mem_sep.mp hq).1
    obtain ⟨p, rfl⟩ := mem_rationalSet.mp hqR
    obtain ⟨r, hrx, hpr⟩ := mem_realNeg.mp hq
    apply mem_sep.mpr
    rw [rationalOrdinalSet_eq_rationalSet]
    refine ⟨rationalCode_mem p, rationalCode r, rationalCode_mem r, hrx, ?_⟩
    rw [rationalOrdinalNeg_code, rationalOrdinalLT_iff (rationalCode_mem p) (rationalCode_mem (-r)),
      rationalCode_lt_iff]
    exact hpr

end Jech.Chapter04
