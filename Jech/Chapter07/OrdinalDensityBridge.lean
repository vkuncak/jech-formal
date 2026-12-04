import Jech.Chapter07.OrdinalDensityZero
import Jech.Chapter07.DensityZero
import Jech.Chapter04.RationalOrdinalReciprocalBridge

/-!
# Comparison with the numerical density condition

The ordinal count is the numeral of the earlier finite length.
Consequently both proportions encode the same rational number, and
the natural ordinal correspondence translates the tail tests in
either direction.
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, proportion in the density-zero example, p. 74.
**Statement:** At a numeral index the ordinal ratio equals the code for the previous ratio.
**Proof:** Compare the counts and transfer rational multiplication and reciprocal.
**Formalization:** The comparison is equality of reduced rational codes. -/
theorem ordinalDensityRatio_vnat (A : V) (n : Nat) :
    ordinalDensityRatio A (vnat n) = rationalCode (densityRatio A n) := by
  rw [ordinalDensityRatio, ordinalInitialCount_vnat,
    rationalOrdinalNat_eq (vnat_mem_omega (initialCount A n)), rationalOrdinalNat_eq (vnat_mem_omega n)]
  simp only [rationalNat, naturalValue_vnat, rationalOrdinalInv_code, rationalOrdinalMul_code]
  rfl

private theorem ordinalDensity_code_lt_code (p q : Rat) :
    RationalOrdinalLT (rationalCode p : V) (rationalCode q) ↔ p < q :=
  (rationalOrdinalLT_iff (rationalCode_mem p) (rationalCode_mem q)).trans (rationalCode_lt_iff p q)

private theorem ordinalDensity_numeral_subset (m n : Nat) :
    (vnat m : V) ⊆ˢ vnat n ↔ m ≤ n :=
  (natural_cardinalLE_iff_subset (vnat_mem_omega m) (vnat_mem_omega n)).symm.trans vnat_cardinalLE_iff

private theorem ordinalDensity_numeral_ne_zero (n : Nat) :
    (vnat n : V) ≠ empty ↔ 0 < n := by
  change (vnat n : V) ≠ vnat 0 ↔ 0 < n
  rw [ne_eq, finiteOrdinal_eq_iff]
  exact Nat.pos_iff_ne_zero.symm

/-- **Source:** Jech, Chapter 7, density-zero limit test, p. 74.
**Statement:** The ordinal and numerical density-zero tests are equivalent.
**Proof:** Transfer positive tolerances, indices, and ratio comparisons across the exact coding results.
**Formalization:** The ordinal test provides the internal presentation of the earlier predicate. -/
theorem hasOrdinalDensityZero_iff_hasDensityZero {A : V} : HasOrdinalDensityZero A ↔ HasDensityZero A := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro e he
    have hq : (rationalCode e : V) ∈ˢ rationalOrdinalSet :=
      (rationalOrdinalSet_eq_rationalSet (V := V)).symm ▸ rationalCode_mem e
    have hpos := (ordinalDensity_code_lt_code (V := V) 0 e).mpr he
    obtain ⟨N, hN, hN0, htail⟩ := h.2 (rationalCode e) hq hpos
    obtain ⟨k, rfl⟩ := mem_omega_iff.mp hN
    refine ⟨k, (ordinalDensity_numeral_ne_zero (V := V) k).mp hN0, ?_⟩
    intro n hkn
    have hb := htail (vnat n) (vnat_mem_omega n) ((ordinalDensity_numeral_subset k n).mpr hkn)
    rw [ordinalDensityRatio_vnat] at hb
    exact (ordinalDensity_code_lt_code _ _).mp hb
  · intro h
    refine ⟨h.1, ?_⟩
    intro e he he0
    have he' : e ∈ˢ rationalSet := (rationalOrdinalSet_eq_rationalSet (V := V)) ▸ he
    obtain ⟨q, rfl⟩ := mem_rationalSet.mp he'
    obtain ⟨N, hN, htail⟩ := h.2 q ((ordinalDensity_code_lt_code 0 q).mp he0)
    refine ⟨vnat N, vnat_mem_omega N, (ordinalDensity_numeral_ne_zero (V := V) N).mpr hN, ?_⟩
    intro n hn hNn
    obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
    rw [ordinalDensityRatio_vnat]
    exact (ordinalDensity_code_lt_code _ _).mpr (htail k ((ordinalDensity_numeral_subset N k).mp hNn))

/-- **Source:** Jech, Chapter 7, the density-zero ideal, p. 74.
**Statement:** The ordinal construction and the earlier density-zero ideal are the same set.
**Proof:** Their membership tests are equivalent for every subset of the natural carrier.
**Formalization:** Set extensionality identifies the two presentations. -/
theorem ordinalDensityZeroIdeal_eq : (ordinalDensityZeroIdeal : V) = densityZeroIdeal :=
  ext (fun _ => mem_ordinalDensityZeroIdeal.trans (hasOrdinalDensityZero_iff_hasDensityZero.trans
    mem_densityZeroIdeal.symm))

end Jech.Chapter07
