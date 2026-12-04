import Jech.Chapter07.OrdinalDensityBridge
import Jech.Chapter04.RealOrdinalMetricBridge

/-!
# The density limit as convergence of an internal real sequence

## Connecting the numerical test to the real line

The proportion at each natural index is a rational number and hence a
point of the real line already constructed in Chapter 4. Put these
points into an actual function graph on $\omega$. The density-zero
condition is equivalent to convergence of this sequence to zero in the
usual real metric.

This connection verifies all parts of the notation
$\lim_{n\to\infty}|A\cap n|/n=0$: the finite numerator has a counting
bijection, the terms are real numbers in the internal carrier, the
sequence has the exact internal domain $\omega$, and the limiting test
quantifies over every positive real radius. The value at index zero is
irrelevant because all witnesses can be moved to positive tails.

<details class="proof" markdown="1">
<summary>Equivalence of rational tolerances and real metric convergence</summary>

Every proportion is nonnegative. Its distance from zero therefore equals
the proportion itself, after embedding it as a principal rational cut.

Suppose first that all positive rational tolerances eventually bound the
proportions. Given a positive real radius, roundedness of its lower cut
provides a positive rational strictly below it. The tail for that rational
is also a tail for the real radius. Conversely, apply metric convergence
to each positive rational radius considered as a real. The exact order
embedding recovers the rational inequality.

The proved numeral correspondence converts the tail indices in both
directions. No real is replaced by a rational: the smaller rational in
the forward proof is a witness inside the given real cut, and the final
statement still tests all positive real radii.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, nonnegative density proportions, p.74.
**Statement:** Every finite density ratio is nonnegative, including the totalized zero-index value.
**Proof:** The positive-index denominator has positive inverse; the zero numerator handles index zero.
**Formalization:** The arithmetic is performed in the established exact rational representation. -/
theorem densityRatio_nonneg (A : V) (n : Nat) : 0 ≤ densityRatio A n := by
  by_cases hn : n = 0
  · subst n
    rw [densityRatio,initialCount_zero,Rat.natCast_ofNat,Rat.div_def,Rat.zero_mul]
    exact Rat.le_refl
  · rw [densityRatio,Rat.div_def]
    exact Rat.mul_nonneg Rat.natCast_nonneg
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hn))))

/-- **Source:** Jech, Chapter 7, actual density sequence, p.74.
**Definition:** The density sequence graph sends each internal natural index to the real embedding of its finite proportion.
**Rationale:** This is the sequence whose limit occurs in the source definition.
**Formalization:** The sequence is the bounded graph of the ordinal ratio and its principal cut. -/
noncomputable def densitySequence (A : V) : V :=
  ordinalDensitySequence A

/-- **Source:** Jech, Chapter 7, domain and codomain of the density sequence, p.74.
**Statement:** The density graph is a real-valued function on the internal omega.
**Proof:** Every term is a principal rational real.
**Formalization:** The domain equality and range inclusion are part of the existing function structure. -/
theorem densitySequence_function (A : V) :
    IsFunctionFrom (densitySequence A) omega realSet :=
  (realOrdinalSet_eq_realSet (V := V)) ▸ ordinalDensitySequence_function A

/-- **Source:** Jech, Chapter 7, exact terms of the density sequence, p.74.
**Statement:** At a numeral index, the graph evaluates to the corresponding rational proportion embedded in the reals.
**Proof:** Evaluate the Replacement graph and decode the numeral.
**Formalization:** Connects the external finite arithmetic description with actual internal graph evaluation. -/
theorem densitySequence_value (A : V) (n : Nat) :
    value (densitySequence A) (vnat n) = realOfRat (densityRatio A n) := by
  rw [densitySequence, ordinalDensitySequence_value A (vnat_mem_omega n), ordinalDensityRatio_vnat]
  exact rationalOrdinalReal_eq_rationalReal (rationalCode_mem _)

/-- **Source:** Jech, Chapter 7, error from zero in the density limit, p.74.
**Statement:** The metric distance of a density term from zero equals the embedded proportion.
**Proof:** Subtracting zero preserves the real and its proved nonnegativity removes absolute value.
**Formalization:** The distance is evaluated in the constructed real metric graph. -/
theorem densitySequence_distance_zero (A : V) (n : Nat) :
    metricDistance realMetric (value (densitySequence A) (vnat n)) realZero =
      realOfRat (densityRatio A n) := by
  have hnon : (realZero : V) ⊆ˢ realOfRat (densityRatio A n) := by
    have h := densityRatio_nonneg A n
    by_cases hp : 0 < densityRatio A n
    · exact ((realOfRat_lt_iff 0 _).mpr hp).1
    · have he : densityRatio A n = 0 := by grind
      rw [he]
      exact Subset.refl _
  rw [densitySequence_value,metricDistance_realMetric (realOfRat_mem _) real_zero_one_mem.1,
    realDistance,realSub,realNeg_zero,realAdd_zero (realOfRat_mem _),realAbs_of_nonneg hnon]

private theorem ordinalDensityRatio_sign (A : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    ordinalDensityRatio A n = rationalOrdinalZero ∨
      RationalOrdinalLT rationalOrdinalZero (ordinalDensityRatio A n) := by
  let c := ordinalInitialCount A n
  have hc := (ordinalInitialCount_spec A hn).1
  have hq := rationalOrdinalNat_mem hc
  by_cases hn0 : n = empty
  · left
    unfold ordinalDensityRatio
    rw [hn0]
    change rationalOrdinalMul (rationalOrdinalNat (ordinalInitialCount A empty))
      (rationalOrdinalInv rationalOrdinalZero) = rationalOrdinalZero
    rw [rationalOrdinalInv_zero]
    exact rationalOrdinalMul_zero (rationalOrdinalNat_mem (ordinalInitialCount_spec A empty_mem_omega).1)
  by_cases hc0 : c = empty
  · left
    unfold ordinalDensityRatio
    change rationalOrdinalMul (rationalOrdinalNat c) (rationalOrdinalInv (rationalOrdinalNat n)) = rationalOrdinalZero
    rw [hc0]
    have hi := rationalOrdinalInv_mem (rationalOrdinalNat_mem hn)
    change rationalOrdinalMul rationalOrdinalZero (rationalOrdinalInv (rationalOrdinalNat n)) = rationalOrdinalZero
    rw [rationalOrdinalMul_comm rationalOrdinalZero_mem hi, rationalOrdinalMul_zero hi]
  · right
    have hp := (rationalOrdinalNat_order_iff empty_mem_omega hn).mpr
      ((ordinal_natural hn).zero_mem_iff.mpr hn0)
    have hcp := (rationalOrdinalNat_order_iff empty_mem_omega hc).mpr
      ((ordinal_natural hc).zero_mem_iff.mpr hc0)
    exact rationalOrdinalMul_pos hq (rationalOrdinalInv_mem (rationalOrdinalNat_mem hn)) hcp
      (rationalOrdinalInv_pos (rationalOrdinalNat_mem hn) hp)

/-- **Source:** Jech, Chapter 7, error from zero in the density limit, p. 74.
**Statement:** The ordinal real distance of an ordinal density term from zero equals the term itself.
**Proof:** The embedded ratio is nonnegative, so its absolute displacement from zero is itself.
**Formalization:** Distance is evaluated in the bounded ordinal real metric graph. -/
theorem ordinalDensitySequence_distance_zero (A : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    ordinalMetricDistance realOrdinalMetric (value (ordinalDensitySequence A) n) realOrdinalZero =
      rationalOrdinalReal (ordinalDensityRatio A n) := by
  have hq := ordinalDensityRatio_mem A hn
  have hr := rationalOrdinalReal_mem hq
  have hnon : (realOrdinalZero : V) ⊆ˢ rationalOrdinalReal (ordinalDensityRatio A n) := by
    rcases ordinalDensityRatio_sign A hn with h | h
    · rw [h]
      exact Subset.refl _
    · exact ((principalCut_order_iff rationalOrdinalLT_linearOrder rationalOrdinalZero_mem hq).mp h).1
  rw [ordinalDensitySequence_value A hn, realOrdinalDistance_eval hr realOrdinalZero_mem]
  unfold realOrdinalDistance realOrdinalSub
  rw [realOrdinalNeg_zero, realOrdinalAdd_zero hr, realOrdinalAbs_of_nonneg hnon]

/-- **Source:** Jech, Chapter 7, metric limit of the density sequence, p. 74.
**Statement:** Ordinal density zero is equivalent to metric convergence of the ordinal density sequence to zero.
**Proof:** Refine each positive cut radius by a positive rational principal cut.
For the converse test convergence at each such principal cut.
**Formalization:** The cuts, proportions, and indices belong to their actual set carriers. -/
theorem hasOrdinalDensityZero_iff_metricConverges {A : V} (hA : A ⊆ˢ omega) :
    HasOrdinalDensityZero A ↔ RealOrdinalMetricConverges realOrdinalMetric realOrdinalSet
      (ordinalDensitySequence A) realOrdinalZero := by
  constructor
  · intro h
    refine ⟨ordinalDensitySequence_function A, realOrdinalZero_mem, ?_⟩
    intro e he he0
    obtain ⟨r, hr, hrR, hr0, hre⟩ := realOrdinal_positive_principal_below he he0
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hr
    have hq0 := (principalCut_order_iff rationalOrdinalLT_linearOrder rationalOrdinalZero_mem hq).mpr hr0
    obtain ⟨N, hN, _, htail⟩ := h.2 q hq hq0
    refine ⟨N, hN, ?_⟩
    intro n hn hNn
    rw [ordinalDensitySequence_distance_zero A hn]
    have hp := ordinalDensityRatio_mem A hn
    have hb := (principalCut_order_iff rationalOrdinalLT_linearOrder hp hq).mp (htail n hn hNn)
    exact realOrdinalSet_complete.trans (rationalOrdinalReal_mem hp) hrR he hb hre
  · intro h
    refine ⟨hA, ?_⟩
    intro q hq hq0
    obtain ⟨N, hN, htail⟩ := h.2.2 (rationalOrdinalReal q) (rationalOrdinalReal_mem hq)
      ((principalCut_order_iff rationalOrdinalLT_linearOrder rationalOrdinalZero_mem hq).mp hq0)
    refine ⟨vsucc N, vsucc_mem_omega hN, vsucc_ne_empty N, ?_⟩
    intro n hn hNn
    have hsub : N ⊆ˢ vsucc N := fun _ hx => mem_vsucc.mpr (Or.inl hx)
    have hd := htail n hn (hsub.trans hNn)
    rw [ordinalDensitySequence_distance_zero A hn] at hd
    exact (principalCut_order_iff rationalOrdinalLT_linearOrder (ordinalDensityRatio_mem A hn) hq).mpr hd

/-- **Source:** Jech, Chapter 7, full limit condition in the density-zero example, p.74.
**Statement:** The earlier density-zero test is equivalent to convergence in the usual real metric.
**Proof:** Compare the density predicates and the real metric graphs, then apply the ordinal convergence theorem.
**Formalization:** The original sequence and limit notation describe the same internal graphs and cut. -/
theorem hasDensityZero_iff_metricConverges {A : V} (hA : A ⊆ˢ omega) :
    HasDensityZero A ↔ MetricConverges realMetric realSet (densitySequence A) realZero := by
  rw [← realOrdinalMetric_eq, ← realOrdinalSet_eq_realSet, ← realOrdinalZero_eq]
  exact hasOrdinalDensityZero_iff_hasDensityZero.symm.trans
    ((hasOrdinalDensityZero_iff_metricConverges hA).trans realOrdinalMetricConverges_iff)

/-- **Source:** Jech, Chapter 7, exact mathematical meaning of density-ideal membership, p.74.
**Statement:** A natural subset belongs to the density-zero ideal exactly when its actual real-valued proportion sequence converges to zero.
**Proof:** Combine the ideal membership equivalence with the metric-limit bridge.
**Formalization:** The ideal theorem and the full real-limit interpretation refer to the same internal separated family. -/
theorem mem_densityZeroIdeal_iff_limit {A : V} (hA : A ⊆ˢ omega) :
    A ∈ˢ (densityZeroIdeal : V) ↔
      MetricConverges realMetric realSet (densitySequence A) realZero :=
  mem_densityZeroIdeal.trans (hasDensityZero_iff_metricConverges hA)

end Jech.Chapter07
