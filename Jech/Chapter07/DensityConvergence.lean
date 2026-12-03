import Jech.Chapter07.DensityZero
import Jech.Chapter04.RealMetric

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
**Formalization:** Replacement forms the graph on omega; the decoding map is justified by the proved natural-numeral correspondence. -/
noncomputable def densitySequence (A : V) : V :=
  graph omega (fun n => realOfRat (densityRatio A (naturalValue n)))

/-- **Source:** Jech, Chapter 7, domain and codomain of the density sequence, p.74.
**Statement:** The density graph is a real-valued function on the internal omega.
**Proof:** Every term is a principal rational real.
**Formalization:** The domain equality and range inclusion are part of the existing function structure. -/
theorem densitySequence_function (A : V) :
    IsFunctionFrom (densitySequence A) omega realSet :=
  graph_isFunctionFrom (fun _ _ => realOfRat_mem _)

/-- **Source:** Jech, Chapter 7, exact terms of the density sequence, p.74.
**Statement:** At a numeral index, the graph evaluates to the corresponding rational proportion embedded in the reals.
**Proof:** Evaluate the Replacement graph and decode the numeral.
**Formalization:** Connects the external finite arithmetic description with actual internal graph evaluation. -/
theorem densitySequence_value (A : V) (n : Nat) :
    value (densitySequence A) (vnat n) = realOfRat (densityRatio A n) := by
  rw [densitySequence,value_graph_on _ _ (vnat_mem_omega n),naturalValue_vnat]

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

private theorem numeral_subset_of_le {m n : Nat} (h : m ≤ n) :
    (vnat m : V) ⊆ˢ vnat n := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_finiteOrdinal_iff.mp hx
  exact finiteOrdinal_mem_iff.mpr (Nat.lt_of_lt_of_le hi h)

/-- **Source:** Jech, Chapter 7, full limit condition in the density-zero example, p.74.
**Statement:** Density zero is equivalent to metric convergence of the actual density sequence to real zero.
**Proof:** A positive rational inside each positive real radius proves one direction; rational real radii prove the other.
**Formalization:** The right side uses every internal positive real radius and every sufficiently late internal natural index; the natural carrier bound is explicit. -/
theorem hasDensityZero_iff_metricConverges {A : V} (hA : A ⊆ˢ omega) :
    HasDensityZero A ↔ MetricConverges realMetric realSet (densitySequence A) realZero := by
  constructor
  · intro h
    refine ⟨densitySequence_function A,real_zero_one_mem.1,?_⟩
    intro e he hpos
    obtain ⟨q,hqe,hqpos⟩ := real_rat_rounded he ((real_pos_iff he).mp hpos)
    obtain ⟨N,_hN,hbound⟩ := h.2 q hqpos
    refine ⟨vnat N,vnat_mem_omega N,?_⟩
    intro n hn hNn
    obtain ⟨k,rfl⟩ := mem_omega_iff.mp hn
    have hNk : N ≤ k := vnat_cardinalLE_iff.mp (cardinalLE_of_subset hNn)
    rw [densitySequence_distance_zero]
    exact ((realOfRat_lt_iff _ _).mpr (hbound k hNk)).trans
      ((rationalReal_lt_real_iff (rationalCode_mem q) he).mpr hqe)
  · intro h
    refine ⟨hA,?_⟩
    intro e he
    obtain ⟨N,hN,hbound⟩ := h.2.2 (realOfRat e) (realOfRat_mem e)
      ((realOfRat_lt_iff 0 e).mpr he)
    obtain ⟨k,rfl⟩ := mem_omega_iff.mp hN
    refine ⟨k+1,by omega,?_⟩
    intro n hn
    have hh := hbound (vnat n) (vnat_mem_omega n) (numeral_subset_of_le (by omega : k ≤ n))
    rw [densitySequence_distance_zero,realOfRat_lt_iff] at hh
    exact hh

/-- **Source:** Jech, Chapter 7, exact mathematical meaning of density-ideal membership, p.74.
**Statement:** A natural subset belongs to the density-zero ideal exactly when its actual real-valued proportion sequence converges to zero.
**Proof:** Combine the ideal membership equivalence with the metric-limit bridge.
**Formalization:** The ideal theorem and the full real-limit interpretation refer to the same internal separated family. -/
theorem mem_densityZeroIdeal_iff_limit {A : V} (hA : A ⊆ˢ omega) :
    A ∈ˢ (densityZeroIdeal : V) ↔
      MetricConverges realMetric realSet (densitySequence A) realZero :=
  mem_densityZeroIdeal.trans (hasDensityZero_iff_metricConverges hA)

end Jech.Chapter07
