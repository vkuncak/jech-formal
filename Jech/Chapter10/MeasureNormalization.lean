import Jech.Chapter10.MeasureRestrictions
import Jech.Chapter10.PositiveSeriesScaling

/-!
# Normalizing a positive finite measure

## Total mass one is a construction

A restriction to $A\subseteq S$ has total mass $\mu(A)$. If this
mass is positive, multiply every restricted value by $1/\mu(A)$.
The result has total mass one:

$$\widehat\mu(B)=\frac{1}{\mu(A)}\mu(B)
  \qquad(B\subseteq A).$$

This is the normalization needed in (10.9). It changes the numerical
scale but leaves the null subsets unchanged. Consequently null
singletons remain null. Normalization is meaningful only after two
conditions have been checked: the total mass is a finite real, and
it is strictly positive. A restriction of a probability measure
automatically satisfies the first condition; the argument selecting
the restriction must supply the second.

The construction below is slightly more general. We first scale any
finite total measure by a positive real $c$. We then specialize to
the reciprocal of its whole mass. This separation exposes exactly
which properties use positivity, and it allows the same calculation
to be reused for restrictions and transported measures.

<details class="proof" markdown="1">
<summary>Proof of normalization and preservation of null sets</summary>

Monotonicity puts every measure value below the finite whole mass,
so all values are real. Form the graph on the same power set with
values $c\mu(B)$. It is nonnegative and vanishes at the empty set.
For a disjoint sequence, countable additivity identifies the series
of original masses with the finite mass of the union. The positive
series-scaling theorem moves $c$ through that series, giving
countable additivity of the new graph.

Now take $c=\mu(S)^{-1}$. Positivity makes the reciprocal positive,
and the field cancellation law gives total mass one. If a subset
has zero original mass, its scaled mass is zero. Conversely, a
nonzero original mass is positive, so its product with $c$ is
positive and cannot vanish. Thus the null families are exactly
equal before and after normalization.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, finite-valued restriction and normalization in (10.9), p.128.
**Statement:** Every value of a total measure with finite whole mass is real.
**Proof:** Monotonicity bounds that extended nonnegative value by the finite whole value.
**Formalization:** Finiteness is proved for the actual original graph before real multiplication is applied. -/
theorem finite_totalMeasure_value_real {m S B : V} (hm : IsMeasureOn m (power S) S)
    (hwhole : value m S ∈ˢ (realSet : V)) (hB : B ⊆ˢ S) : value m B ∈ˢ (realSet : V) :=
  enn_finite_of_subset_real (function_value_mem hm.function (mem_power.mpr hB)) hwhole
    (measure_monotone hm (mem_power.mpr hB) (mem_power.mpr (Subset.refl S)) hB)

/-- **Source:** Jech, Chapter 10, scalar multiple in (10.9), p.128.
**Definition:** The scaled measure graph multiplies original values by the fixed scalar on the same power set.
**Rationale:** Scaling changes the unit of mass while retaining all measurable subsets.
**Formalization:** The scalar and multiplication belong to the existing internal real construction. -/
noncomputable def measureScale (c m S : V) : V :=
  graph (power S) (fun B => realMul c (value m B))

/-- **Source:** Jech, Chapter 10, the value formula for (10.9), p.128.
**Statement:** A scaled measure evaluates to the scalar times the original value on every carrier subset.
**Proof:** Evaluate its graph on the exact power-set domain.
**Formalization:** No measure or sign assumptions are needed for this graph identity. -/
theorem measureScale_value {c m S B : V} (hB : B ⊆ˢ S) :
    value (measureScale c m S) B = realMul c (value m B) :=
  value_graph_on _ _ (mem_power.mpr hB)

/-- **Source:** Jech, Chapter 10, the nonnegative normalized value function, p.128.
**Statement:** A nonnegative real multiple of a finite total measure has an internal extended nonnegative value function.
**Proof:** Every original value is a nonnegative real, so the product is a nonnegative real.
**Formalization:** Proves the exact domain and codomain of the constructed scaled graph. -/
theorem measureScale_function {c m S : V} (hm : IsMeasureOn m (power S) S)
    (hwhole : value m S ∈ˢ (realSet : V)) (hc : c ∈ˢ (realSet : V))
    (hc0 : realZero ⊆ˢ c) : IsFunctionFrom (measureScale c m S) (power S) ennrealSet := by
  apply graph_isFunctionFrom
  intro B hB
  have hBR := finite_totalMeasure_value_real hm hwhole (mem_power.mp hB)
  exact mem_ennrealSet.mpr (Or.inl ⟨realMul_mem_realSet hc hBR,
    realMul_nonnegative hc hBR hc0 (enn_nonnegative (function_value_mem hm.function hB))⟩)

/-- **Source:** Jech, Chapter 10, countable additivity of the normalized measure in (10.9), p.128.
**Statement:** Scaling a total measure with finite whole mass by a positive real gives a total measure on the same carrier.
**Proof:** Countable additivity of the original measure gives a finite total for every disjoint value series; factor the scalar through that series.
**Formalization:** Establishes every measure law for the actual scaled graph and records all finiteness and positivity conditions. -/
theorem measureScale_isMeasure {c m S : V} (hm : IsMeasureOn m (power S) S)
    (hwhole : value m S ∈ˢ (realSet : V)) (hc : c ∈ˢ (realSet : V))
    (hcp : RealLT realZero c) : IsMeasureOn (measureScale c m S) (power S) S := by
  have hsc := measureScale_function hm hwhole hc hcp.1
  refine ⟨power_isSigmaAlgebra S, hsc, ?_, ?_⟩
  · rw [measureScale_value (empty_subset S), hm.empty_eq, realMul_zero hc]
  · intro F hF hd
    let a := graph omega (fun n => value m (value F n))
    have ha : IsFunctionFrom a omega ennrealSet := graph_isFunctionFrom
      (fun _ hn => function_value_mem hm.function (function_value_mem hF hn))
    have hsum : value m (sUnion (ran F)) = ennSum a := hm.countable_add F hF hd
    have hs : ennSum a ∈ˢ (realSet : V) := hsum ▸
      finite_totalMeasure_value_real hm hwhole (setSequenceUnion_subset hF)
    rw [measureScale_value (setSequenceUnion_subset hF), hsum]
    calc
      realMul c (ennSum a) = ennSum (realScaledSequence c a) :=
        (realScaledSequence_sum hc hcp ha hs).symm
      _ = ennSum (graph omega (fun n => value (measureScale c m S) (value F n))) := by
        apply ennSum_congr (realScaledSequence_function hc hcp.1 ha hs)
          (graph_isFunctionFrom (fun _ hn => function_value_mem hsc (function_value_mem hF hn)))
        intro n hn
        calc
          value (realScaledSequence c a) n = realMul c (value a n) := realScaledSequence_value hn
          _ = realMul c (value m (value F n)) := congrArg (realMul c) (value_graph_on _ _ hn)
          _ = value (measureScale c m S) (value F n) :=
            (measureScale_value (mem_power.mp (function_value_mem hF hn))).symm
          _ = value (graph omega (fun i => value (measureScale c m S) (value F i))) n :=
            (value_graph_on omega (fun i => value (measureScale c m S) (value F i)) hn).symm

/-- **Source:** Jech, Chapter 10, preservation of null sets under (10.9), p.128.
**Statement:** Positive scaling of a finite total measure leaves each subset null exactly when it was null before.
**Proof:** A zero factor value gives zero product; a nonzero nonnegative value is positive and its positive multiple cannot vanish.
**Formalization:** This is an exact equivalence for every subset in the power-set domain. -/
theorem measureScale_null_iff {c m S B : V} (hm : IsMeasureOn m (power S) S)
    (hwhole : value m S ∈ˢ (realSet : V)) (hc : c ∈ˢ (realSet : V))
    (hcp : RealLT realZero c) (hB : B ⊆ˢ S) :
    value (measureScale c m S) B = realZero ↔ value m B = realZero := by
  classical
  rw [measureScale_value hB]
  constructor
  · intro he
    by_cases hz : value m B = realZero
    · exact hz
    · have hbpos : RealLT realZero (value m B) :=
        ⟨enn_nonnegative (function_value_mem hm.function (mem_power.mpr hB)), fun h => hz h.symm⟩
      exact False.elim ((realMul_pos hc (finite_totalMeasure_value_real hm hwhole hB)
        hcp hbpos).2 he.symm)
  · intro he
    rw [he, realMul_zero hc]

/-- **Source:** Jech, Chapter 10, normalization by the positive total mass in (10.9), p.128.
**Definition:** Normalize a measure graph by multiplying all its values by the reciprocal of its whole mass.
**Rationale:** Positive finite total mass then becomes one.
**Formalization:** The definition is totalized; the probability theorem separately requires positivity and finiteness. -/
noncomputable def measureNormalization (m S : V) : V :=
  measureScale (realInv (value m S)) m S

/-- **Source:** Jech, Chapter 10, probability normalization in (10.9), p.128.
**Statement:** Normalization of a total measure with positive finite whole mass is a probability measure.
**Proof:** Positive scaling gives the measure laws and reciprocal cancellation makes the whole value one.
**Formalization:** Both restrictions on the denominator are explicit hypotheses. -/
theorem measureNormalization_probability {m S : V} (hm : IsMeasureOn m (power S) S)
    (hwhole : value m S ∈ˢ (realSet : V)) (hpos : RealLT realZero (value m S)) :
    IsProbabilityMeasureOn (measureNormalization m S) (power S) S := by
  have hi := realInv_mem_realSet hwhole
  refine ⟨measureScale_isMeasure hm hwhole hi (realInv_pos hwhole hpos), ?_⟩
  change value (measureScale (realInv (value m S)) m S) S = realOne
  rw [measureScale_value (Subset.refl S), realMul_comm hi hwhole]
  exact realMul_inv_cancel hwhole (fun he => hpos.2 he.symm)

/-- **Source:** Jech, Chapter 10, null sets after the normalization in (10.9), p.128.
**Statement:** Normalization by a positive finite whole mass preserves null subsets exactly.
**Proof:** Apply the positive-scaling equivalence with the positive reciprocal factor.
**Formalization:** The original and normalized values are evaluated on the same actual subset. -/
theorem measureNormalization_null_iff {m S B : V} (hm : IsMeasureOn m (power S) S)
    (hwhole : value m S ∈ˢ (realSet : V)) (hpos : RealLT realZero (value m S))
    (hB : B ⊆ˢ S) : value (measureNormalization m S) B = realZero ↔ value m B = realZero :=
  measureScale_null_iff hm hwhole (realInv_mem_realSet hwhole) (realInv_pos hwhole hpos) hB

end Jech.Chapter10
