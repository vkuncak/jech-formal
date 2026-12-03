import Jech.Chapter04.MeasureOperations

/-!
# Arithmetic of finite measures

## Countable additivity already contains finite additivity

Chapter 4 constructed measures with values in the extended nonnegative
reals. The measures in Chapter 10 are probabilities, so every value lies
between zero and one and is an ordinary real. We prove that connection
from the existing countable-additivity interface before using it in the
Measure Problem.

**Finite additivity and monotonicity.** If measurable sets $A$ and $B$
are disjoint, then
$$\mu(A\cup B)=\mu(A)+\mu(B).$$
If $A\subseteq B$ and both are measurable, then
$\mu(A)\le\mu(B)$. In particular, a probability measure takes only
values in the real interval $[0,1]$.

<details class="proof" markdown="1">
<summary>Padding by empty sets and decomposing an inclusion</summary>

Put $A$ and $B$ at indices zero and one of a sequence, with the empty
set at every other index. Its union is $A\cup B$, and its values are
disjoint when $A$ and $B$ are. Countable additivity applies. The series
of measures is the sum of two one-term spikes, so its sum is exactly
$\mu(A)+\mu(B)$, including cases where the values are infinite.

For $A\subseteq B$, the measurable sets $A$ and $B\setminus A$
are disjoint and have union $B$. Finite additivity and nonnegativity
give monotonicity. A probability's whole-carrier mass is one, so every
measurable value is bounded above by the real number one. An extended
nonnegative value with a finite upper bound is a real. Thus no new
assumption of finiteness is inserted into the Chapter 4 measure notion.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04
open scoped Classical

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, finite-additivity consequence of (10.1), p.125.
**Definition:** The padded pair sequence has A at zero, B at one, and the empty set elsewhere.
**Rationale:** Finite additivity is a special case of the source's countable additivity.
**Formalization:** The sequence is an actual graph on internal omega. -/
noncomputable def measurePairSequence (A B : V) : V :=
  graph omega (fun n => if n = empty then A else if n = vsucc empty then B else empty)

/-- **Source:** Jech, Chapter 10, padded finite families in (10.1), p.125.
**Statement:** The padded sequence has the prescribed value at each natural index.
**Proof:** Evaluate its Replacement graph.
**Formalization:** Natural membership is explicit, so no out-of-domain default is used. -/
theorem measurePairSequence_value (A B : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    value (measurePairSequence A B) n =
      if n = empty then A else if n = vsucc empty then B else empty :=
  value_graph_on _ _ hn

/-- **Source:** Jech, Chapter 10, measurable finite sequences, p.125.
**Statement:** Padding two members of a set algebra by empty sets gives a sequence in that algebra.
**Proof:** Every value is one of the two supplied members or the algebra's empty member.
**Formalization:** The graph has exact domain omega and measurable range. -/
theorem measurePairSequence_function {M S A B : V} (hM : IsSetAlgebra M S)
    (hA : A ∈ˢ M) (hB : B ∈ˢ M) :
    IsFunctionFrom (measurePairSequence A B) omega M := by
  apply graph_isFunctionFrom
  intro n _
  split
  · exact hA
  · split
    · exact hB
    · exact hM.empty_mem

/-- **Source:** Jech, Chapter 10, finite union as an indexed countable union, p.125.
**Statement:** The union of the padded sequence is exactly the binary union.
**Proof:** Every term is one of the two sets or empty, and indices zero and one realize both sets.
**Formalization:** This is equality of the actual union of the sequence's range with the original set union. -/
theorem measurePairSequence_union (A B : V) :
    sUnion (ran (measurePairSequence A B)) = binUnion A B := by
  rw [measurePairSequence,ran_graph_eq_image]
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨D,hD,hx⟩ := mem_sUnion.mp hx
    obtain ⟨n,_hn,rfl⟩ := mem_image.mp hD
    split at hx
    · exact mem_binUnion.mpr (Or.inl hx)
    · split at hx
      · exact mem_binUnion.mpr (Or.inr hx)
      · exact (not_mem_empty x hx).elim
  · intro hx
    rcases mem_binUnion.mp hx with h | h
    · refine mem_sUnion.mpr ⟨A,mem_image.mpr ⟨empty,empty_mem_omega,?_⟩,h⟩
      rw [ite_eq_left rfl]
    · refine mem_sUnion.mpr ⟨B,mem_image.mpr ⟨vsucc empty,vsucc_mem_omega empty_mem_omega,?_⟩,h⟩
      rw [ite_eq_right (vsucc_ne_empty empty),ite_eq_left rfl]

/-- **Source:** Jech, Chapter 10, disjoint padding in finite additivity, p.125.
**Statement:** Padding a disjoint pair by empty terms produces an indexed disjoint sequence.
**Proof:** Distinct nonempty positions can only be zero and one; all other intersections have an empty side.
**Formalization:** Disjointness is checked at distinct indices, including repeated empty values. -/
theorem measurePairSequence_disjoint {A B : V} (hAB : DisjointSets A B) :
    IsDisjointSetSequence (measurePairSequence A B) := by
  intro i hi j hj hne x hxi hxj
  rw [measurePairSequence_value A B hi] at hxi
  rw [measurePairSequence_value A B hj] at hxj
  by_cases hi0 : i = empty
  · rw [ite_eq_left hi0] at hxi
    have hj0 : j ≠ empty := fun h => hne (hi0.trans h.symm)
    rw [ite_eq_right hj0] at hxj
    by_cases hj1 : j = vsucc empty
    · rw [ite_eq_left hj1] at hxj
      exact hAB x hxi hxj
    · rw [ite_eq_right hj1] at hxj
      exact not_mem_empty x hxj
  · rw [ite_eq_right hi0] at hxi
    by_cases hi1 : i = vsucc empty
    · rw [ite_eq_left hi1] at hxi
      by_cases hj0 : j = empty
      · rw [ite_eq_left hj0] at hxj
        exact hAB x hxj hxi
      · have hj1 : j ≠ vsucc empty := fun h => hne (hi1.trans h.symm)
        rw [ite_eq_right hj0,ite_eq_right hj1] at hxj
        exact not_mem_empty x hxj
    · rw [ite_eq_right hi1] at hxi
      exact not_mem_empty x hxi

/-- **Source:** Jech, Chapter 10, finite additivity following (10.1), p.125.
**Statement:** Every measure is additive on a disjoint pair of measurable sets.
**Proof:** Apply countable additivity to the padded pair and identify its value series with two spikes.
**Formalization:** Works in the established extended nonnegative carrier, before probability forces finite values. -/
theorem measure_binary_add {m M S A B : V} (hm : IsMeasureOn m M S)
    (hA : A ∈ˢ M) (hB : B ∈ˢ M) (hAB : DisjointSets A B) :
    value m (binUnion A B) = ennAdd (value m A) (value m B) := by
  let F := measurePairSequence A B
  have hF := measurePairSequence_function hm.sigmaAlgebra.toIsSetAlgebra hA hB
  have ha := function_value_mem hm.function hA
  have hb := function_value_mem hm.function hB
  have hv : IsFunctionFrom (graph omega (fun n => value m (value F n))) omega ennrealSet :=
    graph_isFunctionFrom (fun _ hn => function_value_mem hm.function (function_value_mem hF hn))
  have hs := ennSequenceAdd_function (ennSpike_function ha empty) (ennSpike_function hb (vsucc empty))
  have he : ennSum (graph omega (fun n => value m (value F n))) =
      ennSum (ennSequenceAdd (ennSpike empty (value m A)) (ennSpike (vsucc empty) (value m B))) := by
    apply ennSum_congr hv hs
    intro n hn
    rw [value_graph_on _ _ hn,measurePairSequence_value A B hn]
    change value m (if n = empty then A else if n = vsucc empty then B else empty) =
      value (graph omega (fun n => ennAdd (value (ennSpike empty (value m A)) n)
        (value (ennSpike (vsucc empty) (value m B)) n))) n
    rw [value_graph_on _ _ hn]
    have h0 : value (ennSpike empty (value m A)) n =
        (if n = empty then value m A else realZero) := value_graph_on _ _ hn
    have h1 : value (ennSpike (vsucc empty) (value m B)) n =
        (if n = vsucc empty then value m B else realZero) := value_graph_on _ _ hn
    rw [h0,h1]
    by_cases hn0 : n = empty
    · have hn1 : n ≠ vsucc empty := fun h => vsucc_ne_empty empty (h.symm.trans hn0)
      rw [ite_eq_left hn0,ite_eq_left hn0,ite_eq_right hn1,ennAdd_zero ha]
    · by_cases hn1 : n = vsucc empty
      · rw [ite_eq_right hn0,ite_eq_left hn1,ite_eq_right hn0,ite_eq_left hn1,ennZero_add hb]
      · rw [ite_eq_right hn0,ite_eq_right hn1,ite_eq_right hn0,ite_eq_right hn1,
          hm.empty_eq,ennAdd_zero realZero_mem_ennrealSet]
  have h := hm.countable_add F hF (measurePairSequence_disjoint hAB)
  rw [measurePairSequence_union,he,
    ennSum_add (ennSpike_function ha empty) (ennSpike_function hb (vsucc empty)),
    ennSum_spike ha empty_mem_omega,ennSum_spike hb (vsucc_mem_omega empty_mem_omega)] at h
  exact h

/-- **Source:** Jech, Chapter 10, monotonicity in (10.1), p.125.
**Statement:** Measure is monotone on its measurable family.
**Proof:** Decompose the larger set into the smaller set and its measurable relative difference, then use nonnegativity of the second summand.
**Formalization:** This proves the source's monotonicity clause from the existing measure interface. -/
theorem measure_monotone {m M S A B : V} (hm : IsMeasureOn m M S)
    (hA : A ∈ˢ M) (hB : B ∈ˢ M) (hAB : A ⊆ˢ B) : value m A ⊆ˢ value m B := by
  classical
  have hd := hm.sigmaAlgebra.toIsSetAlgebra.diff_mem hB hA
  have hdis : DisjointSets A (diff B A) := fun x hx hy => (mem_diff.mp hy).2 hx
  have hu : binUnion A (diff B A) = B := by
    apply Subset.antisymm
    · intro x hx
      rcases mem_binUnion.mp hx with ha | hb
      · exact hAB x ha
      · exact (mem_diff.mp hb).1
    · intro x hx
      by_cases ha : x ∈ˢ A
      · exact mem_binUnion.mpr (Or.inl ha)
      · exact mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨hx,ha⟩))
  have h := subset_ennAdd_left (function_value_mem hm.function hA) (function_value_mem hm.function hd)
  rw [← measure_binary_add hm hA hd hdis,hu] at h
  exact h

/-- **Source:** Jech, Chapter 10, real interval bounds for a probability measure, p.125.
**Statement:** Every probability-measure value lies between zero and one.
**Proof:** Nonnegativity comes from the codomain and the upper bound comes from monotonicity against the whole carrier.
**Formalization:** Both inequalities are the established lower-cut inclusions. -/
theorem probability_value_bounds {m M S A : V} (hm : IsProbabilityMeasureOn m M S)
    (hA : A ∈ˢ M) : (realZero : V) ⊆ˢ value m A ∧ value m A ⊆ˢ realOne := by
  refine ⟨enn_nonnegative (function_value_mem hm.1.function hA),?_⟩
  have h := measure_monotone hm.1 hA hm.1.sigmaAlgebra.whole_mem
    (hm.1.sigmaAlgebra.toIsSetAlgebra.member_subset hA)
  exact hm.2 ▸ h

/-- **Source:** Jech, Chapter 10, real-valued probability convention in (10.1), p.125.
**Statement:** Every value of an existing probability measure is an ordinary internal real.
**Proof:** It is an extended nonnegative value bounded by the real number one.
**Formalization:** Supplies the exact representation bridge without adding a finiteness axiom. -/
theorem probability_value_real {m M S A : V} (hm : IsProbabilityMeasureOn m M S)
    (hA : A ∈ˢ M) : value m A ∈ˢ (realSet : V) :=
  enn_finite_of_subset_real (function_value_mem hm.1.function hA) real_zero_one_mem.2
    (probability_value_bounds hm hA).2

/-- **Source:** Jech, Chapter 10, exact graph codomain in (10.1), p.125.
**Statement:** A probability measure's original graph is a function into the internal real carrier.
**Proof:** Recover each range value from its domain input and apply the finite-value theorem.
**Formalization:** The graph and its exact measurable domain remain unchanged. -/
theorem probability_function_real {m M S : V} (hm : IsProbabilityMeasureOn m M S) :
    IsFunctionFrom m M realSet := by
  refine ⟨hm.1.function.1,hm.1.function.2.1,?_⟩
  intro y hy
  obtain ⟨A,hA⟩ := mem_ran.mp hy
  have hAM : A ∈ˢ M := hm.1.function.2.1 ▸ mem_dom.mpr ⟨y,hA⟩
  exact value_eq_of_pair hm.1.function.1 hA ▸ probability_value_real hm hAM

end Jech.Chapter10
