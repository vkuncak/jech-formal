import Jech.Chapter10.TotalMeasures

/-!
# Restricting a measure to part of its carrier

## Restriction before normalization

When a subset $A\subseteq S$ has positive measure, the proof of
Lemma 10.5 works inside $A$ and then rescales its mass to one.
These are separate operations. **Restriction** changes the domain
of measurable subsets from $\mathcal P(S)$ to $\mathcal P(A)$
and keeps every value unchanged. Its total mass is $\mu(A)$,
which need not be one. Only a subsequent normalization should
produce a probability measure.

There is no difficulty restricting to a null set: that restriction
is a valid measure whose total mass is zero. What fails in that
case is division by the total mass. Keeping restriction and
normalization separate makes the positive-denominator condition
visible at the point where it is needed.

## Equal mass and a null remainder

For $C\subseteq A\subseteq S$ in a total probability space,

$$\mu(C)=\mu(A)\quad\Longleftrightarrow\quad\mu(A\setminus C)=0.$$

This follows from the disjoint decomposition
$A=C\cup(A\setminus C)$ and finite real cancellation. It will
be useful when an atom is split: a subpart with the same mass
as the atom has a null remainder. A positive part with a
positive remainder has strictly smaller mass.

<details class="proof" markdown="1">
<summary>Proof of the restriction laws and remainder criterion</summary>

Every subset of $A$ is a subset of $S$, so the restricted graph
has valid values. A disjoint sequence of subsets of $A$ is
also such a sequence of subsets of $S$, with the same union
and the same term values. Countable additivity of the original
graph therefore proves countable additivity of the restricted
graph. The actual value sequences agree pointwise, and the
series congruence theorem identifies their totals.

For the remainder criterion, finite additivity gives
$\mu(A)=\mu(C)+\mu(A\setminus C)$. If the remainder is null,
adding zero changes nothing. Conversely, if $\mu(C)=\mu(A)$,
cancel their common finite real value to obtain a zero remainder.
The probability assumption guarantees that every term used in
this cancellation is a real, so no cancellation involving
infinity is performed.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, restriction preceding the normalized construction (10.9), p.128.
**Definition:** The restricted measure graph has domain the power set of the new carrier and copies original measure values.
**Rationale:** Restriction retains mass before any positive normalization is applied.
**Formalization:** Constructs an actual internal graph rather than merely changing the advertised domain. -/
noncomputable def measureRestriction (m A : V) : V := graph (power A) (value m)

/-- **Source:** Jech, Chapter 10, restriction in (10.9), p.128.
**Statement:** On every subset of the new carrier, the restricted graph has exactly the original value.
**Proof:** Evaluate the graph on its power-set domain.
**Formalization:** The carrier inclusion is the exact evaluation-domain hypothesis. -/
theorem measureRestriction_value {m A X : V} (hX : X ⊆ˢ A) :
    value (measureRestriction m A) X = value m X := value_graph_on _ _ (mem_power.mpr hX)

/-- **Source:** Jech, Chapter 10, validity of the restriction in (10.9), p.128.
**Statement:** Restricting a total measure to a carrier subset gives a valid nonnegative measure-value function.
**Proof:** Every subset of the new carrier belongs to the old measure's domain.
**Formalization:** Proves the graph's exact power-set domain and established extended nonnegative codomain. -/
theorem measureRestriction_function {m S A : V} (hm : IsMeasureOn m (power S) S)
    (hA : A ⊆ˢ S) : IsFunctionFrom (measureRestriction m A) (power A) ennrealSet :=
  graph_isFunctionFrom (fun _ hX => function_value_mem hm.function
    (mem_power.mpr (Subset.trans (mem_power.mp hX) hA)))

/-- **Source:** Jech, Chapter 10, measure restriction used in (10.9), p.128.
**Statement:** The actual restriction of a total measure to a carrier subset is a total measure on that subset.
**Proof:** A disjoint sequence in the new carrier is also a disjoint sequence in the old carrier; transfer countable additivity through the exact value identity.
**Formalization:** Includes null and empty restrictions and makes no probability claim before normalization. -/
theorem measureRestriction_isMeasure {m S A : V} (hm : IsMeasureOn m (power S) S)
    (hA : A ⊆ˢ S) : IsMeasureOn (measureRestriction m A) (power A) A := by
  have hr := measureRestriction_function hm hA
  refine ⟨power_isSigmaAlgebra A, hr, ?_, ?_⟩
  · rw [measureRestriction_value (empty_subset A), hm.empty_eq]
  · intro F hF hdis
    have hFS : IsFunctionFrom F omega (power S) :=
      ⟨hF.1, hF.2.1, fun X hX => mem_power.mpr (Subset.trans (mem_power.mp (hF.2.2 X hX)) hA)⟩
    rw [measureRestriction_value (setSequenceUnion_subset hF), hm.countable_add F hFS hdis]
    apply ennSum_congr
      (graph_isFunctionFrom (fun _ hn => function_value_mem hm.function (function_value_mem hFS hn)))
      (graph_isFunctionFrom (fun _ hn => function_value_mem hr (function_value_mem hF hn)))
    intro n hn
    rw [value_graph_on _ _ hn, value_graph_on _ _ hn,
      measureRestriction_value (mem_power.mp (function_value_mem hF hn))]

/-- **Source:** Jech, Chapter 10, the normalization denominator in (10.9), p.128.
**Statement:** The total mass of the restricted measure is the original mass of the restricted carrier.
**Proof:** Evaluate the restriction at its whole carrier.
**Formalization:** No positivity or normalization is silently imposed. -/
theorem measureRestriction_whole (m A : V) : value (measureRestriction m A) A = value m A :=
  measureRestriction_value (Subset.refl A)

/-- **Source:** Jech, Chapter 10, mass comparison in the atom and normalization arguments, pp.126,128.
**Statement:** In a total probability space, a subset has the mass of a containing set exactly when the remainder is null.
**Proof:** Use the disjoint remainder decomposition and finite real additive cancellation.
**Formalization:** Probability justifies cancellation by proving all measure values finite. -/
theorem probability_same_mass_iff_null_remainder {m S A C : V}
    (hm : IsProbabilityMeasureOn m (power S) S) (hA : A ⊆ˢ S) (hC : C ⊆ˢ A) :
    value m C = value m A ↔ value m (diff A C) = realZero := by
  have hCS := Subset.trans hC hA
  have hDS : diff A C ⊆ˢ S := Subset.trans sep_subset hA
  have hcR := probability_value_real hm (mem_power.mpr hCS)
  have hdR := probability_value_real hm (mem_power.mpr hDS)
  have hdis : DisjointSets C (diff A C) := fun _ hx hd => (mem_diff.mp hd).2 hx
  have hu : binUnion C (diff A C) = A := by
    apply ext
    intro x
    constructor
    · intro hx
      exact (mem_binUnion.mp hx).elim (hC x) (fun h => (mem_diff.mp h).1)
    · intro hx
      by_cases hc : x ∈ˢ C
      · exact mem_binUnion.mpr (Or.inl hc)
      · exact mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨hx, hc⟩))
  have he := measure_binary_add hm.1 (mem_power.mpr hCS) (mem_power.mpr hDS) hdis
  rw [hu] at he
  constructor
  · intro hmass
    rw [← hmass] at he
    apply realAdd_right_cancel hdR real_zero_one_mem.1 hcR
    calc
      realAdd (value m (diff A C)) (value m C) = realAdd (value m C) (value m (diff A C)) := realAdd_comm _ _
      _ = value m C := he.symm
      _ = realAdd realZero (value m C) := (realZero_add hcR).symm
  · intro hnull
    rw [hnull, ennAdd_zero (function_value_mem hm.1.function (mem_power.mpr hCS))] at he
    exact he.symm

end Jech.Chapter10
