import Jech.Chapter07.FilterCompleteness
import Jech.Chapter04.LebesgueMeasure
import Jech.Chapter04.MeasureOperations

/-!
# The ideal of Lebesgue-null sets

## Exercise 7.14: measure zero as countable smallness

**Statement.** The family of Lebesgue measure zero subsets of
$\mathbb R$ is a proper $\sigma$-ideal on $\mathbb R$.

The two parts of this assertion are different. Closure says that
subsets and countable unions of null sets are null. Properness says
that the whole real line is not null. For the latter it is enough
to use the positive measure of one closed interval, already proved
in Chapter 4.

We define the family by **outer** measure zero. Every outer-null set
is measurable for the complete measure constructed in Chapter 4,
so this gives precisely the source's Lebesgue-null family. The
equivalence with measurable sets of measure zero is proved below;
it is not left as an identification of two informal descriptions.

<details class="proof" markdown="1">
<summary>Solution</summary>

Monotonicity puts every subset of an outer-null set below zero, so
it is null and measurable. For a countable family of null sets,
inject that family into $\omega$ and use the inverse injection to
enumerate it, padding unused positions by the empty set. Countable
subadditivity bounds the outer measure of the union by a series
of zeros, which is zero. This enumeration uses the given countability
witness and requires no new selection of representatives.

The empty set is null; the two-set union case follows as well.
If the whole real line were null, monotonicity would make $[0,1]$
null. Its previously proved measure is the positive real $1-0$,
a contradiction. Thus all proper sigma-ideal clauses hold.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, countable-union step in Exercise 7.14, p.87.
**Statement:** The union of an at most countable family of outer-null carrier subsets is outer-null.
**Proof:** Pad the inverse of an injection into omega by empty sets and apply countable subadditivity to the resulting zero-valued sequence.
**Formalization:** The family, enumeration, union and zero series are actual internal sets and graphs.
**Axiom note:** No additional CountableChoice is needed once the outer measure and family countability are supplied. -/
theorem outerMeasure_countable_union_null {m X H : V} (hm : IsOuterMeasure m X)
    (hH : H ⊆ˢ power X) (hc : AtMostCountable H)
    (hzero : ∀ A, A ∈ˢ H → value m A = realZero) :
    value m (sUnion H) = realZero := by
  classical
  obtain ⟨f, hf⟩ := hc.cardinalLE
  have hfR : IsBijectionFrom f H (ran f) :=
    ⟨⟨hf.1.1, hf.1.2.1, Subset.refl _⟩, hf.2, rfl⟩
  have hi := inverse_isBijectionFrom hfR
  let F := graph (omega : V)
    (fun n => if n ∈ˢ ran f then value (inverse f) n else empty)
  have hF : IsFunctionFrom F omega (power X) := by
    apply graph_isFunctionFrom
    intro n _hn
    by_cases hn : n ∈ˢ ran f
    · rw [ite_eq_left hn]
      exact hH _ (function_value_mem hi.1 hn)
    · rw [ite_eq_right hn]
      exact mem_power.mpr (empty_subset X)
  have hUX : sUnion H ⊆ˢ X := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    exact mem_power.mp (hH A hA) x hxA
  have hcover : sUnion H ⊆ˢ sUnion (ran F) := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    have hAf : A ∈ˢ dom f := hf.1.2.1.symm ▸ hA
    have hn := value_mem_ran hf.1.1 hAf
    have hnω := function_value_mem hf.1 hA
    have hv := value_inverse_of_pair hf.2 (pair_value_mem hf.1.1 hAf)
    have hterm : value F (value f A) = A := by
      rw [value_graph_on _ _ hnω, ite_eq_left hn, hv]
    apply mem_sUnion.mpr
    refine ⟨A, ?_, hxA⟩
    rw [← hterm]
    exact value_mem_ran hF.1 (hF.2.1.symm ▸ hnω)
  have hsum : ennSum (graph omega (fun n => value m (value F n))) = realZero := by
    apply (ennSum_eq_zero_iff (hm.sequence_function hF)).mpr
    intro n hn
    rw [value_graph_on _ _ hn, value_graph_on _ _ hn]
    by_cases hnf : n ∈ˢ ran f
    · rw [ite_eq_left hnf]
      exact hzero _ (function_value_mem hi.1 hnf)
    · rw [ite_eq_right hnf, hm.empty_eq]
  have h := Subset.trans (hm.monotone _ _ hUX (setSequenceUnion_subset hF) hcover)
    (hm.countable_subadd F hF)
  rw [hsum] at h
  exact Subset.antisymm h (enn_nonnegative (hm.value_mem hUX))

/-- **Source:** Jech, Chapter 7, null-set ideal in Exercise 7.14, p.87.
**Definition:** The outer-null family contains exactly the carrier subsets with outer value zero.
**Rationale:** Outer-nullness is hereditary without a separate measurability assumption.
**Formalization:** Separation bounds this family by the actual carrier power set. -/
noncomputable def outerNullFamily (m X : V) : V :=
  sep (power X) (fun A => value m A = realZero)

/-- **Source:** Jech, Chapter 7, null-family membership in Exercise 7.14, p.87.
**Statement:** Outer-null membership is the carrier bound and zero value.
**Proof:** Expand Separation and power-set membership.
**Formalization:** No measure assumptions are needed for the membership identity. -/
theorem mem_outerNullFamily {m X A : V} :
    A ∈ˢ outerNullFamily m X ↔ A ⊆ˢ X ∧ value m A = realZero := by
  rw [outerNullFamily, mem_sep, mem_power_iff_subset]

/-- **Source:** Jech, Chapter 7, general outer-measure mechanism for Exercise 7.14, p.87.
**Statement:** The null family of an outer measure with nonnull carrier is a proper countably complete ideal.
**Proof:** Use zero empty value, null unions, hereditary nullness and the proved countable-family union theorem.
**Formalization:** Includes every ideal clause and closure under actual at most countable families. -/
theorem outerNullFamily_countablyComplete {m X : V} (hm : IsOuterMeasure m X)
    (hwhole : value m X ≠ realZero) :
    IsCountablyCompleteIdealOn (outerNullFamily m X) X := by
  refine ⟨⟨sep_subset, mem_outerNullFamily.mpr ⟨empty_subset X, hm.empty_eq⟩,
    fun h => hwhole (mem_outerNullFamily.mp h).2, ?_, ?_⟩, ?_⟩
  · intro A B hA hB
    have ha := mem_outerNullFamily.mp hA
    have hb := mem_outerNullFamily.mp hB
    exact mem_outerNullFamily.mpr
      ⟨fun x hx => (mem_binUnion.mp hx).elim (ha.1 x) (hb.1 x),
        (hm.union_null ha.1 hb.1 hb.2).trans ha.2⟩
  · intro A B hA hBA
    have ha := mem_outerNullFamily.mp hA
    exact mem_outerNullFamily.mpr
      ⟨Subset.trans hBA ha.1, (hm.null_subset ha.1 ha.2 hBA).2⟩
  · intro H hH hc
    have hHP : H ⊆ˢ power X := Subset.trans hH sep_subset
    refine mem_outerNullFamily.mpr ⟨?_,
      outerMeasure_countable_union_null hm hHP hc (fun A hA =>
        (mem_outerNullFamily.mp (hH A hA)).2)⟩
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    exact mem_power.mp (hHP A hA) x hxA

/-- **Source:** Jech, Chapter 7, Exercise 7.14, p.87.
**Definition:** The Lebesgue-null ideal is the null family of the constructed real interval outer measure.
**Rationale:** This specifies the concrete source ideal without assuming a measure interface.
**Formalization:** Uses the actual Chapter 4 outer-measure graph on the actual real carrier. -/
noncomputable def lebesgueNullIdeal : V :=
  outerNullFamily lebesgueOuterMeasure realSet

/-- **Source:** Jech, Chapter 7, identification of the family in Exercise 7.14, p.87.
**Statement:** Membership means Lebesgue measurability and zero value of the actual complete Lebesgue measure.
**Proof:** Outer-null sets are measurable, and measurable outer and measure values agree.
**Formalization:** Both directions connect the actual families and graphs; measurability is proved for outer-null sets.
**Axiom note:** CountableChoice supplies the constructed Lebesgue outer measure. -/
theorem mem_lebesgueNullIdeal_iff_measure (hCC : CountableChoice V) {A : V} :
    A ∈ˢ (lebesgueNullIdeal : V) ↔
      IsLebesgueMeasurable A ∧ value (lebesgueMeasure : V) A = realZero := by
  constructor
  · intro hA
    have hh := mem_outerNullFamily.mp hA
    have hmeas : IsLebesgueMeasurable A := mem_caratheodorySets.mpr
      ((lebesgueOuter_isOuterMeasure hCC).null_subset hh.1 hh.2 (Subset.refl A)).1
    exact ⟨hmeas, (lebesgueMeasure_value hCC hmeas).trans hh.2⟩
  · intro hA
    apply mem_outerNullFamily.mpr
    exact ⟨(mem_caratheodorySets.mp hA.1).1,
      (lebesgueMeasure_value hCC hA.1).symm.trans hA.2⟩

/-- **Source:** Jech, Chapter 7, Exercise 7.14, p.87.
**Statement:** Lebesgue-null subsets of the reals form a proper sigma-ideal.
**Proof:** Apply the general null-ideal theorem; the positive measure of the closed unit interval excludes nullness of the whole real line.
**Formalization:** Every ideal and countable-completeness clause is established for the actual constructed measure family.
**Axiom note:** The explicit CountableChoice premise is inherited from the Lebesgue construction. -/
theorem exercise_7_14 (hCC : CountableChoice V) :
    IsCountablyCompleteIdealOn (lebesgueNullIdeal : V) realSet := by
  apply outerNullFamily_countablyComplete (lebesgueOuter_isOuterMeasure hCC)
  intro hzero
  have h := (lebesgueOuter_isOuterMeasure hCC).monotone
    (closedOrderInterval RealLT realSet realZero realOne) realSet
    sep_subset (Subset.refl _) sep_subset
  rw [lebesgueOuter_closedInterval hCC real_zero_one_mem.1 real_zero_one_mem.2
    realZero_lt_one.1, hzero] at h
  have hp := (realSub_pos_iff (real_zero_one_mem (V := V)).2 real_zero_one_mem.1).mpr
    realZero_lt_one
  exact hp.2 (Subset.antisymm hp.1 h)

end Jech.Chapter07
