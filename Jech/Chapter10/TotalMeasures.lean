import Jech.Chapter10.MeasureArithmetic

/-!
# The Measure Problem

## A measure defined on every subset

In this chapter a **nontrivial measure on a set $S$** is a countably
additive probability measure defined on the whole power set
$\mathcal P(S)$, with every singleton having measure zero. Explicitly,
its graph takes real values and satisfies

$$\mu(\varnothing)=0,\qquad \mu(S)=1,$$
$$A\subseteq B\subseteq S\ \Longrightarrow\ \mu(A)\le\mu(B),$$
$$a\in S\ \Longrightarrow\ \mu(\{a\})=0,$$
and, for every disjoint sequence of subsets of $S$,
$$\mu\left(\bigcup_{n<\omega}A_n\right)=\sum_{n<\omega}\mu(A_n).$$

These are exactly the conditions in (10.1). Nontriviality here concerns
singletons; it does not merely say that the function is not identically
zero. A point mass is a probability measure but fails this condition.
No countable set can support a nontrivial measure: countable additivity
makes the countable union of its null singletons null, whereas its total
mass must be one.

The classical Measure Problem asks whether a measure of this kind can
exist at all, especially on a set of the size of the continuum. Lebesgue
measure gives a probability on the measurable subsets of the unit
interval. The difficulty is extending the domain to every subset.
Translation invariance is an additional condition, (10.2), and the
Vitali exercise will obstruct an extension retaining that condition.
The general problem permits an extension without translation invariance.

<details class="proof" markdown="1">
<summary>Exact agreement with the earlier measure interface</summary>

The formal predicate uses the actual Chapter 4 measure graph on
$\mathcal P(S)$, adds total mass one and null singletons, and derives
the other clauses. The measure arithmetic lemma proves monotonicity
and shows that every extended nonnegative value is a real between zero
and one. Conversely, the displayed real-valued conditions imply that
every value is nonnegative, by comparison with the empty set. Thus the
same graph has the required extended nonnegative codomain, proving an
exact equivalence with the source conditions.

A total measure is also an outer measure on the same carrier and with
the same graph. Disjointify any covering sequence by removing its
earlier members. The union is unchanged; each new term is contained
in its old term. Countable additivity on the disjointified sequence
and monotonicity of the nonnegative series give subadditivity for the
original sequence. The existing countable-null theorem now applies
directly. No completion, new measure, or additional Choice is involved.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, subadditivity consequences of (10.1), p.125.
**Statement:** A measure on the whole power set is an outer measure with the identical graph.
**Proof:** Disjointify any sequence, use countable additivity, and compare its value series term by term with the original one.
**Formalization:** Reuses the actual disjointification and internal extended sum; no extension of the measure graph is performed. -/
theorem total_measure_isOuterMeasure {m S : V} (hm : IsMeasureOn m (power S) S) :
    IsOuterMeasure m S := by
  refine ⟨hm.function,hm.empty_eq,?_,?_⟩
  · intro A B hA hB hAB
    exact measure_monotone hm (mem_power.mpr hA) (mem_power.mpr hB) hAB
  · intro F hF
    have hd := disjointify_function hF
    have he := hm.countable_add (disjointify F) hd (disjointify_disjoint F)
    rw [disjointify_union hF] at he
    rw [he]
    apply ennSum_mono (graph_isFunctionFrom
      (fun _ hn => function_value_mem hm.function (function_value_mem hF hn)))
    intro n hn
    rw [value_graph_on _ _ hn,value_graph_on _ _ hn]
    apply measure_monotone hm (function_value_mem hd hn) (function_value_mem hF hn)
    change value (graph omega (fun i => diff (value F i) (setPrefixUnion F i))) n ⊆ˢ value F n
    rw [value_graph_on _ _ hn]
    exact sep_subset

/-- **Source:** Jech, Chapter 10, equation (10.1), p.125.
**Definition:** A nontrivial measure is a countably additive probability measure on the full power set with null singletons.
**Rationale:** Full domain and null singletons are the essential extra requirements in the Measure Problem.
**Formalization:** Extends the established internal measure interface; ordinary real-valuedness and monotonicity are derived and then included in the exact source-equivalence theorem. -/
structure IsNontrivialMeasure (m S : V) : Prop extends IsMeasureOn m (power S) S where
  /-- The whole carrier has probability one. -/
  whole_eq : value m S = realOne
  /-- Every point of the carrier is null. -/
  singleton_eq : ∀ a, a ∈ˢ S → value m (sing a) = realZero

/-- **Source:** Jech, Chapter 10, probability normalization in (10.1), p.125.
**Statement:** A nontrivial measure is a probability measure on the full power set.
**Proof:** Its measure laws and whole value are fields of the definition.
**Formalization:** Gives the exact Chapter 4 interface without changing the graph or measurable family. -/
theorem IsNontrivialMeasure.probability {m S : V} (hm : IsNontrivialMeasure m S) :
    IsProbabilityMeasureOn m (power S) S := ⟨hm.toIsMeasureOn,hm.whole_eq⟩

/-- **Source:** Jech, Chapter 10, the real-valued function in (10.1), p.125.
**Statement:** A nontrivial measure has the exact power-set domain and internal real codomain.
**Proof:** Probability bounds every extended nonnegative value by one.
**Formalization:** This is the same original measure graph. -/
theorem IsNontrivialMeasure.real_function {m S : V} (hm : IsNontrivialMeasure m S) :
    IsFunctionFrom m (power S) realSet := probability_function_real hm.probability

/-- **Source:** Jech, Chapter 10, exact axioms (10.1), p.125.
**Statement:** The nontrivial-measure predicate is equivalent to the displayed real-valued, normalized, monotone, null-singleton and countably additive conditions.
**Proof:** Probability gives finite values and monotonicity; conversely monotonicity above the empty set supplies nonnegative values for the existing measure interface.
**Formalization:** The countable sum is the established internal nonnegative series, with exact function and disjointness hypotheses. -/
theorem nontrivialMeasure_iff_source_axioms {m S : V} :
    IsNontrivialMeasure m S ↔
      IsFunctionFrom m (power S) realSet ∧ value m empty = realZero ∧ value m S = realOne ∧
      (∀ A B, A ⊆ˢ S → B ⊆ˢ S → A ⊆ˢ B → value m A ⊆ˢ value m B) ∧
      (∀ a, a ∈ˢ S → value m (sing a) = realZero) ∧
      (∀ F, IsFunctionFrom F omega (power S) → IsDisjointSetSequence F →
        value m (sUnion (ran F)) = ennSum (graph omega (fun n => value m (value F n)))) := by
  constructor
  · intro hm
    exact ⟨hm.real_function,hm.empty_eq,hm.whole_eq,
      fun A B hA hB hAB => measure_monotone hm.toIsMeasureOn (mem_power.mpr hA) (mem_power.mpr hB) hAB,
      hm.singleton_eq,hm.countable_add⟩
  · rintro ⟨hf,h0,h1,hmono,hpoints,hadd⟩
    have hfe : IsFunctionFrom m (power S) ennrealSet := by
      refine ⟨hf.1,hf.2.1,?_⟩
      intro y hy
      obtain ⟨A,hA⟩ := mem_ran.mp hy
      have hAM : A ∈ˢ power S := hf.2.1 ▸ mem_dom.mpr ⟨y,hA⟩
      have hn := hmono empty A (empty_subset S) (mem_power.mp hAM) (empty_subset A)
      rw [h0,value_eq_of_pair hf.1 hA] at hn
      exact mem_ennrealSet.mpr (Or.inl ⟨hf.2.2 y hy,hn⟩)
    exact ⟨⟨power_isSigmaAlgebra S,hfe,h0,hadd⟩,h1,hpoints⟩

/-- **Source:** Jech, Chapter 10, countable subsets are null under (10.1), pp.125–127.
**Statement:** Every at most countable subset of a nontrivially measured set has measure zero.
**Proof:** Regard the same graph as an outer measure and apply the actual null-singleton enumeration theorem.
**Formalization:** Countability includes finite and empty sets; no additional CountableChoice is used. -/
theorem IsNontrivialMeasure.countable_null {m S A : V} (hm : IsNontrivialMeasure m S)
    (hA : A ⊆ˢ S) (hc : AtMostCountable A) : value m A = realZero :=
  (total_measure_isOuterMeasure hm.toIsMeasureOn).countable_null hA hc
    (fun a ha => hm.singleton_eq a (hA a ha))

/-- **Source:** Jech, Chapter 10, uncountability observation preceding Lemma 10.2, p.127.
**Statement:** No at most countable carrier admits a nontrivial measure.
**Proof:** Its countable-null theorem contradicts total probability one.
**Formalization:** Proves the obstruction for any actual countable carrier, with no additional Choice assumption. -/
theorem no_nontrivial_measure_countable {m S : V} (hc : AtMostCountable S) :
    ¬ IsNontrivialMeasure m S := by
  intro hm
  exact realZero_lt_one.2 ((hm.countable_null (Subset.refl S) hc).symm.trans hm.whole_eq)

end Jech.Chapter10
