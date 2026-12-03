import Jech.Chapter07.FunctionPartitions

/-!
# Ramsey ultrafilters viewed through functions

## Exercise 7.9: constant or one-to-one on a large set

**Statement.** For a nonprincipal ultrafilter $D$ on $\omega$,
the following conditions are equivalent:

1. $D$ is a Ramsey ultrafilter.
2. Every function $f:\omega\to\omega$ is constant or one-to-one
   when restricted to some $X\in D$.

The second condition is often called **selectivity**. It gives a
functional way to recognize the partition property: the fibres of
$f$ are its parts. A large fibre makes $f$ constant on a large set;
otherwise a transversal makes $f$ one-to-one there.

Nonprincipality is stated explicitly. The chapter defines Ramsey
ultrafilters to be nonprincipal, while a point ultrafilter also has
the constant-or-one-to-one property, using its distinguished singleton.
Thus that hypothesis cannot be dropped from this equivalence under
the source's definition.

<details class="proof" markdown="1">
<summary>Solution</summary>

Suppose $D$ is Ramsey and consider the nonempty fibres of $f$.
If one fibre belongs to $D$, choose that fibre. Otherwise the fibre
partition is at most countable and, because all parts are small,
cannot be finite. The Ramsey property gives a large exact transversal.
Two points of this transversal with equal function values lie in
the same singleton intersection, so they are equal.

Conversely, enumerate the parts of a countable small-piece partition
by distinct natural labels. Send every point to its part's label.
Apply the functional property. A constant large set would be contained
in one part, making that part large by upward closure, a contradiction.
The function must therefore be one-to-one on a large set. That set
meets each part in at most one point. Complete it to an exact transversal
by the least-point construction in the preceding section. The completed
transversal is still large because it contains the original large set.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, Exercise 7.9, p.86.
**Definition:** A graph is constant or injective on X when its values there are all equal or identify no two different inputs.
**Rationale:** States exactly the two alternatives in the exercise.
**Formalization:** f remains an actual internal graph; the property quantifies only over its values on the declared subset. -/
def ConstantOrInjectiveOn (f X : V) : Prop :=
  (∃ a, ∀ x, x ∈ˢ X → value f x = a) ∨
    (∀ x y, x ∈ˢ X → y ∈ˢ X → value f x = value f y → x = y)

/-- **Source:** Jech, Chapter 7, functional condition in Exercise 7.9, p.86.
**Definition:** Every internal function from omega to omega is constant or injective on some large set.
**Rationale:** This is the functional selectivity condition.
**Formalization:** It is separated from nonprincipality so the latter is not silently inferred from a condition also satisfied by point ultrafilters. -/
def HasSelectiveFunctions (D : V) : Prop :=
  ∀ f, IsFunctionFrom f omega omega →
    ∃ X, X ∈ˢ D ∧ ConstantOrInjectiveOn f X

/-- **Source:** Jech, Chapter 7, forward implication of Exercise 7.9, p.86.
**Statement:** A Ramsey ultrafilter has the constant-or-injective function property.
**Proof:** Either one nonempty fibre is large, or the exact transversal of the countable fibre partition is large.
**Formalization:** Finite fibre partitions are excluded in the second case by proved finite-union primeness. -/
theorem IsRamseyUltrafilterOn.selective_functions {D : V}
    (hD : IsRamseyUltrafilterOn D omega) : HasSelectiveFunctions D := by
  classical
  intro f hf
  let P := functionFibres f
  have hP : IsPartition P omega := functionFibres_isPartition hf
  by_cases hex : ∃ C, C ∈ˢ P ∧ C ∈ˢ D
  · obtain ⟨C, hC, hCD⟩ := hex
    obtain ⟨a, _ha, rfl⟩ := mem_functionFibres.mp hC
    refine ⟨inverseImage f (sing a), hCD, Or.inl ⟨a, ?_⟩⟩
    intro x hx
    exact mem_sing.mp ((preimage_mem_iff hf).mp hx).2
  · have hsmall : ∀ C, C ∈ˢ P → ¬ C ∈ˢ D :=
      fun C hC hCD => hex ⟨C, hC, hCD⟩
    have hc : CountableSet P := countable_iff_atMostCountable_and_infinite.mpr
      ⟨functionFibres_atMostCountable hf (Or.inr omega_countable),
        hD.toIsUltrafilterOn.small_partition_infinite hP hsmall⟩
    obtain ⟨X, hX, hs⟩ := hD.partition_singleton P hP hc hsmall
    refine ⟨X, hX, Or.inr ?_⟩
    intro x y hx hy he
    have hxS := hD.mem_subset hX x hx
    have hyS := hD.mem_subset hX y hy
    have hC : inverseImage f (sing (value f x)) ∈ˢ P :=
      mem_functionFibres.mpr
        ⟨value f x, value_mem_ran hf.1 (hf.2.1.symm ▸ hxS), rfl⟩
    obtain ⟨a, ha⟩ := hs _ hC
    have hxa : x = a := mem_sing.mp (ha ▸ mem_inter.mpr
      ⟨hx, (preimage_mem_iff hf).mpr ⟨hxS, mem_sing.mpr rfl⟩⟩)
    have hya : y = a := mem_sing.mp (ha ▸ mem_inter.mpr
      ⟨hy, (preimage_mem_iff hf).mpr ⟨hyS, mem_sing.mpr he.symm⟩⟩)
    exact hxa.trans hya.symm

/-- **Source:** Jech, Chapter 7, converse implication of Exercise 7.9, p.86.
**Statement:** A nonprincipal ultrafilter with selective functions is Ramsey.
**Proof:** Label a countable partition, exclude the constant case using smallness of its pieces, and complete the resulting partial transversal.
**Formalization:** Uses actual label graphs and the canonical completion to exact singleton intersections; no set-theoretic Choice is added. -/
theorem ramsey_of_selective_functions {D : V} (hD : IsUltrafilterOn D omega)
    (hnon : ¬ IsPrincipalFilterOn D omega) (hselect : HasSelectiveFunctions D) :
    IsRamseyUltrafilterOn D omega := by
  classical
  refine ⟨hD, hnon, ?_⟩
  intro P hP hc hsmall
  obtain ⟨e, he⟩ := hc
  let f := partitionLabelMap P omega e
  have hf : IsFunctionFrom f omega omega := partitionLabelMap_function hP he.1
  obtain ⟨X, hX, hchoice⟩ := hselect f hf
  rcases hchoice with ⟨a, hconstant⟩ | hinjective
  · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr (hD.member_ne_empty hX)
    obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp (hP.2.2.symm ▸ hD.mem_subset hX x hx)
    apply (hsmall C hC ?_).elim
    apply hD.upwards hX (partition_part_subset hP hC)
    intro y hy
    obtain ⟨B, hB, hyB⟩ := mem_sUnion.mp (hP.2.2.symm ▸ hD.mem_subset hX y hy)
    have hlabels : value e B = value e C :=
      (partitionLabelMap_value hP hB hyB).symm.trans
        ((hconstant y hy).trans ((hconstant x hx).symm.trans
          (partitionLabelMap_value hP hC hxC)))
    exact (bijection_value_injective he hB hC hlabels) ▸ hyB
  · have hthin : ∀ C, C ∈ˢ P → ∀ x y,
        x ∈ˢ inter X C → y ∈ˢ inter X C → x = y := by
      intro C hC x y hx hy
      have hx' := mem_inter.mp hx
      have hy' := mem_inter.mp hy
      exact hinjective x y hx'.1 hy'.1
        ((partitionLabelMap_value hP hC hx'.2).trans
          (partitionLabelMap_value hP hC hy'.2).symm)
    obtain ⟨Y, hYS, hXY, hsingle⟩ :=
      complete_partial_transversal hP (hD.mem_subset hX) hthin
    exact ⟨Y, hD.upwards hX hYS hXY, hsingle⟩

/-- **Source:** Jech, Chapter 7, Exercise 7.9, p.86.
**Statement:** A nonprincipal ultrafilter on omega is Ramsey exactly when every omega-to-omega function is constant or injective on a large set.
**Proof:** Combine the fibre-partition argument with the labeled-partition converse.
**Formalization:** Nonprincipality is explicit because the source's Ramsey definition requires it; exact one-point transversals are preserved. -/
theorem exercise_7_9 {D : V} (hD : IsUltrafilterOn D omega)
    (hnon : ¬ IsPrincipalFilterOn D omega) :
    IsRamseyUltrafilterOn D omega ↔ HasSelectiveFunctions D :=
  ⟨fun h => h.selective_functions, ramsey_of_selective_functions hD hnon⟩

end Jech.Chapter07
