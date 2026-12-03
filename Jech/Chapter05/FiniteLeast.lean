import Jech.Chapter05.ChoicePrinciple
import Jech.Chapter04.DedekindCompletion

/-!
# Choosing least members of finite ordered sets

## Finite real inputs have a specified selection

An arbitrary family of nonempty **finite sets** still need not come
with an ordering of each member. The situation is different for
finite subsets of one already linearly ordered carrier. Each such
subset has a unique least member, and this specifies the selection
for the entire family.

In particular, every family of nonempty finite sets of **real numbers**
has a choice function without a set-theoretic Choice premise: select
the smallest real in each input. Two real numbers are an immediate
example. This does not assert that two arbitrary sets of reals have
a preferred order or a preferred member. The ambient real order
applies to real numbers themselves.

<details class="proof" markdown="1">
<summary>Proof of least-member selection</summary>

Induct through a finite subset $X$ of a linear order. A singleton
has its only member as least element. When a new point is adjoined
to a nonempty finite subset, compare it with that subset's existing
least element and retain the smaller of the two. This proves existence;
antisymmetry proves uniqueness.

Every nonempty subset of a finite linearly ordered set is itself
finite and therefore has a least element, so the finite order is
also a well-order. To select simultaneously from a family of finite
ordered inputs, use the previously defined least-member value. It
is the union of the singleton set of least members. Thus Separation,
Union, and Replacement collect uniquely specified selections; no
choice function is presupposed.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, finite subsets of the reals in the
opening Choice examples, p. 47.
**Statement:** Every nonempty finite subset of a linear order has a least member.
**Proof:** Finite-set induction compares a new point with the previous minimum.
**Formalization:** FiniteSet retains its actual internal counting-bijection definition.
**Axiom note:** No Choice principle is used. -/
theorem finite_subset_has_least {r : V → V → Prop} {U X : V}
    (hr : IsLinearOrderOn r U) (hX : FiniteSet X) (hXU : X ⊆ˢ U)
    (hne : ∃ x, x ∈ˢ X) : ∃ a, IsLeastIn r X a := by
  classical
  apply finiteSet_induction (fun X => X ⊆ˢ U → (∃ x, x ∈ˢ X) →
    ∃ a, IsLeastIn r X a) ?_ ?_ hX hXU hne
  · intro _ hne
    obtain ⟨x, hx⟩ := hne
    exact (not_mem_empty x hx).elim
  · intro A a _ ih hAU _
    have haU : a ∈ˢ U := hAU a (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)))
    have hA : A ⊆ˢ U := fun x hx => hAU x (mem_binUnion.mpr (Or.inl hx))
    by_cases he : A = empty
    · refine ⟨a, mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)), ?_⟩
      intro x hx
      rcases mem_binUnion.mp hx with hx | hx
      · exact (not_mem_empty x (he ▸ hx)).elim
      · exact Or.inl (mem_sing.mp hx)
    obtain ⟨m, hmA, hmin⟩ := ih hA (nonempty_iff_ne_empty.mpr he)
    have hmU := hA m hmA
    rcases hr.trichotomy haU hmU with ham | he | hma
    · refine ⟨a, mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)), ?_⟩
      intro x hx
      rcases mem_binUnion.mp hx with hx | hx
      · rcases hmin x hx with he | hmx
        · exact Or.inr (he.symm ▸ ham)
        · exact Or.inr (hr.trans haU hmU (hA x hx) ham hmx)
      · exact Or.inl (mem_sing.mp hx)
    · refine ⟨m, mem_binUnion.mpr (Or.inl hmA), ?_⟩
      intro x hx
      rcases mem_binUnion.mp hx with hx | hx
      · exact hmin x hx
      · exact Or.inl ((mem_sing.mp hx).trans he)
    · refine ⟨m, mem_binUnion.mpr (Or.inl hmA), ?_⟩
      intro x hx
      rcases mem_binUnion.mp hx with hx | hx
      · exact hmin x hx
      · exact Or.inr ((mem_sing.mp hx).symm ▸ hma)

/-- **Source:** Jech, Chapter 5, finite ordered selection, p. 47.
**Statement:** A linear order on a finite carrier is a well-order.
**Proof:** Every nonempty subset is finite and has a least member.
**Formalization:** A consequence of the same internal finite-minimum theorem. -/
theorem finite_linearOrder_wellOrder {r : V → V → Prop} {U : V}
    (hr : IsLinearOrderOn r U) (hU : FiniteSet U) : IsWellOrderOn r U :=
  ⟨hr, fun _ hX hne => finite_subset_has_least hr (finiteSet_subset hU hX) hX hne⟩

/-- **Source:** Jech, Chapter 5, specified choices for finite ordered
inputs, p. 47. **Statement:** A family of nonempty finite subsets of one
linear order has its canonical least-member choice function.
**Proof:** Apply finite least-member existence to every input and the
previously proved uniquely specified selection graph.
**Formalization:** The family itself may have arbitrary cardinality. -/
theorem choice_function_finite_ordered_members {r : V → V → Prop} {U S : V}
    (hr : IsLinearOrderOn r U)
    (hS : ∀ X, X ∈ˢ S → X ⊆ˢ U ∧ FiniteSet X ∧ X ≠ empty) :
    IsChoiceFunction (graph S (leastMemberValue r)) S := by
  apply choice_function_of_least hr.toIsStrictOrderOn
  intro X hX
  obtain ⟨hXU, hXf, hXne⟩ := hS X hX
  exact ⟨hXU, finite_subset_has_least hr hXf hXU (nonempty_iff_ne_empty.mpr hXne)⟩

/-- **Source:** Jech, Chapter 5, finite sets of real numbers, p. 47.
**Statement:** Nonempty finite real subsets admit simultaneous least-real selection.
**Proof:** Specialize the finite ordered-input theorem to the real order.
**Formalization:** Members are actual real cuts, not sets of real numbers
treated as if they already carried the real order. -/
theorem choice_function_finite_real_members {S : V}
    (hS : ∀ X, X ∈ˢ S → X ⊆ˢ (realSet : V) ∧ FiniteSet X ∧ X ≠ empty) :
    IsChoiceFunction (graph S (leastMemberValue RealLT)) S :=
  choice_function_finite_ordered_members real_dense.toIsLinearOrderOn hS

end Jech.Chapter05
