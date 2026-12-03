import Jech.Chapter07.BooleanDistributivityArrays
import Jech.Chapter07.BooleanSetCompleteness

/-!
# Distributivity in complete algebras of sets

## The set operations behind the Boolean law

The source observes that every complete algebra of sets
satisfies (7.28). Here complete as an algebra of sets means
closure under arbitrary unions and relative intersections,
so the Boolean sums and products are the actual set operations.
This inclusion-sensitive condition is stronger than merely
having abstract bounds somewhere inside a field of sets.

For an indexed family of rows of subsets of $S$, a point in
the intersection of the row unions lies in at least one set
from each row. With the explicit Axiom of Choice, choose one
such set in every row. The point lies in their intersection,
which is one summand on the right of (7.28). The reverse
inclusion always holds. This proves the value-row law and,
by the exact array bridge, the source's labelled-array law.

<details class="proof" markdown="1">
<summary>Proof for complete set algebras</summary>

Arbitrary union closure and complement closure also give
arbitrary relative-intersection closure: complement the union
of all complementary members. The universal properties of
these actual operations prove completeness of the corresponding
Boolean algebra.

Fix a point in the product of row sums. Its membership in
each actual row union gives a nonempty family of row members
containing it. Bounded internal selection yields a function
on the index set choosing one such member in every row.
The point lies in the relative intersection of that function's
range. This is its Boolean branch product, and the outer sum
contains it. The unconditional inequality gives equality.
The empty index set is included: the chosen function is empty,
and its relative intersection is the full point carrier.

</details>

## Empty indices and empty rows

The formal definitions preserve the usual conventions exactly.
With no indices, both sides equal the unit: the left side is
an empty product, and the right side has one branch, the empty
function, whose product is the unit. If some row is empty,
both sides equal zero. Its sum is zero, so the left product
is below zero; the indexed product has no branch, so the right
sum is empty. These verifications require no Choice.
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, complete algebras of sets, pp.82,85.
**Definition:** A set algebra closed under unions of all its actual subfamilies.
**Rationale:** Complement closure then also supplies every relative intersection.
**Formalization:** This is actual set-operation closure, not just abstract order completeness. -/
structure IsCompleteSetAlgebra (A S : V) : Prop extends IsSetAlgebra A S where
  union_mem_all : ∀ {F}, F ⊆ˢ A → sUnion F ∈ˢ A

/-- **Source:** Jech, Chapter 7, arbitrary products in a complete set algebra, pp.82,85.
**Statement:** A complete set algebra contains the relative intersection of each of its internal subfamilies.
**Proof:** It is the complement of the union of the complementary family.
**Formalization:** The empty-family intersection remains the whole carrier S. -/
theorem IsCompleteSetAlgebra.intersection_mem {A S F : V}
    (hA : IsCompleteSetAlgebra A S) (hF : F ⊆ˢ A) : familyInter S F ∈ˢ A := by
  classical
  have hN : image (diff S) F ⊆ˢ A := by
    intro X hX
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp hX
    exact hA.complement_mem (hF Y hY)
  have he : familyInter S F = diff S (sUnion (image (diff S) F)) := by
    apply ext
    intro x
    constructor
    · intro hx
      have hh := mem_familyInter.mp hx
      refine mem_diff.mpr ⟨hh.1, ?_⟩
      intro hn
      obtain ⟨X, hX, hxX⟩ := mem_sUnion.mp hn
      obtain ⟨Y, hY, rfl⟩ := mem_image.mp hX
      exact (mem_diff.mp hxX).2 (hh.2 Y hY)
    · intro hx
      have hh := mem_diff.mp hx
      refine mem_familyInter.mpr ⟨hh.1, ?_⟩
      intro Y hY
      apply Classical.byContradiction
      intro hn
      exact hh.2 (mem_sUnion.mpr ⟨diff S Y, mem_image.mpr ⟨Y, hY, rfl⟩,
        mem_diff.mpr ⟨hh.1, hn⟩⟩)
  rw [he]
  exact hA.complement_mem (hA.union_mem_all hN)

/-- **Source:** Jech, Chapter 7, complete set-operation closure gives Boolean completeness, p.82.
**Statement:** A complete set algebra on a nonempty point carrier is a complete Boolean algebra.
**Proof:** Actual unions and relative intersections have the corresponding universal properties.
**Formalization:** Retains the nontriviality condition on the point carrier. -/
theorem IsCompleteSetAlgebra.boolean_complete {A S : V}
    (hA : IsCompleteSetAlgebra A S) (hS : S ≠ empty) :
    IsCompleteBooleanAlgebra (setAlgebra_isBoolean hA.toIsSetAlgebra hS) := by
  intro F hF
  exact ⟨⟨sUnion F, setAlgebra_supremum_union hA.toIsSetAlgebra hS hF (hA.union_mem_all hF)⟩,
    ⟨familyInter S F, setAlgebra_infimum_intersection hA.toIsSetAlgebra hS hF
      (hA.intersection_mem hF)⟩⟩

/-- **Source:** Jech, Chapter 7, the complete power-set example, pp.82,85.
**Statement:** The actual power set is a complete algebra of subsets of its point carrier.
**Proof:** Every union of subsets remains a subset of the same carrier.
**Formalization:** No nonempty-carrier premise is needed for set-operation closure itself. -/
theorem power_isCompleteSetAlgebra (S : V) : IsCompleteSetAlgebra (power S) S := by
  refine ⟨power_isSetAlgebra S, ?_⟩
  intro F hF
  apply mem_power.mpr
  intro x hx
  obtain ⟨X, hX, hxX⟩ := mem_sUnion.mp hx
  exact (mem_power.mp (hF X hX)) x hxX

/-- **Source:** Jech, Chapter 7, complete algebras of sets satisfy (7.28), p.85.
**Statement:** Under AC every complete set algebra satisfies the indexed row distributive law for every index set.
**Proof:** For a point in all row unions, select a set containing it from each row; the resulting internal branch product contains that point.
**Formalization:** Uses the actual set unions/intersections and an actual internally selected branch graph.
**Axiom note:** AC is explicit for the simultaneous point-containing row selections. -/
theorem IsCompleteSetAlgebra.distributive (hAC : AxiomOfChoice V) {A S : V}
    (hA : IsCompleteSetAlgebra A S) (hS : S ≠ empty) (I : V) :
    IsKappaDistributiveBooleanAlgebra (setAlgebra_isBoolean hA.toIsSetAlgebra hS) I := by
  let hB := setAlgebra_isBoolean hA.toIsSetAlgebra hS
  have hc := hA.boolean_complete hS
  intro F hF
  have hL := booleanProductOfSums_spec hc hF
  have hR := booleanSumOfProducts_spec hc hF
  apply hB.le_antisymm hL.2.1 hR.2.1
  · apply (booleanLE_set_iff_subset (hA.member_subset hL.2.1)).mpr
    intro x hx
    have hxs : x ∈ˢ S := hA.member_subset hL.2.1 x hx
    obtain ⟨f, hf, hvals⟩ := hAC.select I A
      (fun i X => X ∈ˢ value F i ∧ x ∈ˢ X) (by
        intro i hi
        have hrow := booleanRow_subset hF hi
        have he := (setAlgebra_supremum_union hA.toIsSetAlgebra hS hrow
          (hA.union_mem_all hrow)).sum_eq
        have hle := hL.2.2.1 _ (mem_image.mpr ⟨i, hi, rfl⟩)
        have hxu := (booleanLE_set_iff_subset (hA.member_subset hL.2.1)).mp hle x hx
        rw [he] at hxu
        obtain ⟨X, hX, hxX⟩ := mem_sUnion.mp hxu
        exact ⟨X, hrow X hX, hX, hxX⟩)
    have hfp : f ∈ˢ indexedProduct I F :=
      mem_indexedProduct.mpr ⟨hf.1, hf.2.1, fun i hi => (hvals i hi).1⟩
    have hp := setAlgebra_infimum_intersection hA.toIsSetAlgebra hS hf.2.2
      (hA.intersection_mem hf.2.2)
    have hxp : x ∈ˢ booleanProduct hB (ran f) := by
      rw [hp.product_eq]
      refine mem_familyInter.mpr ⟨hxs, ?_⟩
      intro X hX
      obtain ⟨i, hiX⟩ := mem_ran.mp hX
      have hi : i ∈ˢ I := hf.2.1 ▸ mem_dom.mpr ⟨X, hiX⟩
      have he := value_eq_of_pair hf.1 hiX
      exact he ▸ (hvals i hi).2
    have hprod := booleanProduct_spec (hc _ hf.2.2).2
    have hle := hR.2.2.1 _ (mem_image.mpr ⟨f, hfp, rfl⟩)
    exact (booleanLE_set_iff_subset (hA.member_subset hprod.2.1)).mp hle x hxp
  · exact boolean_distributivity_le hc hF

/-- **Source:** Jech, Chapter 7, exact complete-set-algebra array law (7.28), p.85.
**Statement:** Every complete set algebra satisfies the full labelled-array form under AC.
**Proof:** Apply its proved row distributivity and the exact internal array bridge.
**Formalization:** Covers arbitrary label sets, repeated values, empty indices and empty rows. -/
theorem IsCompleteSetAlgebra.array_distributive (hAC : AxiomOfChoice V) {A S : V}
    (hA : IsCompleteSetAlgebra A S) (hS : S ≠ empty) (I : V) :
    IsArrayDistributiveBooleanAlgebra (setAlgebra_isBoolean hA.toIsSetAlgebra hS) I :=
  (hA.distributive hAC hS I).array_distributive hAC

variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, empty-index conventions in (7.28), pp.82,85.
**Statement:** With no indices both sides of the distributive equation equal the unit.
**Proof:** The row-sum family is empty, while the choice product contains exactly the empty graph whose range product is one.
**Formalization:** A direct calculation of the actual internal families, with no Choice or completeness premise. -/
theorem boolean_distributivity_empty (hB : IsBooleanAlgebraOn B zero one join meet neg) (F : V) :
    booleanProductOfSums hB empty F = one ∧ booleanSumOfProducts hB empty F = one := by
  have hrows : booleanRowSums hB empty F = empty := by
    apply eq_empty
    intro x hx
    obtain ⟨i, hi, _⟩ := mem_image.mp hx
    exact not_mem_empty i hi
  have hran : ran (empty : V) = empty := by
    apply eq_empty
    intro x hx
    obtain ⟨i, hi⟩ := mem_ran.mp hx
    exact not_mem_empty (kpair i x) hi
  have hbranches : booleanBranchProducts hB empty F = sing one := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨f, hf, he⟩ := mem_image.mp hx
      rw [indexedProduct_empty] at hf
      have hfE := mem_sing.mp hf
      rw [hfE, hran, (boolean_empty_values hB).2] at he
      exact mem_sing.mpr he
    · intro hx
      have he := mem_sing.mp hx
      refine mem_image.mpr ⟨empty, ?_, ?_⟩
      · rw [indexedProduct_empty]
        exact mem_sing.mpr rfl
      · rw [hran, (boolean_empty_values hB).2]
        exact he
  constructor
  · change booleanProduct hB (booleanRowSums hB empty F) = one
    rw [hrows, (boolean_empty_values hB).2]
  · change booleanSum hB (booleanBranchProducts hB empty F) = one
    rw [hbranches, (hB.singleton_supremum hB.one_mem).sum_eq]

/-- **Source:** Jech, Chapter 7, empty rows in (7.28), p.85.
**Statement:** If an indexed row is empty, both sides of the distributive equation equal zero.
**Proof:** Its zero sum forces the left product below zero, while the indexed product has no branch and the right sum is empty.
**Formalization:** The empty row occurs at an actual index, and no Choice premise is used. -/
theorem boolean_distributivity_empty_row (hc : IsCompleteBooleanAlgebra hB)
    {I F i : V} (hF : IsFunctionFrom F I (power B)) (hi : i ∈ˢ I)
    (he : value F i = empty) :
    booleanProductOfSums hB I F = zero ∧ booleanSumOfProducts hB I F = zero := by
  have hL := booleanProductOfSums_spec hc hF
  have hprod : indexedProduct I F = empty := indexedProduct_empty_of_empty_fibre hi he
  have hbranches : booleanBranchProducts hB I F = empty := by
    apply eq_empty
    intro x hx
    obtain ⟨f, hf, _⟩ := mem_image.mp hx
    exact not_mem_empty f (hprod ▸ hf)
  constructor
  · apply (hB.le_zero_iff hL.2.1).mp
    have hh := hL.2.2.1 _ (mem_image.mpr ⟨i, hi, rfl⟩)
    simpa only [he, (boolean_empty_values hB).1] using hh
  · change booleanSum hB (booleanBranchProducts hB I F) = zero
    rw [hbranches, (boolean_empty_values hB).1]

end Jech.Chapter07
