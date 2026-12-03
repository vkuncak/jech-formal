import Jech.Chapter07.BooleanCompleteness

/-!
# Infinite sums in algebras of sets

## When the Boolean sum is the ordinary union

In an algebra of subsets of $S$, Boolean comparison is inclusion.
If the union of a family belongs to the algebra, it is therefore
the Boolean sum of that family. Likewise, if its intersection
relative to $S$ belongs to the algebra, that intersection is the
Boolean product.

The closure condition matters. A union which does not belong to
the algebra cannot be its Boolean sum as an element of that
algebra. A different least upper bound might exist internally,
so abstract completeness and closure under the ordinary set
operations are distinct notions. The full power set has no such
restriction: every union and every relative intersection still
lies in it, giving a complete Boolean algebra whenever $S$ is
nonempty.

The same argument proves that a set algebra closed under unions
of fewer than $\kappa$ members is $\kappa$-complete. Complements
supply the corresponding intersections. In particular, the actual
sigma-algebras constructed in Chapter 4 are countably complete
Boolean algebras on a nonempty underlying space.

<details class="proof" markdown="1">
<summary>Proof of the union and intersection descriptions</summary>

Every member of a family is contained in its union. Any set
containing every family member also contains the union. These
are precisely the supremum conditions after rewriting Boolean
order as inclusion. Dually, the relative intersection lies in
every family member, and any common lower bound contained in
$S$ lies in that intersection. The empty relative intersection
is $S$, while the empty union is empty.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, sums in complete algebras of sets, p.82.
**Statement:** When a family union lies in a set algebra, it is its Boolean supremum.
**Proof:** Rewrite Boolean comparison as inclusion and apply the union universal property.
**Formalization:** The carrier closure hypothesis for the actual union is explicit. -/
theorem setAlgebra_supremum_union {A S F : V} (hA : IsSetAlgebra A S)
    (hS : S ≠ empty) (hF : F ⊆ˢ A) (hunion : sUnion F ∈ˢ A) :
    IsBooleanSupremum (setAlgebra_isBoolean hA hS) F (sUnion F) := by
  refine ⟨hF, hunion, ?_, ?_⟩
  · intro X hX
    apply (booleanLE_set_iff_subset (hA.member_subset (hF X hX))).mpr
    exact subset_union_of_mem hX
  · intro Z hZ hu
    apply (booleanLE_set_iff_subset (hA.member_subset hunion)).mpr
    intro x hx
    obtain ⟨X, hX, hx⟩ := mem_sUnion.mp hx
    exact (booleanLE_set_iff_subset (hA.member_subset (hF X hX))).mp (hu X hX) x hx

/-- **Source:** Jech, Chapter 7, products in complete algebras of sets, p.82.
**Statement:** When the relative intersection belongs to a set algebra,
it is the Boolean infimum of the family.
**Proof:** Inclusion into every member and maximality of that inclusion
are the relative-intersection universal property.
**Formalization:** Uses familyInter S F, including the empty-family value S. -/
theorem setAlgebra_infimum_intersection {A S F : V} (hA : IsSetAlgebra A S)
    (hS : S ≠ empty) (hF : F ⊆ˢ A) (hinter : familyInter S F ∈ˢ A) :
    IsBooleanInfimum (setAlgebra_isBoolean hA hS) F (familyInter S F) := by
  refine ⟨hF, hinter, ?_, ?_⟩
  · intro X hX
    apply (booleanLE_set_iff_subset (hA.member_subset hinter)).mpr
    intro x hx
    exact (mem_familyInter.mp hx).2 X hX
  · intro Z hZ hl
    apply (booleanLE_set_iff_subset (hA.member_subset hZ)).mpr
    intro x hx
    apply mem_familyInter.mpr
    refine ⟨hA.member_subset hZ x hx, ?_⟩
    intro X hX
    exact (booleanLE_set_iff_subset (hA.member_subset hZ)).mp (hl X hX) x hx

/-- **Source:** Jech, Chapter 7, power-set completeness, p.82.
**Statement:** A power-set family has its actual union as its Boolean supremum.
**Proof:** A union of subsets of S is a subset of S, then apply the union theorem.
**Formalization:** Supplies the exact source sum formula for arbitrary families. -/
theorem power_booleanSupremum {S F : V} (hS : S ≠ empty) (hF : F ⊆ˢ power S) :
    IsBooleanSupremum (setAlgebra_isBoolean (power_isSetAlgebra S) hS) F (sUnion F) := by
  apply setAlgebra_supremum_union (power_isSetAlgebra S) hS hF
  apply mem_power.mpr
  intro x hx
  obtain ⟨X, hX, hx⟩ := mem_sUnion.mp hx
  exact mem_power.mp (hF X hX) x hx

/-- **Source:** Jech, Chapter 7, power-set completeness, p.82.
**Statement:** A power-set family has its actual relative intersection as infimum.
**Proof:** The relative intersection is a carrier subset and has the proved universal property.
**Formalization:** Retains the unit value for the empty product. -/
theorem power_booleanInfimum {S F : V} (hS : S ≠ empty) (hF : F ⊆ˢ power S) :
    IsBooleanInfimum (setAlgebra_isBoolean (power_isSetAlgebra S) hS) F (familyInter S F) :=
  setAlgebra_infimum_intersection (power_isSetAlgebra S) hS hF (mem_power.mpr sep_subset)

/-- **Source:** Jech, Chapter 7, complete power-set algebra, p.82.
**Statement:** The actual power-set Boolean algebra on a nonempty carrier is complete.
**Proof:** Every union and relative intersection is still a subset of the carrier.
**Formalization:** Exhibits both bounds for every actual internal family. -/
theorem power_completeBooleanAlgebra {S : V} (hS : S ≠ empty) :
    IsCompleteBooleanAlgebra (setAlgebra_isBoolean (power_isSetAlgebra S) hS) := by
  intro F hF
  exact ⟨⟨sUnion F, power_booleanSupremum hS hF⟩,
    ⟨familyInter S F, power_booleanInfimum hS hF⟩⟩

/-- **Source:** Jech, Chapter 7, k-complete algebras of sets, p.82.
**Statement:** Closure under unions of fewer than k members makes a
set algebra k-complete as a Boolean algebra.
**Proof:** Such unions are the required suprema; complement supplies the infima.
**Formalization:** Separates actual set closure from abstract completeness. -/
theorem setAlgebra_kappaComplete {A S k : V} (hA : IsSetAlgebra A S)
    (hS : S ≠ empty)
    (hu : ∀ F, F ⊆ˢ A → CardinalLT F k → sUnion F ∈ˢ A) :
    IsKappaCompleteBooleanAlgebra (setAlgebra_isBoolean hA hS) k := by
  apply kappaCompleteBooleanAlgebra_of_suprema
  intro F hF hs
  exact ⟨sUnion F, setAlgebra_supremum_union hA hS hF (hu F hF hs)⟩

/-- **Source:** Jech, Chapter 7, countably complete set algebras, p.82;
Chapter 4, Definition 4.9.
**Statement:** Every sigma-algebra on a nonempty carrier is a
countably complete Boolean algebra.
**Proof:** Use the actual countable-family union and intersection
closure previously established for internal sigma-algebras.
**Formalization:** Countable families include the finite and empty cases. -/
theorem sigmaAlgebra_countablyComplete {A S : V} (hA : IsSigmaAlgebra A S)
    (hS : S ≠ empty) :
    IsCountablyCompleteBooleanAlgebra (setAlgebra_isBoolean hA.toIsSetAlgebra hS) := by
  intro F hF hc
  refine ⟨⟨sUnion F, setAlgebra_supremum_union hA.toIsSetAlgebra hS hF
    (hA.atMostCountable_union_mem hc hF)⟩, ?_⟩
  refine ⟨familyInter S F, setAlgebra_infimum_intersection hA.toIsSetAlgebra hS hF ?_⟩
  exact hA.atMostCountable_inter_mem hc hF

end Jech.Chapter07
