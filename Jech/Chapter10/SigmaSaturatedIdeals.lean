import Jech.Chapter07.FilterCompleteness
import Jech.Chapter07.SingularIdeals

/-!
# Sigma-saturated ideals in the measure problem

## The exact disjoint-family condition

The null ideal of a nontrivial measure contains every singleton.
It has another property: any family of pairwise disjoint positive
sets is at most countable. Here a set is **positive for the ideal**
when it is a subset of the carrier that does not belong to the ideal.
The source calls a proper countably complete ideal **sigma-saturated**
when it has these two properties, displayed in (10.8).

We retain literal disjointness in this definition. In the Boolean
quotient discussion an ideal antichain only requires that pairwise
intersections belong to the ideal. That is a different formulation
and needs a proved bridge before it can be substituted here. The
present interface expresses the conditions used directly in the
small-carrier and Ulam-matrix arguments.

Including all singletons already forces this proper ideal to be
nonprincipal. Indeed, the union of its members is the entire carrier,
whereas a principal ideal contains the union of all its members.
Countable completeness also forces the carrier to be uncountable:
otherwise its countable family of singletons would put the entire
carrier in the ideal.

<details class="proof" markdown="1">
<summary>Proof of nonprincipality and the countable-carrier obstruction</summary>

Every ideal member stays inside the carrier. Conversely each point
lies in its singleton, which belongs to the ideal; hence the union
of the ideal is exactly the carrier. Properness excludes that union
from the ideal, ruling out a principal ideal.

If the carrier were at most countable, its Replacement image under
the singleton map would be an at most countable family of ideal
members. Countable completeness would put its union in the ideal.
That union is the carrier, again contradicting properness. Neither
argument uses the disjoint-positive-family bound or additional Choice.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, equation (10.8) and sigma-saturation, p.128.
**Definition:** A sigma-saturated set ideal is a proper countably complete ideal containing every singleton whose disjoint positive families are at most countable.
**Rationale:** These are the exact null-ideal properties used in the measure problem.
**Formalization:** Uses literal disjointness, not merely intersections modulo the ideal; the Boolean-quotient convention remains separate. -/
structure IsSigmaSaturatedSetIdealOn (I S : V) : Prop extends IsCountablyCompleteIdealOn I S where
  /-- Each point is negligible. -/
  singleton_mem : ∀ x, x ∈ˢ S → sing x ∈ˢ I
  /-- Every literal disjoint family of positive subsets is at most countable. -/
  disjoint_countable : ∀ W, W ⊆ˢ power S → (∀ A, A ∈ˢ W → ¬ A ∈ˢ I) →
    (∀ A, A ∈ˢ W → ∀ B, B ∈ˢ W → A ≠ B → DisjointSets A B) → AtMostCountable W

/-- **Source:** Jech, Chapter 10, nonprincipal ideal observation surrounding (10.8), p.128.
**Statement:** The union of a sigma-saturated set ideal is the whole carrier.
**Proof:** Ideal members stay within the carrier, and all carrier singletons belong to the ideal.
**Formalization:** The union identity is proved for the actual internal family. -/
theorem IsSigmaSaturatedSetIdealOn.union_eq {I S : V} (hI : IsSigmaSaturatedSetIdealOn I S) :
    sUnion I = S := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    exact hI.mem_subset hA x hxA
  · intro x hx
    exact mem_sUnion.mpr ⟨sing x, hI.singleton_mem x hx, mem_sing.mpr rfl⟩

/-- **Source:** Jech, Chapter 10, nonprincipality in the sigma-saturation definition, p.128.
**Statement:** A sigma-saturated set ideal is nonprincipal.
**Proof:** A principal ideal contains its union, which here is the forbidden whole carrier.
**Formalization:** Uses the established internal principal-ideal criterion. -/
theorem IsSigmaSaturatedSetIdealOn.nonprincipal {I S : V} (hI : IsSigmaSaturatedSetIdealOn I S) :
    ¬ IsPrincipalIdealOn I S := by
  intro hp
  have hu := hI.toIsIdealOn.principal_iff_union_mem.mp hp
  rw [hI.union_eq] at hu
  exact hI.whole_not_mem hu

/-- **Source:** Jech, Chapter 10, uncountability of a sigma-saturated ideal carrier, pp.128–130.
**Statement:** No at most countable carrier admits a sigma-saturated set ideal.
**Proof:** Its at most countable family of null singletons has the whole carrier as union, contradicting properness.
**Formalization:** This includes empty and finite carriers and needs no additional Choice. -/
theorem IsSigmaSaturatedSetIdealOn.not_countable {I S : V} (hI : IsSigmaSaturatedSetIdealOn I S) :
    ¬ AtMostCountable S := by
  intro hc
  have hsub : image sing S ⊆ˢ I := by
    intro A hA
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
    exact hI.singleton_mem x hx
  have he : sUnion (image sing S) = S := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hA
      exact (mem_sing.mp hxA).symm ▸ hy
    · intro hx
      exact mem_sUnion.mpr ⟨sing x, mem_image.mpr ⟨x, hx, rfl⟩, mem_sing.mpr rfl⟩
  exact hI.whole_not_mem (he ▸ hI.countable_union_mem hsub (atMostCountable_image hc sing))

end Jech.Chapter10
