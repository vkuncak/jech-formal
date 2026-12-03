import Jech.Chapter04.Topology
import Jech.Chapter03.FiniteCardinals

/-!
# Filters, ultrafilters, and Boolean algebras

## Filters and ideals

An **ideal** describes which subsets of a fixed set we regard as
small. A subset of a small set should still be small, and combining
two small sets should preserve smallness. We require the empty set
to be small and the whole carrier to be non-small. These last
conditions keep the distinction meaningful.

A **filter** records the dual notion of largeness. Its members
are subsets of a fixed nonempty carrier $S$, and they satisfy

1. $S$ belongs to the filter, while $\varnothing$ does not.
2. The intersection of two filter members belongs to the filter.
3. A superset within $S$ of a filter member also belongs to the filter.

These are Definition 7.1 and equation (7.1). They do not say that
every subset is either large or small. For example, a subset and
its complement may both fail to belong to a given filter.
The stronger decision property will define an ultrafilter.

For an ideal, equation (7.2) reverses the roles of union and
intersection, and of subsets and supersets:

1. $\varnothing$ belongs to the ideal, while $S$ does not.
2. The union of two ideal members belongs to the ideal.
3. Every subset of an ideal member belongs to the ideal.

Here all families are actual sets of subsets of $S$. We use
**proper** filters and ideals throughout: allowing the empty set
in a filter would force it to contain every subset of $S$.
Similarly, an ideal containing $S$ would contain every subset.

### Complementation exchanges the two notions

Given a family $F$ of subsets of $S$, its dual consists of the
relative complements $S\setminus X$ for $X\in F$. Equivalently,
a subset $Y$ belongs to the dual exactly when $S\setminus Y$
belongs to $F$. Taking the dual twice recovers the original family.

Complements turn intersections into unions and reverse inclusion.
Thus the dual of a filter is an ideal, and the dual of an ideal
is a filter. One can move an argument between the two settings
using these explicit set identities.

<details class="proof" markdown="1">
<summary>Proof of filter–ideal duality</summary>

The complement of $S$ is empty and the complement of the empty
set is $S$, so properness is exchanged correctly. If $A$ and
$B$ belong to the dual of a filter, their complements belong
to that filter. Their intersection is the complement of
$A\cup B$, proving ideal closure under unions.

If $B\subseteq A$, then $S\setminus A\subseteq S\setminus B$.
The upward closure of the filter therefore proves downward
closure of its dual. The argument from an ideal to a filter
uses the other De Morgan identity and the same reversed
inclusion. Finally, double complementation is the identity
on subsets of $S$.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, Definition 7.1 and equation (7.1), p.73.
**Definition:** A proper filter on S is an internal family of subsets
containing S, excluding empty, closed under binary intersections and upward inclusion.
**Rationale:** Its members represent a coherent notion of large subsets.
**Formalization:** The carrier is a set in V, as is the filter itself;
nonemptiness of S follows from the two properness fields. -/
structure IsFilterOn (F S : V) : Prop where
  subset_power : F ⊆ˢ power S
  whole_mem : S ∈ˢ F
  empty_not_mem : ¬ (empty : V) ∈ˢ F
  inter_mem : ∀ {A B : V}, A ∈ˢ F → B ∈ˢ F → inter A B ∈ˢ F
  upwards : ∀ {A B : V}, A ∈ˢ F → B ⊆ˢ S → A ⊆ˢ B → B ∈ˢ F

/-- **Source:** Jech, Chapter 7, Definition 7.1 and equation (7.2), p.73.
**Definition:** A proper ideal on S is an internal family of subsets
containing empty, excluding S, closed under binary unions and downward inclusion.
**Rationale:** Its members represent the small subsets of the carrier.
**Formalization:** Downward closure inherits the carrier bound from the larger member. -/
structure IsIdealOn (I S : V) : Prop where
  subset_power : I ⊆ˢ power S
  empty_mem : (empty : V) ∈ˢ I
  whole_not_mem : ¬ S ∈ˢ I
  union_mem : ∀ {A B : V}, A ∈ˢ I → B ∈ˢ I → binUnion A B ∈ˢ I
  downwards : ∀ {A B : V}, A ∈ˢ I → B ⊆ˢ A → B ∈ˢ I

/-- **Source:** Jech, Chapter 7, carrier condition in Definition 7.1, p.73.
**Statement:** Every filter member is a subset of its carrier.
**Proof:** Apply the stored power-set bound.
**Formalization:** This helper makes the ambient set restriction explicit. -/
theorem IsFilterOn.mem_subset {F S A : V} (hF : IsFilterOn F S) (hA : A ∈ˢ F) :
    A ⊆ˢ S := mem_power.mp (hF.subset_power A hA)

/-- **Source:** Jech, Chapter 7, properness in Definition 7.1, p.73.
**Statement:** A filter member cannot be empty.
**Proof:** Empty membership would contradict properness.
**Formalization:** Includes the whole carrier as a special case. -/
theorem IsFilterOn.member_ne_empty {F S A : V} (hF : IsFilterOn F S) (hA : A ∈ˢ F) :
    A ≠ empty := fun he => hF.empty_not_mem (he ▸ hA)

/-- **Source:** Jech, Chapter 7, nonempty carrier in Definition 7.1, p.73.
**Statement:** The carrier of a proper filter is nonempty.
**Proof:** The carrier is a filter member.
**Formalization:** Shows that the source nonemptiness assumption is built into properness. -/
theorem IsFilterOn.carrier_ne_empty {F S : V} (hF : IsFilterOn F S) : S ≠ empty :=
  hF.member_ne_empty hF.whole_mem

/-- **Source:** Jech, Chapter 7, carrier condition for ideals, p.73.
**Statement:** Every ideal member is a subset of its carrier.
**Proof:** Apply the stored power-set bound.
**Formalization:** Ideals and filters use the same actual subset carrier. -/
theorem IsIdealOn.mem_subset {I S A : V} (hI : IsIdealOn I S) (hA : A ∈ˢ I) :
    A ⊆ˢ S := mem_power.mp (hI.subset_power A hA)

/-- **Source:** Jech, Chapter 7, properness of an ideal, p.73.
**Statement:** The carrier of a proper ideal is nonempty.
**Proof:** If the carrier were empty, empty membership would violate properness.
**Formalization:** No separate inhabited-set assumption is needed. -/
theorem IsIdealOn.carrier_ne_empty {I S : V} (hI : IsIdealOn I S) : S ≠ empty :=
  fun he => hI.whole_not_mem (he.symm ▸ hI.empty_mem)

/-- **Source:** Jech, Chapter 7, duality after equation (7.2), p.73.
**Definition:** The dual family consists of carrier subsets whose relative
complements belong to the original family.
**Rationale:** Relative complementation exchanges largeness and smallness.
**Formalization:** Bounded Separation constructs the family; its equivalence
with the source complement-image construction is proved below. -/
noncomputable def dualFamily (S F : V) : V :=
  sep (power S) (fun A => diff S A ∈ˢ F)

/-- **Source:** Jech, Chapter 7, membership in a dual family, p.73.
**Statement:** Dual-family membership is exactly the subset bound and
original-family membership of the complement.
**Proof:** Expand Separation and power-set membership.
**Formalization:** No filter or ideal premise is required for this identity. -/
theorem mem_dualFamily {S F A : V} :
    A ∈ˢ dualFamily S F ↔ A ⊆ˢ S ∧ diff S A ∈ˢ F := by
  rw [dualFamily, mem_sep, mem_power_iff_subset]

/-- **Source:** Jech, Chapter 7, exact complement-image duality, p.73.
**Statement:** On a family of carrier subsets, the dual is precisely the
image under relative complementation.
**Proof:** Double complementation supplies the preimage in each direction.
**Formalization:** Identifies the bounded definition with the source's displayed family. -/
theorem dualFamily_eq_image {S F : V} (hF : F ⊆ˢ power S) :
    dualFamily S F = image (diff S) F := by
  apply ext
  intro A
  constructor
  · intro h
    have hm := mem_dualFamily.mp h
    exact mem_image.mpr ⟨diff S A, hm.2, (relativeComplement_involution hm.1).symm⟩
  · intro h
    obtain ⟨B, hB, rfl⟩ := mem_image.mp h
    exact mem_dualFamily.mpr ⟨sep_subset,
      (relativeComplement_involution (mem_power.mp (hF B hB))).symm ▸ hB⟩

/-- **Source:** Jech, Chapter 7, symmetry of filter–ideal duality, p.73.
**Statement:** Taking the dual twice recovers a family of carrier subsets.
**Proof:** Expand both membership conditions and cancel double complementation.
**Formalization:** The explicit subset bound excludes off-carrier members. -/
theorem dualFamily_involutive {S F : V} (hF : F ⊆ˢ power S) :
    dualFamily S (dualFamily S F) = F := by
  apply ext
  intro A
  constructor
  · intro h
    have hA := mem_dualFamily.mp h
    have hh := (mem_dualFamily.mp hA.2).2
    rwa [relativeComplement_involution hA.1] at hh
  · intro hA
    have hAS := mem_power.mp (hF A hA)
    exact mem_dualFamily.mpr ⟨hAS, mem_dualFamily.mpr
      ⟨sep_subset, (relativeComplement_involution hAS).symm ▸ hA⟩⟩

/-- **Source:** Jech, Chapter 7, order reversal by complementation, p.73.
**Statement:** Inclusion of sets reverses the inclusion of their relative complements.
**Proof:** Missing the larger set implies missing its subset.
**Formalization:** Valid without any filter premise. -/
theorem complement_antitone {S A B : V} (hAB : A ⊆ˢ B) :
    diff S B ⊆ˢ diff S A := by
  intro x hx
  have h := mem_diff.mp hx
  exact mem_diff.mpr ⟨h.1, fun ha => h.2 (hAB x ha)⟩

/-- **Source:** Jech, Chapter 7, filter–ideal duality, p.73.
**Statement:** The dual of a proper filter is a proper ideal.
**Proof:** De Morgan laws exchange finite closure, and complementation
reverses inclusion.
**Formalization:** The dual remains an internal set of carrier subsets. -/
theorem IsFilterOn.dual {F S : V} (hF : IsFilterOn F S) :
    IsIdealOn (dualFamily S F) S := by
  refine ⟨sep_subset, ?_, ?_, ?_, ?_⟩
  · apply mem_dualFamily.mpr
    exact ⟨empty_subset S, (relativeComplement_empty S).symm ▸ hF.whole_mem⟩
  · intro h
    have hm := (mem_dualFamily.mp h).2
    rw [relativeComplement_whole] at hm
    exact hF.empty_not_mem hm
  · intro A B hA hB
    have ha := mem_dualFamily.mp hA
    have hb := mem_dualFamily.mp hB
    apply mem_dualFamily.mpr
    refine ⟨?_, ?_⟩
    · intro x hx
      exact (mem_binUnion.mp hx).elim (ha.1 x) (hb.1 x)
    · rw [relativeComplement_binUnion]
      exact hF.inter_mem ha.2 hb.2
  · intro A B hA hBA
    have ha := mem_dualFamily.mp hA
    exact mem_dualFamily.mpr ⟨Subset.trans hBA ha.1,
      hF.upwards ha.2 sep_subset (complement_antitone hBA)⟩

/-- **Source:** Jech, Chapter 7, ideal–filter duality, p.73.
**Statement:** The dual of a proper ideal is a proper filter.
**Proof:** Use the other De Morgan law and reversed inclusion.
**Formalization:** Together with involution, this proves both directions of duality. -/
theorem IsIdealOn.dual {I S : V} (hI : IsIdealOn I S) :
    IsFilterOn (dualFamily S I) S := by
  refine ⟨sep_subset, ?_, ?_, ?_, ?_⟩
  · exact mem_dualFamily.mpr
      ⟨Subset.refl S, (relativeComplement_whole S).symm ▸ hI.empty_mem⟩
  · intro h
    have hm := (mem_dualFamily.mp h).2
    rw [relativeComplement_empty] at hm
    exact hI.whole_not_mem hm
  · intro A B hA hB
    have ha := mem_dualFamily.mp hA
    have hb := mem_dualFamily.mp hB
    apply mem_dualFamily.mpr
    refine ⟨Subset.trans (inter_subset_left _ _) ha.1, ?_⟩
    rw [relativeComplement_inter]
    exact hI.union_mem ha.2 hb.2
  · intro A B hA hBS hAB
    exact mem_dualFamily.mpr ⟨hBS,
      hI.downwards (mem_dualFamily.mp hA).2 (complement_antitone hAB)⟩

end Jech.Chapter07
