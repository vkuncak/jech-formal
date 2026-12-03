import Jech.Chapter07.UniformFilters
import Jech.Chapter07.IndependentFamilies

/-!
# Prescribing the decisions of a uniform ultrafilter

## One extension for every binary prescription

Let $\mathcal A$ be an independent family on an infinite cardinal
$\kappa$. A subset $B\subseteq\mathcal A$ describes a yes-or-no
prescription: members of $B$ should belong to the ultrafilter, while
members of $\mathcal A\setminus B$ should have their complements in it.
Add all co-small subsets of $\kappa$. The generator family is

$$G_B=\{X\subseteq\kappa:|\kappa\setminus X|<\kappa\}
\;\cup B\;\cup\{\kappa\setminus X:X\in\mathcal A\setminus B\}.$$

This is equation **(7.5)**, encoding a binary function by the subset on
which its value is one. The formalization below also proves the literal
function-indexed version using the two fibres of an internal binary map.

<details class="proof" markdown="1">
<summary>Finite consistency and distinct prescriptions</summary>

Consider a finite subfamily of generators. Intersect its co-small
requirements, obtaining one co-small set $K$. Its remaining requirements
specify finitely many positive and negative members of $\mathcal A$.
The two lists are disjoint, since the same member cannot both belong to
$B$ and fail to belong to $B$.

Independence gives a cell $C$ of size $\kappa$ satisfying the positive
and negative requirements. The exceptional set $\kappa\setminus K$ is
smaller than $\kappa$, so it cannot exhaust $C$. A surviving point lies
in every generator of the finite subfamily. Thus $G_B$ has the finite
intersection property, and the ultrafilter extension theorem applies.
The extension is uniform because it contains all co-small sets.

If two prescriptions differ on a member $X$ of $\mathcal A$, one extension
contains $X$ and the other contains its complement. These extensions
cannot be equal. This gives the injection needed for the counting theorem.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, equation (7.5), p.76.
**Definition:** Add co-small sets, positive prescribed members, and complements of negative prescribed members.
**Rationale:** A subset of the independent family encodes a binary decision function.
**Formalization:** All three generator families are actual internal sets. -/
noncomputable def uniformGenerators (k A B : V) : V :=
  binUnion (coSmallFilter k) (binUnion B (image (diff k) (diff A B)))

/-- **Source:** Jech, Chapter 7, generator cases in (7.5), p.76.
**Statement:** Every generator is co-small, positive, or the complement of a negative member.
**Proof:** Expand the unions, image, and difference.
**Formalization:** The negative member witness is retained explicitly. -/
theorem mem_uniformGenerators {k A B X : V} : X ∈ˢ uniformGenerators k A B ↔
    X ∈ˢ coSmallFilter k ∨ X ∈ˢ B ∨
      ∃ Y, Y ∈ˢ A ∧ ¬ Y ∈ˢ B ∧ X = diff k Y := by
  rw [uniformGenerators,mem_binUnion,mem_binUnion]
  constructor
  · intro h
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨Y,hY,he⟩ := mem_image.mp h
      exact Or.inr (Or.inr ⟨Y,(mem_diff.mp hY).1,(mem_diff.mp hY).2,he⟩)
  · intro h
    rcases h with h | h | ⟨Y,hY,hn,he⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (mem_image.mpr ⟨Y,mem_diff.mpr ⟨hY,hn⟩,he⟩))

/-- **Source:** Jech, Chapter 7, carrier bounds in (7.5), p.76.
**Statement:** Every prescribed generator is a subset of the carrier.
**Proof:** Use the independent-family bounds and relative complementation.
**Formalization:** This supplies the power-set bound required for finite consistency. -/
theorem uniformGenerators_subset {k A B : V} (hA : A ⊆ˢ power k) (hB : B ⊆ˢ A) :
    uniformGenerators k A B ⊆ˢ power k := by
  intro X hX
  rcases mem_uniformGenerators.mp hX with h | h | ⟨Y,_hY,_hn,rfl⟩
  · exact mem_power.mpr (mem_coSmallFilter.mp h).1
  · exact hA X (hB X h)
  · exact mem_power.mpr (fun _ hx => (mem_diff.mp hx).1)

/-- **Source:** Jech, Chapter 7, finite consistency of (7.5), p.76.
**Statement:** Every prescription on an independent family, together with all co-small sets, has the finite intersection property.
**Proof:** Separate finite positive and negative requirements, take their full-size independent cell, and remove the small co-small exception.
**Formalization:** Negative parameters are recovered by the involutive complement map, which preserves finiteness.
**Axiom note:** AC is explicit for the co-small filter's general cardinal bounds. -/
theorem uniformGenerators_finiteIntersectionProperty (hAC : AxiomOfChoice V)
    {k A B : V} (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (hA : IsIndependentFamily A k) (hB : B ⊆ˢ A) :
    HasFiniteIntersectionProperty (uniformGenerators k A B) k := by
  have hbase := coSmallFilter_isFilter hAC hk hω
  refine ⟨uniformGenerators_subset hA.1 hB,?_⟩
  intro H hH hHG
  let H0 := inter H (coSmallFilter k)
  let U := inter H B
  let W := inter (diff A B) (image (diff k) H)
  have hH0fin : FiniteSet H0 := finiteSet_subset hH (fun _ hx => (mem_inter.mp hx).1)
  have hH0base : H0 ⊆ˢ coSmallFilter k := fun _ hx => (mem_inter.mp hx).2
  have hUfin : FiniteSet U := finiteSet_subset hH (fun _ hx => (mem_inter.mp hx).1)
  have hWfin : FiniteSet W := finiteSet_subset (finiteSet_image hH (diff k))
    (fun _ hx => (mem_inter.mp hx).2)
  have hUA : U ⊆ˢ A := fun X hx => hB X (mem_inter.mp hx).2
  have hWA : W ⊆ˢ A := fun _ hx => (mem_diff.mp (mem_inter.mp hx).1).1
  have hd : inter U W = empty := eq_empty (fun _ hx =>
    (mem_diff.mp (mem_inter.mp (mem_inter.mp hx).2).1).2 (mem_inter.mp (mem_inter.mp hx).1).2)
  have hcell := hA.2 U W hUfin hWfin hUA hWA hd
  let K := familyInter k H0
  have hK : K ∈ˢ coSmallFilter k := hbase.finite_familyInter hH0fin hH0base
  have hbad := (mem_coSmallFilter.mp hK).2
  have hsurvive := large_set_diff_nonempty hcell.symm.cardinalLE hbad
  have hpoint : ∃ x, x ∈ˢ diff (independentCell k U W) (diff k K) := by
    apply Classical.byContradiction
    intro hn
    exact hsurvive (eq_empty (fun x hx => hn ⟨x,hx⟩))
  obtain ⟨x,hx⟩ := hpoint
  have hxc := mem_sep.mp (mem_diff.mp hx).1
  have hxK : x ∈ˢ K := by
    apply Classical.byContradiction
    intro hn
    exact (mem_diff.mp hx).2 (mem_diff.mpr ⟨hxc.1,hn⟩)
  have hxH : x ∈ˢ familyInter k H := by
    apply mem_familyInter.mpr
    refine ⟨hxc.1,?_⟩
    intro Y hY
    rcases mem_uniformGenerators.mp (hHG Y hY) with h | h | ⟨Z,hZ,hn,he⟩
    · exact (mem_familyInter.mp hxK).2 Y (mem_inter.mpr ⟨hY,h⟩)
    · exact hxc.2.1 Y (mem_inter.mpr ⟨hY,h⟩)
    · have hZk := mem_power.mp (hA.1 Z hZ)
      have hZW : Z ∈ˢ W := by
        apply mem_inter.mpr
        refine ⟨mem_diff.mpr ⟨hZ,hn⟩,mem_image.mpr ⟨Y,hY,?_⟩⟩
        rw [he,relativeComplement_involution hZk]
      rw [he]
      exact mem_diff.mpr ⟨hxc.1,hxc.2.2 Z hZW⟩
  exact fun he => not_mem_empty x (he ▸ hxH)

/-- **Source:** Jech, Chapter 7, extension step in Theorem 7.6, p.76.
**Statement:** Every prescription on an independent family has a uniform ultrafilter extension.
**Proof:** Extend the proved finitely consistent generator family and use its co-small part for uniformity.
**Formalization:** The conclusion retains the complete generator-family inclusion.
**Axiom note:** The ultrafilter extension theorem uses the explicit AC premise. -/
theorem uniform_extension_prescribing (hAC : AxiomOfChoice V) {k A B : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (hA : IsIndependentFamily A k) (hB : B ⊆ˢ A) :
    ∃ U, IsUniformUltrafilterOn U k ∧ uniformGenerators k A B ⊆ˢ U := by
  obtain ⟨U,hU,hext⟩ := ultrafilter_of_finiteIntersectionProperty hAC
    (uniformGenerators_finiteIntersectionProperty hAC hk hω hA hB)
  exact ⟨U,hU.uniform_of_coSmall (fun X hX => hext X (mem_uniformGenerators.mpr (Or.inl hX))),hext⟩

/-- **Source:** Jech, Chapter 7, distinctness step in Theorem 7.6, p.76.
**Statement:** A proper filter cannot realize two different complete prescriptions on the same family.
**Proof:** A member on which the prescriptions differ would put both a set and its complement in the filter.
**Formalization:** This separates the combinatorial injectivity argument from the use of AC for selecting extensions. -/
theorem uniform_prescription_unique {k A B C U : V} (hU : IsFilterOn U k)
    (hB : B ⊆ˢ A) (hC : C ⊆ˢ A)
    (hBU : uniformGenerators k A B ⊆ˢ U) (hCU : uniformGenerators k A C ⊆ˢ U) : B = C := by
  have hsub : ∀ P Q, P ⊆ˢ A → Q ⊆ˢ A →
      uniformGenerators k A P ⊆ˢ U → uniformGenerators k A Q ⊆ˢ U → P ⊆ˢ Q := by
    intro P Q hP _hQ hPU hQU X hX
    apply Classical.byContradiction
    intro hn
    have hx := hPU X (mem_uniformGenerators.mpr (Or.inr (Or.inl hX)))
    have hc := hQU (diff k X) (mem_uniformGenerators.mpr (Or.inr (Or.inr ⟨X,hP X hX,hn,rfl⟩)))
    exact hU.complement_not_mem hx hc
  exact Subset.antisymm (hsub B C hB hC hBU hCU) (hsub C B hC hB hCU hBU)

/-- **Source:** Jech, Chapter 7, literal function formulation of (7.5), p.76.
**Statement:** For a binary function, the zero fibre is the complement in its domain of the one fibre.
**Proof:** Every value is exactly one of the two finite ordinals zero and one.
**Formalization:** Both fibres are actual inverse-image sets of an internal function graph. -/
theorem binary_zero_fibre {f A : V} (hf : IsFunctionFrom f A (vnat 2)) :
    diff A (inverseImage f (sing (vsucc empty))) = inverseImage f (sing empty) := by
  apply ext
  intro X
  rw [mem_diff,preimage_mem_iff hf,preimage_mem_iff hf,mem_sing,mem_sing]
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    rcases mem_two_iff.mp (function_value_mem hf h.1) with he | he
    · exact he
    · exact (h.2 ⟨h.1,he⟩).elim
  · intro h
    refine ⟨h.1,?_⟩
    intro hn
    have he : (vsucc empty : V) = empty := hn.2.symm.trans h.2
    exact not_mem_empty empty (he ▸ mem_vsucc.mpr (Or.inr rfl))

/-- **Source:** Jech, Chapter 7, equation (7.5), p.76.
**Statement:** The subset prescription at the one fibre is exactly the book's binary-function generator family.
**Proof:** Substitute the zero-fibre identity into the generator definition.
**Formalization:** This proves the literal displayed family, including the two actual fibres. -/
theorem uniformGenerators_binary {k A f : V} (hf : IsFunctionFrom f A (vnat 2)) :
    uniformGenerators k A (inverseImage f (sing (vsucc empty))) =
      binUnion (coSmallFilter k) (binUnion (inverseImage f (sing (vsucc empty)))
        (image (diff k) (inverseImage f (sing empty)))) := by
  rw [uniformGenerators,binary_zero_fibre hf]

end Jech.Chapter07
