import Jech.Chapter10.NormalMeasureConstruction
import Jech.Chapter08.SmallSubsetFilters
import Jech.Chapter08.SmallSubsetOrdinalClubs

/-!
# Fine measures on spaces of small subsets

## Requiring each point to appear almost everywhere

An ordinary measure on a cardinal distinguishes large sets of
ordinals. To describe stronger compactness properties, replace
the individual ordinals by small subsets of a larger set $A$.
The underlying space is

$$P_\kappa(A)=\{x\subseteq A:|x|<\kappa\}.$$

For a small prescribed set $b$, its cone is

$$\widehat b=\{x\in P_\kappa(A):b\subseteq x\}.$$

A **fine measure** is a $\kappa$-complete ultrafilter on this
space that contains these cones. It is enough to require the
singleton cones: completeness then combines the fewer than
$\kappa$ requirements in any one small set $b$. Fineness says
that every fixed point of $A$ appears in almost every small
subset. The exceptional subsets may depend on the point.

If $|A|\geq\kappa$, a fine measure cannot concentrate on one
small subset $x$. Such concentration, together with fineness,
would require every point of $A$ to belong to $x$, contradicting
the size bound on $x$. Nonprincipality is therefore a consequence
of the definition and the size of $A$.

## Normality and element-selecting functions

Normality adds the generalized diagonal intersection law from
Chapter 8. For an actual family $\langle X_a:a\in A\rangle$
of large sets, its diagonal is

$$\mathop{\triangle}_{a\in A}X_a
=\{x\in P_\kappa(A):x\in X_a\text{ for every }a\in x\}.$$

Each point $x$ tests only the coordinates it contains. The
equivalent function formulation is especially useful: if a
function $f:P_\kappa(A)\to A$ selects an element of $x$ on a
large family of inputs, it is constant on a large subfamily.
The formal statement uses the exact fibre, so the chosen
constant and the large set are both visible.

<details class="proof" markdown="1">
<summary>Proof of the fineness and normality criteria</summary>

For a small set $b$, form the actual family of singleton cones
indexed by its members. This family has size at most $|b|$.
Its intersection is contained in the cone above $b$, which is
therefore large by completeness and upward closure.

In an ultrafilter, a subset is positive exactly when it belongs
to the ultrafilter. The generalized pressing-down theorem of
Chapter 8 thus gives the forward normality implication.

Conversely, suppose a diagonal fails to be large. Its complement
is large. Every point in that complement has a coordinate it
contains whose large set it fails to meet. Choice selects such
a coordinate at each point. Extend this selected graph to the
whole small-subset space using a fixed element of $A$. The
function criterion gives a large constant fibre. That fibre
avoids the large set at its constant coordinate, contradicting
properness of the filter.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07 Jech.Chapter08

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, fine measures following Definition 10.23, p.136.
**Definition:** A fine measure is a complete ultrafilter on the actual small-subset carrier containing each singleton cone.
**Rationale:** Completeness combines singleton requirements into every small cone.
**Formalization:** The carrier is the existing internal P_kappa(A); cardinalhood and the size lower bound are separate hypotheses of the corresponding consequences. -/
structure IsFineMeasure (hAC : AxiomOfChoice V) (U k A : V) : Prop
    extends IsUltrafilterOn U (smallCardinalSubsets hAC A k) where
  small_inter_mem : ∀ {H : V}, H ⊆ˢ U → CardinalLT H k →
    familyInter (smallCardinalSubsets hAC A k) H ∈ˢ U
  fine : IsFineSmallSubsetFilter hAC U k A

/-- **Source:** Jech, Chapter 10, completeness in the fine-measure definition, p.136.
**Statement:** A fine measure has the established complete-filter structure on the same small-subset space.
**Proof:** Retain its filter laws and its small-intersection field.
**Formalization:** No carrier or family is replaced. -/
theorem IsFineMeasure.toIsKappaCompleteFilterOn {hAC : AxiomOfChoice V} {U k A : V}
    (hU : IsFineMeasure hAC U k A) :
    IsKappaCompleteFilterOn U (smallCardinalSubsets hAC A k) k :=
  ⟨hU.toIsFilterOn, hU.small_inter_mem⟩

/-- **Source:** Jech, Chapter 10, the small-cone definition of fineness, p.136.
**Statement:** A fine measure contains the cone above every small subset.
**Proof:** Intersect its actual small family of singleton cones and use upward closure.
**Formalization:** The image-family size is bounded explicitly; the empty seed is included. -/
theorem IsFineMeasure.cone_mem {hAC : AxiomOfChoice V} {U k A b : V}
    (hU : IsFineMeasure hAC U k A) (hk : IsCardinal k)
    (hb : b ∈ˢ smallCardinalSubsets hAC A k) :
    smallSubsetCone hAC k A b ∈ˢ U := by
  let H := image (fun a => smallSubsetCone hAC k A (sing a)) b
  have hb' := (mem_smallCardinalSubsets hAC).mp hb
  have hbsmall : CardinalLT b k := by
    apply (cardinality_lt_iff hAC).mp
    rw [cardinality_of_cardinal hAC hk]
    exact hb'.2
  have hH : H ⊆ˢ U := by
    intro X hX
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hX
    exact hU.fine a (hb'.1 a ha)
  have hi := hU.small_inter_mem hH (smallSubsets_image_small hAC hbsmall _)
  apply hU.upwards hi sep_subset
  intro x hx
  have hx' := mem_familyInter.mp hx
  refine (mem_smallSubsetCone hAC).mpr ⟨hx'.1, ?_⟩
  intro a ha
  have hc := hx'.2 _ (mem_image.mpr ⟨a, ha, rfl⟩)
  exact ((mem_smallSubsetCone hAC).mp hc).2 a (mem_sing.mpr rfl)

/-- **Source:** Jech, Chapter 10, nonprincipality implicit in fine measures, p.136.
**Statement:** A fine measure over a base of size at least kappa is nonprincipal.
**Proof:** A principal point must belong to every singleton cone and hence contain the entire base, contradicting its small size.
**Formalization:** Uses the actual point supplied by the ultrafilter principal-point theorem. -/
theorem IsFineMeasure.nonprincipal {hAC : AxiomOfChoice V} {U k A : V}
    (hU : IsFineMeasure hAC U k A) (hk : IsCardinal k) (hlarge : CardinalLE k A) :
    ¬ IsPrincipalFilterOn U (smallCardinalSubsets hAC A k) := by
  intro hp
  obtain ⟨x, hx, he⟩ := hU.toIsUltrafilterOn.principal_iff_point.mp hp
  have hAx : A ⊆ˢ x := by
    intro a ha
    have hc := hU.fine a ha
    rw [he] at hc
    have hxc := (mem_principalFilter.mp hc).2 x (mem_sing.mpr rfl)
    exact ((mem_smallSubsetCone hAC).mp hxc).2 a (mem_sing.mpr rfl)
  have hs : CardinalLT x k := by
    apply (cardinality_lt_iff hAC).mp
    rw [cardinality_of_cardinal hAC hk]
    exact ((mem_smallCardinalSubsets hAC).mp hx).2
  exact (cardinalLT_iff.mp hs).2 (hlarge.trans (cardinalLE_of_subset hAx))

/-- **Source:** Jech, Chapter 10, normal fine measures before Definition 10.24, p.136.
**Definition:** A normal fine measure is a fine measure with generalized diagonal closure.
**Rationale:** It combines the complete ultrafilter and normal small-subset filter interfaces.
**Formalization:** Both structures concern the identical internal family and carrier. -/
structure IsNormalFineMeasure (hAC : AxiomOfChoice V) (U k A : V) : Prop
    extends IsFineMeasure hAC U k A where
  normal : IsNormalSmallSubsetFilterOn hAC U k A

/-- **Source:** Jech, Chapter 10, the constant-function characterization of normal fine measures, p.136.
**Definition:** Every total A-valued graph selecting an element of its input on a large family has a large constant fibre.
**Rationale:** This is the function formulation stated immediately before Definition 10.24.
**Formalization:** The whole graph, the large family, and the exact constant fibre are internal sets. -/
def HasFineMeasurePressingDown (hAC : AxiomOfChoice V) (U k A : V) : Prop :=
  ∀ f, IsFunctionFrom f (smallCardinalSubsets hAC A k) A →
    ∀ S, S ∈ˢ U → (∀ x, x ∈ˢ S → value f x ∈ˢ x) →
      ∃ a, a ∈ˢ A ∧ stationaryFiber f S a ∈ˢ U

/-- **Source:** Jech, Chapter 10, large and positive families for fine ultrafilters, p.136.
**Statement:** A small-subset family is positive for an ultrafilter exactly when it belongs to that ultrafilter.
**Proof:** Use the ultrafilter decision law and exclusion of a member's complement.
**Formalization:** Positivity retains the precise carrier bound. -/
theorem smallSubsetPositive_iff_large {hAC : AxiomOfChoice V} {U k A S : V}
    (hU : IsUltrafilterOn U (smallCardinalSubsets hAC A k)) :
    IsSmallSubsetFilterPositive hAC U k A S ↔ S ∈ˢ U := by
  constructor
  · intro h
    rcases hU.decides h.1 with hs | hc
    · exact hs
    · exact (h.2 hc).elim
  · intro h
    exact ⟨hU.mem_subset h, hU.complement_not_mem h⟩

/-- **Source:** Jech, Chapter 10, forward normality criterion for fine measures, p.136.
**Statement:** A normal fine measure on a nonempty base has the stated constant-fibre property.
**Proof:** Restrict the total graph to its large selecting domain and apply generalized positive pressing down.
**Formalization:** The exact restricted and original fibres agree pointwise. -/
theorem IsNormalFineMeasure.pressingDown {hAC : AxiomOfChoice V} {U k A : V}
    (hU : IsNormalFineMeasure hAC U k A) (hA : ∃ a, a ∈ˢ A) :
    HasFineMeasurePressingDown hAC U k A := by
  intro f _ S hS hc
  let g := graph S (value f)
  have hg : IsFunctionOn g S := ⟨graph_isFunction S (value f), dom_graph S (value f)⟩
  have hpos := (smallSubsetPositive_iff_large hU.toIsUltrafilterOn).mpr hS
  obtain ⟨a, ha, hF⟩ := hU.normal.positive_fibre hA hpos hg (by
    intro x hx _
    rw [show value g x = value f x from value_graph_on S _ hx]
    exact hc x hx)
  have he : stationaryFiber g S a = stationaryFiber f S a := by
    apply ext
    intro x
    rw [mem_stationaryFiber, mem_stationaryFiber]
    constructor <;> intro hx
    · exact ⟨hx.1, (value_graph_on S (value f) hx.1).symm.trans hx.2⟩
    · exact ⟨hx.1, (value_graph_on S (value f) hx.1).trans hx.2⟩
  exact ⟨a, ha, he ▸ ((smallSubsetPositive_iff_large hU.toIsUltrafilterOn).mp hF)⟩

/-- **Source:** Jech, Chapter 10, converse normality criterion for fine measures, p.136.
**Statement:** The stated constant-fibre property makes a fine measure normal.
**Proof:** Select a failing coordinate on the large complement of a failed diagonal and totalize the selected graph; its large constant fibre contradicts the corresponding large coordinate set.
**Formalization:** Bounded Choice constructs the actual failing-coordinate graph, and a supplied base point handles totalization.
**Axiom note:** The existing explicit Choice parameter supplies the bounded selection. -/
theorem IsFineMeasure.normal_of_pressingDown {hAC : AxiomOfChoice V} {U k A : V}
    (hU : IsFineMeasure hAC U k A) (hA : ∃ a, a ∈ˢ A)
    (hp : HasFineMeasurePressingDown hAC U k A) :
    IsNormalFineMeasure hAC U k A := by
  classical
  refine ⟨hU, ⟨hU.toIsKappaCompleteFilterOn, hU.fine, ?_⟩⟩
  intro t ht
  apply Classical.byContradiction
  intro hn
  let P := smallCardinalSubsets hAC A k
  let S := diff P (smallSubsetDiagonal hAC k A t)
  have hS : S ∈ˢ U := (hU.toIsUltrafilterOn.not_mem_iff_complement sep_subset).mp hn
  have hex : ∀ x, x ∈ˢ S → ∃ a, a ∈ˢ A ∧ a ∈ˢ x ∧ ¬ x ∈ˢ value t a := by
    intro x hx
    have hd := mem_diff.mp hx
    apply Classical.byContradiction
    intro hnone
    apply hd.2
    refine (mem_smallSubsetDiagonal hAC).mpr ⟨hd.1, ?_⟩
    intro a ha
    apply Classical.byContradiction
    intro hnot
    exact hnone ⟨a, ((mem_smallCardinalSubsets hAC).mp hd.1).1 a ha, ha, hnot⟩
  obtain ⟨f, hf, hbad⟩ := hAC.select S A (fun x a => a ∈ˢ x ∧ ¬ x ∈ˢ value t a) hex
  obtain ⟨a₀, ha₀⟩ := hA
  let G : V → V := fun x => if x ∈ˢ S then value f x else a₀
  let g := graph P G
  have hg : IsFunctionFrom g P A := by
    apply graph_isFunctionFrom
    intro x _
    change (if x ∈ˢ S then value f x else a₀) ∈ˢ A
    by_cases hx : x ∈ˢ S
    · rw [ite_eq_left hx]
      exact function_value_mem hf hx
    · rw [ite_eq_right hx]
      exact ha₀
  have hge : ∀ x, x ∈ˢ S → value g x = value f x := by
    intro x hx
    rw [show value g x = G x from value_graph_on P G (mem_diff.mp hx).1]
    exact ite_eq_left hx
  obtain ⟨a, ha, hF⟩ := hp g hg S hS (fun x hx => (hge x hx).symm ▸ (hbad x hx).1)
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr
    (hU.member_ne_empty (hU.inter_mem hF (function_value_mem ht ha)))
  have hxF := mem_stationaryFiber.mp (mem_inter.mp hx).1
  have hb := (hbad x hxF.1).2
  rw [(hge x hxF.1).symm.trans hxF.2] at hb
  exact hb (mem_inter.mp hx).2

/-- **Source:** Jech, Chapter 10, equivalence of the two normality formulations, p.136.
**Statement:** A fine measure over a nonempty base is normal exactly when it has the element-selection constant-fibre property.
**Proof:** Combine the two proved implications.
**Formalization:** The diagonal and function formulations apply to the same actual fine measure. -/
theorem fineMeasure_normal_iff_pressingDown {hAC : AxiomOfChoice V} {U k A : V}
    (hU : IsFineMeasure hAC U k A) (hA : ∃ a, a ∈ˢ A) :
    IsNormalFineMeasure hAC U k A ↔ HasFineMeasurePressingDown hAC U k A :=
  ⟨fun h => h.pressingDown hA, hU.normal_of_pressingDown hA⟩

end Jech.Chapter10
