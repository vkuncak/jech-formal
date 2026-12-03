import Jech.Chapter11.ProductMaps

/-!
# Interleaving Baire coordinates in the product topology

Chapter 4 constructed the homeomorphism that interleaves two Baire
points: one supplies the even coordinates and the other the odd
coordinates. Its square topology was described by finite coordinate
observations. Chapter 11 describes products by open rectangles. Before
using the interleaving map in the projective hierarchy, we identify
these two actual topology families.

The identification preserves the original carriers and graphs. It
lets the universal-set argument use the already verified coordinate
interleaving and its verified continuous inverse.

<details class="proof" markdown="1">
<summary>Proof that the two square topologies agree</summary>

For either topology, a map into the square is continuous exactly when
its two coordinate maps are continuous. Apply this characterization
to the identity graph in each direction. Continuity of the identity
means that every open set for the target topology is open for the
source topology, because its inverse image is the same set. The two
inclusions establish equality. Transport the existing interleaving
homeomorphism across this equality.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, the Baire-square homeomorphism used in Lemma 11.8, p.145;
Chapter 4, Exercise 4.17(i), p.45.
**Statement:** The finite-observation square topology is exactly the rectangle product topology.
**Proof:** Both product criteria make the identity graph continuous in both directions.
**Formalization:** An equality of actual topology sets on the unchanged Cartesian carrier. -/
theorem baireSquareTopology_eq_productTopology :
    (baireSquareTopology : V) =
      productTopology baireTopology baireSpace baireTopology baireSpace := by
  classical
  let P : V := prod baireSpace baireSpace
  let T : V := productTopology baireTopology baireSpace baireTopology baireSpace
  have hT : IsTopologyOn T P := productTopology_isTopology baire_isTopology baire_isTopology
  have hid : IsFunctionFrom (identityOrderMap P) P P := (identityOrderMap_bijective P).1
  have hcoords := (continuous_to_baireSquare_iff baireSquare_isTopology hid).mp
    (continuous_identityMap baireSquare_isTopology)
  have hz : (empty : V) ∈ˢ vnat 2 := mem_vsucc.mpr (Or.inl (self_mem_vsucc empty))
  have ho : vsucc (empty : V) ∈ˢ vnat 2 := self_mem_vsucc (vsucc empty)
  have hforward : IsContinuousFrom (identityOrderMap P) P baireSquareTopology P T := by
    apply continuous_product_of_coordinates baireSquare_isTopology hid
    · simpa only [baireSquareFactor_zero] using hcoords empty hz
    · simpa only [baireSquareFactor_one] using hcoords (vsucc empty) ho
  have hreverse : IsContinuousFrom (identityOrderMap P) P T P baireSquareTopology := by
    apply (continuous_to_baireSquare_iff hT hid).mpr
    intro i _
    by_cases hi : i = empty
    · subst i
      have he : graph P (fun p => baireSquareFactor (value (identityOrderMap P) p) empty) =
          firstProjection baireSpace baireSpace := by
        apply graph_congr_on
        intro p hp
        rw [value_identityOrderMap hp, baireSquareFactor_zero]
      exact he.symm ▸ firstProjection_continuous baire_isTopology baire_isTopology
    · have he : graph P (fun p => baireSquareFactor (value (identityOrderMap P) p) i) =
          secondProjection baireSpace baireSpace := by
        apply graph_congr_on
        intro p hp
        rw [value_identityOrderMap hp, baireSquareFactor, ite_eq_right hi]
      exact he.symm ▸ secondProjection_continuous baire_isTopology baire_isTopology
  have hidpre : ∀ U, U ⊆ˢ P → inverseImage (identityOrderMap P) U = U := by
    intro U hU
    change inverseImage (subspaceInclusionMap P) U = U
    rw [subspaceInclusionMap_preimage]
    exact ext (fun x => ⟨fun hx => (mem_inter.mp hx).2,
      fun hx => mem_inter.mpr ⟨hU x hx, hx⟩⟩)
  apply ext
  intro U
  constructor
  · intro hU
    have h := hreverse.2 U hU
    rwa [hidpre U (baireSquare_isTopology.open_subset hU)] at h
  · intro hU
    have h := hforward.2 U hU
    rwa [hidpre U (hT.open_subset hU)] at h

/-- **Source:** Jech, the homeomorphism h in Lemma 11.8, p.145.
**Statement:** The actual even-odd interleaving graph is a homeomorphism for the rectangle product topology.
**Proof:** Rewrite the already checked interleaving theorem by the square-topology identity.
**Formalization:** Reuses the original internal map and inverse, rather than postulating an equivalence. -/
theorem baireInterleave_product_homeomorphism :
    IsHomeomorphismFrom (baireInterleaveMap : V) (prod baireSpace baireSpace)
      (productTopology baireTopology baireSpace baireTopology baireSpace)
      baireSpace baireTopology := by
  rw [← baireSquareTopology_eq_productTopology]
  exact baireInterleaveMap_homeomorphism

end Jech.Chapter11
