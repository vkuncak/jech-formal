import Jech.Chapter11.BorelSubspaces

/-!
# Coordinate maps for product representations

## Keeping the point while changing its witness

The analytic-set arguments use a point $x$ together with an auxiliary
parameter that witnesses membership. We often change only that
parameter: swap the two coordinates of a graph, decode one row of
a Baire code, or apply a homeomorphism to the witness space.
The maps below make these changes explicit on the actual product
carriers and prove their continuity.

A product of two continuous maps is continuous because its two
coordinates are continuous. Swapping coordinates is a homeomorphism,
with the reverse swap as its inverse. In particular, the closed
graph of a continuous map can be viewed with either coordinate
first. For a general point space $X$, the map
$(x,y)\mapsto(x,y_{(n)})$ is continuous on $X\times\mathcal N$;
this is the coordinate map needed to combine closed projection
witnesses without changing $x$.

<details class="proof" markdown="1">
<summary>Proof of the product-map laws</summary>

Evaluate the product graph on a pair. Its first coordinate is the
first factor map after the first projection, and its second coordinate
is the second factor map after the second projection. Compositions
of continuous maps are continuous, so the product continuity criterion
applies. The swap preserves both carrier bounds and applying it twice
returns the original pair. Function extensionality then identifies
the inverse graph with the reverse swap.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

private theorem product_coordinate_graph_eq {A B f : V} (hf : IsFunctionFrom f A B)
    (F : V → V) (hF : ∀ x, x ∈ˢ A → F x = value f x) : graph A F = f := by
  apply function_ext (graph_isFunction A F) hf.1 ((dom_graph A F).trans hf.2.1.symm)
  intro x hx
  have hxA := dom_graph A F ▸ hx
  rw [value_graph_on A F hxA]
  exact hF x hxA

/-- **Source:** Jech, unchanged coordinates in product constructions, pp.139–145.
**Statement:** The internal identity graph is continuous for every topology.
**Proof:** Its preimage of an open set is that same open set.
**Formalization:** Uses the already constructed identity graph on the exact carrier. -/
theorem continuous_identityMap {T X : V} (hT : IsTopologyOn T X) :
    IsContinuousFrom (identityOrderMap X) X T X T := by
  refine ⟨(identityOrderMap_bijective X).1, ?_⟩
  intro U hU
  have he : inverseImage (identityOrderMap X) U = U := by
    change inverseImage (subspaceInclusionMap X) U = U
    rw [subspaceInclusionMap_preimage]
    exact ext (fun x => ⟨fun hx => (mem_inter.mp hx).2,
      fun hx => mem_inter.mpr ⟨hT.open_subset hU x hx, hx⟩⟩)
  exact he.symm ▸ hU

/-- **Source:** Jech, coordinatewise maps on product spaces, pp.139–145.
**Definition:** Apply the specified graph to each coordinate of a product point.
**Rationale:** Supports separate transformations of a point and its auxiliary witness.
**Formalization:** The source is the actual Cartesian product and the result is an internal graph. -/
noncomputable def coordinateProductMap (X Y f g : V) : V :=
  graph (prod X Y) (fun p => kpair (value f (pairFirst p)) (value g (pairSecond p)))

/-- **Source:** Jech, product-map carrier bounds, pp.139–145.
**Statement:** Two actual functions induce an actual function between their Cartesian products.
**Proof:** Evaluate each function on its coordinate's carrier membership witness.
**Formalization:** Includes exact domain and range inclusion. -/
theorem coordinateProductMap_function {X Y A B f g : V}
    (hf : IsFunctionFrom f X A) (hg : IsFunctionFrom g Y B) :
    IsFunctionFrom (coordinateProductMap X Y f g) (prod X Y) (prod A B) :=
  graph_isFunctionFrom (fun _ hp => kpair_mem_prod.mpr
    ⟨function_value_mem hf (prod_coordinates hp).1,
      function_value_mem hg (prod_coordinates hp).2.1⟩)

/-- **Source:** Jech, exact product coordinate transformations, pp.139–145.
**Statement:** The product graph evaluates a pair by evaluating its two factor graphs.
**Proof:** Evaluate the graph and decode the ordered pair.
**Formalization:** Both input carrier bounds are explicit. -/
theorem value_coordinateProductMap {X Y f g x y : V} (hx : x ∈ˢ X) (hy : y ∈ˢ Y) :
    value (coordinateProductMap X Y f g) (kpair x y) = kpair (value f x) (value g y) := by
  rw [coordinateProductMap, value_graph_on _ _ (kpair_mem_prod.mpr ⟨hx, hy⟩),
    pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, continuous product transformations in Lemmas 11.2 and 11.6, pp.141–143.
**Statement:** A product of continuous maps is continuous for the actual product topologies.
**Proof:** Identify its coordinate graphs with compositions through the two projections.
**Formalization:** No informal identification of product carriers is used. -/
theorem coordinateProductMap_continuous {T X S Y R A Q B f g : V}
    (hT : IsTopologyOn T X) (hS : IsTopologyOn S Y)
    (hf : IsContinuousFrom f X T A R) (hg : IsContinuousFrom g Y S B Q) :
    IsContinuousFrom (coordinateProductMap X Y f g) (prod X Y) (productTopology T X S Y)
      (prod A B) (productTopology R A Q B) := by
  have h1 := hf.comp (firstProjection_continuous hT hS)
  have h2 := hg.comp (secondProjection_continuous hT hS)
  apply continuous_product_of_coordinates (productTopology_isTopology hT hS)
    (coordinateProductMap_function hf.1 hg.1)
  · have he : graph (prod X Y) (fun p => pairFirst (value (coordinateProductMap X Y f g) p)) =
        compose f (firstProjection X Y) := by
      apply product_coordinate_graph_eq h1.1
      intro p hp
      rw [coordinateProductMap, value_graph_on _ _ hp, pairFirst_kpair,
        value_compose_from hf.1 (firstProjection_function X Y) hp,
        firstProjection, value_graph_on _ _ hp]
    exact he.symm ▸ h1
  · have he : graph (prod X Y) (fun p => pairSecond (value (coordinateProductMap X Y f g) p)) =
        compose g (secondProjection X Y) := by
      apply product_coordinate_graph_eq h2.1
      intro p hp
      rw [coordinateProductMap, value_graph_on _ _ hp, pairSecond_kpair,
        value_compose_from hg.1 (secondProjection_function X Y) hp,
        secondProjection, value_graph_on _ _ hp]
    exact he.symm ▸ h2

/-- **Source:** Jech, reversing the continuous graph in Lemma 11.6, p.142.
**Definition:** The coordinate-swap graph on a product.
**Rationale:** A graph with input first becomes a relation with image point first.
**Formalization:** The swapped pair uses the same internal ordered-pair encoding. -/
noncomputable def productSwapMap (X Y : V) : V :=
  graph (prod X Y) (fun p => kpair (pairSecond p) (pairFirst p))

/-- **Source:** Jech, coordinate swap in product representations, p.142.
**Statement:** Swapping a product pair is a bijection onto the reverse product.
**Proof:** Both carrier bounds swap, equal swapped pairs have equal original coordinates,
and every reverse-product pair is the swap of its reverse.
**Formalization:** Supplies an actual bijection graph, including empty-factor cases. -/
theorem productSwapMap_bijective (X Y : V) :
    IsBijectionFrom (productSwapMap X Y) (prod X Y) (prod Y X) := by
  apply graph_isBijectionFrom
  · intro p hp
    exact kpair_mem_prod.mpr ⟨(prod_coordinates hp).2.1, (prod_coordinates hp).1⟩
  · intro p q hp hq he
    have h := kpair_inj he
    rw [(prod_coordinates hp).2.2, (prod_coordinates hq).2.2, h.1, h.2]
  · intro p hp
    refine ⟨kpair (pairSecond p) (pairFirst p),
      kpair_mem_prod.mpr ⟨(prod_coordinates hp).2.1, (prod_coordinates hp).1⟩, ?_⟩
    rw [pairSecond_kpair, pairFirst_kpair]
    exact (prod_coordinates hp).2.2.symm

/-- **Source:** Jech, literal reversal of product coordinates, p.142.
**Statement:** Evaluating the swap at a pair returns the reversed pair.
**Proof:** Evaluate its graph and decode both coordinates.
**Formalization:** The graph's input bound is retained. -/
theorem value_productSwapMap {X Y x y : V} (hx : x ∈ˢ X) (hy : y ∈ˢ Y) :
    value (productSwapMap X Y) (kpair x y) = kpair y x := by
  rw [productSwapMap, value_graph_on _ _ (kpair_mem_prod.mpr ⟨hx, hy⟩),
    pairSecond_kpair, pairFirst_kpair]

/-- **Source:** Jech, continuity of coordinate reversal in Lemma 11.6, p.142.
**Statement:** Swapping coordinates is continuous between the two product topologies.
**Proof:** Its two coordinate graphs are the original second and first projections.
**Formalization:** Both product topologies are the actual rectangle families. -/
theorem productSwapMap_continuous {T X S Y : V} (hT : IsTopologyOn T X)
    (hS : IsTopologyOn S Y) :
    IsContinuousFrom (productSwapMap X Y) (prod X Y) (productTopology T X S Y)
      (prod Y X) (productTopology S Y T X) := by
  have h1 := secondProjection_continuous hT hS
  have h2 := firstProjection_continuous hT hS
  apply continuous_product_of_coordinates (productTopology_isTopology hT hS)
    (productSwapMap_bijective X Y).1
  · have he : graph (prod X Y) (fun p => pairFirst (value (productSwapMap X Y) p)) =
        secondProjection X Y := by
      apply product_coordinate_graph_eq h1.1
      intro p hp
      rw [productSwapMap, value_graph_on _ _ hp, pairFirst_kpair,
        secondProjection, value_graph_on _ _ hp]
    exact he.symm ▸ h1
  · have he : graph (prod X Y) (fun p => pairSecond (value (productSwapMap X Y) p)) =
        firstProjection X Y := by
      apply product_coordinate_graph_eq h2.1
      intro p hp
      rw [productSwapMap, value_graph_on _ _ hp, pairSecond_kpair,
        firstProjection, value_graph_on _ _ hp]
    exact he.symm ▸ h2

/-- **Source:** Jech, inverse coordinate reversal in product representations, p.142.
**Statement:** The inverse of the swap graph is the swap in the reverse direction.
**Proof:** Apply the bijection's inverse equation to the explicitly reversed pair.
**Formalization:** Equality of actual inverse and swap graphs. -/
theorem productSwapMap_inverse (X Y : V) :
    Jech.Chapter01.inverse (productSwapMap X Y) = productSwapMap Y X := by
  have hf := productSwapMap_bijective X Y
  have hi := inverse_isBijectionFrom hf
  have hg := productSwapMap_bijective Y X
  apply function_ext hi.1.1 hg.1.1 (hi.1.2.1.trans hg.1.2.1.symm)
  intro p hp
  have hpYX := hi.1.2.1 ▸ hp
  obtain ⟨y, hy, x, hx, rfl⟩ := mem_prod.mp hpYX
  have hback := bijection_inverse_value hf (kpair_mem_prod.mpr ⟨hx, hy⟩)
  rw [value_productSwapMap hx hy] at hback
  rw [value_productSwapMap hy hx]
  exact hback

/-- **Source:** Jech, topological reversal of continuous graphs, p.142.
**Statement:** The coordinate swap is a homeomorphism between the two product spaces.
**Proof:** Combine its bijection, forward continuity, and the proved reverse-swap inverse.
**Formalization:** This allows closedness to be transported with the actual map. -/
theorem productSwapMap_homeomorphism {T X S Y : V} (hT : IsTopologyOn T X)
    (hS : IsTopologyOn S Y) :
    IsHomeomorphismFrom (productSwapMap X Y) (prod X Y) (productTopology T X S Y)
      (prod Y X) (productTopology S Y T X) := by
  refine ⟨productSwapMap_bijective X Y, productSwapMap_continuous hT hS, ?_⟩
  rw [productSwapMap_inverse]
  exact productSwapMap_continuous hS hT

/-- **Source:** Jech, the reversed graph in Lemma 11.6, p.142.
**Statement:** Reversing a relation contained in a product is its image under the coordinate swap.
**Proof:** Translate each original ordered pair to its reversal in both membership descriptions.
**Formalization:** The relation need not be functional or injective. -/
theorem inverse_relation_eq_swap_image {R X Y : V} (hR : R ⊆ˢ prod X Y) :
    Jech.Chapter01.inverse R = image (value (productSwapMap X Y)) R := by
  apply ext
  intro p
  constructor
  · intro hp
    obtain ⟨y, x, he⟩ := inverse_isRelation R p hp
    rw [he] at hp ⊢
    have hxy := kpair_mem_inverse.mp hp
    have hbounds := kpair_mem_prod.mp (hR _ hxy)
    exact mem_image.mpr ⟨kpair x y, hxy,
      (value_productSwapMap hbounds.1 hbounds.2).symm⟩
  · intro hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    obtain ⟨x, hx, y, hy, he⟩ := mem_prod.mp (hR q hq)
    rw [he] at hq ⊢
    rw [value_productSwapMap hx hy]
    exact kpair_mem_inverse.mpr hq

/-- **Source:** Jech, analytic images as closed projections in Lemma 11.6, p.142.
**Statement:** The reversed graph of a continuous map into a Hausdorff space is closed in the reverse product.
**Proof:** Its original graph is closed, and the coordinate swap is a homeomorphism.
**Formalization:** The closed subset is exactly the established inverse relation graph. -/
theorem continuous_inverseGraph_closed {f X T Y S : V} (hT : IsTopologyOn T X)
    (hS : IsTopologyOn S Y) (hHaus : IsHausdorffSpace S Y)
    (hf : IsContinuousFrom f X T Y S) :
    IsClosed (productTopology S Y T X) (prod Y X) (Jech.Chapter01.inverse f) := by
  rw [inverse_relation_eq_swap_image (function_subset_prod hf.1)]
  exact (productSwapMap_homeomorphism hT hS).closed_image (continuous_graph_closed hS hHaus hf)

/-- **Source:** Jech, countable witness rows in Lemma 11.6, pp.142–143.
**Definition:** Keep an arbitrary point-space coordinate and decode the nth row of its Baire parameter.
**Rationale:** A single witness parameter must support a countable family of closed projection conditions.
**Formalization:** A product of the identity graph and the already constructed row graph. -/
noncomputable def parameterRowMap (X n : V) : V :=
  coordinateProductMap X baireSpace (identityOrderMap X) (baireRowMap n)

/-- **Source:** Jech, row-map carrier bounds in Lemma 11.6, p.143.
**Statement:** Decoding a natural row defines a function on X times Baire space.
**Proof:** Combine the identity function with the natural row function.
**Formalization:** The original point carrier is unchanged. -/
theorem parameterRowMap_function (X : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    IsFunctionFrom (parameterRowMap X n) (prod X baireSpace) (prod X baireSpace) :=
  coordinateProductMap_function (identityOrderMap_bijective X).1 (baireRowMap_continuous hn).1

/-- **Source:** Jech, exact row substitution in the projection formulas, p.143.
**Statement:** The generalized row map sends (x,y) to (x,y_(n)).
**Proof:** Evaluate the product map, identity, and row graph.
**Formalization:** The point and Baire parameter carrier bounds are explicit. -/
theorem value_parameterRowMap {X x y n : V} (hx : x ∈ˢ X) (hy : y ∈ˢ (baireSpace : V)) :
    value (parameterRowMap X n) (kpair x y) = kpair x (baireRow y n) := by
  rw [parameterRowMap, value_coordinateProductMap hx hy,
    value_identityOrderMap hx, value_baireRowMap hy]

/-- **Source:** Jech, closed row pullbacks in Lemma 11.6, p.143.
**Statement:** Generalized row decoding is continuous on the product of any space with Baire space.
**Proof:** Take the product of the continuous identity map and the continuous row map.
**Formalization:** This is the exact map used to combine closed witness sets. -/
theorem parameterRowMap_continuous {T X n : V} (hT : IsTopologyOn T X)
    (hn : n ∈ˢ (omega : V)) :
    IsContinuousFrom (parameterRowMap X n) (prod X baireSpace)
      (productTopology T X baireTopology baireSpace) (prod X baireSpace)
      (productTopology T X baireTopology baireSpace) :=
  coordinateProductMap_continuous hT baire_isTopology (continuous_identityMap hT)
    (baireRowMap_continuous hn)

/-- **Source:** Jech, exact closed-projection coordinate conditions, p.143.
**Statement:** Membership in a generalized row pullback is membership of the row-substituted pair.
**Proof:** Apply the internal function preimage law and evaluate the row map.
**Formalization:** Includes both original carrier bounds. -/
theorem kpair_mem_parameterRow_preimage {X x y n U : V} (hn : n ∈ˢ (omega : V)) :
    kpair x y ∈ˢ inverseImage (parameterRowMap X n) U ↔
      x ∈ˢ X ∧ y ∈ˢ (baireSpace : V) ∧ kpair x (baireRow y n) ∈ˢ U := by
  constructor
  · intro hp
    obtain ⟨hpN, hpU⟩ := (preimage_mem_iff (parameterRowMap_function X hn)).mp hp
    obtain ⟨hx, hy⟩ := kpair_mem_prod.mp hpN
    rw [value_parameterRowMap hx hy] at hpU
    exact ⟨hx, hy, hpU⟩
  · rintro ⟨hx, hy, hpU⟩
    apply (preimage_mem_iff (parameterRowMap_function X hn)).mpr
    refine ⟨kpair_mem_prod.mpr ⟨hx, hy⟩, ?_⟩
    rw [value_parameterRowMap hx hy]
    exact hpU

/-!
## Restricting the input to a Borel subset

The image of a Borel subset is taken using the topology inherited
from its ambient space. Restricting a continuous graph to that
subset preserves continuity: an open preimage becomes the trace
of the original open preimage. Its exact range is the image of
the restricted subset under the original function values.
-/

/-- **Source:** Jech, images of Borel subsets in Lemma 11.6(ii), p.142.
**Statement:** Restricting an actual function to a subset of its domain
gives a function with exactly that subset as domain and the same target bound.
**Proof:** Restriction intersects the original domain and inherits the range inclusion.
**Formalization:** Uses the original Separation-defined restricted graph. -/
theorem restrict_functionFrom {f X Y A : V} (hf : IsFunctionFrom f X Y)
    (hA : A ⊆ˢ X) : IsFunctionFrom (restrict f A) A Y := by
  refine ⟨restrict_isFunction hf.1 A, ?_, ?_⟩
  · apply ext
    intro x
    rw [mem_dom_restrict]
    exact ⟨fun hx => hx.2, fun hx => ⟨hf.2.1.symm ▸ hA x hx, hx⟩⟩
  · intro y hy
    obtain ⟨x, hxy⟩ := mem_ran.mp hy
    exact hf.2.2 y (mem_ran.mpr ⟨x, restrict_subset f A _ hxy⟩)

/-- **Source:** Jech, continuous maps on Borel subspaces in Lemma 11.6(ii), p.142.
**Statement:** Restricting the domain of a continuous map preserves continuity for the inherited topology.
**Proof:** Its open preimages are traces of the original open preimages.
**Formalization:** The domain is the exact subset, without replacing the original graph's values. -/
theorem continuous_restrict_domain {f X T Y S A : V}
    (hf : IsContinuousFrom f X T Y S) (hA : A ⊆ˢ X) :
    IsContinuousFrom (restrict f A) A (subspaceTopology T A) Y S := by
  have hr := restrict_functionFrom hf.1 hA
  refine ⟨hr, ?_⟩
  intro U hU
  have he : inverseImage (restrict f A) U = inter A (inverseImage f U) := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨hxA, hxU⟩ := (preimage_mem_iff hr).mp hx
      rw [value_restrict hf.1.1 (hf.1.2.1.symm ▸ hA x hxA) hxA] at hxU
      exact mem_inter.mpr ⟨hxA, (preimage_mem_iff hf.1).mpr ⟨hA x hxA, hxU⟩⟩
    · intro hx
      obtain ⟨hxA, hxpre⟩ := mem_inter.mp hx
      have hxU := ((preimage_mem_iff hf.1).mp hxpre).2
      refine (preimage_mem_iff hr).mpr ⟨hxA, ?_⟩
      rw [value_restrict hf.1.1 (hf.1.2.1.symm ▸ hA x hxA) hxA]
      exact hxU
  rw [he]
  exact mem_subspaceTopology.mpr ⟨inverseImage f U, hf.2 U hU, rfl⟩

/-- **Source:** Jech, the exact image in Lemma 11.6(ii), p.142.
**Statement:** The range of a restricted graph is the image of the restricting subset under the original values.
**Proof:** Range pairs and image witnesses describe the same original function values at retained inputs.
**Formalization:** Relates the actual restriction, relation range, and Replacement image. -/
theorem ran_restrict_eq_image {f X Y A : V} (hf : IsFunctionFrom f X Y)
    (hA : A ⊆ˢ X) : ran (restrict f A) = image (value f) A := by
  apply ext
  intro y
  constructor
  · intro hy
    obtain ⟨x, hxy⟩ := mem_ran.mp hy
    obtain ⟨hxf, hxA⟩ := kpair_mem_restrict.mp hxy
    exact mem_image.mpr ⟨x, hxA, (value_eq_of_pair hf.1 hxf).symm⟩
  · intro hy
    obtain ⟨x, hxA, rfl⟩ := mem_image.mp hy
    exact mem_ran.mpr ⟨x, kpair_mem_restrict.mpr
      ⟨pair_value_mem hf.1 (hf.2.1.symm ▸ hA x hxA), hxA⟩⟩

end Jech.Chapter11
