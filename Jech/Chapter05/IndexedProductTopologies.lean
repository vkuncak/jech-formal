import Jech.Chapter05.SubbasisTopologies
import Jech.Chapter05.IndexedCardinals

/-!
# Arbitrary indexed topological products

## The carrier consists of actual tuples

An indexed family of spaces is given by two internal function
graphs on the same index set $I$: one assigns the point carrier
$X_i$, and the other its topology $T_i$. Their product carrier
is the already constructed dependent product. Its members are
actual functions $f$ with domain exactly $I$ and
$f(i)\in X_i$ for every $i\in I$.

For a coordinate $i$ and an open subset $O$ of $X_i$, the
corresponding coordinate condition is

$$\{f\in\prod_{j\in I}X_j:f(i)\in O\}.$$

These sets form an actual subbasis. The topology they generate
is the product topology. Its neighborhoods impose finitely many
coordinate-open conditions, by the preceding finite-intersection
construction. Arbitrary intersections of coordinate conditions
are not declared open.

<details class="proof" markdown="1">
<summary>Proof of the product construction</summary>

For each index, Replacement takes the family of inverse images
of its open sets. A second Replacement followed by Union forms
the complete subbasis. Each member is separated from the product
carrier, so it is a subset of that carrier. The checked subbasis
construction then supplies all topology laws.

The projection to coordinate $i$ is the graph of evaluation at
$i$ on the product carrier. Product membership proves that it
takes values in the prescribed factor. Its inverse image of an
open set is exactly the coordinate condition used in the
subbasis. Thus every projection is continuous. Conversely, a
topology making every projection continuous contains this entire
subbasis and hence contains the constructed product topology.
This is the usual least-topology characterization of a product.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, family of spaces in Tikhonov's product theorem, p.50.
**Definition:** A topological family consists of actual carrier and topology
function graphs with the same index domain, each topology being on its assigned carrier.
**Rationale:** States the indexed data of an arbitrary product without an external family universe.
**Formalization:** Both graph functionality and exact domains are explicit. -/
structure IsTopologicalFamily (I X T : V) : Prop where
  carrier_function : IsFunction X
  carrier_domain : dom X = I
  topology_function : IsFunction T
  topology_domain : dom T = I
  topologies : ∀ i, i ∈ˢ I → IsTopologyOn (value T i) (value X i)

/-- **Source:** Jech, Chapter 5, coordinate-open sets in the product application, p.50.
**Definition:** The product tuples whose selected coordinate belongs to the specified factor subset.
**Rationale:** This is one subbasic coordinate condition.
**Formalization:** Separation is bounded by the actual dependent-product carrier. -/
noncomputable def indexedCoordinateOpen (I X i O : V) : V :=
  sep (indexedProduct I X) (fun f => value f i ∈ˢ O)

/-- **Source:** Jech, Chapter 5, coordinate-condition membership, p.50.
**Statement:** A tuple satisfies a coordinate-open condition exactly when it is a product member and its selected value is in the specified set.
**Proof:** Unpack Separation.
**Formalization:** The tuple's actual domain and coordinate typing are contained in product membership. -/
theorem mem_indexedCoordinateOpen {I X i O f : V} :
    f ∈ˢ indexedCoordinateOpen I X i O ↔ f ∈ˢ indexedProduct I X ∧ value f i ∈ˢ O := mem_sep

/-- **Source:** Jech, Chapter 5, subbasis of an arbitrary product topology, p.50.
**Definition:** The union over indices of all coordinate inverse images of their factor-open sets.
**Rationale:** Specifies all one-coordinate open conditions before taking finite intersections.
**Formalization:** Two Replacement images and Union form an actual subbasis set. -/
noncomputable def indexedProductSubbasis (I X T : V) : V :=
  sUnion (image (fun i => image (indexedCoordinateOpen I X i) (value T i)) I)

/-- **Source:** Jech, Chapter 5, product subbasis membership, p.50.
**Statement:** A subbasis member is a coordinate condition at an actual index with an actual open set of that factor.
**Proof:** Decode Union and the two Replacement images.
**Formalization:** Keeps both the index and factor-open witness explicit. -/
theorem mem_indexedProductSubbasis {I X T U : V} :
    U ∈ˢ indexedProductSubbasis I X T ↔
      ∃ i, i ∈ˢ I ∧ ∃ O, O ∈ˢ value T i ∧ U = indexedCoordinateOpen I X i O := by
  constructor
  · intro hU
    obtain ⟨H, hH, hUH⟩ := mem_sUnion.mp hU
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hH
    obtain ⟨O, hO, he⟩ := mem_image.mp hUH
    exact ⟨i, hi, O, hO, he⟩
  · rintro ⟨i, hi, O, hO, rfl⟩
    exact mem_sUnion.mpr ⟨image (indexedCoordinateOpen I X i) (value T i),
      mem_image.mpr ⟨i, hi, rfl⟩, mem_image.mpr ⟨O, hO, rfl⟩⟩

/-- **Source:** Jech, Chapter 5, internal bound for the product subbasis, p.50.
**Statement:** Every coordinate subbasic set is a subset of the product carrier.
**Proof:** Each coordinate condition is separated from that carrier.
**Formalization:** Supplies the actual power-set bound for topology generation. -/
theorem indexedProductSubbasis_subset (I X T : V) :
    indexedProductSubbasis I X T ⊆ˢ power (indexedProduct I X) := by
  intro U hU
  obtain ⟨i, _, O, _, rfl⟩ := mem_indexedProductSubbasis.mp hU
  exact mem_power.mpr sep_subset

/-- **Source:** Jech, Chapter 5, product topology in Tikhonov's theorem, p.50.
**Definition:** Generate a topology on the dependent-product carrier from all coordinate-open sets.
**Rationale:** Finite intersections of these conditions are the usual basic product neighborhoods.
**Formalization:** The entire topology remains an actual family in V. -/
noncomputable def indexedProductTopology (I X T : V) : V :=
  topologyFromSubbasis (indexedProduct I X) (indexedProductSubbasis I X T)

/-- **Source:** Jech, Chapter 5, topology laws for arbitrary indexed products, p.50.
**Statement:** The constructed product topology is a topology on the actual product carrier.
**Proof:** Apply the proved subbasis construction.
**Formalization:** Empty indices and empty products are allowed. -/
theorem indexedProductTopology_isTopology (I X T : V) :
    IsTopologyOn (indexedProductTopology I X T) (indexedProduct I X) :=
  topologyFromSubbasis_isTopology _ _

/-- **Source:** Jech, Chapter 5, open coordinate conditions, p.50.
**Statement:** At an actual index, the coordinate inverse image of a factor-open set is product-open.
**Proof:** It is a member of the generating subbasis.
**Formalization:** Uses the literal condition set constructed above. -/
theorem indexedCoordinateOpen_open {I X T i O : V} (hi : i ∈ˢ I) (hO : O ∈ˢ value T i) :
    indexedCoordinateOpen I X i O ∈ˢ indexedProductTopology I X T :=
  subbasis_member_open (indexedProductSubbasis_subset I X T)
    (mem_indexedProductSubbasis.mpr ⟨i, hi, O, hO, rfl⟩)

/-- **Source:** Jech, Chapter 5, coordinate projections in the compact-product theorem, p.50.
**Definition:** The internal projection graph evaluates a product tuple at a specified coordinate.
**Rationale:** Provides the actual map used to push an ultrafilter to one factor.
**Formalization:** Its source domain is exactly the internal dependent product. -/
noncomputable def indexedProductProjection (I X i : V) : V :=
  graph (indexedProduct I X) (fun f => value f i)

/-- **Source:** Jech, Chapter 5, typing of coordinate projections, p.50.
**Statement:** At an actual index the projection is a function from the product into that factor.
**Proof:** Product membership already gives the required coordinate membership.
**Formalization:** Establishes the exact domain and target of the actual graph. -/
theorem indexedProductProjection_function {I X i : V} (hi : i ∈ˢ I) :
    IsFunctionFrom (indexedProductProjection I X i) (indexedProduct I X) (value X i) :=
  graph_isFunctionFrom (fun _ hf => (mem_indexedProduct.mp hf).2.2 i hi)

/-- **Source:** Jech, Chapter 5, coordinate evaluation by the projection graph, p.50.
**Statement:** Applying the internal projection to a product tuple gives its actual coordinate value.
**Proof:** Evaluate the defining graph on its domain.
**Formalization:** Identifies the projection graph with the intended coordinate assignment. -/
theorem indexedProductProjection_value {I X i f : V} (hf : f ∈ˢ indexedProduct I X) :
    value (indexedProductProjection I X i) f = value f i :=
  value_graph_on _ _ hf

/-- **Source:** Jech, Chapter 5, projection inverse images in the product topology, p.50.
**Statement:** A coordinate condition is exactly the inverse image under its actual projection graph.
**Proof:** Use the precise function-preimage membership rule and evaluate the projection.
**Formalization:** The equality is between actual subsets of the product carrier. -/
theorem indexedCoordinateOpen_eq_preimage {I X i O : V} (hi : i ∈ˢ I) :
    indexedCoordinateOpen I X i O = inverseImage (indexedProductProjection I X i) O := by
  apply ext
  intro f
  rw [mem_indexedCoordinateOpen, preimage_mem_iff (indexedProductProjection_function hi)]
  exact ⟨fun h => ⟨h.1, (indexedProductProjection_value h.1).symm ▸ h.2⟩,
    fun h => ⟨h.1, indexedProductProjection_value h.1 ▸ h.2⟩⟩

/-- **Source:** Jech, Chapter 5, continuity of product projections, p.50.
**Statement:** Each actual coordinate projection is continuous into its stated factor topology.
**Proof:** Its inverse images of open sets are the coordinate-open generators.
**Formalization:** Proves continuity for the constructed graph and topology. -/
theorem indexedProductProjection_continuous {I X T i : V} (hi : i ∈ˢ I) :
    IsContinuousFrom (indexedProductProjection I X i)
      (indexedProduct I X) (indexedProductTopology I X T) (value X i) (value T i) := by
  refine ⟨indexedProductProjection_function hi, ?_⟩
  intro O hO
  rw [← indexedCoordinateOpen_eq_preimage hi]
  exact indexedCoordinateOpen_open hi hO

/-- **Source:** Jech, Chapter 5, least-topology characterization of a product, p.50.
**Statement:** Any topology on the product carrier making all projections continuous contains the constructed product topology.
**Proof:** Such a topology contains every coordinate-open set, then the subbasis leastness theorem applies.
**Formalization:** This verifies the usual product topology rather than an arbitrary stronger topology. -/
theorem indexedProductTopology_minimal {I X T R : V}
    (hR : IsTopologyOn R (indexedProduct I X))
    (hproj : ∀ i, i ∈ˢ I → IsContinuousFrom (indexedProductProjection I X i)
      (indexedProduct I X) R (value X i) (value T i)) :
    indexedProductTopology I X T ⊆ˢ R := by
  apply topologyFromSubbasis_minimal hR
  intro U hU
  obtain ⟨i, hi, O, hO, rfl⟩ := mem_indexedProductSubbasis.mp hU
  rw [indexedCoordinateOpen_eq_preimage hi]
  exact (hproj i hi).2 O hO

end Jech.Chapter05
