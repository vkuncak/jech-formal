import Jech.Chapter11.PolishPreliminaries
import Jech.Chapter04.ProductMetrics
import Jech.Chapter04.BaireProducts

/-!
# Product spaces, projections, and closed graphs

## Keeping both coordinates visible

Describing a set by a projection means introducing an auxiliary point as
a witness. Before doing so, we need a precise topology on the product
carrier. A neighborhood of $(x,y)$ contains a rectangle $U\times W$
where $U$ is open around $x$ and $W$ is open around $y$. This local rule
constructs an actual family of subsets of the actual Cartesian product.

Two facts make products especially useful. First, each coordinate
projection is continuous: observing one coordinate imposes no condition
on the other. Second, a function into a product is continuous exactly
when its coordinate functions are continuous. A finite list of
observations is handled by intersecting their inverse images.

For metric spaces, the distance between pairs can be taken to be the
sum of the two coordinate distances. Its topology has exactly the
rectangle description. Coordinatewise convergence proves completeness,
and the product of two countable dense sets proves separability.
Consequently products of Polish spaces remain Polish. Repeating the
binary construction gives the finite products used in the chapter.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 11, products of Polish spaces, p.139.
**Definition:** Product-open sets have an open rectangle around each member.
**Rationale:** Records the usual product topology without identifying carriers.
**Formalization:** Separation from the actual product power set. -/
noncomputable def productTopology (T X S Y : V) : V :=
  sep (power (prod X Y)) (fun U => ∀ p, p ∈ˢ U →
    ∃ A B, A ∈ˢ T ∧ B ∈ˢ S ∧ p ∈ˢ prod A B ∧ prod A B ⊆ˢ U)

/-- **Source:** Jech, product neighborhoods in Chapter 11, p.139.
**Statement:** Product openness is exactly the carrier bound and local rectangle law.
**Proof:** Unfold Separation and power-set membership.
**Formalization:** Every rectangle and neighborhood is an internal set. -/
theorem mem_productTopology {T X S Y U : V} : U ∈ˢ productTopology T X S Y ↔
    U ⊆ˢ prod X Y ∧ ∀ p, p ∈ˢ U →
      ∃ A B, A ∈ˢ T ∧ B ∈ˢ S ∧ p ∈ˢ prod A B ∧ prod A B ⊆ˢ U := by
  rw [productTopology, mem_sep, mem_power]
  rfl

/-- **Source:** Jech, actual Cartesian products in Chapter 11, pp.139–143.
**Statement:** Enlarging both factors enlarges their product.
**Proof:** Retain each pair's coordinates and enlarge their membership bounds.
**Formalization:** Uses the established internal ordered-pair encoding. -/
theorem product_subset {A B X Y : V} (hA : A ⊆ˢ X) (hB : B ⊆ˢ Y) :
    prod A B ⊆ˢ prod X Y := by
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
  exact kpair_mem_prod.mpr ⟨hA x hx, hB y hy⟩

/-- **Source:** Jech, topology of products, p.139.
**Statement:** The rectangle construction satisfies all topology laws.
**Proof:** The whole product is a rectangle; union membership supplies one
local rectangle; intersections intersect each coordinate neighborhood.
**Formalization:** Arbitrary unions are unions of actual internal families. -/
theorem productTopology_isTopology {T X S Y : V} (hT : IsTopologyOn T X)
    (hS : IsTopologyOn S Y) : IsTopologyOn (productTopology T X S Y) (prod X Y) := by
  refine ⟨sep_subset, ?_, ?_, ?_⟩
  · exact mem_productTopology.mpr ⟨Subset.refl _,
      fun _ hp => ⟨X, Y, hT.whole_mem, hS.whole_mem, hp, Subset.refl _⟩⟩
  · intro C hC
    refine mem_productTopology.mpr ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨U, hU, hpU⟩ := mem_sUnion.mp hp
      exact (mem_productTopology.mp (hC U hU)).1 p hpU
    · intro p hp
      obtain ⟨U, hU, hpU⟩ := mem_sUnion.mp hp
      obtain ⟨A, B, hA, hB, hpAB, hAB⟩ := (mem_productTopology.mp (hC U hU)).2 p hpU
      exact ⟨A, B, hA, hB, hpAB, fun z hz => mem_sUnion.mpr ⟨U, hU, hAB z hz⟩⟩
  · intro U W hU hW
    refine mem_productTopology.mpr ⟨Subset.trans (inter_subset_left _ _) (mem_productTopology.mp hU).1, ?_⟩
    intro p hp
    obtain ⟨A, B, hA, hB, hpAB, hAB⟩ := (mem_productTopology.mp hU).2 p (mem_inter.mp hp).1
    obtain ⟨C, D, hC, hD, hpCD, hCD⟩ := (mem_productTopology.mp hW).2 p (mem_inter.mp hp).2
    have h1 := prod_coordinates hpAB
    have h2 := prod_coordinates hpCD
    refine ⟨inter A C, inter B D, hT.inter_mem hA hC, hS.inter_mem hB hD, ?_, ?_⟩
    · rw [h1.2.2]
      exact kpair_mem_prod.mpr ⟨mem_inter.mpr ⟨h1.1, h2.1⟩,
        mem_inter.mpr ⟨h1.2.1, h2.2.1⟩⟩
    · intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hz
      exact mem_inter.mpr ⟨hAB _ (kpair_mem_prod.mpr ⟨(mem_inter.mp hx).1, (mem_inter.mp hy).1⟩),
        hCD _ (kpair_mem_prod.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hy).2⟩)⟩

/-- **Source:** Jech, open rectangles in Polish products, p.139.
**Statement:** A product of two open subsets is product-open.
**Proof:** Use the whole rectangle as every point's local neighborhood.
**Formalization:** Topology axioms supply the factor carrier bounds. -/
theorem product_rectangle_open {T X S Y A B : V} (hT : IsTopologyOn T X)
    (hS : IsTopologyOn S Y) (hA : A ∈ˢ T) (hB : B ∈ˢ S) :
    prod A B ∈ˢ productTopology T X S Y :=
  mem_productTopology.mpr ⟨product_subset (hT.open_subset hA) (hS.open_subset hB),
    fun _ hp => ⟨A, B, hA, hB, hp, Subset.refl _⟩⟩

/-- **Source:** Jech, product metrics and Polish products, p.139.
**Statement:** The sum product metric induces precisely the rectangle topology.
**Proof:** Use the checked local-rectangle characterization of metric openness.
**Formalization:** Equality of the two actual topology families. -/
theorem productMetric_topology {d X e Y : V} (hd : IsMetricOn d X) (he : IsMetricOn e Y) :
    metricTopology (productMetric d X e Y) (prod X Y) =
      productTopology (metricTopology d X) X (metricTopology e Y) Y := by
  apply ext
  intro U
  constructor
  · intro hU
    exact mem_productTopology.mpr ⟨(mem_metricTopology.mp hU).1,
      (mem_productMetricTopology_iff hd he).mp hU⟩
  · intro hU
    exact (mem_productMetricTopology_iff hd he).mpr (mem_productTopology.mp hU).2

/-- **Source:** Jech, finite products of Polish spaces, p.139.
**Statement:** The binary product of two Polish spaces is Polish.
**Proof:** Put complete separable metrics on both carriers and use their
sum product metric, whose topology is the rectangle topology.
**Formalization:** Both factor carriers and their actual Cartesian product are retained. -/
theorem polish_product {T X S Y : V} (hX : IsPolishSpace T X) (hY : IsPolishSpace S Y) :
    IsPolishSpace (productTopology T X S Y) (prod X Y) := by
  obtain ⟨d, hd, hs, ht⟩ := polish_complete_metric hX
  obtain ⟨e, he, hr, hu⟩ := polish_complete_metric hY
  rw [← ht, ← hu, ← productMetric_topology hd.1 he.1]
  exact complete_separable_metric_isPolish (productMetric_complete hd he)
    (productMetric_separable hd.1 he.1 hs hr)

/-- **Source:** Jech, projection maps in Lemma 11.6, p.142.
**Definition:** The first-coordinate graph on the actual product.
**Rationale:** Its images will be the projections used to define analytic sets.
**Formalization:** Domain and ordered-pair decoding are explicit. -/
noncomputable def firstProjection (X Y : V) : V := graph (prod X Y) pairFirst

/-- **Source:** Jech, projection maps in Lemma 11.6, p.142.
**Definition:** The second-coordinate graph on the actual product.
**Rationale:** Provides the symmetric coordinate map and section parameters.
**Formalization:** Uses the same actual Cartesian carrier. -/
noncomputable def secondProjection (X Y : V) : V := graph (prod X Y) pairSecond

/-- **Source:** Jech, first-coordinate projections, p.142.
**Statement:** The first projection is a function from the product to its first factor.
**Proof:** Decode the membership witnesses of each product point.
**Formalization:** Includes exact domain equality. -/
theorem firstProjection_function (X Y : V) : IsFunctionFrom (firstProjection X Y) (prod X Y) X :=
  graph_isFunctionFrom (fun _ hp => (prod_coordinates hp).1)

/-- **Source:** Jech, second-coordinate projections, p.142.
**Statement:** The second projection has the exact product domain and second-factor codomain.
**Proof:** Read the second coordinate of each product member.
**Formalization:** An actual graph, not an external projection function alone. -/
theorem secondProjection_function (X Y : V) : IsFunctionFrom (secondProjection X Y) (prod X Y) Y :=
  graph_isFunctionFrom (fun _ hp => (prod_coordinates hp).2.1)

/-- **Source:** Jech, projection continuity in Lemma 11.6, p.142.
**Statement:** Pulling a first-factor subset back along the projection gives its rectangle.
**Proof:** Decode both coordinates and evaluate the graph.
**Formalization:** The subset hypothesis fixes the correct first-factor carrier. -/
theorem firstProjection_preimage {X Y A : V} (hA : A ⊆ˢ X) :
    inverseImage (firstProjection X Y) A = prod A Y := by
  apply ext
  intro p
  constructor
  · intro hp
    obtain ⟨hpXY, hpA⟩ := (preimage_mem_iff (firstProjection_function X Y)).mp hp
    rw [firstProjection, value_graph_on _ _ hpXY] at hpA
    rw [(prod_coordinates hpXY).2.2]
    exact kpair_mem_prod.mpr ⟨hpA, (prod_coordinates hpXY).2.1⟩
  · intro hp
    have hpXY := product_subset hA (Subset.refl Y) p hp
    apply (preimage_mem_iff (firstProjection_function X Y)).mpr
    refine ⟨hpXY, ?_⟩
    rw [firstProjection, value_graph_on _ _ hpXY]
    exact (prod_coordinates hp).1

/-- **Source:** Jech, projection continuity in Lemma 11.6, p.142.
**Statement:** The second projection pulls a subset back to the corresponding rectangle.
**Proof:** Evaluate the graph on the product carrier.
**Formalization:** Retains the second-factor subset bound. -/
theorem secondProjection_preimage {X Y B : V} (hB : B ⊆ˢ Y) :
    inverseImage (secondProjection X Y) B = prod X B := by
  apply ext
  intro p
  constructor
  · intro hp
    obtain ⟨hpXY, hpB⟩ := (preimage_mem_iff (secondProjection_function X Y)).mp hp
    rw [secondProjection, value_graph_on _ _ hpXY] at hpB
    rw [(prod_coordinates hpXY).2.2]
    exact kpair_mem_prod.mpr ⟨(prod_coordinates hpXY).1, hpB⟩
  · intro hp
    have hpXY := product_subset (Subset.refl X) hB p hp
    apply (preimage_mem_iff (secondProjection_function X Y)).mpr
    refine ⟨hpXY, ?_⟩
    rw [secondProjection, value_graph_on _ _ hpXY]
    exact (prod_coordinates hp).2.1

/-- **Source:** Jech, projection continuity in Lemma 11.6, p.142.
**Statement:** The first-coordinate projection is continuous.
**Proof:** The inverse image of an open set is an open rectangle.
**Formalization:** No nonempty-factor premise is required. -/
theorem firstProjection_continuous {T X S Y : V} (hT : IsTopologyOn T X)
    (hS : IsTopologyOn S Y) :
    IsContinuousFrom (firstProjection X Y) (prod X Y) (productTopology T X S Y) X T := by
  refine ⟨firstProjection_function X Y, ?_⟩
  intro A hA
  rw [firstProjection_preimage (hT.open_subset hA)]
  exact product_rectangle_open hT hS hA hS.whole_mem

/-- **Source:** Jech, projection continuity in Lemma 11.6, p.142.
**Statement:** The second-coordinate projection is continuous.
**Proof:** Pulling back an open set gives an open rectangle.
**Formalization:** Works for empty and nonempty products alike. -/
theorem secondProjection_continuous {T X S Y : V} (hT : IsTopologyOn T X)
    (hS : IsTopologyOn S Y) :
    IsContinuousFrom (secondProjection X Y) (prod X Y) (productTopology T X S Y) Y S := by
  refine ⟨secondProjection_function X Y, ?_⟩
  intro B hB
  rw [secondProjection_preimage (hS.open_subset hB)]
  exact product_rectangle_open hT hS hT.whole_mem hB

/-!
## Testing continuity one coordinate at a time

If a map has continuous coordinates, an open rectangle pulls back to
the intersection of two open sets. Around any point of an arbitrary
product-open set, choose a rectangle inside it. Those intersections
therefore give open neighborhoods inside the full inverse image.
This proves continuity without selecting one rectangle simultaneously
for all points.
-/

/-- **Source:** Jech, continuity in product constructions, pp.139–143.
**Statement:** A map into a product is continuous if both coordinate graphs are continuous.
**Proof:** Pull back a local rectangle and intersect the two coordinate preimages.
**Formalization:** The original map and both coordinate graphs are actual internal functions. -/
theorem continuous_product_of_coordinates {f Z R X T Y S : V}
    (hR : IsTopologyOn R Z) (hf : IsFunctionFrom f Z (prod X Y))
    (h1 : IsContinuousFrom (graph Z (fun z => pairFirst (value f z))) Z R X T)
    (h2 : IsContinuousFrom (graph Z (fun z => pairSecond (value f z))) Z R Y S) :
    IsContinuousFrom f Z R (prod X Y) (productTopology T X S Y) := by
  refine ⟨hf, ?_⟩
  intro U hU
  apply hR.open_of_local
  intro z hz
  obtain ⟨hzZ, hvU⟩ := (preimage_mem_iff hf).mp hz
  obtain ⟨A, B, hA, hB, hvAB, hAB⟩ := (mem_productTopology.mp hU).2 _ hvU
  let F := graph Z (fun z => pairFirst (value f z))
  let G := graph Z (fun z => pairSecond (value f z))
  refine ⟨inter (inverseImage F A) (inverseImage G B), hR.inter_mem (h1.2 A hA) (h2.2 B hB), ?_, ?_⟩
  · apply mem_inter.mpr
    constructor
    · apply (preimage_mem_iff h1.1).mpr
      exact ⟨hzZ, (value_graph_on _ _ hzZ).symm ▸ (prod_coordinates hvAB).1⟩
    · apply (preimage_mem_iff h2.1).mpr
      exact ⟨hzZ, (value_graph_on _ _ hzZ).symm ▸ (prod_coordinates hvAB).2.1⟩
  · intro w hw
    obtain ⟨hwZ, hwA⟩ := (preimage_mem_iff h1.1).mp (mem_inter.mp hw).1
    have hwB := ((preimage_mem_iff h2.1).mp (mem_inter.mp hw).2).2
    rw [value_graph_on _ _ hwZ] at hwA hwB
    apply (preimage_mem_iff hf).mpr
    refine ⟨hwZ, hAB _ ?_⟩
    rw [(prod_coordinates (function_value_mem hf hwZ)).2.2]
    exact kpair_mem_prod.mpr ⟨hwA, hwB⟩

/-!
## Why a continuous graph is closed

Suppose $f:X\to Y$ is continuous and $Y$ is Hausdorff. A point
$(x,y)$ outside its graph has $y\ne f(x)$. Choose disjoint open
neighborhoods of $f(x)$ and $y$. The product of the first neighborhood's
inverse image with the second neighborhood is an open rectangle around
$(x,y)$ that misses the graph. The graph's complement is consequently
open.

This argument explains the closed set used in the analytic projection
theorem: a continuous image can be recovered by projecting a closed
graph, with the input point serving as a witness.
-/

/-- **Source:** Jech, the closed-graph step in Lemma 11.6, p.142.
**Statement:** A continuous function into a Hausdorff space has a closed graph.
**Proof:** Separate a missing pair's second coordinate from its function value
and use the resulting disjoint rectangle.
**Formalization:** The closed subset is the original set-coded function graph itself. -/
theorem continuous_graph_closed {f X T Y S : V}
    (hS : IsTopologyOn S Y) (hHaus : IsHausdorffSpace S Y)
    (hf : IsContinuousFrom f X T Y S) :
    IsClosed (productTopology T X S Y) (prod X Y) f := by
  have hbound : f ⊆ˢ prod X Y := by
    intro p hp
    obtain ⟨x, y, he⟩ := hf.1.1.1 p hp
    rw [he] at hp ⊢
    have hx : x ∈ˢ X := hf.1.2.1 ▸ mem_dom.mpr ⟨y, hp⟩
    exact kpair_mem_prod.mpr ⟨hx, hf.1.2.2 y (mem_ran.mpr ⟨x, hp⟩)⟩
  refine ⟨hbound, mem_productTopology.mpr ⟨relativeComplement_subset _ _, ?_⟩⟩
  intro p hp
  obtain ⟨hpXY, hpf⟩ := mem_diff.mp hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hpXY
  have hne : value f x ≠ y := by
    intro he
    apply hpf
    rw [← he]
    exact pair_value_mem hf.1.1 (hf.1.2.1.symm ▸ hx)
  obtain ⟨A, B, hA, hB, hfxA, hyB, hdisj⟩ :=
    hHaus _ (function_value_mem hf.1 hx) _ hy hne
  refine ⟨inverseImage f A, B, hf.2 A hA, hB,
    kpair_mem_prod.mpr ⟨(preimage_mem_iff hf.1).mpr ⟨hx, hfxA⟩, hyB⟩, ?_⟩
  intro q hq
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hq
  obtain ⟨haX, hfaA⟩ := (preimage_mem_iff hf.1).mp ha
  refine mem_diff.mpr ⟨kpair_mem_prod.mpr ⟨haX, hS.open_subset hB b hb⟩, ?_⟩
  intro hab
  have he := value_eq_of_pair hf.1.1 hab
  exact not_mem_empty b (hdisj ▸ mem_inter.mpr ⟨he ▸ hfaA, hb⟩)

end Jech.Chapter11
