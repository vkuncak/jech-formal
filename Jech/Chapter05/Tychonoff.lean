import Jech.Chapter05.IndexedProductTopologies
import Jech.Chapter05.UltrafilterCompactness

/-!
# Products of compact spaces are compact

## Coordinate limits give a product limit

**Tikhonov's product theorem.** Assuming the Axiom of Choice, an
arbitrary indexed product of compact spaces is compact in its
product topology.

The spaces need not be Hausdorff. The assertion includes an
empty index set, whose product is the singleton empty function,
and families with an empty factor, whose product is empty.
The carrier and topology in the conclusion are exactly the
internal constructions just given.

To prove the theorem, take an ultrafilter on the product and
push it forward under every coordinate projection. Each
pushforward is an ultrafilter on a compact factor, so it has
a limit in that factor. Choice supplies one actual function
selecting a limit for each coordinate. This selected graph
is a point of the dependent product.

Every coordinate-open neighborhood of this point belongs to
the original ultrafilter, by the meaning of the corresponding
coordinate limit. Hence every finite intersection of such
conditions belongs to it. A general product-open neighborhood
contains one of those finite intersections, and upward filter
closure makes the whole neighborhood a member. The selected
point is therefore a product limit. The ultrafilter compactness
criterion proves compactness of the product.

<details class="proof" markdown="1">
<summary>Proof of the compact-product theorem</summary>

For an index $i$, the actual projection graph pushes the given
product ultrafilter to an ultrafilter on $X_i$. Compactness of
$X_i$ supplies a point $x_i$ all of whose open neighborhoods
have large inverse image in the product. The possible points
are bounded by the actual union of the factor carriers. Apply
the checked bounded selection theorem under AC to these
nonempty sets of possible coordinate limits. This yields one
internal function with exact domain $I$; its coordinate
memberships make it a product element.

For an open neighborhood of this tuple, use the proved subbasis
refinement theorem to obtain an actual finite family of
coordinate conditions whose intersection contains the tuple
and is contained in the neighborhood. Decode each condition
as a coordinate projection preimage. The selected limit in
that coordinate puts the preimage in the ultrafilter. Its
finite-intersection and upward-closure laws then give the
original neighborhood. Every product ultrafilter consequently
converges, so the established AC-based converse criterion
supplies a finite subcover of every product-open cover.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, coordinate-limit proof of Tikhonov's named product theorem, p.50.
**Statement:** An ultrafilter on a product of compact factors has an actual product point whose every product-open neighborhood belongs to it.
**Proof:** Select one limit of each projected ultrafilter, then use the finite coordinate-neighborhood basis.
**Formalization:** Bounded AC selection produces the actual tuple graph with exact domain and coordinate memberships.
**Axiom note:** AC is explicit for simultaneous coordinate-limit selection; no Hausdorff uniqueness is assumed. -/
theorem indexedProduct_ultrafilter_limit {I X T U : V} (hAC : AxiomOfChoice V)
    (ht : ∀ i, i ∈ˢ I → IsTopologyOn (value T i) (value X i))
    (hc : ∀ i, i ∈ˢ I → IsCompactSet (value T i) (value X i) (value X i))
    (hU : IsUltrafilterOn U (indexedProduct I X)) :
    ∃ f, f ∈ˢ indexedProduct I X ∧
      ∀ O, O ∈ˢ indexedProductTopology I X T → f ∈ˢ O → O ∈ˢ U := by
  let R := fun i x : V => x ∈ˢ value X i ∧
    ∀ O, O ∈ˢ value T i → x ∈ˢ O →
      inverseImage (indexedProductProjection I X i) O ∈ˢ U
  have hex : ∀ i, i ∈ˢ I → ∃ x, x ∈ˢ indexedUnion I X ∧ R i x := by
    intro i hi
    obtain ⟨x, hx, hxlim⟩ := compact_ultrafilter_convergence (ht i hi) (hc i hi)
      (exercise_7_5 hU (indexedProductProjection_function hi))
    exact ⟨x, mem_indexedUnion.mpr ⟨i, hi, hx⟩, hx,
      fun O hO hxO => (mem_pushforwardFilter.mp (hxlim O hO hxO)).2⟩
  obtain ⟨f, hf, hv⟩ := hAC.select I (indexedUnion I X) R hex
  have hfp : f ∈ˢ indexedProduct I X :=
    mem_indexedProduct.mpr ⟨hf.1, hf.2.1, fun i hi => (hv i hi).1⟩
  refine ⟨f, hfp, ?_⟩
  intro O hO hfO
  obtain ⟨H, hfin, hHF, hfH, hHO⟩ := subbasis_open_neighborhood hO hfO
  have hHU : H ⊆ˢ U := by
    intro D hD
    obtain ⟨i, hi, W, hW, rfl⟩ := mem_indexedProductSubbasis.mp (hHF D hD)
    have hfiW := (mem_indexedCoordinateOpen.mp ((mem_familyInter.mp hfH).2 _ hD)).2
    exact (indexedCoordinateOpen_eq_preimage hi).symm ▸ (hv i hi).2 W hW hfiW
  exact hU.upwards (hU.toIsFilterOn.finite_familyInter hfin hHU)
    ((indexedProductTopology_isTopology I X T).open_subset hO) hHO

/-- **Source:** Jech, Chapter 5, named application: Tikhonov's product theorem for compact spaces, p.50.
**Statement:** An arbitrary actual indexed family of compact spaces has compact product under AC.
**Proof:** Every product ultrafilter has the constructed coordinate-limit tuple, so the proved ultrafilter criterion gives compactness.
**Formalization:** Uses the internal family graphs, dependent-product carrier, and least topology making all projections continuous.
**Axiom note:** AC is explicit; no Hausdorff, nonempty-factor, or nonempty-index hypothesis is added. -/
theorem tychonoff_compact_product {I X T : V} (hAC : AxiomOfChoice V)
    (hfamily : IsTopologicalFamily I X T)
    (hc : ∀ i, i ∈ˢ I → IsCompactSet (value T i) (value X i) (value X i)) :
    IsCompactSet (indexedProductTopology I X T) (indexedProduct I X) (indexedProduct I X) :=
  compact_of_ultrafilter_convergence hAC (indexedProductTopology_isTopology I X T)
    (fun _ hU => indexedProduct_ultrafilter_limit hAC hfamily.topologies hc hU)

/-!
## The empty cases need no Choice

If one factor is empty, the product carrier is empty; the empty
subfamily is a finite subcover of every cover. If there are no
indices, the product has the single empty tuple; one member of
an open cover containing that tuple is already a finite subcover.
These two boundary statements can therefore be proved without
the Choice premise used in the general product theorem.

<details class="proof" markdown="1">
<summary>Proof of the empty-product boundaries</summary>

Use the already checked exact carrier equalities for the
dependent product. In the empty-factor case there is no point
left to cover. In the empty-index case, covering the one empty
function supplies a single covering set. Its singleton family
is finite and covers every product member because every such
member equals that function.

</details>
-/

/-- **Source:** Jech, Chapter 5, empty-factor boundary of the compact-product theorem, p.50.
**Statement:** A product with an actual empty factor is compact without Choice.
**Proof:** The product is empty, and every cover has the empty finite subcover.
**Formalization:** The empty factor is certified at a member of the actual index set. -/
theorem indexedProduct_compact_of_empty_factor {I X T i : V}
    (hi : i ∈ˢ I) (he : value X i = empty) :
    IsCompactSet (indexedProductTopology I X T) (indexedProduct I X) (indexedProduct I X) := by
  have hp := indexedProduct_empty_of_empty_fibre hi he
  refine ⟨Subset.refl _, ?_⟩
  intro C _ _
  refine ⟨empty, empty_finiteSet, empty_subset C, ?_⟩
  intro f hf
  exact (not_mem_empty f (hp ▸ hf)).elim

/-- **Source:** Jech, Chapter 5, empty-index boundary of the compact-product theorem, p.50.
**Statement:** The product over no indices is compact without Choice.
**Proof:** Its carrier consists of the one empty function, so one covering set suffices.
**Formalization:** Uses the exact internal empty-product equality, rather than declaring the empty product empty. -/
theorem indexedProduct_empty_index_compact (X T : V) :
    IsCompactSet (indexedProductTopology empty X T)
      (indexedProduct empty X) (indexedProduct empty X) := by
  have hp := indexedProduct_empty X
  refine ⟨Subset.refl _, ?_⟩
  intro C _ hcover
  have hpoint : (empty : V) ∈ˢ indexedProduct empty X := hp.symm ▸ mem_sing.mpr rfl
  obtain ⟨O, hO, hpointO⟩ := mem_sUnion.mp (hcover empty hpoint)
  refine ⟨sing O, finiteSet_singleton O,
    fun W hW => (mem_sing.mp hW).symm ▸ hO, ?_⟩
  intro f hf
  have hf0 := mem_sing.mp (hp ▸ hf)
  exact mem_sUnion.mpr ⟨O, mem_sing.mpr rfl, hf0.symm ▸ hpointO⟩

end Jech.Chapter05
