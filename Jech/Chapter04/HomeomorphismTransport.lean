import Jech.Chapter04.CompactHomeomorphisms

/-!
# Moving topological constructions across a homeomorphism

The definition of a Polish space allows us to present a space by a
homeomorphism to a complete separable metric space. A theorem proved
using that metric must therefore be transported back to the original
carrier and topology. This passage preserves actual sets and maps: the
inverse is the internal inverse graph, a composite is the internal
composition graph, and the image of a subset is its Replacement image.

Homeomorphisms preserve open and closed sets because the direct image
under one direction is an inverse image under the other. They also
preserve absence of isolated points. A neighborhood of an image point
pulls back to a neighborhood of its preimage; a second source point
gives a second image point, with distinctness supplied by injectivity.

<details class="proof" markdown="1">
<summary>Proof of the transport principles</summary>

Reversing an ordered pair twice restores it. Reversing a composite
reverses its two factors and their order. These graph equalities,
together with the already proved composition theorem for continuous
maps, show that inverse homeomorphisms and composites are
homeomorphisms. For a source subset $A$, bijectivity identifies $f[A]$
with the preimage of $A$ under $f^{-1}$, proving both open and closed
image assertions. To preserve a limit point, pull back a neighborhood,
find a distinct point of $A$ in it, and apply the injection. The same
pullback procedure transports disjoint neighborhoods and hence the
Hausdorff property.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, inverse homeomorphisms, pp. 42–45.
**Statement:** Reversing a relation graph twice gives the original graph.
**Proof:** Decompose its elements into ordered pairs and reverse each pair
twice. **Formalization:** Relationhood excludes unrelated nonpair elements. -/
theorem inverse_inverse_relation {f : V} (hf : IsRelation f) :
    Jech.Chapter01.inverse (Jech.Chapter01.inverse f) = f := by
  apply ext
  intro p
  constructor
  · intro hp
    obtain ⟨x, y, rfl⟩ := inverse_isRelation _ p hp
    exact kpair_mem_inverse.mp (kpair_mem_inverse.mp hp)
  · intro hp
    obtain ⟨x, y, rfl⟩ := hf p hp
    exact kpair_mem_inverse.mpr (kpair_mem_inverse.mpr hp)

/-- **Source:** Jech, Chapter 4, inverse composites of homeomorphisms,
pp. 42–45. **Statement:** Reversing a composite reverses the factors and
their order. **Proof:** Reverse the two ordered pairs through the same
intermediate point. **Formalization:** The equality holds for the internal
relation constructions even without function hypotheses. -/
theorem inverse_compose_graphs (g f : V) :
    Jech.Chapter01.inverse (compose g f) =
      compose (Jech.Chapter01.inverse f) (Jech.Chapter01.inverse g) := by
  apply ext
  intro p
  constructor
  · intro hp
    obtain ⟨z, x, rfl⟩ := inverse_isRelation _ p hp
    obtain ⟨y, hxy, hyz⟩ := kpair_mem_compose.mp (kpair_mem_inverse.mp hp)
    exact kpair_mem_compose.mpr ⟨y, kpair_mem_inverse.mpr hyz, kpair_mem_inverse.mpr hxy⟩
  · intro hp
    have hr : IsRelation (compose (Jech.Chapter01.inverse f) (Jech.Chapter01.inverse g)) :=
      (prod_isRelation _ _).mono sep_subset
    obtain ⟨z, x, rfl⟩ := hr p hp
    obtain ⟨y, hzy, hyx⟩ := kpair_mem_compose.mp hp
    exact kpair_mem_inverse.mpr (kpair_mem_compose.mpr
      ⟨y, kpair_mem_inverse.mp hyx, kpair_mem_inverse.mp hzy⟩)

/-- **Source:** Jech, Chapter 4, symmetry of homeomorphism, pp. 42–45.
**Statement:** The inverse graph of a homeomorphism is a homeomorphism
in the reverse direction. **Proof:** Inverse bijectivity swaps the carriers,
and reversing twice recovers forward continuity.
**Formalization:** Uses the same internal inverse graph as the definition. -/
theorem IsHomeomorphismFrom.symm {f X TX Y TY : V}
    (hf : IsHomeomorphismFrom f X TX Y TY) :
    IsHomeomorphismFrom (Jech.Chapter01.inverse f) Y TY X TX := by
  refine ⟨inverse_isBijectionFrom hf.1, hf.2.2, ?_⟩
  rw [inverse_inverse_relation hf.1.1.1.1]
  exact hf.2.1

/-- **Source:** Jech, Chapter 4, composition of homeomorphisms,
pp. 42–45. **Statement:** The composite of two compatible homeomorphisms
is a homeomorphism. **Proof:** Compose the bijections and both directions
of continuity, using the inverse-composite graph identity.
**Formalization:** The outer map is the first composition argument. -/
theorem IsHomeomorphismFrom.comp {f g X TX Y TY Z TZ : V}
    (hg : IsHomeomorphismFrom g Y TY Z TZ)
    (hf : IsHomeomorphismFrom f X TX Y TY) :
    IsHomeomorphismFrom (compose g f) X TX Z TZ := by
  refine ⟨compose_isBijectionFrom hg.1 hf.1, hg.2.1.comp hf.2.1, ?_⟩
  rw [inverse_compose_graphs]
  exact hf.2.2.comp hg.2.2

/-- **Source:** Jech, Chapter 4, images of open sets under a homeomorphism,
pp. 42–45. **Statement:** A source-open set has open direct image.
**Proof:** Identify that image with its preimage under the continuous inverse.
**Formalization:** The source topology supplies the necessary carrier inclusion. -/
theorem IsHomeomorphismFrom.open_image {f X TX Y TY A : V}
    (hf : IsHomeomorphismFrom f X TX Y TY) (hTX : IsTopologyOn TX X)
    (hA : A ∈ˢ TX) : image (value f) A ∈ˢ TY := by
  rw [bijection_image_eq_inverse_preimage hf.1 (hTX.open_subset hA)]
  exact hf.2.2.2 A hA

/-- **Source:** Jech, Chapter 4, transport of closed subspaces,
pp. 42–45. **Statement:** A homeomorphism sends a closed source subset
to a closed target subset. **Proof:** Identify the image with its preimage
under the inverse map, and use closed-preimage continuity.
**Formalization:** Closedness is relative to the declared ambient carriers. -/
theorem IsHomeomorphismFrom.closed_image {f X TX Y TY A : V}
    (hf : IsHomeomorphismFrom f X TX Y TY) (hA : IsClosed TX X A) :
    IsClosed TY Y (image (value f) A) := by
  rw [bijection_image_eq_inverse_preimage hf.1 hA.1]
  exact hf.2.2.closed_preimage hA

/-- **Source:** Jech, Chapter 4, continuity into a subspace and its ambient
space, pp. 42–45. **Statement:** A continuous map into an inherited
subspace is continuous into the ambient space.
**Proof:** An ambient open set has the same preimage as its trace on the
subspace. **Formalization:** Keeps the original graph and exact domain. -/
theorem IsContinuousFrom.toAmbient {f X TX A Y TY : V}
    (hf : IsContinuousFrom f X TX A (subspaceTopology TY A)) (hA : A ⊆ˢ Y) :
    IsContinuousFrom f X TX Y TY := by
  have hF : IsFunctionFrom f X Y := ⟨hf.1.1, hf.1.2.1, Subset.trans hf.1.2.2 hA⟩
  refine ⟨hF, ?_⟩
  intro U hU
  have he : inverseImage f U = inverseImage f (inter A U) := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨hxX, hv⟩ := (preimage_mem_iff hf.1).mp hx
      exact (preimage_mem_iff hf.1).mpr
        ⟨hxX, mem_inter.mpr ⟨function_value_mem hf.1 hxX, hv⟩⟩
    · intro hx
      obtain ⟨hxX, hv⟩ := (preimage_mem_iff hf.1).mp hx
      exact (preimage_mem_iff hf.1).mpr ⟨hxX, (mem_inter.mp hv).2⟩
  rw [he]
  exact hf.2 _ (mem_subspaceTopology.mpr ⟨U, hU, rfl⟩)

/-- **Source:** Jech, Chapter 4, transport of perfect subsets, especially
Exercise 4.19, p. 45. **Statement:** The image of a nonempty perfect set
under a homeomorphism is nonempty perfect.
**Proof:** Closedness is preserved; a pulled-back neighborhood contains
a second target-set point whose image stays distinct by injectivity.
**Formalization:** Perfectness retains its explicit nonemptiness clause. -/
theorem IsHomeomorphismFrom.perfect_image {f X TX Y TY A : V}
    (hf : IsHomeomorphismFrom f X TX Y TY) (hA : IsPerfectSet TX X A) :
    IsPerfectSet TY Y (image (value f) A) := by
  refine ⟨?_, hf.closed_image hA.2.1, ?_⟩
  · intro hempty
    apply hA.1
    apply eq_empty
    intro x hx
    exact not_mem_empty (value f x) (hempty ▸ mem_image.mpr ⟨x, hx, rfl⟩)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have hxX := hA.2.1.1 x hx
    refine ⟨function_value_mem hf.1.1 hxX, ?_⟩
    intro U hU hxU
    have hxpre := (preimage_mem_iff hf.1.1).mpr ⟨hxX, hxU⟩
    obtain ⟨z, hzpre, hzA, hzx⟩ := (hA.2.2 x hx).2
      (inverseImage f U) (hf.2.1.2 U hU) hxpre
    refine ⟨value f z, ((preimage_mem_iff hf.1.1).mp hzpre).2,
      mem_image.mpr ⟨z, hzA, rfl⟩, ?_⟩
    intro he
    exact hzx ((show IsInjectionFrom f X Y from ⟨hf.1.1, hf.1.2.1⟩).value_injective
      (hA.2.1.1 z hzA) hxX he)

/-- **Source:** Jech, Chapter 4, perfect Polish presentations,
Exercise 4.19, p. 45. **Statement:** If the entire source of a homeomorphism
is nonempty perfect, so is its entire target.
**Proof:** Apply perfect-image transport and the exact range equation.
**Formalization:** This is the carrier-level form used to pass to a
compatible complete metric presentation. -/
theorem IsHomeomorphismFrom.perfect_target {f X TX Y TY : V}
    (hf : IsHomeomorphismFrom f X TX Y TY) (hX : IsPerfectSet TX X X) :
    IsPerfectSet TY Y Y := by
  have h := hf.perfect_image hX
  rw [image_values_eq_range hf.1.1, hf.1.2.2] at h
  exact h

/-- **Source:** Jech, Chapter 4, separation preserved by homeomorphisms,
pp. 42–45. **Statement:** The target of a homeomorphism from a Hausdorff
space is Hausdorff. **Proof:** Distinct target points have distinct inverse
images; inverse preimages of their disjoint source neighborhoods separate
them. **Formalization:** No metric or countability premise is required. -/
theorem IsHomeomorphismFrom.hausdorff_target {f X TX Y TY : V}
    (hf : IsHomeomorphismFrom f X TX Y TY) (hX : IsHausdorffSpace TX X) :
    IsHausdorffSpace TY Y := by
  intro y hy z hz hyz
  have hinv := inverse_isBijectionFrom hf.1
  have hyX := function_value_mem hinv.1 hy
  have hzX := function_value_mem hinv.1 hz
  have hne : value (Jech.Chapter01.inverse f) y ≠ value (Jech.Chapter01.inverse f) z := by
    intro he
    exact hyz ((show IsInjectionFrom (Jech.Chapter01.inverse f) Y X from
      ⟨hinv.1, hinv.2.1⟩).value_injective hy hz he)
  obtain ⟨U, W, hU, hW, hyU, hzW, hdis⟩ := hX _ hyX _ hzX hne
  refine ⟨inverseImage (Jech.Chapter01.inverse f) U,
    inverseImage (Jech.Chapter01.inverse f) W,
    hf.2.2.2 U hU, hf.2.2.2 W hW,
    (preimage_mem_iff hinv.1).mpr ⟨hy, hyU⟩,
    (preimage_mem_iff hinv.1).mpr ⟨hz, hzW⟩, ?_⟩
  apply eq_empty
  intro t ht
  have hu := ((preimage_mem_iff hinv.1).mp (mem_inter.mp ht).1).2
  have hw := ((preimage_mem_iff hinv.1).mp (mem_inter.mp ht).2).2
  exact not_mem_empty _ (hdis ▸ mem_inter.mpr ⟨hu, hw⟩)

end Jech.Chapter04
