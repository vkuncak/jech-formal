import Jech.Chapter04.CompactHomeomorphisms
import Jech.Chapter11.KuratowskiUlam

/-!
# Finite rectangle covers from compact sections

For a compact subset of a product, an open set containing the
vertical section at one point also contains the sections above an
open neighborhood of that point. The obstruction is the projection
of the compact part outside the open vertical set. Thus a prescribed
family of admissible open vertical covers produces a finite rectangle
cover whenever every section admits such a cover.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

private theorem closed_inter_product {T X A B : V} (hT : IsTopologyOn T X)
    (hA : IsClosed T X A) (hB : IsClosed T X B) : IsClosed T X (inter A B) :=
  ⟨Subset.trans (inter_subset_left A B) hA.1, by
    rw [relativeComplement_inter]
    exact hT.binUnion_mem hA.2 hB.2⟩

/-- **Source:** Jech, Chapter 11, the compact-section proof of the null-section implication in Lemma 11.12, p.148.
**Statement:** If an open vertical set contains one section of a compact product subset, it contains the sections above a whole neighborhood of that first coordinate.
**Proof:** Project the compact intersection with the complementary vertical cylinder to the first factor. The complement of this compact projection is the required open neighborhood.
**Formalization:** The projection, compact intersection and neighborhood are actual internal sets. -/
theorem compact_verticalSection_open_tube {T X S Y K x U : V}
    (hT : IsTopologyOn T X) (hS : IsTopologyOn S Y) (hX : IsHausdorffSpace T X)
    (hP : IsHausdorffSpace (productTopology T X S Y) (prod X Y))
    (hK : IsCompactSet (productTopology T X S Y) (prod X Y) K)
    (hx : x ∈ˢ X) (hU : U ∈ˢ S) (hSub : verticalSection Y K x ⊆ˢ U) :
    ∃ N, N ∈ˢ T ∧ x ∈ˢ N ∧ ∀ z, z ∈ˢ N → verticalSection Y K z ⊆ˢ U := by
  let C := inter K (inverseImage (secondProjection X Y) (diff Y U))
  let P := image (value (firstProjection X Y)) C
  have hKc := hK.closed_of_hausdorff (productTopology_isTopology hT hS) hP
  have hCc : IsClosed (productTopology T X S Y) (prod X Y) C :=
    closed_inter_product (productTopology_isTopology hT hS) hKc
      ((secondProjection_continuous hT hS).closed_preimage (hS.closed_complement hU))
  have hC := hK.closed_subset hCc (inter_subset_left _ _)
  have hClosed : IsClosed T X P :=
    (hC.continuous_image (firstProjection_continuous hT hS)).closed_of_hausdorff hT hX
  have hxP : ¬ x ∈ˢ P := by
    intro hp
    obtain ⟨p, hp, he⟩ := mem_image.mp hp
    have hpK := (mem_inter.mp hp).1
    have hpXY := hK.1 p hpK
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hpXY
    have hv₁ : value (firstProjection X Y) (kpair a b) = a := by
      rw [firstProjection, value_graph_on _ _ (hK.1 _ hpK), pairFirst_kpair]
    have hv₂ : value (secondProjection X Y) (kpair a b) = b := by
      rw [secondProjection, value_graph_on _ _ (hK.1 _ hpK), pairSecond_kpair]
    have hxb : b ∈ˢ verticalSection Y K x :=
      mem_verticalSection.mpr ⟨hb, (he.trans hv₁).symm ▸ hpK⟩
    have hn := ((preimage_mem_iff (secondProjection_function X Y)).mp (mem_inter.mp hp).2).2
    exact (mem_diff.mp (hv₂ ▸ hn)).2 (hSub b hxb)
  refine ⟨diff X P, hClosed.2, mem_diff.mpr ⟨hx, hxP⟩, ?_⟩
  intro z hz y hy
  classical
  apply Classical.byContradiction
  intro hyn
  have hyz := mem_verticalSection.mp hy
  have hpXY : kpair z y ∈ˢ prod X Y := kpair_mem_prod.mpr ⟨(mem_diff.mp hz).1, hyz.1⟩
  have hpC : kpair z y ∈ˢ C := by
    apply mem_inter.mpr
    refine ⟨hyz.2, (preimage_mem_iff (secondProjection_function X Y)).mpr ⟨hpXY, ?_⟩⟩
    rw [secondProjection, value_graph_on _ _ hpXY, pairSecond_kpair]
    exact mem_diff.mpr ⟨hyz.1, hyn⟩
  have he : z = value (firstProjection X Y) (kpair z y) := by
    rw [firstProjection, value_graph_on _ _ hpXY, pairFirst_kpair]
  exact (mem_diff.mp hz).2 (mem_image.mpr ⟨_, hpC, he⟩)

/-- **Source:** Jech, Chapter 11, finite rectangle reduction for Lemma 11.12, p.148.
**Statement:** A compact product subset has a finite cover by rectangles whose vertical open sides are in a prescribed family, provided each section has an open cover from that family.
**Proof:** The tube lemma gives an open horizontal neighborhood with the same vertical bound. Compactness of the first projection gives a finite subcover, which lifts to finitely many actual rectangles.
**Formalization:** The finite cover is a set of ordered pairs, with all factor and admissibility conditions retained. -/
theorem compact_verticalSection_finite_cover {T X S Y K : V} (F : V → Prop)
    (hT : IsTopologyOn T X) (hS : IsTopologyOn S Y) (hX : IsHausdorffSpace T X)
    (hP : IsHausdorffSpace (productTopology T X S Y) (prod X Y))
    (hK : IsCompactSet (productTopology T X S Y) (prod X Y) K)
    (hsections : ∀ x, x ∈ˢ image (value (firstProjection X Y)) K →
      ∃ U, U ∈ˢ S ∧ F U ∧ verticalSection Y K x ⊆ˢ U) :
    ∃ D, FiniteSet D ∧
      (∀ p, p ∈ˢ D → p ∈ˢ prod T S ∧ F (pairSecond p) ∧
        ∀ x, x ∈ˢ pairFirst p → verticalSection Y K x ⊆ˢ pairSecond p) ∧
      K ⊆ˢ sUnion (image (fun p => prod (pairFirst p) (pairSecond p)) D) := by
  let P := image (value (firstProjection X Y)) K
  let C := sep (prod T S) (fun p => F (pairSecond p) ∧
    ∀ x, x ∈ˢ pairFirst p → verticalSection Y K x ⊆ˢ pairSecond p)
  let H := image pairFirst C
  have hPcompact := hK.continuous_image (firstProjection_continuous hT hS)
  have hH : H ⊆ˢ T := by
    intro N hN
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hN
    exact (prod_coordinates (mem_sep.mp hp).1).1
  have hPH : P ⊆ˢ sUnion H := by
    intro x hx
    obtain ⟨U, hU, hF, hsub⟩ := hsections x hx
    obtain ⟨N, hN, hxN, htube⟩ := compact_verticalSection_open_tube hT hS hX hP hK
      (hPcompact.1 x hx) hU hsub
    have hp : kpair N U ∈ˢ C := by
      apply mem_sep.mpr
      exact ⟨kpair_mem_prod.mpr ⟨hN, hU⟩, by simpa only [pairFirst_kpair, pairSecond_kpair] using And.intro hF htube⟩
    exact mem_sUnion.mpr ⟨N, mem_image.mpr ⟨kpair N U, hp, (pairFirst_kpair _ _).symm⟩, hxN⟩
  obtain ⟨E, hEfin, hEH, hPE⟩ := hPcompact.2 H hH hPH
  obtain ⟨D, hDfin, hDC, hED⟩ := finite_subset_image_lift pairFirst hEfin hEH
  refine ⟨D, hDfin, fun p hp => mem_sep.mp (hDC p hp), ?_⟩
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp (hK.1 p hp)
  have hxP : x ∈ˢ P := by
    apply mem_image.mpr
    refine ⟨kpair x y, hp, ?_⟩
    rw [firstProjection, value_graph_on _ _ (hK.1 _ hp), pairFirst_kpair]
  obtain ⟨N, hNE, hxN⟩ := mem_sUnion.mp (hPE x hxP)
  obtain ⟨q, hq, rfl⟩ := mem_image.mp (hED N hNE)
  have hl := (mem_sep.mp (hDC q hq)).2.2
  have hxy : kpair x y ∈ˢ prod (pairFirst q) (pairSecond q) :=
    kpair_mem_prod.mpr ⟨hxN, hl x hxN y (mem_verticalSection.mpr ⟨hy, hp⟩)⟩
  exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨q, hq, rfl⟩, hxy⟩

end Jech.Chapter11
