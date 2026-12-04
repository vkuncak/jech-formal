import Jech.Chapter11.CompactSectionCovers
import Jech.Chapter04.Caratheodory
import Jech.Chapter04.RealMultiplication

/-!
# Area bounds from finitely many section covers

The horizontal sides of a finite rectangle cover may overlap.
Split the horizontal test set at the first side, bound the inside
strip by that rectangle and keep only the remaining rectangles
on the outside strip. Carathéodory measurability of the horizontal
sides makes the two horizontal costs add exactly.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 11, the compact direction of Lemma 11.12, p.148.
**Statement:** A finite rectangle cover with the same vertical cost bound on each side has area at most that bound times the outer measure of the horizontal test set.
**Proof:** Induct on the cover. Split the horizontal test set by one horizontal side and compare its inside strip to the corresponding rectangle and its outside strip to the remaining cover.
**Formalization:** The rectangle estimate is explicit and the finite disjointification uses the Carathéodory splitting identity on actual internal sets. -/
theorem finite_rectangular_section_bound {m n X Y K D W q : V}
    (hm : IsOuterMeasure m X) (hn : IsOuterMeasure n (prod X Y))
    (hW : W ⊆ˢ X) (hWfin : value m W ∈ˢ (realSet : V))
    (hq : q ∈ˢ (realSet : V)) (hq0 : realZero ⊆ˢ q)
    (hK : K ⊆ˢ prod X Y) (hDfin : FiniteSet D)
    (hrect : ∀ p, p ∈ˢ D →
      IsCaratheodoryMeasurable m X (pairFirst p) ∧ pairSecond p ⊆ˢ Y ∧
        ∀ x, x ∈ˢ pairFirst p → verticalSection Y K x ⊆ˢ pairSecond p)
    (hstrip : ∀ p, p ∈ˢ D → ∀ L, L ⊆ˢ W → L ⊆ˢ pairFirst p →
      value n (prod L (pairSecond p)) ⊆ˢ realMul q (value m L))
    (hcover : inter K (prod W Y) ⊆ˢ sUnion (image (fun p => prod (pairFirst p) (pairSecond p)) D)) :
    value n (inter K (prod W Y)) ⊆ˢ realMul q (value m W) := by
  have hfin : ∀ L, L ⊆ˢ W → value m L ∈ˢ (realSet : V) := fun L hL =>
    enn_finite_of_subset_real (hm.value_mem (Subset.trans hL hW)) hWfin
      (hm.monotone L W (Subset.trans hL hW) hW hL)
  apply finiteSet_induction (fun D =>
    (∀ p, p ∈ˢ D → IsCaratheodoryMeasurable m X (pairFirst p) ∧ pairSecond p ⊆ˢ Y ∧
      ∀ x, x ∈ˢ pairFirst p → verticalSection Y K x ⊆ˢ pairSecond p) →
    (∀ p, p ∈ˢ D → ∀ L, L ⊆ˢ W → L ⊆ˢ pairFirst p →
      value n (prod L (pairSecond p)) ⊆ˢ realMul q (value m L)) →
    ∀ L, L ⊆ˢ W → inter K (prod L Y) ⊆ˢ sUnion (image (fun p => prod (pairFirst p) (pairSecond p)) D) →
      value n (inter K (prod L Y)) ⊆ˢ realMul q (value m L))
    ?_ ?_ hDfin hrect hstrip W (Subset.refl _) hcover
  · intro _ _ L hL hcov
    have he : inter K (prod L Y) = empty := by
      apply Subset.antisymm ?_ (empty_subset _)
      intro p hp
      obtain ⟨R, hR, _⟩ := mem_sUnion.mp (hcov p hp)
      obtain ⟨r, hr, _⟩ := mem_image.mp hR
      exact (not_mem_empty r hr).elim
    rw [he, hn.empty_eq]
    exact realMul_nonnegative hq (hfin L hL) hq0 (enn_nonnegative (hm.value_mem (Subset.trans hL hW)))
  · intro D p _ ih hrect' hstrip' L hL hcov
    classical
    let A := pairFirst p
    let B := pairSecond p
    let L₁ := inter L A
    let L₂ := diff L A
    let K₁ := inter K (prod L₁ Y)
    let K₂ := inter K (prod L₂ Y)
    have hp : p ∈ˢ binUnion D (sing p) := mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
    obtain ⟨hA, hB, hsec⟩ := hrect' p hp
    have hL₁ : L₁ ⊆ˢ W := Subset.trans (inter_subset_left _ _) hL
    have hL₂ : L₂ ⊆ˢ W := Subset.trans sep_subset hL
    have hK₁R : K₁ ⊆ˢ prod L₁ B := by
      intro r hr
      obtain ⟨hrK, hrP⟩ := mem_inter.mp hr
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hrP
      have hyB := hsec x (mem_inter.mp hx).2 y (mem_verticalSection.mpr ⟨hy, hrK⟩)
      exact kpair_mem_prod.mpr ⟨hx, hyB⟩
    have h₁ : value n K₁ ⊆ˢ realMul q (value m L₁) :=
      Subset.trans (hn.monotone _ _ (Subset.trans (inter_subset_left _ _) hK)
        (product_subset (Subset.trans hL₁ hW) hB) hK₁R)
        (hstrip' p hp L₁ hL₁ (inter_subset_right _ _))
    have hK₂cov : K₂ ⊆ˢ sUnion (image (fun p => prod (pairFirst p) (pairSecond p)) D) := by
      intro r hr
      obtain ⟨hrK, hrP⟩ := mem_inter.mp hr
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hrP
      obtain ⟨R, hR, hpoint⟩ := mem_sUnion.mp (hcov _ (mem_inter.mpr
        ⟨hrK, kpair_mem_prod.mpr ⟨(mem_diff.mp hx).1, hy⟩⟩))
      obtain ⟨r, hrD, rfl⟩ := mem_image.mp hR
      rcases mem_binUnion.mp hrD with hd | he
      · exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨r, hd, rfl⟩, hpoint⟩
      · obtain rfl := mem_sing.mp he
        exact ((mem_diff.mp hx).2 (kpair_mem_prod.mp hpoint).1).elim
    have h₂ : value n K₂ ⊆ˢ realMul q (value m L₂) :=
      ih (fun r hr => hrect' r (mem_binUnion.mpr (Or.inl hr)))
        (fun r hr => hstrip' r (mem_binUnion.mpr (Or.inl hr))) L₂ hL₂ hK₂cov
    have hcoverUnion : inter K (prod L Y) ⊆ˢ binUnion K₁ K₂ := by
      intro r hr
      obtain ⟨hrK, hrP⟩ := mem_inter.mp hr
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hrP
      by_cases hxA : x ∈ˢ A
      · exact mem_binUnion.mpr (Or.inl (mem_inter.mpr
          ⟨hrK, kpair_mem_prod.mpr ⟨mem_inter.mpr ⟨hx, hxA⟩, hy⟩⟩))
      · exact mem_binUnion.mpr (Or.inr (mem_inter.mpr
          ⟨hrK, kpair_mem_prod.mpr ⟨mem_diff.mpr ⟨hx, hxA⟩, hy⟩⟩))
    have hK₁ : K₁ ⊆ˢ prod X Y := Subset.trans (inter_subset_left _ _) hK
    have hK₂ : K₂ ⊆ˢ prod X Y := Subset.trans (inter_subset_left _ _) hK
    have hunion : binUnion K₁ K₂ ⊆ˢ prod X Y := fun z hz => (mem_binUnion.mp hz).elim (hK₁ z) (hK₂ z)
    have hsplit := hA.2 L (Subset.trans hL hW)
    have he : realMul q (value m L) = ennAdd (realMul q (value m L₁)) (realMul q (value m L₂)) :=
      (congrArg (realMul q) hsplit).trans (realMul_add hq (hfin L₁ hL₁) (hfin L₂ hL₂))
    rw [he]
    exact Subset.trans (hn.monotone _ _ (Subset.trans (inter_subset_left _ _) hK) hunion hcoverUnion)
      (Subset.trans (hn.binary_subadd hK₁ hK₂) (ennAdd_mono h₁ h₂))

/-- **Source:** Jech, Chapter 11, compact-section estimate for Lemma 11.12, p.148.
**Statement:** If each vertical section has an open cover with a common strip cost bound, the same bound times the horizontal outer value bounds the portion over a finite-measure horizontal set.
**Proof:** Obtain finitely many admissible rectangles by compactness and apply the finite rectangular estimate.
**Formalization:** The admissibility predicate is the concrete outer-measure inequality on every horizontal subset of the test set. -/
theorem compact_verticalSection_outer_bound {T X S Y K m n W q : V}
    (hT : IsTopologyOn T X) (hS : IsTopologyOn S Y) (hX : IsHausdorffSpace T X)
    (hP : IsHausdorffSpace (productTopology T X S Y) (prod X Y))
    (hK : IsCompactSet (productTopology T X S Y) (prod X Y) K)
    (hm : IsOuterMeasure m X) (hn : IsOuterMeasure n (prod X Y))
    (hopen : ∀ A, A ∈ˢ T → IsCaratheodoryMeasurable m X A)
    (hW : W ⊆ˢ X) (hWfin : value m W ∈ˢ (realSet : V))
    (hq : q ∈ˢ (realSet : V)) (hq0 : realZero ⊆ˢ q)
    (hsections : ∀ x, x ∈ˢ image (value (firstProjection X Y)) K →
      ∃ U, U ∈ˢ S ∧ (∀ L, L ⊆ˢ W → value n (prod L U) ⊆ˢ realMul q (value m L)) ∧
        verticalSection Y K x ⊆ˢ U) :
    value n (inter K (prod W Y)) ⊆ˢ realMul q (value m W) := by
  obtain ⟨D, hDfin, hD, hcov⟩ := compact_verticalSection_finite_cover
    (fun U => ∀ L, L ⊆ˢ W → value n (prod L U) ⊆ˢ realMul q (value m L)) hT hS hX hP hK hsections
  apply finite_rectangular_section_bound hm hn hW hWfin hq hq0 hK.1 hDfin ?_ ?_
    (Subset.trans (inter_subset_left _ _) hcov)
  · intro p hp
    have h := hD p hp
    have hmem := prod_coordinates h.1
    exact ⟨hopen _ hmem.1, hS.open_subset hmem.2.1, h.2.2⟩
  · intro p hp L hL _
    exact (hD p hp).2.1 L hL

end Jech.Chapter11
