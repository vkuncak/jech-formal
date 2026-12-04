import Jech.Chapter11.PolishProducts
import Jech.Chapter05.ChoicePrinciple

/-!
# Compact Cartesian products

Fix a point in the first compact factor. Rectangles refining an open
product cover yield neighborhoods covering the second compact factor.
A finite subcover in the second factor has a common neighborhood of
the first point, obtained by intersecting its finitely many left
factors. Apply compactness in the first factor to these neighborhoods,
then take the union of their finitely many selected cover families.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
  Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 11, finite-dimensional compact subsets underlying (11.15)(vi), p.147.
**Statement:** The product of two compact sets is compact for the actual product topology.
**Proof:** Refine an open product cover locally by rectangles, take a finite subcover in the second factor
above each first-factor point, and take a finite subcover of the resulting first-factor neighborhoods.
**Formalization:** Bounded Choice selects only the finitely many rectangle and cover witnesses from their specified internal families. -/
theorem compact_product {T X S Y K L : V} (hAC : AxiomOfChoice V)
    (hT : IsTopologyOn T X) (hK : IsCompactSet T X K) (hL : IsCompactSet S Y L) :
    IsCompactSet (productTopology T X S Y) (prod X Y) (prod K L) := by
  refine ⟨product_subset hK.1 hL.1, ?_⟩
  intro C hC hCov
  let Uset := sep T (fun U => ∃ D, FiniteSet D ∧ D ⊆ˢ C ∧ prod U L ⊆ˢ sUnion D)
  have hUcover : K ⊆ˢ sUnion Uset := by
    intro x hx
    let R := fun W p => x ∈ˢ pairFirst p ∧ prod (pairFirst p) W ⊆ˢ pairSecond p
    let Wset := sep S (fun W => ∃ p, p ∈ˢ prod T C ∧ R W p)
    have hWcover : L ⊆ˢ sUnion Wset := by
      intro y hy
      obtain ⟨O, hO, hxy⟩ := mem_sUnion.mp (hCov _ (kpair_mem_prod.mpr ⟨hx, hy⟩))
      obtain ⟨U, W, hUT, hWS, hp, hUW⟩ := (mem_productTopology.mp (hC O hO)).2 _ hxy
      obtain ⟨hxU, hyW⟩ := kpair_mem_prod.mp hp
      have hR : R W (kpair U O) := by
        change x ∈ˢ pairFirst (kpair U O) ∧ prod (pairFirst (kpair U O)) W ⊆ˢ pairSecond (kpair U O)
        rw [pairFirst_kpair, pairSecond_kpair]
        exact ⟨hxU, hUW⟩
      exact mem_sUnion.mpr ⟨W, mem_sep.mpr ⟨hWS, kpair U O, kpair_mem_prod.mpr ⟨hUT, hO⟩, hR⟩, hyW⟩
    obtain ⟨D, hDfin, hD, hDL⟩ := hL.2 Wset sep_subset hWcover
    obtain ⟨f, hf, hR⟩ := hAC.select D (prod T C) R (fun W hW => (mem_sep.mp (hD W hW)).2)
    let Cx := image (fun W => pairFirst (value f W)) D
    let U := familyInter X Cx
    have hUT : U ∈ˢ T := by
      apply hT.finite_familyInter (finiteSet_image hDfin _)
      intro P hP
      obtain ⟨W, hW, rfl⟩ := mem_image.mp hP
      exact (prod_coordinates (function_value_mem hf hW)).1
    have hxU : x ∈ˢ U := by
      refine mem_familyInter.mpr ⟨hK.1 x hx, ?_⟩
      intro P hP
      obtain ⟨W, hW, rfl⟩ := mem_image.mp hP
      exact (hR W hW).1
    let E := image (fun W => pairSecond (value f W)) D
    have hEC : E ⊆ˢ C := by
      intro O hO
      obtain ⟨W, hW, rfl⟩ := mem_image.mp hO
      exact (prod_coordinates (function_value_mem hf hW)).2.1
    have hUE : prod U L ⊆ˢ sUnion E := by
      intro q hq
      obtain ⟨z, hz, y, hy, rfl⟩ := mem_prod.mp hq
      obtain ⟨W, hW, hyW⟩ := mem_sUnion.mp (hDL y hy)
      have hzW := (mem_familyInter.mp hz).2 _ (mem_image.mpr ⟨W, hW, rfl⟩)
      exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨W, hW, rfl⟩,
        (hR W hW).2 _ (kpair_mem_prod.mpr ⟨hzW, hyW⟩)⟩
    exact mem_sUnion.mpr ⟨U, mem_sep.mpr ⟨hUT, E, finiteSet_image hDfin _, hEC, hUE⟩, hxU⟩
  obtain ⟨D, hDfin, hD, hDK⟩ := hK.2 Uset sep_subset hUcover
  let R := fun U E => FiniteSet E ∧ E ⊆ˢ C ∧ prod U L ⊆ˢ sUnion E
  obtain ⟨g, hg, hR⟩ := hAC.select D (power C) R (by
    intro U hU
    obtain ⟨E, hE, hEC, hUE⟩ := (mem_sep.mp (hD U hU)).2
    exact ⟨E, mem_power.mpr hEC, hE, hEC, hUE⟩)
  let E := sUnion (image (value g) D)
  have hEfin : FiniteSet E := by
    apply finiteSet_sUnion (finiteSet_image hDfin _)
    intro H hH
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hH
    exact (hR U hU).1
  refine ⟨E, hEfin, ?_, ?_⟩
  · intro O hO
    obtain ⟨H, hH, hOH⟩ := mem_sUnion.mp hO
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hH
    exact (hR U hU).2.1 O hOH
  · intro q hq
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hq
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp (hDK x hx)
    obtain ⟨O, hO, hxy⟩ := mem_sUnion.mp ((hR U hU).2.2 _ (kpair_mem_prod.mpr ⟨hxU, hy⟩))
    exact mem_sUnion.mpr ⟨O, mem_sUnion.mpr ⟨_, mem_image.mpr ⟨U, hU, rfl⟩, hO⟩, hxy⟩

end Jech.Chapter11
