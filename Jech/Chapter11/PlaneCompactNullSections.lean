import Jech.Chapter11.CompactSectionBounds
import Jech.Chapter11.PlaneProductBounds
import Jech.Chapter11.OpenCoverApproximation
import Jech.Chapter11.PlaneMeasurability

/-!
# Null sections of compact subsets of the plane

An open cover of a null section can have arbitrarily small vertical
cost. Compactness and the finite area estimate turn these individual
covers into a bound for the area over a finite horizontal set.
To allow an exceptional null set, cover that set by an open set of
small outer length and remove its horizontal cylinder. The remaining
set is compact, and the removed strip has arbitrarily small area.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

private theorem real_productTopology_hausdorff :
    IsHausdorffSpace (productTopology realTopology (realSet : V) realTopology realSet)
      (prod realSet realSet) := by
  rw [← realMetric_topology, ← productMetric_topology real_metric real_metric]
  exact metricTopology_hausdorff (productMetric_isMetric real_metric real_metric)

private theorem real_line_hausdorff : IsHausdorffSpace (realTopology : V) realSet := by
  rw [← realMetric_topology]
  exact metricTopology_hausdorff real_metric

private theorem zero_of_all_small_products {v c : V} (hv : v ∈ˢ (ennrealSet : V))
    (hc : c ∈ˢ (realSet : V)) (hc0 : realZero ⊆ˢ c)
    (hbound : ∀ q, q ∈ˢ (realSet : V) → RealLT realZero q → v ⊆ˢ realMul q c) : v = realZero := by
  classical
  have h1 := hbound realOne real_zero_one_mem.2 realZero_lt_one
  rw [realMul_comm real_zero_one_mem.2 hc, realMul_one hc] at h1
  have hvR := enn_finite_of_subset_real hv hc h1
  by_cases he : c = realZero
  · exact Subset.antisymm (he ▸ h1) (enn_nonnegative hv)
  apply Classical.byContradiction
  intro hn
  have hpos : RealLT realZero v := ⟨enn_nonnegative hv, Ne.symm hn⟩
  obtain ⟨s, hs, hsp, hsv⟩ := real_dense.between real_zero_one_mem.1 hvR hpos
  let q := realDiv s c
  have hq := realDiv_mem_realSet hs hc
  have hcp : RealLT realZero c := ⟨hc0, Ne.symm he⟩
  have hqp : RealLT realZero q :=
    realMul_pos hs (realInv_mem_realSet hc) hsp (realInv_pos hc hcp)
  have hb := hbound q hq hqp
  change v ⊆ˢ realMul (realDiv s c) c at hb
  rw [realDiv_mul_cancel hs hc he] at hb
  exact hsv.2 (Subset.antisymm hsv.1 hb)

/-- **Source:** Jech, Chapter 11, compact case of the converse in Lemma 11.12, p.148.
**Statement:** A compact set in the plane contained over a finite outer-length horizontal set has area zero if all its vertical sections are null.
**Proof:** Every vertical section has an open cover of arbitrarily small outer length. Compactness gives a finite horizontal cover, and the product and finite-cover estimates bound the area by the small length times the horizontal outer length.
**Formalization:** The actual line and plane outer measures are the interval and rectangle cover constructions. -/
theorem planeOuter_compact_null_of_null_sections (hCC : CountableChoice V) {K W : V}
    (hK : IsCompactSet (productTopology realTopology (realSet : V) realTopology realSet)
      (prod realSet realSet) K)
    (hW : W ⊆ˢ (realSet : V)) (hWfin : value lebesgueOuterMeasure W ∈ˢ (realSet : V))
    (hKW : K ⊆ˢ prod W (realSet : V))
    (hsections : ∀ x, x ∈ˢ image (value (firstProjection realSet realSet)) K →
      value lebesgueOuterMeasure (verticalSection realSet K x) = realZero) :
    value planeOuterMeasure K = realZero := by
  have hm := lebesgueOuter_isOuterMeasure hCC
  have hn := planeOuter_isOuterMeasure hCC
  apply zero_of_all_small_products (hn.value_mem hK.1) hWfin (enn_nonnegative (hm.value_mem hW))
  intro q hq hqp
  have he : inter K (prod W (realSet : V)) = K :=
    Subset.antisymm (inter_subset_left _ _) (fun p hp => mem_inter.mpr ⟨hp, hKW p hp⟩)
  rw [← he]
  apply compact_verticalSection_outer_bound real_topology real_topology real_line_hausdorff
    real_productTopology_hausdorff hK hm hn
    (fun U hU => mem_caratheodorySets.mp (borel_lebesgue_measurable hCC (open_isBorel real_topology hU)))
    hW hWfin hq hqp.1
  intro x hx
  have hlt : CutLT (value lebesgueOuterMeasure (verticalSection realSet K x)) q := by
    rw [hsections x hx]
    exact hqp
  obtain ⟨U, hU, hsub, hu⟩ := lebesgue_outer_openUpper hCC sep_subset hq hlt
  refine ⟨U, hU, ?_, hsub⟩
  intro L hL
  have hLR := Subset.trans hL hW
  have hUR := real_topology.open_subset hU
  have hLf := enn_finite_of_subset_real (hm.value_mem hLR) hWfin (hm.monotone _ _ hLR hW hL)
  have hUf := enn_finite_of_subset_real (hm.value_mem hUR) hq hu
  apply Subset.trans (planeOuter_product_le_finite hCC hLR hUR hLf hUf)
  rw [realMul_comm hUf hLf, realMul_comm hq hLf]
  exact realMul_mono_left_of_nonneg hLf hUf hq (enn_nonnegative (hm.value_mem hLR)) hu

/-- **Source:** Jech, Chapter 11, compact case of Lemma 11.12 with an exceptional null set, p.148.
**Statement:** A compact set inside a product of two finite outer-length sets is plane-null if its sections are null outside a null set of first coordinates.
**Proof:** Enlarge the exceptional set to a small open set. The compact part outside its cylinder has null sections everywhere and hence area zero. Bound the removed strip by the product of its horizontal and vertical outer lengths.
**Formalization:** The conclusion is an exact outer-value equality for the existing rectangle-based plane measure. -/
theorem planeOuter_compact_null_of_aeNull_sections (hCC : CountableChoice V) {K W H E : V}
    (hK : IsCompactSet (productTopology realTopology (realSet : V) realTopology realSet)
      (prod realSet realSet) K)
    (hW : W ⊆ˢ (realSet : V)) (hWfin : value lebesgueOuterMeasure W ∈ˢ (realSet : V))
    (hH : H ⊆ˢ (realSet : V)) (hHfin : value lebesgueOuterMeasure H ∈ˢ (realSet : V))
    (hKW : K ⊆ˢ prod W H) (hE : E ⊆ˢ (realSet : V)) (hEzero : value lebesgueOuterMeasure E = realZero)
    (hsections : ∀ x, x ∈ˢ (realSet : V) → ¬ x ∈ˢ E →
      value lebesgueOuterMeasure (verticalSection realSet K x) = realZero) :
    value planeOuterMeasure K = realZero := by
  have hm := lebesgueOuter_isOuterMeasure hCC
  have hn := planeOuter_isOuterMeasure hCC
  apply zero_of_all_small_products (hn.value_mem hK.1) hHfin (enn_nonnegative (hm.value_mem hH))
  intro q hq hqp
  obtain ⟨U, hU, hEU, hu⟩ := lebesgue_outer_openUpper hCC hE hq (hEzero.symm ▸ hqp)
  let f := firstProjection (realSet : V) realSet
  let C := inverseImage f (diff realSet U)
  let K₀ := inter K C
  have hT := productTopology_isTopology (real_topology (V := V)) real_topology
  have hKc := hK.closed_of_hausdorff hT real_productTopology_hausdorff
  have hCc : IsClosed (productTopology realTopology (realSet : V) realTopology realSet) (prod realSet realSet) C :=
    (firstProjection_continuous real_topology real_topology).closed_preimage (real_topology.closed_complement hU)
  have hK₀c : IsClosed (productTopology realTopology (realSet : V) realTopology realSet) (prod realSet realSet) K₀ :=
    ⟨Subset.trans (inter_subset_left _ _) hK.1, by
      change diff (prod realSet realSet) (inter K C) ∈ˢ _
      rw [relativeComplement_inter]
      exact hT.binUnion_mem hKc.2 hCc.2⟩
  have hK₀ := hK.closed_subset hK₀c (inter_subset_left _ _)
  have hK₀zero := planeOuter_compact_null_of_null_sections hCC hK₀ hW hWfin
    (Subset.trans (inter_subset_left _ _) (Subset.trans hKW (product_subset (Subset.refl _) hH))) (by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    have hv := ((preimage_mem_iff (firstProjection_function _ _)).mp (mem_inter.mp hp).2).2
    have hxR := (mem_diff.mp hv).1
    have hxE : ¬ value f p ∈ˢ E := fun h => (mem_diff.mp hv).2 (hEU _ h)
    exact (hm.null_subset sep_subset (hsections _ hxR hxE)
      (verticalSection_mono (inter_subset_left _ _))).2)
  have hUR := real_topology.open_subset hU
  have hprod : prod U H ⊆ˢ prod (realSet : V) realSet := product_subset hUR hH
  have hKcover : K ⊆ˢ binUnion K₀ (prod U H) := by
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp (hKW p hp)
    classical
    by_cases hxU : x ∈ˢ U
    · exact mem_binUnion.mpr (Or.inr (kpair_mem_prod.mpr ⟨hxU, hy⟩))
    · apply mem_binUnion.mpr
      apply Or.inl
      refine mem_inter.mpr ⟨hp, (preimage_mem_iff (firstProjection_function _ _)).mpr ⟨hK.1 _ hp, ?_⟩⟩
      rw [firstProjection, value_graph_on _ _ (hK.1 _ hp), pairFirst_kpair]
      exact mem_diff.mpr ⟨hW _ hx, hxU⟩
  have hK₀sub := hK₀.1
  have hunion : binUnion K₀ (prod U H) ⊆ˢ prod (realSet : V) realSet :=
    fun z hz => (mem_binUnion.mp hz).elim (hK₀sub z) (hprod z)
  have hh := Subset.trans (hn.monotone _ _ hK.1 hunion hKcover) (hn.binary_subadd hK₀sub hprod)
  rw [hK₀zero, ennZero_add (hn.value_mem hprod)] at hh
  have hUf := enn_finite_of_subset_real (hm.value_mem hUR) hq hu
  apply Subset.trans hh (Subset.trans (planeOuter_product_le_finite hCC hUR hH hUf hHfin) ?_)
  rw [realMul_comm hq hHfin]
  exact realMul_mono_left_of_nonneg hHfin hUf hq (enn_nonnegative (hm.value_mem hH)) hu

end Jech.Chapter11
