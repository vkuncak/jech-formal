import Jech.Chapter04.MetricConstructions

/-!
# Compact continuous embeddings

## Why a continuous injection from Cantor space is enough

The binary branching constructions produce continuous injections from
Cantor space. To identify a **closed Cantor copy**, we also need the
image to be closed and the inverse map on that image to be continuous.
Compactness supplies both conclusions when the ambient target is
Hausdorff, in particular when it is metric.

A closed subset of a compact space is compact. Continuous maps preserve
compactness, and compact subsets of Hausdorff spaces are closed.
Consequently a continuous bijection from a compact space to a Hausdorff
space takes closed sets to closed sets. That is exactly the inverse
continuity condition. Applied to a continuous injection and its actual
range, the result gives a homeomorphism onto a closed subspace.

<details class="proof" markdown="1">
<summary>Proof of the compact embedding principle</summary>

For compactness of a closed subset, add its open complement to any
open cover. The enlarged cover covers the original compact set.
Take a finite subcover and discard the added complement; the remaining
finite family still covers the closed subset.

Now let $f$ be a continuous bijection with compact source. For an open
source set $U$, its closed complement is compact. Its image is compact
and hence closed in the Hausdorff target. Bijection makes the complement
of that image exactly the inverse map's preimage of $U$, so that
preimage is open. Thus the inverse is continuous.

For a continuous injection, restrict the target to the graph's range
and give it the subspace topology. The same graph is now a continuous
bijection, and the subspace is Hausdorff. Its range is independently
closed in the ambient space because it is the continuous image of the
compact source.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, compact Cantor copies in Exercise 4.19,
p.45. **Statement:** A closed subset of a compact subset is compact in the ambient topology.
**Proof:** Add the closed subset's open complement to a cover, take a finite
subcover of the compact set, and discard that complement.
**Formalization:** All cover families and the finite subfamily are actual internal sets. -/
theorem IsCompactSet.closed_subset {T X K A : V}
    (hK : IsCompactSet T X K) (hA : IsClosed T X A) (hAK : A ⊆ˢ K) :
    IsCompactSet T X A := by
  classical
  refine ⟨hA.1, ?_⟩
  intro C hC hcover
  let E := binUnion C (sing (diff X A))
  have hE : E ⊆ˢ T := by
    intro U hU
    rcases mem_binUnion.mp hU with h | h
    · exact hC U h
    · exact (mem_sing.mp h).symm ▸ hA.2
  have hKE : K ⊆ˢ sUnion E := by
    intro x hx
    by_cases hxA : x ∈ˢ A
    · obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp (hcover x hxA)
      exact mem_sUnion.mpr ⟨U, mem_binUnion.mpr (Or.inl hU), hxU⟩
    · exact mem_sUnion.mpr ⟨diff X A, mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)),
        mem_diff.mpr ⟨hK.1 x hx, hxA⟩⟩
  obtain ⟨D, hDfin, hDE, hKD⟩ := hK.2 E hE hKE
  refine ⟨sep D (fun U => U ∈ˢ C), finiteSet_subset hDfin sep_subset,
    (fun _ h => (mem_sep.mp h).2), ?_⟩
  intro x hx
  obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp (hKD x (hAK x hx))
  have hUC : U ∈ˢ C := by
    rcases mem_binUnion.mp (hDE U hU) with h | h
    · exact h
    · have he := mem_sing.mp h
      exact ((mem_diff.mp (he ▸ hxU)).2 hx).elim
  exact mem_sUnion.mpr ⟨U, mem_sep.mpr ⟨hU, hUC⟩, hxU⟩

/-- **Source:** Jech, Chapter 4, images under a bijection in Cantor-copy arguments,
pp.44–45. **Statement:** The image of a source subset under a bijection equals
its preimage under the inverse graph.
**Proof:** The two inverse-value identities translate membership in both directions.
**Formalization:** Uses Replacement images and the actual set-coded inverse function. -/
theorem bijection_image_eq_inverse_preimage {f X Y A : V}
    (hf : IsBijectionFrom f X Y) (hA : A ⊆ˢ X) :
    image (value f) A = inverseImage (Jech.Chapter01.inverse f) A := by
  have hinv := inverse_isBijectionFrom hf
  apply ext
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    apply (preimage_mem_iff hinv.1).mpr
    exact ⟨function_value_mem hf.1 (hA x hx), (bijection_inverse_value hf (hA x hx)).symm ▸ hx⟩
  · intro hy
    obtain ⟨hyY, hxA⟩ := (preimage_mem_iff hinv.1).mp hy
    exact mem_image.mpr ⟨value (Jech.Chapter01.inverse f) y, hxA,
      (bijection_value_inverse hf hyY).symm⟩

/-- **Source:** Jech, Chapter 4, compact-to-Hausdorff homeomorphisms,
used in Exercise 4.19, p.45. **Statement:** A continuous bijection from a
compact space to a Hausdorff space is a homeomorphism.
**Proof:** Closed source sets are compact and their images are closed;
relative complements prove inverse continuity.
**Formalization:** The reverse map is the exact internal inverse graph. -/
theorem compact_continuous_bijection_homeomorphism {f X TX Y TY : V}
    (hTX : IsTopologyOn TX X) (hTY : IsTopologyOn TY Y)
    (hcompact : IsCompactSet TX X X) (hhaus : IsHausdorffSpace TY Y)
    (hbij : IsBijectionFrom f X Y) (hcont : IsContinuousFrom f X TX Y TY) :
    IsHomeomorphismFrom f X TX Y TY := by
  have hinv := inverse_isBijectionFrom hbij
  refine ⟨hbij, hcont, hinv.1, ?_⟩
  intro U hU
  have hclosed := hTX.closed_complement hU
  have hc := hcompact.closed_subset hclosed (relativeComplement_subset X U)
  have hi := (hc.continuous_image hcont).closed_of_hausdorff hTY hhaus
  have hopen := hi.2
  rw [bijection_image_eq_inverse_preimage hbij (relativeComplement_subset X U),
    preimage_relativeComplement hinv.1 U,
    relativeComplement_involution (preimage_subset hinv.1 U)] at hopen
  exact hopen

/-- **Source:** Jech, Chapter 4, Hausdorff subspaces in closed Cantor copies,
pp.44–45. **Statement:** Every subspace of a Hausdorff space is Hausdorff.
**Proof:** Intersect the two disjoint ambient neighborhoods with the subspace carrier.
**Formalization:** The subspace topology is the actual trace family. -/
theorem subspace_hausdorff {T X A : V} (hhaus : IsHausdorffSpace T X) (hA : A ⊆ˢ X) :
    IsHausdorffSpace (subspaceTopology T A) A := by
  intro x hx y hy hne
  obtain ⟨U, W, hU, hW, hxU, hyW, hdis⟩ := hhaus x (hA x hx) y (hA y hy) hne
  refine ⟨inter A U, inter A W, mem_subspaceTopology.mpr ⟨U, hU, rfl⟩,
    mem_subspaceTopology.mpr ⟨W, hW, rfl⟩, mem_inter.mpr ⟨hx, hxU⟩,
    mem_inter.mpr ⟨hy, hyW⟩, ?_⟩
  apply ext
  intro z
  constructor
  · intro hz
    obtain ⟨hzU, hzW⟩ := mem_inter.mp hz
    exact hdis ▸ mem_inter.mpr ⟨(mem_inter.mp hzU).2, (mem_inter.mp hzW).2⟩
  · intro hz
    exact (not_mem_empty z hz).elim

/-- **Source:** Jech, Chapter 4, restricting a continuous map to its image,
pp.44–45. **Statement:** A continuous map remains continuous when its target
is restricted to its range with the subspace topology.
**Proof:** An open trace has the same preimage as its ambient open set.
**Formalization:** The original graph and domain are retained. -/
theorem IsContinuousFrom.toRange {f X TX Y TY : V}
    (hf : IsContinuousFrom f X TX Y TY) :
    IsContinuousFrom f X TX (ran f) (subspaceTopology TY (ran f)) := by
  have hfr : IsFunctionFrom f X (ran f) := ⟨hf.1.1, hf.1.2.1, Subset.refl _⟩
  refine ⟨hfr, ?_⟩
  intro U hU
  obtain ⟨W, hW, rfl⟩ := mem_subspaceTopology.mp hU
  have he : inverseImage f (inter (ran f) W) = inverseImage f W := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨hxX, hv⟩ := (preimage_mem_iff hf.1).mp hx
      exact (preimage_mem_iff hf.1).mpr ⟨hxX, (mem_inter.mp hv).2⟩
    · intro hx
      obtain ⟨hxX, hv⟩ := (preimage_mem_iff hf.1).mp hx
      exact (preimage_mem_iff hf.1).mpr ⟨hxX, mem_inter.mpr
        ⟨value_mem_ran hf.1.1 (hf.1.2.1.symm ▸ hxX), hv⟩⟩
  exact he.symm ▸ hf.2 W hW

/-- **Source:** Jech, Chapter 4, compact image carrier, pp.44–45.
**Statement:** The image of a function's evaluation assignment on its domain carrier is its range.
**Proof:** Each value gives its evaluation pair, and each range pair determines its value.
**Formalization:** Connects the Replacement-image and relation-range constructions exactly. -/
theorem image_values_eq_range {f X Y : V} (hf : IsFunctionFrom f X Y) :
    image (value f) X = ran f := by
  apply ext
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact value_mem_ran hf.1 (hf.2.1.symm ▸ hx)
  · intro hy
    obtain ⟨x, hxy⟩ := mem_ran.mp hy
    exact mem_image.mpr ⟨x, hf.2.1 ▸ mem_dom.mpr ⟨y, hxy⟩,
      (value_eq_of_pair hf.1 hxy).symm⟩

/-- **Source:** Jech, Chapter 4, compact Cantor embeddings, Exercise 4.19,
p.45. **Statement:** A continuous injection from a compact space into a Hausdorff
space has closed range and is a homeomorphism onto that range.
**Proof:** Compactness gives ambient closedness; apply the compact-bijection
principle to the range with its inherited Hausdorff subspace topology.
**Formalization:** Both conclusions use the actual graph range, not a chosen abstract image. -/
theorem compact_continuous_injection_embedding {f X TX Y TY : V}
    (hTX : IsTopologyOn TX X) (hTY : IsTopologyOn TY Y)
    (hcompact : IsCompactSet TX X X) (hhaus : IsHausdorffSpace TY Y)
    (hinj : IsInjectionFrom f X Y) (hcont : IsContinuousFrom f X TX Y TY) :
    IsClosed TY Y (ran f) ∧ IsHomeomorphismFrom f X TX (ran f) (subspaceTopology TY (ran f)) := by
  have hc := hcompact.continuous_image hcont
  rw [image_values_eq_range hinj.1] at hc
  refine ⟨hc.closed_of_hausdorff hTY hhaus, ?_⟩
  exact compact_continuous_bijection_homeomorphism hTX
    (subspaceTopology_isTopology hTY hinj.1.2.2) hcompact
    (subspace_hausdorff hhaus hinj.1.2.2) hinj.toRange hcont.toRange

/-- **Source:** Jech, Chapter 4, closed Cantor copies in metric spaces,
Exercise 4.19, p.45. **Statement:** A continuous injection from a compact
space into a metric space is a homeomorphism onto a closed subspace.
**Proof:** Metric spaces are Hausdorff, so apply the preceding theorem.
**Formalization:** The topology is exactly the one induced by the supplied internal metric. -/
theorem compact_continuous_injection_metric {f X TX Y d : V}
    (hTX : IsTopologyOn TX X) (hcompact : IsCompactSet TX X X) (hd : IsMetricOn d Y)
    (hinj : IsInjectionFrom f X Y) (hcont : IsContinuousFrom f X TX Y (metricTopology d Y)) :
    IsClosed (metricTopology d Y) Y (ran f) ∧
      IsHomeomorphismFrom f X TX (ran f) (subspaceTopology (metricTopology d Y) (ran f)) :=
  compact_continuous_injection_embedding hTX (metricTopology_isTopology hd)
    hcompact (metricTopology_hausdorff hd) hinj hcont

end Jech.Chapter04
