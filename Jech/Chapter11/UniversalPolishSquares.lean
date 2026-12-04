import Jech.Chapter11.UniversalPolishParameters

/-!
# Universal sets on every uncountable Polish square

Every uncountable Polish space contains a closed Cantor copy. Inside
Cantor space the sequences with infinitely many ones form a subspace
homeomorphic to Baire space. Transport the Baire-parameter universal
set along this homeomorphism, extend it to all Cantor parameters at the
same Borel rank, and repeat with the Cantor copy inside the original
space. At each step the point coordinate remains the original space.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

private theorem product_rightTrace {A B X C : V} (hA : A ⊆ˢ X) :
    prod A (inter C B) = inter (prod X C) (prod A B) := by
  apply ext
  intro p
  constructor
  · intro hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    obtain ⟨hyC, hyB⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨kpair_mem_prod.mpr ⟨hA x hx, hyC⟩, kpair_mem_prod.mpr ⟨hx, hyB⟩⟩
  · intro hp
    obtain ⟨hpC, hpB⟩ := mem_inter.mp hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hpB
    exact kpair_mem_prod.mpr ⟨hx, mem_inter.mpr ⟨(kpair_mem_prod.mp hpC).2, hy⟩⟩

/-- **Source:** Jech, arbitrary Polish-space extension of Lemma 11.2, pp. 140–141.
**Statement:** Taking a subspace in the second factor gives exactly the subspace topology on the corresponding product subset.
**Proof:** Tracing a rectangle traces only its second factor. Take the union of all ambient rectangles whose traces lie inside the desired open set.
**Formalization:** The statement is equality of topologies on the same product carrier, with no Borel-rank change. -/
theorem productTopology_subspace_right {T X S Y C : V} (hT : IsTopologyOn T X) (hS : IsTopologyOn S Y)
    : productTopology T X (subspaceTopology S C) C =
      subspaceTopology (productTopology T X S Y) (prod X C) := by
  apply ext
  intro U
  constructor
  · intro hU
    let P := productTopology T X S Y
    let F := sep P (fun W => inter (prod X C) W ⊆ˢ U)
    have hP : IsTopologyOn P (prod X Y) := productTopology_isTopology hT hS
    refine mem_subspaceTopology.mpr ⟨sUnion F, hP.union_mem F sep_subset, ?_⟩
    apply Subset.antisymm
    · intro p hp
      have hpC := (mem_productTopology.mp hU).1 p hp
      obtain ⟨A, B, hA, hB, hpAB, hAB⟩ := (mem_productTopology.mp hU).2 p hp
      obtain ⟨B₀, hB₀, rfl⟩ := mem_subspaceTopology.mp hB
      have htrace := product_rightTrace (C := C) (B := B₀) (hT.open_subset hA)
      rw [htrace] at hpAB hAB
      exact mem_inter.mpr ⟨hpC, mem_sUnion.mpr ⟨prod A B₀,
        mem_sep.mpr ⟨product_rectangle_open hT hS hA hB₀, hAB⟩, (mem_inter.mp hpAB).2⟩⟩
    · intro p hp
      obtain ⟨hpC, hpF⟩ := mem_inter.mp hp
      obtain ⟨W, hWF, hpW⟩ := mem_sUnion.mp hpF
      exact (mem_sep.mp hWF).2 p (mem_inter.mpr ⟨hpC, hpW⟩)
  · intro hU
    obtain ⟨W, hW, rfl⟩ := mem_subspaceTopology.mp hU
    refine mem_productTopology.mpr ⟨inter_subset_left _ _, ?_⟩
    intro p hp
    obtain ⟨hpC, hpW⟩ := mem_inter.mp hp
    obtain ⟨A, B, hA, hB, hpAB, hAB⟩ := (mem_productTopology.mp hW).2 p hpW
    have htrace := product_rightTrace (C := C) (B := B) (hT.open_subset hA)
    refine ⟨A, inter C B, hA, mem_subspaceTopology.mpr ⟨B, hB, rfl⟩, ?_, ?_⟩
    · rw [htrace]
      exact mem_inter.mpr ⟨hpC, hpAB⟩
    · rw [htrace]
      intro z hz
      exact mem_inter.mpr ⟨(mem_inter.mp hz).1, hAB z (mem_inter.mp hz).2⟩

private theorem universalParameters_homeomorphism {T X S Y R Z a U f : V}
    (hT : IsTopologyOn T X) (hR : IsTopologyOn R Z) (ha : IsOrdinal a)
    (hf : IsHomeomorphismFrom f Y S Z R) (hU : IsUniversalBorelSigmaWith T X S Y a U) :
    ∃ W, IsUniversalBorelSigmaWith T X R Z a W := by
  let F := coordinateProductMap X Z (identityOrderMap X) (Jech.Chapter01.inverse f)
  have hF := coordinateProductMap_continuous hT hR (continuous_identityMap hT) hf.2.2
  refine ⟨inverseImage F U, continuous_borelSigma_preimage hF ha hU.1, ?_⟩
  intro A hA
  obtain ⟨y, hy, hAy⟩ := hU.2 A hA
  let z := value f y
  have hz : z ∈ˢ Z := function_value_mem hf.1.1 hy
  have hpair {x : V} (hx : x ∈ˢ X) : value F (kpair x z) = kpair x y := by
    rw [value_coordinateProductMap hx hz, value_identityOrderMap hx, bijection_inverse_value hf.1 hy]
  refine ⟨z, hz, ?_⟩
  apply ext
  intro x
  rw [hAy, mem_horizontalSection, mem_horizontalSection]
  constructor
  · rintro ⟨hx, hxy⟩
    exact ⟨hx, (preimage_mem_iff hF.1).mpr ⟨kpair_mem_prod.mpr ⟨hx, hz⟩, hpair hx ▸ hxy⟩⟩
  · rintro ⟨hx, hxy⟩
    exact ⟨hx, hpair hx ▸ ((preimage_mem_iff hF.1).mp hxy).2⟩

private theorem universalParameters_subspace (hCC : CountableChoice V) {T X S Y C a U : V}
    (hT : IsTopologyOn T X) (hS : IsTopologyOn S Y) (hC : C ⊆ˢ Y) (ha : IsOrdinal a)
    (hU : IsUniversalBorelSigmaWith T X (subspaceTopology S C) C a U) :
    ∃ W, IsUniversalBorelSigmaWith T X S Y a W := by
  have hspec := hU.1
  rw [productTopology_subspace_right hT hS] at hspec
  obtain ⟨W, hW, heW⟩ := (borelSigma_subspace_iff hCC (product_subset (Subset.refl X) hC) ha).mp hspec
  refine ⟨W, hW, ?_⟩
  intro A hA
  obtain ⟨y, hy, hyA⟩ := hU.2 A hA
  refine ⟨y, hC _ hy, ?_⟩
  apply ext
  intro x
  rw [hyA, mem_horizontalSection, mem_horizontalSection, heW]
  constructor
  · rintro ⟨hx, hxy⟩
    exact ⟨hx, (mem_inter.mp hxy).2⟩
  · rintro ⟨hx, hxy⟩
    exact ⟨hx, mem_inter.mpr ⟨kpair_mem_prod.mpr ⟨hx, hy⟩, hxy⟩⟩

/-- **Source:** Jech, arbitrary uncountable Polish-space extension of Lemma 11.2, pp. 140–141.
**Statement:** Every uncountable Polish space has a universal Sigma subset of its own square at each positive countable rank.
**Proof:** Start with Baire parameters. Transfer them through the unary homeomorphism into a Cantor subspace and extend there.
Transfer the resulting Cantor parameters to the closed Cantor copy inside the Polish space and extend once more.
**Formalization:** The final set and all section parameters belong to the actual square and carrier of the given space.
**Axiom note:** CountableChoice is explicit in the rank induction and rank-preserving subspace extension. -/
theorem polish_universalBorelSigma_square (hCC : CountableChoice V) {T X a : V}
    (hP : IsPolishSpace T X) (hunc : UncountableSet X)
    (hsmall : a ∈ˢ cardinalSuccessor (omega : V)) (han : a ≠ empty) :
    ∃ U, IsUniversalBorelSigma T X a U := by
  have ha := (cardinalSuccessor_isCardinal (omega : V)).ordinal.mem hsmall
  obtain ⟨U, hU⟩ := polish_universalBorelSigma_baire hCC hP hsmall han
  have hsub : (cantorInfinitelyManyOnes : V) ⊆ˢ cantorSpace := sep_subset
  obtain ⟨U₁, hU₁⟩ := universalParameters_homeomorphism hP.1
    (subspaceTopology_isTopology cantor_isTopology hsub) ha baireUnary_homeomorphism hU
  obtain ⟨U₂, hU₂⟩ := universalParameters_subspace hCC hP.1 cantor_isTopology hsub ha hU₁
  obtain ⟨C, f, hC, hf⟩ := polish_uncountable_cantor_copy hP hunc
  obtain ⟨U₃, hU₃⟩ := universalParameters_homeomorphism hP.1
    (subspaceTopology_isTopology hP.1 hC.1) ha hf hU₂
  exact universalParameters_subspace hCC hP.1 hP.1 hC.1 ha hU₃

end Jech.Chapter11
