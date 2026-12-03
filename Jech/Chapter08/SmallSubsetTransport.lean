import Jech.Chapter08.SmallSubsetClubs

/-!
# Renaming the ambient set

The generalized club and stationary notions depend on the membership
and inclusion patterns of small subsets, not on the names of the
ambient elements. A bijection $j:A\to B$ sends a point $x$
to its direct image $j[x]$ and a family $S$ to
$\{j[x]:x\in S\}$. It preserves every point's cardinality,
inclusion between points, and unions of increasing chains.
Consequently it transports the entire small-subset space, clubs,
and stationary families between $A$ and $B$.

<details class="proof" markdown="1">
<summary>Transport through one actual bijection</summary>

The inverse graph supplies the inverse point map. The two direct
image composites are the identity on their respective subset
carriers; no family of arbitrary preimage choices is needed.

For closedness of a transported club, pull an increasing chain
back through the inverse image assignment. Its union lies in the
original club, and direct images commute with the union. For
unboundedness, pull back the seed, extend it into the original
club, and send the extension forward. Finally, a stationary
family meets the inverse transport of each target club, and the
image of that meeting point gives the required target meeting.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

private theorem smallTransport_image_mono (G : V → V) {x y : V} (hxy : x ⊆ˢ y) :
    image G x ⊆ˢ image G y := by
  intro z hz
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨a, hxy a ha, rfl⟩

/-- **Source:** Jech, Chapter 8, renaming small-subset carriers by bijections, p.101.
**Statement:** The direct image of a source subset has the same cardinality and lies in the target carrier.
**Proof:** Restrict the original injection to the subset and use the actual image-bijection theorem.
**Formalization:** Both the image and its counting bijection are existing internal set constructions. -/
theorem smallSubset_image_mem (hAC : AxiomOfChoice V) {k A B j x : V}
    (hj : IsBijectionFrom j A B) (hx : x ∈ˢ smallCardinalSubsets hAC A k) :
    image (value j) x ∈ˢ smallCardinalSubsets hAC B k := by
  have hx' := (mem_smallCardinalSubsets hAC).mp hx
  refine (mem_smallCardinalSubsets hAC).mpr ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    exact function_value_mem hj.1 (hx'.1 a ha)
  · rw [cardinality_congr hAC (image_equinumerous_of_injection ⟨hj.1, hj.2.1⟩ hx'.1).symm]
    exact hx'.2

/-- **Source:** Jech, Chapter 8, inverse direct images in ambient transport, p.101.
**Statement:** Taking a source subset forward through a bijection and back through its inverse recovers it.
**Proof:** Expand the two images and use the inverse evaluation identity.
**Formalization:** Equality is proved for the actual subset carriers by Extensionality. -/
theorem subsetImage_inverse_image {j A B x : V} (hj : IsBijectionFrom j A B) (hx : x ⊆ˢ A) :
    image (value (Jech.Chapter01.inverse j)) (image (value j) x) = x := by
  apply ext
  intro a
  constructor
  · intro ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
    rwa [bijection_inverse_value hj (hx c hc)]
  · intro ha
    exact mem_image.mpr ⟨value j a, mem_image.mpr ⟨a, ha, rfl⟩,
      (bijection_inverse_value hj (hx a ha)).symm⟩

/-- **Source:** Jech, Chapter 8, inverse direct images in ambient transport, p.101.
**Statement:** Taking a target subset back through the inverse and then forward recovers it.
**Proof:** Expand both images and use the surjective inverse evaluation identity.
**Formalization:** Requires only the fixed actual bijection and the target subset bound. -/
theorem subsetImage_image_inverse {j A B y : V} (hj : IsBijectionFrom j A B) (hy : y ⊆ˢ B) :
    image (value j) (image (value (Jech.Chapter01.inverse j)) y) = y := by
  apply ext
  intro b
  constructor
  · intro hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    obtain ⟨c, hc, rfl⟩ := mem_image.mp ha
    rwa [bijection_value_inverse hj (hy c hc)]
  · intro hb
    exact mem_image.mpr ⟨value (Jech.Chapter01.inverse j) b, mem_image.mpr ⟨b, hb, rfl⟩,
      (bijection_value_inverse hj (hy b hb)).symm⟩

/-- **Source:** Jech, Chapter 8, ambient transport of small-subset families, p.101.
**Definition:** Transport each member of a family by the direct image under one actual function graph.
**Rationale:** This is the induced map on families of points.
**Formalization:** Two bounded Replacement images provide the point and family constructions. -/
noncomputable def smallSubsetFamilyImage (j S : V) : V := image (fun x => image (value j) x) S

/-- **Source:** Jech, Chapter 8, membership in a transported family, p.101.
**Statement:** Every transported point is the direct image of a specified original family member.
**Proof:** Expand the outer Replacement image.
**Formalization:** Gives the source-point witness explicitly. -/
theorem mem_smallSubsetFamilyImage {j S y : V} :
    y ∈ˢ smallSubsetFamilyImage j S ↔ ∃ x, x ∈ˢ S ∧ y = image (value j) x := mem_image

/-- **Source:** Jech, Chapter 8, bijection of the small-subset spaces, p.101.
**Statement:** Direct image under an ambient bijection gives an actual bijection of the two small-subset spaces.
**Proof:** Smallness is preserved, injectivity follows from the original point-map injection, and inverse images supply every target point.
**Formalization:** The witness is the actual graph on the canonical P_kappa(A) carrier. -/
theorem smallSubsetMap_isBijection (hAC : AxiomOfChoice V) {k A B j : V}
    (hj : IsBijectionFrom j A B) :
    IsBijectionFrom (graph (smallCardinalSubsets hAC A k) (fun x => image (value j) x))
      (smallCardinalSubsets hAC A k) (smallCardinalSubsets hAC B k) := by
  apply graph_isBijectionFrom (fun x hx => smallSubset_image_mem hAC hj hx)
  · intro x y hx hy he
    exact image_injective_on_subsets ⟨hj.1, hj.2.1⟩
      ((mem_smallCardinalSubsets hAC).mp hx).1 ((mem_smallCardinalSubsets hAC).mp hy).1 he
  · intro y hy
    exact ⟨image (value (Jech.Chapter01.inverse j)) y,
      smallSubset_image_mem hAC (inverse_isBijectionFrom hj) hy,
      subsetImage_image_inverse hj ((mem_smallCardinalSubsets hAC).mp hy).1⟩

/-- **Source:** Jech, Chapter 8, inverse family transport, p.101.
**Statement:** A family of source subsets is recovered by transport and inverse transport.
**Proof:** Apply the pointwise inverse-image identity to each family member.
**Formalization:** Proves literal equality of actual family carriers. -/
theorem smallSubsetFamilyImage_inverse {j A B S : V} (hj : IsBijectionFrom j A B)
    (hS : S ⊆ˢ power A) : smallSubsetFamilyImage (Jech.Chapter01.inverse j)
      (smallSubsetFamilyImage j S) = S := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_smallSubsetFamilyImage.mp hx
    obtain ⟨z, hz, rfl⟩ := mem_smallSubsetFamilyImage.mp hy
    rwa [subsetImage_inverse_image hj (mem_power.mp (hS z hz))]
  · intro hx
    exact mem_smallSubsetFamilyImage.mpr ⟨image (value j) x,
      mem_smallSubsetFamilyImage.mpr ⟨x, hx, rfl⟩,
      (subsetImage_inverse_image hj (mem_power.mp (hS x hx))).symm⟩

private theorem smallTransport_image_sequenceSup (G : V → V) {s a : V} (hs : IsFunctionOn s a) :
    image G (sequenceSup s) = sequenceSup (graph a (fun i => image G (value s i))) := by
  apply ext
  intro z
  constructor
  · intro hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨i, hi, hxi⟩ := (mem_sequenceSup hs.1).mp hx
    have hia := hs.2 ▸ hi
    apply (mem_sequenceSup (graph_isFunction a _)).mpr
    refine ⟨i, (dom_graph a _).symm ▸ hia, ?_⟩
    rw [value_graph_on a _ hia]
    exact mem_image.mpr ⟨x, hxi, rfl⟩
  · intro hz
    obtain ⟨i, hi, hzi⟩ := (mem_sequenceSup (graph_isFunction a _)).mp hz
    rw [dom_graph] at hi
    rw [value_graph_on a _ hi] at hzi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hzi
    exact mem_image.mpr ⟨x, (mem_sequenceSup hs.1).mpr ⟨i, hs.2.symm ▸ hi, hx⟩, rfl⟩

/-- **Source:** Jech, Chapter 8, club invariance under ambient bijections, p.101.
**Statement:** Transporting a generalized club through an ambient bijection gives a club.
**Proof:** Pull chains and seeds back through the inverse, apply original closedness or unboundedness, and use preservation of unions and inverse images.
**Formalization:** The image family, inverse chain, and point-space bijection are all actual internal constructions. -/
theorem IsClubOnSmallSubsets.transport {hAC : AxiomOfChoice V} {k A B C j : V}
    (hC : IsClubOnSmallSubsets hAC k A C) (hk : IsRegularCardinal k)
    (hlarge : CardinalLE k A) (hj : IsBijectionFrom j A B) :
    IsClubOnSmallSubsets hAC k B (smallSubsetFamilyImage j C) := by
  have hjInv := inverse_isBijectionFrom hj
  have hlargeB := hlarge.trans (EquinumerousSets.cardinalLE ⟨j, hj⟩)
  have hbound : smallSubsetFamilyImage j C ⊆ˢ smallCardinalSubsets hAC B k := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_smallSubsetFamilyImage.mp hy
    exact smallSubset_image_mem hAC hj (hC.subset x hx)
  refine ⟨⟨hbound, ?_⟩, ?_⟩
  · intro a s ha han hak hs hm
    let t := graph a (fun i => image (value (Jech.Chapter01.inverse j)) (value s i))
    have ht : IsFunctionFrom t a C := by
      apply graph_isFunctionFrom
      intro i hi
      obtain ⟨x, hx, he⟩ := mem_smallSubsetFamilyImage.mp (function_value_mem hs hi)
      rw [he, subsetImage_inverse_image hj ((mem_smallCardinalSubsets hAC).mp (hC.subset x hx)).1]
      exact hx
    have htm : IsInclusionIncreasing t a := by
      intro i hi l hl hil
      rw [show value t i = image (value (Jech.Chapter01.inverse j)) (value s i) from value_graph_on a _ hi,
        show value t l = image (value (Jech.Chapter01.inverse j)) (value s l) from value_graph_on a _ hl]
      exact smallTransport_image_mono _ (hm i hi l hl hil)
    have hpre := hC.chain_union ha han hak ht htm
    have heq : sequenceSup t = image (value (Jech.Chapter01.inverse j)) (sequenceSup s) :=
      (smallTransport_image_sequenceSup _ ⟨hs.1, hs.2.1⟩).symm
    rw [heq] at hpre
    have hsP : IsFunctionFrom s a (smallCardinalSubsets hAC B k) :=
      ⟨hs.1, hs.2.1, Subset.trans hs.2.2 hbound⟩
    have hsup := smallSubsets_sequenceUnion_mem hAC hk hlargeB ha hak hsP
    exact mem_smallSubsetFamilyImage.mpr ⟨_, hpre,
      (subsetImage_image_inverse hj ((mem_smallCardinalSubsets hAC).mp hsup).1).symm⟩
  · intro y hy
    have hpre := smallSubset_image_mem hAC hjInv hy
    obtain ⟨x, hx, hsub⟩ := hC.unbounded _ hpre
    refine ⟨image (value j) x, mem_smallSubsetFamilyImage.mpr ⟨x, hx, rfl⟩, ?_⟩
    have h := smallTransport_image_mono (value j) hsub
    rwa [subsetImage_image_inverse hj ((mem_smallCardinalSubsets hAC).mp hy).1] at h

/-- **Source:** Jech, Chapter 8, stationary invariance under ambient bijections, p.101.
**Statement:** Transporting a stationary family through an ambient bijection preserves stationarity.
**Proof:** Meet the original stationary family with the inverse image of each target club and transport the meeting point.
**Formalization:** Uses actual family witnesses and the proved club transport, with no assumed invariance principle. -/
theorem IsStationaryOnSmallSubsets.transport {hAC : AxiomOfChoice V} {k A B S j : V}
    (hS : IsStationaryOnSmallSubsets hAC k A S) (hk : IsRegularCardinal k)
    (hlarge : CardinalLE k A) (hj : IsBijectionFrom j A B) :
    IsStationaryOnSmallSubsets hAC k B (smallSubsetFamilyImage j S) := by
  have hlargeB := hlarge.trans (EquinumerousSets.cardinalLE ⟨j, hj⟩)
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_smallSubsetFamilyImage.mp hy
    exact smallSubset_image_mem hAC hj (hS.subset x hx)
  · intro D hD
    have hDin := hD.transport hk hlargeB (inverse_isBijectionFrom hj)
    obtain ⟨x, hxS, hxD⟩ := hS.meets _ hDin
    obtain ⟨y, hy, he⟩ := mem_smallSubsetFamilyImage.mp hxD
    have heq : image (value j) x = y := by
      rw [he, subsetImage_image_inverse hj ((mem_smallCardinalSubsets hAC).mp (hD.subset y hy)).1]
    exact ⟨image (value j) x, mem_smallSubsetFamilyImage.mpr ⟨x, hxS, rfl⟩, heq.symm ▸ hy⟩

/-- **Source:** Jech, Chapter 8, exact club invariance under renaming, p.101.
**Statement:** A bounded point family is club if and only if its transport through an ambient bijection is club.
**Proof:** Transport in both directions and use the proved inverse family identity.
**Formalization:** The source point-carrier bound is explicit in the converse. -/
theorem smallSubsetClub_transport_iff (hAC : AxiomOfChoice V) {k A B C j : V}
    (hk : IsRegularCardinal k) (hlarge : CardinalLE k A) (hj : IsBijectionFrom j A B)
    (hC : C ⊆ˢ smallCardinalSubsets hAC A k) :
    IsClubOnSmallSubsets hAC k A C ↔ IsClubOnSmallSubsets hAC k B (smallSubsetFamilyImage j C) := by
  constructor
  · exact fun h => h.transport hk hlarge hj
  · intro h
    have hb := h.transport hk (hlarge.trans (EquinumerousSets.cardinalLE ⟨j, hj⟩))
      (inverse_isBijectionFrom hj)
    rwa [smallSubsetFamilyImage_inverse hj
      (fun x hx => mem_power.mpr ((mem_smallCardinalSubsets hAC).mp (hC x hx)).1)] at hb

/-- **Source:** Jech, Chapter 8, exact stationary invariance under renaming, p.101.
**Statement:** A bounded point family is stationary if and only if its transport is stationary.
**Proof:** Apply stationary transport and its inverse, then recover the original family literally.
**Formalization:** Both directions use the same actual ambient bijection and internal family map. -/
theorem smallSubsetStationary_transport_iff (hAC : AxiomOfChoice V) {k A B S j : V}
    (hk : IsRegularCardinal k) (hlarge : CardinalLE k A) (hj : IsBijectionFrom j A B)
    (hS : S ⊆ˢ smallCardinalSubsets hAC A k) :
    IsStationaryOnSmallSubsets hAC k A S ↔
      IsStationaryOnSmallSubsets hAC k B (smallSubsetFamilyImage j S) := by
  constructor
  · exact fun h => h.transport hk hlarge hj
  · intro h
    have hb := h.transport hk (hlarge.trans (EquinumerousSets.cardinalLE ⟨j, hj⟩))
      (inverse_isBijectionFrom hj)
    rwa [smallSubsetFamilyImage_inverse hj
      (fun x hx => mem_power.mpr ((mem_smallCardinalSubsets hAC).mp (hS x hx)).1)] at hb

/-- **Source:** Jech, Chapter 8, finite supports under renaming in Theorem 8.28, p.103.
**Statement:** An ambient bijection takes a finite source support to a finite target support.
**Proof:** Its values lie in the target and finite images are finite.
**Formalization:** Uses the existing graph-based finite-subset predicate. -/
theorem finiteSubset_image_mem {j A B e : V} (hj : IsBijectionFrom j A B)
    (he : e ∈ˢ finiteSubsets A) : image (value j) e ∈ˢ finiteSubsets B := by
  have he' := mem_finiteSubsets.mp he
  refine mem_finiteSubsets.mpr ⟨?_, finiteSet_image he'.2 _⟩
  intro b hb
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
  exact function_value_mem hj.1 (he'.1 a ha)

/-- **Source:** Jech, Chapter 8, transport of a single operation in Theorem 8.28, p.103.
**Definition:** Transport an operation by pulling its finite argument back, evaluating, and sending the output forward.
**Rationale:** The cardinal-carrier reduction in Kueker's proof must return an operation on the original set.
**Formalization:** This conjugate is an actual graph on finiteSubsets B. -/
noncomputable def transportFiniteOperation (j B F : V) : V :=
  graph (finiteSubsets B)
    (fun e => value j (value F (image (value (Jech.Chapter01.inverse j)) e)))

/-- **Source:** Jech, Chapter 8, well-defined operation transport, p.103.
**Statement:** Transport of an actual operation is an actual operation on the target carrier.
**Proof:** The inverse image of a finite target support is a finite source support, and the two function values lie in their declared codomains.
**Formalization:** Verifies exact domain and output-carrier bounds of the conjugate graph. -/
theorem transportFiniteOperation_isFunctionFrom {j A B F : V} (hj : IsBijectionFrom j A B)
    (hF : IsFunctionFrom F (finiteSubsets A) A) :
    IsFunctionFrom (transportFiniteOperation j B F) (finiteSubsets B) B :=
  graph_isFunctionFrom (fun _e he => function_value_mem hj.1
    (function_value_mem hF (finiteSubset_image_mem (inverse_isBijectionFrom hj) he)))

/-- **Source:** Jech, Chapter 8, closure under a transported operation, p.103.
**Statement:** Pulling a target set closed under the transported operation back through the ambient bijection gives a set closed under the original operation.
**Proof:** Send each finite source support forward, evaluate the conjugate, and use inverse-image recovery to recover the original output.
**Formalization:** Supplies the direction needed to return the single-operation basis from the cardinal carrier to the original ambient set. -/
theorem transportFiniteOperation_closed_preimage {j A B F y : V}
    (hj : IsBijectionFrom j A B) (hF : IsFunctionFrom F (finiteSubsets A) A)
    (hy : y ⊆ˢ B)
    (hclosed : ∀ d, d ∈ˢ finiteSubsets y → value (transportFiniteOperation j B F) d ∈ˢ y) :
    ∀ e, e ∈ˢ finiteSubsets (image (value (Jech.Chapter01.inverse j)) y) →
      value F e ∈ˢ image (value (Jech.Chapter01.inverse j)) y := by
  intro e he
  have he' := mem_finiteSubsets.mp he
  have hinv : image (value (Jech.Chapter01.inverse j)) y ⊆ˢ A := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    exact function_value_mem (inverse_isBijectionFrom hj).1 (hy b hb)
  have heA := mem_finiteSubsets.mpr ⟨Subset.trans he'.1 hinv, he'.2⟩
  have hed : image (value j) e ∈ˢ finiteSubsets y := by
    refine mem_finiteSubsets.mpr ⟨?_, finiteSet_image he'.2 _⟩
    have h := smallTransport_image_mono (value j) he'.1
    rwa [subsetImage_image_inverse hj hy] at h
  have hedB := mem_finiteSubsets.mpr ⟨Subset.trans (mem_finiteSubsets.mp hed).1 hy,
    (mem_finiteSubsets.mp hed).2⟩
  have hval := hclosed _ hed
  rw [show value (transportFiniteOperation j B F) (image (value j) e) =
    value j (value F (image (value (Jech.Chapter01.inverse j)) (image (value j) e))) from
      value_graph_on (finiteSubsets B) _ hedB,
    subsetImage_inverse_image hj (mem_finiteSubsets.mp heA).1] at hval
  exact mem_image.mpr ⟨value j (value F e), hval,
    (bijection_inverse_value hj (function_value_mem hF heA)).symm⟩

end Jech.Chapter08
