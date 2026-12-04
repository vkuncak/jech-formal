import Jech.Chapter11.KuratowskiUlam
import Jech.Chapter10.VitaliCoverBounds

/-!
# The Vitali set and the Baire property

## Exercise 11.7

**Statement.** Show that a Vitali representative set as in Exercise 10.1
has no Baire property.

<details class="proof" markdown="1">
<summary>Solution: compare two overlapping open approximations</summary>

Translation sends each open real interval to the interval with translated
endpoints. Consequently translation preserves openness and transports
nowhere dense sets and their countable unions.

The bounded rational translates of a Vitali representative set cover
the unit interval. If the representative set were meager, a nonempty
open subset of that interval would be meager. If it had the Baire
property, it would therefore differ from a nonempty open set $U$ by
a meager set. A sufficiently small positive rational shift $q$ makes
$U$ and $U+q$ overlap in a nonempty open set. The representative set
and its translate by $q$ are disjoint, so the overlap would be covered
by the two meager differences. This contradicts the Baire category theorem.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07 Jech.Chapter10

universe u
variable {V : Type u} [SetTheory V]

private theorem real_interval_open {a b : V} (ha : a ∈ˢ (realSet : V)) (hb : b ∈ˢ (realSet : V)) :
    orderInterval RealLT realSet a b ∈ˢ (realTopology : V) :=
  (intervals_basis_orderTopology real_dense real_noEndpoints).1 _
    (mem_intervalBasis.mpr ⟨a, ha, b, hb, rfl⟩)

/-- **Source:** Jech, translation in the hint to Exercise 11.7, p. 152.
**Statement:** Translating an open interval adds the shift to both endpoints.
**Proof:** Addition preserves strict comparisons, and inverse translation recovers each point of the shifted interval.
**Formalization:** The assertion is equality of the actual internal intervals. -/
theorem realTranslate_orderInterval {a b t : V} (ha : a ∈ˢ (realSet : V))
    (hb : b ∈ˢ realSet) (ht : t ∈ˢ realSet) :
    realTranslate t (orderInterval RealLT realSet a b) =
      orderInterval RealLT realSet (realAdd a t) (realAdd b t) := by
  apply ext
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hxR, hax, hxb⟩ := mem_orderInterval.mp hx
    exact mem_orderInterval.mpr ⟨realAdd_mem_realSet hxR ht,
      realAdd_lt_add_right ha hxR ht hax, realAdd_lt_add_right hxR hb ht hxb⟩
  · intro hy
    obtain ⟨hyR, hax, hxb⟩ := mem_orderInterval.mp hy
    have hz := realSub_mem_realSet hyR ht
    apply (mem_realTranslate ht sep_subset hyR).mpr
    apply mem_orderInterval.mpr
    refine ⟨hz, (realAdd_lt_iff ha hz ht).mp ?_, (realAdd_lt_iff hz hb ht).mp ?_⟩
    · rwa [realSub_add_cancel hyR ht]
    · rwa [realSub_add_cancel hyR ht]

/-- **Source:** Jech, translation invariance in the hint to Exercise 11.7, p. 152.
**Statement:** Translation of an open set of real cuts is open.
**Proof:** An open interval about the original point translates to an open interval about its image.
**Formalization:** The local openness criterion is applied to the actual replacement image. -/
theorem realTranslate_open {U t : V} (hU : U ∈ˢ (realTopology : V)) (ht : t ∈ˢ realSet) :
    realTranslate t U ∈ˢ realTopology := by
  apply real_topology.open_of_local
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  obtain ⟨I, hI, hxI, hIU⟩ := (intervals_basis_orderTopology real_dense real_noEndpoints).2.2 U hU x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_intervalBasis.mp hI
  refine ⟨realTranslate t (orderInterval RealLT realSet a b), ?_, mem_image.mpr ⟨x, hxI, rfl⟩, ?_⟩
  · rw [realTranslate_orderInterval ha hb ht]
    exact real_interval_open (realAdd_mem_realSet ha ht) (realAdd_mem_realSet hb ht)
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨u, hIU u hu, rfl⟩

private theorem closure_translate_subset {A t : V} (hA : A ⊆ˢ (realSet : V)) (ht : t ∈ˢ realSet) :
    topologicalClosure realTopology realSet (realTranslate t A) ⊆ˢ
      realTranslate t (topologicalClosure realTopology realSet A) := by
  intro x hx
  obtain ⟨hxR, hxcl⟩ := (mem_topologicalClosure real_topology).mp hx
  apply (mem_realTranslate ht (topologicalClosure_subset _ _ _) hxR).mpr
  apply (mem_topologicalClosure real_topology).mpr
  refine ⟨realSub_mem_realSet hxR ht, ?_⟩
  intro U hU hxu
  have hxT : x ∈ˢ realTranslate t U := (mem_realTranslate ht (real_topology.open_subset hU) hxR).mpr hxu
  obtain ⟨y, hyU, hyA⟩ := hxcl _ (realTranslate_open hU ht) hxT
  have hyR := realTranslate_subset ht (real_topology.open_subset hU) y hyU
  exact ⟨realSub y t, (mem_realTranslate ht (real_topology.open_subset hU) hyR).mp hyU,
    (mem_realTranslate ht hA hyR).mp hyA⟩

/-- **Source:** Jech, translation invariance in the hint to Exercise 11.7, p. 152.
**Statement:** Real translation preserves nowhere density.
**Proof:** A nonempty open subset of the translated closure would have an inverse translate contained in the original closure.
**Formalization:** The inverse translate is open and the closure comparison uses actual cut topology. -/
theorem realTranslate_nowhereDense {A t : V} (hA : IsNowhereDense realTopology realSet A) (ht : t ∈ˢ realSet) :
    IsNowhereDense realTopology realSet (realTranslate t A) := by
  refine ⟨realTranslate_subset ht hA.1, ?_⟩
  apply eq_empty
  intro x hx
  obtain ⟨U, hU, hxU, hclU⟩ := mem_topologicalInterior.mp hx
  let W := realTranslate (realNeg t) U
  have hW := realTranslate_open hU (realNeg_mem_realSet ht)
  have hWcl : W ⊆ˢ topologicalClosure realTopology realSet A := by
    intro y hy
    obtain ⟨z, hzU, rfl⟩ := mem_image.mp hy
    have hzR := real_topology.open_subset hU z hzU
    exact (mem_realTranslate ht (topologicalClosure_subset _ _ _) hzR).mp (closure_translate_subset hA.1 ht z (hclU z hzU))
  have hxW : realSub x t ∈ˢ W := mem_image.mpr ⟨x, hxU, rfl⟩
  have hxI := open_subset_interior hW hWcl _ hxW
  exact not_mem_empty _ (hA.2 ▸ hxI)

/-- **Source:** Jech, translation invariance in the hint to Exercise 11.7, p. 152.
**Statement:** A real translate of a first-category set is first category.
**Proof:** Translate each nowhere dense term of the countable decomposition.
**Formalization:** The translated terms form an actual omega-domain graph with exact union the translated set. -/
theorem realTranslate_firstCategory {A t : V} (hA : IsFirstCategory realTopology realSet A) (ht : t ∈ˢ realSet) :
    IsFirstCategory realTopology realSet (realTranslate t A) := by
  obtain ⟨F, hF, hnd, he⟩ := hA
  let G := graph (omega : V) (fun n => realTranslate t (value F n))
  have hG : IsFunctionFrom G omega (power realSet) := by
    apply graph_isFunctionFrom
    intro n hn
    exact mem_power.mpr (realTranslate_subset ht (mem_power.mp (function_value_mem hF hn)))
  refine ⟨G, hG, ?_, ?_⟩
  · intro n hn
    rw [value_graph_on _ _ hn]
    exact realTranslate_nowhereDense (hnd n hn) ht
  · apply ext
    intro y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨A', hAr, hxA⟩ := mem_sUnion.mp (he ▸ hx)
      obtain ⟨n, hnA⟩ := mem_ran.mp hAr
      have hn : n ∈ˢ (omega : V) := hF.2.1 ▸ mem_dom.mpr ⟨A', hnA⟩
      have hxF : x ∈ˢ value F n := (value_eq_of_pair hF.1 hnA).symm ▸ hxA
      have hyG : realAdd x t ∈ˢ value G n := by
        rw [value_graph_on _ _ hn]
        exact mem_image.mpr ⟨x, hxF, rfl⟩
      exact mem_sUnion.mpr ⟨_, value_mem_ran hG.1 (hG.2.1.symm ▸ hn), hyG⟩
    · intro hy
      obtain ⟨B, hBr, hyB⟩ := mem_sUnion.mp hy
      obtain ⟨n, hnB⟩ := mem_ran.mp hBr
      have hn : n ∈ˢ (omega : V) := hG.2.1 ▸ mem_dom.mpr ⟨B, hnB⟩
      have hyG : y ∈ˢ value G n := (value_eq_of_pair hG.1 hnB).symm ▸ hyB
      rw [value_graph_on _ _ hn] at hyG
      obtain ⟨x, hxF, rfl⟩ := mem_image.mp hyG
      exact mem_image.mpr ⟨x, he.symm ▸ mem_sUnion.mpr
        ⟨_, value_mem_ran hF.1 (hF.2.1.symm ▸ hn), hxF⟩, rfl⟩

/-- **Source:** Jech, Exercise 11.7, p. 152.
**Statement:** A Vitali representative set is not first category.
**Proof:** Its countably many bounded rational translates would otherwise be first category and would cover the nonempty open unit interval.
**Formalization:** Uses the exact maximal representative predicate and the Chapter 10 translate family. -/
theorem vitali_nonmeager (hCC : CountableChoice V) {M : V} (hM : IsVitaliRepresentative M) :
    ¬ IsFirstCategory realTopology realSet M := by
  intro hm
  let U := orderInterval RealLT (realSet : V) realZero realOne
  have hU : U ∈ˢ realTopology := real_interval_open real_zero_one_mem.1 real_zero_one_mem.2
  obtain ⟨x, hxR, hx0, hx1⟩ := (real_dense (V := V)).between real_zero_one_mem.1 real_zero_one_mem.2 realZero_lt_one
  have hUne : U ≠ empty := nonempty_iff_ne_empty.mp ⟨x, mem_orderInterval.mpr ⟨hxR, hx0, hx1⟩⟩
  apply real_open_nonmeager hU hUne
  apply firstCategory_subset real_topology
    (firstCategory_countable_union real_topology hCC (vitaliTranslateFamily_countable M) ?_)
  · intro y hy
    obtain ⟨hyR, hy0, hy1⟩ := mem_orderInterval.mp hy
    exact vitaliTranslateFamily_covers hM y (mem_unitInterval.mpr ⟨hyR, hy0.1, hy1.1⟩)
  · intro B hB
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hB
    exact realTranslate_firstCategory hm (rationalRealImage_dense.1 q (mem_rationalShiftParameters.mp hq).1)

private theorem open_overlaps_positive_rational_translate {U : V} (hU : U ∈ˢ (realTopology : V))
    (hne : U ≠ empty) :
    ∃ q, q ∈ˢ (rationalRealImage : V) ∧ RealLT realZero q ∧ inter U (realTranslate q U) ≠ empty := by
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨I, hI, hxI, hIU⟩ := (intervals_basis_orderTopology real_dense real_noEndpoints).2.2 U hU x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_intervalBasis.mp hI
  obtain ⟨hxR, hax, hxb⟩ := mem_orderInterval.mp hxI
  have hSR := realSub_mem_realSet hb hxR
  have hS : RealLT realZero (realSub b x) := by
    apply (realAdd_lt_iff real_zero_one_mem.1 hSR hxR).mp
    rwa [realZero_add hxR, realSub_add_cancel hb hxR]
  obtain ⟨q, hq, hq0, hqS⟩ := rationalRealImage_dense.2 _ real_zero_one_mem.1 _ hSR hS
  have hqR := rationalRealImage_dense.1 q hq
  have hqX := realAdd_lt_add_left real_zero_one_mem.1 hqR hxR hq0
  rw [realAdd_zero hxR] at hqX
  have hqB := realAdd_lt_add_right hqR hSR hxR hqS
  rw [realAdd_comm q x, realSub_add_cancel hb hxR] at hqB
  refine ⟨q, hq, hq0, nonempty_iff_ne_empty.mp ⟨realAdd x q, ?_⟩⟩
  exact mem_inter.mpr ⟨hIU _ (mem_orderInterval.mpr ⟨realAdd_mem_realSet hxR hqR,
    hax.trans hqX, hqB⟩), mem_image.mpr ⟨x, hx, rfl⟩⟩

private theorem realTranslate_zero {M : V} (hM : M ⊆ˢ (realSet : V)) :
    realTranslate realZero M = M := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rwa [realAdd_zero (hM y hy)]
  · intro hx
    exact mem_image.mpr ⟨x, hx, (realAdd_zero (hM x hx)).symm⟩

/-- **Source:** Jech, Exercise 11.7, p. 152.
**Statement:** A Vitali representative set lacks the Baire property.
**Proof:** It is nonmeager, so an open Baire approximation must be nonempty.
Overlap that open set with a small rational translate; disjointness of the two representatives covers the open overlap by two meager differences.
**Formalization:** Countable Choice is used for the earlier real category theorem and for the union of meager translates. -/
theorem exercise_11_7 (hCC : CountableChoice V) {M : V} (hM : IsVitaliRepresentative M) :
    ¬ HasBaireProperty realTopology realSet M := by
  classical
  rintro ⟨hMR, U, hU, hΔ⟩
  have hUne : U ≠ empty := by
    intro he
    apply vitali_nonmeager hCC hM
    apply firstCategory_subset real_topology hΔ
    intro x hx
    exact mem_symmDiff.mpr (Or.inl ⟨hx, fun hxU => not_mem_empty x (he ▸ hxU)⟩)
  obtain ⟨q, hq, hq0, hne⟩ := open_overlaps_positive_rational_translate hU hUne
  have hqR := rationalRealImage_dense.1 q hq
  have hz : realZero ∈ˢ (rationalRealImage : V) := by
    rw [← ordinalRationalReals_eq, ← realOrdinalZero_eq]
    exact ordinalRationalReals_zero
  have hD : DisjointSets M (realTranslate q M) := by
    simpa only [realTranslate_zero hMR] using rational_translates_disjoint hM.2.1 hMR hz hq hq0.2
  have hsmall : IsFirstCategory realTopology realSet (diff U M) :=
    firstCategory_subset real_topology hΔ (fun _ h => mem_symmDiff.mpr (Or.inr (mem_diff.mp h)))
  have hsmallQ := realTranslate_firstCategory hsmall hqR
  rw [realTranslate_diff hqR (real_topology.open_subset hU) hMR] at hsmallQ
  have hW := real_topology.inter_mem hU (realTranslate_open hU hqR)
  apply real_open_nonmeager hW hne
  apply firstCategory_subset real_topology (firstCategory_binUnion real_topology hCC hsmall hsmallQ)
  intro x hx
  obtain ⟨hxU, hxQ⟩ := mem_inter.mp hx
  by_cases hxM : x ∈ˢ M
  · exact mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨hxQ, fun h => hD x hxM h⟩))
  · exact mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hxU, hxM⟩))

end Jech.Chapter11
