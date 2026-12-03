import Jech.Chapter11.UniversalBorel

/-!
# Borel ranks in subspaces and under homeomorphisms

## A relative Borel description is an ambient description restricted to the subspace

If $Y\subseteq X$ has the subspace topology, its open sets are
exactly the traces $Y\cap U$ of open subsets of $X$. The same
statement holds at every Borel level: a relative Sigma or Pi set
of rank $\alpha$ is the trace of an ambient set at that rank.

One direction is immediate from continuity of the inclusion map.
For the other, extend a relative description one operation at a time.
Relative complement of a trace is the trace of the ambient complement,
and a countable union of traces is the trace of the countable union.
Countable Choice selects the extensions of the countably many pieces
in one description. No closedness assumption on the subspace is needed.

This observation is useful for strictness. A Sigma set in a subspace
which is not Pi at the same rank has a Sigma extension to the ambient
space. That extension cannot be Pi, because taking its trace would
contradict the original witness. Homeomorphisms likewise preserve
the level of a set in both directions.

<details class="proof" markdown="1">
<summary>Proof of the extension theorem</summary>

Induct on the rank. At one, the subspace-topology definition gives
the required ambient open set. At a later Sigma stage, write the
relative set as a countable union of earlier Pi sets. Each such Pi
set is the relative complement of an earlier Sigma set. Extend that
Sigma set by induction, then take the ambient complement. The
resulting ambient Pi set has the desired trace. Countable Choice,
bounded by the appropriate lower-Pi family, supplies an actual
sequence of these extensions. Its union has the requested ambient
Sigma rank and the original trace. Complementing yields the Pi case.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, continuous inverse images and subspace comparisons, pp.139–142.
**Definition:** The inclusion graph on a subspace carrier.
**Rationale:** Its inverse images are precisely traces on that carrier.
**Formalization:** Reuses the internal identity graph, with the ambient codomain supplied separately. -/
noncomputable def subspaceInclusionMap (Y : V) : V := identityOrderMap Y

/-- **Source:** Jech, subspace carriers in the Borel hierarchy, pp.139–142.
**Statement:** Inclusion is an actual function into any containing carrier.
**Proof:** Enlarge the range bound of the identity bijection.
**Formalization:** The graph's domain remains exactly the subspace. -/
theorem subspaceInclusionMap_function {X Y : V} (hY : Y ⊆ˢ X) :
    IsFunctionFrom (subspaceInclusionMap Y) Y X :=
  ⟨(identityOrderMap_bijective Y).1.1, (identityOrderMap_bijective Y).1.2.1,
    Subset.trans (identityOrderMap_bijective Y).1.2.2 hY⟩

/-- **Source:** Jech, traces as continuous inverse images, p.140.
**Statement:** The inverse image of any set under inclusion is its trace on the source carrier.
**Proof:** Evaluate the identity graph in the preimage membership law.
**Formalization:** Does not require the target set to be relatively open or Borel. -/
theorem subspaceInclusionMap_preimage (Y B : V) :
    inverseImage (subspaceInclusionMap Y) B = inter Y B := by
  apply ext
  intro x
  rw [preimage_mem_iff (subspaceInclusionMap_function (Subset.refl Y)), mem_inter]
  constructor
  · rintro ⟨hx, hxB⟩
    rw [subspaceInclusionMap, value_identityOrderMap hx] at hxB
    exact ⟨hx, hxB⟩
  · rintro ⟨hx, hxB⟩
    refine ⟨hx, ?_⟩
    rw [subspaceInclusionMap, value_identityOrderMap hx]
    exact hxB

/-- **Source:** Jech, continuous subspace inclusion underlying level preservation, p.140.
**Statement:** Inclusion from the inherited topology is continuous into the ambient topology.
**Proof:** Every open preimage is the corresponding trace, which is subspace-open.
**Formalization:** Works for arbitrary and empty subspaces. -/
theorem subspaceInclusionMap_continuous {T X Y : V} (hY : Y ⊆ˢ X) :
    IsContinuousFrom (subspaceInclusionMap Y) Y (subspaceTopology T Y) X T := by
  refine ⟨subspaceInclusionMap_function hY, ?_⟩
  intro B hB
  rw [subspaceInclusionMap_preimage]
  exact mem_subspaceTopology.mpr ⟨B, hB, rfl⟩

/-- **Source:** Jech, relative-complement step in Borel subspace descriptions, p.140.
**Statement:** Complementing a trace inside the subspace equals tracing the ambient complement.
**Proof:** The subspace carrier bound supplies ambient membership, and both
sides then assert failure of membership in the traced set.
**Formalization:** Complements are taken in their stated actual carriers. -/
theorem subspace_complement_trace {X Y B : V} (hY : Y ⊆ˢ X) :
    diff Y (inter Y B) = inter Y (diff X B) := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxY, hxnot⟩ := mem_diff.mp hx
    exact mem_inter.mpr ⟨hxY, mem_diff.mpr ⟨hY x hxY,
      fun hxB => hxnot (mem_inter.mpr ⟨hxY, hxB⟩)⟩⟩
  · intro hx
    obtain ⟨hxY, hxD⟩ := mem_inter.mp hx
    exact mem_diff.mpr ⟨hxY, fun hxI => (mem_diff.mp hxD).2 (mem_inter.mp hxI).2⟩

/-- **Source:** Jech, subspace transfer of the Borel hierarchy, pp.140–141.
**Statement:** A relative Sigma set is exactly the trace of an ambient Sigma set at the same ordinal rank.
**Proof:** Rank induction extends the earlier complementary pieces and
uses CountableChoice for their actual extension sequence; the reverse direction is continuity of inclusion.
**Formalization:** No closedness or Polish hypothesis is imposed on the subspace.
**Axiom note:** The explicit CountableChoice argument handles countably many extension witnesses. -/
theorem borelSigma_subspace_iff (hCC : CountableChoice V) {T X Y a A : V}
    (hY : Y ⊆ˢ X) (ha : IsOrdinal a) :
    A ∈ˢ borelSigma (subspaceTopology T Y) Y a ↔
      ∃ B, B ∈ˢ borelSigma T X a ∧ A = inter Y B := by
  classical
  constructor
  · have hext : ∀ b : V, IsOrdinal b → ∀ C,
        C ∈ˢ borelSigma (subspaceTopology T Y) Y b →
          ∃ D, D ∈ˢ borelSigma T X b ∧ C = inter Y D := by
      apply ordinal_induction
      intro b hb ih C hC
      by_cases hz : b = empty
      · rw [hz, borelSigma_zero] at hC
        exact (not_mem_empty C hC).elim
      by_cases hone : b = vsucc empty
      · rw [hone, borelSigma_one] at hC ⊢
        exact mem_subspaceTopology.mp hC
      rw [borelSigma_equation hb hz hone] at hC
      obtain ⟨_, F, hF, hCF⟩ := mem_countableUnions.mp hC
      obtain ⟨G, hG, htraces⟩ := hCC.select (lowerBorelPi T X b)
        (fun n D => value F n = inter Y D) (by
          intro n hn
          obtain ⟨c, hcb, hcn, hFn⟩ := mem_lowerBorelPi.mp (function_value_mem hF hn)
          obtain ⟨E, hE, hFE⟩ := mem_complementFamily.mp hFn
          obtain ⟨D, hD, hED⟩ := ih c hcb E hE
          refine ⟨diff X D, mem_lowerBorelPi.mpr ⟨c, hcb, hcn,
            mem_complementFamily.mpr ⟨D, hD, rfl⟩⟩, ?_⟩
          rw [hFE, hED, subspace_complement_trace hY])
      refine ⟨sUnion (ran G), ?_, ?_⟩
      · rw [borelSigma_equation hb hz hone]
        exact mem_countableUnions.mpr ⟨union_subset_iff.mpr (fun D hD =>
          mem_power.mp (lowerBorelPi_subset T X b D (hG.2.2 D hD))), G, hG, rfl⟩
      · apply ext
        intro x
        constructor
        · intro hx
          obtain ⟨n, hnD, hxn⟩ := (mem_sequenceSup hF.1).mp (hCF ▸ hx)
          have hn := hF.2.1 ▸ hnD
          have ht := mem_inter.mp ((htraces n hn) ▸ hxn)
          exact mem_inter.mpr ⟨ht.1,
            (mem_sequenceSup hG.1).mpr ⟨n, hG.2.1.symm ▸ hn, ht.2⟩⟩
        · intro hx
          obtain ⟨hxY, hxU⟩ := mem_inter.mp hx
          obtain ⟨n, hnD, hxn⟩ := (mem_sequenceSup hG.1).mp hxU
          have hn := hG.2.1 ▸ hnD
          rw [hCF]
          exact (mem_sequenceSup hF.1).mpr ⟨n, hF.2.1.symm ▸ hn,
            (htraces n hn).symm ▸ mem_inter.mpr ⟨hxY, hxn⟩⟩
    exact hext a ha A
  · rintro ⟨B, hB, rfl⟩
    rw [← subspaceInclusionMap_preimage]
    exact continuous_borelSigma_preimage (subspaceInclusionMap_continuous hY) ha hB

/-- **Source:** Jech, complementary subspace levels in the Borel hierarchy, pp.140–141.
**Statement:** A relative Pi set is exactly the trace of an ambient Pi set at the same ordinal rank.
**Proof:** Extend its complementary Sigma set and use the trace-complement identity;
the reverse direction is the continuous-preimage theorem.
**Formalization:** Retains separate ambient and subspace carriers throughout. -/
theorem borelPi_subspace_iff (hCC : CountableChoice V) {T X Y a A : V}
    (hY : Y ⊆ˢ X) (ha : IsOrdinal a) :
    A ∈ˢ borelPi (subspaceTopology T Y) Y a ↔
      ∃ B, B ∈ˢ borelPi T X a ∧ A = inter Y B := by
  constructor
  · intro hA
    obtain ⟨C, hC, hAC⟩ := mem_complementFamily.mp hA
    obtain ⟨D, hD, hCD⟩ := (borelSigma_subspace_iff hCC hY ha).mp hC
    refine ⟨diff X D, mem_complementFamily.mpr ⟨D, hD, rfl⟩, ?_⟩
    rw [hAC, hCD, subspace_complement_trace hY]
  · rintro ⟨B, hB, rfl⟩
    rw [← subspaceInclusionMap_preimage]
    exact continuous_borelPi_preimage (subspaceInclusionMap_continuous hY) ha hB

/-- **Source:** Jech, homeomorphic presentations of Borel sets, pp.139–143.
**Statement:** A homeomorphism preserves each Sigma rank under direct image.
**Proof:** Its image of a source subset is the inverse image under the continuous inverse graph.
**Formalization:** Uses the actual Replacement image and a proved graph identity. -/
theorem borelSigma_homeomorphism_image {T X S Y a A f : V}
    (hT : IsTopologyOn T X) (hf : IsHomeomorphismFrom f X T Y S)
    (ha : IsOrdinal a) (hA : A ∈ˢ borelSigma T X a) :
    image (value f) A ∈ˢ borelSigma S Y a := by
  rw [bijection_image_eq_inverse_preimage hf.1
    (mem_power.mp (borelSigma_subset hT ha A hA))]
  exact continuous_borelSigma_preimage hf.2.2 ha hA

/-- **Source:** Jech, homeomorphic presentations of the Pi levels, pp.139–143.
**Statement:** A homeomorphism preserves each Pi rank under direct image.
**Proof:** Rewrite the image as the inverse graph's preimage and use Pi-level preservation.
**Formalization:** The carrier bound follows from the defined Pi family. -/
theorem borelPi_homeomorphism_image {T X S Y a A f : V}
    (hf : IsHomeomorphismFrom f X T Y S) (ha : IsOrdinal a)
    (hA : A ∈ˢ borelPi T X a) : image (value f) A ∈ˢ borelPi S Y a := by
  rw [bijection_image_eq_inverse_preimage hf.1 (mem_power.mp (borelPi_subset T X a A hA))]
  exact continuous_borelPi_preimage hf.2.2 ha hA

/-- **Source:** Jech, recovering a set after a homeomorphic image, pp.140–143.
**Statement:** Pulling an injective image back gives exactly the original source subset.
**Proof:** An image witness with the same function value is the original point by injectivity.
**Formalization:** Both the actual image and actual preimage sets are used. -/
theorem injection_preimage_image {f X Y A : V} (hf : IsInjectionFrom f X Y)
    (hA : A ⊆ˢ X) : inverseImage f (image (value f) A) = A := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxX, hxI⟩ := (preimage_mem_iff hf.1).mp hx
    obtain ⟨z, hz, he⟩ := mem_image.mp hxI
    have hxz := hf.value_injective hxX (hA z hz) he
    exact hxz.symm ▸ hz
  · intro hx
    exact (preimage_mem_iff hf.1).mpr ⟨hA x hx, mem_image.mpr ⟨x, hx, rfl⟩⟩

end Jech.Chapter11
