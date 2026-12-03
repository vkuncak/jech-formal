import Jech.Chapter11.BorelSubspaces
import Jech.Chapter04.BaireUnaryTopology
import Jech.Chapter04.PerfectMetricCantor

/-!
# Strictness on every uncountable Polish space

## Transporting the witnesses beyond Baire space

The distinction between the Sigma and Pi levels is not peculiar to
the chosen model of Baire space. The explicit unary code from
Chapter 4 embeds Baire space as a subspace of Cantor space. A
strictness witness transports through that homeomorphism and then
extends, at the same Sigma rank, to Cantor space. The extension
cannot have the corresponding Pi rank, because its trace would
contradict the original witness.

Every uncountable Polish space contains a closed copy of Cantor
space. To see this with the established constructions, first take
the nonempty perfect Cantor–Bendixson kernel of the whole space.
A compatible complete separable metric then supplies a closed
Cantor copy inside that kernel. Transport a Cantor witness into
this copy and extend it to the original space. This proves the
strictness assertion for every uncountable Polish space, while
retaining the actual carrier and topology at each step.

<details class="proof" markdown="1">
<summary>Proof that the transports preserve a strictness witness</summary>

A homeomorphism carries a Sigma set to a Sigma set because the image
is the inverse map's continuous preimage. If the image were Pi,
pulling it back through the forward map would make the original
set Pi. Similarly, the same-rank ambient extension of a relative
Sigma witness cannot be Pi: continuous restriction would give a Pi
classification of the relative witness. Apply these two observations
first to the unary Baire embedding and then to the closed Cantor
copy of the given uncountable Polish space.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, transfer of Borel hierarchy strictness, pp.140–141.
**Statement:** A homeomorphism transports existence of a Sigma-not-Pi witness at the same rank.
**Proof:** Preserve the Sigma image; a hypothetical Pi image pulls back to
the original set because the graph is injective.
**Formalization:** The witness is the actual image under the internal homeomorphism. -/
theorem borel_strict_homeomorphism {T X S Y a f : V} (hT : IsTopologyOn T X)
    (hf : IsHomeomorphismFrom f X T Y S) (ha : IsOrdinal a)
    (hw : ∃ A, A ∈ˢ borelSigma T X a ∧ ¬ A ∈ˢ borelPi T X a) :
    ∃ B, B ∈ˢ borelSigma S Y a ∧ ¬ B ∈ˢ borelPi S Y a := by
  obtain ⟨A, hA, hnot⟩ := hw
  refine ⟨image (value f) A, borelSigma_homeomorphism_image hT hf ha hA, ?_⟩
  intro hB
  have hp := continuous_borelPi_preimage hf.2.1 ha hB
  rw [injection_preimage_image ⟨hf.1.1, hf.1.2.1⟩
    (mem_power.mp (borelSigma_subset hT ha A hA))] at hp
  exact hnot hp

/-- **Source:** Jech, subspace transfer of strict Borel levels, pp.140–141.
**Statement:** A same-rank Sigma-not-Pi witness in a subspace yields one in the ambient space.
**Proof:** Extend the Sigma set at its exact rank; a Pi classification
of the extension would give the forbidden Pi trace.
**Formalization:** Works for any subspace, without a closedness assumption. -/
theorem borel_strict_of_subspace (hCC : CountableChoice V) {T X Y a : V}
    (hY : Y ⊆ˢ X) (ha : IsOrdinal a)
    (hw : ∃ A, A ∈ˢ borelSigma (subspaceTopology T Y) Y a ∧
      ¬ A ∈ˢ borelPi (subspaceTopology T Y) Y a) :
    ∃ B, B ∈ˢ borelSigma T X a ∧ ¬ B ∈ˢ borelPi T X a := by
  obtain ⟨A, hA, hnot⟩ := hw
  obtain ⟨B, hB, hAB⟩ := (borelSigma_subspace_iff hCC hY ha).mp hA
  exact ⟨B, hB, fun hPi => hnot ((borelPi_subspace_iff hCC hY ha).mpr ⟨B, hPi, hAB⟩)⟩

/-- **Source:** Jech, uncountable Polish-space version of the hierarchy assertion, pp.140–141.
**Statement:** Cantor space has a Sigma-not-Pi set at every positive countable rank.
**Proof:** Transport the Baire witness through the explicit unary homeomorphism,
then extend from its Cantor subspace without increasing the rank.
**Formalization:** Uses the actual infinitely-many-ones subspace and its proved internal coding graph. -/
theorem cantor_borel_strict (hCC : CountableChoice V) {a : V}
    (hsmall : a ∈ˢ cardinalSuccessor (omega : V)) (han : a ≠ empty) :
    ∃ A, A ∈ˢ borelSigma cantorTopology cantorSpace a ∧
      ¬ A ∈ˢ borelPi cantorTopology cantorSpace a := by
  have ha := (cardinalSuccessor_isCardinal (omega : V)).ordinal.mem hsmall
  exact borel_strict_of_subspace hCC (X := cantorSpace) (Y := cantorInfinitelyManyOnes)
    (T := cantorTopology) sep_subset ha
    (borel_strict_homeomorphism baire_isTopology baireUnary_homeomorphism ha
      (corollary_11_3 hCC hsmall han))

/-- **Source:** Jech, perfect subspaces behind the uncountable Polish-space assertion, pp.139–141.
**Statement:** Every uncountable Polish space has an actual closed subspace homeomorphic to Cantor space.
**Proof:** Its whole-space Cantor–Bendixson kernel is nonempty and perfect;
use a compatible complete metric and the checked local closed-Cantor construction.
**Formalization:** Returns the subset and internal homeomorphism on the original carrier, without replacing its universe.
**Axiom note:** No additional set Choice premise is used by this structural construction. -/
theorem polish_uncountable_cantor_copy {T X : V} (hP : IsPolishSpace T X)
    (hunc : UncountableSet X) :
    ∃ C f, IsClosed T X C ∧
      IsHomeomorphismFrom f cantorSpace cantorTopology C (subspaceTopology T C) := by
  let P := cantorBendixsonKernel T X X
  have hperfect : IsPerfectSet T X P := cantorBendixsonKernel_perfect hP.1
    (polish_t1 hP) (polish_secondCountable hP) hP.1.closed_whole hunc
  obtain ⟨d, hd, hs, ht⟩ := polish_complete_metric hP
  have hm : IsPerfectSet (metricTopology d X) X P := by rwa [ht]
  have hmeet : ∃ x, x ∈ˢ P ∧ x ∈ˢ X := by
    apply Classical.byContradiction
    intro hn
    exact hm.1 (eq_empty (fun x hx => hn ⟨x, hx, hm.2.1.1 x hx⟩))
  obtain ⟨C, f, _, hC, hf⟩ := perfect_metric_local_closed_cantor_copy hd hs hm
    (metricTopology_isTopology hd.1).whole_mem hmeet
  exact ⟨C, f, ht ▸ hC, ht ▸ hf⟩

/-- **Source:** Jech, hierarchy strictness for every uncountable Polish space, p.140.
**Statement:** In every uncountable Polish space, each positive countable
Sigma level contains a set outside the corresponding Pi level.
**Proof:** Put a Cantor strictness witness into the actual closed Cantor
copy and extend its relative Sigma description to the ambient space.
**Formalization:** Includes the general uncountable-space claim rather than only the Baire specialization.
**Axiom note:** CountableChoice is explicit in universal-set existence and same-rank extension. -/
theorem polish_borel_strict (hCC : CountableChoice V) {T X a : V}
    (hP : IsPolishSpace T X) (hunc : UncountableSet X)
    (hsmall : a ∈ˢ cardinalSuccessor (omega : V)) (han : a ≠ empty) :
    ∃ A, A ∈ˢ borelSigma T X a ∧ ¬ A ∈ˢ borelPi T X a := by
  obtain ⟨C, f, hC, hf⟩ := polish_uncountable_cantor_copy hP hunc
  have ha := (cardinalSuccessor_isCardinal (omega : V)).ordinal.mem hsmall
  exact borel_strict_of_subspace hCC hC.1 ha
    (borel_strict_homeomorphism cantor_isTopology hf ha (cantor_borel_strict hCC hsmall han))

/-- **Source:** Jech, strict growth of successive Sigma levels on uncountable Polish spaces, p.140.
**Statement:** Each positive countable Sigma level is properly included in its successor level.
**Proof:** Complement a Sigma-not-Pi witness to obtain a Pi-not-Sigma
witness, then use its inclusion in the next Sigma level.
**Formalization:** The conclusion is inclusion and inequality of actual pointclass sets on the given carrier. -/
theorem polish_borelSigma_strict_successor (hCC : CountableChoice V) {T X a : V}
    (hP : IsPolishSpace T X) (hunc : UncountableSet X)
    (hsmall : a ∈ˢ cardinalSuccessor (omega : V)) (han : a ≠ empty) :
    borelSigma T X a ⊆ˢ borelSigma T X (vsucc a) ∧
      borelSigma T X a ≠ borelSigma T X (vsucc a) := by
  have ha := (cardinalSuccessor_isCardinal (omega : V)).ordinal.mem hsmall
  refine ⟨borelSigma_mono hP ha ha.succ han
    (fun x hx => mem_vsucc.mpr (Or.inl hx)), ?_⟩
  obtain ⟨D, hD, hnot⟩ := polish_borel_strict hCC hP hunc hsmall han
  have hcomp : diff X D ∈ˢ borelPi T X a := mem_complementFamily.mpr ⟨D, hD, rfl⟩
  have hnext := borelPi_subset_sigma ha.succ (self_mem_vsucc a) han _ hcomp
  intro he
  have hsame : diff X D ∈ˢ borelSigma T X a := he.symm ▸ hnext
  exact hnot (mem_complementFamily.mpr ⟨diff X D, hsame,
    (relativeComplement_involution (mem_power.mp (borelSigma_subset hP.1 ha D hD))).symm⟩)

end Jech.Chapter11
