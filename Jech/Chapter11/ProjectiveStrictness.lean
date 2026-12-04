import Jech.Chapter11.ProjectiveFiniteOperations
import Jech.Chapter11.UniversalProjective
import Jech.Chapter11.ProjectiveBorel

/-!
# Projective sets and the strict hierarchy on Baire space

A set is called **projective** if it belongs to one of the positive
Sigma or Pi levels. This definition again gives an actual family of
subsets, bounded by the power set of the ambient space. On a Polish
space it is enough to use the Sigma levels alone, because every
Pi-level set belongs to the next Sigma level. The family of all
projective sets is closed under complementation, although each fixed
Sigma level need not be.

The universal-set diagonal proves more than non-equality of the two
letters at a fixed level. In Baire space it makes every inclusion in
the displayed adjacent-level chains strict:

$$\Delta^1_n\subsetneq\Sigma^1_n\subsetneq\Delta^1_{n+1},
\qquad
\Delta^1_n\subsetneq\Pi^1_n\subsetneq\Delta^1_{n+1}.$$

In particular there is an analytic subset of Baire space whose
complement is not analytic. Complementing that example produces a
coanalytic set that is not analytic. These statements establish the
first failure of complement closure promised after Lemma 11.7.

<details class="proof" markdown="1">
<summary>Proof of properness in all four inclusions</summary>

Choose the actual diagonal witness $A\in\Sigma^1_n\setminus\Pi^1_n$
from Corollary 11.9, and put $B=\mathcal N\setminus A$.
Then $B\in\Pi^1_n\setminus\Sigma^1_n$: otherwise complementing
would put $A$ in $\Pi^1_n$. The first witness lies outside
$\Delta^1_n$ but inside $\Sigma^1_n$, and the second lies outside
$\Delta^1_n$ but inside $\Pi^1_n$. Both lie in
$\Delta^1_{n+1}$ by the proved adjacent inclusions. Use $B$ to
witness the proper containment of $\Sigma^1_n$ in that next Delta
family, and $A$ for the Pi containment. All four claims therefore
refer to specified internal sets, not to an unproved general
strictness principle.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, the term projective following equation (11.12), p.145.
**Definition:** Membership in some positive natural Sigma or Pi family.
**Rationale:** Collects all finite alternations of the defining operations.
**Formalization:** The level is quantified in the canonical internal omega. -/
def IsProjective (T X A : V) : Prop :=
  ∃ n, n ∈ˢ (omega : V) ∧ n ≠ empty ∧
    (A ∈ˢ projectiveSigma T X n ∨ A ∈ˢ projectivePi T X n)

/-- **Source:** Jech, carrier convention for projective sets, p.145.
**Statement:** Every projective set is contained in its stated ambient carrier.
**Proof:** Its witnessing Sigma or Pi family has the proved power-set bound.
**Formalization:** No Polish or Choice assumption is required for this bound. -/
theorem IsProjective.subset {T X A : V} (hA : IsProjective T X A) : A ⊆ˢ X := by
  obtain ⟨n, _, _, hA⟩ := hA
  rcases hA with hA | hA
  · exact mem_power.mp (projectiveSigma_subset T X n A hA)
  · exact mem_power.mp (projectivePi_subset T X n A hA)

/-- **Source:** Jech, the collection of projective sets, p.145.
**Definition:** The actual family of all projective subsets of the ambient carrier.
**Rationale:** Keeps the descriptive collection inside the same set universe.
**Formalization:** Separation from the actual power set bounds every member. -/
noncomputable def projectiveSets (T X : V) : V := sep (power X) (IsProjective T X)

/-- **Source:** Jech, the projective-family membership convention, p.145.
**Statement:** Membership in the actual projective family is exactly the projective predicate.
**Proof:** Projectivity supplies the power-set bound needed for Separation.
**Formalization:** An exact bridge between the bounded family and its mathematical condition. -/
theorem mem_projectiveSets {T X A : V} : A ∈ˢ projectiveSets T X ↔ IsProjective T X A :=
  ⟨fun h => (mem_sep.mp h).2, fun h => mem_sep.mpr ⟨mem_power.mpr h.subset, h⟩⟩

/-- **Source:** Jech, complementary descriptions of projective sets, p.145.
**Statement:** The complement of a projective set is projective.
**Proof:** At its witnessing level, interchange Sigma and Pi by the proved duality laws.
**Formalization:** The complement is taken in the original actual carrier. -/
theorem IsProjective.complement {T X A : V} (hA : IsProjective T X A) :
    IsProjective T X (diff X A) := by
  obtain ⟨n, hn, hn0, hA⟩ := hA
  refine ⟨n, hn, hn0, ?_⟩
  rcases hA with hA | hA
  · exact Or.inr (projectiveSigma_complement hA)
  · exact Or.inl (projectivePi_complement hA)

/-- **Source:** Jech, the union of projective levels, p.145.
**Statement:** Every projective set in a Polish space has a positive Sigma-level description.
**Proof:** Keep an existing Sigma level, or raise a Pi description by one level.
**Formalization:** Supplies an explicit internal-natural existential witness for the level. -/
theorem IsProjective.exists_sigma {T X A : V} (hP : IsPolishSpace T X)
    (hA : IsProjective T X A) :
    ∃ n, n ∈ˢ (omega : V) ∧ n ≠ empty ∧ A ∈ˢ projectiveSigma T X n := by
  obtain ⟨n, hn, hn0, hA⟩ := hA
  rcases hA with hA | hA
  · exact ⟨n, hn, hn0, hA⟩
  · exact ⟨vsucc n, vsucc_mem_omega hn, vsucc_ne_empty n,
      projectivePi_subset_nextSigma hP hn hn0 A hA⟩

/-- **Source:** Jech, the family of all projective sets, p.145.
**Statement:** On a Polish space the actual projective family is the union of its natural Sigma levels.
**Proof:** Use the positive Sigma witness in one direction; a union member has a natural index,
which cannot be zero because the auxiliary zero family is empty.
**Formalization:** Equality with the actual Replacement image followed by Union. -/
theorem projectiveSets_eq_sigmaUnion {T X : V} (hP : IsPolishSpace T X) :
    projectiveSets T X = sUnion (image (fun n => projectiveSigma T X n) omega) := by
  apply ext
  intro A
  constructor
  · intro hA
    obtain ⟨n, hn, _, hAn⟩ := (mem_projectiveSets.mp hA).exists_sigma hP
    exact mem_sUnion.mpr ⟨projectiveSigma T X n, mem_image.mpr ⟨n, hn, rfl⟩, hAn⟩
  · intro hA
    obtain ⟨C, hC, hAC⟩ := mem_sUnion.mp hA
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hC
    have hn0 : n ≠ empty := by
      intro he
      rw [he, projectiveSigma_zero] at hAC
      exact not_mem_empty A hAC
    exact mem_projectiveSets.mpr ⟨n, hn, hn0, Or.inl hAC⟩

/-- **Source:** Jech, proper inclusions following (11.12) and Corollary 11.9, p.145.
**Statement:** All four adjacent-level inclusions in the two projective chains are proper on Baire space.
**Proof:** The universal diagonal and its complement witness failure of each reverse inclusion.
**Formalization:** Properness means actual subset inclusion together with inequality of internal families. -/
theorem projective_strict_chains_baire (hCC : CountableChoice V) {n : V}
    (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) :
    ProperSubset (projectiveDelta baireTopology baireSpace n) (projectiveSigma baireTopology baireSpace n) ∧
    ProperSubset (projectiveDelta baireTopology baireSpace n) (projectivePi baireTopology baireSpace n) ∧
    ProperSubset (projectiveSigma baireTopology baireSpace n) (projectiveDelta baireTopology baireSpace (vsucc n)) ∧
    ProperSubset (projectivePi baireTopology baireSpace n) (projectiveDelta baireTopology baireSpace (vsucc n)) := by
  obtain ⟨A, hA, hAn⟩ := corollary_11_9 hn hn0
  have hAX := mem_power.mp (projectiveSigma_subset _ _ _ _ hA)
  have hB := projectiveSigma_complement hA
  have hBn : ¬ diff baireSpace A ∈ˢ projectiveSigma baireTopology baireSpace n := by
    intro hs
    have hp := projectiveSigma_complement hs
    rw [relativeComplement_involution hAX] at hp
    exact hAn hp
  have hAD : ¬ A ∈ˢ projectiveDelta baireTopology baireSpace n :=
    fun h => hAn (mem_projectiveDelta.mp h).2
  have hBD : ¬ diff baireSpace A ∈ˢ projectiveDelta baireTopology baireSpace n :=
    fun h => hBn (mem_projectiveDelta.mp h).1
  have hAnext := projectiveSigma_subset_nextDelta hCC baire_polish hn hn0 _ hA
  have hBnext := projectivePi_subset_nextDelta hCC baire_polish hn hn0 _ hB
  refine ⟨⟨(projectiveDelta_subsets _ _ _).1, ?_⟩,
    ⟨(projectiveDelta_subsets _ _ _).2, ?_⟩,
    ⟨projectiveSigma_subset_nextDelta hCC baire_polish hn hn0, ?_⟩,
    ⟨projectivePi_subset_nextDelta hCC baire_polish hn hn0, ?_⟩⟩
  · intro he
    exact hAD (he.symm ▸ hA)
  · intro he
    exact hBD (he.symm ▸ hB)
  · intro he
    exact hBn (he.symm ▸ hBnext)
  · intro he
    exact hAn (he.symm ▸ hAnext)

/-- **Source:** Jech, the failure of analytic complement closure following Lemma 11.7, p.144.
**Statement:** An analytic subset of Baire space exists whose complement is not analytic.
**Proof:** Apply the first-level projective diagonal and expand the analytic/coanalytic families.
**Formalization:** Gives the literal pair of analytic and nonanalytic-complement predicates. -/
theorem exists_analytic_nonanalytic_complement : ∃ A : V,
    IsAnalytic baireTopology baireSpace A ∧ ¬ IsAnalytic baireTopology baireSpace (diff baireSpace A) := by
  obtain ⟨A, hA, hAn⟩ := corollary_11_9 (vsucc_mem_omega (empty_mem_omega (V := V)))
    (vsucc_ne_empty empty)
  rw [projectiveSigma_one] at hA
  have ha := mem_analyticSets.mp hA
  exact ⟨A, ha, fun hc => hAn (mem_projectivePi_one.mpr ⟨ha.1, hc⟩)⟩

end Jech.Chapter11
