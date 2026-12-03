import Jech.Chapter11.ProjectiveInclusions
import Jech.Chapter11.ProjectiveClosure

/-!
# Finite combinations and the empty-family boundary

The countable closure theorem includes binary operations by repeating
two sets along the natural numbers. To obtain arbitrary finite
families, including the empty family, we also need the correct
starting values. Every positive Sigma level contains all analytic
sets by repeated adjacent-level inclusion. In particular it contains
the empty set and the whole carrier. Complementing gives the same two
members in every positive Pi level.

Therefore each Sigma and Pi level is closed under finite unions and
finite relative intersections. The empty union is the empty set; the
empty relative intersection is the whole ambient carrier. These
boundary conventions matter when finite descriptions are normalized
or padded, and they are included in the formal statements below.

<details class="proof" markdown="1">
<summary>Proof of finite closure</summary>

Use the actual two-value sequence for the binary cases. Its range is
the pair of sets, its union is their binary union, and its relative
intersection is their ordinary intersection because both sets lie
in the carrier. Induct on a finite internal family, starting with
the empty family and adjoining one member at a time. The adjoin
identities turn the two family operations into the corresponding
binary operations. The proof uses only the finite-family induction
already established for the canonical notion of finiteness.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, nesting of projective families after (11.12), p.145.
**Statement:** Every analytic set belongs to every positive natural Sigma level of a Polish space.
**Proof:** Start at the analytic first level and iterate the proved adjacent Sigma inclusion.
**Formalization:** Internal natural induction retains the same actual carrier and family bounds. -/
theorem analytic_subset_projectiveSigma (hCC : CountableChoice V) {T X n : V}
    (hP : IsPolishSpace T X) (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) :
    analyticSets T X ⊆ˢ projectiveSigma T X n := by
  classical
  have h : ∀ n, n ∈ˢ (omega : V) → n ≠ empty → analyticSets T X ⊆ˢ projectiveSigma T X n := by
    intro n hn
    apply natural_induction (fun n => n ≠ empty →
      analyticSets T X ⊆ˢ projectiveSigma T X n) ?_ ?_ hn
    · intro hz
      exact (hz rfl).elim
    · intro m hm ih _
      by_cases hz : m = empty
      · subst m
        rw [projectiveSigma_one]
        exact Subset.refl _
      · exact Subset.trans (ih hz) (projectiveSigma_subset_nextSigma hCC hP hm hz)
  exact h n hn hn0

private theorem projective_twoSetSequence_intersection {X A B : V} (hA : A ⊆ˢ X) :
    familyInter X (ran (twoSetSequence A B)) = inter A B := by
  rw [twoSetSequence_range]
  apply ext
  intro x
  constructor
  · intro hx
    have hh := (mem_familyInter.mp hx).2
    exact mem_inter.mpr ⟨hh A (mem_upair.mpr (Or.inl rfl)),
      hh B (mem_upair.mpr (Or.inr rfl))⟩
  · intro hx
    refine mem_familyInter.mpr ⟨hA x (mem_inter.mp hx).1, ?_⟩
    intro C hC
    rcases mem_upair.mp hC with rfl | rfl
    · exact (mem_inter.mp hx).1
    · exact (mem_inter.mp hx).2

/-- **Source:** Jech, finite combinations of projective sets, pp.144–145.
**Statement:** A binary union of Sigma-n sets is Sigma-n.
**Proof:** Apply countable closure to the explicit two-value sequence.
**Formalization:** The internal two-value range is identified with the supplied pair of sets. -/
theorem projectiveSigma_union (hCC : CountableChoice V) {T X n A B : V}
    (hP : IsPolishSpace T X) (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty)
    (hA : A ∈ˢ projectiveSigma T X n) (hB : B ∈ˢ projectiveSigma T X n) :
    binUnion A B ∈ˢ projectiveSigma T X n := by
  have h := projectiveSigma_countable_union hCC hP hn hn0 (twoSetSequence_function hA hB)
  rwa [twoSetSequence_union] at h

/-- **Source:** Jech, finite combinations of projective sets, pp.144–145.
**Statement:** A binary intersection of Sigma-n sets is Sigma-n.
**Proof:** Apply countable intersection closure to the two-value sequence and identify its relative intersection.
**Formalization:** The projective carrier bound justifies the intersection identity. -/
theorem projectiveSigma_intersection (hCC : CountableChoice V) {T X n A B : V}
    (hP : IsPolishSpace T X) (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty)
    (hA : A ∈ˢ projectiveSigma T X n) (hB : B ∈ˢ projectiveSigma T X n) :
    inter A B ∈ˢ projectiveSigma T X n := by
  have h := projectiveSigma_countable_intersection hCC hP hn hn0 (twoSetSequence_function hA hB)
  rwa [projective_twoSetSequence_intersection (mem_power.mp (projectiveSigma_subset T X n A hA))] at h

/-- **Source:** Jech, finite combinations of complementary projective sets, pp.144–145.
**Statement:** A binary union of Pi-n sets is Pi-n.
**Proof:** Specialize the countable Pi union theorem to the two-value sequence.
**Formalization:** Includes empty and coincident operands. -/
theorem projectivePi_union (hCC : CountableChoice V) {T X n A B : V}
    (hP : IsPolishSpace T X) (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty)
    (hA : A ∈ˢ projectivePi T X n) (hB : B ∈ˢ projectivePi T X n) :
    binUnion A B ∈ˢ projectivePi T X n := by
  have h := projectivePi_countable_union hCC hP hn hn0 (twoSetSequence_function hA hB)
  rwa [twoSetSequence_union] at h

/-- **Source:** Jech, finite combinations of complementary projective sets, pp.144–145.
**Statement:** A binary intersection of Pi-n sets is Pi-n.
**Proof:** Specialize countable Pi intersection closure and use the two-set intersection identity.
**Formalization:** All complements and intersections are relative to the same carrier. -/
theorem projectivePi_intersection (hCC : CountableChoice V) {T X n A B : V}
    (hP : IsPolishSpace T X) (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty)
    (hA : A ∈ˢ projectivePi T X n) (hB : B ∈ˢ projectivePi T X n) :
    inter A B ∈ˢ projectivePi T X n := by
  have h := projectivePi_countable_intersection hCC hP hn hn0 (twoSetSequence_function hA hB)
  rwa [projective_twoSetSequence_intersection (mem_power.mp (projectivePi_subset T X n A hA))] at h

private theorem projective_finite_operations {C X F : V}
    (he : empty ∈ˢ C) (hw : X ∈ˢ C)
    (hu : ∀ {A B}, A ∈ˢ C → B ∈ˢ C → binUnion A B ∈ˢ C)
    (hi : ∀ {A B}, A ∈ˢ C → B ∈ˢ C → inter A B ∈ˢ C)
    (hfin : FiniteSet F) (hF : F ⊆ˢ C) :
    sUnion F ∈ˢ C ∧ familyInter X F ∈ˢ C := by
  apply finiteSet_induction (fun F => F ⊆ˢ C → sUnion F ∈ˢ C ∧ familyInter X F ∈ˢ C) ?_ ?_ hfin hF
  · intro _
    have hz : sUnion (empty : V) = empty := eq_empty
      (fun _ hx => by obtain ⟨D, hD, _⟩ := mem_sUnion.mp hx; exact not_mem_empty D hD)
    rw [hz, familyInter_empty]
    exact ⟨he, hw⟩
  · intro F A _ ih hs
    have hprev := ih (fun B hB => hs B (mem_binUnion.mpr (Or.inl hB)))
    have hA := hs A (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)))
    rw [familyUnion_adjoin, familyInter_adjoin]
    exact ⟨hu hprev.1 hA, hi hprev.2 hA⟩

/-- **Source:** Jech, finite closure of projective families, pp.144–145.
**Statement:** Finite unions and finite relative intersections remain at the same positive Sigma level.
**Proof:** Finite-family induction starts with the analytic empty set and carrier, then uses binary closure.
**Formalization:** Includes the empty family and the canonical internal notion of finiteness. -/
theorem projectiveSigma_finite_operations (hCC : CountableChoice V) {T X n F : V}
    (hP : IsPolishSpace T X) (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty)
    (hfin : FiniteSet F) (hF : F ⊆ˢ projectiveSigma T X n) :
    sUnion F ∈ˢ projectiveSigma T X n ∧ familyInter X F ∈ˢ projectiveSigma T X n :=
  projective_finite_operations
    (analytic_subset_projectiveSigma hCC hP hn hn0 _ (mem_analyticSets.mpr (analytic_empty T X)))
    (analytic_subset_projectiveSigma hCC hP hn hn0 _
      (mem_analyticSets.mpr (closed_analytic hP hP.1.closed_whole)))
    (projectiveSigma_union hCC hP hn hn0) (projectiveSigma_intersection hCC hP hn hn0) hfin hF

/-- **Source:** Jech, finite closure of complementary projective families, pp.144–145.
**Statement:** Finite unions and finite relative intersections remain at the same positive Pi level.
**Proof:** Its empty and whole members are complements of Sigma members; finite induction uses Pi binary closure.
**Formalization:** Includes both empty-family conventions without a nonempty-family hypothesis. -/
theorem projectivePi_finite_operations (hCC : CountableChoice V) {T X n F : V}
    (hP : IsPolishSpace T X) (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty)
    (hfin : FiniteSet F) (hF : F ⊆ˢ projectivePi T X n) :
    sUnion F ∈ˢ projectivePi T X n ∧ familyInter X F ∈ˢ projectivePi T X n := by
  have hz := projectiveSigma_complement
    (analytic_subset_projectiveSigma hCC hP hn hn0 _
      (mem_analyticSets.mpr (closed_analytic hP hP.1.closed_whole)))
  rw [relativeComplement_whole] at hz
  have hw := projectiveSigma_complement
    (analytic_subset_projectiveSigma hCC hP hn hn0 _ (mem_analyticSets.mpr (analytic_empty T X)))
  rw [relativeComplement_empty] at hw
  exact projective_finite_operations hz hw (projectivePi_union hCC hP hn hn0)
    (projectivePi_intersection hCC hP hn hn0) hfin hF

end Jech.Chapter11
