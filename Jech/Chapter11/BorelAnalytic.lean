import Jech.Chapter11.ClosedProjectionOperations

/-!
# Every Borel set is analytic

## Building closed projection descriptions through the Borel hierarchy

Closed sets already have analytic descriptions. An open subset of a
Polish space is a countable union of closed sets, so it is analytic
as well. The countable-union and countable-intersection theorems then
propagate this property through both sides of the Borel hierarchy:
Sigma descriptions use earlier Pi pieces, and Pi descriptions use
earlier Sigma pieces. Every Borel set has a positive countable rank,
so every Borel set is analytic.

This does not assert that complements preserve analyticity in
general. The induction uses two descriptions at each Borel rank,
whose pieces have already been handled at earlier ranks. Later the
separation theorem will identify exactly the analytic sets whose
complements are also analytic.

<details class="proof" markdown="1">
<summary>Proof that Borel sets have closed projection descriptions</summary>

At rank one, use closed-set analyticity and the F-sigma description
of an open set. At a higher Sigma rank, each term of its witnessing
sequence has an earlier Pi rank and is analytic by induction; their
union is analytic. For a higher Pi rank, use the dual countable
intersection description and the earlier Sigma induction hypothesis.
The actual sequence graphs are unchanged; only their proved range
classifications are strengthened. Finally choose the countable
Sigma rank of a Borel set and apply the result. The already proved
analytic/closed-projection equivalence supplies its closed witness.

</details>

## Lemma 11.6 — four ways to describe the same sets

For subsets of a Polish space, the following descriptions are
equivalent, with the empty case retained:

1. An analytic set, equivalently a nonempty continuous Baire image
   or the empty set.
2. A continuous image of a Borel subspace of some Polish space.
3. A projection of a Borel subset of a product with a Polish space.
4. A projection of a closed subset of the product with Baire space.

The auxiliary Polish spaces, their topologies, the Borel subsets,
and the witnessing functions in these descriptions are all actual
sets in the same universe. The formulations do not hide an assumed
representation theorem in the definition of a Polish space.

<details class="proof" markdown="1">
<summary>Proof of the four equivalences</summary>

The equivalence of the first and fourth descriptions has already
been proved by reversing a continuous graph and by projecting an
analytic closed relation. A closed relation is Borel, giving the
third description. Its first-coordinate projection restricted to
the closed subspace also gives the second description.

Conversely, every Borel subset of a Polish space is analytic by the
rank induction above, and a continuous image of an analytic subspace
is analytic. A Borel subset of a Polish product is likewise analytic,
and its projection is a continuous image. This proves the converse
directions for the second and third descriptions, including empty
Borel subspaces and empty witness relations.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, open sets as closed projections in the proof of Lemma 11.6, p.142.
**Statement:** Every open subset of a Polish space is analytic.
**Proof:** Its proved F-sigma description is a natural sequence of closed
analytic sets, whose union is analytic.
**Formalization:** Uses the actual closed-set sequence witnessing the F-sigma property. -/
theorem open_analytic (hCC : CountableChoice V) {T X A : V}
    (hP : IsPolishSpace T X) (hA : A ∈ˢ T) : IsAnalytic T X A := by
  obtain ⟨_, F, hF, hAF⟩ := mem_countableUnions.mp
    (mem_countableUnions_closedSets_iff.mpr (polish_open_isFSigma hP hA))
  have hFa : IsFunctionFrom F omega (analyticSets T X) :=
    ⟨hF.1, hF.2.1, fun B hB => mem_analyticSets.mpr
      (closed_analytic hP (mem_closedSets.mp (hF.2.2 B hB)))⟩
  exact hAF.symm ▸ analytic_countable_union hCC hP hFa

/-- **Source:** Jech, Borel induction in Lemma 11.6, p.142.
**Statement:** Every member of either Borel level is analytic in a Polish space.
**Proof:** Simultaneous ordinal induction uses open/closed analyticity at
one, countable unions of earlier Pi pieces, and countable intersections of earlier Sigma pieces.
**Formalization:** The already supplied description graph is retained at each induction step.
**Axiom note:** CountableChoice appears only through the established countable analytic closure theorems. -/
theorem borel_levels_analytic (hCC : CountableChoice V) {T X a : V}
    (hP : IsPolishSpace T X) (ha : IsOrdinal a) :
    borelSigma T X a ⊆ˢ analyticSets T X ∧ borelPi T X a ⊆ˢ analyticSets T X := by
  classical
  have hall : ∀ b : V, IsOrdinal b →
      borelSigma T X b ⊆ˢ analyticSets T X ∧ borelPi T X b ⊆ˢ analyticSets T X := by
    apply ordinal_induction
    intro b hb ih
    by_cases hz : b = empty
    · constructor
      · intro A hA
        rw [hz, borelSigma_zero] at hA
        exact (not_mem_empty A hA).elim
      · intro A hA
        obtain ⟨B, hB, _⟩ := mem_complementFamily.mp hA
        rw [hz, borelSigma_zero] at hB
        exact (not_mem_empty B hB).elim
    by_cases hone : b = vsucc empty
    · constructor
      · intro A hA
        rw [hone, borelSigma_one] at hA
        exact mem_analyticSets.mpr (open_analytic hCC hP hA)
      · intro A hA
        rw [hone, borelPi_one hP.1] at hA
        exact mem_analyticSets.mpr (closed_analytic hP (mem_closedSets.mp hA))
    constructor
    · intro A hA
      rw [borelSigma_equation hb hz hone] at hA
      obtain ⟨_, F, hF, hAF⟩ := mem_countableUnions.mp hA
      have hFa : IsFunctionFrom F omega (analyticSets T X) := by
        refine ⟨hF.1, hF.2.1, ?_⟩
        intro B hB
        obtain ⟨c, hcb, _, hBc⟩ := mem_lowerBorelPi.mp (hF.2.2 B hB)
        exact (ih c hcb).2 B hBc
      exact mem_analyticSets.mpr (hAF.symm ▸ analytic_countable_union hCC hP hFa)
    · intro A hA
      rw [borelPi_equation hP.1 hb hz hone] at hA
      obtain ⟨_, F, hF, hAF⟩ := mem_countableIntersections.mp hA
      have hFa : IsFunctionFrom F omega (analyticSets T X) := by
        refine ⟨hF.1, hF.2.1, ?_⟩
        intro B hB
        obtain ⟨c, hcb, _, hBc⟩ := mem_lowerBorelSigma.mp (hF.2.2 B hB)
        exact (ih c hcb).1 B hBc
      exact mem_analyticSets.mpr (hAF.symm ▸ analytic_countable_intersection hCC hP hFa)
  exact hall a ha

/-- **Source:** Jech, every Borel set is analytic in Lemma 11.6, p.142.
**Statement:** Every Borel subset of a Polish space is analytic.
**Proof:** Use the established positive countable Sigma rank of the Borel
set and the simultaneous level-analyticity induction.
**Formalization:** Connects the original Borel sigma algebra to the actual analytic family. -/
theorem borel_analytic (hCC : CountableChoice V) {T X A : V}
    (hP : IsPolishSpace T X) (hA : IsBorel T X A) : IsAnalytic T X A := by
  obtain ⟨a, hsmall, _, hAa⟩ := (borel_iff_countable_sigma_rank hCC hP.1).mp hA
  exact mem_analyticSets.mp ((borel_levels_analytic hCC hP
    ((cardinalSuccessor_isCardinal (omega : V)).ordinal.mem hsmall)).1 A hAa)

/-- **Source:** Jech, the closed representation of Borel sets in Lemma 11.6, p.142.
**Statement:** Every Borel subset of a Polish space is the projection of a closed set in its product with Baire space.
**Proof:** Apply Borel analyticity and the checked closed-projection equivalence.
**Formalization:** The conclusion supplies the actual closed product witness. -/
theorem borel_closedProjection (hCC : CountableChoice V) {T X A : V}
    (hP : IsPolishSpace T X) (hA : IsBorel T X A) : IsClosedProjection T X A :=
  (analytic_iff_closedProjection hP).mp (borel_analytic hCC hP hA)

/-- **Source:** Jech, Lemma 11.6(ii), p.142.
**Definition:** A Borel image is the exact range of a continuous function
on a Borel subspace of an explicitly supplied Polish space.
**Rationale:** States the second representation without assuming its equivalence to analyticity.
**Formalization:** The auxiliary carrier, topology, Borel subset, and function are actual internal sets. -/
def IsBorelImage (T X A : V) : Prop :=
  ∃ Y S B f, IsPolishSpace S Y ∧ IsBorel S Y B ∧
    IsContinuousFrom f B (subspaceTopology S B) X T ∧ ran f = A

/-- **Source:** Jech, Lemma 11.6(iii), p.142.
**Definition:** A Borel projection has a Borel witness relation in a product with an explicitly supplied Polish space.
**Rationale:** Records the third representation independently of closed or analytic witnesses.
**Formalization:** Uses the actual product topology and exact projection equality. -/
def IsBorelProjection (T X A : V) : Prop :=
  ∃ Y S C, IsPolishSpace S Y ∧ IsBorel (productTopology T X S Y) (prod X Y) C ∧
    A = firstProjectionSet X Y C

/-- **Source:** Jech, implication (ii) to (i) in Lemma 11.6, p.142.
**Statement:** A continuous image of a Borel subspace of a Polish space is analytic.
**Proof:** The Borel subspace is analytic in its ambient space, and continuous images of analytic subspaces are analytic.
**Formalization:** Handles an empty Borel subspace through the established range theorem. -/
theorem borelImage_analytic (hCC : CountableChoice V) {T X A : V}
    (hA : IsBorelImage T X A) : IsAnalytic T X A := by
  obtain ⟨Y, S, B, f, hP, hB, hf, hr⟩ := hA
  exact hr ▸ analytic_continuous_subspace_image (borel_analytic hCC hP hB) hf

/-- **Source:** Jech, implication (i) to (ii) in Lemma 11.6, p.142.
**Statement:** An analytic subset of a Polish space is a continuous image of a Borel subspace of a Polish space.
**Proof:** Take its closed product witness and restrict the continuous first projection to that closed Borel subspace.
**Formalization:** Supplies the actual auxiliary Polish product and restricted graph, uniformly including the empty case. -/
theorem analytic_borelImage {T X A : V} (hP : IsPolishSpace T X)
    (hA : IsAnalytic T X A) : IsBorelImage T X A := by
  obtain ⟨C, hC, hAC⟩ := (analytic_iff_closedProjection hP).mp hA
  refine ⟨prod X baireSpace, productTopology T X baireTopology baireSpace, C,
    restrict (firstProjection X baireSpace) C, polish_product hP baire_polish,
    closed_isBorel (productTopology_isTopology hP.1 baire_isTopology) hC,
    continuous_restrict_domain (firstProjection_continuous hP.1 baire_isTopology) hC.1, ?_⟩
  rw [ran_restrict_eq_image (firstProjection_function X baireSpace) hC.1,
    ← firstProjectionSet_eq_image hC.1, ← hAC]

/-- **Source:** Jech, implication (iii) to (i) in Lemma 11.6, p.142.
**Statement:** A Borel product projection onto a Polish space is analytic.
**Proof:** Its witness relation is Borel in a Polish product and therefore
analytic; projecting is a continuous image.
**Formalization:** Both auxiliary and original spaces retain their actual Polish witnesses. -/
theorem borelProjection_analytic (hCC : CountableChoice V) {T X A : V}
    (hP : IsPolishSpace T X) (hA : IsBorelProjection T X A) : IsAnalytic T X A := by
  obtain ⟨Y, S, C, hY, hC, rfl⟩ := hA
  exact analytic_projection hP.1 hY.1 (borel_analytic hCC (polish_product hP hY) hC)

/-- **Source:** Jech, implication (i) to (iii) in Lemma 11.6, p.142.
**Statement:** An analytic subset of a Polish space is a Borel product projection.
**Proof:** Its closed Baire-product witness is in particular Borel.
**Formalization:** The supplied auxiliary space is the already constructed Polish Baire space. -/
theorem analytic_borelProjection {T X A : V} (hP : IsPolishSpace T X)
    (hA : IsAnalytic T X A) : IsBorelProjection T X A := by
  obtain ⟨C, hC, hAC⟩ := (analytic_iff_closedProjection hP).mp hA
  exact ⟨baireSpace, baireTopology, C, baire_polish,
    closed_isBorel (productTopology_isTopology hP.1 baire_isTopology) hC, hAC⟩

/-- **Source:** Jech, Lemma 11.6(i)–(iv), pp.142–143.
**Statement:** Analytic, continuous Borel-subspace image, Borel product
projection, and closed Baire-product projection are equivalent for subsets of a Polish space.
**Proof:** Combine all proved directions, including the actual closed
witness construction and the countable-operation proof of Borel analyticity.
**Formalization:** The three equivalences express all four representations;
the empty analytic convention is included throughout.
**Axiom note:** Uses exactly the explicit CountableChoice premise of the chapter. -/
theorem lemma_11_6 (hCC : CountableChoice V) {T X A : V} (hP : IsPolishSpace T X) :
    (IsAnalytic T X A ↔ IsBorelImage T X A) ∧
      (IsAnalytic T X A ↔ IsBorelProjection T X A) ∧
      (IsAnalytic T X A ↔ IsClosedProjection T X A) :=
  ⟨⟨analytic_borelImage hP, borelImage_analytic hCC⟩,
    ⟨analytic_borelProjection hP, borelProjection_analytic hCC hP⟩,
    analytic_iff_closedProjection hP⟩

end Jech.Chapter11
