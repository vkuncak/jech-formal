import Jech.Chapter11.PolishPreliminaries
import Jech.Chapter05.CountableChoiceBorel

/-!
# Countable operations and the first Borel levels

## From open sets to descriptions of sets

The Borel subsets of a space form the least sigma algebra containing
its open sets. This definition says which sets are eventually obtained,
but it does not record how many rounds of operations are needed. The
Borel hierarchy will add that information. Its building blocks are
countable unions and complements, applied to actual families of subsets
of a fixed carrier $X$.

For a family $C\subseteq\mathcal P(X)$, write $C_\sigma$ for the
sets expressible as unions of sequences from $C$, and $C_\delta$ for
the corresponding relative intersections. A sequence is an internal
function with domain $\omega$. This requirement matters when there are
separately given existential witnesses: assembling countably many of
them may require Countable Choice. Merely transforming an already given
sequence requires no such principle.

We retain relative intersections, so every result lives in the stated
carrier. Complement exchanges union and intersection. Repeating one
member as a constant sequence shows that both countable-operation
families contain the original family. These elementary facts will drive
the rank inclusions in the hierarchy.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, equation (11.2), p.140.
**Definition:** The family of carrier-relative complements of members of C.
**Rationale:** This is the duality operation on Borel levels.
**Formalization:** Replacement gives an actual family of subsets. -/
noncomputable def complementFamily (X C : V) : V := image (diff X) C

/-- **Source:** Jech, complement duality in (11.2), p.140.
**Statement:** Members of the complement family have a witnessing original member.
**Proof:** Unfold the Replacement image.
**Formalization:** Includes the exact equality with the relative complement. -/
theorem mem_complementFamily {X C A : V} :
    A ∈ˢ complementFamily X C ↔ ∃ B, B ∈ˢ C ∧ A = diff X B := mem_image

/-- **Source:** Jech, carrier-relative Borel families, p.140.
**Statement:** Every complement-family member is a subset of the carrier.
**Proof:** Every relative complement is a carrier subset.
**Formalization:** Does not require a prior bound on the original family. -/
theorem complementFamily_subset (X C : V) : complementFamily X C ⊆ˢ power X := by
  intro A hA
  obtain ⟨B, _, rfl⟩ := mem_complementFamily.mp hA
  exact mem_power.mpr (relativeComplement_subset _ _)

/-- **Source:** Jech, complement duality in the Borel hierarchy, p.140.
**Statement:** Complementing a family of carrier subsets twice recovers it.
**Proof:** Use the relative double-complement identity on each member.
**Formalization:** The family bound is essential for the identity. -/
theorem complementFamily_involutive {X C : V} (hC : C ⊆ˢ power X) :
    complementFamily X (complementFamily X C) = C := by
  apply ext
  intro A
  constructor
  · intro hA
    obtain ⟨B, hB, rfl⟩ := mem_complementFamily.mp hA
    obtain ⟨D, hD, rfl⟩ := mem_complementFamily.mp hB
    rwa [relativeComplement_involution (mem_power.mp (hC D hD))]
  · intro hA
    exact mem_complementFamily.mpr ⟨diff X A,
      mem_complementFamily.mpr ⟨A, hA, rfl⟩,
      (relativeComplement_involution (mem_power.mp (hC A hA))).symm⟩

/-- **Source:** Jech, countable-union clause of (11.2), p.140.
**Definition:** Carrier subsets that are unions of internal sequences from C.
**Rationale:** Records one countable union step in a set description.
**Formalization:** Separation from the power set gives an actual family. -/
noncomputable def countableUnions (X C : V) : V :=
  sep (power X) (fun A => ∃ F, IsFunctionFrom F omega C ∧ A = sUnion (ran F))

/-- **Source:** Jech, equation (11.2), p.140.
**Statement:** Membership in the countable-union family gives its exact sequence.
**Proof:** Unfold Separation and the power-set bound.
**Formalization:** The graph has the exact natural-number domain. -/
theorem mem_countableUnions {X C A : V} : A ∈ˢ countableUnions X C ↔
    A ⊆ˢ X ∧ ∃ F, IsFunctionFrom F omega C ∧ A = sUnion (ran F) := by
  rw [countableUnions, mem_sep, mem_power]
  rfl

/-- **Source:** Jech, countable-intersection clause of (11.2), p.140.
**Definition:** Relative intersections of internal sequences from C.
**Rationale:** Gives the complement-dual operation.
**Formalization:** The ambient carrier is retained in every intersection. -/
noncomputable def countableIntersections (X C : V) : V :=
  sep (power X) (fun A => ∃ F, IsFunctionFrom F omega C ∧ A = familyInter X (ran F))

/-- **Source:** Jech, equation (11.2), p.140.
**Statement:** Countable-intersection membership gives an exact internal sequence.
**Proof:** Unfold the separated predicate.
**Formalization:** Relative intersection supplies the explicit carrier bound. -/
theorem mem_countableIntersections {X C A : V} : A ∈ˢ countableIntersections X C ↔
    A ⊆ˢ X ∧ ∃ F, IsFunctionFrom F omega C ∧ A = familyInter X (ran F) := by
  rw [countableIntersections, mem_sep, mem_power]
  rfl

/-- **Source:** Jech, monotonicity of Borel operations, p.140.
**Statement:** Enlarging the input family enlarges its countable-union family.
**Proof:** Keep the same sequence and enlarge its codomain.
**Formalization:** No new witness sequence is selected. -/
theorem countableUnions_mono {X C D : V} (hCD : C ⊆ˢ D) :
    countableUnions X C ⊆ˢ countableUnions X D := by
  intro A hA
  obtain ⟨hAX, F, hF, he⟩ := mem_countableUnions.mp hA
  exact mem_countableUnions.mpr ⟨hAX, F,
    ⟨hF.1, hF.2.1, Subset.trans hF.2.2 hCD⟩, he⟩

/-- **Source:** Jech, monotonicity of Borel operations, p.140.
**Statement:** Enlarging the input family enlarges its countable-intersection family.
**Proof:** Keep the same sequence with its enlarged codomain.
**Formalization:** The intersection carrier stays fixed. -/
theorem countableIntersections_mono {X C D : V} (hCD : C ⊆ˢ D) :
    countableIntersections X C ⊆ˢ countableIntersections X D := by
  intro A hA
  obtain ⟨hAX, F, hF, he⟩ := mem_countableIntersections.mp hA
  exact mem_countableIntersections.mpr ⟨hAX, F,
    ⟨hF.1, hF.2.1, Subset.trans hF.2.2 hCD⟩, he⟩

/-- **Source:** Jech, inclusion in the next Borel level, p.140.
**Statement:** A family of carrier subsets is contained in its countable-union family.
**Proof:** Repeat each member in a constant sequence.
**Formalization:** Uses the nonempty internal omega domain. -/
theorem subset_countableUnions {X C : V} (hC : C ⊆ˢ power X) :
    C ⊆ˢ countableUnions X C := by
  intro A hA
  refine mem_countableUnions.mpr ⟨mem_power.mp (hC A hA),
    graph omega (fun _ => A), graph_isFunctionFrom (fun _ _ => hA), ?_⟩
  rw [constant_omega_range, sUnion_sing]

/-- **Source:** Jech, inclusion in the next Borel level, p.140.
**Statement:** A family of carrier subsets is contained in its countable-intersection family.
**Proof:** Use the constant sequence and relative intersection of its singleton range.
**Formalization:** The input carrier bound discharges the relative-intersection condition. -/
theorem subset_countableIntersections {X C : V} (hC : C ⊆ˢ power X) :
    C ⊆ˢ countableIntersections X C := by
  intro A hA
  have hAX := mem_power.mp (hC A hA)
  refine mem_countableIntersections.mpr ⟨hAX,
    graph omega (fun _ => A), graph_isFunctionFrom (fun _ _ => hA), ?_⟩
  rw [constant_omega_range, familyInter_singleton hAX]

/-!
## Complement really exchanges the two operations

The dual clauses in the hierarchy are compatible because De Morgan's
laws hold for actual sequence graphs. Given a sequence $F$, replace its
value at $n$ by $X\setminus F(n)$. This is again a sequence with exactly
the same domain. Its range is the image of the old range under complement,
so the existing arbitrary-family De Morgan identities apply directly.

<details class="proof" markdown="1">
<summary>Proof of countable-operation duality</summary>

Transform the given sequence by the complement assignment. This proves
that the complement of a countable union is a countable intersection of
complements, and conversely. Apply the construction again and use double
complementation to obtain equality of the two operation families. The
second application requires that the original members are subsets of
$X$, which is why that hypothesis appears in the family identities.

</details>
-/

/-- **Source:** Jech, complement equivalence in (11.2), p.140.
**Statement:** Complementing a countable union gives a countable intersection
of complements. **Proof:** Map the witnessing sequence through complement and
apply De Morgan. **Formalization:** Constructs the transformed sequence explicitly. -/
theorem countableUnion_complement {X C A : V} (hA : A ∈ˢ countableUnions X C) :
    diff X A ∈ˢ countableIntersections X (complementFamily X C) := by
  obtain ⟨_, F, hF, rfl⟩ := mem_countableUnions.mp hA
  have hm := mapFamily_isFunctionFrom hF (diff X)
    (fun B hB => mem_complementFamily.mpr ⟨B, hB, rfl⟩)
  refine mem_countableIntersections.mpr ⟨relativeComplement_subset _ _,
    mapFamily F (diff X), hm, ?_⟩
  rw [relativeComplement_sUnion, mapFamily_range hF.1]

/-- **Source:** Jech, complement equivalence in (11.2), p.140.
**Statement:** Complementing a countable intersection gives a countable union
of complements. **Proof:** Transform the sequence and use relative De Morgan.
**Formalization:** The same exact omega domain is retained. -/
theorem countableIntersection_complement {X C A : V}
    (hA : A ∈ˢ countableIntersections X C) :
    diff X A ∈ˢ countableUnions X (complementFamily X C) := by
  obtain ⟨_, F, hF, rfl⟩ := mem_countableIntersections.mp hA
  have hm := mapFamily_isFunctionFrom hF (diff X)
    (fun B hB => mem_complementFamily.mpr ⟨B, hB, rfl⟩)
  refine mem_countableUnions.mpr ⟨relativeComplement_subset _ _,
    mapFamily F (diff X), hm, ?_⟩
  rw [relativeComplement_familyInter, mapFamily_range hF.1]

/-- **Source:** Jech, dual Borel level clauses, equation (11.2), p.140.
**Statement:** The complement family of countable unions is exactly the
countable-intersection family of complements.
**Proof:** Apply both De Morgan constructions and double complementation.
**Formalization:** An equality of actual families, not only a schematic implication. -/
theorem complement_countableUnions {X C : V} (hC : C ⊆ˢ power X) :
    complementFamily X (countableUnions X C) =
      countableIntersections X (complementFamily X C) := by
  apply ext
  intro A
  constructor
  · intro hA
    obtain ⟨B, hB, rfl⟩ := mem_complementFamily.mp hA
    exact countableUnion_complement hB
  · intro hA
    have h := countableIntersection_complement hA
    rw [complementFamily_involutive hC] at h
    exact mem_complementFamily.mpr ⟨diff X A, h,
      (relativeComplement_involution (mem_countableIntersections.mp hA).1).symm⟩

/-- **Source:** Jech, dual Borel level clauses, equation (11.2), p.140.
**Statement:** The complement family of countable intersections is exactly
the countable-union family of complements.
**Proof:** Use both De Morgan transformations and the relative involution law.
**Formalization:** Includes the exact carrier-family bound. -/
theorem complement_countableIntersections {X C : V} (hC : C ⊆ˢ power X) :
    complementFamily X (countableIntersections X C) =
      countableUnions X (complementFamily X C) := by
  apply ext
  intro A
  constructor
  · intro hA
    obtain ⟨B, hB, rfl⟩ := mem_complementFamily.mp hA
    exact countableIntersection_complement hB
  · intro hA
    have h := countableUnion_complement hA
    rw [complementFamily_involutive hC] at h
    exact mem_complementFamily.mpr ⟨diff X A, h,
      (relativeComplement_involution (mem_countableUnions.mp hA).1).symm⟩

/-- **Source:** Jech, the first higher Borel levels, p.140.
**Statement:** Countable unions of closed sets are exactly F-sigma sets.
**Proof:** Both definitions use the same internal closed-valued sequence;
its union automatically lies in the carrier.
**Formalization:** Bridges the new operation family to Chapter 4's predicate. -/
theorem mem_countableUnions_closedSets_iff {T X A : V} :
    A ∈ˢ countableUnions X (closedSets T X) ↔ IsFSigma T X A := by
  constructor
  · exact fun h => (mem_countableUnions.mp h).2
  · exact fun h => mem_countableUnions.mpr ⟨h.subset, h⟩

/-- **Source:** Jech, the first higher Borel levels, p.140.
**Statement:** Countable intersections of open sets are exactly G-delta sets.
**Proof:** The predicates share the same sequence and relative-intersection witness.
**Formalization:** The new family is connected to the existing topology predicate. -/
theorem mem_countableIntersections_opens_iff {T X A : V} :
    A ∈ˢ countableIntersections X T ↔ IsGDelta T X A := by
  constructor
  · exact fun h => (mem_countableIntersections.mp h).2
  · exact fun h => mem_countableIntersections.mpr ⟨h.subset, h⟩

/-!
## What the metric adds at the first levels

Every closed metric set is a countable intersection of open sets: take
its neighborhoods of successively smaller positive radii. A point outside
the closed set has a neighborhood missing it, so it eventually fails one
of those approximations. Complementing gives the useful dual fact that
every open metric set is a countable union of closed sets.

Consequently the first levels overlap substantially: open and closed sets
already admit both sorts of descriptions one level later. On a countable
Polish space the hierarchy collapses much further. Every subset is a
countable union of singletons, and those singletons are closed. Thus every
subset is F-sigma and Borel. Later strictness results must distinguish
uncountable spaces from this case.
-/

/-- **Source:** Jech, open metric sets are F-sigma, p.140.
**Statement:** Every open set in a metric topology is F-sigma.
**Proof:** Its closed complement is G-delta; complement its approximating sequence.
**Formalization:** Uses the checked metric-neighborhood approximation from Chapter 4. -/
theorem metric_open_isFSigma {d X A : V} (hd : IsMetricOn d X)
    (hA : A ∈ˢ metricTopology d X) : IsFSigma (metricTopology d X) X A := by
  have hT := metricTopology_isTopology hd
  have h := (metric_closed_isGDelta hd (hT.closed_complement hA)).complement hT
  rwa [relativeComplement_involution (hT.open_subset hA)] at h

/-- **Source:** Jech, first Borel levels of a Polish space, p.140.
**Statement:** Every open subset of a Polish space is F-sigma.
**Proof:** Apply the metric result to the compatible complete metric.
**Formalization:** The resulting sequence uses the original closed-set family. -/
theorem polish_open_isFSigma {T X A : V} (hP : IsPolishSpace T X) (hA : A ∈ˢ T) :
    IsFSigma T X A := by
  obtain ⟨d, hd, _, ht⟩ := polish_complete_metric hP
  rw [← ht] at hA ⊢
  exact metric_open_isFSigma hd.1 hA

/-- **Source:** Jech, first Borel levels of a Polish space, p.140.
**Statement:** Every closed subset of a Polish space is G-delta.
**Proof:** Use the metric-neighborhood sequence for a compatible metric.
**Formalization:** No completeness or countable-choice approximation is assumed anew. -/
theorem polish_closed_isGDelta {T X A : V} (hP : IsPolishSpace T X)
    (hA : IsClosed T X A) : IsGDelta T X A := by
  obtain ⟨d, hd, _, ht⟩ := polish_complete_metric hP
  rw [← ht] at hA ⊢
  exact metric_closed_isGDelta hd.1 hA

/-- **Source:** Jech, countable spaces and F-sigma sets, p.140.
**Statement:** Every at most countable subset of a T1 space is F-sigma.
**Proof:** Enumerate a nonempty subset and take the sequence of its singleton
values; use the constant empty sequence in the empty case.
**Formalization:** An enumeration is derived from one injection into omega,
without selecting from a family of unrelated fibres. -/
theorem countable_t1_isFSigma {T X A : V} (hT : IsTopologyOn T X)
    (hT1 : IsT1Space T X) (hAX : A ⊆ˢ X) (hc : AtMostCountable A) : IsFSigma T X A := by
  classical
  by_cases he : A = empty
  · subst A
    exact closed_isFSigma hT.closed_empty
  · obtain ⟨f, hf⟩ := projectsOnto_of_cardinalLE hc.cardinalLE (nonempty_iff_ne_empty.mpr he)
    let F := graph omega (fun n => sing (value f n))
    have hF : IsFunctionFrom F omega (closedSets T X) :=
      graph_isFunctionFrom (fun n hn => mem_closedSets.mpr (hT1 _ (hAX _ (function_value_mem hf.1 hn))))
    refine ⟨F, hF, ?_⟩
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨n, hn, he⟩ := surjection_value_surjective hf hx
      refine mem_sUnion.mpr ⟨sing (value f n), ?_, mem_sing.mpr he.symm⟩
      rw [show F = graph omega (fun n => sing (value f n)) from rfl, ran_graph_eq_image]
      exact mem_image.mpr ⟨n, hn, rfl⟩
    · intro hx
      obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
      rw [show F = graph omega (fun n => sing (value f n)) from rfl, ran_graph_eq_image] at hB
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hB
      exact (mem_sing.mp hxB).symm ▸ function_value_mem hf.1 hn

/-- **Source:** Jech, countable Polish spaces, p.140.
**Statement:** Every subset of an at most countable Polish carrier is F-sigma
and therefore Borel. **Proof:** The subset is at most countable and the Polish
space is T1; apply the singleton decomposition.
**Formalization:** Includes finite, empty, and countably infinite carriers. -/
theorem countable_polish_subsets_borel {T X A : V} (hP : IsPolishSpace T X)
    (hc : AtMostCountable X) (hA : A ⊆ˢ X) : IsFSigma T X A ∧ IsBorel T X A := by
  have h := countable_t1_isFSigma hP.1 (polish_t1 hP) hA (atMostCountable_subset hc hA)
  exact ⟨h, h.borel hP.1⟩

/-!
## Continuous inverse images preserve descriptions

A continuous map converts open conditions in its target into open
conditions in its source. The same is true of closed conditions. Since
inverse image commutes with countable union and relative intersection,
it also preserves F-sigma and G-delta descriptions. These are the first
instances of the level-by-level preservation theorem proved later.
-/

/-- **Source:** Jech, continuous preimages of Borel levels, p.140.
**Statement:** The inverse image of an F-sigma set under a continuous map is F-sigma.
**Proof:** Transform its closed-valued sequence by inverse image.
**Formalization:** The transformed internal sequence has the same natural domain. -/
theorem continuous_fSigma_preimage {f X T Y S A : V}
    (hf : IsContinuousFrom f X T Y S) (hA : IsFSigma S Y A) :
    IsFSigma T X (inverseImage f A) := by
  obtain ⟨F, hF, rfl⟩ := hA
  have hm := mapFamily_isFunctionFrom hF (inverseImage f)
    (fun B hB => mem_closedSets.mpr (hf.closed_preimage (mem_closedSets.mp hB)))
  refine ⟨mapFamily F (inverseImage f), hm, ?_⟩
  rw [preimage_sUnion hf.1, mapFamily_range hF.1]

/-- **Source:** Jech, continuous preimages of Borel levels, p.140.
**Statement:** The inverse image of a G-delta set under a continuous map is G-delta.
**Proof:** Transform its open-valued sequence by inverse image and commute
preimage with relative intersection.
**Formalization:** The source and target carriers remain explicit. -/
theorem continuous_gDelta_preimage {f X T Y S A : V}
    (hf : IsContinuousFrom f X T Y S) (hA : IsGDelta S Y A) :
    IsGDelta T X (inverseImage f A) := by
  obtain ⟨F, hF, rfl⟩ := hA
  have hm := mapFamily_isFunctionFrom hF (inverseImage f) (fun B hB => hf.2 B hB)
  refine ⟨mapFamily F (inverseImage f), hm, ?_⟩
  rw [preimage_familyInter hf.1, mapFamily_range hF.1]

end Jech.Chapter11
