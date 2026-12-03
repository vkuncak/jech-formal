import Jech.Chapter11.ProjectivePreimages

/-!
# Countable operations preserve each projective level

Every fixed positive projective level is closed under both countable
unions and countable intersections, and hence under the corresponding
binary operations. This strengthens the finite closure needed when
combining descriptions. It does not say that a Sigma level is closed
under complementation: the diagonal theorem has shown precisely the
opposite in Baire space.

The distinction between union and intersection is visible in the
witness relations. A union of projections is the projection of the
union of their relations; one index and one witness suffice. For an
intersection, the point must pass every relation, possibly using a
different witness each time. Countable Choice supplies a sequence of
these witnesses, and the established Baire-row coding stores that
entire sequence in one Baire point.

<details class="proof" markdown="1">
<summary>Proof of countable closure at every projective level</summary>

Induct over positive natural levels, simultaneously for all Polish
spaces. Analytic countable closure is the first case. At a successor
level, Countable Choice selects the preceding Pi relation for each
member of the supplied sequence, with the selection bounded by the
actual preceding Pi family on the product. By induction, that Pi
family is closed under both countable operations; this follows from
the two Sigma operations by De Morgan's laws.

For a union take the union of the selected relations. For an
intersection take the intersection of their continuous row
preimages. Each row preimage remains at the preceding Pi level, so
the new relation does also. The previously checked row-coding
projection identity gives exactly the intended intersection. This
second use of Countable Choice selects pointwise witnesses and is
explicit in that identity. Complementing the resulting Sigma
closures proves the two Pi closures at the same level.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, countable operations in the projective hierarchy, pp.144–145.
**Statement:** The union of a represented sequence of projections equals the projection of the union of its relations.
**Proof:** Exchange the existing index and witness in both membership descriptions.
**Formalization:** Both sequences are actual functions with exact natural-number domains. -/
theorem firstProjectionSet_sequenceUnion {X Y A F : V}
    (hA : IsFunction A) (hAdom : dom A = omega)
    (hF : IsFunction F) (hFdom : dom F = omega)
    (hrep : ∀ n, n ∈ˢ (omega : V) → value A n = firstProjectionSet X Y (value F n)) :
    firstProjectionSet X Y (sUnion (ran F)) = sUnion (ran A) := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxX, y, hy, hxy⟩ := mem_firstProjectionSet.mp hx
    obtain ⟨n, hn, hp⟩ := (mem_sequenceSup hF).mp hxy
    have hnω := hFdom ▸ hn
    apply (mem_sequenceSup hA).mpr
    refine ⟨n, hAdom.symm ▸ hnω, ?_⟩
    rw [hrep n hnω]
    exact mem_firstProjectionSet.mpr ⟨hxX, y, hy, hp⟩
  · intro hx
    obtain ⟨n, hn, hxA⟩ := (mem_sequenceSup hA).mp hx
    have hnω := hAdom ▸ hn
    rw [hrep n hnω] at hxA
    obtain ⟨hxX, y, hy, hp⟩ := mem_firstProjectionSet.mp hxA
    exact mem_firstProjectionSet.mpr ⟨hxX, y, hy,
      (mem_sequenceSup hF).mpr ⟨n, hFdom.symm ▸ hnω, hp⟩⟩

private theorem projectivePi_union_from_sigma_intersection {T X n F : V}
    (hI : ∀ G, IsFunctionFrom G omega (projectiveSigma T X n) →
      familyInter X (ran G) ∈ˢ projectiveSigma T X n)
    (hF : IsFunctionFrom F omega (projectivePi T X n)) :
    sUnion (ran F) ∈ˢ projectivePi T X n := by
  have hc := mapFamily_isFunctionFrom hF (diff X) (fun _ h => projectivePi_complement h)
  apply mem_projectivePi.mpr
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    exact mem_power.mp (projectivePi_subset T X n A (hF.2.2 A hA)) x hxA
  · rw [relativeComplement_sUnion, ← mapFamily_range hF.1]
    exact hI _ hc

private theorem projectivePi_intersection_from_sigma_union {T X n F : V}
    (hU : ∀ G, IsFunctionFrom G omega (projectiveSigma T X n) →
      sUnion (ran G) ∈ˢ projectiveSigma T X n)
    (hF : IsFunctionFrom F omega (projectivePi T X n)) :
    familyInter X (ran F) ∈ˢ projectivePi T X n := by
  have hc := mapFamily_isFunctionFrom hF (diff X) (fun _ h => projectivePi_complement h)
  apply mem_projectivePi.mpr
  refine ⟨familyInter_subset _ _, ?_⟩
  rw [relativeComplement_familyInter, ← mapFamily_range hF.1]
  exact hU _ hc

/-- **Source:** Jech, closure of projective descriptions under countable operations, pp.144–145.
**Statement:** Each positive natural Sigma family in a Polish space is closed under both internal countable operations.
**Proof:** Simultaneous finite induction selects preceding Pi relations, unions them for a union,
and intersects their row pullbacks for an intersection.
**Formalization:** The actual relation sequence and the exact projection identities are constructed.
**Axiom note:** CountableChoice selects relation descriptions and the countably many pointwise intersection witnesses. -/
theorem projectiveSigma_countable_operations (hCC : CountableChoice V) {T X n F : V}
    (hP : IsPolishSpace T X) (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty)
    (hF : IsFunctionFrom F omega (projectiveSigma T X n)) :
    sUnion (ran F) ∈ˢ projectiveSigma T X n ∧
      familyInter X (ran F) ∈ˢ projectiveSigma T X n := by
  classical
  have h : ∀ n, n ∈ˢ (omega : V) → n ≠ empty → ∀ T X F : V,
      IsPolishSpace T X → IsFunctionFrom F omega (projectiveSigma T X n) →
        sUnion (ran F) ∈ˢ projectiveSigma T X n ∧
          familyInter X (ran F) ∈ˢ projectiveSigma T X n := by
    intro n hn
    apply natural_induction (fun n => n ≠ empty → ∀ T X F : V,
      IsPolishSpace T X → IsFunctionFrom F omega (projectiveSigma T X n) →
        sUnion (ran F) ∈ˢ projectiveSigma T X n ∧
          familyInter X (ran F) ∈ˢ projectiveSigma T X n) ?_ ?_ hn
    · intro hz
      exact (hz rfl).elim
    · intro n hn ih _ T X A hP hA
      by_cases hz : n = empty
      · subst n
        rw [projectiveSigma_one] at hA ⊢
        exact ⟨mem_analyticSets.mpr (analytic_countable_union hCC hP hA),
          mem_analyticSets.mpr (analytic_countable_intersection hCC hP hA)⟩
      let R := productTopology T X baireTopology baireSpace
      let P := prod X (baireSpace : V)
      have hPprod : IsPolishSpace R P := polish_product hP baire_polish
      obtain ⟨G, hG, hrep⟩ := hCC.select (projectivePi R P n)
        (fun i B => value A i = firstProjectionSet X baireSpace B) (by
          intro i hi
          have ha := function_value_mem hA hi
          rw [projectiveSigma_succ hn hz] at ha
          exact mem_projectionFamily.mp ha)
      have hGU : sUnion (ran G) ∈ˢ projectivePi R P n :=
        projectivePi_union_from_sigma_intersection
          (fun F hF => (ih hz R P F hPprod hF).2) hG
      have hrows : IsFunctionFrom
          (graph omega (fun i => inverseImage (parameterRowMap X i) (value G i)))
          omega (projectivePi R P n) := by
        apply graph_isFunctionFrom
        intro i hi
        exact continuous_projectivePi_preimage hPprod hPprod
          (parameterRowMap_continuous hP.1 hi) hn (function_value_mem hG hi)
      have hGI : closedProjectionIntersection X G ∈ˢ projectivePi R P n :=
        projectivePi_intersection_from_sigma_union
          (fun F hF => (ih hz R P F hPprod hF).1) hrows
      constructor
      · rw [projectiveSigma_succ hn hz]
        exact mem_projectionFamily.mpr ⟨sUnion (ran G), hGU,
          (firstProjectionSet_sequenceUnion hA.1 hA.2.1 hG.1 hG.2.1 hrep).symm⟩
      · rw [projectiveSigma_succ hn hz]
        exact mem_projectionFamily.mpr ⟨closedProjectionIntersection X G, hGI,
          (closedProjectionIntersection_projection hCC hA.1 hA.2.1 hrep).symm⟩
  exact h n hn hn0 T X F hP hF

/-- **Source:** Jech, countable unions in a fixed projective Sigma family, pp.144–145.
**Statement:** A countable union of Sigma-n sets is Sigma-n.
**Proof:** Use the union component of the simultaneous countable-closure theorem.
**Formalization:** The family is an actual graph on the internal omega. -/
theorem projectiveSigma_countable_union (hCC : CountableChoice V) {T X n F : V}
    (hP : IsPolishSpace T X) (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty)
    (hF : IsFunctionFrom F omega (projectiveSigma T X n)) :
    sUnion (ran F) ∈ˢ projectiveSigma T X n :=
  (projectiveSigma_countable_operations hCC hP hn hn0 hF).1

/-- **Source:** Jech, countable intersections in a fixed projective Sigma family, pp.144–145.
**Statement:** A countable relative intersection of Sigma-n sets is Sigma-n.
**Proof:** Use the intersection component of the simultaneous theorem.
**Formalization:** Retains the original ambient carrier in the intersection. -/
theorem projectiveSigma_countable_intersection (hCC : CountableChoice V) {T X n F : V}
    (hP : IsPolishSpace T X) (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty)
    (hF : IsFunctionFrom F omega (projectiveSigma T X n)) :
    familyInter X (ran F) ∈ˢ projectiveSigma T X n :=
  (projectiveSigma_countable_operations hCC hP hn hn0 hF).2

/-- **Source:** Jech, complementary closure of the projective levels, pp.144–145.
**Statement:** Each positive natural Pi family is closed under countable unions.
**Proof:** Complement the sequence and use Sigma countable intersections.
**Formalization:** The mapped complement graph and De Morgan equality are explicit. -/
theorem projectivePi_countable_union (hCC : CountableChoice V) {T X n F : V}
    (hP : IsPolishSpace T X) (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty)
    (hF : IsFunctionFrom F omega (projectivePi T X n)) :
    sUnion (ran F) ∈ˢ projectivePi T X n :=
  projectivePi_union_from_sigma_intersection
    (fun _ hG => projectiveSigma_countable_intersection hCC hP hn hn0 hG) hF

/-- **Source:** Jech, complementary closure of the projective levels, pp.144–145.
**Statement:** Each positive natural Pi family is closed under countable relative intersections.
**Proof:** Complement the sequence and use Sigma countable unions.
**Formalization:** Complements and intersections use the same actual carrier. -/
theorem projectivePi_countable_intersection (hCC : CountableChoice V) {T X n F : V}
    (hP : IsPolishSpace T X) (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty)
    (hF : IsFunctionFrom F omega (projectivePi T X n)) :
    familyInter X (ran F) ∈ˢ projectivePi T X n :=
  projectivePi_intersection_from_sigma_union
    (fun _ hG => projectiveSigma_countable_union hCC hP hn hn0 hG) hF

end Jech.Chapter11
