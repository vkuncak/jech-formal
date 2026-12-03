import Jech.Chapter11.ProjectiveHierarchy
import Jech.Chapter11.AnalyticSeparation

/-!
# The first ambiguous projective level is exactly Borel

A set belongs to $\Delta^1_1$ when both it and its complement are
analytic. Before invoking separation, the closure properties of
analytic sets already show that this family is a sigma algebra.
Indeed, a countable union is analytic, and its complement is the
countable intersection of the analytic complements. Complementation
simply exchanges the two requirements. Open sets satisfy both
requirements, because they are analytic and their complements are
closed, hence analytic. The first ambiguous family therefore contains
the entire Borel sigma algebra.

The reverse inclusion is the content of Suslin's Theorem 11.10,
proved by analytic separation. If $A$ and $X\setminus A$ are
analytic, a Borel set separating them can only be $A$ itself.
Consequently the identification is an equality of actual families:

$$\Delta^1_1(X)=\operatorname{Borel}(X).$$

This distinguishes two ideas that will recur later. A family may be
closed under all sigma-algebra operations by a direct description
argument, while identifying exactly which sigma algebra it is can
require a substantial separation theorem.

<details class="proof" markdown="1">
<summary>Proof of the sigma-algebra law and exact equality</summary>

The whole carrier is closed and analytic, and its empty complement
is analytic. For binary unions, use analytic union closure on the
sets and analytic intersection closure on their complements. For a
natural-indexed family, form the actual graph of its complements.
De Morgan's law identifies the complement of the original union with
the relative intersection of that graph's range, so countable
analytic closure gives both required predicates. The leastness of
the Borel family now gives the forward inclusion. Finally apply the
proved analytic/complement characterization of Borel membership to
each member of the first Delta family; extensionality gives equality.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, the sigma-algebra assertion preceding Theorem 11.10, p.145.
**Statement:** The first ambiguous projective family on a Polish space is a sigma algebra.
**Proof:** Analytic unions and intersections provide the two complementary membership conditions.
**Formalization:** Countable complements are formed as an actual mapped sequence graph.
**Axiom note:** CountableChoice is the explicit premise of the analytic countable-closure theorem. -/
theorem projectiveDelta_one_isSigmaAlgebra (hCC : CountableChoice V) {T X : V}
    (hP : IsPolishSpace T X) : IsSigmaAlgebra (projectiveDelta T X (vsucc empty)) X := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro A hA
    exact mem_power.mpr ((mem_projectiveDelta_one.mp hA).1.1)
  · apply mem_projectiveDelta_one.mpr
    refine ⟨closed_analytic hP hP.1.closed_whole, ?_⟩
    rw [relativeComplement_whole]
    exact analytic_empty T X
  · intro A B hA hB
    have ha := mem_projectiveDelta_one.mp hA
    have hb := mem_projectiveDelta_one.mp hB
    refine mem_projectiveDelta_one.mpr ⟨analytic_union hCC hP ha.1 hb.1, ?_⟩
    rw [relativeComplement_binUnion]
    exact analytic_intersection hCC hP ha.2 hb.2
  · intro A hA
    have ha := mem_projectiveDelta_one.mp hA
    refine mem_projectiveDelta_one.mpr ⟨ha.2, ?_⟩
    rw [relativeComplement_involution ha.1.1]
    exact ha.1
  · intro F hF
    have hFa : IsFunctionFrom F omega (analyticSets T X) :=
      ⟨hF.1, hF.2.1, fun A hA => mem_analyticSets.mpr
        (mem_projectiveDelta_one.mp (hF.2.2 A hA)).1⟩
    have hFc : IsFunctionFrom (mapFamily F (diff X)) omega (analyticSets T X) :=
      mapFamily_isFunctionFrom hF (diff X) (fun _ hA => mem_analyticSets.mpr
        (mem_projectiveDelta_one.mp hA).2)
    refine mem_projectiveDelta_one.mpr ⟨analytic_countable_union hCC hP hFa, ?_⟩
    rw [relativeComplement_sUnion, ← mapFamily_range hF.1]
    exact analytic_countable_intersection hCC hP hFc

/-- **Source:** Jech, Borel containment preceding Theorem 11.10, p.145.
**Statement:** Every Borel set of a Polish space belongs to the first ambiguous projective family.
**Proof:** That family is a sigma algebra containing all opens, so Borel leastness applies.
**Formalization:** This inclusion is proved before using the separation characterization. -/
theorem borel_subset_projectiveDelta_one (hCC : CountableChoice V) {T X : V}
    (hP : IsPolishSpace T X) : borelSets T X ⊆ˢ projectiveDelta T X (vsucc empty) := by
  apply borel_minimal (projectiveDelta_one_isSigmaAlgebra hCC hP)
  intro A hA
  exact mem_projectiveDelta_one.mpr ⟨open_analytic hCC hP hA,
    closed_analytic hP (hP.1.closed_complement hA)⟩

/-- **Source:** Jech, the final family identification in Theorem 11.10, p.145.
**Statement:** Delta-one-one on a Polish space is exactly its actual Borel family.
**Proof:** Expand ambiguous membership and apply the proved Suslin characterization in both directions.
**Formalization:** Equality of internal sets of subsets, not merely a predicate abbreviation. -/
theorem projectiveDelta_one_eq_borel (hCC : CountableChoice V) {T X : V}
    (hP : IsPolishSpace T X) : projectiveDelta T X (vsucc empty) = borelSets T X := by
  apply ext
  intro A
  rw [mem_projectiveDelta_one]
  exact (borel_iff_analytic_complement hCC hP).symm

/-- **Source:** Jech, the Borel characterization following Theorem 11.10, p.145.
**Statement:** A set is Delta-one-one exactly when it is Borel.
**Proof:** Rewrite by the actual family equality.
**Formalization:** Gives the membership form of the family-level theorem. -/
theorem projectiveDelta_one_iff_borel (hCC : CountableChoice V) {T X A : V}
    (hP : IsPolishSpace T X) :
    A ∈ˢ projectiveDelta T X (vsucc empty) ↔ IsBorel T X A := by
  rw [projectiveDelta_one_eq_borel hCC hP]
  rfl

end Jech.Chapter11
