import Jech.Chapter09.SuslinIntervalTree
import Jech.Chapter09.SuslinNormalTree
import Jech.Chapter09.SuslinOrderCompletion
import Jech.Chapter09.SuslinBranchLine

/-!
# Lemma 9.14 — Suslin lines and Suslin trees

**Lemma 9.14.** A Suslin line exists exactly when a Suslin tree exists.

<details class="proof" markdown="1">
<summary>Proof of Lemma 9.14</summary>

From a Suslin line, take the tree of closed intervals chosen to avoid all
earlier endpoints. In the other direction, first normalize the Suslin tree
using Lemma 9.13. Order its maximal branches by the rationally ordered
immediate successors at their first differing level. The interval countable
chain condition comes from the countability of antichains, and the
absence of a countable dense set comes from the bounded lengths of any
countable family of branches.

To compare with Chapter 4, remove endpoints from the resulting line and
take its Dedekind completion. The countable chain condition and
nonseparability are retained. The equivalence therefore identifies a
Suslin tree with a counterexample to the precise Chapter 4 hypothesis.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private theorem chain_order_agreement {r s : V → V → Prop} {T C : V}
    (hs : IsStrictOrderOn s T)
    (he : ∀ x, x ∈ˢ T → ∀ y, y ∈ˢ T → (r x y ↔ s x y))
    (hC : IsChainOn r T C) : IsChainOn s T C := by
  refine ⟨hC.1, ⟨hs.mono hC.1, ?_⟩⟩
  intro x y hx hy
  exact (hC.2.trichotomy hx hy).imp ((he _ (hC.1 _ hx) _ (hC.1 _ hy)).mp)
    (Or.imp id ((he _ (hC.1 _ hy) _ (hC.1 _ hx)).mp))

/-- **Source:** Jech, Chapter 9, Definition 9.12 and Lemma 9.14,
pp.114–116. **Statement:** A Suslin tree order can be recorded as an
actual relation graph on the same carrier.
**Proof:** The identity graph preserves the exact height. Agreement
on the carrier preserves chains, branches and antichains.
**Formalization:** The result supplies both the internal relation
typing and the Suslin tree property for pair membership. -/
theorem suslinTree_relationGraph {r : V → V → Prop} {T : V}
    (hT : IsSuslinTreeOn r T) :
    IsRelationOn (relationGraph r T) T ∧ IsSuslinTreeOn (RelationHolds (relationGraph r T)) T := by
  let R := relationGraph r T
  let s := RelationHolds R
  have hEq : ∀ x, x ∈ˢ T → ∀ y, y ∈ˢ T → (r x y ↔ s x y) :=
    fun x hx y hy => ⟨fun h => relationHolds_graph.mpr ⟨hx, hy, h⟩,
      fun h => (relationHolds_graph.mp h).2.2⟩
  have hs := hT.toIsTreeOn.congr hEq
  have hi : IsOrderIsomorphism r s T T (identityOrderMap T) := by
    refine ⟨identityOrderMap_bijective T, ?_⟩
    intro x hx y hy
    rw [value_identityOrderMap hx, value_identityOrderMap hy]
    exact hEq x hx y hy
  refine ⟨relationGraph_isRelationOn r T, ⟨hs, (tree_isomorphism_height hi hT.toIsTreeOn).trans
    hT.height, ?_, ?_⟩⟩
  · intro B hB
    apply hT.branches B
    refine ⟨chain_order_agreement hT.toIsStrictOrderOn
      (fun x hx y hy => (hEq x hx y hy).symm) hB.1, ?_⟩
    intro C hC hBC
    exact hB.2 C (chain_order_agreement hs.toIsStrictOrderOn hEq hC) hBC
  · intro A hA
    apply hT.antichains A
    refine ⟨hA.1, ?_⟩
    intro x hx y hy hne hxy
    exact hA.2 x hx y hy hne ((hEq _ (hA.1 _ hx) _ (hA.1 _ hy)).mp hxy)

/-- **Source:** Jech, Chapter 9, Lemma 9.14, pp.115–116.
**Statement:** A Suslin line exists exactly when a Suslin tree exists.
**Proof:** Use the closed-interval tree for one implication. For the other,
normalize the tree and use the rationally ordered maximal branches.
**Formalization:** Both witnesses have internal carriers; the exact graph
presentation is given separately. -/
theorem suslin_line_iff_suslin_tree (hAC : AxiomOfChoice V) :
    (∃ P : V, ∃ r : V → V → Prop, IsSuslinLineOn r P) ↔
      (∃ T : V, ∃ r : V → V → Prop, IsSuslinTreeOn r T) := by
  constructor
  · rintro ⟨P, r, hP⟩
    obtain ⟨_, T, _, _, hT⟩ := suslin_tree_of_line hAC hP
    exact ⟨T, SuslinIntervalLT r, hT⟩
  · rintro ⟨T, r, hT⟩
    obtain ⟨S, hN, hS⟩ := suslin_tree_normalization hAC hT
    exact suslin_line_of_normal_tree hAC hN hS

/-- **Source:** Jech, Chapter 9, Lemma 9.14, pp.115–116, relation-graph form.
**Statement:** A Suslin line with an internal order graph exists exactly
when a Suslin tree with an internal order graph exists.
**Proof:** Apply the interval-tree construction in one direction and
the branch-order construction followed by graph normalization in
the other.
**Formalization:** Both existence claims quantify over actual set
carriers and internal order graphs. -/
theorem suslin_order_graph_iff_suslin_tree_graph (hAC : AxiomOfChoice V) :
    (∃ P R : V, IsRelationOn R P ∧ IsSuslinLineOn (RelationHolds R) P) ↔
      (∃ T R : V, IsRelationOn R T ∧ IsSuslinTreeOn (RelationHolds R) T) := by
  constructor
  · rintro ⟨P, R, _, hP⟩
    obtain ⟨_, T, _, _, hT⟩ := suslin_tree_of_line hAC hP
    exact ⟨T, relationGraph (SuslinIntervalLT (RelationHolds R)) T, suslinTree_relationGraph hT⟩
  · rintro ⟨T, R, _, hT⟩
    obtain ⟨P, r, hP⟩ := (suslin_line_iff_suslin_tree hAC).mpr ⟨T, RelationHolds R, hT⟩
    obtain ⟨C, S, hs, hC, _, _, _⟩ := suslin_line_complete_noEndpoints hAC hP
    exact ⟨C, S, hs, hC⟩

/-- **Source:** Jech, Chapter 9, concluding paragraph of Lemma 9.14, p.116,
and Chapter 4, Suslin's problem, p.39.
**Statement:** The precise Chapter 4 Suslin hypothesis is equivalent to
the absence of Suslin trees.
**Proof:** Combine the order convention normalization with the
line/tree existence equivalence.
**Formalization:** Choice is explicit for the two constructions. -/
theorem suslinHypothesis_iff_no_suslin_trees (hAC : AxiomOfChoice V) :
    SuslinHypothesis (V := V) ↔ ¬ ∃ T : V, ∃ r : V → V → Prop, IsSuslinTreeOn r T :=
  (suslinHypothesis_iff_no_suslin_lines hAC).trans
    ⟨fun h hT => h ((suslin_line_iff_suslin_tree hAC).mpr hT),
      fun h hL => h ((suslin_line_iff_suslin_tree hAC).mp hL)⟩

end Jech.Chapter09
