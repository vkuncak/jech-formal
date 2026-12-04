import Jech.Chapter09.RationalSupremumCandidates
import Jech.Chapter09.SpecializingTrees

/-!
# Constructing a special Aronszajn tree

The source's refinement after Theorem 9.16 asks for more than the
real-valued map of Exercise 9.8. It asks for an Aronszajn tree with a
strictly increasing map into the **rationals**. Such a tree is called
**special**. Exercise 9.9 identifies this condition with a countable
cover by antichains.

We now construct the stronger example. Use the same actual level
recursion as before, with a choice function that prefers a candidate
having rational supremum whenever such a candidate is available.
The preceding branch construction proves availability at every limit
request. The root has supremum zero, and every successor node has its
last rational entry as its exact supremum. Thus every node of the
new tree has rational supremum.

The rational label is recovered canonically from the real supremum.
The corresponding graph is strictly order-preserving because a proper
extension strictly increases the real supremum, and the rational-real
embedding reflects strict order. All original Aronszajn requirements
hold by the theorem already proved for every valid choice function.

<details class="proof" markdown="1">
<summary>The preferred selector and its verified specialization</summary>

For each nonempty subset of the fixed node-graph bound, select a
rational-supremum member if one exists, and otherwise select any member.
This is a single bounded use of the explicit Axiom of Choice. The
result remains a choice function on the same domain as the original
recursion.

At a nonzero limit level, every selected node comes from an old-node
and rational-bound request. The refined branch theorem supplies a
rational-supremum member of that exact candidate family, so the
preference applies. The zero and successor cases use the direct
supremum calculations. This proves the invariant for every level and
therefore for their actual union.

Separation in the rational carrier recovers the unique rational whose
real image is the node supremum. Replacement produces the internal
label graph. Its typing and strict order law are both verified, giving
the claimed special tree rather than merely a real specialization.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, the more careful choices in the special-Aronszajn refinement, p.117.
**Definition:** A rational-supremum selector is a choice function on the fixed candidate-family bound which chooses a rational-supremum member whenever one exists.
**Rationale:** The original recursion can use this selector unchanged, while the refined existence theorem ensures its preference is available at every limit request.
**Formalization:** The preference is asserted for the values of an actual internal choice graph. -/
def IsRationalSupremumChoice (c : V) : Prop :=
  IsChoiceFunction c rationalSequenceChoiceFamily ∧
    ∀ C, C ∈ˢ rationalSequenceChoiceFamily →
      (∃ s, s ∈ˢ C ∧ HasRationalSupremum s) → HasRationalSupremum (value c C)

/-- **Source:** Jech, Chapter 9, the rational-supremum selection in the special-Aronszajn refinement.
**Statement:** Explicit Choice supplies an actual selector with the stated rational-supremum preference.
**Proof:** Select into the common graph bound using the relation which requires candidate membership and the preference whenever it is applicable.
**Formalization:** One bounded internal function graph makes all simultaneous choices.
**Axiom note:** The displayed AC hypothesis is used in the bounded selection theorem. -/
theorem rationalSupremumChoice_exists (hAC : AxiomOfChoice V) :
    ∃ c : V, IsRationalSupremumChoice c := by
  classical
  let R := fun C s : V => s ∈ˢ C ∧
    ((∃ t, t ∈ˢ C ∧ HasRationalSupremum t) → HasRationalSupremum s)
  have hserial : ∀ C, C ∈ˢ rationalSequenceChoiceFamily →
      ∃ s, s ∈ˢ rationalSequenceGraphBound ∧ R C s := by
    intro C hC
    have h := mem_sep.mp hC
    by_cases hp : ∃ s, s ∈ˢ C ∧ HasRationalSupremum s
    · obtain ⟨s, hs, hsup⟩ := hp
      exact ⟨s, mem_power.mp h.1 s hs, hs, fun _ => hsup⟩
    · obtain ⟨s, hs⟩ := h.2
      exact ⟨s, mem_power.mp h.1 s hs, hs, fun h' => (hp h').elim⟩
  obtain ⟨c, hc, hselect⟩ := hAC.select rationalSequenceChoiceFamily rationalSequenceGraphBound R hserial
  exact ⟨c, ⟨hc.1, hc.2.1, fun C hC => (hselect C hC).1⟩,
    fun C hC => (hselect C hC).2⟩

/-- **Source:** Jech, Chapter 9, the fixed selector for the special-Aronszajn construction.
**Definition:** Fix a selector witnessing the proved preferred-selection theorem under explicit AC.
**Rationale:** It is a single set parameter for the already constructed ordinal recursion.
**Formalization:** Metalevel witness naming follows an internal existence proof and introduces no new set-theoretic assumption. -/
noncomputable def specialAronszajnChoice (hAC : AxiomOfChoice V) : V :=
  Classical.choose (rationalSupremumChoice_exists hAC)

/-- **Source:** Jech, Chapter 9, validity of the fixed preferred selector.
**Statement:** The specified selector is an actual choice function and has the required preference.
**Proof:** Read the witness specification of the bounded existence theorem.
**Formalization:** This is the exact predicate consumed by the subsequent level argument. -/
theorem specialAronszajnChoice_spec (hAC : AxiomOfChoice V) :
    IsRationalSupremumChoice (specialAronszajnChoice hAC) :=
  Classical.choose_spec (rationalSupremumChoice_exists hAC)

/-- **Source:** Jech, Chapter 9, the rational-supremum invariant in the refinement after Theorem 9.16.
**Statement:** Every node at every countable level of the recursion driven by a preferred selector has rational supremum.
**Proof:** The root has supremum zero, an appended node has its last entry as supremum, and every limit request has a rational-supremum candidate which the selector is required to prefer.
**Formalization:** This verifies the existing recursive level sets, without postulating a new family satisfying the desired invariant.
**Axiom note:** The limit candidate theorem and level specification use explicit AC. -/
theorem aronszajnLevel_rationalSupremum (hAC : AxiomOfChoice V) {c a s : V}
    (hc : IsRationalSupremumChoice c) (haω : a ∈ˢ hartogs omega)
    (hs : s ∈ˢ aronszajnLevel c a) : HasRationalSupremum s := by
  classical
  have ha := (hartogs_ordinal omega).mem haω
  by_cases he : a = empty
  · subst a
    rw [aronszajnLevel_zero] at hs
    have h := mem_sing.mp hs
    subst s
    exact empty_hasRationalSupremum
  by_cases hlim : IsLimitOrdinal a
  · rw [aronszajnLevel_limit c hlim he] at hs
    obtain ⟨x, hx, q, hq, rfl⟩ := mem_rationalLimitLevel.mp hs
    rw [ran_graph_eq_image] at hx
    obtain ⟨y, hy, hyp⟩ := rationalLimitCandidates_hasRationalSupremum hAC hc.1 hlim haω hx hq
    apply hc.2 _ ?_ ⟨y, hy, hyp⟩
    apply mem_sep.mpr
    refine ⟨mem_power.mpr ?_, y, hy⟩
    exact Subset.trans sep_subset
      (rationalTreeSequences_subset_graphBound ((hartogs_ordinal omega).subset_of_mem haω))
  · have hsucc : a = vsucc (sUnion a) := by
      rcases ha.eq_union_or_succ_union with h | h
      · exact (hlim (ha.limit_iff_union_eq.mpr h.symm)).elim
      · exact h
    have hu : IsOrdinal (sUnion a) := ordinal_union (fun b hb => ha.mem hb)
    have huω : sUnion a ∈ˢ hartogs omega := (hartogs_ordinal omega).transitive a (sUnion a) haω
      ((congrArg (fun b : V => sUnion a ∈ˢ b) hsucc.symm).mp (self_mem_vsucc (sUnion a)))
    rw [hsucc, aronszajnLevel_succ c hu] at hs
    obtain ⟨x, hx, q, hq, rfl⟩ := mem_rationalSuccessorLevel.mp hs
    exact append_hasRationalSupremum
      (mem_rationalTreeSequences.mp ((aronszajnLevel_spec hAC hc.1 _ huω).nodes x hx)).1 hq

/-- **Source:** Jech, Chapter 9, the actual special-Aronszajn example after Theorem 9.16.
**Definition:** The special tree is the union of the original level recursion driven by the fixed rational-supremum selector.
**Rationale:** Its original Aronszajn properties and its extra label invariant have separately verified dependencies.
**Formalization:** The carrier is an actual internal set of rational function graphs. -/
noncomputable def specialAronszajnTree (hAC : AxiomOfChoice V) : V :=
  aronszajnTreeFromChoice (specialAronszajnChoice hAC)

/-- **Source:** Jech, Chapter 9, node labels in the special-Aronszajn example.
**Statement:** Every node of the specified special tree has rational supremum.
**Proof:** Earlier-union membership identifies its exact recursive level; apply the verified rational-supremum invariant there.
**Formalization:** The predicate holds for every member of the actual named node carrier. -/
theorem specialAronszajnTree_rationalSupremum (hAC : AxiomOfChoice V) {s : V}
    (hs : s ∈ˢ specialAronszajnTree hAC) : HasRationalSupremum s := by
  have hc := specialAronszajnChoice_spec hAC
  have hn := earlierRationalTree_node (aronszajnLevel_spec hAC hc.1) hs
  exact aronszajnLevel_rationalSupremum hAC hc hn.1 hn.2.1

/-- **Source:** Jech, Chapter 9, the rational specialization in the special-Aronszajn refinement.
**Definition:** Label every constructed node by the unique rational whose real image equals its supremum.
**Rationale:** Strict increase of real suprema will become strict increase of these rational labels.
**Formalization:** Replacement gives an actual internal label graph with the specified tree as domain. -/
noncomputable def specialAronszajnMap (hAC : AxiomOfChoice V) : V :=
  graph (specialAronszajnTree hAC) rationalSupremumValue

/-- **Source:** Jech, Chapter 9, the strict rational-valued map asserted after Theorem 9.16, p.117.
**Statement:** The specified label graph maps the actual constructed tree into the rationals and strictly preserves the tree order.
**Proof:** Rational-supremum recovery proves typing; proper extension strictly increases the real suprema, and the rational-real embedding reflects that comparison.
**Formalization:** Function typing and strict order preservation are both proved for the internal graph. -/
theorem specialAronszajnMap_orderPreserving (hAC : AxiomOfChoice V) :
    OrderPreserving TreeSequenceLT TreeRationalLT (specialAronszajnTree hAC)
      rationalOrdinalSet (specialAronszajnMap hAC) := by
  have hspec := fun s hs => rationalSupremumValue_spec (specialAronszajnTree_rationalSupremum hAC (s := s) hs)
  have hT := aronszajnTreeFromChoice_extensionTree hAC (specialAronszajnChoice_spec hAC).1
  refine ⟨graph_isFunctionFrom (fun s hs => (hspec s hs).1), ?_⟩
  intro s hs t ht hst
  rw [show value (specialAronszajnMap hAC) s = rationalSupremumValue s from value_graph_on _ _ hs,
    show value (specialAronszajnMap hAC) t = rationalSupremumValue t from value_graph_on _ _ ht]
  have hlt := rationalSequenceSup_strict_extension
    (mem_rationalTreeSequences.mp (hT.nodes s hs).2).1
    (mem_rationalTreeSequences.mp (hT.nodes t ht).2).1 hst
  rw [(hspec s hs).2, (hspec t ht).2] at hlt
  exact (treeRationalReal_lt_iff (hspec s hs).1 (hspec t ht).1).mp hlt

/-- **Source:** Jech, Chapter 9, the special-Aronszajn construction after Theorem 9.16, p.117.
**Statement:** The specified internal node carrier is a special Aronszajn tree under strict graph inclusion.
**Proof:** The original construction theorem applies to its valid selector, and the verified rational label graph supplies the specialization.
**Formalization:** Both the Aronszajn and specialization clauses are proved for the same actual carrier and relation.
**Axiom note:** The entire construction has the explicit AC hypothesis. -/
theorem specialAronszajnTree_isSpecial (hAC : AxiomOfChoice V) :
    IsSpecialAronszajnTreeOn TreeSequenceLT (specialAronszajnTree hAC) :=
  ⟨aronszajnTreeFromChoice_isAronszajn hAC (specialAronszajnChoice_spec hAC).1,
    specialAronszajnMap hAC, specialAronszajnMap_orderPreserving hAC⟩

/-- **Source:** Jech, Chapter 9, the unnumbered special-Aronszajn existence assertion after Theorem 9.16, p.117.
**Statement:** Under explicit Choice there exists an actual special Aronszajn tree.
**Proof:** Use the specified recursively constructed carrier and its proved rational specialization.
**Formalization:** This strengthens the Aronszajn existence theorem; it is not inferred from the weaker real-valued map of Exercise 9.8.
**Axiom note:** The stated AC hypothesis accounts for every simultaneous selection in the construction. -/
theorem special_aronszajn_exists (hAC : AxiomOfChoice V) :
    ∃ T : V, IsSpecialAronszajnTreeOn TreeSequenceLT T :=
  ⟨specialAronszajnTree hAC, specialAronszajnTree_isSpecial hAC⟩

end Jech.Chapter09
