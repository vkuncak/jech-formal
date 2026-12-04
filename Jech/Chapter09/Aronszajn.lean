import Jech.Chapter09.RationalLimitSelections

/-!
# An actual Aronszajn tree

## Theorem 9.16 — Aronszajn's construction

There exists a tree of height $\omega_1$ whose levels are at most
countable and whose branches are all at most countable.

Fix the actual bounded choice function from the preceding section.
Transfinite recursion now defines the levels $U_\alpha$ for
$\alpha<\omega_1$. At zero use the singleton empty-node level.
At a successor take all permitted rational appends. At a nonzero
limit take one bounded extension per old-node/rational-bound request.
The tree is the actual union

$$T=\bigcup_{\alpha<\omega_1}U_\alpha,$$

ordered by proper graph inclusion. Each graph has its stated ordinal
domain, and every proper prefix is present. Consequently a node's
tree height is exactly its graph domain, so the selected family
$U_\alpha$ really is the $\alpha$th tree level. Nonemptiness of every
selected level makes the tree height exactly $\omega_1$.

The recursive invariant includes the source extension requirement:

$$\beta<\alpha,\quad x\in U_\beta,\quad q>M(x)
  \quad\Longrightarrow\quad
  \exists y\in U_\alpha\;
  \bigl(x\subseteq y\ \text{and}\ M(y)\leq q\bigr).\tag{9.10}$$

In fact the chosen construction preserves the stronger strict final
bound $M(y)<q$. Every node is a bounded increasing rational sequence.
An uncountable branch would unite to an increasing sequence of rationals
of length $\omega_1$, which the verified Hartogs argument rules out.

<details class="proof" markdown="1">
<summary>Proof that the recursively selected union is an Aronszajn tree</summary>

Ordinal induction applies the initial-, successor-, and limit-level
specification theorems. The recursive rule receives the actual graph
of earlier levels, so its domain is exactly the present ordinal.
At each countable stage all hypotheses of the appropriate specification
theorem are available. This proves simultaneously bounded rational
typing, countability, nonemptiness, prefix closure and the extension
invariant at every level below $\omega_1$.

The union of these levels is then a prefix-closed ordinal sequence
tree. The canonical prefix isomorphism identifies its node heights
with the domains and its levels with the selected families. The
earlier chain-union theorem proves countability of every maximal branch.
No ambient ordinal or external tree supplies the constructed carrier.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, the zero/successor/limit construction in Theorem 9.16.
**Definition:** The level rule reads the ordinal length from the actual earlier-level graph, uses the root at zero, the bounded selected level at a nonzero limit, and all permitted appends at a successor.
**Rationale:** The earlier graph contains precisely the data needed by each source clause.
**Formalization:** This is a total semantic rule on internal sets, whose intended behavior is verified at ordinal histories. -/
noncomputable def aronszajnLevelRule (c H : V) : V := by
  classical
  exact if dom H = empty then sing empty
    else if IsLimitOrdinal (dom H) then rationalLimitLevel c H (dom H)
    else rationalSuccessorLevel (value H (sUnion (dom H))) (sUnion (dom H))

/-- **Source:** Jech, Chapter 9, the transfinite level recursion in Theorem 9.16.
**Definition:** The level at an ordinal is the value of the proved internal ordinal-recursion operation for the specified level rule.
**Rationale:** This simultaneously constructs the actual level sets rather than assuming a family satisfying the intended equations.
**Formalization:** The selector is an internal set parameter; recursive histories are actual function graphs. -/
noncomputable def aronszajnLevel (c a : V) : V := ordinalRecursion (aronszajnLevelRule c) a

/-- **Source:** Jech, Chapter 9, the actual recursive history in Theorem 9.16.
**Statement:** At an ordinal the recursively constructed level is the rule applied to the exact graph of all earlier levels.
**Proof:** Specialize the verified ordinal-recursion equation.
**Formalization:** This identifies the literal internal history graph. -/
theorem aronszajnLevel_equation (c : V) {a : V} (ha : IsOrdinal a) :
    aronszajnLevel c a = aronszajnLevelRule c (graph a (aronszajnLevel c)) :=
  ordinalRecursion_equation (aronszajnLevelRule c) ha

/-- **Source:** Jech, Chapter 9, the initial clause of Theorem 9.16.
**Statement:** The zero level is exactly the singleton containing the empty graph.
**Proof:** The recursive history has empty domain, so the first clause of the rule applies.
**Formalization:** This is equality of actual internal level carriers. -/
theorem aronszajnLevel_zero (c : V) : aronszajnLevel c empty = sing empty := by
  rw [aronszajnLevel_equation c ordinal_empty, aronszajnLevelRule, dom_graph, ite_eq_left rfl]

/-- **Source:** Jech, Chapter 9, the successor clause of Theorem 9.16, p.117.
**Statement:** A successor level is exactly the family of all permitted rational appends to the preceding level.
**Proof:** A successor is nonzero and not a limit, its union is its predecessor, and its earlier-level graph has that predecessor's prescribed value.
**Formalization:** The exact equation retains the source's all-appends successor construction. -/
theorem aronszajnLevel_succ (c : V) {a : V} (ha : IsOrdinal a) :
    aronszajnLevel c (vsucc a) = rationalSuccessorLevel (aronszajnLevel c a) a := by
  have hnlim : ¬ IsLimitOrdinal (vsucc a) := fun h => h.2 a ha rfl
  rw [aronszajnLevel_equation c ha.succ, aronszajnLevelRule, dom_graph,
    ite_eq_right (vsucc_ne_empty a), ite_eq_right hnlim, ha.union_succ,
    value_graph_on (vsucc a) (aronszajnLevel c) (self_mem_vsucc a)]

/-- **Source:** Jech, Chapter 9, the countable-limit clause of Theorem 9.16.
**Statement:** At a nonzero limit the recursive level is exactly the chosen request image from its earlier-level graph.
**Proof:** The nonzero and limit branches of the rule select that expression.
**Formalization:** The equation holds before proving countability and candidate validity, which are supplied by the next induction theorem. -/
theorem aronszajnLevel_limit (c : V) {a : V} (ha : IsLimitOrdinal a) (hne : a ≠ empty) :
    aronszajnLevel c a = rationalLimitLevel c (graph a (aronszajnLevel c)) a := by
  rw [aronszajnLevel_equation c ha.1, aronszajnLevelRule, dom_graph,
    ite_eq_right hne, ite_eq_left ha]

/-- **Source:** Jech, Chapter 9, the complete induction invariant of Theorem 9.16 and (9.10).
**Statement:** Every recursively constructed level below omega one satisfies the full bounded-rational, countability, nonemptiness, prefix and extension specification.
**Proof:** Ordinal induction applies the proved initial, successor and countable-limit level constructions, using the exact recursion equations.
**Formalization:** This verifies the constructed internal family; it is not an existence premise on a proposed tree.
**Axiom note:** AC is explicit in limit-node selections and in the countable-union estimate. -/
theorem aronszajnLevel_spec (hAC : AxiomOfChoice V) {c : V}
    (hc : IsChoiceFunction c rationalSequenceChoiceFamily) :
    ∀ a, a ∈ˢ hartogs omega →
      IsRationalLevelAt (aronszajnLevel c) (aronszajnLevel c a) a := by
  classical
  have hall : ∀ a, IsOrdinal a → a ∈ˢ hartogs omega →
      IsRationalLevelAt (aronszajnLevel c) (aronszajnLevel c a) a := by
    apply ordinal_induction
    intro a ha ih haω
    have hprev : ∀ b, b ∈ˢ a →
        IsRationalLevelAt (aronszajnLevel c) (aronszajnLevel c b) b :=
      fun b hb => ih b hb ((hartogs_ordinal omega).transitive a b haω hb)
    by_cases he : a = empty
    · subst a
      rw [aronszajnLevel_zero]
      exact rationalLevel_zero _
    by_cases hlim : IsLimitOrdinal a
    · rw [aronszajnLevel_limit c hlim he]
      exact rationalLimitLevel_spec hAC hc hlim haω he hprev
    · have hsucc : a = vsucc (sUnion a) := by
        rcases ha.eq_union_or_succ_union with h | h
        · exact (hlim (ha.limit_iff_union_eq.mpr h.symm)).elim
        · exact h
      have hu : IsOrdinal (sUnion a) := ordinal_union (fun b hb => ha.mem hb)
      have hprev' : ∀ b, b ∈ˢ vsucc (sUnion a) →
          IsRationalLevelAt (aronszajnLevel c) (aronszajnLevel c b) b :=
        fun b hb => hprev b (hsucc.symm ▸ hb)
      have hstep := rationalSuccessorLevel_spec hu hprev'
      rw [← aronszajnLevel_succ c hu, ← hsucc] at hstep
      exact hstep
  exact fun a ha => hall a ((hartogs_ordinal omega).mem ha) ha

/-- **Source:** Jech, Chapter 9, the final node carrier in Theorem 9.16.
**Definition:** The tree from a fixed selector is the actual union of its recursively constructed levels below omega one.
**Rationale:** The source's level construction must yield a single internal set of nodes.
**Formalization:** This is the earlier-level union at the actual Hartogs ordinal. -/
noncomputable def aronszajnTreeFromChoice (c : V) : V :=
  earlierRationalTree (aronszajnLevel c) (hartogs omega)

/-- **Source:** Jech, Chapter 9, the verified tree and extension structure in Theorem 9.16.
**Statement:** The constructed node union is a rational extension tree below omega one.
**Proof:** Apply the earlier-union theorem to the completed level induction.
**Formalization:** This supplies the prefix-closed actual sequence-tree interface used for heights, branches and levels. -/
theorem aronszajnTreeFromChoice_extensionTree (hAC : AxiomOfChoice V) {c : V}
    (hc : IsChoiceFunction c rationalSequenceChoiceFamily) :
    IsRationalExtensionTree (aronszajnTreeFromChoice c) (hartogs omega) :=
  earlierRationalTree_extensionTree (hartogs_ordinal omega) (aronszajnLevel_spec hAC hc)

/-- **Source:** Jech, Chapter 9, identification of the constructed levels in Theorem 9.16.
**Statement:** At every index below omega one, the actual tree level equals the selected recursive level exactly.
**Proof:** Node height is its graph domain; the earlier-union membership theorem identifies its selected level by that domain, and every selected node belongs to the union.
**Formalization:** This is equality of internal carriers, not merely equal cardinalities. -/
theorem aronszajnTreeFromChoice_level (hAC : AxiomOfChoice V) {c a : V}
    (hc : IsChoiceFunction c rationalSequenceChoiceFamily) (ha : a ∈ˢ hartogs omega) :
    treeLevel TreeSequenceLT (aronszajnTreeFromChoice c) a = aronszajnLevel c a := by
  have hT := (aronszajnTreeFromChoice_extensionTree hAC hc).sequenceTree
  apply ext
  intro s
  constructor
  · intro hs
    have h := mem_treeLevel.mp hs
    have hd : dom s = a := (hT.nodeHeight h.1).symm.trans h.2
    have hn := earlierRationalTree_node (aronszajnLevel_spec hAC hc) h.1
    exact hd ▸ hn.2.1
  · intro hs
    have hsT : s ∈ˢ aronszajnTreeFromChoice c := mem_sUnion.mpr
      ⟨aronszajnLevel c a, mem_image.mpr ⟨a, ha, rfl⟩, hs⟩
    have hnode := (mem_rationalTreeSequences.mp ((aronszajnLevel_spec hAC hc a ha).nodes s hs)).1
    exact mem_treeLevel.mpr ⟨hsT, (hT.nodeHeight hsT).trans hnode.function.2.1⟩

/-- **Source:** Jech, Chapter 9, exact height in Theorem 9.16.
**Statement:** The constructed tree has height exactly omega one.
**Proof:** All node domains are smaller, while nonemptiness of every selected level realizes every smaller ordinal as an actual node height.
**Formalization:** The height is the established internal tree-height ordinal. -/
theorem aronszajnTreeFromChoice_height (hAC : AxiomOfChoice V) {c : V}
    (hc : IsChoiceFunction c rationalSequenceChoiceFamily) :
    treeHeight TreeSequenceLT (aronszajnTreeFromChoice c) = hartogs omega := by
  have hT := (aronszajnTreeFromChoice_extensionTree hAC hc).sequenceTree
  apply ext
  intro a
  rw [mem_treeHeight_iff hT.isTree]
  constructor
  · rintro ⟨s, hs, he⟩
    exact ((hT.nodeHeight hs).symm.trans he) ▸ (hT.functions s hs).1
  · intro ha
    obtain ⟨s, hs⟩ := (aronszajnLevel_spec hAC hc a ha).inhabited
    have hslevel : s ∈ˢ treeLevel TreeSequenceLT (aronszajnTreeFromChoice c) a :=
      (aronszajnTreeFromChoice_level hAC hc ha).symm ▸ hs
    exact ⟨s, (mem_treeLevel.mp hslevel).1, (mem_treeLevel.mp hslevel).2⟩

/-- **Source:** Jech, Chapter 9, all three Aronszajn requirements in Theorem 9.16.
**Statement:** The tree constructed from the fixed valid choice graph is an Aronszajn tree.
**Proof:** Its exact height and countable levels follow from the level induction; the rational-sequence union obstruction makes every maximal branch at most countable.
**Formalization:** The actual carrier, strict graph-inclusion relation, levels and maximal branches all use the existing internal tree definitions.
**Axiom note:** The displayed AC hypothesis supports the construction, not an added Aronszajn-tree existence assumption. -/
theorem aronszajnTreeFromChoice_isAronszajn (hAC : AxiomOfChoice V) {c : V}
    (hc : IsChoiceFunction c rationalSequenceChoiceFamily) :
    IsAronszajnTreeOn TreeSequenceLT (aronszajnTreeFromChoice c) := by
  classical
  have hE := aronszajnTreeFromChoice_extensionTree hAC hc
  have hT := hE.sequenceTree
  have hheight := aronszajnTreeFromChoice_height hAC hc
  refine ⟨hT.isTree, hheight, ?_, ?_⟩
  · intro a
    by_cases ha : a ∈ˢ hartogs omega
    · rw [aronszajnTreeFromChoice_level hAC hc ha]
      exact (aronszajnLevel_spec hAC hc a ha).countable
    · have he : treeLevel TreeSequenceLT (aronszajnTreeFromChoice c) a = empty := by
        apply ext
        intro s
        constructor
        · intro hs
          have hh := mem_treeLevel.mp hs
          have hd : dom s = a := (hT.nodeHeight hh.1).symm.trans hh.2
          exact (ha (hd ▸ (hT.functions s hh.1).1)).elim
        · exact fun hs => (not_mem_empty s hs).elim
      rw [he]
      exact Or.inl empty_finiteSet
  · exact rationalSequenceTree_branches_countable hT hheight
      (fun s hs => (mem_rationalTreeSequences.mp (hE.nodes s hs).2).1)

/-- **Source:** Jech, Chapter 9, a fixed witness for the construction in Theorem 9.16.
**Definition:** Fix one actual graph from the nonempty collection of selectors supplied by the explicit AC proof.
**Rationale:** Naming one selector makes the final constructed tree and its later maps definite.
**Formalization:** This metalevel naming chooses one already proved internal set witness; the set-theoretic simultaneous selections are provided by AC. -/
noncomputable def aronszajnChoice (hAC : AxiomOfChoice V) : V :=
  Classical.choose (rationalSequenceChoice_exists hAC)

/-- **Source:** Jech, Chapter 9, the fixed bounded selector for Theorem 9.16.
**Statement:** The named selector is an actual choice function on the stipulated nonempty candidate families.
**Proof:** Read the specification of the existential witness used in its definition.
**Formalization:** No additional choice principle is introduced. -/
theorem aronszajnChoice_spec (hAC : AxiomOfChoice V) :
    IsChoiceFunction (aronszajnChoice hAC) rationalSequenceChoiceFamily :=
  Classical.choose_spec (rationalSequenceChoice_exists hAC)

/-- **Source:** Jech, Chapter 9, the constructed tree of Theorem 9.16.
**Definition:** The named Aronszajn tree is the verified level union for the fixed selector obtained from the explicit AC hypothesis.
**Rationale:** Later exercises can refer to the actual constructed object rather than a fresh existence witness.
**Formalization:** This is an internal set of rational-sequence graphs. -/
noncomputable def aronszajnTree (hAC : AxiomOfChoice V) : V :=
  aronszajnTreeFromChoice (aronszajnChoice hAC)

/-- **Source:** Jech, Chapter 9, Theorem 9.16, pp.116–117.
**Statement:** The named rational-sequence construction is an Aronszajn tree.
**Proof:** Apply the verified tree theorem to the specified actual selector.
**Formalization:** Height, countable levels and countable maximal branches are all proved for this literal carrier. -/
theorem aronszajnTree_isAronszajn (hAC : AxiomOfChoice V) :
    IsAronszajnTreeOn TreeSequenceLT (aronszajnTree hAC) :=
  aronszajnTreeFromChoice_isAronszajn hAC (aronszajnChoice_spec hAC)

/-- **Source:** Jech, Chapter 9, Theorem 9.16 (Aronszajn), pp.116–117.
**Statement:** There exists an Aronszajn tree.
**Proof:** The named internal rational-sequence tree is a verified witness.
**Formalization:** The strict relation is proper inclusion of actual function graphs; explicit AC is the construction hypothesis. -/
theorem theorem_9_16 (hAC : AxiomOfChoice V) :
    ∃ T : V, IsAronszajnTreeOn TreeSequenceLT T :=
  ⟨aronszajnTree hAC, aronszajnTree_isAronszajn hAC⟩

/-- **Source:** Jech, Chapter 9, equation (9.10), p.116.
**Statement:** Every node on a lower constructed level extends to every prescribed higher level below omega one under any rational strictly above its real supremum, with final supremum no greater than that rational.
**Proof:** Convert the strict supremum bound to a rational gap, apply the verified level extension invariant, and weaken the resulting strict upper bound to non-strict comparison.
**Formalization:** The displayed extension is a literal graph inclusion between actual selected nodes. -/
theorem equation_9_10 (hAC : AxiomOfChoice V) {a b x q : V}
    (ha : a ∈ˢ hartogs omega) (hb : b ∈ˢ a)
    (hx : x ∈ˢ aronszajnLevel (aronszajnChoice hAC) b)
    (hq : q ∈ˢ rationalOrdinalSet) (hbound : CutLT (rationalSequenceSup x) (rationalOrdinalReal q)) :
    ∃ y, y ∈ˢ aronszajnLevel (aronszajnChoice hAC) a ∧ x ⊆ˢ y ∧
      rationalSequenceSup y ⊆ˢ rationalOrdinalReal q := by
  have hc := aronszajnChoice_spec hAC
  have hbω := (hartogs_ordinal omega).transitive a b ha hb
  have hxs := (aronszajnLevel_spec hAC hc b hbω).nodes x hx
  have hgap := (rationalSequenceGap_iff_sup_lt hxs hq).mpr hbound
  obtain ⟨y, hy, hxy, hyq⟩ := (aronszajnLevel_spec hAC hc a ha).extension b hb x hx q hgap
  exact ⟨y, hy, hxy, (rationalSequenceSup_lt_of_gap
    (mem_rationalTreeSequences.mp ((aronszajnLevel_spec hAC hc a ha).nodes y hy)).1 hyq).1⟩

end Jech.Chapter09
