import Jech.Chapter09.RationalLevelSelections

/-!
# One countable level at a limit stage

The bounded branch theorem gives many possible new nodes. Taking every
possible branch could make a level uncountable, so the source construction
takes one extension for each old-node/rational-bound request instead.
This section makes that selection precise.

Every node of length below $\omega_1$ is a subset of the fixed internal
set $\omega_1\times\mathbb Q$. Hence all candidate nodes lie in its
power set, and every nonempty candidate family is an input to one
actual choice function on nonempty subsets of that graph bound. The
chosen function will be a fixed parameter of the ordinal recursion.

For a request $(x,q)$, the candidate set consists exactly of those
bounded sequences $y$ of the new limit length which extend $x$, retain
a gap below $q$, and have the prescribed shorter prefixes in the old
levels. The limit-branch theorem proves this set nonempty. Since the
request set is at most countable, its image under the choice operation
is at most countable, independently of how many different candidates
there were for one request.

<details class="proof" markdown="1">
<summary>Countability and preservation of the full level specification</summary>

The union of earlier levels is countable because the new ordinal is
countable and each earlier level is countable. Its product with the
rationals is countable, and the request set is a subset of that product.
Every selected value belongs to its actual candidate set, so exact
length, boundedness and all prefix conditions follow from candidate
membership. The request consisting of a given old node and its desired
bound is present, and its selected value witnesses the extension
condition. Any earlier nonempty level supplies one such request, proving
that the new level is nonempty too.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, the bounded selections in Theorem 9.16, p.117.
**Definition:** The common node-graph bound is the power set of omega one times the rational carrier.
**Rationale:** All candidate nodes at all construction stages must lie in one actual set before a common selector is chosen.
**Formalization:** No set of arbitrary external sequences is used. -/
noncomputable def rationalSequenceGraphBound : V :=
  power (prod (hartogs omega) rationalOrdinalSet)

/-- **Source:** Jech, Chapter 9, bounded node graphs in Theorem 9.16.
**Statement:** Every bounded rational candidate with domain contained in omega one lies in the common graph bound.
**Proof:** Its function graph lies in the product of its domain and the rationals, hence in the larger product.
**Formalization:** The graph containment and power-set membership are internal. -/
theorem rationalTreeSequences_subset_graphBound {a : V}
    (ha : a ⊆ˢ hartogs (omega : V)) : rationalTreeSequences a ⊆ˢ rationalSequenceGraphBound := by
  intro s hs
  have hf := (mem_rationalTreeSequences.mp hs).1.function
  apply mem_power.mpr
  intro p hp
  obtain ⟨i, hi, q, hq, rfl⟩ := mem_prod.mp (function_subset_prod hf p hp)
  exact kpair_mem_prod.mpr ⟨ha i hi, hq⟩

/-- **Source:** Jech, Chapter 9, simultaneous bounded selections at limit stages of Theorem 9.16.
**Definition:** The selector's domain is the internal family of all nonempty subsets of the common graph bound.
**Rationale:** Every successful extension request will yield one member of this family.
**Formalization:** Separation is taken inside the power set of an already constructed internal bound. -/
noncomputable def rationalSequenceChoiceFamily : V :=
  sep (power rationalSequenceGraphBound) (fun C => ∃ s, s ∈ˢ C)

/-- **Source:** Jech, Chapter 9, the choices of limit branches in Theorem 9.16.
**Statement:** Explicit Choice supplies one actual choice function on the fixed family of nonempty candidate collections.
**Proof:** The separated family excludes the empty set, so the stated internal AC principle applies directly.
**Formalization:** The selected object is a function graph with precisely the required choice domain.
**Axiom note:** This theorem consumes the displayed AC hypothesis. -/
theorem rationalSequenceChoice_exists (hAC : AxiomOfChoice V) :
    ∃ c, IsChoiceFunction c (rationalSequenceChoiceFamily : V) := by
  apply hAC
  intro he
  obtain ⟨s, hs⟩ := (mem_sep.mp he).2
  exact not_mem_empty s hs

/-- **Source:** Jech, Chapter 9, application of the fixed selector in Theorem 9.16.
**Statement:** The selector chooses an actual member of every nonempty bounded candidate family.
**Proof:** The subset and nonempty hypotheses put that family in its exact choice-function domain.
**Formalization:** Evaluates the internal choice graph, rather than using a new metalevel selection. -/
theorem rationalSequenceChoice_mem {c C : V}
    (hc : IsChoiceFunction c rationalSequenceChoiceFamily)
    (hC : C ⊆ˢ rationalSequenceGraphBound) (hne : ∃ s, s ∈ˢ C) : value c C ∈ˢ C :=
  hc.2.2 C (mem_sep.mpr ⟨mem_power.mpr hC, hne⟩)

/-- **Source:** Jech, Chapter 9, the branch selected for each node and rational bound in Theorem 9.16.
**Definition:** A request's candidates are exactly the bounded graphs of the proposed limit length which extend its old node, retain its rational gap, and have all proper prefixes in the indicated old levels.
**Rationale:** Candidate membership records every property the selected branch must satisfy.
**Formalization:** The level history is the actual graph H and the candidate family is separated inside a bounded function-space level. -/
noncomputable def rationalLimitCandidates (H a x q : V) : V :=
  sep (rationalTreeSequences a) (fun y => x ⊆ˢ y ∧ HasRationalSequenceGap y q ∧
    ∀ b, b ∈ˢ a → restrict y b ∈ˢ value H b)

/-- **Source:** Jech, Chapter 9, limit-extension requests in Theorem 9.16.
**Definition:** Requests are old nodes paired with rationals strictly above their supremum, represented by the equivalent gap predicate.
**Rationale:** There are at most countably many requests at a countable limit stage.
**Formalization:** The old carrier is the union of the range of the actual level-history graph. -/
noncomputable def rationalLimitRequests (H : V) : V :=
  sep (prod (sUnion (ran H)) rationalOrdinalSet)
    (fun p => HasRationalSequenceGap (pairFirst p) (pairSecond p))

/-- **Source:** Jech, Chapter 9, the selected limit level in Theorem 9.16.
**Definition:** The limit level is the image of the request set under selection from its exact candidate family.
**Rationale:** One selected graph per countably many requests keeps the new level countable.
**Formalization:** Both the request-to-candidate assignment and its selected-value image are internal Replacement constructions. -/
noncomputable def rationalLimitLevel (c H a : V) : V :=
  image (fun p => value c (rationalLimitCandidates H a (pairFirst p) (pairSecond p)))
    (rationalLimitRequests H)

/-- **Source:** Jech, Chapter 9, selected limit-level membership in Theorem 9.16.
**Statement:** A selected limit node is exactly the selector's value for some old-node/rational-gap request.
**Proof:** Unpack the actual request pair and its image under the choice evaluation.
**Formalization:** Rational membership of the second coordinate follows from its gap witness. -/
theorem mem_rationalLimitLevel {c H a t : V} :
    t ∈ˢ rationalLimitLevel c H a ↔
      ∃ s, s ∈ˢ sUnion (ran H) ∧ ∃ q, HasRationalSequenceGap s q ∧
        t = value c (rationalLimitCandidates H a s q) := by
  constructor
  · intro ht
    obtain ⟨p, hp, he⟩ := mem_image.mp ht
    have hpp := mem_sep.mp hp
    obtain ⟨s, hs, q, _, rfl⟩ := mem_prod.mp hpp.1
    rw [pairFirst_kpair, pairSecond_kpair] at he
    have hq : HasRationalSequenceGap s q := by
      simpa only [pairFirst_kpair, pairSecond_kpair] using hpp.2
    exact ⟨s, hs, q, hq, he⟩
  · rintro ⟨s, hs, q, hq, rfl⟩
    refine mem_image.mpr ⟨kpair s q, mem_sep.mpr ⟨kpair_mem_prod.mpr ⟨hs, hq.1⟩, ?_⟩, ?_⟩
    · simpa only [pairFirst_kpair, pairSecond_kpair] using hq
    · rw [pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 9, existence of each requested limit branch in Theorem 9.16.
**Statement:** At a countable limit, every old-node/gap request has a nonempty candidate family with the exact old-level prefix conditions.
**Proof:** Apply the checked bounded limit-extension theorem to the earlier-level union; identify every resulting prefix's level by its exact graph domain.
**Formalization:** This discharges existence before the internal choice graph is evaluated.
**Axiom note:** The finite-stage branch recursion uses explicit AC. -/
theorem rationalLimitCandidates_nonempty (hAC : AxiomOfChoice V)
    {F : V → V} {a x q : V} (ha : IsLimitOrdinal a) (haω : a ∈ˢ hartogs omega)
    (hprev : ∀ b, b ∈ˢ a → IsRationalLevelAt F (F b) b)
    (hx : x ∈ˢ earlierRationalTree F a) (hq : HasRationalSequenceGap x q) :
    ∃ y, y ∈ˢ rationalLimitCandidates (graph a F) a x q := by
  have hT := earlierRationalTree_extensionTree ha.1 hprev
  have hcount : AtMostCountable a := atMostCountable_iff_cardinalLE_omega.mpr (mem_hartogs_iff.mp haω).2
  obtain ⟨y, hy, hxy, hyq, hp⟩ := rational_limit_extension hAC hT ha hcount hx hq
  refine ⟨y, mem_sep.mpr ⟨hy, hxy, hyq, ?_⟩⟩
  intro b hb
  rw [value_graph_on a F hb]
  have hnode := earlierRationalTree_node hprev (hp b hb)
  have hys := (mem_rationalTreeSequences.mp hy).1
  have hd : dom (restrict y b) = b :=
    dom_restrict_eq_of_subset (hys.function.2.1.symm ▸ ha.1.subset_of_mem hb)
  rw [hd] at hnode
  exact hnode.2.1

/-- **Source:** Jech, Chapter 9, the verified branch selection at a limit stage in Theorem 9.16.
**Statement:** The fixed selector's value satisfies the complete candidate specification for every old-node/gap request at a countable limit.
**Proof:** Candidate graphs lie in the fixed graph bound and the candidate family is nonempty; apply the choice-function membership law.
**Formalization:** The selected value is an actual internal graph with all requested properties.
**Axiom note:** Existence of each candidate branch uses the explicit AC hypothesis; simultaneous selections are recorded by the supplied choice graph. -/
theorem rationalLimitChoice_spec (hAC : AxiomOfChoice V)
    {c : V} (hc : IsChoiceFunction c rationalSequenceChoiceFamily)
    {F : V → V} {a x q : V} (ha : IsLimitOrdinal a) (haω : a ∈ˢ hartogs omega)
    (hprev : ∀ b, b ∈ˢ a → IsRationalLevelAt F (F b) b)
    (hx : x ∈ˢ earlierRationalTree F a) (hq : HasRationalSequenceGap x q) :
    value c (rationalLimitCandidates (graph a F) a x q) ∈ˢ
      rationalLimitCandidates (graph a F) a x q := by
  apply rationalSequenceChoice_mem hc
  · exact Subset.trans sep_subset
      (rationalTreeSequences_subset_graphBound ((hartogs_ordinal omega).subset_of_mem haω))
  · exact rationalLimitCandidates_nonempty hAC ha haω hprev hx hq

/-- **Source:** Jech, Chapter 9, the limit-level induction step of Theorem 9.16 and (9.10).
**Statement:** The selected level at a nonzero countable limit satisfies all the required level invariants.
**Proof:** The countable request image gives countability; exact candidate membership gives the node and prefix laws; each earlier node and desired gap form a request witnessing extension and nonemptiness.
**Formalization:** The conclusion is about the actual image under the fixed internal choice graph, rather than an unspecified countable collection.
**Axiom note:** The countable old-level union and bounded limit constructions use explicit AC. -/
theorem rationalLimitLevel_spec (hAC : AxiomOfChoice V)
    {c : V} (hc : IsChoiceFunction c rationalSequenceChoiceFamily)
    {F : V → V} {a : V} (ha : IsLimitOrdinal a) (haω : a ∈ˢ hartogs omega)
    (hne : a ≠ empty) (hprev : ∀ b, b ∈ˢ a → IsRationalLevelAt F (F b) b) :
    IsRationalLevelAt F (rationalLimitLevel c (graph a F) a) a := by
  have hcount : AtMostCountable a := atMostCountable_iff_cardinalLE_omega.mpr (mem_hartogs_iff.mp haω).2
  have hTcount := earlierRationalTree_countable hAC hcount hprev
  have hcountL : AtMostCountable (rationalLimitLevel c (graph a F) a) := by
    apply atMostCountable_image
    apply atMostCountable_subset (atMostCountable_prod ?_ (Or.inr treeRational_countable)) sep_subset
    rw [ran_graph_eq_image]
    exact hTcount
  have hchoose := fun x hx q hq =>
    rationalLimitChoice_spec hAC hc ha haω hprev (x := x) (q := q) hx hq
  have hext : ∀ b, b ∈ˢ a → ∀ s, s ∈ˢ F b → ∀ q, HasRationalSequenceGap s q →
      ∃ t, t ∈ˢ rationalLimitLevel c (graph a F) a ∧ s ⊆ˢ t ∧ HasRationalSequenceGap t q := by
    intro b hb s hs q hq
    have hsT : s ∈ˢ earlierRationalTree F a :=
      mem_sUnion.mpr ⟨F b, mem_image.mpr ⟨b, hb, rfl⟩, hs⟩
    have ht := mem_sep.mp (hchoose s hsT q hq)
    refine ⟨_, mem_rationalLimitLevel.mpr ⟨s, ?_, q, hq, rfl⟩, ht.2.1, ht.2.2.1⟩
    rw [ran_graph_eq_image]
    exact hsT
  refine ⟨ha.1, ?_, hcountL, ?_, ?_, hext⟩
  · intro t ht
    obtain ⟨s, hs, q, hq, rfl⟩ := mem_rationalLimitLevel.mp ht
    rw [ran_graph_eq_image] at hs
    exact (mem_sep.mp (hchoose s hs q hq)).1
  · obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.mpr hne
    obtain ⟨s, hs⟩ := (hprev b hb).inhabited
    obtain ⟨_, q, hq⟩ := mem_rationalTreeSequences.mp ((hprev b hb).nodes s hs)
    obtain ⟨t, ht, _⟩ := hext b hb s hs q hq
    exact ⟨t, ht⟩
  · intro t ht b hb
    obtain ⟨s, hs, q, hq, rfl⟩ := mem_rationalLimitLevel.mp ht
    rw [ran_graph_eq_image] at hs
    have hp := (mem_sep.mp (hchoose s hs q hq)).2.2.2 b hb
    rwa [value_graph_on a F hb] at hp

end Jech.Chapter09
