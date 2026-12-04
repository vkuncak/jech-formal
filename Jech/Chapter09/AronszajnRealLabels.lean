import Jech.Chapter09.Aronszajn

/-!
# A real-valued increasing map on the constructed tree

## Exercise 9.8

**Statement.** For the Aronszajn tree constructed in Theorem 9.16,
give a function $f:T\to\mathbb R$ such that $f(x)<f(y)$ whenever
$x<y$ in the tree order.

The natural map sends a node to the supremum of its rational entries.
Our positive-value normalization includes zero in that supremum,
so the empty root maps to zero. It remains essential that a new
rational was appended **strictly above the old supremum**. Ordinary
strict increase of a transfinite sequence would allow a new limit
entry to equal the supremum of its predecessors, which would not
give the required strict node comparison.

<details class="proof" markdown="1">
<summary>Solution</summary>

Set $f(s)=M(s)$, the real supremum already constructed as a union of
rational lower cuts. Each node has a rational upper gap, so this union
is a real number. If $s$ is a proper prefix of $t$, the first new
position of $t$ is $\operatorname{dom}s$. The gap invariant there
gives

$$M(s)<t(\operatorname{dom}s)\leq M(t).$$

Hence $f(s)<f(t)$. Replacement forms the actual graph of this map on
the constructed node carrier. At the empty node its value is zero
by the already proved empty-supremum identity.

</details>

A strictly increasing map into the rationals is the further property
called **special** for an Aronszajn tree. Exercise 9.9 has already
identified that property with a countable cover by antichains. The
present exercise supplies the asserted real-valued map for the actual
bounded-rational construction.
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, nodes of the tree used in Exercise 9.8.
**Statement:** Every member of the named Aronszajn tree is a bounded rational sequence of its own countable ordinal length.
**Proof:** Read the node field of the proved rational extension-tree structure for its chosen selector.
**Formalization:** This applies to the exact internal carrier of Theorem 9.16. -/
theorem aronszajnTree_node (hAC : AxiomOfChoice V) {s : V} (hs : s ∈ˢ aronszajnTree hAC) :
    dom s ∈ˢ hartogs omega ∧ s ∈ˢ rationalTreeSequences (dom s) :=
  (aronszajnTreeFromChoice_extensionTree hAC (aronszajnChoice_spec hAC)).nodes s hs

/-- **Source:** Jech, Chapter 9, the map requested in Exercise 9.8, p.122.
**Definition:** The real label graph assigns to every node of the named Aronszajn tree its normalized real supremum.
**Rationale:** This is the map suggested by the source's strict supremum extension invariant.
**Formalization:** Replacement constructs an actual internal graph on the actual constructed tree. -/
noncomputable def aronszajnRealMap (hAC : AxiomOfChoice V) : V :=
  graph (aronszajnTree hAC) rationalSequenceSup

/-- **Source:** Jech, Chapter 9, Exercise 9.8, p.122.
**Statement:** The specified real label graph is a function into the real carrier and strictly preserves the tree order.
**Proof:** Boundedness makes each supremum a real cut; the first new position in a proper graph extension strictly separates the old supremum from the new one.
**Formalization:** Both function typing and order preservation are proved for the internal graph. -/
theorem aronszajnRealMap_orderPreserving (hAC : AxiomOfChoice V) :
    OrderPreserving TreeSequenceLT CutLT (aronszajnTree hAC) realOrdinalSet (aronszajnRealMap hAC) := by
  refine ⟨graph_isFunctionFrom ?_, ?_⟩
  · intro s hs
    obtain ⟨hseq, q, hq⟩ := mem_rationalTreeSequences.mp (aronszajnTree_node hAC hs).2
    exact (rationalSequenceSup_isSupremum hseq hq.upper).1.1
  · intro s hs t ht hst
    rw [show value (aronszajnRealMap hAC) s = rationalSequenceSup s from
      value_graph_on _ _ hs,
      show value (aronszajnRealMap hAC) t = rationalSequenceSup t from value_graph_on _ _ ht]
    exact rationalSequenceSup_strict_extension
      (mem_rationalTreeSequences.mp (aronszajnTree_node hAC hs).2).1
      (mem_rationalTreeSequences.mp (aronszajnTree_node hAC ht).2).1 hst

/-- **Source:** Jech, Chapter 9, Exercise 9.8, p.122.
**Statement:** The constructed Aronszajn tree admits an actual real-valued function which is strictly increasing along its tree order.
**Proof:** Use the specified supremum graph and its verified order-preserving property.
**Formalization:** This is a map on the exact tree constructed in Theorem 9.16, not on a newly chosen existential witness. -/
theorem exercise_9_8 (hAC : AxiomOfChoice V) :
    ∃ f : V, OrderPreserving TreeSequenceLT CutLT (aronszajnTree hAC) realOrdinalSet f :=
  ⟨aronszajnRealMap hAC, aronszajnRealMap_orderPreserving hAC⟩

/-- **Source:** Jech, Chapter 9, Exercise 9.8, p.122.
**Statement:** The label graph also gives the real-valued map in the earlier real presentation.
**Proof:** The two real carriers coincide and both orders are proper inclusion.
**Formalization:** The compatibility theorem keeps the same graph and tree. -/
theorem exercise_9_8_legacy (hAC : AxiomOfChoice V) :
    ∃ f : V, OrderPreserving TreeSequenceLT RealLT (aronszajnTree hAC) realSet f := by
  rw [← realOrdinalSet_eq_realSet]
  exact exercise_9_8 hAC

/-- **Source:** Jech, Chapter 9, the root case in Exercise 9.8.
**Statement:** The empty node belongs to the constructed tree and its specified real label is zero.
**Proof:** The zero level is the singleton empty node; evaluation of the label graph then uses the normalized empty-supremum identity.
**Formalization:** This verifies the exceptional empty-prefix case explicitly. -/
theorem aronszajnRealMap_root (hAC : AxiomOfChoice V) :
    (empty : V) ∈ˢ aronszajnTree hAC ∧ value (aronszajnRealMap hAC) empty = realOrdinalZero := by
  have hzero : (empty : V) ∈ˢ hartogs omega :=
    (hartogs_ordinal omega).transitive omega empty (cardinalSuccessor_gt ordinal_omega) empty_mem_omega
  have hnode : (empty : V) ∈ˢ aronszajnLevel (aronszajnChoice hAC) empty := by
    rw [aronszajnLevel_zero]
    exact mem_sing.mpr rfl
  have hT : (empty : V) ∈ˢ aronszajnTree hAC :=
    mem_sUnion.mpr ⟨_, mem_image.mpr ⟨empty, hzero, rfl⟩, hnode⟩
  refine ⟨hT, ?_⟩
  rw [show value (aronszajnRealMap hAC) empty = rationalSequenceSup empty from
    value_graph_on _ _ hT, rationalSequenceSup_empty]

end Jech.Chapter09
