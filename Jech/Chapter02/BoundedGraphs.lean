import Jech.Chapter01.Functions

/-!
# Graphs with a prescribed bound

When both the inputs and the outputs lie in given sets, form the graph
by separating the required pairs from their Cartesian product. If each
input has its prescribed output in the codomain, the resulting function
has the whole input set as its domain.
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 1, functions and Separation, pp. 8, 13.
**Definition:** A bounded graph keeps the pairs in the specified product
with the prescribed output. **Rationale:** A known codomain supplies a
bound for Separation. **Formalization:** The assignment only enters the
Separation predicate. -/
noncomputable def boundedGraph (A B : V) (F : V → V) : V :=
  sep (prod A B) (fun p => ∃ a, p = kpair a (F a))

/-- **Source:** Jech, Chapter 1, functions and Separation, pp. 8, 13.
**Statement:** A pair is in the bounded graph exactly when both entries
lie in the indicated sets and the second is the prescribed output.
**Proof:** Combine Separation membership with injectivity of pairs.
**Formalization:** An output outside the bound yields no pair. -/
theorem kpair_mem_boundedGraph {A B a b : V} {F : V → V} :
    kpair a b ∈ˢ boundedGraph A B F ↔ a ∈ˢ A ∧ b ∈ˢ B ∧ b = F a := by
  constructor
  · intro h
    obtain ⟨hp, z, hz⟩ := mem_sep.mp h
    exact ⟨(kpair_mem_prod.mp hp).1, (kpair_mem_prod.mp hp).2, (kpair_inj hz).2.trans
      (congrArg F (kpair_inj hz).1.symm)⟩
  · rintro ⟨ha, hb, rfl⟩
    exact mem_sep.mpr ⟨kpair_mem_prod.mpr ⟨ha, hb⟩, a, rfl⟩

/-- **Source:** Jech, Chapter 1, functions and Separation, pp. 8, 13.
**Statement:** A bounded assignment with values in the given codomain
produces a total function on its input set. **Proof:** For each input,
its prescribed output belongs to the bound and is unique.
**Formalization:** The proof uses the pair membership characterization. -/
theorem boundedGraph_isFunctionFrom {A B : V} {F : V → V}
    (hF : ∀ a, a ∈ˢ A → F a ∈ˢ B) : IsFunctionFrom (boundedGraph A B F) A B := by
  refine ⟨⟨fun p hp => prod_isRelation A B p (mem_sep.mp hp).1, ?_⟩, ?_, ?_⟩
  · intro a b c hb hc
    exact (kpair_mem_boundedGraph.mp hb).2.2.trans (kpair_mem_boundedGraph.mp hc).2.2.symm
  · apply ext
    intro a
    constructor
    · intro ha
      obtain ⟨b, hb⟩ := mem_dom.mp ha
      exact (kpair_mem_boundedGraph.mp hb).1
    · intro ha
      exact mem_dom.mpr ⟨F a, kpair_mem_boundedGraph.mpr ⟨ha, hF a ha, rfl⟩⟩
  · intro b hb
    obtain ⟨a, ha⟩ := mem_ran.mp hb
    exact (kpair_mem_boundedGraph.mp ha).2.1

/-- **Source:** Jech, Chapter 1, functions and Separation, pp. 8, 13.
**Statement:** The value at an input with a bounded output agrees with
the assignment. **Proof:** Its prescribed pair belongs to the function.
**Formalization:** Functionality holds even for a partial assignment. -/
theorem value_boundedGraph {A B a : V} {F : V → V} (ha : a ∈ˢ A) (hb : F a ∈ˢ B) :
    value (boundedGraph A B F) a = F a := by
  apply value_eq_of_pair (f := boundedGraph A B F)
  · refine ⟨fun p hp => prod_isRelation A B p (mem_sep.mp hp).1, ?_⟩
    intro a b c hb hc
    exact (kpair_mem_boundedGraph.mp hb).2.2.trans (kpair_mem_boundedGraph.mp hc).2.2.symm
  · exact kpair_mem_boundedGraph.mpr ⟨ha, hb, rfl⟩

/-- **Source:** Jech, Chapter 1, functions, Separation and Replacement, pp. 8, 13.
**Statement:** For an assignment whose outputs stay in the codomain, the bounded
graph equals the graph formed by Replacement.
**Proof:** Both graphs have the same domain and agree at every member.
**Formalization:** This compares the two constructions by equality of internal sets. -/
theorem boundedGraph_eq_graph {A B : V} {F : V → V}
    (hF : ∀ a, a ∈ˢ A → F a ∈ˢ B) : boundedGraph A B F = graph A F := by
  have hf := boundedGraph_isFunctionFrom hF
  apply function_ext hf.1 (graph_isFunction A F) (hf.2.1.trans (dom_graph A F).symm)
  intro a ha
  rw [hf.2.1] at ha
  exact (value_boundedGraph ha (hF a ha)).trans
    (value_eq_of_pair (graph_isFunction A F) (kpair_mem_graph.mpr ⟨ha, rfl⟩)).symm

end Jech.Chapter02
