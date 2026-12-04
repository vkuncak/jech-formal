import Jech.Chapter05.Cardinality

/-!
# Bounding a set covered by finite fibers

Suppose every member of a set belongs to at least one of a family of finite
fibers. Give each point a label of a fiber containing it and an index within
that fiber. The label and index specify the point uniquely. Choice supplies
a graph of the labels and another graph of the fiber injections.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, the cardinal bound for algebraic extensions, p. 50.
**Definition:** The fiber at a label consists of related members of the carrier.
**Rationale:** Bounding the fiber by the carrier permits its construction by Separation.
**Formalization:** The relation is a set of ordered pairs. -/
noncomputable def relationFiber (E R p : V) : V :=
  sep E (fun x => kpair p x ∈ˢ R)

/-- **Source:** Jech, Chapter 5, the cardinal bound for algebraic extensions, p. 50.
**Statement:** A member of a relation fiber is a carrier point related to the label.
**Proof:** Apply bounded Separation.
**Formalization:** The label itself need not be a point of the carrier. -/
theorem mem_relationFiber {E R p x : V} :
    x ∈ˢ relationFiber E R p ↔ x ∈ˢ E ∧ kpair p x ∈ˢ R :=
  mem_sep

private theorem finiteSet_cardinalLE_omega {A : V} (hA : FiniteSet A) :
    CardinalLE A (omega : V) := by
  obtain ⟨n, hn, f, hf⟩ := hA
  have h : EquinumerousSets n A := ⟨f, hf⟩
  exact h.symm.cardinalLE.trans (cardinalLE_of_subset (fun x hx => omega_transitive n x hn hx))

/-- **Source:** Jech, Chapter 5, the cardinal bound for algebraic extensions, p. 50.
**Statement:** If an internal relation covers every point of E by a label
from P with finite fibers, E injects into P times omega.
**Proof:** Choose a label for every point and an injection into omega for
every fiber. The code pairs the chosen label with the value of its fiber
injection at the point.
**Formalization:** Both choice functions, the fiber injections, and the
resulting injection are actual set graphs.
**Axiom note:** The two simultaneous selections use the explicit Choice premise. -/
theorem cardinalLE_product_omega_of_finiteFibers (hAC : AxiomOfChoice V) {R P E : V}
    (hcover : ∀ x, x ∈ˢ E → ∃ p, p ∈ˢ P ∧ kpair p x ∈ˢ R)
    (hFinite : ∀ p, p ∈ˢ P → FiniteSet (relationFiber E R p)) :
    CardinalLE E (prod P omega) := by
  obtain ⟨member, hMember, member_rel⟩ := hAC.select E P (fun x p => kpair p x ∈ˢ R) hcover
  obtain ⟨injections, _, injections_spec⟩ :=
    hAC.select P (power (prod E omega))
      (fun p f => IsInjectionFrom f (relationFiber E R p) omega) (by
        intro p hp
        obtain ⟨f, hf⟩ := finiteSet_cardinalLE_omega (hFinite p hp)
        refine ⟨f, mem_power.mpr ?_, hf⟩
        intro pair hpair
        obtain ⟨x, hx, n, hn, rfl⟩ := mem_prod.mp (function_subset_prod hf.1 pair hpair)
        exact kpair_mem_prod.mpr ⟨(mem_relationFiber.mp hx).1, hn⟩)
  let code (x : V) := kpair (value member x) (value (value injections (value member x)) x)
  have member_fiber {x : V} (hx : x ∈ˢ E) : x ∈ˢ relationFiber E R (value member x) :=
    mem_relationFiber.mpr ⟨hx, member_rel x hx⟩
  refine ⟨Jech.Chapter01.graph E code, graph_isInjectionFrom ?_ ?_⟩
  · intro x hx
    have hlabel := function_value_mem hMember hx
    exact kpair_mem_prod.mpr ⟨hlabel,
      function_value_mem (injections_spec _ hlabel).1 (member_fiber hx)⟩
  · intro x y hx hy he
    have hcoords := kpair_inj he
    have hxf := member_fiber hx
    rw [hcoords.1] at hxf
    have hval := hcoords.2
    rw [hcoords.1] at hval
    exact (injections_spec _ (function_value_mem hMember hy)).value_injective
      hxf (member_fiber hy) hval

end Jech.Chapter05
