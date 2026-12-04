import Jech.Chapter05.GraphHahnBanachBounds

/-!
# Hahn–Banach for coded vector spaces

Order the dominated linear extensions by inclusion of their graphs.
The candidate graphs form a subset of the power set of the product of
the vector carrier and scalar carrier. A nonempty inclusion chain has
a union graph. Any two inputs lie together in one chain member, so the
union remains linear. One chain member already gives the required
domination at each input.

Choice gives a maximal extension in this bounded family. A vector
outside its domain would yield a larger extension by the one-vector
theorem. Consequently the maximal graph has the full vector domain.
-/

namespace Jech.Chapter05.VectorSpaceGraph

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {S : V} {r : V → V → Prop}
local notation "F" => scalarField S
local notation "K" => FieldGraph.carrier F
local notation "OrderedScalars" =>
  IsOrderedFieldOn r K (FieldGraph.zero F) (FieldGraph.one F)
    (FieldGraph.add F) (FieldGraph.mul F) (FieldGraph.neg F) (FieldGraph.inv F)

/-- **Source:** Jech, Chapter 5, chain unions in Hahn–Banach, p. 50.
**Statement:** The union of a nonempty inclusion chain of dominated linear
functional graphs is linear and dominated on its actual domain.
**Proof:** The comparable function graphs have a function as their union.
Each one- or two-input condition is verified in a stage containing the inputs.
**Formalization:** The union domain is the internal union of the stage domains. -/
theorem dominated_chain_union {C p : V} (hne : ∃ f, f ∈ˢ C)
    (hC : ∀ f, f ∈ˢ C → IsGraphLinearFunctional S (dom f) f ∧ GraphFunctionalDominated r f p (dom f))
    (hchain : ∀ f g, f ∈ˢ C → g ∈ˢ C → f ⊆ˢ g ∨ g ⊆ˢ f) :
    IsGraphLinearFunctional S (dom (FieldGraph.familyUnion C id)) (FieldGraph.familyUnion C id) ∧
      GraphFunctionalDominated r (FieldGraph.familyUnion C id) p (dom (FieldGraph.familyUnion C id)) := by
  let G := FieldGraph.familyUnion C id
  let D := FieldGraph.familyUnion C dom
  have hfunction := FieldGraph.familyUnion_isFunctionFrom (f := id) (A := dom)
    (B := fun _ => K) (fun f hf => (hC f hf).1.function) hchain
  have hG : IsFunctionFrom G D K := by
    refine ⟨hfunction.1, hfunction.2.1, ?_⟩
    intro y hy
    obtain ⟨f, hf, hy⟩ := FieldGraph.mem_familyUnion.mp (hfunction.2.2 y hy)
    exact hy
  have hinc (f : V) (hf : f ∈ˢ C) : f ⊆ˢ G :=
    fun _ h => FieldGraph.mem_familyUnion.mpr ⟨f, hf, h⟩
  have hval (f : V) (hf : f ∈ˢ C) (x : V) (hx : x ∈ˢ dom f) : value G x = value f x :=
    (FieldGraph.value_eq_of_graphSubset (hC f hf).1.function hG.1 (hinc f hf) hx).symm
  have hdcomp (f g : V) (hf : f ∈ˢ C) (hg : g ∈ˢ C) : dom f ⊆ˢ dom g ∨ dom g ⊆ˢ dom f :=
    (hchain f g hf hg).imp dom_mono dom_mono
  change IsGraphLinearFunctional S (dom G) G ∧ GraphFunctionalDominated r G p (dom G)
  rw [hG.2.1]
  have hSub : IsVectorGraphSubspace S D := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨f, hf, hxf⟩ := FieldGraph.mem_familyUnion.mp hx
      exact (hC f hf).1.subspace.subset x hxf
    · obtain ⟨f, hf⟩ := hne
      exact FieldGraph.mem_familyUnion.mpr ⟨f, hf, (hC f hf).1.subspace.zero_mem⟩
    · intro x y hx hy
      obtain ⟨f, hf, hxf, hyf⟩ := FieldGraph.locateTwo_familyUnion (A := dom) hdcomp hx hy
      exact FieldGraph.mem_familyUnion.mpr ⟨f, hf, (hC f hf).1.subspace.add_mem hxf hyf⟩
    · intro a x ha hx
      obtain ⟨f, hf, hxf⟩ := FieldGraph.mem_familyUnion.mp hx
      exact FieldGraph.mem_familyUnion.mpr ⟨f, hf, (hC f hf).1.subspace.smul_mem ha hxf⟩
  refine ⟨⟨hSub, hG, ?_, ?_⟩, ?_⟩
  · intro x y hx hy
    obtain ⟨f, hf, hxf, hyf⟩ := FieldGraph.locateTwo_familyUnion (A := dom) hdcomp hx hy
    have hlf := (hC f hf).1
    rw [hval f hf _ (hlf.subspace.add_mem hxf hyf), hval f hf x hxf, hval f hf y hyf, hlf.map_add hxf hyf]
  · intro a x ha hx
    obtain ⟨f, hf, hxf⟩ := FieldGraph.mem_familyUnion.mp hx
    have hlf := (hC f hf).1
    rw [hval f hf _ (hlf.subspace.smul_mem ha hxf), hval f hf x hxf, hlf.map_smul ha hxf]
  · intro x hx
    obtain ⟨f, hf, hxf⟩ := FieldGraph.mem_familyUnion.mp hx
    rw [hval f hf x hxf]
    exact (hC f hf).2 x hxf

/-- **Source:** Jech, Chapter 5, the named Hahn–Banach Extension Theorem, p. 50.
**Statement:** Under Choice, a dominated linear functional over a complete ordered scalar field
extends to the whole coded vector space with the same domination.
**Proof:** A maximal dominated extension exists by the chain union property and Zorn.
A missing vector would give a strict enlargement by the one-vector extension theorem.
**Formalization:** The candidate extensions and their maximal member are actual internal graphs.
**Axiom note:** The explicit Choice premise is used through Zorn's lemma. -/
theorem hahnBanach_graph {W f p : V} (hAC : AxiomOfChoice V) (hS : IsVectorSpaceGraph S)
    (hO : OrderedScalars) (hComplete : IsCompleteOrderOn r K)
    (hf : IsGraphLinearFunctional S W f) (hp : IsGraphSublinear S r p)
    (hdom : GraphFunctionalDominated r f p W) :
    ∃ g, IsGraphLinearFunctional S (carrier S) g ∧ f ⊆ˢ g ∧ GraphFunctionalDominated r g p (carrier S) := by
  classical
  let P := sep (power (prod (carrier S) K)) (fun g =>
    IsGraphLinearFunctional S (dom g) g ∧ GraphFunctionalDominated r g p (dom g) ∧ f ⊆ˢ g)
  let rel := fun g k : V => g ⊆ˢ k ∧ g ≠ k
  have hbound {g : V} (hg : IsGraphLinearFunctional S (dom g) g) : g ⊆ˢ prod (carrier S) K := by
    intro q hq
    obtain ⟨x, y, rfl⟩ := hg.function.1.1 q hq
    exact kpair_mem_prod.mpr ⟨hg.subspace.subset x (mem_dom.mpr ⟨y, hq⟩),
      hg.function.2.2 y (mem_ran.mpr ⟨x, hq⟩)⟩
  have hfD : IsGraphLinearFunctional S (dom f) f := hf.function.2.1.symm ▸ hf
  have hdD : GraphFunctionalDominated r f p (dom f) := hf.function.2.1.symm ▸ hdom
  have hfP : f ∈ˢ P := mem_sep.mpr ⟨mem_power.mpr (hbound hfD), hfD, hdD, Subset.refl f⟩
  have hr : IsStrictOrderOn rel P := by
    refine ⟨fun _ h => h.2 rfl, ?_⟩
    intro g k l _ _ _ hgk hkl
    exact ⟨Subset.trans hgk.1 hkl.1, fun he => hgk.2 (Subset.antisymm hgk.1 (he.symm ▸ hkl.1))⟩
  have hchains : HasChainUpperBounds rel P := by
    intro C hC
    have hstage (g : V) (hg : g ∈ˢ C) :
        IsGraphLinearFunctional S (dom g) g ∧ GraphFunctionalDominated r g p (dom g) :=
      ⟨(mem_sep.mp (hC.1 g hg)).2.1, (mem_sep.mp (hC.1 g hg)).2.2.1⟩
    have hcomp (g k : V) (hg : g ∈ˢ C) (hk : k ∈ˢ C) : g ⊆ˢ k ∨ k ⊆ˢ g := by
      rcases hC.2.2.trichotomy hg hk with hgk | rfl | hkg
      · exact Or.inl hgk.1
      · exact Or.inl (Subset.refl g)
      · exact Or.inr hkg.1
    let U := FieldGraph.familyUnion C id
    have hinc (g : V) (hg : g ∈ˢ C) : g ⊆ˢ U :=
      fun _ h => FieldGraph.mem_familyUnion.mpr ⟨g, hg, h⟩
    have hU := dominated_chain_union hC.2.1 hstage hcomp
    have hfU : f ⊆ˢ U := by
      obtain ⟨g, hg⟩ := hC.2.1
      exact Subset.trans (mem_sep.mp (hC.1 g hg)).2.2.2 (hinc g hg)
    refine ⟨U, mem_sep.mpr ⟨mem_power.mpr (hbound hU.1), hU.1, hU.2, hfU⟩, ?_⟩
    intro g hg
    by_cases he : g = U
    · exact Or.inl he
    · exact Or.inr ⟨hinc g hg, he⟩
  obtain ⟨g, hgP, hgmax⟩ := zorn hAC hr ⟨f, hfP⟩ hchains
  obtain ⟨_, hg, hgd, hfg⟩ := mem_sep.mp hgP
  have hfull : dom g = carrier S := by
    apply Subset.antisymm hg.subspace.subset
    intro v hv
    apply Classical.byContradiction
    intro hn
    obtain ⟨k, hk, hgk, hkd⟩ := hahnBanach_oneVector hS hO hComplete hg hp hgd hv hn
    have hkD : IsGraphLinearFunctional S (dom k) k := hk.function.2.1.symm ▸ hk
    have hkdD : GraphFunctionalDominated r k p (dom k) := hk.function.2.1.symm ▸ hkd
    have hkP : k ∈ˢ P := mem_sep.mpr
      ⟨mem_power.mpr (hbound hkD), hkD, hkdD, Subset.trans hfg hgk⟩
    apply hgmax k hkP
    refine ⟨hgk, ?_⟩
    intro he
    have hvk : v ∈ˢ dom k := hk.function.2.1.symm ▸ (oneVectorSpan_contains hS hg.subspace hv).2
    exact hn (he.symm ▸ hvk)
  exact ⟨g, hfull ▸ hg, hfg, hfull ▸ hgd⟩

/-- **Source:** Jech, Chapter 5, the named Hahn–Banach Extension Theorem, p. 50.
**Statement:** The dominated extension theorem applies when the order and arithmetic are
supplied by a complete ordered field code whose field coordinate is the scalar code.
**Proof:** Read the ordered-field laws and completeness from the scalar code's coordinates.
**Formalization:** The scalar comparison is evaluated from the order graph. -/
theorem hahnBanach_orderedFieldGraph {R W f p : V} (hAC : AxiomOfChoice V) (hS : IsVectorSpaceGraph S)
    (hR : IsOrderedFieldGraph R) (hcode : scalarField S = pairFirst R)
    (hComplete : IsCompleteOrderOn (OrderedFieldGraph.lt R) (OrderedFieldGraph.carrier R))
    (hf : IsGraphLinearFunctional S W f) (hp : IsGraphSublinear S (OrderedFieldGraph.lt R) p)
    (hdom : GraphFunctionalDominated (OrderedFieldGraph.lt R) f p W) :
    ∃ g, IsGraphLinearFunctional S (carrier S) g ∧ f ⊆ˢ g ∧
      GraphFunctionalDominated (OrderedFieldGraph.lt R) g p (carrier S) := by
  apply hahnBanach_graph hAC hS _ _ hf hp hdom
  · rw [hcode]
    exact hR.toIsOrderedFieldOn
  · rw [hcode]
    exact hComplete

end Jech.Chapter05.VectorSpaceGraph
