import Jech.Chapter05.HahnBanachBounds
import Jech.Chapter05.Zorn

/-!
# The real Hahn–Banach extension theorem

## Ordering actual partial functional graphs

**Hahn–Banach, real dominated-extension form.** Let $E$ be a
real vector space, let $p:E\to\mathbb R$ be sublinear, and
let $f:W\to\mathbb R$ be linear on a subspace $W$ with
$f(x)\leq p(x)$ there. Assuming the Axiom of Choice, there
is a linear functional $g:E\to\mathbb R$ extending $f$ and
satisfying $g(x)\leq p(x)$ on all of $E$.

The partially ordered set consists of all dominated linear
functional graphs on subspaces of $E$ which extend the given
graph. Every graph is a subset of $E\times\mathbb R$, so
Separation from its power set gives an actual internal poset.
The order is proper graph inclusion. In particular, we never
form a proper class of partial structures and apply a set
version of Zorn to it.

A nonempty inclusion chain has its union as an upper bound.
Two graph pairs in the union occur together in one chain
member, which proves single-valuedness. The same observation
puts any two domain vectors in one old subspace. Addition,
scalar multiplication, linearity, and domination are therefore
inherited from chain members.

<details class="proof" markdown="1">
<summary>Proof that a chain union is a dominated functional</summary>

For each input in the union domain, some chain member contains
an output pair for that input. Its output is the output of the
union because the union is single-valued. For two inputs, compare
the two witnessing graphs and use the larger graph. Its domain
contains both inputs and their sum, and its linearity equation
is unchanged in the union. Scalar multiplication needs just one
witnessing graph. The chain is nonempty, so one member supplies
zero in the union domain.

The same value agreement transfers each domination inequality.
If all chain members extend the initial graph, any one member
shows that their union also extends it. Thus the union belongs
to the bounded poset and is an upper bound of the chain.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {E v0 : V} {addE smul : V → V → V} {negE : V → V}
variable {hE : IsRealVectorSpaceOn E v0 addE negE smul}

/-- **Source:** Jech, Chapter 5, chain unions in the Hahn–Banach application of Zorn, p.50.
**Statement:** The union of a nonempty inclusion chain of partial linear functional graphs is a linear functional on its actual domain.
**Proof:** Any finite collection of graph pairs occurs together in one chain member; values agree along graph inclusion.
**Formalization:** Domain closure, function single-valuedness, real range, and both linearity laws are all proved for the union graph. -/
theorem linearFunctional_chain_union {C : V}
    (hne : ∃ f, f ∈ˢ C)
    (hC : ∀ f, f ∈ˢ C → IsRealLinearFunctional hE (dom f) f)
    (hchain : ∀ f, f ∈ˢ C → ∀ g, g ∈ˢ C → f ⊆ˢ g ∨ g ⊆ˢ f) :
    IsRealLinearFunctional hE (dom (sUnion C)) (sUnion C) := by
  have hinc : ∀ f, f ∈ˢ C → f ⊆ˢ sUnion C :=
    fun f hf q hq => mem_sUnion.mpr ⟨f, hf, hq⟩
  have hfun : IsFunction (sUnion C) := by
    refine ⟨?_, ?_⟩
    · intro q hq
      obtain ⟨f, hf, hqf⟩ := mem_sUnion.mp hq
      exact (hC f hf).function.1.1 q hqf
    · intro x y z hxy hxz
      obtain ⟨f, hf, hxyf⟩ := mem_sUnion.mp hxy
      obtain ⟨g, hg, hxzg⟩ := mem_sUnion.mp hxz
      rcases hchain f hf g hg with hfg | hgf
      · exact (hC g hg).function.1.2 x y z (hfg _ hxyf) hxzg
      · exact (hC f hf).function.1.2 x y z hxyf (hgf _ hxzg)
  have hdom : ∀ x, x ∈ˢ dom (sUnion C) ↔ ∃ f, f ∈ˢ C ∧ x ∈ˢ dom f := by
    intro x
    constructor
    · intro hx
      obtain ⟨y, hxy⟩ := mem_dom.mp hx
      obtain ⟨f, hf, hxyf⟩ := mem_sUnion.mp hxy
      exact ⟨f, hf, mem_dom.mpr ⟨y, hxyf⟩⟩
    · rintro ⟨f, hf, hx⟩
      exact dom_mono (hinc f hf) x hx
  have hval : ∀ f, ∀ hf : f ∈ˢ C, ∀ x, x ∈ˢ dom f →
      value (sUnion C) x = value f x :=
    fun f hf x hx => ((function_subset_iff (hC f hf).function.1 hfun).mp (hinc f hf)).2 x hx |>.symm
  have htogether : ∀ x y, x ∈ˢ dom (sUnion C) → y ∈ˢ dom (sUnion C) →
      ∃ f, f ∈ˢ C ∧ x ∈ˢ dom f ∧ y ∈ˢ dom f := by
    intro x y hx hy
    obtain ⟨f, hf, hxf⟩ := (hdom x).mp hx
    obtain ⟨g, hg, hyg⟩ := (hdom y).mp hy
    rcases hchain f hf g hg with hfg | hgf
    · exact ⟨g, hg, dom_mono hfg x hxf, hyg⟩
    · exact ⟨f, hf, hxf, dom_mono hgf y hyg⟩
  have hspace : IsVectorSubspace hE (dom (sUnion C)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨f, hf, hxf⟩ := (hdom x).mp hx
      exact (hC f hf).subspace.subset x hxf
    · obtain ⟨f, hf⟩ := hne
      exact (hdom v0).mpr ⟨f, hf, (hC f hf).subspace.zero_mem⟩
    · intro x y hx hy
      obtain ⟨f, hf, hxf, hyf⟩ := htogether x y hx hy
      exact (hdom _).mpr ⟨f, hf, (hC f hf).subspace.add_mem hxf hyf⟩
    · intro a x ha hx
      obtain ⟨f, hf, hxf⟩ := (hdom x).mp hx
      exact (hdom _).mpr ⟨f, hf, (hC f hf).subspace.smul_mem ha hxf⟩
  refine ⟨hspace, ⟨hfun, rfl, ?_⟩, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hxy⟩ := mem_ran.mp hy
    obtain ⟨f, hf, hxyf⟩ := mem_sUnion.mp hxy
    exact (hC f hf).function.2.2 y (mem_ran.mpr ⟨x, hxyf⟩)
  · intro x y hx hy
    obtain ⟨f, hf, hxf, hyf⟩ := htogether x y hx hy
    rw [hval f hf _ ((hC f hf).subspace.add_mem hxf hyf),
      hval f hf x hxf, hval f hf y hyf, (hC f hf).map_add hxf hyf]
  · intro a x ha hx
    obtain ⟨f, hf, hxf⟩ := (hdom x).mp hx
    rw [hval f hf _ ((hC f hf).subspace.smul_mem ha hxf),
      hval f hf x hxf, (hC f hf).map_smul ha hxf]

/-- **Source:** Jech, Chapter 5, domination along chains in Hahn–Banach, p.50.
**Statement:** If every member of the linear-functional chain is dominated by the same bound, so is the union.
**Proof:** At each union input, use a witnessing member and the equality of graph values under extension.
**Formalization:** Domination is proved on the union's actual domain. -/
theorem dominatedFunctional_chain_union {C p : V}
    (hne : ∃ f, f ∈ˢ C)
    (hC : ∀ f, f ∈ˢ C → IsRealLinearFunctional hE (dom f) f)
    (hchain : ∀ f, f ∈ˢ C → ∀ g, g ∈ˢ C → f ⊆ˢ g ∨ g ⊆ˢ f)
    (hd : ∀ f, f ∈ˢ C → FunctionalDominatedOn f p (dom f)) :
    FunctionalDominatedOn (sUnion C) p (dom (sUnion C)) := by
  have hfun := (linearFunctional_chain_union hne hC hchain).function.1
  intro x hx
  obtain ⟨y, hxy⟩ := mem_dom.mp hx
  obtain ⟨f, hf, hxyf⟩ := mem_sUnion.mp hxy
  have hxf := mem_dom.mpr ⟨y, hxyf⟩
  have hinc : f ⊆ˢ sUnion C := fun q hq => mem_sUnion.mpr ⟨f, hf, hq⟩
  have he := ((function_subset_iff (hC f hf).function.1 hfun).mp hinc).2 x hxf
  rw [← he]
  exact hd f hf x hxf

/-!
## Maximality forces the full domain

Take a maximal member of the bounded poset by Zorn's lemma.
If a vector were missing from its domain, the proved
one-vector extension would supply a larger dominated linear
functional. Its graph would still belong to the poset, in
contradiction to maximality. The maximal graph is therefore
defined on all of $E$.

This completes the real sublinear dominated-extension
formulation of the theorem named by the source. The use of
Choice is exposed at the maximality step. The one-vector
extension and its supremum construction have already been
proved without an internal Choice assumption.

<details class="proof" markdown="1">
<summary>Proof of the real Hahn–Banach theorem</summary>

The initial functional belongs to the poset and makes it
nonempty. The two union lemmas verify the chain-upper-bound
hypothesis. Apply the earlier internal Zorn theorem under the
explicit AC premise. A missing vector gives the one-vector
extension graph; its new domain contains that vector, so it
cannot equal the old graph. It contradicts maximality under
proper graph inclusion. Domain equality now turns the maximal
partial functional into the required total functional.

</details>
-/

/-- **Source:** Jech, Chapter 5, the named Hahn–Banach Extension Theorem, real sublinear formulation, p.50.
**Statement:** Under AC, every real linear functional on a subspace dominated by a sublinear function extends to the whole vector space with the same domination.
**Proof:** Apply Zorn to the bounded set of extending dominated partial functional graphs; a maximal graph has full domain by the proved one-vector extension.
**Formalization:** The resulting witness is an actual internal graph; the poset is separated from the power set of E times the constructed real carrier.
**Axiom note:** AC is explicit and used only through Zorn; no extension principle is an axiom or input. -/
theorem hahnBanach_real {W f p : V} (hAC : AxiomOfChoice V)
    (hf : IsRealLinearFunctional hE W f) (hp : IsSublinearOn hE p)
    (hdom : FunctionalDominatedOn f p W) :
    ∃ g, IsRealLinearFunctional hE E g ∧ f ⊆ˢ g ∧ FunctionalDominatedOn g p E := by
  classical
  let P := sep (power (prod E realSet)) (fun g =>
    IsRealLinearFunctional hE (dom g) g ∧
      FunctionalDominatedOn g p (dom g) ∧ f ⊆ˢ g)
  let r := fun g k : V => g ⊆ˢ k ∧ g ≠ k
  have hbound : ∀ {g}, IsRealLinearFunctional hE (dom g) g → g ⊆ˢ prod E realSet := by
    intro g hg q hq
    obtain ⟨x, y, rfl⟩ := hg.function.1.1 q hq
    exact kpair_mem_prod.mpr
      ⟨hg.subspace.subset x (mem_dom.mpr ⟨y, hq⟩),
        hg.function.2.2 y (mem_ran.mpr ⟨x, hq⟩)⟩
  have hfD : IsRealLinearFunctional hE (dom f) f := hf.function.2.1.symm ▸ hf
  have hdD : FunctionalDominatedOn f p (dom f) := hf.function.2.1.symm ▸ hdom
  have hfP : f ∈ˢ P := mem_sep.mpr
    ⟨mem_power.mpr (hbound hfD), hfD, hdD, Subset.refl f⟩
  have hr : IsStrictOrderOn r P := by
    refine ⟨fun _ h => h.2 rfl, ?_⟩
    intro g k l _ _ _ hgk hkl
    refine ⟨Subset.trans hgk.1 hkl.1, ?_⟩
    intro he
    exact hgk.2 (Subset.antisymm hgk.1 (he.symm ▸ hkl.1))
  have hchains : HasChainUpperBounds r P := by
    intro C hC
    have hfun : ∀ g, g ∈ˢ C → IsRealLinearFunctional hE (dom g) g :=
      fun g hg => (mem_sep.mp (hC.1 g hg)).2.1
    have hchain : ∀ g, g ∈ˢ C → ∀ k, k ∈ˢ C → g ⊆ˢ k ∨ k ⊆ˢ g := by
      intro g hg k hk
      rcases hC.2.2.trichotomy hg hk with hgk | he | hkg
      · exact Or.inl hgk.1
      · exact Or.inl (he ▸ Subset.refl g)
      · exact Or.inr hkg.1
    have hU := linearFunctional_chain_union hC.2.1 hfun hchain
    have hdomU := dominatedFunctional_chain_union hC.2.1 hfun hchain
      (fun g hg => (mem_sep.mp (hC.1 g hg)).2.2.1)
    have hfU : f ⊆ˢ sUnion C := by
      obtain ⟨g, hg⟩ := hC.2.1
      exact fun q hq => mem_sUnion.mpr
        ⟨g, hg, (mem_sep.mp (hC.1 g hg)).2.2.2 q hq⟩
    refine ⟨sUnion C, mem_sep.mpr ⟨mem_power.mpr (hbound hU), hU, hdomU, hfU⟩, ?_⟩
    intro g hg
    by_cases he : g = sUnion C
    · exact Or.inl he
    · exact Or.inr ⟨fun q hq => mem_sUnion.mpr ⟨g, hg, hq⟩, he⟩
  obtain ⟨g, hgP, hgmax⟩ := zorn hAC hr ⟨f, hfP⟩ hchains
  have hg := (mem_sep.mp hgP).2.1
  have hgd := (mem_sep.mp hgP).2.2.1
  have hfg := (mem_sep.mp hgP).2.2.2
  have hfull : dom g = E := by
    apply Subset.antisymm hg.subspace.subset
    intro v hv
    apply Classical.byContradiction
    intro hn
    obtain ⟨k, hk, hgk, hkd⟩ := dominated_onePoint_extension hg hp hgd hv hn
    have hkD : IsRealLinearFunctional hE (dom k) k := hk.function.2.1.symm ▸ hk
    have hkdD : FunctionalDominatedOn k p (dom k) := hk.function.2.1.symm ▸ hkd
    have hkP : k ∈ˢ P := mem_sep.mpr
      ⟨mem_power.mpr (hbound hkD), hkD, hkdD, Subset.trans hfg hgk⟩
    apply hgmax k hkP
    refine ⟨hgk, ?_⟩
    intro he
    have hnew := vector_mem_onePointVectorSpan hg.subspace hv
    have hvk : v ∈ˢ dom k := hk.function.2.1.symm ▸ hnew
    exact hn (he.symm ▸ hvk)
  exact ⟨g, hfull ▸ hg, hfg, hfull ▸ hgd⟩

end Jech.Chapter05
