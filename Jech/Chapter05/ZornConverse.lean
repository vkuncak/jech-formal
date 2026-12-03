import Jech.Chapter05.Zorn

/-!
# Recovering Choice from maximality

## Exercise 5.5: partial choice functions ordered by extension

**Statement.** Prove the Axiom of Choice from Zorn's lemma.

Zorn's lemma produces a maximal object once compatible partial objects
can be united along chains. For Choice, the partial objects are functions
that have selected members from only some of the input sets. Extending
the graph means preserving all selections already made.

<details class="proof" markdown="1">
<summary>Solution to Exercise 5.5</summary>

Let $S$ be a family of nonempty sets. Every partial choice function
is a subset of $S\times\bigcup S$, so these graphs form an actual
set $P$ by Power Set and Separation. Order $P$ by proper inclusion.
The empty graph belongs to $P$.

For a chain $C\subseteq P$, take $f=\bigcup C$. Two pairs in
$f$ come from two members of the chain. One of these graphs includes
the other, so their function laws guarantee compatible values at any
common input. Thus $f$ is a function. Every pair in it still selects
a member of its input set, so $f\in P$. It is an upper bound for
the chain.

By Zorn, $P$ has a maximal member $m$. If an $X\in S$ were
missing from its domain, choose a single $x\in X$ and adjoin
the pair $(X,x)$. Because $X$ is a new input, this remains a partial
choice function and properly extends $m$, a contradiction. Therefore
$\operatorname{dom}(m)=S$, and $m$ is the required choice function.

Only one witness is used to contradict nonmaximality. No selection
from the whole family is made before invoking Zorn. Combining this
argument with Theorem 5.4 proves the equivalence of the two principles.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, Theorem 5.4 and Exercise 5.5, pp. 49, 59.
**Definition:** Every nonempty internal partially ordered carrier whose
nonempty chains have upper bounds has a maximal member.
**Rationale:** States the maximality principle as a hypothesis for its converse.
**Formalization:** The predicate relation has an internal relation-graph bridge;
this proposition is not introduced as an axiom or instance. -/
def ZornPrinciple (V : Type u) [SetTheory V] : Prop :=
  ∀ (r : V → V → Prop) (P : V), IsStrictOrderOn r P →
    (∃ x, x ∈ˢ P) → HasChainUpperBounds r P → ∃ m, IsMaximalIn r P m

/-- **Source:** Jech, Chapter 5, Exercise 5.5, p. 59.
**Definition:** All partial choice functions on a subfamily of S.
**Rationale:** All graphs lie in the power set of S times its union.
**Formalization:** Selection is expressed at each graph pair, retaining
the exact membership property under unions of compatible graphs. -/
noncomputable def partialChoiceFunctions (S : V) : V :=
  sep (power (prod S (sUnion S))) (fun f => IsFunction f ∧
    ∀ X x, kpair X x ∈ˢ f → x ∈ˢ X)

/-- **Source:** Jech, Chapter 5, Exercise 5.5, p. 59.
**Statement:** Zorn's maximality principle implies the Axiom of Choice.
**Proof:** Apply it to partial choice functions ordered by proper inclusion.
Chain unions are compatible functions; a missing input allows a strict extension.
**Formalization:** The poset, chain union, and final choice graph are internal sets.
**Axiom note:** Zorn is the only maximality or simultaneous-selection premise. -/
theorem axiomOfChoice_of_zorn (hZ : ZornPrinciple V) : AxiomOfChoice V := by
  classical
  intro S hS
  let P := partialChoiceFunctions S
  let r := fun f g : V => f ⊆ˢ g ∧ f ≠ g
  have hmem : ∀ f, f ∈ˢ P → f ⊆ˢ prod S (sUnion S) ∧ IsFunction f ∧
      ∀ X x, kpair X x ∈ˢ f → x ∈ˢ X := by
    intro f hf
    have hh := mem_sep.mp hf
    exact ⟨mem_power.mp hh.1, hh.2⟩
  have hr : IsStrictOrderOn r P := by
    refine ⟨fun _ h => h.2 rfl, ?_⟩
    intro f g h _ _ _ hfg hgh
    refine ⟨Subset.trans hfg.1 hgh.1, ?_⟩
    intro he
    exact hfg.2 (Subset.antisymm hfg.1 (he.symm ▸ hgh.1))
  have hPne : ∃ f, f ∈ˢ P := by
    refine ⟨empty, mem_sep.mpr ⟨mem_power.mpr (empty_subset _), ?_, ?_⟩⟩
    · exact ⟨fun p hp => (not_mem_empty p hp).elim,
        fun X x y hx _ => (not_mem_empty (kpair X x) hx).elim⟩
    · exact fun X x hx => (not_mem_empty (kpair X x) hx).elim
  have hchains : HasChainUpperBounds r P := by
    intro C hC
    have hUF : IsFunction (sUnion C) := by
      refine ⟨?_, ?_⟩
      · intro p hp
        obtain ⟨f, hf, hpf⟩ := mem_sUnion.mp hp
        exact (hmem f (hC.1 f hf)).2.1.1 p hpf
      · intro X x y hx hy
        obtain ⟨f, hf, hxf⟩ := mem_sUnion.mp hx
        obtain ⟨g, hg, hyg⟩ := mem_sUnion.mp hy
        rcases hC.2.2.trichotomy hf hg with hfg | he | hgf
        · exact (hmem g (hC.1 g hg)).2.1.2 X x y (hfg.1 _ hxf) hyg
        · exact (hmem g (hC.1 g hg)).2.1.2 X x y (he ▸ hxf) hyg
        · exact (hmem f (hC.1 f hf)).2.1.2 X x y hxf (hgf.1 _ hyg)
    have hUP : sUnion C ∈ˢ P := by
      refine mem_sep.mpr ⟨mem_power.mpr ?_, hUF, ?_⟩
      · intro p hp
        obtain ⟨f, hf, hpf⟩ := mem_sUnion.mp hp
        exact (hmem f (hC.1 f hf)).1 p hpf
      · intro X x hx
        obtain ⟨f, hf, hxf⟩ := mem_sUnion.mp hx
        exact (hmem f (hC.1 f hf)).2.2 X x hxf
    refine ⟨sUnion C, hUP, ?_⟩
    intro f hf
    by_cases he : f = sUnion C
    · exact Or.inl he
    · exact Or.inr ⟨fun p hp => mem_sUnion.mpr ⟨f, hf, hp⟩, he⟩
  obtain ⟨m, hmP, hmmax⟩ := hZ r P hr hPne hchains
  obtain ⟨hmbound, hmF, hmsel⟩ := hmem m hmP
  have hmdom : dom m ⊆ˢ S := by
    intro X hX
    obtain ⟨x, hx⟩ := mem_dom.mp hX
    exact (kpair_mem_prod.mp (hmbound _ hx)).1
  have hfull : dom m = S := by
    apply Subset.antisymm hmdom
    intro X hX
    apply Classical.byContradiction
    intro hmissing
    obtain ⟨x, hx⟩ := empty_not_mem_iff_members_nonempty.mp hS X hX
    let g := binUnion m (sing (kpair X x))
    have hpair : kpair X x ∈ˢ g := mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
    have hgF : IsFunction g := by
      refine ⟨?_, ?_⟩
      · intro p hp
        rcases mem_binUnion.mp hp with hp | hp
        · exact hmF.1 p hp
        · exact ⟨X, x, mem_sing.mp hp⟩
      · intro Y y z hy hz
        rcases mem_binUnion.mp hy with hy | hy
        · rcases mem_binUnion.mp hz with hz | hz
          · exact hmF.2 Y y z hy hz
          · have he := kpair_inj (mem_sing.mp hz)
            exact (hmissing (he.1 ▸ mem_dom.mpr ⟨y, hy⟩)).elim
        · have he := kpair_inj (mem_sing.mp hy)
          rcases mem_binUnion.mp hz with hz | hz
          · exact (hmissing (he.1 ▸ mem_dom.mpr ⟨z, hz⟩)).elim
          · exact he.2.trans (kpair_inj (mem_sing.mp hz)).2.symm
    have hgP : g ∈ˢ P := by
      refine mem_sep.mpr ⟨mem_power.mpr ?_, hgF, ?_⟩
      · intro p hp
        rcases mem_binUnion.mp hp with hp | hp
        · exact hmbound p hp
        · rw [mem_sing.mp hp]
          exact kpair_mem_prod.mpr ⟨hX, mem_sUnion.mpr ⟨X, hX, hx⟩⟩
      · intro Y y hy
        rcases mem_binUnion.mp hy with hy | hy
        · exact hmsel Y y hy
        · have he := kpair_inj (mem_sing.mp hy)
          exact he.1.symm ▸ he.2.symm ▸ hx
    apply hmmax g hgP
    refine ⟨fun p hp => mem_binUnion.mpr (Or.inl hp), ?_⟩
    intro he
    exact hmissing (mem_dom.mpr ⟨x, he.symm ▸ hpair⟩)
  refine ⟨m, hmF, hfull, ?_⟩
  intro X hX
  exact hmsel X (value m X) (pair_value_mem hmF (hfull.symm ▸ hX))

/-- **Source:** Jech, Chapter 5, equivalence following Theorem 5.4 and
Exercise 5.5, pp. 50, 59.
**Statement:** The Axiom of Choice and Zorn's principle are equivalent.
**Proof:** Combine the proved maximal-chain construction with partial-choice
maximality in the converse direction.
**Formalization:** Both principles quantify over the same internal set universe. -/
theorem axiomOfChoice_iff_zorn : AxiomOfChoice V ↔ ZornPrinciple V :=
  ⟨fun hAC _ _ hr hne hc => zorn hAC hr hne hc, axiomOfChoice_of_zorn⟩

end Jech.Chapter05
