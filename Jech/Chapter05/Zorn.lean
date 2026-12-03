import Jech.Chapter05.WellOrdering

/-!
# Zorn's Lemma

## Maximal objects from upper bounds of chains

Let $P$ carry a strict partial order $<$. A member $m$ is **maximal**
if there is no $p\in P$ with $m<p$. There may be several incomparable
maximal members. A **chain** is a nonempty subset of $P$ on which the
order is linear. An upper bound of a chain belongs to $P$ and is at
least every member of the chain; it need not belong to the chain itself.

**Theorem 5.4 (Zorn).** Assume AC. If $P$ is nonempty and every
nonempty chain in $P$ has an upper bound in $P$, then $P$ has a
maximal member.

The proof follows the source's transfinite construction. At each stage,
select an element strictly above all earlier values, provided one exists.
The values then form a strictly increasing chain. Hartogs's ordinal
again bounds the construction: a new distinct member of $P$ cannot be
selected at every stage below $h(P)$.

There is a small point to make explicit at a limit stage. The hypothesis
gives a non-strict upper bound, whereas the recursion asks for a strict
upper bound. We do not assume these are the same. Instead, stop at the
first stage with no strict upper bound, take a non-strict upper bound
of the chain already constructed, and prove that this bound is maximal.

<details class="proof" markdown="1">
<summary>Proof of Zorn's Lemma</summary>

Choose once from every nonempty subset of $P$. For a previous history
$f\mathbin{\upharpoonright}\alpha$, separate the set of members
of $P$ strictly above every value in that history. If it is nonempty,
the choice function selects the next value.

Suppose these strict-upper-bound sets stayed nonempty at every stage
below $h(P)$. The recursive values would lie in $P$ and would be
strictly increasing. Irreflexivity then makes the graph injective,
contradicting Hartogs's theorem. Let $\theta$ be the first stage at
which the strict-upper-bound set is empty.

The history range $C$ at $\theta$ is a linearly ordered subset of
$P$. It is nonempty: if it were empty, every member of the nonempty
set $P$ would vacuously be a strict upper bound. Take an upper bound
$c\in P$ of $C$, using the hypothesis. If $c<d$ for some $d\in P$,
then every $x\in C$ satisfies $x\le c<d$ and hence $x<d$.
That would make $d$ a strict upper bound of $C$, contrary to the
stopping condition. Therefore $c$ is maximal.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, chain terminology before Theorem 5.4, p. 49.
**Definition:** A nonempty subset on which the given order is linear.
**Rationale:** Separates the source's nonempty-chain convention from the
ambient nonempty partial-order assumption.
**Formalization:** The subset and its inherited order are explicit. -/
def IsNonemptyChain (r : V → V → Prop) (P C : V) : Prop :=
  C ⊆ˢ P ∧ (∃ x, x ∈ˢ C) ∧ IsLinearOrderOn r C

/-- **Source:** Jech, Chapter 5, hypothesis of Theorem 5.4, p. 49.
**Definition:** Every nonempty chain has an upper bound in the ambient set.
**Rationale:** This is precisely the extension property used by Zorn.
**Formalization:** Upper bounds are non-strict and may lie outside the chain. -/
def HasChainUpperBounds (r : V → V → Prop) (P : V) : Prop :=
  ∀ C : V, IsNonemptyChain r P C → ∃ c, IsUpperBoundOf r P C c

/-- **Source:** Jech, Chapter 5, recursive choices in Theorem 5.4, p. 49.
**Definition:** Members of P strictly above every value of the history f.
**Rationale:** This is the set from which the next chain value is selected.
**Formalization:** Separation is bounded by P and the history is set-coded. -/
noncomputable def strictUpperChoices (r : V → V → Prop) (P f : V) : V :=
  sep P (fun y => ∀ x, x ∈ˢ ran f → r x y)

/-- **Source:** Jech, Chapter 5, recursive choices in Theorem 5.4, p. 49.
**Statement:** The next-choice set consists exactly of strict upper bounds
of the history range that belong to P.
**Proof:** Expand its bounded Separation definition.
**Formalization:** Strictness differs deliberately from ordinary upper bounds. -/
theorem mem_strictUpperChoices {r : V → V → Prop} {P f y : V} :
    y ∈ˢ strictUpperChoices r P f ↔ y ∈ˢ P ∧ ∀ x, x ∈ˢ ran f → r x y := mem_sep

/-- **Source:** Jech, Chapter 5, bounded recursive proof of Theorem 5.4, p. 49.
**Definition:** Recursively select strict upper bounds of the earlier
history, on the Hartogs bound for P.
**Rationale:** The first failed extension will yield a maximal element.
**Formalization:** Values after failure are totalized and discarded. -/
noncomputable def chainChoiceSequence (r : V → V → Prop) (c P : V) : V :=
  recursionSequence (fun f => value c (strictUpperChoices r P f)) (hartogs_ordinal P)

private theorem chainChoiceSequence_function (r : V → V → Prop) (c P : V) :
    IsFunction (chainChoiceSequence r c P) := recursionSequence_isFunction _ _

private theorem chainChoiceSequence_domain (r : V → V → Prop) (c P : V) :
    dom (chainChoiceSequence r c P) = hartogs P := dom_recursionSequence _ _

private theorem chainChoiceSequence_step {r : V → V → Prop} {c P a : V}
    (hc : IsChoiceFunction c (nonemptySubsets P)) (ha : a ∈ˢ hartogs P)
    (hext : ∃ y, y ∈ˢ strictUpperChoices r P (restrict (chainChoiceSequence r c P) a)) :
    value (chainChoiceSequence r c P) a ∈ˢ P ∧
      ∀ x, x ∈ˢ ran (restrict (chainChoiceSequence r c P) a) →
        r x (value (chainChoiceSequence r c P) a) := by
  have hs : strictUpperChoices r P (restrict (chainChoiceSequence r c P) a) ∈ˢ
      nonemptySubsets P := mem_nonemptySubsets.mpr
        ⟨sep_subset, nonempty_iff_ne_empty.mp hext⟩
  have heq : value (chainChoiceSequence r c P) a =
      value c (strictUpperChoices r P (restrict (chainChoiceSequence r c P) a)) :=
    recursionSequence_equation _ _ ha
  rw [heq]
  exact mem_strictUpperChoices.mp (hc.2.2 _ hs)

private theorem chainChoiceSequence_increasing {r : V → V → Prop} {c P a b : V}
    (hc : IsChoiceFunction c (nonemptySubsets P)) (hb : b ∈ˢ hartogs P)
    (hab : a ∈ˢ b)
    (hext : ∃ y, y ∈ˢ strictUpperChoices r P (restrict (chainChoiceSequence r c P) b)) :
    r (value (chainChoiceSequence r c P) a) (value (chainChoiceSequence r c P) b) := by
  apply (chainChoiceSequence_step hc hb hext).2
  have ha := (hartogs_ordinal P).transitive b a hb hab
  exact mem_ran.mpr ⟨a, kpair_mem_restrict.mpr
    ⟨pair_value_mem (chainChoiceSequence_function r c P)
      ((chainChoiceSequence_domain r c P).symm ▸ ha), hab⟩⟩

private theorem chainChoiceSequence_stops {r : V → V → Prop} {c P : V}
    (hr : IsStrictOrderOn r P) (hc : IsChoiceFunction c (nonemptySubsets P)) :
    ∃ a, a ∈ˢ hartogs P ∧
      ¬ ∃ y, y ∈ˢ strictUpperChoices r P (restrict (chainChoiceSequence r c P) a) := by
  classical
  apply Classical.byContradiction
  intro hnot
  have hext : ∀ a, a ∈ˢ hartogs P →
      ∃ y, y ∈ˢ strictUpperChoices r P (restrict (chainChoiceSequence r c P) a) := by
    intro a ha
    exact Classical.byContradiction (fun h => hnot ⟨a, ha, h⟩)
  have hv : ∀ a, a ∈ˢ hartogs P → value (chainChoiceSequence r c P) a ∈ˢ P :=
    fun a ha => (chainChoiceSequence_step hc ha (hext a ha)).1
  apply hartogs_not_cardinalLE P
  refine ⟨graph (hartogs P) (value (chainChoiceSequence r c P)),
    graph_isInjectionFrom hv ?_⟩
  intro a b ha hb he
  rcases ((hartogs_ordinal P).mem ha).trichotomy ((hartogs_ordinal P).mem hb)
      with hab | hab | hba
  · have hlt := chainChoiceSequence_increasing hc hb hab (hext b hb)
    rw [he] at hlt
    exact (hr.irrefl (hv b hb) hlt).elim
  · exact hab
  · have hlt := chainChoiceSequence_increasing hc ha hba (hext a ha)
    rw [he] at hlt
    exact (hr.irrefl (hv b hb) hlt).elim

/-- **Source:** Jech, Chapter 5, Theorem 5.4 (Zorn's Lemma), p. 49.
**Statement:** A nonempty partial order whose nonempty chains have upper
bounds has a maximal element, assuming AC.
**Proof:** Select strict upper bounds until the first failure below the
Hartogs bound; any upper bound of that chain is maximal.
**Formalization:** Correctly separates strict recursive extension from
the non-strict bound supplied by the hypothesis.
**Axiom note:** The only simultaneous selection uses the explicit AC premise. -/
theorem zorn {r : V → V → Prop} {P : V} (hAC : AxiomOfChoice V)
    (hr : IsStrictOrderOn r P) (hne : ∃ x, x ∈ˢ P)
    (hchains : HasChainUpperBounds r P) : ∃ m, IsMaximalIn r P m := by
  classical
  obtain ⟨c, hc⟩ := hAC (nonemptySubsets P)
    (fun h => (mem_nonemptySubsets.mp h).2 rfl)
  let f := chainChoiceSequence r c P
  have hf : IsFunction f := chainChoiceSequence_function r c P
  have hdom : dom f = hartogs P := chainChoiceSequence_domain r c P
  obtain ⟨a, ha, hstop, hleast⟩ := (hartogs_ordinal P).wellOrder.least_of_predicate
    (fun a => ¬ ∃ y, y ∈ˢ strictUpperChoices r P (restrict f a))
    (chainChoiceSequence_stops hr hc)
  have haO := (hartogs_ordinal P).mem ha
  have hext : ∀ b, b ∈ˢ a → ∃ y, y ∈ˢ strictUpperChoices r P (restrict f b) := by
    intro b hb
    apply Classical.byContradiction
    intro hfail
    rcases hleast b ((hartogs_ordinal P).transitive a b ha hb) hfail with he | hab
    · subst b
      exact haO.not_mem_self hb
    · exact haO.not_mem_self (haO.transitive b a hb hab)
  have hv : ∀ b, b ∈ˢ a → value f b ∈ˢ P := by
    intro b hb
    exact (chainChoiceSequence_step hc ((hartogs_ordinal P).transitive a b ha hb)
      (hext b hb)).1
  have hinc : ∀ b d, b ∈ˢ a → d ∈ˢ a → b ∈ˢ d → r (value f b) (value f d) := by
    intro b d _ hd hbd
    exact chainChoiceSequence_increasing hc ((hartogs_ordinal P).transitive a d ha hd)
      hbd (hext d hd)
  let C := ran (restrict f a)
  have hpre : ∀ x, x ∈ˢ C → ∃ b, b ∈ˢ a ∧ value f b = x := by
    intro x hx
    obtain ⟨b, hb⟩ := mem_ran.mp hx
    have hp := kpair_mem_restrict.mp hb
    exact ⟨b, hp.2, value_eq_of_pair hf hp.1⟩
  have hCP : C ⊆ˢ P := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := hpre x hx
    exact hv b hb
  have hCne : ∃ x, x ∈ˢ C := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨p, hp⟩ := hne
    exact hstop ⟨p, mem_strictUpperChoices.mpr
      ⟨hp, fun x hx => (hn ⟨x, hx⟩).elim⟩⟩
  have hlin : IsLinearOrderOn r C := {
    toIsStrictOrderOn := hr.mono hCP
    trichotomy := by
      intro x y hx hy
      obtain ⟨b, hb, rfl⟩ := hpre x hx
      obtain ⟨d, hd, rfl⟩ := hpre y hy
      rcases (haO.mem hb).trichotomy (haO.mem hd) with hbd | he | hdb
      · exact Or.inl (hinc b d hb hd hbd)
      · exact Or.inr (Or.inl (congrArg (value f) he))
      · exact Or.inr (Or.inr (hinc d b hd hb hdb)) }
  obtain ⟨m, hm, hbound⟩ := hchains C ⟨hCP, hCne, hlin⟩
  refine ⟨m, hm, ?_⟩
  intro y hy hmy
  apply hstop
  refine ⟨y, mem_strictUpperChoices.mpr ⟨hy, ?_⟩⟩
  intro x hx
  rcases hbound x hx with he | hxm
  · exact he.symm ▸ hmy
  · exact hr.trans (hCP x hx) hm hy hxm hmy

/-- **Source:** Jech, Chapter 5, Theorem 5.4, p. 49.
**Statement:** Zorn's conclusion holds for an actual set-coded order relation.
**Proof:** Apply the proved partial-order theorem to pair membership in R.
**Formalization:** Both relation and carrier are internal sets. -/
theorem zorn_internal {R P : V} (hAC : AxiomOfChoice V)
    (hr : IsRelationOn R P ∧ IsStrictOrderOn (RelationHolds R) P)
    (hne : ∃ x, x ∈ˢ P) (hchains : HasChainUpperBounds (RelationHolds R) P) :
    ∃ m, IsMaximalIn (RelationHolds R) P m := zorn hAC hr.2 hne hchains

end Jech.Chapter05
