import Jech.Chapter05.WellOrdering
import Jech.Chapter04.CountableOrderTypes

/-!
# Comparing subsets at their first difference

## Exercise 5.4: a linear order on a power set

**Statement.** If a set $A$ can be well-ordered, then its power set
$\mathcal P(A)$ can be linearly ordered.

Two distinct subsets differ somewhere. A well-order of $A$ gives
their difference a first location. Declare $X<Y$ if this first
location belongs to $X$. Thus membership is ordered before
nonmembership at the first differing coordinate. This is a
lexicographic order on subsets, with the source's chosen orientation.

The well-order on the coordinates is essential to this construction:
it ensures that a nonempty difference has a first location. The
resulting order on the power set is asserted to be linear. We do
not infer that this particular lexicographic order is itself a well-order.

<details class="proof" markdown="1">
<summary>Solution to Exercise 5.4</summary>

For distinct $X,Y\subseteq A$, take the least member $a$ of their
symmetric difference. The subsets agree at every earlier coordinate,
and exactly one contains $a$. This proves trichotomy. Irreflexivity
is immediate because no subset can both contain and omit $a$.

For transitivity, suppose $X<Y$ first differs at $a$ and $Y<Z$
first differs at $b$. They cannot have $a=b$: the first comparison
omits this point from $Y$, while the second includes it. If $a<b$,
$Y$ and $Z$ still agree at $a$, so $a$ is the first difference
of $X$ and $Z$ and belongs to $X$. If $b<a$, $X$ and $Y$
agree at $b$, giving the same conclusion with $b$. Earlier
coordinates agree in all three subsets by transitivity of the
coordinate order.

Finally encode this predicate as the actual set of ordered pairs
in $\mathcal P(A)\times\mathcal P(A)$. The relation-graph
bridge transfers all three order laws to that internal relation.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, Exercise 5.4, p. 59.
**Definition:** X precedes Y when some coordinate in X but not Y is
preceded only by coordinates on which the subsets agree.
**Rationale:** Gives the least-difference lexicographic orientation in the source.
**Formalization:** r orders the actual coordinate carrier A; X and Y remain internal sets. -/
def PowerSetLexLT (r : V → V → Prop) (A X Y : V) : Prop :=
  ∃ a, a ∈ˢ A ∧ a ∈ˢ X ∧ ¬ a ∈ˢ Y ∧
    ∀ b, b ∈ˢ A → r b a → (b ∈ˢ X ↔ b ∈ˢ Y)

/-- **Source:** Jech, Chapter 5, Exercise 5.4, p. 59.
**Statement:** A well-order of A induces the stated strict linear order on its power set.
**Proof:** Least symmetric differences give trichotomy; comparing two first
differences proves transitivity.
**Formalization:** Includes the empty carrier and all internal subsets, with no AC premise. -/
theorem powerSetLexLT_linear {r : V → V → Prop} {A : V} (hr : IsWellOrderOn r A) :
    IsLinearOrderOn (PowerSetLexLT r A) (power A) := by
  classical
  refine { irrefl := ?_, trans := ?_, trichotomy := ?_ }
  · intro X _ h
    obtain ⟨a, _, ha, hna, _⟩ := h
    exact hna ha
  · intro X Y Z _ _ _ hXY hYZ
    obtain ⟨a, ha, haX, haY, hpreA⟩ := hXY
    obtain ⟨b, hb, hbY, hbZ, hpreB⟩ := hYZ
    rcases hr.trichotomy ha hb with hab | he | hba
    · refine ⟨a, ha, haX, ?_, ?_⟩
      · intro haZ
        exact haY ((hpreB a ha hab).mpr haZ)
      · intro c hc hca
        exact (hpreA c hc hca).trans (hpreB c hc (hr.trans hc ha hb hca hab))
    · exact (haY (he.symm ▸ hbY)).elim
    · refine ⟨b, hb, (hpreA b hb hba).mpr hbY, hbZ, ?_⟩
      intro c hc hcb
      exact (hpreA c hc (hr.trans hc hb ha hcb hba)).trans (hpreB c hc hcb)
  · intro X Y hX hY
    by_cases he : X = Y
    · exact Or.inr (Or.inl he)
    let D := sep A (fun a => (a ∈ˢ X ∧ ¬ a ∈ˢ Y) ∨ (a ∈ˢ Y ∧ ¬ a ∈ˢ X))
    have hDne : ∃ a, a ∈ˢ D := by
      apply Classical.byContradiction
      intro hn
      apply he
      apply ext
      intro a
      constructor
      · intro haX
        apply Classical.byContradiction
        intro haY
        exact hn ⟨a, mem_sep.mpr ⟨mem_power.mp hX a haX, Or.inl ⟨haX, haY⟩⟩⟩
      · intro haY
        apply Classical.byContradiction
        intro haX
        exact hn ⟨a, mem_sep.mpr ⟨mem_power.mp hY a haY, Or.inr ⟨haY, haX⟩⟩⟩
    obtain ⟨a, haD, hleast⟩ := hr.least D sep_subset hDne
    have ha := (mem_sep.mp haD).1
    have hbelow : ∀ b, b ∈ˢ A → r b a → ¬ b ∈ˢ D := by
      intro b hb hba hbD
      rcases hleast b hbD with he | hab
      · exact hr.irrefl ha (he ▸ hba)
      · exact hr.toLinearOrderOn.toIsStrictOrderOn.asymm hb ha hba hab
    have hpre : ∀ b, b ∈ˢ A → r b a → (b ∈ˢ X ↔ b ∈ˢ Y) := by
      intro b hb hba
      constructor
      · intro hbX
        apply Classical.byContradiction
        intro hbY
        exact hbelow b hb hba (mem_sep.mpr ⟨hb, Or.inl ⟨hbX, hbY⟩⟩)
      · intro hbY
        apply Classical.byContradiction
        intro hbX
        exact hbelow b hb hba (mem_sep.mpr ⟨hb, Or.inr ⟨hbY, hbX⟩⟩)
    rcases (mem_sep.mp haD).2 with ⟨haX, haY⟩ | ⟨haY, haX⟩
    · exact Or.inl ⟨a, ha, haX, haY, hpre⟩
    · exact Or.inr (Or.inr ⟨a, ha, haY, haX, fun b hb hba => (hpre b hb hba).symm⟩)

/-- **Source:** Jech, Chapter 5, Exercise 5.4, p. 59.
**Statement:** The power set of a well-orderable set has an internal strict linear order.
**Proof:** Choose the given well-order witness, construct first-difference
comparison, and encode it by the relation-graph bridge.
**Formalization:** The final relation is an actual subset of the power-set square. -/
theorem exercise_5_4 {A : V} (hA : IsWellOrderable A) :
    ∃ R, IsRelationOn R (power A) ∧ IsLinearOrderOn (RelationHolds R) (power A) := by
  obtain ⟨R, _, hR⟩ := hA
  let r := PowerSetLexLT (RelationHolds R) A
  exact ⟨relationGraph r (power A), relationGraph_isRelationOn _ _,
    Jech.Chapter04.IsLinearOrderOn.relationGraph (powerSetLexLT_linear hR)⟩

end Jech.Chapter05
