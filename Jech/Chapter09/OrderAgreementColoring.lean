import Jech.Chapter09.PartitionRelations

/-!
# Coloring pairs by agreement of two orders

The proof of Lemma 9.26(i) uses two orders on the same actual carrier:
its injective ordinal labels and a linear order extending the tree.
Color an unordered pair one when its increasing label orientation
also increases the second order, and zero otherwise.

This definition must not depend on which member of the unordered
pair is written first. We therefore ask whether the pair contains
two members in increasing label order that also compare in the
second order. For a displayed pair whose labels are already
increasing, exactly that orientation can qualify.

A homogeneous set forces consistent agreement or disagreement.
In the tree argument, two lexicographically separated large cones
will supply three increasing labels $u<v<w$, with $u,w$ from one
cone and $v$ from the other. The first pair has color one and the
second color zero, contradicting homogeneity.

<details class="proof" markdown="1">
<summary>The unordered-pair evaluation law</summary>

There are four choices of two displayed members of a pair.
The two repeated-member cases cannot have strictly increasing
ordinal labels. The reversed orientation is excluded by ordinal
asymmetry. Thus only the displayed increasing orientation remains.
Evaluating the internal graph gives the claimed color test.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

open scoped Classical

/-- **Source:** Jech, Chapter 9, the binary order-agreement coloring in Lemma 9.26(i), p.120.
**Definition:** Color a pair one if its increasing ordinal-label orientation also increases the given relation, and zero otherwise.
**Rationale:** An existential over the unordered pair makes the rule independent of a displayed ordering of its two members.
**Formalization:** Both the coloring and the label parameter are actual internal graphs; the comparison relation is carrier-facing. -/
noncomputable def orderAgreementColoring (r : V → V → Prop) (T e : V) : V :=
  graph (subsetsOfSize T (vsucc (vsucc empty))) (fun X =>
    if ∃ x, x ∈ˢ X ∧ ∃ y, y ∈ˢ X ∧ value e x ∈ˢ value e y ∧ r x y
    then vsucc empty else empty)

/-- **Source:** Jech, Chapter 9, typing of the coloring in Lemma 9.26(i), p.120.
**Statement:** Order agreement always defines a binary coloring of the actual two-element subsets of its carrier.
**Proof:** Both possible assigned values belong to the two-element ordinal.
**Formalization:** Typing does not require a linear order or a correct label graph; those enter the interpretation theorem. -/
theorem orderAgreementColoring_isColoring (r : V → V → Prop) (T e : V) :
    IsColoring (orderAgreementColoring r T e) T (vsucc (vsucc empty)) (vsucc (vsucc empty)) := by
  apply graph_isFunctionFrom
  intro X _
  change (if _ then vsucc empty else empty) ∈ˢ (vsucc (vsucc empty) : V)
  split <;> exact mem_two_iff.mpr (by first | exact Or.inr rfl | exact Or.inl rfl)

/-- **Source:** Jech, Chapter 9, interpretation of the pair colors in Lemma 9.26(i), p.120.
**Statement:** For two members with strictly increasing ordinal labels, the color is one exactly when their displayed orientation compares in the second relation.
**Proof:** The repeated and reversed orientations in the unordered pair are excluded by ordinal irreflexivity and asymmetry.
**Formalization:** The strict label comparison itself proves that the pair has two distinct members, so evaluation is within the exact coloring domain. -/
theorem orderAgreementColoring_value {r : V → V → Prop} {T k e x y : V}
    (hk : IsOrdinal k) (he : IsFunctionFrom e T k)
    (hx : x ∈ˢ T) (hy : y ∈ˢ T) (hxy : value e x ∈ˢ value e y) :
    value (orderAgreementColoring r T e) (upair x y) =
      if r x y then vsucc empty else empty := by
  have hxO := hk.mem (function_value_mem he hx)
  have hyO := hk.mem (function_value_mem he hy)
  have hne : x ≠ y := by
    intro h
    subst x
    exact hyO.not_mem_self hxy
  have hpair := mem_subsetsOfSize_two.mpr ⟨x, hx, y, hy, hne, rfl⟩
  have hp : (∃ p, p ∈ˢ upair x y ∧ ∃ q, q ∈ˢ upair x y ∧
      value e p ∈ˢ value e q ∧ r p q) ↔ r x y := by
    constructor
    · rintro ⟨p, hp, q, hq, hpq, hR⟩
      rcases mem_upair.mp hp with rfl | rfl <;> rcases mem_upair.mp hq with rfl | rfl
      · exact (hxO.not_mem_self hpq).elim
      · exact hR
      · exact (hyO.mem_asymm hxy hpq).elim
      · exact (hyO.not_mem_self hpq).elim
    · exact fun h => ⟨x, mem_upair.mpr (Or.inl rfl), y,
        mem_upair.mpr (Or.inr rfl), hxy, h⟩
  unfold orderAgreementColoring
  rw [value_graph_on _ _ hpair, propext hp]

end Jech.Chapter09

