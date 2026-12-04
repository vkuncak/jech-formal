import Jech.Chapter09.PartitionRelations

/-!
# A pair coloring that detects function fibres

## Constant values or distinct values

Given a function $f$ on $A$, color a pair zero when its two points have
the same image and one when their images differ. A homogeneous set then
has one of two simple forms: the function is constant there, or it is
one-to-one there.

This observation connects partition properties to cardinal bounds. If a
function has fewer than $\kappa$ values and each fibre has size less than
$\kappa$, neither alternative can occur on a set of size $\kappa$.
It also explains the converse direction of the Ramsey-ultrafilter
characterization: a large homogeneous set for a partition-labeling
function must be a partial transversal when every fibre is small.

<details class="proof" markdown="1">
<summary>Proof of the dichotomy</summary>

If all points have equal images, we are in the constant case. Otherwise
choose two points with different images; their pair has color one.
Homogeneity makes every pair of distinct points have that color, so equal
images can only come from equal points. Conversely, constancy makes every
pair color zero, while injectivity makes every pair color one.

The coloring is defined on an unordered pair by asking whether all its
members have equal images. Its evaluation law proves that this symmetric
definition is exactly the familiar two-point test.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

open scoped Classical

/-- **Source:** Jech, Chapter 9, the pair partitions in Lemmas 9.2 and 9.9, pp.109,113.
**Definition:** A pair has color zero when all its members have the same function value, and color one otherwise.
**Rationale:** Homogeneity detects either a single fibre or an injective restriction.
**Formalization:** The symmetric predicate is evaluated on each actual unordered two-element subset. -/
noncomputable def sameFibreColoring (A f : V) : V :=
  graph (subsetsOfSize A (vsucc (vsucc empty))) (fun X =>
    if ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → value f x = value f y
      then empty else vsucc empty)

/-- **Source:** Jech, Chapter 9, pair-coloring construction in Lemmas 9.2 and 9.9, pp.109,113.
**Statement:** The same-fibre construction is a binary coloring of the source's pairs.
**Proof:** Each output is zero or one.
**Formalization:** The graph is typed independently of any functionality assumption on its value parameter. -/
theorem sameFibreColoring_isColoring (A f : V) :
    IsColoring (sameFibreColoring A f) A (vsucc (vsucc empty)) (vsucc (vsucc empty)) := by
  apply graph_isFunctionFrom
  intro X _
  change (if _ then empty else vsucc empty) ∈ˢ (vsucc (vsucc empty) : V)
  split <;> exact mem_two_iff.mpr (by first | exact Or.inl rfl | exact Or.inr rfl)

/-- **Source:** Jech, Chapter 9, meaning of the same-part test, pp.109,113.
**Statement:** The color of a displayed pair tests equality of its two function values.
**Proof:** Universal equality on the pair is equivalent to equality on the two displayed members.
**Formalization:** Distinctness is retained so that the pair belongs to the actual two-subset domain. -/
theorem sameFibreColoring_value {A f x y : V} (hx : x ∈ˢ A) (hy : y ∈ˢ A) (hne : x ≠ y) :
    value (sameFibreColoring A f) (upair x y) =
      (if value f x = value f y then empty else vsucc empty) := by
  have hp : (∀ p, p ∈ˢ upair x y → ∀ q, q ∈ˢ upair x y → value f p = value f q) ↔
      value f x = value f y := by
    constructor
    · exact fun h => h x (mem_upair.mpr (Or.inl rfl)) y (mem_upair.mpr (Or.inr rfl))
    · intro h p hp q hq
      rcases mem_upair.mp hp with rfl | rfl <;> rcases mem_upair.mp hq with rfl | rfl
      · rfl
      · exact h
      · exact h.symm
      · rfl
  unfold sameFibreColoring
  rw [value_graph_on _ _ (mem_subsetsOfSize_two.mpr ⟨x, hx, y, hy, hne, rfl⟩), propext hp]

/-- **Source:** Jech, Chapter 9, homogeneous-set alternatives in Lemmas 9.2 and 9.9, pp.109,113.
**Statement:** A subset is homogeneous for the same-fibre coloring exactly when all its values agree or its value assignment is injective.
**Proof:** A pair with distinct images fixes color one for every pair; in its absence all values agree. Both converse cases are immediate from the pair evaluation law.
**Formalization:** The empty and singleton cases remain valid without an implicit nonempty carrier hypothesis. -/
theorem sameFibreColoring_homogeneous_iff {A f H : V} (hH : H ⊆ˢ A) :
    IsHomogeneousOn (sameFibreColoring A f) H (vsucc (vsucc empty)) ↔
      (∀ x, x ∈ˢ H → ∀ y, y ∈ˢ H → value f x = value f y) ∨
      (∀ x y, x ∈ˢ H → y ∈ˢ H → value f x = value f y → x = y) := by
  constructor
  · intro hhom
    by_cases hex : ∃ x, x ∈ˢ H ∧ ∃ y, y ∈ˢ H ∧ value f x ≠ value f y
    · obtain ⟨x, hx, y, hy, hne⟩ := hex
      have hxy : x ≠ y := fun he => hne (he ▸ rfl)
      have hpair := mem_subsetsOfSize_two.mpr ⟨x, hx, y, hy, hxy, rfl⟩
      refine Or.inr ?_
      intro p q hp hq he
      apply Classical.byContradiction
      intro hpq
      have h := hhom _ (mem_subsetsOfSize_two.mpr ⟨p, hp, q, hq, hpq, rfl⟩) _ hpair
      rw [sameFibreColoring_value (hH p hp) (hH q hq) hpq,
        sameFibreColoring_value (hH x hx) (hH y hy) hxy,
        ite_eq_left he, ite_eq_right hne] at h
      exact natural_ne_vsucc empty_mem_omega h
    · refine Or.inl ?_
      intro x hx y hy
      exact Classical.byContradiction (fun he => hex ⟨x, hx, y, hy, he⟩)
  · intro h
    rcases h with hconstant | hinjective
    · apply IsMonochromaticOn.homogeneous (i := empty)
      intro X hX
      obtain ⟨x, hx, y, hy, hne, rfl⟩ := mem_subsetsOfSize_two.mp hX
      rw [sameFibreColoring_value (hH x hx) (hH y hy) hne,
        ite_eq_left (hconstant x hx y hy)]
    · apply IsMonochromaticOn.homogeneous (i := vsucc empty)
      intro X hX
      obtain ⟨x, hx, y, hy, hne, rfl⟩ := mem_subsetsOfSize_two.mp hX
      rw [sameFibreColoring_value (hH x hx) (hH y hy) hne,
        ite_eq_right (fun he => hne (hinjective x y hx hy he))]

end Jech.Chapter09
