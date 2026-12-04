import Jech.Chapter09.FiniteArityColoring
import Jech.Chapter09.BinaryColorings

/-!
# Cardinal properties expressed by partitions

## Definition 9.8: weak compactness

The positive Erdős–Rado results will produce homogeneous sets smaller
than the source cardinal. A different phenomenon occurs when every
two-coloring of pairs retains the full cardinal size.

A cardinal $\kappa$ is **weakly compact** when it is uncountable and

$$\kappa\longrightarrow(\kappa)^2.$$

Uncountability is part of the definition: ordinary Ramsey theory already
gives the same pair relation at $\omega$. The name refers to an equivalent
compactness property for infinitary languages studied later in the book.
Here it is the partition property that defines the notion.

## Ramsey cardinals

An infinite cardinal $\kappa$ is **Ramsey** when

$$\kappa\longrightarrow(\kappa)^{<\omega}.$$

One homogeneous point set must work separately for every finite arity.
Exercise 9.13 ruled this out at $\omega$. Every Ramsey cardinal is
therefore uncountable, and it is weakly compact because the simultaneous
property implies the pair property.

<details class="proof" markdown="1">
<summary>From the simultaneous property to a fixed arity</summary>

Start with a coloring defined only on the $n$-element subsets. Extend it
to all finite subsets by assigning a fixed default color at other sizes.
The simultaneous property gives a set homogeneous for the extension at
arity $n$. On configurations of that size the extension is exactly the
original coloring, so the same set works for the original problem.

For a Ramsey cardinal, specialize to two-element configurations. Its
inherited order-type requirement supplies the needed bijection, and the
failure at $\omega$ supplies the separate uncountability condition.

</details>

These are definitions and conditional implications. The development does
not assert that weakly compact or Ramsey cardinals exist.
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, Definition 9.8, p.113.
**Definition:** A weakly compact cardinal is an uncountable cardinal satisfying its own binary pair partition relation.
**Rationale:** The full homogeneous cardinality is retained by every binary pair coloring.
**Formalization:** Uncountability is the strict ordinal inequality omega in k, and cardinalhood is the existing internal initial-ordinal predicate. -/
def IsWeaklyCompactCardinal (k : V) : Prop :=
  IsCardinal k ∧ (omega : V) ∈ˢ k ∧ PartitionRelation k k (vsucc (vsucc empty)) (vsucc (vsucc empty))

/-- **Source:** Jech, Chapter 9, Ramsey cardinal definition following (9.14), p.121.
**Definition:** A Ramsey cardinal is an infinite cardinal satisfying its own simultaneous finite-arity binary arrow relation.
**Rationale:** One homogeneous point set works at every finite arity, with the color allowed to depend on the arity.
**Formalization:** Infinitude is explicit; uncountability is proved below rather than built into this source definition. -/
def IsRamseyCardinal (k : V) : Prop :=
  IsCardinal k ∧ (omega : V) ⊆ˢ k ∧ SimultaneousPartitionRelation k k (vsucc (vsucc empty))

/-- **Source:** Jech, Chapter 9, fixed-arity consequence of (9.14), p.121.
**Statement:** A simultaneous partition relation implies every fixed natural-arity ordinal-target relation, provided a default color is available.
**Proof:** Extend the coloring to all finite configurations by a fixed color outside the designated size.
**Formalization:** The extension is an actual internal graph; both the finite arity and the nonempty color-carrier boundary are explicit. -/
theorem SimultaneousPartitionRelation.fixed_arity {A a I n : V}
    (h : SimultaneousPartitionRelation A a I) (hn : n ∈ˢ (omega : V))
    (hI : ∃ i, i ∈ˢ I) : OrdinalPartitionRelation A a n I := by
  classical
  intro f hf
  obtain ⟨i, hi⟩ := hI
  let F : V → V := fun X => if HasSize X n then value f X else i
  let g := graph (finiteSubsets A) F
  have hg : IsFunctionFrom g (finiteSubsets A) I := by
    apply graph_isFunctionFrom
    intro X hX
    by_cases hs : HasSize X n
    · change (if HasSize X n then value f X else i) ∈ˢ I
      rw [ite_eq_left hs]
      exact function_value_mem hf (mem_subsetsOfSize.mpr ⟨(mem_finiteSubsets.mp hX).1, hs⟩)
    · change (if HasSize X n then value f X else i) ∈ˢ I
      rw [ite_eq_right hs]
      exact hi
  obtain ⟨H, hHA, hiso, hhom⟩ := h g hg
  refine ⟨H, hHA, hiso, ?_⟩
  apply (homogeneous_congr_values (f := g) (g := f) ?_).mp (hhom n hn)
  intro X hX
  obtain ⟨hXH, hsize⟩ := mem_subsetsOfSize.mp hX
  have hXA : X ⊆ˢ A := fun x hx => hHA x (hXH x hx)
  have hfin : X ∈ˢ finiteSubsets A := mem_finiteSubsets.mpr ⟨hXA, n, hn, hsize⟩
  change value (graph (finiteSubsets A) F) X = value f X
  rw [value_graph_on _ _ hfin]
  exact ite_eq_left hsize

/-- **Source:** Jech, Chapter 9, Ramsey cardinal discussion and Exercise 9.13, pp.121–122.
**Statement:** Omega is not a Ramsey cardinal.
**Proof:** Its simultaneous partition condition is refuted by the explicit size-membership coloring.
**Formalization:** This negative boundary requires no Choice hypothesis. -/
theorem omega_not_ramseyCardinal : ¬ IsRamseyCardinal (omega : V) :=
  fun h => no_simultaneous_ramsey_omega h.2.2

/-- **Source:** Jech, Chapter 9, uncountability implicit in the Ramsey-cardinal implication, p.121.
**Statement:** Every Ramsey cardinal is strictly above omega.
**Proof:** Its infinite-cardinal condition gives omega at most k; equality would contradict the checked failure at omega.
**Formalization:** The conclusion is the actual ordinal membership omega in k. -/
theorem IsRamseyCardinal.uncountable {k : V} (hk : IsRamseyCardinal k) : (omega : V) ∈ˢ k := by
  rcases (ordinal_omega.subset_iff hk.1.ordinal).mp hk.2.1 with he | hlt
  · exact (omega_not_ramseyCardinal (he.symm ▸ hk)).elim
  · exact hlt

/-- **Source:** Jech, Chapter 9, every Ramsey cardinal is weakly compact, p.121.
**Statement:** The Ramsey-cardinal predicate implies the weakly compact cardinal predicate.
**Proof:** Use the proved uncountability and specialize simultaneous homogeneity to pairs, then forget the order from the target isomorphism.
**Formalization:** This is a conditional implication between predicates; no large-cardinal existence is asserted. -/
theorem IsRamseyCardinal.weaklyCompact {k : V} (hk : IsRamseyCardinal k) :
    IsWeaklyCompactCardinal k := by
  refine ⟨hk.1, hk.uncountable, ?_⟩
  exact (hk.2.2.fixed_arity (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega))
    ⟨empty, mem_two_iff.mpr (Or.inl rfl)⟩).cardinal

end Jech.Chapter09
