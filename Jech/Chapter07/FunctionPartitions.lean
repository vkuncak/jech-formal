import Jech.Chapter07.FreeUltrafilters
import Jech.Chapter03.OrdinalSelections

/-!
# Moving between functions and partitions

## Fibres are the parts of a function

A function partitions its domain according to equal values. Its
nonempty fibres are indexed by its actual range, so a function with
countable target gives an at most countable partition. Conversely,
label the parts of a partition by distinct values and send each point
to the label of its unique part. These are the two translations behind
the functional characterization of Ramsey ultrafilters.

The nonempty convention matters: an unused target value contributes
no partition part. Our fibre family is indexed by the actual range,
which removes empty fibres without any arbitrary choices.

<details class="proof" markdown="1">
<summary>Proof of the function–partition translations</summary>

A range value has a preimage, so its fibre is nonempty. Two fibres
sharing a point have the same value and are the same fibre. Every
domain point lies in the fibre of its own value. Countability follows
because the range is a subset of the target and taking images preserves
at most countable cardinality.

For a labeled partition, Chapter 1's equivalence relation associated
with the partition has exactly the original parts as its equivalence
classes. Evaluating the labeling graph at that class gives the unique
label. Thus the resulting map has the stated domain and target, and
is constant with the intended label on each part.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, functional reformulation in Exercise 7.9, p.86.
**Definition:** The fibre partition consists of singleton inverse images indexed by the actual range.
**Rationale:** Range indexing retains exactly the nonempty fibres of a function.
**Formalization:** Replacement gives an actual family of actual inverse-image sets. -/
noncomputable def functionFibres (f : V) : V :=
  image (fun y => inverseImage f (sing y)) (ran f)

/-- **Source:** Jech, Chapter 7, fibres in Exercise 7.9, p.86.
**Statement:** A fibre-family member is the singleton inverse image of a range value.
**Proof:** Expand Replacement-image membership.
**Formalization:** The equality identifies the actual partition part. -/
theorem mem_functionFibres {f A : V} :
    A ∈ˢ functionFibres f ↔ ∃ y, y ∈ˢ ran f ∧ A = inverseImage f (sing y) := mem_image

/-- **Source:** Jech, Chapter 7, partition induced by a function in Exercise 7.9, p.86.
**Statement:** The nonempty fibres of an internal function partition its domain.
**Proof:** Range witnesses give nonemptiness, shared fibre members identify labels, and every input has its own value.
**Formalization:** Proves all three clauses of the internal partition predicate. -/
theorem functionFibres_isPartition {f S T : V} (hf : IsFunctionFrom f S T) :
    IsPartition (functionFibres f) S := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨y, hy, rfl⟩ := mem_functionFibres.mp hA
    obtain ⟨x, hp⟩ := mem_ran.mp hy
    exact ⟨x, (preimage_mem_iff hf).mpr
      ⟨hf.2.1 ▸ mem_dom.mpr ⟨y, hp⟩, mem_sing.mpr (value_eq_of_pair hf.1 hp)⟩⟩
  · intro A B hA hB hne x hxA hxB
    obtain ⟨y, _hy, rfl⟩ := mem_functionFibres.mp hA
    obtain ⟨z, _hz, rfl⟩ := mem_functionFibres.mp hB
    have hxy := mem_sing.mp ((preimage_mem_iff hf).mp hxA).2
    have hxz := mem_sing.mp ((preimage_mem_iff hf).mp hxB).2
    exact hne (congrArg (fun y => inverseImage f (sing y)) (hxy.symm.trans hxz))
  · apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
      obtain ⟨y, _hy, rfl⟩ := mem_functionFibres.mp hA
      exact ((preimage_mem_iff hf).mp hxA).1
    · intro hx
      exact mem_sUnion.mpr ⟨inverseImage f (sing (value f x)),
        mem_functionFibres.mpr
          ⟨value f x, value_mem_ran hf.1 (hf.2.1.symm ▸ hx), rfl⟩,
        (preimage_mem_iff hf).mpr ⟨hx, mem_sing.mpr rfl⟩⟩

/-- **Source:** Jech, Chapter 7, countability of the fibre partition in Exercise 7.9, p.86.
**Statement:** A function into an at most countable target has at most countably many nonempty fibres.
**Proof:** Its range is a target subset, and its fibre family is an image of that range.
**Formalization:** No selection of fibre representatives or additional Choice is used. -/
theorem functionFibres_atMostCountable {f S T : V}
    (hf : IsFunctionFrom f S T) (hT : AtMostCountable T) :
    AtMostCountable (functionFibres f) :=
  atMostCountable_image (atMostCountable_subset hT hf.2.2)
    (fun y => inverseImage f (sing y))

/-- **Source:** Jech, Chapter 7, labeling a partition for Exercise 7.9, p.86.
**Definition:** The label map sends a point to the e-label of its partition equivalence class.
**Rationale:** Canonical equivalence classes supply the part without choosing representatives.
**Formalization:** The domain graph is formed by Replacement; e is a separate actual labeling graph. -/
noncomputable def partitionLabelMap (P S e : V) : V :=
  graph S (fun x => value e (equivClass (partitionRelation P S) S x))

/-- **Source:** Jech, Chapter 7, label value on a partition part in Exercise 7.9, p.86.
**Statement:** Every point in a part receives that part's prescribed label.
**Proof:** Evaluate the graph and use the Chapter 1 equivalence-class identity.
**Formalization:** The equality refers to the actual internal graph value. -/
theorem partitionLabelMap_value {P S e C x : V} (hP : IsPartition P S)
    (hC : C ∈ˢ P) (hx : x ∈ˢ C) :
    value (partitionLabelMap P S e) x = value e C := by
  unfold partitionLabelMap
  rw [value_graph_on _ _ (partition_part_subset hP hC x hx),
    equivClass_partitionRelation hP hC hx]

/-- **Source:** Jech, Chapter 7, labeled partition function in Exercise 7.9, p.86.
**Statement:** A function labeling the partition parts gives a function on the original carrier with the same target.
**Proof:** Coverage supplies the part containing each input, whose label belongs to the target.
**Formalization:** Domain and target are exact internal carriers. -/
theorem partitionLabelMap_function {P S e T : V} (hP : IsPartition P S)
    (he : IsFunctionFrom e P T) : IsFunctionFrom (partitionLabelMap P S e) S T := by
  apply graph_isFunctionFrom
  intro x hx
  obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp (hP.2.2.symm ▸ hx)
  rw [equivClass_partitionRelation hP hC hxC]
  exact function_value_mem he hC

/-!
## From at most one point to exactly one point

An injectivity argument often gives a large set meeting each partition
part in **at most** one point. The source definition of a Ramsey
ultrafilter asks for **exactly** one point in every part. On $\omega$
we can fill the missing parts canonically: use their least points.
Keep the unique existing point wherever the original set already
meets a part. The completed transversal contains the original set,
so upward closure preserves largeness.

<details class="proof" markdown="1">
<summary>Proof of completion to an exact transversal</summary>

For each part choose its least point subject to the condition that,
if the part meets the original set, the point lies in that set. This
condition is inhabited in either case. In a part already met, the
at-most-one hypothesis makes the chosen point equal to the existing
point. Take the image of the chosen-point assignment over the actual
partition family. Distinct parts cannot contribute a point to each
other, so the intersection with each part is precisely its chosen
singleton. Least natural selection requires no set-theoretic Choice.

</details>
-/

/-- **Source:** Jech, Chapter 7, exact-transversal convention in Exercise 7.9 and Theorem 7.8, pp.77,86.
**Statement:** A partial transversal of a partition of omega extends to an exact transversal containing it.
**Proof:** In each part retain the existing point if present; otherwise use its least natural point.
**Formalization:** The whole transversal is a Replacement image of canonical least selections, with exact singleton intersections. -/
theorem complete_partial_transversal {P X : V} (hP : IsPartition P omega)
    (hX : X ⊆ˢ (omega : V))
    (hthin : ∀ C, C ∈ˢ P → ∀ x y, x ∈ˢ inter X C → y ∈ˢ inter X C → x = y) :
    ∃ Y, Y ⊆ˢ (omega : V) ∧ X ⊆ˢ Y ∧
      ∀ C, C ∈ˢ P → ∃ a, inter Y C = sing a := by
  classical
  let pick := fun C => ordinalLeast (omega : V)
    (fun a => a ∈ˢ C ∧ (inter X C ≠ empty → a ∈ˢ X))
  have hp : ∀ C, C ∈ˢ P → pick C ∈ˢ C ∧ (inter X C ≠ empty → pick C ∈ˢ X) := by
    intro C hC
    apply (ordinalLeast_spec ordinal_omega
      (fun a => a ∈ˢ C ∧ (inter X C ≠ empty → a ∈ˢ X)) ?_).2.1
    by_cases hne : inter X C ≠ empty
    · obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hne
      have hh := mem_inter.mp ha
      exact ⟨a, hX a hh.1, hh.2, fun _ => hh.1⟩
    · obtain ⟨a, ha⟩ := hP.1 C hC
      exact ⟨a, partition_part_subset hP hC a ha, ha, fun h => (hne h).elim⟩
  let Y := image pick P
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hy
    exact partition_part_subset hP hC _ (hp C hC).1
  · intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp (hP.2.2.symm ▸ hX x hx)
    have hne : inter X C ≠ empty := fun he =>
      not_mem_empty x (he ▸ mem_inter.mpr ⟨hx, hxC⟩)
    have he : x = pick C := hthin C hC x (pick C) (mem_inter.mpr ⟨hx, hxC⟩)
      (mem_inter.mpr ⟨(hp C hC).2 hne, (hp C hC).1⟩)
    exact mem_image.mpr ⟨C, hC, he⟩
  · intro C hC
    refine ⟨pick C, ?_⟩
    apply ext
    intro x
    constructor
    · intro hx
      have hh := mem_inter.mp hx
      obtain ⟨B, hB, hxp⟩ := mem_image.mp hh.1
      have hxB : x ∈ˢ B := hxp.symm ▸ (hp B hB).1
      have he := partition_parts_eq_of_common_member hP hB hC hxB hh.2
      exact mem_sing.mpr (hxp.trans (congrArg pick he))
    · intro hx
      rw [mem_sing.mp hx]
      exact mem_inter.mpr ⟨mem_image.mpr ⟨C, hC, rfl⟩, (hp C hC).1⟩

end Jech.Chapter07
