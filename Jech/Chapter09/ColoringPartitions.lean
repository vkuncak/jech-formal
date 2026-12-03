import Jech.Chapter09.PartitionRelations

/-!
# Passing between partitions and colorings

The source uses the word *partition* both for a family of disjoint
nonempty pieces and for a function assigning a color to each point.
These descriptions agree, but the empty fibers of a function must be
discarded: a partition does not contain empty pieces.

Given a partition $P$ of $A$, each point $x\in A$ belongs to exactly
one part. The function taking $x$ to that part is an internal map
$A\to P$. There is no choice among competing parts; disjointness
gives uniqueness. One can even define its value without a witness
selection, as the union of the subfamily of parts containing $x$.

Conversely, for an internal function $f:A\to I$, collect the fibers
over the colors that actually occur in $\operatorname{ran}(f)$.
Each is nonempty, two different fibers are disjoint, and their union
is $A$. A finite color carrier gives a finite family of fibers.

<details class="proof" markdown="1">
<summary>Proof of the two constructions</summary>

If $x$ belongs to a part $C$, every other part containing $x$ equals
$C$ by disjointness. Thus the union defining the part-valued map is
exactly $C$. Coverage of $A$ supplies such a part for every input.

For a function, an occurring color has a preimage and hence a nonempty
fiber. A point in two fibers would have two different function values,
so distinct fibers cannot meet. Every point lies in the fiber of its
own value. Finally, the occurring colors form a subset of the finite
color carrier, and their image under fiber formation is finite.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, equivalence of partitions and colorings, p.107.
**Definition:** The part containing x is the union of the subfamily of partition members containing x.
**Rationale:** For a partition this subfamily has exactly one member.
**Formalization:** Separation and Union define the value without any arbitrary selection. -/
noncomputable def partitionBlock (P x : V) : V := sUnion (sep P (fun C => x ∈ˢ C))

/-- **Source:** Jech, Chapter 9, unique color assigned by a partition, p.107.
**Statement:** The part-valued assignment equals any partition member containing its input.
**Proof:** A shared input identifies all contributing parts by pairwise disjointness.
**Formalization:** This gives the exact internal set value of the canonical assignment. -/
theorem partitionBlock_eq {P A C x : V} (hP : IsPartition P A)
    (hC : C ∈ˢ P) (hx : x ∈ˢ C) : partitionBlock P x = C := by
  apply ext
  intro y
  constructor
  · intro hy
    obtain ⟨D, hD, hyD⟩ := mem_sUnion.mp hy
    obtain ⟨hDP, hxD⟩ := mem_sep.mp hD
    have he := partition_parts_eq_of_common_member hP hDP hC hxD hx
    exact he ▸ hyD
  · intro hy
    exact mem_sUnion.mpr ⟨C, mem_sep.mpr ⟨hC, hx⟩, hy⟩

/-- **Source:** Jech, Chapter 9, function associated with a partition, p.107.
**Definition:** The partition coloring maps each carrier point to its unique part.
**Rationale:** The parts themselves serve as the color labels.
**Formalization:** Replacement forms an ordinary internal graph on the exact carrier A. -/
noncomputable def partitionColoring (P A : V) : V := graph A (partitionBlock P)

/-- **Source:** Jech, Chapter 9, typing of the partition coloring, p.107.
**Statement:** A partition of A gives a function from A into its family of parts.
**Proof:** Coverage supplies a containing part, and the canonical block formula identifies the value with it.
**Formalization:** No Choice assumption is needed for this unique-value construction. -/
theorem partitionColoring_function {P A : V} (hP : IsPartition P A) :
    IsFunctionFrom (partitionColoring P A) A P := by
  apply graph_isFunctionFrom
  intro x hx
  obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp (hP.2.2.symm ▸ hx)
  rw [partitionBlock_eq hP hC hxC]
  exact hC

/-- **Source:** Jech, Chapter 9, recovering a part from its color, p.107.
**Statement:** A point receives the color C exactly when it belongs to the partition part C.
**Proof:** Evaluate the graph and use uniqueness of the containing part in both directions.
**Formalization:** Both carrier membership and membership of C in the partition are explicit. -/
theorem partitionColoring_value_eq_iff {P A C x : V} (hP : IsPartition P A)
    (hC : C ∈ˢ P) (hx : x ∈ˢ A) :
    value (partitionColoring P A) x = C ↔ x ∈ˢ C := by
  change value (graph A (partitionBlock P)) x = C ↔ x ∈ˢ C
  rw [value_graph_on _ _ hx]
  constructor
  · intro he
    obtain ⟨D, hD, hxD⟩ := mem_sUnion.mp (hP.2.2.symm ▸ hx)
    have hDC : D = C := (partitionBlock_eq hP hD hxD).symm.trans he
    exact hDC ▸ hxD
  · exact fun hxC => partitionBlock_eq hP hC hxC

/-- **Source:** Jech, Chapter 9, fibers of a coloring, p.107.
**Definition:** The coloring partition is the family of fibers over values in the actual range.
**Rationale:** Indexing by occurring values discards empty color classes.
**Formalization:** The family is an actual Replacement image of the range set. -/
noncomputable def coloringFibres (f A : V) : V :=
  image (fun i => sep A (fun x => value f x = i)) (ran f)

/-- **Source:** Jech, Chapter 9, converting a function into a partition, p.107.
**Statement:** The nonempty fibers of a function with domain A form a partition of A.
**Proof:** A range value has a preimage; equal values identify any overlapping fibers; every input belongs to its own value fiber.
**Formalization:** The domain equality prevents extra graph inputs from creating spurious empty fibers. -/
theorem coloringFibres_isPartition {f A I : V} (hf : IsFunctionFrom f A I) :
    IsPartition (coloringFibres f A) A := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hC
    obtain ⟨x, hx⟩ := mem_ran.mp hi
    refine ⟨x, mem_sep.mpr ⟨hf.2.1 ▸ mem_dom.mpr ⟨i, hx⟩, ?_⟩⟩
    exact value_eq_of_pair hf.1 hx
  · intro C D hC hD hne x hxC hxD
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hC
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hD
    have hij := (mem_sep.mp hxC).2.symm.trans (mem_sep.mp hxD).2
    exact hne (congrArg (fun i => sep A (fun x => value f x = i)) hij)
  · apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hC
      exact (mem_sep.mp hxC).1
    · intro hx
      have hv := value_mem_ran hf.1 (hf.2.1.symm ▸ hx)
      exact mem_sUnion.mpr ⟨sep A (fun y => value f y = value f x),
        mem_image.mpr ⟨value f x, hv, rfl⟩, mem_sep.mpr ⟨hx, rfl⟩⟩

/-- **Source:** Jech, Chapter 9, finite partitions associated with finite colorings, p.107.
**Statement:** A finite color carrier yields a finite family of nonempty fibers.
**Proof:** The range is a subset of the finite color set, and fiber formation is a finite image.
**Formalization:** The conclusion uses the original internal FiniteSet predicate. -/
theorem coloringFibres_finite {f A I : V} (hf : IsFunctionFrom f A I)
    (hI : FiniteSet I) : FiniteSet (coloringFibres f A) :=
  finiteSet_image (finiteSet_subset hI hf.2.2) _

end Jech.Chapter09
