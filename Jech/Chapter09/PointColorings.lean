import Jech.Chapter09.PartitionRelations

/-!
# One-point colorings and their fibers

A one-element subset is the singleton of its unique member. Thus a
coloring of one-element subsets is precisely a coloring of the points,
after replacing the domain by its singleton image. The two conversions
below are actual internal graphs.

For a nonempty requested target $B$, the one-point arrow relation has
a useful exact formulation: every function from the source into the
color carrier has a fiber containing a subset equinumerous with $B$.
Equivalently, $B$ injects into one of its fibers. This statement makes
it possible to apply the cardinal union and cofinality bounds directly.

<details class="proof" markdown="1">
<summary>Passing between homogeneous subsets and large fibers</summary>

From a homogeneous subset of the required nonzero size, obtain one of
its points using the given size bijection. Its value is the common
color, and every point of the subset belongs to that fiber. The size
bijection followed by inclusion gives the required injection.

Conversely, the range of an injection of the target into a fiber is
an actual subset of that fiber, equinumerous with the target. All of
its singleton configurations therefore have the same color. This
argument uses the given injections individually and requires no
additional Choice assumption.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, the arity-one characterization following equation (9.3), p.109.
**Definition:** Convert a point function into a singleton coloring by evaluating it at the union of the singleton.
**Rationale:** The union of a singleton is its unique point, so no inverse-selection operation is needed.
**Formalization:** The conversion is an actual graph on the internal one-subset family. -/
noncomputable def singletonColoring (A f : V) : V :=
  graph (subsetsOfSize A (vsucc empty)) (fun X => value f (sUnion X))

/-- **Source:** Jech, Chapter 9, point-to-singleton conversion in the arity-one discussion.
**Statement:** A function on the source gives a legitimate singleton coloring with the same color carrier.
**Proof:** Every one-element configuration is a singleton; its union is its unique source point.
**Formalization:** The domain conversion is proved for the actual internal family, including empty sources. -/
theorem singletonColoring_isColoring {A f I : V} (hf : IsFunctionFrom f A I) :
    IsColoring (singletonColoring A f) A (vsucc empty) I := by
  apply graph_isFunctionFrom
  intro X hX
  rw [subsetsOfSize_one] at hX
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hX
  rw [sUnion_sing]
  exact function_value_mem hf hx

/-- **Source:** Jech, Chapter 9, evaluation in the point-to-singleton conversion.
**Statement:** At a source singleton, the converted coloring has exactly the original point value.
**Proof:** Evaluate the graph on its exact singleton domain and take the union of the singleton.
**Formalization:** No functionality is needed for this on-domain evaluation identity. -/
theorem singletonColoring_value {A f x : V} (hx : x ∈ˢ A) :
    value (singletonColoring A f) (sing x) = value f x := by
  have hs : sing x ∈ˢ subsetsOfSize A (vsucc empty) := by
    rw [subsetsOfSize_one]
    exact mem_image.mpr ⟨x, hx, rfl⟩
  exact (value_graph_on _ _ hs).trans (congrArg (value f) (sUnion_sing x))

/-- **Source:** Jech, Chapter 9, the fiber formulation of the arity-one relation, p.109.
**Statement:** For a nonempty target, the singleton partition relation is equivalent to every point function having a fiber into which that target injects.
**Proof:** A homogeneous subset's chosen point gives its common fiber; conversely, take the range of the supplied injection into a fiber and convert the point values back to singleton colors.
**Formalization:** Nonemptiness is explicit, every fiber and range is internal, and no additional Choice is used. -/
theorem partitionRelation_one_iff_fibre {A B I : V} (hB : ∃ b, b ∈ˢ B) :
    PartitionRelation A B (vsucc empty) I ↔
      ∀ f, IsFunctionFrom f A I → ∃ i, i ∈ˢ I ∧ CardinalLE B (sep A (fun x => value f x = i)) := by
  constructor
  · intro hpart f hf
    obtain ⟨H, hH, hequi, hhom⟩ := hpart (singletonColoring A f) (singletonColoring_isColoring hf)
    obtain ⟨e, he⟩ := hequi.symm
    obtain ⟨b, hb⟩ := hB
    let x := value e b
    have hx : x ∈ˢ H := function_value_mem he.1 hb
    have hxA := hH x hx
    have hs (y : V) (hy : y ∈ˢ H) : sing y ∈ˢ subsetsOfSize H (vsucc empty) := by
      rw [subsetsOfSize_one]
      exact mem_image.mpr ⟨y, hy, rfl⟩
    refine ⟨value f x, function_value_mem hf hxA,
      (show CardinalLE B H from ⟨e, he.1, he.2.1⟩).trans (cardinalLE_of_subset ?_)⟩
    intro y hy
    have hv := hhom (sing y) (hs y hy) (sing x) (hs x hx)
    rw [singletonColoring_value (hH y hy), singletonColoring_value hxA] at hv
    exact mem_sep.mpr ⟨hH y hy, hv⟩
  · intro hlarge f hf
    let g := graph A (fun x => value f (sing x))
    have hg : IsFunctionFrom g A I := by
      apply graph_isFunctionFrom
      intro x hx
      apply function_value_mem hf
      rw [subsetsOfSize_one]
      exact mem_image.mpr ⟨x, hx, rfl⟩
    obtain ⟨i, _, hsize⟩ := hlarge g hg
    obtain ⟨H, hH, hequi⟩ := subset_equinumerous_of_cardinalLE hsize
    have hmono : IsMonochromaticOn f H (vsucc empty) i := by
      intro X hX
      obtain ⟨x, rfl⟩ := hasSize_one_iff.mp (mem_subsetsOfSize.mp hX).2
      have hx := mem_sep.mp (hH x ((mem_subsetsOfSize.mp hX).1 x (mem_sing.mpr rfl)))
      have hv : value g x = i := hx.2
      exact (value_graph_on _ _ hx.1).symm.trans hv
    exact ⟨H, Subset.trans hH sep_subset, hequi, hmono.homogeneous⟩

end Jech.Chapter09
