import Jech.Chapter04.BaireProductFormula

/-!
# The one-coordinate probability distribution

The product probability of the preceding section comes from the
distribution on the naturals that gives $j$ the mass $2^{-(j+1)}$.
We can identify this distribution directly within the construction:
project a Baire point to its first coordinate and transport the
proved Baire measure along that graph.

Every subset of omega is measurable. Indeed, the inverse image of
a set of possible first-coordinate values is the union of the
corresponding length-one cylinders. There are at most countably
many such cylinders. The new measurable family is therefore the
entire power set of omega, and the pushforward is a probability
measure on that power set.

The inverse image of a singleton is one length-one cylinder. Its
measure is exactly the one factor $2^{-(j+1)}$. Together with (4.10),
this verifies both parts of the source description: the actual
one-coordinate probability distribution and the actual complete
extension of its Borel product measure on Baire space.

<details class="proof" markdown="1">
<summary>First-coordinate fibers and normalization</summary>

For a natural $j$, form the actual graph on the one-element ordinal
whose only value is $j$. Its cylinder is precisely the set of Baire
points with first coordinate $j$. A fiber over any subset of omega
is the union of this family of singleton fibers. The sigma-algebra's
at most countable union theorem gives measurability without choosing
an enumeration of that subset.

The transported whole-space mass is one. Evaluating its singleton
fiber and the unary length of the one-entry graph gives the stated
dyadic mass. Its code consists of $j$ zeros and one separator, so
the length is exactly $j+1$, including the case $j=0$.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, the probability on the naturals
inducing (4.10), p.44. **Definition:** Project a Baire point to its
first natural coordinate.
**Rationale:** Its distribution is the one-coordinate marginal of
the constructed product measure.
**Formalization:** Replacement forms an actual graph on Baire space. -/
noncomputable def naturalProbabilityProjection : V :=
  graph baireSpace (fun f => value f empty)

/-- **Source:** Jech, Chapter 4, one-coordinate probability, p.44.
**Statement:** The projection graph is a function from Baire space
to omega. **Proof:** The first coordinate belongs to each sequence's
natural range. **Formalization:** Uses internal empty ordinal as the
zero coordinate and proves the exact graph domain. -/
theorem naturalProbabilityProjection_function :
    IsFunctionFrom (naturalProbabilityProjection : V) baireSpace omega :=
  graph_isFunctionFrom (fun _ hf => function_value_mem (mem_baireSpace.mp hf) empty_mem_omega)

private noncomputable def coordinatePrefix (n : V) : V :=
  graph (vsucc empty) (fun _ => n)

private theorem coordinatePrefix_function {n : V} (hn : n ∈ˢ (omega : V)) :
    IsFunctionFrom (coordinatePrefix n) (vsucc empty) omega :=
  graph_isFunctionFrom (fun _ _ => hn)

private theorem coordinatePrefix_mem {n : V} (hn : n ∈ˢ (omega : V)) :
    coordinatePrefix n ∈ˢ finiteSequences (omega : V) :=
  mem_finiteSequences.mpr ⟨vnat 1, vnat_mem_omega 1, coordinatePrefix_function hn⟩

private theorem coordinatePrefix_cylinder {n f : V} (hn : n ∈ˢ (omega : V)) :
    f ∈ˢ baireCylinder (coordinatePrefix n) ↔
      f ∈ˢ (baireSpace : V) ∧ value f empty = n := by
  rw [mem_baireCylinder_iff_values (coordinatePrefix_function hn) (vnat_mem_omega 1)]
  constructor
  · rintro ⟨hf, h⟩
    have hv := h empty (self_mem_vsucc empty)
    rw [coordinatePrefix, value_graph_on _ _ (self_mem_vsucc empty)] at hv
    exact ⟨hf, hv⟩
  · rintro ⟨hf, hv⟩
    refine ⟨hf, ?_⟩
    intro i hi
    have he : i = empty := (mem_vsucc.mp hi).resolve_left (not_mem_empty i)
    rw [he, coordinatePrefix, value_graph_on _ _ (self_mem_vsucc empty)]
    exact hv

private theorem projection_preimage_union {A : V} (hA : A ⊆ˢ (omega : V)) :
    inverseImage naturalProbabilityProjection A =
      sUnion (image (fun n => baireCylinder (coordinatePrefix n)) A) := by
  apply ext
  intro f
  constructor
  · intro hf
    obtain ⟨hfB, hv⟩ := (preimage_mem_iff naturalProbabilityProjection_function).mp hf
    rw [naturalProbabilityProjection, value_graph_on _ _ hfB] at hv
    exact mem_sUnion.mpr ⟨baireCylinder (coordinatePrefix (value f empty)),
      mem_image.mpr ⟨value f empty, hv, rfl⟩,
      (coordinatePrefix_cylinder (hA _ hv)).mpr ⟨hfB, rfl⟩⟩
  · intro hf
    obtain ⟨C, hC, hfC⟩ := mem_sUnion.mp hf
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hC
    obtain ⟨hfB, hv⟩ := (coordinatePrefix_cylinder (hA _ hn)).mp hfC
    apply (preimage_mem_iff naturalProbabilityProjection_function).mpr
    refine ⟨hfB, ?_⟩
    rw [naturalProbabilityProjection, value_graph_on _ _ hfB, hv]
    exact hn

/-- **Source:** Jech, Chapter 4, full measurable domain of the
one-coordinate distribution, p.44. **Statement:** Every subset of
omega has measurable projection preimage, so the pushforward family
equals the whole power set of omega.
**Proof:** Each preimage is an at most countable union of measurable
length-one cylinders.
**Formalization:** Proves exact domain equality for the internal family. -/
theorem naturalProbability_measurableSets (hCC : CountableChoice V) :
    pushforwardMeasurableSets (naturalProbabilityProjection : V) baireMeasurableSets omega =
      power omega := by
  apply Subset.antisymm sep_subset
  intro A hA
  have hAω := mem_power.mp hA
  apply mem_pushforwardMeasurableSets.mpr
  refine ⟨hAω, ?_⟩
  rw [projection_preimage_union hAω]
  apply (baire_measurable_sigmaAlgebra hCC).atMostCountable_union_mem
    (atMostCountable_image (countable_subset_atMostCountable omega_countable hAω) _)
  intro C hC
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hC
  exact baire_cylinder_measurable hCC (coordinatePrefix_mem (hAω _ hn))

/-- **Source:** Jech, Chapter 4, probability on the naturals underlying
(4.10), p.44. **Definition:** Take the first-coordinate pushforward
of the constructed Baire measure.
**Rationale:** The following theorem proves its domain is the full
power set and its total mass is one.
**Formalization:** This is an actual measure graph, not just a list of
proposed singleton masses. -/
noncomputable def naturalProbabilityMeasure : V :=
  pushforwardMeasure baireMeasure baireMeasurableSets naturalProbabilityProjection omega

/-- **Source:** Jech, Chapter 4, inducing probability on the naturals,
p.44. **Statement:** The defined graph is a probability measure on
the power set of omega.
**Proof:** Push forward the constructed Baire probability and rewrite
the proved measurable-family equality.
**Formalization:** Establishes countable additivity on all subsets,
including the complete internal graph domain. -/
theorem natural_probability_measure (hCC : CountableChoice V) :
    IsProbabilityMeasureOn (naturalProbabilityMeasure : V) (power omega) omega := by
  have h := pushforward_probability (baire_probability_measure hCC)
    (naturalProbabilityProjection_function (V := V))
  rw [naturalProbability_measurableSets hCC] at h
  exact h

private theorem projection_preimage_singleton {n : V} (hn : n ∈ˢ (omega : V)) :
    inverseImage naturalProbabilityProjection (sing n) = baireCylinder (coordinatePrefix n) := by
  apply ext
  intro f
  rw [preimage_mem_iff naturalProbabilityProjection_function, coordinatePrefix_cylinder hn]
  constructor
  · rintro ⟨hf, hv⟩
    rw [naturalProbabilityProjection, value_graph_on _ _ hf, mem_sing] at hv
    exact ⟨hf, hv⟩
  · rintro ⟨hf, hv⟩
    refine ⟨hf, ?_⟩
    rw [naturalProbabilityProjection, value_graph_on _ _ hf, hv]
    exact mem_sing.mpr rfl

/-- **Source:** Jech, Chapter 4, singleton masses inducing equation
(4.10), p.44. **Statement:** The singleton natural n has probability
exactly 1/2^(n+1).
**Proof:** Its inverse image is the one-entry cylinder; its unary
code has length n+1 and the constructed cylinder theorem applies.
**Formalization:** Evaluates the actual probability graph on the
actual singleton and retains the source's plus-one exponent. -/
theorem natural_singleton_probability (hCC : CountableChoice V) {n : V}
    (hn : n ∈ˢ (omega : V)) :
    value (naturalProbabilityMeasure : V) (sing n) =
      realOfRat (1 / (2 ^ (naturalValue n + 1))) := by
  have hS : sing n ∈ˢ pushforwardMeasurableSets
      (naturalProbabilityProjection : V) baireMeasurableSets omega := by
    rw [naturalProbability_measurableSets hCC]
    exact mem_power.mpr (fun x hx => (mem_sing.mp hx).symm ▸ hn)
  rw [naturalProbabilityMeasure, pushforwardMeasure_value hS,
    projection_preimage_singleton hn, baire_cylinder_measure_unary hCC (coordinatePrefix_mem hn)]
  have hlength : unaryLength (coordinatePrefix n) = naturalValue n + 1 := by
    unfold unaryLength
    rw [(coordinatePrefix_function hn).2.1]
    change unaryOffset (unaryDigits (coordinatePrefix n)) (naturalValue (vnat 1 : V)) = _
    rw [naturalValue_vnat]
    change 0 + naturalValue (value (coordinatePrefix n) empty) + 1 = naturalValue n + 1
    rw [coordinatePrefix, value_graph_on _ _ (self_mem_vsucc empty), Nat.zero_add]
  rw [hlength]

end Jech.Chapter04
