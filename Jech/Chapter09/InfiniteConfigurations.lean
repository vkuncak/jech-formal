import Jech.Chapter09.FiniteSequenceChanges
import Jech.Chapter09.PartitionRelations

/-!
# Increasing configurations of ordinal length

## When the arity is infinite

Before Exercise 9.4, the source extends its configuration notation.
For a set $A$ of ordinals and an ordinal $\alpha$, let $[A]^\alpha$
be the set of strictly increasing sequences of length $\alpha$
with values in $A$. Such a sequence is an actual function graph;
the collection is a separated subset of the function space
$A^\alpha$.

This differs in presentation from the earlier finite notation,
which used finite subsets. An increasing enumeration provides the
bridge in finite arity. At infinite arity the sequence formulation
also records individual coordinates, which the parity construction
of Exercise 9.4 will modify.

The arrow $\kappa\longrightarrow(\lambda)^\alpha$ now means that
every binary coloring of these increasing configurations has a
homogeneous subset of inherited order type $\lambda$. Both the
coloring and the witnessing order isomorphism are internal graphs.

## Leaving room for a one-coordinate modification

Given an increasing enumeration $e$ of an order of type $\omega$,
the sequence $s(n)=e(2n)$ leaves the point $e(2n+1)$ available
between successive terms. For any chosen $j$, replace $s(j)$ by
$e(2j+1)$ and leave every other coordinate unchanged. The resulting
sequence is still strictly increasing. It differs at exactly one
position and therefore belongs to the same finite-change class.

<details class="proof" markdown="1">
<summary>Why the spaced sequences remain increasing</summary>

Every coordinate index is either $2n$ or $2n+1$. If $n<m$, even
the larger possible index at $n$ is smaller than the smaller one
at $m$: $2n+1<2m$. Applying the increasing enumeration preserves
this strict comparison. Injectivity distinguishes the changed
value from the old value, and all coordinates beyond $j$ remain
identical by the explicit formula.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

open scoped Classical

/-- **Source:** Jech, Chapter 9, increasing ordinal-length configurations before Exercise 9.4, p.121.
**Definition:** Increasing configurations are the actual graphs from the length ordinal into the carrier which strictly preserve membership order.
**Rationale:** Infinite arity requires individual sequence coordinates.
**Formalization:** Separation is bounded by the internal function space; ordinal-carrier hypotheses are imposed in source applications. -/
noncomputable def increasingSequences (A a : V) : V :=
  sep (functionSet a A) (OrderPreserving Mem Mem a A)

/-- **Source:** Jech, Chapter 9, increasing configurations before Exercise 9.4, p.121.
**Statement:** Membership in the configuration carrier is exactly the actual strictly increasing function property.
**Proof:** Function-space membership is already included in the order-preserving predicate.
**Formalization:** This removes the redundant typing conjunct introduced by bounded Separation. -/
theorem mem_increasingSequences {A a f : V} :
    f ∈ˢ increasingSequences A a ↔ OrderPreserving Mem Mem a A f := by
  simp only [increasingSequences, mem_sep, mem_functionSet]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- **Source:** Jech, Chapter 9, restriction of the configuration carrier in Exercise 9.4.
**Statement:** Enlarging the value carrier enlarges the family of increasing configurations of a fixed length.
**Proof:** The same graph has the enlarged codomain and preserves exactly the same comparisons.
**Formalization:** No enumeration is changed or selected. -/
theorem increasingSequences_mono {A B a : V} (hAB : A ⊆ˢ B) :
    increasingSequences A a ⊆ˢ increasingSequences B a := by
  intro f hf
  obtain ⟨hfun, hinc⟩ := mem_increasingSequences.mp hf
  exact mem_increasingSequences.mpr
    ⟨⟨hfun.1, hfun.2.1, fun x hx => hAB x (hfun.2.2 x hx)⟩, hinc⟩

/-- **Source:** Jech, Chapter 9, infinite-arity homogeneity before Exercise 9.4, p.121.
**Definition:** A carrier is homogeneous when a coloring agrees on all its increasing configurations of the specified ordinal length.
**Rationale:** The color is fixed on the whole configuration family, not merely coordinate by coordinate.
**Formalization:** Equality of graph values also handles an empty family without an implicit chosen color. -/
def IsSequenceHomogeneousOn (f H a : V) : Prop :=
  ∀ s, s ∈ˢ increasingSequences H a →
    ∀ t, t ∈ˢ increasingSequences H a → value f s = value f t

/-- **Source:** Jech, Chapter 9, infinite-arity arrow notation before Exercise 9.4, p.121.
**Definition:** Every coloring of increasing configurations has a homogeneous subset of the specified inherited order type.
**Rationale:** The target parameter specifies order type, while the arity specifies the length of each configuration.
**Formalization:** Coloring, subset, and order-isomorphism witnesses are internal sets. -/
def SequencePartitionRelation (A b a I : V) : Prop :=
  ∀ f, IsFunctionFrom f (increasingSequences A a) I →
    ∃ H, H ⊆ˢ A ∧ OrderIsomorphic Mem Mem H b ∧ IsSequenceHomogeneousOn f H a

/-- **Source:** Jech, Chapter 9, Exercise 9.4, a configuration with gaps.
**Definition:** Read the even-indexed values of a given omega-domain enumeration.
**Rationale:** A skipped point is available after each retained value.
**Formalization:** Replacement constructs an actual graph with domain omega. -/
noncomputable def spacedSequence (e : V) : V :=
  graph omega (fun n => value e (vnat (2 * naturalValue n)))

/-- **Source:** Jech, Chapter 9, Exercise 9.4, one-coordinate modification.
**Definition:** At the chosen natural position, read the skipped odd-indexed value; at every other position retain the even-indexed value.
**Rationale:** The change stays inside the same ordered carrier.
**Formalization:** The exceptional position is explicit and the result is an actual omega-domain graph. -/
noncomputable def spacedSequenceChange (e : V) (j : Nat) : V :=
  graph omega (fun n => value e
    (vnat (2 * naturalValue n + if naturalValue n = j then 1 else 0)))

/-- **Source:** Jech, Chapter 9, Exercise 9.4, evaluation of the spaced configuration.
**Statement:** The value at the coded natural n is the enumeration's value at twice n.
**Proof:** Evaluate the graph and use the exact natural-code inverse.
**Formalization:** The equation applies to actual internal coordinates. -/
theorem spacedSequence_value (e : V) (n : Nat) :
    value (spacedSequence e) (vnat n) = value e (vnat (2 * n)) := by
  rw [spacedSequence, value_graph_on _ _ (vnat_mem_omega n), naturalValue_vnat]

/-- **Source:** Jech, Chapter 9, Exercise 9.4, evaluation after the change.
**Statement:** The changed sequence reads the explicit even index plus its one-position indicator.
**Proof:** Evaluate the graph and decode the natural input.
**Formalization:** This formula controls both the exceptional and unchanged positions. -/
theorem spacedSequenceChange_value (e : V) (j n : Nat) :
    value (spacedSequenceChange e j) (vnat n) =
      value e (vnat (2 * n + if n = j then 1 else 0)) := by
  rw [spacedSequenceChange, value_graph_on _ _ (vnat_mem_omega n), naturalValue_vnat]

private theorem naturalValue_lt_of_mem {i j : V}
    (hi : i ∈ˢ omega) (hj : j ∈ˢ omega) (hij : i ∈ˢ j) :
    naturalValue i < naturalValue j := by
  apply (finiteOrdinal_mem_iff (V := V)).mp
  simpa only [vnat_naturalValue hi, vnat_naturalValue hj] using hij

/-- **Source:** Jech, Chapter 9, Exercise 9.4, validity of the spaced configuration.
**Statement:** The even-indexed graph is an increasing omega-configuration in the range carrier of an order isomorphism from omega.
**Proof:** Multiplication of natural indices by two preserves strict order, and the enumeration preserves the corresponding ordinal comparisons.
**Formalization:** Both the graph's exact function type and its order comparisons are proved. -/
theorem spacedSequence_mem {e H : V}
    (he : IsOrderIsomorphism Mem Mem omega H e) :
    spacedSequence e ∈ˢ increasingSequences H omega := by
  apply mem_increasingSequences.mpr
  refine ⟨graph_isFunctionFrom (fun _ _ => function_value_mem he.1.1 (vnat_mem_omega _)), ?_⟩
  intro i hi j hj hij
  change value (graph omega _) i ∈ˢ value (graph omega _) j
  rw [value_graph_on _ _ hi, value_graph_on _ _ hj]
  exact (he.2 _ (vnat_mem_omega _) _ (vnat_mem_omega _)).mp
    (vnat_mem_vnat_of_lt (by have h := naturalValue_lt_of_mem hi hj hij; omega))

/-- **Source:** Jech, Chapter 9, Exercise 9.4, validity of the modified configuration.
**Statement:** The graph with its one skipped-value substitution is still an increasing omega-configuration in the same carrier.
**Proof:** For earlier natural indices, even the largest possible modified index is smaller than the smallest later index.
**Formalization:** The proof checks the exceptional coordinate rather than appealing to an unspecified thinning. -/
theorem spacedSequenceChange_mem {e H : V}
    (he : IsOrderIsomorphism Mem Mem omega H e) (k : Nat) :
    spacedSequenceChange e k ∈ˢ increasingSequences H omega := by
  apply mem_increasingSequences.mpr
  refine ⟨graph_isFunctionFrom (fun _ _ => function_value_mem he.1.1 (vnat_mem_omega _)), ?_⟩
  intro i hi j hj hij
  change value (graph omega _) i ∈ˢ value (graph omega _) j
  rw [value_graph_on _ _ hi, value_graph_on _ _ hj]
  apply (he.2 _ (vnat_mem_omega _) _ (vnat_mem_omega _)).mp
  apply vnat_mem_vnat_of_lt
  have h := naturalValue_lt_of_mem hi hj hij
  split <;> split <;> omega

/-- **Source:** Jech, Chapter 9, Exercise 9.4, unchanged coordinates.
**Statement:** Every position other than the selected one has exactly its original spaced-sequence value.
**Proof:** The exceptional-position indicator is zero there.
**Formalization:** This is pointwise equality of values of two internal graphs. -/
theorem spacedSequenceChange_other (e : V) (j n : Nat) (hne : n ≠ j) :
    value (spacedSequenceChange e j) (vnat n) = value (spacedSequence e) (vnat n) := by
  rw [spacedSequenceChange_value, ite_eq_right hne, Nat.add_zero, spacedSequence_value]

/-- **Source:** Jech, Chapter 9, Exercise 9.4, the genuinely changed coordinate.
**Statement:** At the selected position, the modified value differs from the original value.
**Proof:** The two enumeration indices are consecutive and the enumeration is injective.
**Formalization:** Distinctness is proved in the actual range carrier. -/
theorem spacedSequenceChange_ne {e H : V}
    (he : IsOrderIsomorphism Mem Mem omega H e) (j : Nat) :
    value (spacedSequenceChange e j) (vnat j) ≠ value (spacedSequence e) (vnat j) := by
  rw [spacedSequenceChange_value, ite_eq_left rfl, spacedSequence_value]
  intro heq
  have hc := bijection_value_injective he.1 (vnat_mem_omega _) (vnat_mem_omega _) heq
  have hn := congrArg naturalValue hc
  simp only [naturalValue_vnat] at hn
  omega

/-- **Source:** Jech, Chapter 9, Exercise 9.4, preservation of the finite-change class.
**Statement:** The modified and original spaced sequences eventually agree.
**Proof:** Every position at or after j+1 is unchanged.
**Formalization:** The explicit bound witnesses equivalence in the representative construction. -/
theorem spacedSequenceChange_eventuallyEqual (e : V) (j : Nat) :
    EventuallyEqualOmega (spacedSequenceChange e j) (spacedSequence e) :=
  ⟨j + 1, fun n hn => spacedSequenceChange_other e j n (by omega)⟩

end Jech.Chapter09
