import Jech.Chapter02.ArithmeticExercises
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

local notation "two" => (vsucc (vsucc empty))

private noncomputable def spacedOffset (j i : V) : V := by
  classical
  exact if i = j then vsucc empty else empty

private theorem spacedOffset_mem (j i : V) : spacedOffset j i ∈ˢ two := by
  unfold spacedOffset
  split
  · exact self_mem_vsucc _
  · exact mem_vsucc.mpr (Or.inl (self_mem_vsucc empty))

/-- **Source:** Jech, Chapter 9, Exercise 9.4, a configuration with gaps.
**Definition:** Read the even-indexed values of a given omega-domain enumeration.
**Rationale:** A skipped point is available after each retained value.
**Formalization:** Ordinal multiplication forms the doubled internal index. -/
noncomputable def spacedSequence (e : V) : V :=
  graph omega (fun n => value e (ordinalAdd (ordinalMul two n) empty))

/-- **Source:** Jech, Chapter 9, Exercise 9.4, one-coordinate modification.
**Definition:** At the selected internal index, read the skipped odd value.
At every other position, retain the even-indexed value.
**Rationale:** The change stays inside the same ordered carrier.
**Formalization:** Each index lies in the corresponding two-element ordinal block. -/
noncomputable def spacedSequenceChangeAt (e j : V) : V :=
  graph omega (fun n => value e (ordinalAdd (ordinalMul two n) (spacedOffset j n)))

/-- **Source:** Jech, Chapter 9, Exercise 9.4, evaluation of the spaced configuration.
**Statement:** The value at an internal index is the enumeration's value at twice that index.
**Proof:** Evaluate the graph and remove the zero offset.
**Formalization:** The comparison uses ordinal arithmetic on omega. -/
theorem spacedSequence_value_internal (e : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    value (spacedSequence e) n = value e (ordinalMul two n) := by
  rw [spacedSequence, value_graph_on _ _ hn, ordinalAdd_zero]

private theorem spacedRead_mem {e H : V} (he : IsOrderIsomorphism Mem Mem omega H e)
    (offset : V → V) (hoffset : ∀ n, n ∈ˢ (omega : V) → offset n ∈ˢ two) :
    graph omega (fun n => value e (ordinalAdd (ordinalMul two n) (offset n))) ∈ˢ
      increasingSequences H omega := by
  have htwo : (two : V) ∈ˢ omega := vsucc_mem_omega (vsucc_mem_omega empty_mem_omega)
  have hmem (n : V) (hn : n ∈ˢ (omega : V)) : ordinalAdd (ordinalMul two n) (offset n) ∈ˢ omega :=
    ordinalAdd_mem_omega (ordinalMul_mem_omega htwo hn) (omega_transitive _ _ htwo (hoffset n hn))
  apply mem_increasingSequences.mpr
  refine ⟨graph_isFunctionFrom (fun n hn => function_value_mem he.1.1 (hmem n hn)), ?_⟩
  intro i hi j hj hij
  rw [value_graph_on _ _ hi, value_graph_on _ _ hj]
  exact (he.2 _ (hmem i hi) _ (hmem j hj)).mp
    (ordinalMul_blocks_ordered (ordinal_natural htwo) (ordinal_natural hi) (ordinal_natural hj)
      hij (hoffset i hi) (hoffset j hj))

/-- **Source:** Jech, Chapter 9, Exercise 9.4, validity of the spaced configuration.
**Statement:** The even-indexed graph is an increasing omega-configuration in the range carrier.
**Proof:** Its successive coordinates lie at the starts of strictly ordered blocks of length two.
**Formalization:** The graph's type and strict order comparisons are internal. -/
theorem spacedSequence_mem {e H : V}
    (he : IsOrderIsomorphism Mem Mem omega H e) : spacedSequence e ∈ˢ increasingSequences H omega :=
  spacedRead_mem he (fun _ => empty) (fun _ _ => mem_vsucc.mpr (Or.inl (self_mem_vsucc empty)))

/-- **Source:** Jech, Chapter 9, Exercise 9.4, validity of the modified configuration.
**Statement:** The graph with its skipped-value substitution is still increasing in the same carrier.
**Proof:** Every point in an earlier two-element ordinal block precedes every point in a later block.
**Formalization:** The exceptional position is an internal index. -/
theorem spacedSequenceChangeAt_mem {e H : V}
    (he : IsOrderIsomorphism Mem Mem omega H e) (j : V) :
    spacedSequenceChangeAt e j ∈ˢ increasingSequences H omega :=
  spacedRead_mem he (spacedOffset j) (fun n _ => spacedOffset_mem j n)

/-- **Source:** Jech, Chapter 9, Exercise 9.4, unchanged coordinates.
**Statement:** Every position except the selected one retains its original value.
**Proof:** Both graphs use zero offset at these positions.
**Formalization:** Values are evaluated at the given internal index. -/
theorem spacedSequenceChangeAt_other (e j : V) {n : V} (hn : n ∈ˢ (omega : V)) (hne : n ≠ j) :
    value (spacedSequenceChangeAt e j) n = value (spacedSequence e) n := by
  rw [spacedSequenceChangeAt, value_graph_on _ _ hn, spacedSequence_value_internal e hn,
    spacedOffset, ite_eq_right hne, ordinalAdd_zero]

/-- **Source:** Jech, Chapter 9, Exercise 9.4, the genuinely changed coordinate.
**Statement:** At the selected position, the modified value differs from the original value.
**Proof:** The two indices in its block are consecutive and the enumeration is injective.
**Formalization:** Distinctness is proved in the actual range carrier. -/
theorem spacedSequenceChangeAt_ne {e H j : V}
    (he : IsOrderIsomorphism Mem Mem omega H e) (hj : j ∈ˢ (omega : V)) :
    value (spacedSequenceChangeAt e j) j ≠ value (spacedSequence e) j := by
  rw [spacedSequenceChangeAt, value_graph_on _ _ hj, spacedSequence_value_internal e hj,
    spacedOffset, ite_eq_left rfl, ordinalAdd_one]
  intro heq
  have hk : ordinalMul (two : V) j ∈ˢ omega :=
    ordinalMul_mem_omega (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega)) hj
  exact natural_ne_vsucc hk (bijection_value_injective he.1 (vsucc_mem_omega hk) hk heq).symm

/-- **Source:** Jech, Chapter 9, Exercise 9.4, preservation of the finite-change class.
**Statement:** The modified and original spaced sequences eventually agree.
**Proof:** Every index at or after the successor of the selected position is unchanged.
**Formalization:** The bound is the internal successor ordinal. -/
theorem spacedSequenceChangeAt_eventuallyEqual (e : V) {j : V} (hj : j ∈ˢ (omega : V)) :
    EventuallyEqualOmega (spacedSequenceChangeAt e j) (spacedSequence e) := by
  refine ⟨vsucc j, vsucc_mem_omega hj, fun n hn hsub => spacedSequenceChangeAt_other e j hn ?_⟩
  intro he
  exact (ordinal_natural hn).not_mem_self (he.symm ▸ (ordinal_natural hn).succ_subset_iff.mp hsub)

/-- **Source:** Jech, Chapter 9, Exercise 9.4, one-coordinate modification.
**Definition:** The corresponding modification for a position supplied by a numeral.
**Rationale:** Existing callers may supply a numeral for the exceptional position.
**Formalization:** The numeral is embedded before forming the internal graph. -/
noncomputable def spacedSequenceChange (e : V) (j : Nat) : V :=
  spacedSequenceChangeAt e (vnat j)

/-- **Source:** Jech, Chapter 9, Exercise 9.4, evaluation of the spaced configuration.
**Statement:** The spaced graph reads the doubled index when supplied a numeral.
**Proof:** Apply the internal evaluation and the numeral multiplication comparison.
**Formalization:** This is the numeral form of the evaluation law. -/
theorem spacedSequence_value (e : V) (n : Nat) :
    value (spacedSequence e) (vnat n) = value e (vnat (2 * n)) := by
  rw [spacedSequence_value_internal e (vnat_mem_omega n)]
  exact congrArg (value e) (ordinalMul_vnat 2 n)

/-- **Source:** Jech, Chapter 9, Exercise 9.4, evaluation after the change.
**Statement:** At numeral indices, the changed graph reads the doubled index plus its offset.
**Proof:** Evaluate the graph and transport ordinal multiplication and addition to numerals.
**Formalization:** This is the numeral form of the modified-node calculation. -/
theorem spacedSequenceChange_value (e : V) (j n : Nat) :
    value (spacedSequenceChange e j) (vnat n) =
      value e (vnat (2 * n + if n = j then 1 else 0)) := by
  classical
  rw [spacedSequenceChange, spacedSequenceChangeAt, value_graph_on _ _ (vnat_mem_omega n)]
  change value e (ordinalAdd (ordinalMul (vnat 2) (vnat n)) (spacedOffset (vnat j) (vnat n))) = _
  rw [ordinalMul_vnat, spacedOffset]
  by_cases h : n = j
  · rw [ite_eq_left (congrArg vnat h), ite_eq_left h]
    exact congrArg (value e) (ordinalAdd_vnat (2 * n) 1)
  · rw [ite_eq_right (fun he => h (finiteOrdinal_eq_iff.mp he)), ite_eq_right h, ordinalAdd_zero, Nat.add_zero]

/-- **Source:** Jech, Chapter 9, Exercise 9.4, validity of the modified configuration.
**Statement:** A substitution indexed by a numeral also gives an increasing configuration.
**Proof:** Apply the internal validity theorem to the numeral's ordinal.
**Formalization:** This retains the numeral version of the graph membership theorem. -/
theorem spacedSequenceChange_mem {e H : V}
    (he : IsOrderIsomorphism Mem Mem omega H e) (j : Nat) :
    spacedSequenceChange e j ∈ˢ increasingSequences H omega :=
  spacedSequenceChangeAt_mem he (vnat j)

/-- **Source:** Jech, Chapter 9, Exercise 9.4, unchanged coordinates.
**Statement:** At each other numeral, the modified and original graphs agree.
**Proof:** Apply internal equality at the corresponding distinct ordinal.
**Formalization:** This retains the numeral form of the unchanged-position law. -/
theorem spacedSequenceChange_other (e : V) (j n : Nat) (hne : n ≠ j) :
    value (spacedSequenceChange e j) (vnat n) = value (spacedSequence e) (vnat n) :=
  spacedSequenceChangeAt_other e (vnat j) (vnat_mem_omega n) (fun he => hne (finiteOrdinal_eq_iff.mp he))

/-- **Source:** Jech, Chapter 9, Exercise 9.4, the genuinely changed coordinate.
**Statement:** The selected numeral position changes value.
**Proof:** Apply the internal distinctness theorem at that ordinal.
**Formalization:** This retains the numeral form of the changed-position law. -/
theorem spacedSequenceChange_ne {e H : V}
    (he : IsOrderIsomorphism Mem Mem omega H e) (j : Nat) :
    value (spacedSequenceChange e j) (vnat j) ≠ value (spacedSequence e) (vnat j) :=
  spacedSequenceChangeAt_ne he (vnat_mem_omega j)

/-- **Source:** Jech, Chapter 9, Exercise 9.4, preservation of the finite-change class.
**Statement:** The modified and original spaced sequences eventually agree for a position supplied by a numeral.
**Proof:** Apply the internal agreement theorem to the numeral's ordinal.
**Formalization:** This retains the numeral form of the eventual agreement law. -/
theorem spacedSequenceChange_eventuallyEqual (e : V) (j : Nat) :
    EventuallyEqualOmega (spacedSequenceChange e j) (spacedSequence e) :=
  spacedSequenceChangeAt_eventuallyEqual e (vnat_mem_omega j)

end Jech.Chapter09
