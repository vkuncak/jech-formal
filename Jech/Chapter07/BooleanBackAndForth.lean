import Jech.Chapter07.FinitePartialBooleanIsomorphisms

/-!
# An internal back-and-forth sequence

## Making every stage definite

Fix enumerations of the two countable algebras. Their product is
countable, and so is the set of its finite subsets. We also fix one
enumeration of those finite subsets. This last enumeration includes
every possible finite partial graph, whether or not it is a valid
Boolean isomorphism.

At round $n$, extend the current graph until the $n$th source
member belongs to its domain and the $n$th target member belongs
to its range. A forward extension followed by an extension of the
inverse proves that a permissible finite graph exists. Among all
indices in the finite-graph enumeration that name such a graph,
take the least index. Thus the round is a specified set assignment,
and Chapter 2 recursion collects the rounds into an actual function
with domain $\omega$.

<details class="proof" markdown="1">
<summary>The recursion invariant</summary>

The initial graph matches the two constants. In one round first
include the required source member, then reverse the graph and
include the required target member as a source member there.
Reverse back. Both extensions retain all earlier pairs, so this
produces the required next finite partial isomorphism.

Every such graph is a finite subset of the source-target product.
The fixed enumeration therefore names it, making the least-index
predicate nonempty. Its least index satisfies all four conditions:
the finite partial isomorphism invariant, retention of the old graph,
the new domain obligation, and the new range obligation.

The recursive state pairs its natural counter with the current
graph. Induction proves that the counter is the stage index and
that every graph is a finite partial isomorphism. Successive graphs
increase. Internal induction extends that inclusion to any two
ordered indices. The larger of two finite ordinals then gives a
stage containing both graphs.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {B b0 b1 C c0 c1 : V}
variable {bj bm cj cm : V → V → V} {bn cn : V → V}
variable {hB : IsBooleanAlgebraOn B b0 b1 bj bm bn}
variable {hC : IsBooleanAlgebraOn C c0 c1 cj cm cn}

/-- **Source:** Jech, Chapter 7, one forward-and-backward round in Exercise 7.22, p.87.
**Statement:** A finite partial isomorphism can be extended to satisfy one prescribed domain and one prescribed range obligation.
**Proof:** Extend forward, extend its inverse, and reverse the second extension.
**Formalization:** The witness is an actual finite graph extending the supplied graph. -/
theorem finiteBooleanRound_exists {f eB eC a b : V}
    (hBa : IsAtomlessBooleanAlgebra hB) (hCa : IsAtomlessBooleanAlgebra hC)
    (heB : IsFunctionOnto eB omega B) (heC : IsFunctionOnto eC omega C)
    (hf : IsFinitePartialBooleanIso hB hC f) (ha : a ∈ˢ B) (hb : b ∈ˢ C) :
    ∃ g, IsFinitePartialBooleanIso hB hC g ∧ f ⊆ˢ g ∧ a ∈ˢ dom g ∧ b ∈ˢ ran g := by
  obtain ⟨g, hg, hfg, hag⟩ := hf.extend hCa heC ha
  obtain ⟨h, hh, hgh, hbh⟩ := hg.inverse.extend hBa heB hb
  have hgi : g ⊆ˢ Jech.Chapter01.inverse h := by
    intro p hp
    obtain ⟨x, y, rfl⟩ := hg.embedding.1.function.1.1 p hp
    exact kpair_mem_inverse.mpr (hgh _ (kpair_mem_inverse.mpr hp))
  exact ⟨Jech.Chapter01.inverse h, hh.inverse, Subset.trans hfg hgi,
    dom_mono hgi a hag, (ran_inverse h).symm ▸ hbh⟩

/-- **Source:** Jech, Chapter 7, specified stage choice in Exercise 7.22, p.87.
**Definition:** Select the first enumerated finite graph that extends the current graph and addresses both nth requests.
**Rationale:** Least natural indices make the countably many successive selections definite.
**Formalization:** The predicate includes the complete finite partial Boolean isomorphism invariant. -/
noncomputable def booleanBackAndForthRound
    (hB : IsBooleanAlgebraOn B b0 b1 bj bm bn)
    (hC : IsBooleanAlgebraOn C c0 c1 cj cm cn) (eB eC eG f n : V) : V :=
  value eG (ordinalLeast omega (fun i =>
    IsFinitePartialBooleanIso hB hC (value eG i) ∧ f ⊆ˢ value eG i ∧
      value eB n ∈ˢ dom (value eG i) ∧ value eC n ∈ˢ ran (value eG i)))

/-- **Source:** Jech, Chapter 7, least-stage specification in Exercise 7.22, p.87.
**Statement:** The specified round is a finite partial isomorphism extending the old graph and meeting both requests.
**Proof:** The preceding two-sided extension is named in the finite-graph enumeration, so natural leastness applies.
**Formalization:** Uses an actual onto graph on the internal carrier of finite subsets of the product. -/
theorem booleanBackAndForthRound_spec {f eB eC eG n : V}
    (hBa : IsAtomlessBooleanAlgebra hB) (hCa : IsAtomlessBooleanAlgebra hC)
    (heB : IsFunctionOnto eB omega B) (heC : IsFunctionOnto eC omega C)
    (heG : IsFunctionOnto eG omega (finiteSubsets (prod B C)))
    (hf : IsFinitePartialBooleanIso hB hC f) (hn : n ∈ˢ (omega : V)) :
    IsFinitePartialBooleanIso hB hC (booleanBackAndForthRound hB hC eB eC eG f n) ∧
      f ⊆ˢ booleanBackAndForthRound hB hC eB eC eG f n ∧
      value eB n ∈ˢ dom (booleanBackAndForthRound hB hC eB eC eG f n) ∧
      value eC n ∈ˢ ran (booleanBackAndForthRound hB hC eB eC eG f n) := by
  obtain ⟨g, hg, hfg, ha, hb⟩ := finiteBooleanRound_exists hBa hCa heB heC hf
    (function_value_mem heB.1 hn) (function_value_mem heC.1 hn)
  obtain ⟨i, hi, hiv⟩ := surjection_value_surjective heG hg.finite_graph
  let Q := fun j => IsFinitePartialBooleanIso hB hC (value eG j) ∧ f ⊆ˢ value eG j ∧
    value eB n ∈ˢ dom (value eG j) ∧ value eC n ∈ˢ ran (value eG j)
  have hex : ∃ j, j ∈ˢ (omega : V) ∧ Q j := by
    refine ⟨i, hi, ?_⟩
    dsimp only [Q]
    rw [hiv]
    exact ⟨hg, hfg, ha, hb⟩
  exact (ordinalLeast_spec ordinal_omega Q hex).2.1

/-- **Source:** Jech, Chapter 7, recursive state transition in Exercise 7.22, p.87.
**Definition:** Increment the natural counter and perform the round on the current graph.
**Rationale:** Pairing the counter with the graph turns the alternating construction into ordinary iteration.
**Formalization:** Both components are members of the original set universe. -/
noncomputable def booleanBackAndForthStep
    (hB : IsBooleanAlgebraOn B b0 b1 bj bm bn)
    (hC : IsBooleanAlgebraOn C c0 c1 cj cm cn) (eB eC eG z : V) : V :=
  kpair (vsucc (pairFirst z))
    (booleanBackAndForthRound hB hC eB eC eG (pairSecond z) (pairFirst z))

/-- **Source:** Jech, Chapter 7, the actual recursion sequence in Exercise 7.22, p.87.
**Definition:** Iterate the state transition from counter zero and the two-constant graph.
**Rationale:** The set-coded omega sequence records all finite stages.
**Formalization:** Uses the proved internal recursion from Chapter 2. -/
noncomputable def booleanBackAndForthStates
    (hB : IsBooleanAlgebraOn B b0 b1 bj bm bn)
    (hC : IsBooleanAlgebraOn C c0 c1 cj cm cn) (eB eC eG : V) : V :=
  omegaIteration (booleanBackAndForthStep hB hC eB eC eG)
    (kpair empty (booleanInitialMap b0 b1 c0 c1))

/-- **Source:** Jech, Chapter 7, internal stage sequence in Exercise 7.22, p.87.
**Statement:** The recursive states form an actual function with domain omega.
**Proof:** Apply the verified sequence specification of omega iteration.
**Formalization:** Explicitly bridges the recursive assignment to the project's set-coded sequence predicate. -/
theorem booleanBackAndForthStates_sequence (eB eC eG : V) :
    IsSequence (booleanBackAndForthStates hB hC eB eC eG) omega :=
  omegaIteration_sequence _ _

/-- **Source:** Jech, Chapter 7, the stage counter in Exercise 7.22, p.87.
**Statement:** The first coordinate of the nth recursive state is n.
**Proof:** Internal natural induction uses the zero and successor equations of omega iteration.
**Formalization:** The assertion is restricted to actual natural indices. -/
theorem booleanBackAndForthStates_counter (eB eC eG : V) {n : V}
    (hn : n ∈ˢ (omega : V)) :
    pairFirst (value (booleanBackAndForthStates hB hC eB eC eG) n) = n := by
  apply natural_induction
    (fun n => pairFirst (value (booleanBackAndForthStates hB hC eB eC eG) n) = n) _ _ hn
  · rw [booleanBackAndForthStates, omegaIteration_zero, pairFirst_kpair]
  · intro n hn ih
    change pairFirst (value (omegaIteration _ _) (vsucc n)) = vsucc n
    rw [omegaIteration_succ _ _ hn]
    change pairFirst (kpair (vsucc (pairFirst (value (booleanBackAndForthStates hB hC eB eC eG) n))) _) = _
    rw [pairFirst_kpair, ih]

/-- **Source:** Jech, Chapter 7, finite stage graphs in Exercise 7.22, p.87.
**Definition:** Take the graph coordinate of the nth recursive state.
**Rationale:** Separates the partial map from its bookkeeping counter.
**Formalization:** Each stage is an actual internal graph. -/
noncomputable def booleanBackAndForthStage
    (hB : IsBooleanAlgebraOn B b0 b1 bj bm bn)
    (hC : IsBooleanAlgebraOn C c0 c1 cj cm cn) (eB eC eG n : V) : V :=
  pairSecond (value (booleanBackAndForthStates hB hC eB eC eG) n)

/-- **Source:** Jech, Chapter 7, the initial graph in Exercise 7.22, p.87.
**Statement:** Stage zero is precisely the two-constant graph.
**Proof:** Evaluate the initial state and its second projection.
**Formalization:** An equality of actual graphs. -/
theorem booleanBackAndForthStage_zero (eB eC eG : V) :
    booleanBackAndForthStage hB hC eB eC eG empty = booleanInitialMap b0 b1 c0 c1 := by
  rw [booleanBackAndForthStage, booleanBackAndForthStates, omegaIteration_zero, pairSecond_kpair]

/-- **Source:** Jech, Chapter 7, successive finite graphs in Exercise 7.22, p.87.
**Statement:** The successor stage is the specified round on the preceding stage.
**Proof:** Evaluate the successor recursion equation and the counter identity.
**Formalization:** Retains the internal natural-index condition. -/
theorem booleanBackAndForthStage_succ (eB eC eG : V) {n : V}
    (hn : n ∈ˢ (omega : V)) :
    booleanBackAndForthStage hB hC eB eC eG (vsucc n) =
      booleanBackAndForthRound hB hC eB eC eG
        (booleanBackAndForthStage hB hC eB eC eG n) n := by
  change pairSecond (value (omegaIteration _ _) (vsucc n)) = _
  rw [omegaIteration_succ _ _ hn]
  change pairSecond (kpair _ (booleanBackAndForthRound hB hC eB eC eG
    (booleanBackAndForthStage hB hC eB eC eG n)
    (pairFirst (value (booleanBackAndForthStates hB hC eB eC eG) n)))) = _
  rw [pairSecond_kpair, booleanBackAndForthStates_counter eB eC eG hn]

/-- **Source:** Jech, Chapter 7, preservation of the finite invariant in Exercise 7.22, p.87.
**Statement:** Every natural stage is a finite partial Boolean isomorphism.
**Proof:** Induct from the two-constant graph using the round specification.
**Formalization:** All stage graphs and their domains are internal sets. -/
theorem booleanBackAndForthStage_spec {eB eC eG n : V}
    (hBa : IsAtomlessBooleanAlgebra hB) (hCa : IsAtomlessBooleanAlgebra hC)
    (heB : IsFunctionOnto eB omega B) (heC : IsFunctionOnto eC omega C)
    (heG : IsFunctionOnto eG omega (finiteSubsets (prod B C)))
    (hn : n ∈ˢ (omega : V)) :
    IsFinitePartialBooleanIso hB hC (booleanBackAndForthStage hB hC eB eC eG n) := by
  apply natural_induction
    (fun n => IsFinitePartialBooleanIso hB hC (booleanBackAndForthStage hB hC eB eC eG n)) _ _ hn
  · rw [booleanBackAndForthStage_zero]
    exact booleanInitialMap_spec hB hC
  · intro n hn ih
    rw [booleanBackAndForthStage_succ eB eC eG hn]
    exact (booleanBackAndForthRound_spec hBa hCa heB heC heG ih hn).1

/-- **Source:** Jech, Chapter 7, retention of earlier assignments in Exercise 7.22, p.87.
**Statement:** Each stage graph is a subset of its successor graph.
**Proof:** Apply the round's extension clause to the stage invariant.
**Formalization:** This is literal inclusion of the internal graphs. -/
theorem booleanBackAndForthStage_subset_succ {eB eC eG n : V}
    (hBa : IsAtomlessBooleanAlgebra hB) (hCa : IsAtomlessBooleanAlgebra hC)
    (heB : IsFunctionOnto eB omega B) (heC : IsFunctionOnto eC omega C)
    (heG : IsFunctionOnto eG omega (finiteSubsets (prod B C)))
    (hn : n ∈ˢ (omega : V)) :
    booleanBackAndForthStage hB hC eB eC eG n ⊆ˢ
      booleanBackAndForthStage hB hC eB eC eG (vsucc n) := by
  rw [booleanBackAndForthStage_succ eB eC eG hn]
  exact (booleanBackAndForthRound_spec hBa hCa heB heC heG
    (booleanBackAndForthStage_spec hBa hCa heB heC heG hn) hn).2.1

/-- **Source:** Jech, Chapter 7, increasing finite approximations in Exercise 7.22, p.87.
**Statement:** Any earlier internal natural stage is contained in any later stage.
**Proof:** Induct through the successive graph inclusions.
**Formalization:** Inclusion of finite von Neumann ordinals compares the indices. -/
theorem booleanBackAndForthStage_mono_ordinal {eB eC eG m n : V}
    (hBa : IsAtomlessBooleanAlgebra hB) (hCa : IsAtomlessBooleanAlgebra hC)
    (heB : IsFunctionOnto eB omega B) (heC : IsFunctionOnto eC omega C)
    (heG : IsFunctionOnto eG omega (finiteSubsets (prod B C)))
    (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) (hmn : m ⊆ˢ n) :
    booleanBackAndForthStage hB hC eB eC eG m ⊆ˢ booleanBackAndForthStage hB hC eB eC eG n := by
  apply natural_induction (fun n => m ⊆ˢ n →
    booleanBackAndForthStage hB hC eB eC eG m ⊆ˢ booleanBackAndForthStage hB hC eB eC eG n)
    ?_ ?_ hn hmn
  · intro h
    rcases ((ordinal_natural hm).subset_iff ordinal_empty).mp h with rfl | h
    · exact Subset.refl _
    · exact (not_mem_empty m h).elim
  · intro n hn ih h
    rcases ((ordinal_natural hm).subset_iff (ordinal_natural hn).succ).mp h with rfl | h
    · exact Subset.refl _
    · have hmn' : m ⊆ˢ n := by
        rcases mem_vsucc.mp h with h | rfl
        · exact (ordinal_natural hn).subset_of_mem h
        · exact Subset.refl _
      exact Subset.trans (ih hmn') (booleanBackAndForthStage_subset_succ hBa hCa heB heC heG hn)

/-- **Source:** Jech, Chapter 7, increasing finite approximations in Exercise 7.22, p.87.
**Statement:** Any earlier natural stage is contained in any later stage.
**Proof:** Translate numeral comparison into inclusion of the corresponding internal ordinals.
**Formalization:** Preserves the external numeral presentation of the stage inclusion theorem. -/
theorem booleanBackAndForthStage_mono {eB eC eG : V}
    (hBa : IsAtomlessBooleanAlgebra hB) (hCa : IsAtomlessBooleanAlgebra hC)
    (heB : IsFunctionOnto eB omega B) (heC : IsFunctionOnto eC omega C)
    (heG : IsFunctionOnto eG omega (finiteSubsets (prod B C)))
    {m n : Nat} (hmn : m ≤ n) :
    booleanBackAndForthStage hB hC eB eC eG (vnat m) ⊆ˢ
      booleanBackAndForthStage hB hC eB eC eG (vnat n) := by
  rcases Nat.lt_or_eq_of_le hmn with h | rfl
  · exact booleanBackAndForthStage_mono_ordinal hBa hCa heB heC heG
      (vnat_mem_omega m) (vnat_mem_omega n)
      ((ordinal_natural (vnat_mem_omega n)).subset_of_mem (vnat_mem_vnat_of_lt h))
  · exact Subset.refl _

/-- **Source:** Jech, Chapter 7, a common finite stage in Exercise 7.22, p.87.
**Statement:** Any two natural stages are contained in another natural stage.
**Proof:** Their internal ordinal indices are comparable by inclusion, so the larger index suffices.
**Formalization:** The common index is one of the two given members of omega. -/
theorem booleanBackAndForthStage_directed {eB eC eG n m : V}
    (hBa : IsAtomlessBooleanAlgebra hB) (hCa : IsAtomlessBooleanAlgebra hC)
    (heB : IsFunctionOnto eB omega B) (heC : IsFunctionOnto eC omega C)
    (heG : IsFunctionOnto eG omega (finiteSubsets (prod B C)))
    (hn : n ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V)) :
    ∃ k, k ∈ˢ (omega : V) ∧
      booleanBackAndForthStage hB hC eB eC eG n ⊆ˢ booleanBackAndForthStage hB hC eB eC eG k ∧
      booleanBackAndForthStage hB hC eB eC eG m ⊆ˢ booleanBackAndForthStage hB hC eB eC eG k := by
  rcases (ordinal_natural hn).subset_total (ordinal_natural hm) with h | h
  · exact ⟨m, hm, booleanBackAndForthStage_mono_ordinal hBa hCa heB heC heG hn hm h, Subset.refl _⟩
  · exact ⟨n, hn, Subset.refl _, booleanBackAndForthStage_mono_ordinal hBa hCa heB heC heG hm hn h⟩

end Jech.Chapter07
