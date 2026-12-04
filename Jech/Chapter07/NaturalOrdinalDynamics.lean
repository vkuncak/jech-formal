import Jech.Chapter02.OmegaParity
import Jech.Chapter02.FiniteOrdinalArithmetic
import Jech.Chapter03.OrdinalSelections

/-!
# Iteration and first exits on the internal omega

An orbit follows the values of an internal function graph. Its stages
form an omega sequence. A first exit is its least natural stage
outside the tested property. Moving to the next point changes the
exit stage by one, and strictly decreasing orbits cannot continue
forever.
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, orbits in Exercise 7.10, p.87.
**Definition:** The internal orbit is the omega iteration of the graph's value rule.
**Rationale:** The same graph supplies each successive value.
**Formalization:** The orbit itself is a set-coded sequence. -/
noncomputable def naturalOrdinalOrbit (f n : V) : V := omegaIteration (value f) n

/-- **Source:** Jech, Chapter 7, finite iterates in Exercise 7.10, p.87.
**Definition:** The iterate at an ordinal index is the value of the orbit graph there.
**Rationale:** This reads the successive points of the orbit.
**Formalization:** Its intended domain is the internal omega. -/
noncomputable def naturalOrdinalIterate (f k n : V) : V := value (naturalOrdinalOrbit f n) k

/-- **Source:** Jech, Chapter 7, initial orbit point in Exercise 7.10, p.87.
**Statement:** The initial iterate is the starting point.
**Proof:** Apply the zero equation of omega iteration.
**Formalization:** This is an equality of internal values. -/
theorem naturalOrdinalIterate_zero (f n : V) : naturalOrdinalIterate f empty n = n :=
  omegaIteration_zero _ _

/-- **Source:** Jech, Chapter 7, successive orbit points in Exercise 7.10, p.87.
**Statement:** The next iterate applies the graph to the current iterate.
**Proof:** Apply the successor equation of omega iteration.
**Formalization:** The stage is a natural ordinal. -/
theorem naturalOrdinalIterate_succ (f n : V) {k : V} (hk : k ∈ˢ (omega : V)) :
    naturalOrdinalIterate f (vsucc k) n = value f (naturalOrdinalIterate f k n) :=
  omegaIteration_succ _ _ hk

/-- **Source:** Jech, Chapter 7, natural orbits in Exercise 7.10, p.87.
**Statement:** A natural iterate of a natural point belongs to omega.
**Proof:** Induct on the stage and use the codomain of the original map.
**Formalization:** The conclusion is membership in the same natural carrier. -/
theorem naturalOrdinalIterate_mem {f k n : V} (hf : IsFunctionFrom f omega omega)
    (hk : k ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) :
    naturalOrdinalIterate f k n ∈ˢ (omega : V) := by
  refine natural_induction (fun k => naturalOrdinalIterate f k n ∈ˢ (omega : V)) ?_ ?_ hk
  · rwa [naturalOrdinalIterate_zero]
  · intro m hm ih
    rw [naturalOrdinalIterate_succ _ _ hm]
    exact function_value_mem hf ih

/-- **Source:** Jech, Chapter 7, natural orbits in Exercise 7.10, p.87.
**Statement:** The orbit from a natural point is a function graph from omega into omega.
**Proof:** The recursive sequence has domain omega, and closure of the natural iterates bounds its range.
**Formalization:** Both the orbit and its natural domains and values are internal sets. -/
theorem naturalOrdinalOrbit_isFunctionFrom {f n : V} (hf : IsFunctionFrom f omega omega)
    (hn : n ∈ˢ (omega : V)) : IsFunctionFrom (naturalOrdinalOrbit f n) omega omega := by
  have hs : IsSequence (naturalOrdinalOrbit f n) (omega : V) := omegaIteration_sequence _ _
  refine ⟨hs.2.1, hs.2.2, ?_⟩
  intro y hy
  obtain ⟨k, hk, rfl⟩ := (sequence_enumerates_range hs).mp hy
  exact naturalOrdinalIterate_mem hf hk hn

/-- **Source:** Jech, Chapter 7, shifted orbits in Exercise 7.10, p.87.
**Statement:** Iterating from the next point gives exactly the next iterate of the original point.
**Proof:** Induct on the stage and commute the shifts by the successor equation.
**Formalization:** Both orbits are evaluated by their internal graph values. -/
theorem naturalOrdinalIterate_step (f n : V) {k : V} (hk : k ∈ˢ (omega : V)) :
    naturalOrdinalIterate f k (value f n) = naturalOrdinalIterate f (vsucc k) n := by
  refine natural_induction (fun k => naturalOrdinalIterate f k (value f n) =
    naturalOrdinalIterate f (vsucc k) n) ?_ ?_ hk
  · rw [naturalOrdinalIterate_zero, naturalOrdinalIterate_succ _ _ empty_mem_omega, naturalOrdinalIterate_zero]
  · intro m hm ih
    rw [naturalOrdinalIterate_succ _ _ hm, naturalOrdinalIterate_succ _ _ (vsucc_mem_omega hm), ih]

/-- **Source:** Jech, Chapter 7, composition of iterates in Exercise 7.10, p.87.
**Statement:** Iterating over the sum of two finite stages is successive iteration.
**Proof:** Use ordinal addition's initial and successor laws and induct on the first summand.
**Formalization:** The stages and their sum are all in omega. -/
theorem naturalOrdinalIterate_add (f n : V) {i j : V}
    (hi : i ∈ˢ (omega : V)) (hj : j ∈ˢ (omega : V)) :
    naturalOrdinalIterate f (ordinalAdd i j) n = naturalOrdinalIterate f i (naturalOrdinalIterate f j n) := by
  refine natural_induction (fun i => naturalOrdinalIterate f (ordinalAdd i j) n =
    naturalOrdinalIterate f i (naturalOrdinalIterate f j n)) ?_ ?_ hi
  · rw [ordinalAdd_zero_left (ordinal_natural hj), naturalOrdinalIterate_zero]
  · intro k hk ih
    rw [ordinalAdd_succ_left_finite k hj, naturalOrdinalIterate_succ _ _ (ordinalAdd_mem_omega hk hj),
      naturalOrdinalIterate_succ _ _ hk, ih]

/-- **Source:** Jech, Chapter 7, first exit from an orbit run, pp.86–87.
**Definition:** The first ordinal exit is the least natural stage outside the tested property.
**Rationale:** Leastness chooses the stopping distance without selecting arbitrary witnesses.
**Formalization:** Only stages belonging to omega are considered in the ordinal search. -/
noncomputable def naturalOrdinalExit (f : V) (P : V → Prop) (n : V) : V :=
  ordinalLeast omega (fun k => ¬ P (naturalOrdinalIterate f k n))

/-- **Source:** Jech, Chapter 7, first-exit specification in Exercise 7.10, pp.86–87.
**Statement:** The first exit of an eventually stopping orbit is natural and fails the tested property.
**Proof:** Apply leastness to the given stopping witness.
**Formalization:** The stopping stage is a member of the internal omega. -/
theorem naturalOrdinalExit_spec {f n : V} {P : V → Prop}
    (hstop : ∃ k, k ∈ˢ (omega : V) ∧ ¬ P (naturalOrdinalIterate f k n)) :
    naturalOrdinalExit f P n ∈ˢ (omega : V) ∧ ¬ P (naturalOrdinalIterate f (naturalOrdinalExit f P n) n) :=
  ⟨(ordinalLeast_spec ordinal_omega _ hstop).1, (ordinalLeast_spec ordinal_omega _ hstop).2.1⟩

/-- **Source:** Jech, Chapter 7, shifting a first exit in Exercise 7.10, pp.86–87.
**Statement:** When a run starts inside the property and later exits, its exit index is the successor of the exit index for the shifted run.
**Proof:** Shift the witness at the predecessor of the old exit. Leastness in both runs identifies that predecessor with the new exit.
**Formalization:** Both first-exit indices are internal natural ordinals. -/
theorem naturalOrdinalExit_step {f n : V} {P : V → Prop} (hP : P n)
    (hstop : ∃ k, k ∈ˢ (omega : V) ∧ ¬ P (naturalOrdinalIterate f k n)) :
    naturalOrdinalExit f P (value f n) ∈ˢ (omega : V) ∧
      naturalOrdinalExit f P n = vsucc (naturalOrdinalExit f P (value f n)) := by
  have h := naturalOrdinalExit_spec hstop
  have hzero : naturalOrdinalExit f P n ≠ empty := by
    intro he
    rw [he, naturalOrdinalIterate_zero] at h
    exact h.2 hP
  obtain ⟨p, hp, he⟩ := natural_is_successor h.1 hzero
  have hfail : ¬ P (naturalOrdinalIterate f p (value f n)) := by
    rw [naturalOrdinalIterate_step f n hp, ← he]
    exact h.2
  have hnext := naturalOrdinalExit_spec (f := f) (n := value f n) (P := P) ⟨p, hp, hfail⟩
  refine ⟨hnext.1, ?_⟩
  have hnew : naturalOrdinalExit f P (value f n) ⊆ˢ p :=
    ordinalLeast_subset ordinal_omega _ hp hfail
  have hold : naturalOrdinalExit f P n ⊆ˢ vsucc (naturalOrdinalExit f P (value f n)) :=
    ordinalLeast_subset ordinal_omega _ (vsucc_mem_omega hnext.1) (by
      rw [← naturalOrdinalIterate_step f n hnext.1]
      exact hnext.2)
  have hpres : p ∈ˢ vsucc (naturalOrdinalExit f P (value f n)) := hold p (he.symm ▸ self_mem_vsucc p)
  have hback : p ⊆ˢ naturalOrdinalExit f P (value f n) := by
    rcases mem_vsucc.mp hpres with hlt | heq
    · exact (ordinal_natural hnext.1).subset_of_mem hlt
    · rw [heq]
      exact Subset.refl _
  rw [he, Subset.antisymm hback hnew]

/-- **Source:** Jech, Chapter 7, decreasing runs in Exercise 7.10, p.86.
**Statement:** Every internal natural orbit eventually reaches a point where its next value is not smaller.
**Proof:** If it kept decreasing, each value plus its stage would remain at most the start. The successor of the starting point already violates this bound.
**Formalization:** The finite-stage estimate uses ordinal addition and induction in omega. -/
theorem naturalOrdinal_decreasing_stops {f n : V} (hf : IsFunctionFrom f omega omega)
    (hn : n ∈ˢ (omega : V)) :
    ∃ k, k ∈ˢ (omega : V) ∧ ¬ value f (naturalOrdinalIterate f k n) ∈ˢ naturalOrdinalIterate f k n := by
  classical
  apply Classical.byContradiction
  intro hstop
  have hdec (k : V) (hk : k ∈ˢ (omega : V)) :
      naturalOrdinalIterate f (vsucc k) n ∈ˢ naturalOrdinalIterate f k n := by
    rw [naturalOrdinalIterate_succ _ _ hk]
    apply Classical.byContradiction
    intro h
    exact hstop ⟨k, hk, h⟩
  have hbound (k : V) (hk : k ∈ˢ (omega : V)) : ordinalAdd (naturalOrdinalIterate f k n) k ⊆ˢ n := by
    refine natural_induction (fun k => ordinalAdd (naturalOrdinalIterate f k n) k ⊆ˢ n) ?_ ?_ hk
    · rw [naturalOrdinalIterate_zero, ordinalAdd_zero]
      exact Subset.refl _
    · intro j hj ih
      let a := naturalOrdinalIterate f (vsucc j) n
      let b := naturalOrdinalIterate f j n
      have hA := ordinal_natural (naturalOrdinalIterate_mem hf (vsucc_mem_omega hj) hn)
      have hB := ordinal_natural (naturalOrdinalIterate_mem hf hj hn)
      have hsub : vsucc a ⊆ˢ b := hB.succ_subset_iff.mpr (hdec j hj)
      change ordinalAdd a (vsucc j) ⊆ˢ n
      rw [ordinalAdd_succ _ (ordinal_natural hj), ← ordinalAdd_succ_left_finite a hj]
      exact Subset.trans (ordinalAdd_mono_left hA.succ hB (ordinal_natural hj) hsub) ih
  have h := hbound (vsucc n) (vsucc_mem_omega hn)
  have hsub := ordinalAdd_right_subset
    (ordinal_natural (naturalOrdinalIterate_mem hf (vsucc_mem_omega hn) hn)) (ordinal_natural hn).succ
  exact not_mem_self _ (h _ (hsub _ (self_mem_vsucc n)))

/-- **Source:** Jech, Chapter 7, increasing orbits in Exercise 7.10, p.87.
**Definition:** An internal natural orbit is increasing when the map raises every natural iterate.
**Rationale:** These are the upward runs with no first exit.
**Formalization:** Both the comparison and the stage quantifier are internal. -/
def HasIncreasingOrdinalOrbit (f n : V) : Prop :=
  ∀ k, k ∈ˢ (omega : V) → naturalOrdinalIterate f k n ∈ˢ value f (naturalOrdinalIterate f k n)

/-- **Source:** Jech, Chapter 7, shifting an increasing orbit, p.87.
**Statement:** The next point of an increasing orbit still has an increasing orbit.
**Proof:** Each iterate of the shifted run is the next iterate of the original run.
**Formalization:** The stage quantifier ranges over omega. -/
theorem HasIncreasingOrdinalOrbit.step {f n : V} (h : HasIncreasingOrdinalOrbit f n) :
    HasIncreasingOrdinalOrbit f (value f n) := by
  intro k hk
  rw [naturalOrdinalIterate_step f n hk]
  exact h _ (vsucc_mem_omega hk)

/-- **Source:** Jech, Chapter 7, strict order along an increasing orbit, p.87.
**Statement:** A strictly later stage has a strictly greater orbit value.
**Proof:** Induct on the later stage and use transitivity of natural ordinals.
**Formalization:** Both comparisons are internal ordinal membership. -/
theorem HasIncreasingOrdinalOrbit.strict {f n : V} (h : HasIncreasingOrdinalOrbit f n)
    (hf : IsFunctionFrom f omega omega) (hn : n ∈ˢ (omega : V))
    {i j : V} (hj : j ∈ˢ (omega : V)) (hij : i ∈ˢ j) :
    naturalOrdinalIterate f i n ∈ˢ naturalOrdinalIterate f j n := by
  refine natural_induction (fun j => i ∈ˢ j → naturalOrdinalIterate f i n ∈ˢ naturalOrdinalIterate f j n)
    ?_ ?_ hj hij
  · intro h'
    exact (not_mem_empty _ h').elim
  · intro k hk ih hik
    have hs : naturalOrdinalIterate f k n ∈ˢ naturalOrdinalIterate f (vsucc k) n := by
      rw [naturalOrdinalIterate_succ _ _ hk]
      exact h k hk
    rcases mem_vsucc.mp hik with hik | rfl
    · exact (ordinal_natural (naturalOrdinalIterate_mem hf (vsucc_mem_omega hk) hn)).transitive _ _ hs (ih hik)
    · exact hs

/-- **Source:** Jech, Chapter 7, cancellation of equal orbit values, p.87.
**Statement:** Two natural stages with equal values in an increasing orbit are equal.
**Proof:** Either strict comparison of the stages would strictly compare the equal values.
**Formalization:** Cancellation applies to internal indices. -/
theorem HasIncreasingOrdinalOrbit.index_injective {f n : V} (h : HasIncreasingOrdinalOrbit f n)
    (hf : IsFunctionFrom f omega omega) (hn : n ∈ˢ (omega : V)) {i j : V}
    (hi : i ∈ˢ (omega : V)) (hj : j ∈ˢ (omega : V))
    (he : naturalOrdinalIterate f i n = naturalOrdinalIterate f j n) : i = j := by
  rcases (ordinal_natural hi).trichotomy (ordinal_natural hj) with hij | e | hji
  · exact (not_mem_self _ (he ▸ h.strict hf hn hj hij)).elim
  · exact e
  · exact (not_mem_self _ (he.symm ▸ h.strict hf hn hi hji)).elim

end Jech.Chapter07
