import Jech.Chapter04.Integers

/-!
# Finite iteration and the first exit from a run

## Numerical tools for the fixed-point exercise

Exercise 7.10 studies an ultrafilter unchanged by a function on $\omega$.
Its hint divides the nonfixed points according to whether the function
moves them down or up. A finite run has a first exit, and moving one step
along the run changes that exit distance by one. Parity then separates
a point from its image.

This module proves the elementary iteration facts on the numerical
readings of natural ordinals. Later modules apply them to the actual
internal map, using the established exact numeral correspondence. No
external orbit is treated as an internal set without a bounded graph
or Separation construction.

<details class="proof" markdown="1">
<summary>Least exits and descending runs</summary>

An inhabited property of natural numbers has a least witness, by finite
induction. If a run begins inside a property and eventually leaves it,
its first exit index is positive. The run beginning at the next point
has exactly the former exit index minus one: its terms are the original
terms shifted by one position.

A strictly descending natural run must leave the decreasing condition.
If it did not, its term after $k$ steps plus $k$ would be at most the
initial value. Substituting one more than that value gives a contradiction.
An increasing run, by contrast, may continue forever. In that case its
successive terms strictly increase, and two different iteration indices
cannot name the same term.

</details>
-/

namespace Jech.Chapter07

/-- **Source:** Jech, Chapter 7, finite iterates in Exercise 7.10, pp.86–87.
**Definition:** Natural iteration applies a numerical map the specified finite number of times.
**Rationale:** These are the numerical readings of the internal natural iterates.
**Formalization:** This auxiliary finite recursion will be connected to actual internal function evaluation. -/
def naturalIterate (F : Nat → Nat) : Nat → Nat → Nat
  | 0,n => n
  | k+1,n => F (naturalIterate F k n)

/-- **Source:** Jech, Chapter 7, shift of an orbit in Exercise 7.10, pp.86–87.
**Statement:** Iterating after the first step gives the next iterate.
**Proof:** Induct on the finite iteration index.
**Formalization:** This identity aligns the two first-exit problems. -/
theorem naturalIterate_step (F : Nat → Nat) (k n : Nat) :
    naturalIterate F k (F n) = naturalIterate F (k+1) n := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [naturalIterate] using congrArg F ih

/-- **Source:** Jech, Chapter 7, composition of orbit segments in Exercise 7.10, p.87.
**Statement:** Iteration over a sum of indices is successive iteration.
**Proof:** Induct on the first index and apply the recursive equation.
**Formalization:** All indices are finite numerical readings. -/
theorem naturalIterate_add (F : Nat → Nat) (i j n : Nat) :
    naturalIterate F (i+j) n = naturalIterate F i (naturalIterate F j n) := by
  induction i with
  | zero => rw [Nat.zero_add,naturalIterate]
  | succ i ih => simpa only [Nat.succ_add,naturalIterate] using congrArg F ih

/-- **Source:** Jech, Chapter 7, least finite witness in Exercise 7.10, pp.86–87.
**Definition:** The least natural satisfying a predicate, with zero as an off-domain default.
**Rationale:** Least witnesses avoid simultaneous arbitrary choices.
**Formalization:** Correctness is used only when an inhabited predicate is supplied; the least-number theorem was proved in the finite foundation. -/
noncomputable def orbitLeastNatural (P : Nat → Prop) : Nat := by
  classical
  exact if h : ∃ n, P n then
    Classical.choose (Jech.Foundations.FiniteFragment.exists_least_nat P h) else 0

/-- **Source:** Jech, Chapter 7, least-index specification in Exercise 7.10, pp.86–87.
**Statement:** An inhabited predicate holds at its chosen least natural, which is at most every other witness.
**Proof:** Read the finite least-number theorem's specification.
**Formalization:** No set-theoretic Choice premise is introduced by naming this unique least index. -/
theorem orbitLeastNatural_spec {P : Nat → Prop} (h : ∃ n, P n) :
    P (orbitLeastNatural P) ∧ ∀ n, P n → orbitLeastNatural P ≤ n := by
  unfold orbitLeastNatural
  rw [dite_eq_left h]
  exact Classical.choose_spec (Jech.Foundations.FiniteFragment.exists_least_nat P h)

/-- **Source:** Jech, Chapter 7, length of a finite monotone run in Exercise 7.10, pp.86–87.
**Definition:** The first orbit exit is the least iteration index at which the tested property fails.
**Rationale:** On a finite run it is exactly the distance to its first failing point.
**Formalization:** The totalized value is used only with an explicit eventual-failure witness. -/
noncomputable def firstOrbitExit (F : Nat → Nat) (P : Nat → Prop) (n : Nat) : Nat :=
  orbitLeastNatural (fun k => ¬ P (naturalIterate F k n))

/-- **Source:** Jech, Chapter 7, finite-run parity in Exercise 7.10, pp.86–87.
**Statement:** Starting inside a property and then advancing one step reduces the first-exit distance by one.
**Proof:** Shift the orbit, compare the two least failing indices, and exclude exit index zero.
**Formalization:** The same proof handles decreasing runs and finite increasing runs. -/
theorem firstOrbitExit_step {F : Nat → Nat} {P : Nat → Prop} {n : Nat}
    (hP : P n) (hstop : ∃ k, ¬ P (naturalIterate F k n)) :
    firstOrbitExit F P (F n) + 1 = firstOrbitExit F P n := by
  have h := orbitLeastNatural_spec hstop
  change ¬ P (naturalIterate F (firstOrbitExit F P n) n) ∧
    ∀ k, ¬ P (naturalIterate F k n) → firstOrbitExit F P n ≤ k at h
  have hpos : 0 < firstOrbitExit F P n := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he,naturalIterate] at h
    exact h.1 hP
  have hm : ¬ P (naturalIterate F (firstOrbitExit F P n - 1) (F n)) := by
    rw [naturalIterate_step]
    have he : firstOrbitExit F P n - 1 + 1 = firstOrbitExit F P n := by omega
    rw [he]
    exact h.1
  have hnext := orbitLeastNatural_spec (P := fun k => ¬ P (naturalIterate F k (F n)))
    ⟨firstOrbitExit F P n - 1,hm⟩
  change ¬ P (naturalIterate F (firstOrbitExit F P (F n)) (F n)) ∧
    ∀ k, ¬ P (naturalIterate F k (F n)) → firstOrbitExit F P (F n) ≤ k at hnext
  have hle := hnext.2 _ hm
  have hge := h.2 (firstOrbitExit F P (F n)+1) (by
    rw [← naturalIterate_step]
    exact hnext.1)
  omega

/-- **Source:** Jech, Chapter 7, termination of the decreasing run in Exercise 7.10, p.86.
**Statement:** Every natural orbit eventually reaches a point where the map does not decrease it.
**Proof:** An indefinitely descending orbit would satisfy the impossible bound that its kth term plus k is at most the start for every k.
**Formalization:** The conclusion gives a finite first-exit witness without a Choice assumption. -/
theorem natural_decreasing_run_stops (F : Nat → Nat) (n : Nat) :
    ∃ k, ¬ F (naturalIterate F k n) < naturalIterate F k n := by
  apply Classical.byContradiction
  intro hn
  have hdec : ∀ k, F (naturalIterate F k n) < naturalIterate F k n := by
    intro k
    apply Classical.byContradiction
    exact fun h => hn ⟨k,h⟩
  have hbound : ∀ k, naturalIterate F k n + k ≤ n := by
    intro k
    induction k with
    | zero => simp only [naturalIterate,Nat.add_zero,Nat.le_refl]
    | succ k ih =>
      have hd := hdec k
      rw [naturalIterate]
      omega
  have hh := hbound (n+1)
  omega

/-- **Source:** Jech, Chapter 7, the infinite increasing-orbit set Z in Exercise 7.10, p.87.
**Definition:** An orbit is increasing when the map strictly increases every one of its finite iterates.
**Rationale:** These are exactly the upward-moving points whose run never exits.
**Formalization:** Later Separation forms the corresponding internal natural subset. -/
def HasIncreasingOrbit (F : Nat → Nat) (n : Nat) : Prop :=
  ∀ k, naturalIterate F k n < F (naturalIterate F k n)

/-- **Source:** Jech, Chapter 7, closure of the infinite-run set in Exercise 7.10, p.87.
**Statement:** The next point of an increasing orbit still has an increasing orbit.
**Proof:** Its kth iterate is the original next iterate.
**Formalization:** This supplies the domain condition for the parity comparison. -/
theorem HasIncreasingOrbit.step {F : Nat → Nat} {n : Nat} (h : HasIncreasingOrbit F n) :
    HasIncreasingOrbit F (F n) := by
  intro k
  rw [naturalIterate_step]
  exact h (k+1)

/-- **Source:** Jech, Chapter 7, distinct terms of an infinite increasing orbit, p.87.
**Statement:** Increasing iteration indices strictly increase the orbit value.
**Proof:** Induct on the later index and chain the strict successive comparisons.
**Formalization:** The order is the proved numerical reading of natural membership. -/
theorem HasIncreasingOrbit.strict {F : Nat → Nat} {n : Nat} (h : HasIncreasingOrbit F n)
    (i j : Nat) : i < j → naturalIterate F i n < naturalIterate F j n := by
  induction j with
  | zero => intro hij; omega
  | succ j ih =>
    intro hij
    by_cases he : i = j
    · subst i
      exact h j
    · have hh := ih (by omega)
      have hs := h j
      change naturalIterate F i n < F (naturalIterate F j n)
      omega

/-- **Source:** Jech, Chapter 7, orbit-index cancellation in Exercise 7.10, p.87.
**Statement:** Two equal terms of an increasing orbit have equal iteration indices.
**Proof:** Strict comparison in either unequal direction contradicts equality.
**Formalization:** This is the cancellation needed to make meeting-distance parity independent of witnesses. -/
theorem HasIncreasingOrbit.index_injective {F : Nat → Nat} {n i j : Nat}
    (h : HasIncreasingOrbit F n) (he : naturalIterate F i n = naturalIterate F j n) : i = j := by
  by_cases hij : i < j
  · have hh := h.strict i j hij
    omega
  · by_cases hji : j < i
    · have hh := h.strict j i hji
      omega
    · omega

end Jech.Chapter07
