import Jech.Chapter04.RealPerfectCardinals

/-!
# Recognizing the perfect kernel by condensation

## Exercise 4.10 — a perfect set consists of condensation points

**Statement.** If $P$ is a perfect real set, prove that $P^*=P$.

Perfectness initially says only that no point is isolated. The local
cardinality theorem strengthens this dramatically: every neighborhood
of a point of $P$ contains continuum many points of $P$. The
condensation operation therefore fixes a perfect real set.

<details class="proof" markdown="1">
<summary>Solution</summary>

Let $x\in P$ and let $U$ be an open neighborhood of $x$. The set
$P\cap U$ is nonempty and has continuum cardinality by the local
perfect-set theorem. It is therefore uncountable, so $x\in P^*$.
Conversely, every condensation point lies in the closure of $P$,
and $P$ is closed. Hence $P^*\subseteq P$ as well.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, Exercise 4.10, p.45.
**Statement:** The condensation set of a perfect real set is the set itself.
**Proof:** Every neighborhood part has continuum cardinality; closedness gives
the reverse inclusion. **Formalization:** Uses the genuine local branching
lower bound, not an assumption that every uncountable set has continuum size. -/
theorem exercise_4_10 {P : V} (hP : IsPerfectSet realTopology realSet P) :
    condensationSet realTopology realSet P = P := by
  apply Subset.antisymm (condensationSet_subset_of_closed real_topology hP.2.1)
  intro x hx
  apply mem_condensationSet.mpr
  refine ⟨hP.2.1.1 x hx, ?_⟩
  intro U hU hxU
  exact equinumerous_reals_uncountable
    (perfect_real_local_equinumerous hP hU ⟨x, hx, hxU⟩)

/-!
## Exercise 4.11 — perfect subsets survive condensation

**Statement.** If $F$ is closed and $P\subseteq F$ is perfect,
prove that $P\subseteq F^*$.

<details class="proof" markdown="1">
<summary>Solution</summary>

Condensation is monotone: an uncountable intersection with $P$ remains
uncountable when $P$ is enlarged to $F$. Thus $P^*\subseteq F^*$.
Exercise 4.10 identifies $P^*$ with $P$. In fact this inclusion does
not require closedness of $F$; the source's closedness premise belongs
to its application to a closed-set decomposition.

</details>
-/

/-- **Source:** Jech, Chapter 4, Exercise 4.11, p.45.
**Statement:** Every perfect real subset of F lies in the condensation set of F.
**Proof:** Use monotonicity and the fixed-point identity for the perfect subset.
**Formalization:** Proves the stronger form without an unnecessary closedness
premise on F. -/
theorem perfect_subset_real_condensation {P F : V}
    (hP : IsPerfectSet realTopology realSet P) (hPF : P ⊆ˢ F) :
    P ⊆ˢ condensationSet realTopology realSet F := by
  have h := condensationSet_mono (T := realTopology) (X := realSet) hPF
  rw [exercise_4_10 hP] at h
  exact h

/-- **Source:** Jech, Chapter 4, Exercise 4.11, p.45.
**Statement:** A perfect subset of a closed real set lies in its condensation set.
**Proof:** Apply the stronger monotonicity consequence.
**Formalization:** Retains the source's closedness premise in the exercise interface. -/
theorem exercise_4_11 {P F : V} (_hF : IsClosed realTopology realSet F)
    (hP : IsPerfectSet realTopology realSet P) (hPF : P ⊆ˢ F) :
    P ⊆ˢ condensationSet realTopology realSet F :=
  perfect_subset_real_condensation hP hPF

/-!
## Exercise 4.12 — condensation identifies the constructed kernel

**Statement.** Let $F$ be an uncountable closed real set, and let
$P$ be the perfect kernel constructed in the Cantor–Bendixson theorem.
Prove that $F^*\subseteq P$, and hence that $F^*=P$.

This gives an intrinsic description of the transfinite construction.
Although the construction removes isolated points stage by stage, its
final result can be recognized directly: a point survives exactly when
every one of its neighborhoods contains uncountably many points of
$F$.

<details class="proof" markdown="1">
<summary>Solution</summary>

The discarded part $F\setminus P$ is at most countable. A point
outside the closed set $P$ has the open complement of $P$ as a
neighborhood. Its intersection with $F$ lies entirely in that
countable discarded part, so the point cannot be a condensation
point of $F$. This proves $F^*\subseteq P$.

The kernel is a perfect subset of $F$, so Exercise 4.11 supplies
$P\subseteq F^*$. The two inclusions identify the sets.

</details>
-/

/-- **Source:** Jech, Chapter 4, Exercise 4.12, p.45.
**Statement:** The condensation set of an uncountable closed real set equals
its canonical Cantor–Bendixson kernel.
**Proof:** The countable discarded part excludes condensation outside the
closed kernel; perfectness gives the reverse inclusion.
**Formalization:** Identifies the particular least-stabilization-stage construction. -/
theorem exercise_4_12 {F : V} (hF : IsClosed realTopology realSet F)
    (hunc : UncountableSet F) :
    condensationSet realTopology realSet F = cantorBendixsonKernel realTopology realSet F := by
  have hs := cantorBendixsonKernel_spec real_topology real_t1 real_secondCountable hF
  apply Subset.antisymm
  · exact condensationSet_subset_closed_remainder hs.1
      (real_cantorBendixsonKernel_removed_countable hF)
  · exact perfect_subset_real_condensation
      (real_cantorBendixsonKernel_perfect hF hunc) hs.2.1

/-!
## Exercise 4.13 — uniqueness of the decomposition

**Statement.** Prove that an uncountable closed real set $F$ has a
unique partition into a perfect set and an at most countable set.
The partition is
$$F=F^*\cup(F\setminus F^*).$$

The word **partition** matters. Its two pieces must be disjoint. If
one merely asks for a union, adding points of the perfect part to the
countable part can change the second piece without changing the
union.

<details class="proof" markdown="1">
<summary>Solution</summary>

Existence follows from Exercise 4.12 and the checked
Cantor–Bendixson partition. For uniqueness, suppose
$F=Q\cup S$, where $Q$ is perfect, $S$ is at most countable,
and the two are disjoint. Exercise 4.11 gives $Q\subseteq F^*$.
Since $F\setminus Q\subseteq S$, the part outside the closed set
$Q$ is at most countable. The same open-complement argument used in
Exercise 4.12 therefore gives $F^*\subseteq Q$. Thus $Q=F^*$.
Disjointness now forces $S=F\setminus F^*$.

No enumeration of the removed part is selected in this argument.
Its proved injection into omega and finite-union/subset cardinal
facts suffice.

</details>
-/

/-- **Source:** Jech, Chapter 4, uniqueness argument in Exercise 4.13, p.45.
**Statement:** Any disjoint perfect/countable decomposition of a real set
has its perfect part equal to the condensation set and its other part equal
to the complement. **Proof:** Compare condensation with the closed perfect
part, then use disjointness to identify the countable part.
**Formalization:** States every union and disjointness hypothesis explicitly. -/
theorem real_perfect_countable_partition_unique {F P S : V}
    (hP : IsPerfectSet realTopology realSet P) (hS : AtMostCountable S)
    (hUnion : F = binUnion P S) (hDisjoint : inter P S = empty) :
    P = condensationSet realTopology realSet F ∧
      S = diff F (condensationSet realTopology realSet F) := by
  have hPF : P ⊆ˢ F := by
    intro x hx
    rw [hUnion]
    exact mem_binUnion.mpr (Or.inl hx)
  have hc : AtMostCountable (diff F P) := by
    apply atMostCountable_subset hS
    intro x hx
    obtain ⟨hxF, hxn⟩ := mem_diff.mp hx
    rw [hUnion] at hxF
    rcases mem_binUnion.mp hxF with hxP | hxS
    · exact (hxn hxP).elim
    · exact hxS
  have he : P = condensationSet realTopology realSet F := Subset.antisymm
    (perfect_subset_real_condensation hP hPF)
    (condensationSet_subset_closed_remainder hP.2.1 hc)
  refine ⟨he, ?_⟩
  rw [← he]
  apply ext
  intro x
  constructor
  · intro hxS
    apply mem_diff.mpr
    refine ⟨hUnion.symm ▸ mem_binUnion.mpr (Or.inr hxS), ?_⟩
    intro hxP
    have hi := mem_inter.mpr ⟨hxP, hxS⟩
    rw [hDisjoint] at hi
    exact not_mem_empty x hi
  · intro hx
    have hxF := (mem_diff.mp hx).1
    rw [hUnion] at hxF
    rcases mem_binUnion.mp hxF with hxP | hxS
    · exact ((mem_diff.mp hx).2 hxP).elim
    · exact hxS

/-- **Source:** Jech, Chapter 4, Exercise 4.13, p.45.
**Statement:** The condensation set and its complement give the unique
perfect/countable partition of any uncountable closed real set.
**Proof:** Identify the condensation set with the canonical perfect kernel;
use its checked partition and the general uniqueness argument.
**Formalization:** Returns existence, disjointness, and uniqueness of both pieces. -/
theorem exercise_4_13 {F : V} (hF : IsClosed realTopology realSet F)
    (hunc : UncountableSet F) :
    IsPerfectSet realTopology realSet (condensationSet realTopology realSet F) ∧
    AtMostCountable (diff F (condensationSet realTopology realSet F)) ∧
    F = binUnion (condensationSet realTopology realSet F)
      (diff F (condensationSet realTopology realSet F)) ∧
    inter (condensationSet realTopology realSet F)
      (diff F (condensationSet realTopology realSet F)) = empty ∧
    ∀ P S, IsPerfectSet realTopology realSet P → AtMostCountable S →
      F = binUnion P S → inter P S = empty →
      P = condensationSet realTopology realSet F ∧
        S = diff F (condensationSet realTopology realSet F) := by
  have he := exercise_4_12 hF hunc
  have hd := cantorBendixson_decomposition real_topology real_t1 real_secondCountable hF
  refine ⟨?_, ?_, ?_, ?_, fun _ _ hP hS hU hD =>
    real_perfect_countable_partition_unique hP hS hU hD⟩
  · rw [he]
    exact real_cantorBendixsonKernel_perfect hF hunc
  · rw [he]
    exact real_cantorBendixsonKernel_removed_countable hF
  · rw [he]
    exact hd.1
  · rw [he]
    exact hd.2.1

end Jech.Chapter04
