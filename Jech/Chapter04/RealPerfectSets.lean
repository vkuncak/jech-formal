import Jech.Chapter04.CantorBendixson
import Jech.Chapter04.Continuum

/-!
# The perfect kernel of a closed real set

## Theorem 4.6: Cantor–Bendixson on the real line

**Theorem.** Every uncountable closed subset $F$ of the real line is a
disjoint union
$$F=P\cup S,$$
where $P$ is a nonempty perfect set and $S$ is at most countable.

The preceding abstract derivative construction applies to the real
topology for concrete reasons. Singletons are closed, and the rational
open intervals form a countable basis. These facts ensure that repeated
removal of isolated points stabilizes at a countable ordinal. The
remaining closed set has no isolated points. The discarded points can
all be assigned distinct natural labels by their isolating basis
neighborhoods, so there are at most countably many of them.

The resulting **perfect kernel** is canonical: it is the fixed set
obtained at the first stabilization stage. Every perfect subset of $F$
survives every derivative stage, so it is contained in this kernel.
For a general closed $F$, the kernel is allowed to be empty. When $F$
is uncountable it cannot be empty, since otherwise every point would
belong to the at most countable discarded part. This distinction keeps
the chapter's convention that a perfect set is nonempty.

<details class="proof" markdown="1">
<summary>Proof of the real Cantor–Bendixson theorem</summary>

Use the established real topology, the closedness of every real
singleton, and its rational-interval countable basis as the hypotheses
of the derivative theorem. Let $P$ be the constructed fixed kernel
and let $S=F\setminus P$. The generic construction proves that $P$ is
closed, has no isolated points if nonempty, and that $S$ is at most
countable. It also proves $F=P\cup S$ and $P\cap S=\varnothing$.
Uncountability of $F$ forces $P$ to be nonempty.

For maximality of the kernel, begin with any perfect subset of $F$.
Its points are accumulation points of that same subset, so monotonicity
of the derivative keeps them in each successor stage. At a limit stage
they lie in every earlier stage and hence in the intersection. They
therefore lie in the fixed kernel.

</details>

This decomposition does not yet compute the size of an arbitrary
nonempty perfect set. The branching construction in Theorem 4.5 is
the separate ingredient that turns the decomposition into the
countable-or-continuum conclusion of Corollary 4.7.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, real singleton closedness used in Theorem 4.6,
pp.40–41. **Statement:** The real interval topology is a T1 space.
**Proof:** Apply the proved closed-singleton theorem at each real point.
**Formalization:** Supplies the exact topology/carrier predicate for the generic derivative theorem. -/
theorem real_t1 : IsT1Space (realTopology : V) realSet :=
  fun _ hx => real_singleton_closed hx

/-- **Source:** Jech, Chapter 4, Theorem 4.6, pp.40–41.
**Statement:** Every uncountable closed real set is the disjoint union of a
nonempty perfect real set and an at most countable set.
**Proof:** Specialize the fully constructed derivative decomposition to the
real T1 topology and rational-interval countable basis.
**Formalization:** The actual real cut carrier is used throughout. -/
theorem real_cantor_bendixson {F : V} (hF : IsClosed realTopology realSet F)
    (hunc : UncountableSet F) :
    ∃ P S, IsPerfectSet realTopology realSet P ∧ AtMostCountable S ∧
      F = binUnion P S ∧ inter P S = empty :=
  cantorBendixson_uncountable_decomposition real_topology real_t1 real_secondCountable hF hunc

/-- **Source:** Jech, Chapter 4, canonical perfect part in Theorem 4.6, pp.40–41.
**Statement:** The constructed kernel of an uncountable closed real set is perfect.
**Proof:** The generic fixed-kernel theorem supplies closedness and no isolated
points; uncountability excludes the empty kernel.
**Formalization:** Identifies the specific transfinite construction rather than
only asserting existence of some perfect part. -/
theorem real_cantorBendixsonKernel_perfect {F : V}
    (hF : IsClosed realTopology realSet F) (hunc : UncountableSet F) :
    IsPerfectSet realTopology realSet (cantorBendixsonKernel realTopology realSet F) :=
  cantorBendixsonKernel_perfect real_topology real_t1 real_secondCountable hF hunc

/-- **Source:** Jech, Chapter 4, discarded points in Theorem 4.6, pp.40–41.
**Statement:** The complement of the canonical kernel in any closed real set is at most countable.
**Proof:** Specialize the uniform least-basis isolation-code injection theorem.
**Formalization:** No countable union of arbitrarily chosen enumerations is used. -/
theorem real_cantorBendixsonKernel_removed_countable {F : V}
    (hF : IsClosed realTopology realSet F) :
    AtMostCountable (diff F (cantorBendixsonKernel realTopology realSet F)) :=
  cantorBendixsonKernel_removed_countable real_topology real_t1 real_secondCountable hF

end Jech.Chapter04
