import Jech.Chapter04.DescendingSets

/-!
# Limit points and the Cantor–Bendixson construction

## A point can remain near a set without belonging to it

A **limit point** of $A$ is a point $x$ such that every open
neighborhood of $x$ contains a point of $A$ different from $x$.
The **derived set** $A'$ collects these points. The distinction from
closure is the requirement that the witnessing point differ from $x$:
an isolated point belongs to the closure of a set containing it, but
does not belong to its derived set.

A point of $A$ is **isolated in $A$** when some open neighborhood
meets $A$ only at that point. Thus the points of $A\setminus A'$
are precisely its isolated points. The derived set is contained in the
closure, and consequently $A'\subseteq A$ when $A$ is closed.

The real line has the property that every singleton is closed. A space
with this property is called **T1**. We retain this hypothesis explicitly
in the general argument: it is what makes the derived set of every set
closed. A **perfect set**, in the book's convention, is a nonempty closed
set with no isolated points. The nonemptiness requirement will matter
when the transfinite construction terminates at the empty set.

<details class="proof" markdown="1">
<summary>Proof that the derived set is closed</summary>

If $x$ is not a limit point, choose an open neighborhood $U$ whose
intersection with $A$ is contained in $\{x\}$. No other point
$z\in U$ is a limit point either: since singletons are closed,
$U\setminus\{x\}$ is an open neighborhood of $z$ disjoint from
$A$. The original point $x$ is already known not to be a limit point.
Hence $U$ lies in the complement of $A'$. Every point of that
complement has such a neighborhood, so the complement is open.

The other assertions follow directly from the neighborhood tests.
Discarding the inequality in a limit-point witness gives a closure
witness. Failure of the limit-point condition gives the neighborhood
that isolates a point already in $A$.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, limit points and derived sets, p. 40.
**Definition:** Every open neighborhood of a limit point meets A away
from that point. **Rationale:** Distinguishes accumulation from mere
closure membership. **Formalization:** The point lies in the actual
carrier and all neighborhoods are members of its internal topology. -/
def IsLimitPoint (T X A x : V) : Prop :=
  x ∈ˢ X ∧ ∀ U, U ∈ˢ T → x ∈ˢ U →
    ∃ y, y ∈ˢ U ∧ y ∈ˢ A ∧ y ≠ x

/-- **Source:** Jech, Chapter 4, the derived set A prime, p. 40.
**Definition:** The derived set consists of all limit points in the carrier.
**Rationale:** It is the operation iterated in the Cantor–Bendixson proof.
**Formalization:** Separation constructs an actual internal subset. -/
noncomputable def derivedSet (T X A : V) : V := sep X (IsLimitPoint T X A)

/-- **Source:** Jech, Chapter 4, derived-set membership, p. 40.
**Statement:** Membership in the derived set is exactly the limit-point
condition. **Proof:** The carrier condition is already part of the
predicate. **Formalization:** Unfolds the bounded Separation definition. -/
theorem mem_derivedSet {T X A x : V} :
    x ∈ˢ derivedSet T X A ↔ IsLimitPoint T X A x :=
  ⟨fun h => (mem_sep.mp h).2, fun h => mem_sep.mpr ⟨h.1, h⟩⟩

/-- **Source:** Jech, Chapter 4, derived-set carrier bound, p. 40.
**Statement:** Every derived set is contained in its specified carrier.
**Proof:** Apply the Separation bound.
**Formalization:** No topological hypothesis is needed for this bound. -/
theorem derivedSet_subset (T X A : V) : derivedSet T X A ⊆ˢ X := sep_subset

/-- **Source:** Jech, Chapter 4, isolated points, pp. 40–41.
**Definition:** An isolated point belongs to A and has an open neighborhood
meeting A only at that point. **Rationale:** These are exactly the points
removed at a derivative step of a closed set.
**Formalization:** The isolating neighborhood is an actual internal open set. -/
def IsIsolatedPoint (T A x : V) : Prop :=
  x ∈ˢ A ∧ ∃ U, U ∈ˢ T ∧ x ∈ˢ U ∧
    ∀ y, y ∈ˢ U → y ∈ˢ A → y = x

/-- **Source:** Jech, Chapter 4, neighborhood characterization of points
outside the derived set, p. 40. **Statement:** A carrier point fails to be
a limit point exactly when some open neighborhood meets A at most there.
**Proof:** Negate the every-neighborhood condition.
**Formalization:** Does not require the point to belong to A. -/
theorem not_limitPoint_iff {T X A x : V} (hx : x ∈ˢ X) :
    ¬ IsLimitPoint T X A x ↔
      ∃ U, U ∈ˢ T ∧ x ∈ˢ U ∧ ∀ y, y ∈ˢ U → y ∈ˢ A → y = x := by
  classical
  constructor
  · intro hn
    apply Classical.byContradiction
    intro hnone
    apply hn
    refine ⟨hx, ?_⟩
    intro U hU hxU
    apply Classical.byContradiction
    intro hmeet
    apply hnone
    refine ⟨U, hU, hxU, ?_⟩
    intro y hy hyA
    exact Classical.byContradiction (fun hne => hmeet ⟨y, hy, hyA, hne⟩)
  · rintro ⟨U, hU, hxU, hiso⟩ hp
    obtain ⟨y, hy, hyA, hne⟩ := hp.2 U hU hxU
    exact hne (hiso y hy hyA)

/-- **Source:** Jech, Chapter 4, isolated points versus limit points,
p. 40. **Statement:** A point is isolated in a carrier subset exactly when
it belongs to that subset and fails to be a limit point.
**Proof:** Use the preceding neighborhood equivalence.
**Formalization:** Carrier inclusion supplies the required point bound. -/
theorem isolated_iff_not_limitPoint {T X A x : V} (hA : A ⊆ˢ X) :
    IsIsolatedPoint T A x ↔ x ∈ˢ A ∧ ¬ IsLimitPoint T X A x := by
  constructor
  · rintro ⟨hx, hU⟩
    exact ⟨hx, (not_limitPoint_iff (hA x hx)).mpr hU⟩
  · rintro ⟨hx, hn⟩
    exact ⟨hx, (not_limitPoint_iff (hA x hx)).mp hn⟩

/-- **Source:** Jech, Chapter 4, removed isolated points, p. 41.
**Statement:** A member of A minus its derived set is exactly an isolated
point of A. **Proof:** Rewrite difference and derived-set membership.
**Formalization:** Applies to any subset of the carrier, closed or not. -/
theorem mem_diff_derivedSet_iff {T X A x : V} (hA : A ⊆ˢ X) :
    x ∈ˢ diff A (derivedSet T X A) ↔ IsIsolatedPoint T A x := by
  rw [mem_diff, mem_derivedSet, isolated_iff_not_limitPoint hA]

/-- **Source:** Jech, Chapter 4, monotonicity of limit points, pp. 40–41.
**Statement:** The derived set of a smaller set is contained in that of
a larger set. **Proof:** Every neighborhood witness in the smaller set
also belongs to the larger set.
**Formalization:** No closedness or T1 assumption is required. -/
theorem derivedSet_mono {T X A B : V} (hAB : A ⊆ˢ B) :
    derivedSet T X A ⊆ˢ derivedSet T X B := by
  intro x hx
  obtain ⟨hxX, h⟩ := mem_derivedSet.mp hx
  apply mem_derivedSet.mpr
  refine ⟨hxX, ?_⟩
  intro U hU hxU
  obtain ⟨y, hy, hyA, hne⟩ := h U hU hxU
  exact ⟨y, hy, hAB y hyA, hne⟩

/-- **Source:** Jech, Chapter 4, derived sets and closure, p. 40.
**Statement:** The derived set lies inside the closure.
**Proof:** A distinct meeting point is in particular a meeting point.
**Formalization:** Uses the already proved neighborhood criterion for closure. -/
theorem derivedSet_subset_closure {T X A : V} (hT : IsTopologyOn T X) :
    derivedSet T X A ⊆ˢ topologicalClosure T X A := by
  intro x hx
  obtain ⟨hxX, h⟩ := mem_derivedSet.mp hx
  apply (mem_topologicalClosure hT).mpr
  refine ⟨hxX, ?_⟩
  intro U hU hxU
  obtain ⟨y, hy, hyA, _⟩ := h U hU hxU
  exact ⟨y, hy, hyA⟩

/-- **Source:** Jech, Chapter 4, the derivative of a closed set, p. 40.
**Statement:** The derived set of a closed set is contained in it.
**Proof:** It lies in the closure, which equals the original closed set.
**Formalization:** This is the contraction property used along the closed
derivative sequence. -/
theorem derivedSet_subset_of_closed {T X A : V} (hT : IsTopologyOn T X)
    (hA : IsClosed T X A) : derivedSet T X A ⊆ˢ A :=
  Subset.trans (derivedSet_subset_closure hT)
    (topologicalClosure_minimal hT (Subset.refl A) hA)

/-- **Source:** Jech, Chapter 4, closedness of the derived set, p. 40.
**Statement:** In a T1 topological space the derived set of every set is
closed. **Proof:** An isolating neighborhood of a non-limit point contains
no limit points; delete that singleton when testing any other point.
**Formalization:** The singleton-closed hypothesis is explicit. -/
theorem derivedSet_closed {T X : V} (hT : IsTopologyOn T X)
    (hT1 : IsT1Space T X) (A : V) : IsClosed T X (derivedSet T X A) := by
  classical
  refine ⟨derivedSet_subset T X A, hT.open_of_local ?_⟩
  intro x hx
  obtain ⟨hxX, hnx⟩ := mem_diff.mp hx
  have hn : ¬ IsLimitPoint T X A x := fun hp => hnx (mem_derivedSet.mpr hp)
  obtain ⟨U, hU, hxU, hiso⟩ := (not_limitPoint_iff hxX).mp hn
  refine ⟨U, hU, hxU, ?_⟩
  intro z hz
  refine mem_diff.mpr ⟨hT.open_subset hU z hz, ?_⟩
  intro hzD
  by_cases he : z = x
  · exact hn (he ▸ mem_derivedSet.mp hzD)
  have hW := hT.inter_mem hU (hT1 x hxX).2
  have hzW : z ∈ˢ inter U (diff X (sing x)) := mem_inter.mpr
    ⟨hz, mem_diff.mpr ⟨hT.open_subset hU z hz, fun hs => he (mem_sing.mp hs)⟩⟩
  obtain ⟨y, hy, hyA, _⟩ := (mem_derivedSet.mp hzD).2 _ hW hzW
  have hyU := (mem_inter.mp hy).1
  have hyn := (mem_diff.mp (mem_inter.mp hy).2).2
  exact hyn (mem_sing.mpr (hiso y hyU hyA))

/-- **Source:** Jech, Chapter 4, binary closed-set intersections, p. 40.
**Statement:** The intersection of two closed sets is closed.
**Proof:** Its relative complement is the union of their open complements.
**Formalization:** Supplies the elementary closure used in the auxiliary
contracting rule. -/
theorem IsTopologyOn.closed_inter {T X A B : V} (hT : IsTopologyOn T X)
    (hA : IsClosed T X A) (hB : IsClosed T X B) : IsClosed T X (inter A B) := by
  refine ⟨Subset.trans (inter_subset_left A B) hA.1, ?_⟩
  rw [relativeComplement_inter]
  exact hT.binUnion_mem hA.2 hB.2

/-- **Source:** Jech, Chapter 4, perfect sets, p. 40.
**Definition:** A perfect set is nonempty and closed, and each of its
points is a limit point of the set.
**Rationale:** Retains the source's nonempty convention.
**Formalization:** The equivalent fixed-derived-set criterion is proved next. -/
def IsPerfectSet (T X A : V) : Prop :=
  A ≠ empty ∧ IsClosed T X A ∧ ∀ x, x ∈ˢ A → IsLimitPoint T X A x

/-- **Source:** Jech, Chapter 4, fixed points of the derivative, p. 40.
**Statement:** A nonempty closed set is perfect exactly when it equals
its derived set. **Proof:** One inclusion follows from closedness and the
other says every original point is a limit point.
**Formalization:** The nonempty and closed conditions remain explicit. -/
theorem perfect_iff_derivedSet_eq {T X A : V} (hT : IsTopologyOn T X) :
    IsPerfectSet T X A ↔ A ≠ empty ∧ IsClosed T X A ∧ derivedSet T X A = A := by
  constructor
  · rintro ⟨hne, hA, hp⟩
    exact ⟨hne, hA, Subset.antisymm (derivedSet_subset_of_closed hT hA)
      (fun x hx => mem_derivedSet.mpr (hp x hx))⟩
  · rintro ⟨hne, hA, he⟩
    exact ⟨hne, hA, fun _ hx => mem_derivedSet.mp (he.symm ▸ hx)⟩

/-!
## The closed derivative sequence

For a closed starting set $F$, define

$$F_0=F,\qquad F_{\alpha+1}=F_\alpha',\qquad
F_\lambda=\bigcap_{\xi<\lambda}F_\xi
\quad(\lambda\ne0\text{ a limit}).$$

Every stage is closed and later stages are contained in earlier ones.
To reuse the general contracting recursion, the implementation applies
$B\mapsto B\cap B'$. On every closed input this equals $B'$, so
the proved equations above are exactly the book's equations. The
intersection only specifies the auxiliary rule on nonclosed inputs,
which never occur along this sequence.

The construction is defined for all ordinal stages, not only for
countable ones. Countability enters in the theorem that it eventually
stops changing in a second-countable space.

<details class="proof" markdown="1">
<summary>Proof that the source recursion is preserved</summary>

At zero, the stage is the assumed closed set. A successor is an
intersection of a closed set with its closed derived set. A limit is
an intersection of closed sets. Transfinite induction therefore proves
closedness at every stage. The inclusion $B'\subseteq B$ for closed
$B$ removes the auxiliary intersection at each successor. The general
descending-iteration theorems now give decreasingness and permanence
of a fixed stage.

</details>
-/

/-- **Source:** Jech, Chapter 4, implementation of the closed derivative
recursion, p. 40. **Definition:** Pruning retains those points of a set
that are its limit points. **Rationale:** This rule contracts on every
input and equals the derived set on closed inputs.
**Formalization:** The agreement with the source operation is proved below. -/
noncomputable def derivativePruning (T X A : V) : V := inter A (derivedSet T X A)

/-- **Source:** Jech, Chapter 4, contracting derivative implementation,
p. 40. **Statement:** Pruning is contracting on the carrier.
**Proof:** Its output is an intersection with its input.
**Formalization:** This supports the general recursion without imposing
closedness on every possible argument to the auxiliary rule. -/
theorem derivativePruning_contracting (T X : V) :
    IsContractingOn (derivativePruning T X) X :=
  fun A _ => inter_subset_left A (derivedSet T X A)

/-- **Source:** Jech, Chapter 4, exact derivative successor rule, p. 40.
**Statement:** On a closed set pruning is precisely the derived set.
**Proof:** The derived set is already contained in the closed input.
**Formalization:** Establishes that the auxiliary contracting rule does
not alter any stage of the intended construction. -/
theorem derivativePruning_eq {T X A : V} (hT : IsTopologyOn T X)
    (hA : IsClosed T X A) : derivativePruning T X A = derivedSet T X A := by
  apply Subset.antisymm (inter_subset_right A _)
  intro x hx
  exact mem_inter.mpr ⟨derivedSet_subset_of_closed hT hA x hx, hx⟩

/-- **Source:** Jech, Chapter 4, Cantor–Bendixson stages, pp. 40–41.
**Definition:** The stage family is the transfinite iteration of derivative
pruning from the initial set. **Rationale:** Closed starting sets satisfy
the exact initial, derived-successor, and intersection-limit equations.
**Formalization:** Reuses the internal recursion and bounded histories
already constructed in DescendingSets. -/
noncomputable def cantorBendixsonStage (T X F a : V) : V :=
  descendingIterate X F (derivativePruning T X) a

/-- **Source:** Jech, Chapter 4, zeroth Cantor–Bendixson stage, p. 40.
**Statement:** Stage zero is the initial set.
**Proof:** Apply the descending recursion's initial equation.
**Formalization:** No topological hypotheses are needed for this clause. -/
theorem cantorBendixsonStage_zero (T X F : V) :
    cantorBendixsonStage T X F empty = F := descendingIterate_zero _ _ _

/-- **Source:** Jech, Chapter 4, limit Cantor–Bendixson stage, p. 40.
**Statement:** A nonzero limit stage intersects all its predecessors.
**Proof:** Apply the descending recursion's limit equation.
**Formalization:** All earlier values are collected by internal Replacement. -/
theorem cantorBendixsonStage_limit (T X F : V) {a : V}
    (ha : IsLimitOrdinal a) (hne : a ≠ empty) :
    cantorBendixsonStage T X F a =
      familyInter X (image (cantorBendixsonStage T X F) a) :=
  descendingIterate_limit _ _ _ ha hne

/-- **Source:** Jech, Chapter 4, closedness of every derivative stage,
p. 40. **Statement:** In a T1 space all stages starting from a closed set
are closed. **Proof:** Transfinite induction uses closed derived sets,
binary closed intersections, and arbitrary closed intersections.
**Formalization:** This proves the invariant needed to identify the
successor operation with the source's unrestricted derived set. -/
theorem cantorBendixsonStage_closed {T X F : V} (hT : IsTopologyOn T X)
    (hT1 : IsT1Space T X) (hF : IsClosed T X F) {a : V} (ha : IsOrdinal a) :
    IsClosed T X (cantorBendixsonStage T X F a) := by
  apply transfinite_induction (fun a => IsClosed T X (cantorBendixsonStage T X F a))
    _ _ _ a ha
  · rw [cantorBendixsonStage_zero]
    exact hF
  · intro b hb ih
    change IsClosed T X (descendingIterate X F (derivativePruning T X) (vsucc b))
    rw [descendingIterate_succ X F (derivativePruning T X) hb]
    exact hT.closed_inter ih (derivedSet_closed hT hT1 _)
  · intro b hb hne ih
    rw [cantorBendixsonStage_limit T X F hb hne]
    apply hT.closed_familyInter
    intro A hA
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hA
    exact ih c hc

/-- **Source:** Jech, Chapter 4, successor Cantor–Bendixson stage, p. 40.
**Statement:** Each successor stage is exactly the derived set of its
predecessor. **Proof:** The predecessor is closed, so pruning equals its
derived set. **Formalization:** This is the displayed source recurrence,
without an extra intersection in the conclusion. -/
theorem cantorBendixsonStage_succ {T X F : V} (hT : IsTopologyOn T X)
    (hT1 : IsT1Space T X) (hF : IsClosed T X F) {a : V} (ha : IsOrdinal a) :
    cantorBendixsonStage T X F (vsucc a) =
      derivedSet T X (cantorBendixsonStage T X F a) := by
  change descendingIterate X F (derivativePruning T X) (vsucc a) = _
  rw [descendingIterate_succ X F (derivativePruning T X) ha]
  exact derivativePruning_eq hT (cantorBendixsonStage_closed hT hT1 hF ha)

/-- **Source:** Jech, Chapter 4, decreasing Cantor–Bendixson sequence,
p. 40. **Statement:** Later ordinal stages are contained in earlier ones.
**Proof:** Apply the general contracting-iteration comparison theorem.
**Formalization:** Only the initial carrier inclusion is needed for this law. -/
theorem cantorBendixsonStage_antitone {T X F a b : V} (hF : F ⊆ˢ X)
    (ha : IsOrdinal a) (hb : IsOrdinal b) (hab : a ⊆ˢ b) :
    cantorBendixsonStage T X F b ⊆ˢ cantorBendixsonStage T X F a :=
  descendingIterate_antitone hF (derivativePruning_contracting T X) ha hb hab

/-- **Source:** Jech, Chapter 4, containment in the original closed set,
p. 40. **Statement:** Every ordinal stage is contained in the initial set.
**Proof:** Compare with stage zero.
**Formalization:** Applies even when only carrier inclusion is assumed. -/
theorem cantorBendixsonStage_subset_initial {T X F a : V} (hF : F ⊆ˢ X)
    (ha : IsOrdinal a) : cantorBendixsonStage T X F a ⊆ˢ F :=
  descendingIterate_subset_initial hF (derivativePruning_contracting T X) ha

/-!
## Countably many basic neighborhoods bound the changes

Suppose a closed stage $F_\alpha$ properly contains its next stage.
Choose a removed point. The complement of the next stage is open, so
some basic neighborhood of that point meets $F_\alpha$ and misses
$F_{\alpha+1}$. That basic neighborhood cannot serve the same role
at any later step, because all later stages lie in $F_{\alpha+1}$.

If the basis is at most countable, the least-label theorem therefore
gives a fixed stage below $\operatorname{Hartogs}(\omega)$. The
least such stage is the **Cantor–Bendixson index** used here. The set
at that stage is the **perfect kernel**; it is either empty or perfect.
In the strengthened theorem for arbitrary closed sets, the empty case
must be retained.

<details class="proof" markdown="1">
<summary>Proof of countable stabilization</summary>

Use as a label any basis member meeting the earlier closed set and
disjoint from the next one. Closedness of the next stage and the basis
refinement property give an available label for every strict step.
Decreasingness prevents reuse at a later step. The shared least-code
argument now produces a fixed stage below the Hartogs ordinal.

Selecting the least fixed stage within that ordinal is legitimate
ordinal minimization. Its membership below Hartogs of $\omega$
proves that the selected ordinal is at most countable. The permanence
theorem makes the entire later tail constant, and the exact successor
equation says that its value equals its own derived set.

</details>
-/

/-- **Source:** Jech, Chapter 4, second-countable closed-chain argument
in Theorem 4.6, p. 40. **Statement:** Every ordinal-indexed decreasing
family of closed sets in a second-countable space has equal consecutive
stages below Hartogs of omega. **Proof:** A basis member meeting a strict
stage and missing the next cannot label any later step.
**Formalization:** Isolates the countable-basis argument from the particular
derivative operation. -/
theorem closed_descending_stabilizes {T X : V} (_hT : IsTopologyOn T X)
    (hsecond : IsSecondCountable T X) (F : V → V)
    (hclosed : ∀ a, IsOrdinal a → IsClosed T X (F a))
    (hdesc : ∀ a b, IsOrdinal a → IsOrdinal b → a ⊆ˢ b → F b ⊆ˢ F a) :
    ∃ a, a ∈ˢ hartogs (omega : V) ∧ F a = F (vsucc a) := by
  classical
  obtain ⟨B, hB, hcount⟩ := hsecond
  apply countable_labels_stabilize F hcount
    (fun a U => (∃ x, x ∈ˢ U ∧ x ∈ˢ F a) ∧
      ∀ y, y ∈ˢ U → ¬ y ∈ˢ F (vsucc a))
  · intro a ha hne
    have hs := hdesc a (vsucc a) ha ha.succ (fun x hx => mem_vsucc.mpr (Or.inl hx))
    have hex : ∃ x, x ∈ˢ F a ∧ ¬ x ∈ˢ F (vsucc a) := by
      apply Classical.byContradiction
      intro hn
      apply hne
      apply Subset.antisymm _ hs
      intro x hx
      exact Classical.byContradiction (fun hnx => hn ⟨x, hx, hnx⟩)
    obtain ⟨x, hx, hnx⟩ := hex
    have hxC := mem_diff.mpr ⟨(hclosed a ha).1 x hx, hnx⟩
    obtain ⟨U, hU, hxU, hsub⟩ :=
      hB.2.2 (diff X (F (vsucc a))) (hclosed (vsucc a) ha.succ).2 x hxC
    exact ⟨U, hU, ⟨x, hxU, hx⟩, fun y hy => (mem_diff.mp (hsub y hy)).2⟩
  · intro a b ha hb hab U _ hUa hUb
    obtain ⟨x, hxU, hxF⟩ := hUb.1
    exact hUa.2 x hxU
      (hdesc (vsucc a) b ha.succ hb (hb.succ_subset_iff.mpr hab) x hxF)

/-- **Source:** Jech, Chapter 4, existence of a countable fixed derivative
stage, p. 40. **Statement:** A closed set in a second-countable T1 space
has a fixed derivative stage below Hartogs of omega.
**Proof:** All stages are closed and decreasing, so apply the closed-chain
stabilization theorem. **Formalization:** No countable Choice assumption
is added to the topology hypotheses. -/
theorem cantorBendixsonStage_stabilizes {T X F : V} (hT : IsTopologyOn T X)
    (hT1 : IsT1Space T X) (hsecond : IsSecondCountable T X)
    (hF : IsClosed T X F) :
    ∃ a, a ∈ˢ hartogs (omega : V) ∧
      cantorBendixsonStage T X F a = cantorBendixsonStage T X F (vsucc a) :=
  closed_descending_stabilizes hT hsecond (cantorBendixsonStage T X F)
    (fun _ ha => cantorBendixsonStage_closed hT hT1 hF ha)
    (fun _ _ ha hb hab => cantorBendixsonStage_antitone hF.1 ha hb hab)

/-- **Source:** Jech, Chapter 4, first fixed derivative stage, pp. 40–41.
**Definition:** The index is the least fixed stage below Hartogs of omega.
**Rationale:** The preceding theorem proves this bounded predicate is
inhabited under the stated topological hypotheses.
**Formalization:** The definition is totalized; only the proved successful
case is used in the decomposition theorem. -/
noncomputable def cantorBendixsonIndex (T X F : V) : V :=
  ordinalLeast (hartogs omega) (fun a =>
    cantorBendixsonStage T X F a = cantorBendixsonStage T X F (vsucc a))

/-- **Source:** Jech, Chapter 4, least stabilization index, pp. 40–41.
**Statement:** The selected index lies below Hartogs of omega, is fixed,
and is no greater than any other fixed stage below that bound.
**Proof:** Apply the least-ordinal-witness specification to the proved
existence theorem. **Formalization:** All three successful-selection
properties are stated explicitly. -/
theorem cantorBendixsonIndex_spec {T X F : V} (hT : IsTopologyOn T X)
    (hT1 : IsT1Space T X) (hsecond : IsSecondCountable T X)
    (hF : IsClosed T X F) :
    cantorBendixsonIndex T X F ∈ˢ hartogs (omega : V) ∧
    cantorBendixsonStage T X F (cantorBendixsonIndex T X F) =
      cantorBendixsonStage T X F (vsucc (cantorBendixsonIndex T X F)) ∧
    ∀ a, a ∈ˢ hartogs (omega : V) →
      cantorBendixsonStage T X F a = cantorBendixsonStage T X F (vsucc a) →
      a = cantorBendixsonIndex T X F ∨ cantorBendixsonIndex T X F ∈ˢ a :=
  ordinalLeast_spec (hartogs_ordinal omega) _
    (cantorBendixsonStage_stabilizes hT hT1 hsecond hF)

/-- **Source:** Jech, Chapter 4, countability of the stopping ordinal,
p. 40. **Statement:** The selected index is an at most countable ordinal.
**Proof:** Unpack membership in Hartogs of omega.
**Formalization:** Includes zero and finite stopping indices. -/
theorem cantorBendixsonIndex_countable {T X F : V} (hT : IsTopologyOn T X)
    (hT1 : IsT1Space T X) (hsecond : IsSecondCountable T X)
    (hF : IsClosed T X F) :
    IsOrdinal (cantorBendixsonIndex T X F) ∧ AtMostCountable (cantorBendixsonIndex T X F) := by
  have h := mem_hartogs_iff.mp (cantorBendixsonIndex_spec hT hT1 hsecond hF).1
  exact ⟨h.1, atMostCountable_iff_cardinalLE_omega.mpr h.2⟩

/-- **Source:** Jech, Chapter 4, perfect kernel in the Cantor–Bendixson
construction, p. 41. **Definition:** The kernel is the value at the first
fixed stage. **Rationale:** Its derivative equals itself, and the remaining
points are the isolated points removed during the iteration.
**Formalization:** This is a specific internal set, not an existentially
assumed perfect subset. -/
noncomputable def cantorBendixsonKernel (T X F : V) : V :=
  cantorBendixsonStage T X F (cantorBendixsonIndex T X F)

/-- **Source:** Jech, Chapter 4, permanence of the perfect kernel,
p. 41. **Statement:** Every stage at or beyond the selected index equals
the kernel. **Proof:** Apply permanent stabilization to the fixed-stage
specification. **Formalization:** The conclusion holds for all later
ordinals, not only countable ones. -/
theorem cantorBendixsonStage_stable {T X F : V} (hT : IsTopologyOn T X)
    (hT1 : IsT1Space T X) (hsecond : IsSecondCountable T X)
    (hF : IsClosed T X F) {b : V} (hb : IsOrdinal b)
    (hab : cantorBendixsonIndex T X F ⊆ˢ b) :
    cantorBendixsonStage T X F b = cantorBendixsonKernel T X F :=
  descendingIterate_stable hF.1 (derivativePruning_contracting T X)
    (cantorBendixsonIndex_countable hT hT1 hsecond hF).1
    (cantorBendixsonIndex_spec hT hT1 hsecond hF).2.1 b hb hab

/-- **Source:** Jech, Chapter 4, fixed-derived-set kernel, p. 41.
**Statement:** The kernel is closed, lies in F, and equals its own derived
set. **Proof:** Use the closed-stage invariant, initial containment, and
the exact successor equation at the fixed index.
**Formalization:** These properties also cover the empty kernel. -/
theorem cantorBendixsonKernel_spec {T X F : V} (hT : IsTopologyOn T X)
    (hT1 : IsT1Space T X) (hsecond : IsSecondCountable T X)
    (hF : IsClosed T X F) :
    IsClosed T X (cantorBendixsonKernel T X F) ∧
    cantorBendixsonKernel T X F ⊆ˢ F ∧
    derivedSet T X (cantorBendixsonKernel T X F) = cantorBendixsonKernel T X F := by
  have ha := (cantorBendixsonIndex_countable hT hT1 hsecond hF).1
  have hfix := (cantorBendixsonIndex_spec hT hT1 hsecond hF).2.1
  refine ⟨cantorBendixsonStage_closed hT hT1 hF ha,
    cantorBendixsonStage_subset_initial hF.1 ha, ?_⟩
  exact (cantorBendixsonStage_succ hT hT1 hF ha).symm.trans hfix.symm

/-!
## Coding all removed points at once

The next task is stronger than counting the stages: all points removed
before stabilization must form an at most countable set. We do not infer
this by taking a countable union of countable sets, which could hide a
choice principle. Instead we give every removed point a distinct
natural-number code directly.

Every removed point $x$ has a unique stage $\alpha$ at which it is
isolated in $F_\alpha$. Existence follows because a point cannot first
disappear at an intersection limit; uniqueness follows from
decreasingness. Refine an isolating neighborhood to a basis member.
Fix one injection of the basis into $\omega$, and let $k(x)$ be the
least code of a basis member isolating $x$ at its removal stage.

If $k(x)=k(y)$, both codes describe the same basic open set. Compare
the removal stages. If $x$ is removed earlier, the later point $y$
still belongs to that earlier stage; the common basic neighborhood
therefore forces $y=x$. The reverse comparison gives the same result.
Thus $x\mapsto k(x)$ is injective.

<details class="proof" markdown="1">
<summary>Proof of the unique removal stage and the code injection</summary>

The general descending-iteration lemma locates a successor at which a
point disappears and proves that no other successor can remove it.
The exact derivative equation identifies disappearance there with
isolation. The basis property refines its open isolating neighborhood
without losing the point or adding any other point of that stage.

For each removed point, form the predicate on $\omega$ saying that
a number is the code of such an isolating basis member. This predicate
is inhabited and has a least member. Its definition allows the removal
stage as an existential witness; the preceding uniqueness theorem shows
that this is precisely the source's least code at the unique removal
stage. Equal least codes imply equal basis members because the fixed
basis coding is injective. Comparing the stages then proves equality of
the points. Replacement supplies the actual internal injection graph.

</details>
-/

/-- **Source:** Jech, Chapter 4, unique isolated-point removal stage,
p. 41. **Statement:** Every point lost by a stage is isolated at exactly
one earlier stage, and at no other ordinal stage.
**Proof:** Use successor-removal existence and uniqueness, then identify
nonmembership in the derivative with isolation.
**Formalization:** The uniqueness quantifier ranges over all ordinals. -/
theorem cantorBendixson_removed_at_unique {T X F b x : V}
    (hT : IsTopologyOn T X) (hT1 : IsT1Space T X) (hF : IsClosed T X F)
    (hb : IsOrdinal b) (hx : x ∈ˢ diff F (cantorBendixsonStage T X F b)) :
    ∃ a, a ∈ˢ b ∧ IsIsolatedPoint T (cantorBendixsonStage T X F a) x ∧
      ∀ c, IsOrdinal c → IsIsolatedPoint T (cantorBendixsonStage T X F c) x → c = a := by
  obtain ⟨hxF, hnx⟩ := mem_diff.mp hx
  obtain ⟨a, ha, hxa, hna⟩ :=
    descendingIterate_removed_at (G := derivativePruning T X) hF.1 hb x hxF hnx
  have hoa := hb.mem ha
  have hnaD : ¬ x ∈ˢ derivedSet T X (cantorBendixsonStage T X F a) := by
    intro hxD
    apply hna
    change x ∈ˢ cantorBendixsonStage T X F (vsucc a)
    exact (cantorBendixsonStage_succ hT hT1 hF hoa).symm ▸ hxD
  have hiso : IsIsolatedPoint T (cantorBendixsonStage T X F a) x :=
    (mem_diff_derivedSet_iff (cantorBendixsonStage_closed hT hT1 hF hoa).1).mp
      (mem_diff.mpr ⟨hxa, hnaD⟩)
  refine ⟨a, ha, hiso, ?_⟩
  intro c hc hcis
  have hcn := (isolated_iff_not_limitPoint
    (cantorBendixsonStage_closed hT hT1 hF hc).1).mp hcis
  have hnc : ¬ x ∈ˢ cantorBendixsonStage T X F (vsucc c) := by
    rw [cantorBendixsonStage_succ hT hT1 hF hc, mem_derivedSet]
    exact hcn.2
  exact descendingIterate_removal_unique hF.1 (derivativePruning_contracting T X)
    hc hoa hcis.1 hnc hxa hna

/-- **Source:** Jech, Chapter 4, least rational-interval index k(a) in
the Cantor–Bendixson proof, p. 41. **Definition:** The isolation code is
the least natural code of a basis member isolating the point at some
stage before the stated bound. **Rationale:** Removed points have a unique
such stage, so this matches the source's least code at that stage.
**Formalization:** The chosen coding map and the internal basis are explicit;
the successful case is justified in the injection theorem. -/
noncomputable def cantorBendixsonIsolationCode (T X F b B q x : V) : V :=
  ordinalLeast omega (fun n => ∃ a, a ∈ˢ b ∧ x ∈ˢ cantorBendixsonStage T X F a ∧
    ∃ U, U ∈ˢ B ∧ x ∈ˢ U ∧
      (∀ y, y ∈ˢ U → y ∈ˢ cantorBendixsonStage T X F a → y = x) ∧ value q U = n)

/-- **Source:** Jech, Chapter 4, injective least-interval coding of removed
points, p. 41. **Statement:** The isolation-code graph injects all points
removed by any ordinal stage into omega.
**Proof:** Least codes exist by basis refinement. Equal codes identify
the basis member, and comparison of the two removal stages then identifies
the points. **Formalization:** This is the actual internal injection;
no union-of-countable-sets principle is used. -/
theorem cantorBendixsonIsolationCode_isInjection {T X F b B q : V}
    (hT : IsTopologyOn T X) (hT1 : IsT1Space T X) (hF : IsClosed T X F)
    (hb : IsOrdinal b) (hB : IsBasisOn B T X) (hq : IsInjectionFrom q B omega) :
    IsInjectionFrom
      (graph (diff F (cantorBendixsonStage T X F b))
        (cantorBendixsonIsolationCode T X F b B q))
      (diff F (cantorBendixsonStage T X F b)) omega := by
  let P := fun x n => ∃ a, a ∈ˢ b ∧ x ∈ˢ cantorBendixsonStage T X F a ∧
    ∃ U, U ∈ˢ B ∧ x ∈ˢ U ∧
      (∀ y, y ∈ˢ U → y ∈ˢ cantorBendixsonStage T X F a → y = x) ∧ value q U = n
  let code := cantorBendixsonIsolationCode T X F b B q
  have hspec : ∀ x, x ∈ˢ diff F (cantorBendixsonStage T X F b) →
      code x ∈ˢ omega ∧ P x (code x) := by
    intro x hx
    obtain ⟨a, ha, hiso, _⟩ := cantorBendixson_removed_at_unique hT hT1 hF hb hx
    obtain ⟨U, hU, hxU, honly⟩ := hiso.2
    obtain ⟨W, hW, hxW, hWU⟩ := hB.2.2 U hU x hxU
    have hs := ordinalLeast_spec ordinal_omega (P x)
      ⟨value q W, function_value_mem hq.1 hW, a, ha, hiso.1,
        W, hW, hxW, (fun y hy hyF => honly y (hWU y hy) hyF), rfl⟩
    exact ⟨hs.1, hs.2.1⟩
  apply graph_isInjectionFrom (fun x hx => (hspec x hx).1)
  intro x y hx hy he
  obtain ⟨a, ha, hxa, U, hU, hxU, hUx, hqU⟩ := (hspec x hx).2
  obtain ⟨c, hc, hyc, W, hW, hyW, hWy, hqW⟩ := (hspec y hy).2
  have hUW : U = W := hq.value_injective hU hW (hqU.trans (he.trans hqW.symm))
  subst W
  rcases (hb.mem ha).subset_total (hb.mem hc) with hac | hca
  · exact (hUx y hyW (cantorBendixsonStage_antitone hF.1 (hb.mem ha) (hb.mem hc) hac y hyc)).symm
  · exact hWy x hxU (cantorBendixsonStage_antitone hF.1 (hb.mem hc) (hb.mem ha) hca x hxa)

/-- **Source:** Jech, Chapter 4, countability of the removed part,
p. 41. **Statement:** The points removed by any ordinal stage form an
at most countable set. **Proof:** Fix one injection of a countable basis
into omega and use the explicit isolation-code injection.
**Formalization:** The bound on the stage need not itself be countable. -/
theorem cantorBendixson_removed_countable {T X F b : V}
    (hT : IsTopologyOn T X) (hT1 : IsT1Space T X)
    (hsecond : IsSecondCountable T X) (hF : IsClosed T X F) (hb : IsOrdinal b) :
    AtMostCountable (diff F (cantorBendixsonStage T X F b)) := by
  obtain ⟨B, hB, hcount⟩ := hsecond
  obtain ⟨q, hq⟩ := hcount.cardinalLE
  apply atMostCountable_iff_cardinalLE_omega.mpr
  exact ⟨_, cantorBendixsonIsolationCode_isInjection hT hT1 hF hb hB hq⟩

/-!
## The decomposition and its precise boundary cases

Let $\theta$ be the first fixed stage and put $P=F_\theta$ and
$S=F\setminus P$. The preceding results give

$$F=P\cup S,\qquad P\cap S=\varnothing,\qquad
S\text{ is at most countable},\qquad P'=P.$$

The kernel $P$ is closed. If it is nonempty, it is perfect. If the
original closed set $F$ is uncountable, the kernel cannot be empty,
because then $F=S$ would be at most countable. This proves the
Cantor–Bendixson conclusion in the source, and also the version for
arbitrary closed sets in which an empty kernel is allowed.

The kernel contains every perfect subset of $F$: a perfect subset
survives every derivative step and every limit intersection. This is a
maximality statement about the constructed kernel. In a general
second-countable T1 space, it does not yet identify all possible
decompositions into a perfect part and a countable remainder. The later
condensation-point exercises for the real line use the additional fact
that nonempty perfect real sets are uncountable.

<details class="proof" markdown="1">
<summary>Proof of the decomposition and maximality</summary>

Take the two displayed actual sets $P$ and $S$. Initial-stage
containment gives the union equality, and the definition of difference
gives disjointness. The fixed-stage equation and closedness give
perfectness when $P$ is nonempty. The isolation-code injection proves
the countability of $S$, and therefore rules out an empty kernel when
$F$ is uncountable.

For maximality, let $Q\subseteq F$ be perfect and induct on the
stage. It is contained in stage zero. If $Q\subseteq F_\alpha$,
each point of $Q$ is a limit point of $Q$, hence a limit point of
$F_\alpha$, and so survives to the next stage. At a limit it lies
in every earlier stage and therefore in their intersection. In
particular, $Q\subseteq F_\theta=P$.

</details>
-/

/-- **Source:** Jech, Chapter 4, least fixed derivative stage, p. 40.
**Statement:** The selected index is no greater than any fixed ordinal
stage, including stages beyond the Hartogs bound.
**Proof:** Ordinal comparison reduces a hypothetical smaller fixed stage
to one inside the least-witness bound, contradicting its minimality.
**Formalization:** Upgrades bounded leastness to leastness among all ordinals. -/
theorem cantorBendixsonIndex_least {T X F a : V} (hT : IsTopologyOn T X)
    (hT1 : IsT1Space T X) (hsecond : IsSecondCountable T X)
    (hF : IsClosed T X F) (ha : IsOrdinal a)
    (hfix : cantorBendixsonStage T X F a = cantorBendixsonStage T X F (vsucc a)) :
    cantorBendixsonIndex T X F ⊆ˢ a := by
  have hs := cantorBendixsonIndex_spec hT hT1 hsecond hF
  have ht := (hartogs_ordinal omega).mem hs.1
  rcases ht.trichotomy ha with hta | he | hat
  · exact ha.subset_of_mem hta
  · exact he ▸ Subset.refl a
  · have ham := (hartogs_ordinal omega).transitive _ _ hs.1 hat
    rcases hs.2.2 a ham hfix with he | hta
    · exact (ht.not_mem_self (he ▸ hat)).elim
    · exact (ht.mem_asymm hat hta).elim

/-- **Source:** Jech, Chapter 4, strictness before the stopping stage,
p. 40. **Statement:** Every stage strictly before the selected index
differs from its successor. **Proof:** A fixed earlier stage would bound
the least fixed stage from above and contradict ordinal irreflexivity.
**Formalization:** Records the exact first-stabilization property. -/
theorem cantorBendixsonStage_strict_before_index {T X F a : V}
    (hT : IsTopologyOn T X) (hT1 : IsT1Space T X)
    (hsecond : IsSecondCountable T X) (hF : IsClosed T X F)
    (ha : a ∈ˢ cantorBendixsonIndex T X F) :
    cantorBendixsonStage T X F a ≠ cantorBendixsonStage T X F (vsucc a) := by
  intro hfix
  have hoa := (cantorBendixsonIndex_countable hT hT1 hsecond hF).1.mem ha
  exact hoa.not_mem_self (cantorBendixsonIndex_least hT hT1 hsecond hF hoa hfix a ha)

/-- **Source:** Jech, Chapter 4, countable complement of the perfect
kernel, p. 41. **Statement:** The complement of the kernel within the
initial closed set is at most countable.
**Proof:** Apply the removed-point coding theorem at the selected index.
**Formalization:** Uses the actual constructed kernel. -/
theorem cantorBendixsonKernel_removed_countable {T X F : V}
    (hT : IsTopologyOn T X) (hT1 : IsT1Space T X)
    (hsecond : IsSecondCountable T X) (hF : IsClosed T X F) :
    AtMostCountable (diff F (cantorBendixsonKernel T X F)) :=
  cantorBendixson_removed_countable hT hT1 hsecond hF
    (cantorBendixsonIndex_countable hT hT1 hsecond hF).1

/-- **Source:** Jech, Chapter 4, arbitrary-closed-set form of the
Cantor–Bendixson theorem, pp. 40–41.
**Statement:** The actual kernel and its relative complement partition F;
the complement is at most countable and the kernel is empty or perfect.
**Proof:** Combine fixed-point closedness with the isolation-code injection.
**Formalization:** Includes the empty starting set and the empty-kernel case. -/
theorem cantorBendixson_decomposition {T X F : V} (hT : IsTopologyOn T X)
    (hT1 : IsT1Space T X) (hsecond : IsSecondCountable T X)
    (hF : IsClosed T X F) :
    F = binUnion (cantorBendixsonKernel T X F) (diff F (cantorBendixsonKernel T X F)) ∧
    inter (cantorBendixsonKernel T X F) (diff F (cantorBendixsonKernel T X F)) = empty ∧
    (cantorBendixsonKernel T X F = empty ∨ IsPerfectSet T X (cantorBendixsonKernel T X F)) ∧
    AtMostCountable (diff F (cantorBendixsonKernel T X F)) := by
  classical
  have hs := cantorBendixsonKernel_spec hT hT1 hsecond hF
  refine ⟨?_, ?_, ?_, cantorBendixsonKernel_removed_countable hT hT1 hsecond hF⟩
  · apply ext
    intro x
    constructor
    · intro hx
      by_cases hxP : x ∈ˢ cantorBendixsonKernel T X F
      · exact mem_binUnion.mpr (Or.inl hxP)
      · exact mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨hx, hxP⟩))
    · intro hx
      rcases mem_binUnion.mp hx with hx | hx
      · exact hs.2.1 x hx
      · exact (mem_diff.mp hx).1
  · apply ext
    intro x
    constructor
    · intro hx
      exact ((mem_diff.mp (mem_inter.mp hx).2).2 (mem_inter.mp hx).1).elim
    · intro hx
      exact (not_mem_empty x hx).elim
  · by_cases he : cantorBendixsonKernel T X F = empty
    · exact Or.inl he
    · exact Or.inr ((perfect_iff_derivedSet_eq hT).mpr ⟨he, hs.1, hs.2.2⟩)

/-- **Source:** Jech, Chapter 4, nonempty perfect part for an uncountable
closed set, Theorem 4.6, pp. 40–41.
**Statement:** An uncountable closed set has a nonempty perfect kernel.
**Proof:** An empty kernel would identify F with its at most countable
removed part. **Formalization:** Retains the source's nonempty definition
of perfectness rather than weakening it for the conclusion. -/
theorem cantorBendixsonKernel_perfect {T X F : V} (hT : IsTopologyOn T X)
    (hT1 : IsT1Space T X) (hsecond : IsSecondCountable T X)
    (hF : IsClosed T X F) (hunc : UncountableSet F) :
    IsPerfectSet T X (cantorBendixsonKernel T X F) := by
  have hs := cantorBendixsonKernel_spec hT hT1 hsecond hF
  apply (perfect_iff_derivedSet_eq hT).mpr
  refine ⟨?_, hs.1, hs.2.2⟩
  intro he
  have hc := cantorBendixsonKernel_removed_countable hT hT1 hsecond hF
  rw [he, relativeComplement_empty] at hc
  exact (uncountable_iff_not_atMostCountable.mp hunc) hc

/-- **Source:** Jech, Chapter 4, Theorem 4.6, Cantor–Bendixson,
pp. 40–41. **Statement:** Every uncountable closed subset of a
second-countable T1 space is the disjoint union of a nonempty perfect
set and an at most countable set.
**Proof:** Take the constructed kernel and its complement, using the
previous nonemptiness and decomposition theorems.
**Formalization:** This proves a general-space theorem that specializes
to the real line and preserves the source's exact nonempty conclusion. -/
theorem cantorBendixson_uncountable_decomposition {T X F : V}
    (hT : IsTopologyOn T X) (hT1 : IsT1Space T X)
    (hsecond : IsSecondCountable T X) (hF : IsClosed T X F)
    (hunc : UncountableSet F) :
    ∃ P S, IsPerfectSet T X P ∧ AtMostCountable S ∧
      F = binUnion P S ∧ inter P S = empty := by
  have hd := cantorBendixson_decomposition hT hT1 hsecond hF
  exact ⟨cantorBendixsonKernel T X F, diff F (cantorBendixsonKernel T X F),
    cantorBendixsonKernel_perfect hT hT1 hsecond hF hunc, hd.2.2.2, hd.1, hd.2.1⟩

/-- **Source:** Jech, Chapter 4, survival of perfect subsets in the
Cantor–Bendixson construction, pp. 40–41.
**Statement:** Every perfect subset of F is contained in every ordinal
derivative stage. **Proof:** Transfinite induction uses derived-set
monotonicity at successors and containment in each limit factor.
**Formalization:** This is a proved maximality property, independent of
any uncountability theorem for arbitrary perfect sets. -/
theorem perfect_subset_cantorBendixsonStage {T X F P a : V}
    (hT : IsTopologyOn T X) (hT1 : IsT1Space T X) (hF : IsClosed T X F)
    (hP : IsPerfectSet T X P) (hPF : P ⊆ˢ F) (ha : IsOrdinal a) :
    P ⊆ˢ cantorBendixsonStage T X F a := by
  apply transfinite_induction (fun a => P ⊆ˢ cantorBendixsonStage T X F a) _ _ _ a ha
  · rw [cantorBendixsonStage_zero]
    exact hPF
  · intro b hb ih
    rw [cantorBendixsonStage_succ hT hT1 hF hb]
    intro x hx
    exact derivedSet_mono ih x (mem_derivedSet.mpr (hP.2.2 x hx))
  · intro b hb hne ih
    rw [cantorBendixsonStage_limit T X F hb hne]
    intro x hx
    refine mem_familyInter.mpr ⟨hP.2.1.1 x hx, ?_⟩
    intro C hC
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hC
    exact ih c hc x hx

/-- **Source:** Jech, Chapter 4, maximality of the perfect kernel,
pp. 40–41. **Statement:** Every perfect subset of the original closed
set is contained in its constructed kernel.
**Proof:** Specialize perfect-subset survival to the selected fixed stage.
**Formalization:** Does not assert uniqueness of arbitrary decompositions
without the additional perfect-set uncountability facts used later. -/
theorem perfect_subset_cantorBendixsonKernel {T X F P : V}
    (hT : IsTopologyOn T X) (hT1 : IsT1Space T X)
    (hsecond : IsSecondCountable T X) (hF : IsClosed T X F)
    (hP : IsPerfectSet T X P) (hPF : P ⊆ˢ F) :
    P ⊆ˢ cantorBendixsonKernel T X F :=
  perfect_subset_cantorBendixsonStage hT hT1 hF hP hPF
    (cantorBendixsonIndex_countable hT hT1 hsecond hF).1

end Jech.Chapter04
