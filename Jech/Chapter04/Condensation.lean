import Jech.Chapter04.RealPerfectSets
import Jech.Chapter04.ContinuumCardinals

/-!
# Condensation points and the intrinsic perfect kernel

## A stronger way for a set to accumulate

A limit point only requires another point of the set in every
neighborhood. A **condensation point** requires uncountably many points
in every neighborhood. Write $A^*$ for the condensation-point set of
$A$. The point itself need not belong to $A$; the definition examines
the size of the intersections of $A$ with its open neighborhoods.

Using open neighborhoods is equivalent to using all neighborhoods,
because every neighborhood contains an open one around its point.
On the real line it is enough to use open intervals, since intervals
form a basis. These observations explain why the definition is
independent of a preferred neighborhood description.

Two elementary facts organize the later arguments. Enlarging $A$ can
only add condensation points. And condensation points lie in the
closure of $A$, so they belong to $A$ whenever $A$ is closed. The same
idea gives a more useful observation: if a closed set $P$ contains all
but at most countably many points of $A$, then every condensation
point of $A$ lies in $P$. Outside $P$, its open complement would be a
neighborhood meeting $A$ only in that countable remainder.

<details class="proof" markdown="1">
<summary>Proof of the basic condensation properties</summary>

An uncountable set cannot be contained in an at most countable set:
restricting a natural-number injection would make the smaller set at
most countable too. This proves monotonicity of condensation directly.
Every uncountable neighborhood intersection is nonempty, which gives
the ordinary closure criterion. If a neighborhood avoids a closed
candidate $P$, then its intersection with $A$ lies in $A\setminus P$.
An at most countable remainder therefore rules out condensation at any
point outside $P$.

The condensation set is itself closed. If a point fails its defining
condition, it has an open neighborhood whose intersection with $A$ is
at most countable. That same neighborhood witnesses failure at each
of its points, so the complement of $A^*$ is open.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, condensation points in Exercises 4.10–4.13,
p.45. **Statement:** A superset of an uncountable set is uncountable.
**Proof:** Otherwise its subset would be at most countable.
**Formalization:** Uses injections into omega, with no well-orderability premise. -/
theorem uncountable_of_subset {A B : V} (hA : UncountableSet A) (hAB : A ⊆ˢ B) :
    UncountableSet B :=
  uncountable_iff_not_atMostCountable.mpr
    (fun hB => (uncountable_iff_not_atMostCountable.mp hA) (atMostCountable_subset hB hAB))

/-- **Source:** Jech, Chapter 4, Exercises 4.10–4.13, p.45.
**Definition:** A condensation point has an uncountable intersection with
the set in every open neighborhood. **Rationale:** Strengthens ordinary
accumulation by a local cardinality requirement.
**Formalization:** The point is in the ambient carrier; intersections are internal sets. -/
def IsCondensationPoint (T X A x : V) : Prop :=
  x ∈ˢ X ∧ ∀ U, U ∈ˢ T → x ∈ˢ U → UncountableSet (inter A U)

/-- **Source:** Jech, Chapter 4, the operation A-star, Exercises 4.10–4.13,
p.45. **Definition:** The condensation set consists of ambient condensation
points. **Rationale:** Bounded Separation makes the derived object an actual
set. **Formalization:** No collection over arbitrary classes is used. -/
noncomputable def condensationSet (T X A : V) : V :=
  sep X (IsCondensationPoint T X A)

/-- **Source:** Jech, Chapter 4, condensation-set membership, p.45.
**Statement:** Membership is exactly the condensation-point predicate.
**Proof:** Its predicate already includes ambient membership.
**Formalization:** Removes the redundant Separation bound. -/
theorem mem_condensationSet {T X A x : V} :
    x ∈ˢ condensationSet T X A ↔ IsCondensationPoint T X A x := by
  constructor
  · exact fun h => (mem_sep.mp h).2
  · exact fun h => mem_sep.mpr ⟨h.1, h⟩

/-- **Source:** Jech, Chapter 4, monotonicity used in Exercise 4.11, p.45.
**Statement:** Inclusion of original sets implies inclusion of their
condensation sets. **Proof:** Every neighborhood intersection for the smaller
set is an uncountable subset of the larger intersection.
**Formalization:** Does not require either original set to be closed. -/
theorem condensationSet_mono {T X A B : V} (hAB : A ⊆ˢ B) :
    condensationSet T X A ⊆ˢ condensationSet T X B := by
  intro x hx
  obtain ⟨hxX, hc⟩ := mem_condensationSet.mp hx
  apply mem_condensationSet.mpr
  refine ⟨hxX, fun U hU hxU => uncountable_of_subset (hc U hU hxU) ?_⟩
  intro y hy
  exact mem_inter.mpr ⟨hAB y (mem_inter.mp hy).1, (mem_inter.mp hy).2⟩

/-- **Source:** Jech, Chapter 4, condensation and closure, p.45.
**Statement:** Every condensation point belongs to the closure.
**Proof:** An uncountable neighborhood intersection cannot be empty.
**Formalization:** Converts the cardinal condition to the proved neighborhood
criterion for the actual closure set. -/
theorem condensationSet_subset_closure {T X A : V} (hT : IsTopologyOn T X) :
    condensationSet T X A ⊆ˢ topologicalClosure T X A := by
  intro x hx
  obtain ⟨hxX, hc⟩ := mem_condensationSet.mp hx
  apply (mem_topologicalClosure hT).mpr
  refine ⟨hxX, ?_⟩
  intro U hU hxU
  have hne : inter A U ≠ empty := by
    intro he
    have h := (hc U hU hxU).1
    rw [he] at h
    exact h empty_finiteSet
  obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hne
  exact ⟨y, (mem_inter.mp hy).2, (mem_inter.mp hy).1⟩

/-- **Source:** Jech, Chapter 4, condensation points of closed sets, p.45.
**Statement:** A closed set contains every one of its condensation points.
**Proof:** Its closure is itself.
**Formalization:** A direct specialization of the generic closure inclusion. -/
theorem condensationSet_subset_of_closed {T X A : V} (hT : IsTopologyOn T X)
    (hA : IsClosed T X A) : condensationSet T X A ⊆ˢ A := by
  have h := condensationSet_subset_closure (A := A) hT
  rw [closure_eq_of_closed hT hA] at h
  exact h

/-- **Source:** Jech, Chapter 4, condensation-set topology, Exercises 4.10–4.13,
p.45. **Statement:** The condensation set is closed.
**Proof:** A neighborhood with at most countable intersection witnesses
noncondensation at all its points, so the complement is open.
**Formalization:** Uses local openness and the exact finite-or-countable alternative. -/
theorem condensationSet_closed {T X A : V} (hT : IsTopologyOn T X) :
    IsClosed T X (condensationSet T X A) := by
  classical
  refine ⟨sep_subset, hT.open_of_local ?_⟩
  intro x hx
  obtain ⟨hxX, hxn⟩ := mem_diff.mp hx
  have hn : ¬ ∀ U, U ∈ˢ T → x ∈ˢ U → UncountableSet (inter A U) :=
    fun h => hxn (mem_condensationSet.mpr ⟨hxX, h⟩)
  obtain ⟨U, hU⟩ := Classical.not_forall.mp hn
  have ho : U ∈ˢ T := Classical.byContradiction (fun h => hU (fun hUT _ => (h hUT).elim))
  have hxU : x ∈ˢ U := Classical.byContradiction (fun h => hU (fun _ hxU => (h hxU).elim))
  have hcount : AtMostCountable (inter A U) := by
    apply Classical.byContradiction
    intro h
    exact hU (fun _ _ => uncountable_iff_not_atMostCountable.mpr h)
  refine ⟨U, ho, hxU, ?_⟩
  intro y hy
  refine mem_diff.mpr ⟨hT.open_subset ho y hy, ?_⟩
  intro hcond
  exact (uncountable_iff_not_atMostCountable.mp ((mem_condensationSet.mp hcond).2 U ho hy)) hcount

/-- **Source:** Jech, Chapter 4, the countable remainder argument in
Exercises 4.12–4.13, p.45. **Statement:** If P is closed and A outside P
is at most countable, then every condensation point of A lies in P.
**Proof:** The complement of P would be a neighborhood meeting A only in
that remainder. **Formalization:** Does not require P to be perfect or A closed. -/
theorem condensationSet_subset_closed_remainder {T X A P : V}
    (hP : IsClosed T X P) (hc : AtMostCountable (diff A P)) :
    condensationSet T X A ⊆ˢ P := by
  classical
  intro x hx
  obtain ⟨hxX, hcond⟩ := mem_condensationSet.mp hx
  apply Classical.byContradiction
  intro hxP
  have hunc := hcond (diff X P) hP.2 (mem_diff.mpr ⟨hxX, hxP⟩)
  apply (uncountable_iff_not_atMostCountable.mp hunc)
  apply atMostCountable_subset hc
  intro y hy
  exact mem_diff.mpr ⟨(mem_inter.mp hy).1, (mem_diff.mp (mem_inter.mp hy).2).2⟩

/-- **Source:** Jech, Chapter 4, neighborhood description of condensation,
p.45. **Statement:** It suffices to test the members of any basis containing
the point. **Proof:** Refine each open neighborhood to a basis neighborhood
and use uncountability under inclusion.
**Formalization:** The basis is the actual internal family of open subsets. -/
theorem isCondensationPoint_iff_basis {T X B A x : V} (hB : IsBasisOn B T X) :
    IsCondensationPoint T X A x ↔
      x ∈ˢ X ∧ ∀ U, U ∈ˢ B → x ∈ˢ U → UncountableSet (inter A U) := by
  constructor
  · intro h
    exact ⟨h.1, fun U hU hxU => h.2 U (hB.1 _ hU) hxU⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    intro U hU hxU
    obtain ⟨W, hW, hxW, hWU⟩ := hB.2.2 U hU x hxU
    apply uncountable_of_subset (h W hW hxW)
    intro y hy
    exact mem_inter.mpr ⟨(mem_inter.mp hy).1, hWU y (mem_inter.mp hy).2⟩

/-- **Source:** Jech, Chapter 4, countable remainder arguments, p.45.
**Statement:** Deleting an at most countable set from an uncountable set
leaves an uncountable set. **Proof:** Otherwise the original set would lie
in a union of two at most countable sets.
**Formalization:** A finite union argument introduces no countable Choice. -/
theorem uncountable_diff_of_atMostCountable {A S : V}
    (hA : UncountableSet A) (hS : AtMostCountable S) :
    UncountableSet (diff A S) := by
  classical
  apply uncountable_iff_not_atMostCountable.mpr
  intro hc
  apply (uncountable_iff_not_atMostCountable.mp hA)
  apply atMostCountable_subset (atMostCountable_binUnion hc hS)
  intro x hx
  by_cases hs : x ∈ˢ S
  · exact mem_binUnion.mpr (Or.inr hs)
  · exact mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hx, hs⟩))

/-- **Source:** Jech, Chapter 4, the countable error in Exercises 4.12–4.13,
p.45. **Statement:** Deleting an at most countable set does not change
condensation points. **Proof:** Each uncountable neighborhood intersection
remains uncountable after the deletion; use monotonicity in the other direction.
**Formalization:** No closedness or separability assumption is required. -/
theorem condensationSet_diff_countable {T X A S : V} (hS : AtMostCountable S) :
    condensationSet T X (diff A S) = condensationSet T X A := by
  apply Subset.antisymm
  · exact condensationSet_mono (relativeComplement_subset A S)
  · intro x hx
    obtain ⟨hxX, hc⟩ := mem_condensationSet.mp hx
    apply mem_condensationSet.mpr
    refine ⟨hxX, ?_⟩
    intro U hU hxU
    apply uncountable_of_subset (uncountable_diff_of_atMostCountable (hc U hU hxU) hS)
    intro y hy
    obtain ⟨hyAU, hyS⟩ := mem_diff.mp hy
    exact mem_inter.mpr ⟨mem_diff.mpr ⟨(mem_inter.mp hyAU).1, hyS⟩,
      (mem_inter.mp hyAU).2⟩

/-- **Source:** Jech, Chapter 4, condensation and countability, p.45.
**Statement:** An at most countable set has no condensation points.
**Proof:** The whole carrier is an open neighborhood whose intersection
with the set is at most countable.
**Formalization:** Also covers finite and empty sets. -/
theorem condensationSet_eq_empty_of_countable {T X A : V}
    (hT : IsTopologyOn T X) (hA : AtMostCountable A) :
    condensationSet T X A = empty := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxX, hc⟩ := mem_condensationSet.mp hx
    exact ((uncountable_iff_not_atMostCountable.mp (hc X hT.whole_mem hxX))
      (atMostCountable_subset hA (fun _ hy => (mem_inter.mp hy).1))).elim
  · intro hx
    exact (not_mem_empty x hx).elim

end Jech.Chapter04
