import Jech.Chapter07.UltrafilterSelections

/-!
# What nonprincipality means for large sets

## Finite sets cannot be large

An ultrafilter containing a singleton has already committed itself
to one point. Its members are exactly the carrier subsets containing
that point. More generally, a finite large set forces a large singleton:
write the finite set as a finite union of its singleton subsets and
apply finite-union primeness.

Consequently an ultrafilter is **nonprincipal** exactly when every
one of its members is infinite. Equivalently, it contains the entire
Fréchet filter. On a countable carrier, its members are therefore
countably infinite. These facts explain why finite errors can be
ignored in the later p-point and Ramsey arguments.

<details class="proof" markdown="1">
<summary>Proof of the nonprincipality characterizations</summary>

If $\{a\}$ belongs to the ultrafilter, intersect any large set with
it. Properness makes the intersection nonempty, so the large set
contains $a$. Upward closure gives the converse. A finite large set
is the union of a finite family of singletons; one of those singletons
must be large.

Thus a nonprincipal ultrafilter contains no finite set. When a carrier
subset has finite complement, the complementary decision cannot select
that finite complement, and must select the original subset. This gives
the Fréchet inclusion. Conversely, an ultrafilter extending the Fréchet
filter cannot concentrate on a point: it contains the complement of
that point. The countable-carrier assertion combines infinitude with
the fact that subsets of a countable set are at most countable.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, principal and nonprincipal ultrafilters, pp.75–76.
**Statement:** An ultrafilter containing a singleton is the point ultrafilter at that singleton.
**Proof:** A large set must meet the singleton, and every carrier superset of the singleton is large.
**Formalization:** The conclusion identifies the entire internal filter family. -/
theorem IsUltrafilterOn.eq_pointFilter_of_singleton {U S a : V}
    (hU : IsUltrafilterOn U S) (ha : sing a ∈ˢ U) :
    U = principalFilter S (sing a) := by
  apply ext
  intro A
  constructor
  · intro hA
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr
      (hU.member_ne_empty (hU.inter_mem hA ha))
    have hh := mem_inter.mp hx
    have haA : a ∈ˢ A := (mem_sing.mp hh.2) ▸ hh.1
    exact mem_principalFilter.mpr ⟨hU.mem_subset hA,
      fun y hy => (mem_sing.mp hy).symm ▸ haA⟩
  · intro hA
    have hh := mem_principalFilter.mp hA
    exact hU.upwards ha hh.1 hh.2

/-- **Source:** Jech, Chapter 7, finite sets in an ultrafilter, pp.75–76.
**Statement:** Every finite ultrafilter member contains a singleton that belongs to the ultrafilter.
**Proof:** Apply finite-union primeness to the actual family of its singleton subsets.
**Formalization:** The point is exhibited inside the original finite member. -/
theorem IsUltrafilterOn.singleton_of_finite_mem {U S A : V}
    (hU : IsUltrafilterOn U S) (hA : A ∈ˢ U) (hfin : FiniteSet A) :
    ∃ a, a ∈ˢ A ∧ sing a ∈ˢ U := by
  let H := image sing A
  have hH : H ⊆ˢ power S := by
    intro B hB
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hB
    exact mem_power.mpr (fun x hx => (mem_sing.mp hx).symm ▸ hU.mem_subset hA a ha)
  have he : sUnion H = A := by
    apply ext
    intro a
    constructor
    · intro h
      obtain ⟨B, hB, haB⟩ := mem_sUnion.mp h
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hB
      exact (mem_sing.mp haB).symm ▸ hb
    · intro ha
      exact mem_sUnion.mpr ⟨sing a, mem_image.mpr ⟨a, ha, rfl⟩, mem_sing.mpr rfl⟩
  obtain ⟨B, hB, hBU⟩ := hU.finite_union_mem (finiteSet_image hfin sing) hH (he.symm ▸ hA)
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hB
  exact ⟨a, ha, hBU⟩

/-- **Source:** Jech, Chapter 7, nonprincipal ultrafilters on infinite carriers, pp.75–76.
**Statement:** An ultrafilter is nonprincipal exactly when every member is infinite.
**Proof:** A finite member yields a large singleton; a principal ultrafilter contains its generating singleton.
**Formalization:** The characterization works on every carrier and does not assume AC. -/
theorem IsUltrafilterOn.nonprincipal_iff_infinite_members {U S : V}
    (hU : IsUltrafilterOn U S) :
    (¬ IsPrincipalFilterOn U S) ↔ ∀ A, A ∈ˢ U → InfiniteSet A := by
  constructor
  · intro hn A hA hf
    obtain ⟨a, ha, hs⟩ := hU.singleton_of_finite_mem hA hf
    exact hn (hU.principal_iff_point.mpr
      ⟨a, hU.mem_subset hA a ha, hU.eq_pointFilter_of_singleton hs⟩)
  · intro hi hp
    obtain ⟨a, ha, he⟩ := hU.principal_iff_point.mp hp
    have hs : sing a ∈ˢ U := he.symm ▸ mem_principalFilter.mpr
      ⟨fun x hx => (mem_sing.mp hx).symm ▸ ha, Subset.refl _⟩
    exact hi (sing a) hs (finiteSet_singleton a)

/-- **Source:** Jech, Chapter 7, Fréchet extensions and nonprincipal ultrafilters, pp.75–76.
**Statement:** Nonprincipality is equivalent to containing the Fréchet family.
**Proof:** A complementary decision cannot select a finite set; use the established converse obstruction at a point.
**Formalization:** The inclusion is between actual internal families, without an infinitude hypothesis on the carrier. -/
theorem IsUltrafilterOn.nonprincipal_iff_frechet {U S : V}
    (hU : IsUltrafilterOn U S) :
    (¬ IsPrincipalFilterOn U S) ↔ frechetFilter S ⊆ˢ U := by
  constructor
  · intro hn A hA
    have hh := mem_frechetFilter.mp hA
    rcases hU.decides hh.1 with ha | hc
    · exact ha
    · exact ((hU.nonprincipal_iff_infinite_members.mp hn) _ hc hh.2).elim
  · exact hU.nonprincipal_of_frechet

/-- **Source:** Jech, Chapter 7, ultrafilters on omega and Exercise 7.8, p.76,86.
**Statement:** A member of a nonprincipal ultrafilter on a countable carrier is countably infinite.
**Proof:** It is an infinite subset of an at most countable set.
**Formalization:** CountableSet denotes exact equinumerosity with the internal omega. -/
theorem IsUltrafilterOn.countable_member {U S A : V}
    (hU : IsUltrafilterOn U S) (hn : ¬ IsPrincipalFilterOn U S)
    (hS : AtMostCountable S) (hA : A ∈ˢ U) : CountableSet A :=
  countable_iff_atMostCountable_and_infinite.mpr
    ⟨atMostCountable_subset hS (hU.mem_subset hA),
      hU.nonprincipal_iff_infinite_members.mp hn A hA⟩

/-!
## Finite errors and almost inclusion

Removing finitely many points from a large set leaves it large in
a nonprincipal ultrafilter. Its complement is a cofinite requirement,
so intersecting with that requirement preserves largeness.

We say $A$ is **almost contained** in $B$, written $A\subseteq^*B$,
when $A\setminus B$ is finite. Almost inclusion is transitive: an
exception to containment in a third set either was already an exception
at the first step or becomes one at the second. It also respects finite
intersections on the right. These elementary facts will be used in
countable pseudointersection and transfinite Ramsey constructions.

<details class="proof" markdown="1">
<summary>Proof of finite-removal and almost-inclusion laws</summary>

For finite $K$, the carrier complement $S\setminus K$ has finite
complement and belongs to the Fréchet filter. Intersect it with the
given large set $A$ to obtain $A\setminus K$.

For transitivity, use
$A\setminus C\subseteq(A\setminus B)\cup(B\setminus C)$.
For a right-hand intersection, use
$A\setminus(B\cap C)=(A\setminus B)\cup(A\setminus C)$.
Finite unions and their subsets are finite. If $A$ is large and almost
contained in a carrier subset $B$, remove the finite exception from $A$
and apply upward closure to the resulting subset of $B$.

</details>
-/

/-- **Source:** Jech, Chapter 7, finite-error arguments for p-points and Ramsey ultrafilters, pp.76–77.
**Statement:** Removing an arbitrary finite set from a nonprincipal ultrafilter member preserves membership.
**Proof:** Intersect the member with the cofinite complement of the finite set.
**Formalization:** The removed finite set need not itself lie inside the carrier. -/
theorem IsUltrafilterOn.finite_removal_mem {U S A K : V}
    (hU : IsUltrafilterOn U S) (hn : ¬ IsPrincipalFilterOn U S)
    (hA : A ∈ˢ U) (hK : FiniteSet K) : diff A K ∈ˢ U := by
  classical
  have hc : diff S K ∈ˢ frechetFilter S := by
    refine mem_frechetFilter.mpr ⟨sep_subset, finiteSet_subset hK ?_⟩
    intro x hx
    obtain ⟨hxS, hh⟩ := mem_diff.mp hx
    exact Classical.byContradiction (fun hnK => hh (mem_diff.mpr ⟨hxS, hnK⟩))
  have hi := hU.inter_mem hA ((hU.nonprincipal_iff_frechet.mp hn) _ hc)
  have he : inter A (diff S K) = diff A K := by
    apply ext
    intro x
    constructor
    · intro h
      have hh := mem_inter.mp h
      exact mem_diff.mpr ⟨hh.1, (mem_diff.mp hh.2).2⟩
    · intro h
      have hh := mem_diff.mp h
      exact mem_inter.mpr ⟨hh.1, mem_diff.mpr ⟨hU.mem_subset hA x hh.1, hh.2⟩⟩
  exact he ▸ hi

/-- **Source:** Jech, Chapter 7, almost containment in Theorem 7.8 and Exercise 7.7, pp.77,86.
**Definition:** A is almost contained in B when its difference from B is finite.
**Rationale:** Finite errors are invisible to nonprincipal ultrafilters.
**Formalization:** Uses internal set difference and the existing internal finiteness predicate. -/
def AlmostSubset (A B : V) : Prop := FiniteSet (diff A B)

/-- **Source:** Jech, Chapter 7, almost-inclusion calculus for Theorem 7.8, p.77.
**Statement:** Ordinary containment implies almost containment.
**Proof:** The difference is empty.
**Formalization:** No carrier or countability assumption is needed. -/
theorem almostSubset_of_subset {A B : V} (h : A ⊆ˢ B) : AlmostSubset A B := by
  have he : diff A B = empty := eq_empty (fun x hx =>
    (mem_diff.mp hx).2 (h x (mem_diff.mp hx).1))
  change FiniteSet (diff A B)
  exact he.symm ▸ empty_finiteSet

/-- **Source:** Jech, Chapter 7, almost-inclusion calculus for Theorem 7.8, p.77.
**Statement:** Almost containment is transitive.
**Proof:** Every new exception belongs to one of the two old finite exception sets.
**Formalization:** This is a relation on arbitrary internal sets. -/
theorem AlmostSubset.trans {A B C : V} (hAB : AlmostSubset A B)
    (hBC : AlmostSubset B C) : AlmostSubset A C := by
  classical
  apply finiteSet_subset (finiteSet_binUnion hAB hBC)
  intro x hx
  have hh := mem_diff.mp hx
  by_cases hb : x ∈ˢ B
  · exact mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨hb, hh.2⟩))
  · exact mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hh.1, hb⟩))

/-- **Source:** Jech, Chapter 7, finite-intersection use of almost containment, p.77.
**Statement:** Almost containment in two sets implies almost containment in their intersection.
**Proof:** Bound the new exception set by the union of the two old exception sets.
**Formalization:** Binary intersection is the actual internal set operation. -/
theorem AlmostSubset.inter {A B C : V} (hAB : AlmostSubset A B)
    (hAC : AlmostSubset A C) : AlmostSubset A (inter B C) := by
  classical
  apply finiteSet_subset (finiteSet_binUnion hAB hAC)
  intro x hx
  have hh := mem_diff.mp hx
  by_cases hb : x ∈ˢ B
  · exact mem_binUnion.mpr (Or.inr (mem_diff.mpr
      ⟨hh.1, fun hc => hh.2 (mem_inter.mpr ⟨hb, hc⟩)⟩))
  · exact mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hh.1, hb⟩))

/-- **Source:** Jech, Chapter 7, finite-error filter extensions in Theorem 7.8, p.77.
**Statement:** A carrier subset almost containing a large set is large in a nonprincipal ultrafilter.
**Proof:** Remove the finite exception and apply upward closure.
**Formalization:** This turns almost containment into actual membership, not literal containment. -/
theorem IsUltrafilterOn.mem_of_almostSubset {U S A B : V}
    (hU : IsUltrafilterOn U S) (hn : ¬ IsPrincipalFilterOn U S)
    (hA : A ∈ˢ U) (hBS : B ⊆ˢ S) (hAB : AlmostSubset A B) : B ∈ˢ U := by
  classical
  apply hU.upwards (hU.finite_removal_mem hn hA hAB) hBS
  intro x hx
  have hh := mem_diff.mp hx
  exact Classical.byContradiction (fun hnB => hh.2 (mem_diff.mpr ⟨hh.1, hnB⟩))

end Jech.Chapter07
