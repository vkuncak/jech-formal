import Jech.Chapter07.FreeUltrafilters
import Jech.Chapter04.CompactCovers
import Jech.Chapter03.Projections

/-!
# Infinite pseudointersections of countable families

## The limit-stage construction

The CH construction of a Ramsey ultrafilter proceeds through the first
uncountable ordinal. Before any stage, only countably many requirements
have been imposed. Literal intersections can already be empty, so the
construction preserves them up to finite error instead.

Suppose $\mathcal H$ is an at most countable family of subsets of $\omega$
and every finite subfamily has infinite intersection. Then there is an
infinite $X\subseteq\omega$ with $X\setminus A$ finite for every
$A\in\mathcal H$. Such an $X$ is an infinite **pseudointersection**.

<details class="proof" markdown="1">
<summary>A canonical diagonal construction</summary>

Enumerate a nonempty family as $H_0,H_1,\ldots$, allowing repetitions.
For each natural index $n$, take the least point of
$H_0\cap\cdots\cap H_n$ that is larger than $n$. This point exists because
the finite intersection is infinite and the discarded initial segment is
finite. Let $X$ be the range of these chosen points.

The range is infinite: a finite subset of $\omega$ has a finite bound,
while the point chosen at that bound lies beyond it. For a fixed $H_i$,
every chosen point at an index at least $i$ belongs to $H_i$. Thus the
exceptional points belong to the image of the finite initial segment $i$.
This proves almost containment. If the original family is empty, use
$\omega$ itself.

No simultaneous arbitrary choices occur. The enumeration comes from one
given countability witness, and the diagonal points are least natural
witnesses. Consequently the result needs no additional Choice assumption.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, finite errors at limit stages of Theorem 7.8, p.77.
**Statement:** Removing a finite subset from an infinite set leaves an infinite set.
**Proof:** Otherwise the original set would be contained in a union of two finite sets.
**Formalization:** The removed set need not be a subset of the original carrier. -/
theorem InfiniteSet.diff_finite {A B : V} (hA : InfiniteSet A) (hB : FiniteSet B) :
    InfiniteSet (diff A B) := by
  classical
  intro hdiff
  apply hA
  apply finiteSet_subset (finiteSet_binUnion hdiff hB)
  intro x hx
  by_cases hb : x ∈ˢ B
  · exact mem_binUnion.mpr (Or.inr hb)
  · exact mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hx,hb⟩))

/-- **Source:** Jech, Chapter 7, finite-error preservation in Theorem 7.8, p.77.
**Statement:** A set almost containing an infinite set is infinite.
**Proof:** If the larger-in-mod-finite set were finite, adjoining the finite exceptional set would cover the original infinite set.
**Formalization:** Almost containment is the existing actual finite-difference predicate. -/
theorem AlmostSubset.infinite {A B : V} (hAB : AlmostSubset A B) (hA : InfiniteSet A) :
    InfiniteSet B := by
  classical
  intro hB
  apply hA
  apply finiteSet_subset (finiteSet_binUnion hAB hB)
  intro x hx
  by_cases hb : x ∈ˢ B
  · exact mem_binUnion.mpr (Or.inr hb)
  · exact mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hx,hb⟩))

/-- **Source:** Jech, Chapter 7, countable limit-stage hypothesis in Theorem 7.8, p.77.
**Definition:** Every finite subfamily has infinite relative intersection in omega.
**Rationale:** This is the strength needed to choose points beyond every finite bound.
**Formalization:** The empty subfamily has intersection omega and is included. -/
def HasStrongFiniteIntersectionProperty (H : V) : Prop :=
  H ⊆ˢ power omega ∧ ∀ K, FiniteSet K → K ⊆ˢ H → InfiniteSet (familyInter omega K)

private theorem infinite_inhabited {A : V} (hA : InfiniteSet A) : ∃ x, x ∈ˢ A := by
  apply Classical.byContradiction
  intro hn
  have he : A = empty := eq_empty (fun x hx => hn ⟨x,hx⟩)
  exact hA (he.symm ▸ empty_finiteSet)

/-- **Source:** Jech, Chapter 7, countable pseudointersection used in Theorem 7.8, p.77.
**Statement:** Every at most countable family with infinite finite intersections has an infinite pseudointersection in omega.
**Proof:** Enumerate the nonempty family, take the least point beyond n satisfying its first n-plus-one requirements, and bound each exceptional set by a finite initial image.
**Formalization:** The resulting set is an actual Replacement image of canonical natural selections.
**Axiom note:** No additional Choice hypothesis is needed. -/
theorem countable_infinite_pseudointersection {H : V}
    (hH : HasStrongFiniteIntersectionProperty H) (hc : AtMostCountable H) :
    ∃ X, X ⊆ˢ (omega : V) ∧ InfiniteSet X ∧ ∀ A, A ∈ˢ H → AlmostSubset X A := by
  classical
  by_cases he : H = empty
  · exact ⟨omega,Subset.refl _,omega_countable.infinite,
      fun A hA => (not_mem_empty A (he ▸ hA)).elim⟩
  have hne : ∃ A, A ∈ˢ H := by
    apply Classical.byContradiction
    intro hn
    exact he (eq_empty (fun A hA => hn ⟨A,hA⟩))
  obtain ⟨f,hf⟩ := projectsOnto_of_cardinalLE hc.cardinalLE hne
  let C := fun n => familyInter (omega : V) (image (value f) (vsucc n))
  have hCinf : ∀ n, n ∈ˢ (omega : V) → InfiniteSet (C n) := by
    intro n hn
    apply hH.2 _ (finiteSet_image (natural_finiteSet (vsucc_mem_omega hn)) (value f))
    intro A hA
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hA
    exact function_value_mem hf.1 ((ordinal_omega.subset_of_mem (vsucc_mem_omega hn)) i hi)
  let P := fun n x => x ∈ˢ C n ∧ ¬ x ∈ˢ vsucc n
  let pick := fun n => ordinalLeast (omega : V) (P n)
  have hpick : ∀ n, n ∈ˢ (omega : V) → pick n ∈ˢ omega ∧ P n (pick n) := by
    intro n hn
    have hi := InfiniteSet.diff_finite (hCinf n hn) (natural_finiteSet (vsucc_mem_omega hn))
    obtain ⟨x,hx⟩ := infinite_inhabited hi
    have hh := mem_diff.mp hx
    have hs := ordinalLeast_spec ordinal_omega (P n)
      ⟨x,(mem_familyInter.mp hh.1).1,hh.1,hh.2⟩
    exact ⟨hs.1,hs.2.1⟩
  let X := image pick (omega : V)
  have hXω : X ⊆ˢ (omega : V) := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    exact (hpick n hn).1
  have hXinf : InfiniteSet X := by
    intro hfin
    obtain ⟨n,hn,hbound⟩ := finite_naturals_bounded hfin hXω
    have hx : pick n ∈ˢ n := hbound _ (mem_image.mpr ⟨n,hn,rfl⟩)
    exact (hpick n hn).2.2 (mem_vsucc.mpr (Or.inl hx))
  refine ⟨X,hXω,hXinf,?_⟩
  intro A hA
  obtain ⟨i,hi,heq⟩ := surjection_value_surjective hf hA
  apply finiteSet_subset (finiteSet_image (natural_finiteSet hi) pick)
  intro x hx
  have hh := mem_diff.mp hx
  obtain ⟨n,hn,heqn⟩ := mem_image.mp hh.1
  have hin : n ∈ˢ i := by
    have hnot : ¬ i ∈ˢ vsucc n := by
      intro hle
      have hpi : pick n ∈ˢ value f i := (mem_familyInter.mp (hpick n hn).2.1).2 _
        (mem_image.mpr ⟨i,hle,rfl⟩)
      exact hh.2 (heqn.symm ▸ (heq ▸ hpi))
    rcases (ordinal_omega.mem hi).trichotomy (ordinal_omega.mem hn) with h | h | h
    · exact (hnot (mem_vsucc.mpr (Or.inl h))).elim
    · exact (hnot (mem_vsucc.mpr (Or.inr h))).elim
    · exact h
  exact mem_image.mpr ⟨n,hin,heqn⟩

end Jech.Chapter07
