import Jech.Chapter07.SelectiveUltrafilters
import Jech.Chapter07.CountablePseudointersections

/-!
# Thinning an infinite set for one function

## The successor-stage alternative

Before meeting every function in a transfinite construction, consider a
single function $f:\omega\to\omega$ and an infinite $X\subseteq\omega$.
There is an infinite $Y\subseteq X$ on which $f$ is constant or injective.
In the partition language of Theorem 7.8, either an infinite subset lies
in one part, or an infinite subset meets every part in at most one point.

<details class="proof" markdown="1">
<summary>One large fibre, or least representatives of small fibres</summary>

If a fibre of the restriction to $X$ is infinite, take that fibre. Otherwise
every fibre is finite. For every value attained on $X$, take the least
natural point of $X$ having that value, and let $Y$ be their image.
Equal function values identify the same least representative, so $f$ is
injective on $Y$.

The representative set must be infinite. If it were finite, it would
represent only finitely many values. Their finite fibres would cover $X$,
making $X$ finite. This contradiction finishes the alternative. The
representatives are canonical least points, so the result needs no
additional Choice principle.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, successor-stage thinning in Theorem 7.8, p.77.
**Statement:** On every infinite subset of omega, a value assignment has an infinite subset on which it is constant or injective.
**Proof:** Take an infinite fibre if one exists; otherwise take the least representative of each finite fibre and prove there are infinitely many representatives.
**Formalization:** The assignment is the value map of the internal input graph; the stronger proof does not need hypotheses about values outside the chosen subset.
**Axiom note:** All representatives are least naturals, so no additional Choice hypothesis is needed. -/
theorem infinite_constant_or_injective_subset {f X : V} (hX : X ⊆ˢ (omega : V))
    (hInf : InfiniteSet X) :
    ∃ Y, Y ⊆ˢ X ∧ InfiniteSet Y ∧ ConstantOrInjectiveOn f Y := by
  classical
  let fibre := fun y => sep X (fun x => value f x = y)
  by_cases hlarge : ∃ y, InfiniteSet (fibre y)
  · obtain ⟨y,hy⟩ := hlarge
    exact ⟨fibre y,sep_subset,hy,Or.inl ⟨y,fun x hx => (mem_sep.mp hx).2⟩⟩
  have hfinite : ∀ y, FiniteSet (fibre y) := by
    intro y
    apply Classical.byContradiction
    intro hn
    exact hlarge ⟨y,hn⟩
  let Z := image (value f) X
  let first := fun y => ordinalLeast (omega : V) (fun x => x ∈ˢ X ∧ value f x = y)
  have hfirst : ∀ y, y ∈ˢ Z → first y ∈ˢ X ∧ value f (first y) = y := by
    intro y hy
    obtain ⟨x,hx,he⟩ := mem_image.mp hy
    have hs := ordinalLeast_spec ordinal_omega (fun z => z ∈ˢ X ∧ value f z = y)
      ⟨x,hX x hx,hx,he.symm⟩
    exact hs.2.1
  let Y := image first Z
  have hYX : Y ⊆ˢ X := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (hfirst y hy).1
  have hYinf : InfiniteSet Y := by
    intro hYfin
    let R := image (value f) Y
    have hRfin : FiniteSet R := finiteSet_image hYfin (value f)
    have hcover : X ⊆ˢ sUnion (image fibre R) := by
      intro x hx
      have hz : value f x ∈ˢ Z := mem_image.mpr ⟨x,hx,rfl⟩
      have hy : first (value f x) ∈ˢ Y := mem_image.mpr ⟨value f x,hz,rfl⟩
      have hr : value f x ∈ˢ R := mem_image.mpr
        ⟨first (value f x),hy,(hfirst _ hz).2.symm⟩
      exact mem_sUnion.mpr ⟨fibre (value f x),mem_image.mpr ⟨value f x,hr,rfl⟩,
        mem_sep.mpr ⟨hx,rfl⟩⟩
    have hUfin : FiniteSet (sUnion (image fibre R)) := by
      apply finiteSet_sUnion (finiteSet_image hRfin fibre)
      intro A hA
      obtain ⟨y,_hy,rfl⟩ := mem_image.mp hA
      exact hfinite y
    exact hInf (finiteSet_subset hUfin hcover)
  refine ⟨Y,hYX,hYinf,Or.inr ?_⟩
  intro x y hx hy he
  obtain ⟨a,ha,hxa⟩ := mem_image.mp hx
  obtain ⟨b,hb,hyb⟩ := mem_image.mp hy
  have hab : a = b := by
    rw [hxa,hyb,(hfirst a ha).2,(hfirst b hb).2] at he
    exact he
  exact hxa.trans ((congrArg first hab).trans hyb.symm)

end Jech.Chapter07
