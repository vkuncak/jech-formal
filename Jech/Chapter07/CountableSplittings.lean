import Jech.Chapter07.FreeUltrafilters

/-!
# Leaving room to extend a partial permutation

## Splitting an infinite countable large set

To turn a function that is injective on a large set into a permutation
of $\omega$, it helps to leave infinitely many unused points on both
sides. Every infinite countable set can be split into two infinite
countable pieces. An ultrafilter containing the original set must
contain one of those pieces, so we can retain a large piece while
discarding infinitely many points.

The discarded points will also have infinitely many distinct images
when the original function is injective. Thus both the unused domain
and the unused codomain remain countably infinite and can be matched
by a bijection.

<details class="proof" markdown="1">
<summary>A concrete split and the ultrafilter decision</summary>

Use the proved bijection between $\omega\times\omega$ and the given
countable carrier. The image of row zero is one countably infinite
piece. Its complement contains the image of row one, so it is infinite;
being a subset of a countable set, it is countably infinite too.

If the first piece is large, retain it. Otherwise its complement in the
ultrafilter's carrier is large; intersect that complement with the
original large set to obtain the other piece. In either case, the
discarded part of the original set is infinite. All bijections and
row images are internal set-coded objects, and no additional Choice
hypothesis is required.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, permutation-extension step for Exercises 7.11–7.12, p.87.
**Statement:** An infinite countable set splits into a countable subset and a countable relative complement, both infinite.
**Proof:** Transport row zero of the natural square; row one witnesses infinitude of its complement.
**Formalization:** CountableSet means exact equinumerosity with internal omega, so both infinitude assertions are part of the conclusion. -/
theorem countable_infinite_split {X : V} (hX : CountableSet X) :
    ∃ Y, Y ⊆ˢ X ∧ CountableSet Y ∧ CountableSet (diff X Y) := by
  obtain ⟨b,hb⟩ := (omega_square_countable (V := V)).trans hX.symm
  let row := fun i => image (fun n => value b (kpair i n)) (omega : V)
  have hrow : ∀ i, i ∈ˢ (omega : V) → CountableSet (row i) := by
    intro i hi
    have hiMap : IsBijectionFrom (graph omega (fun n => value b (kpair i n))) omega (row i) := by
      apply graph_isBijectionFrom
      · intro n hn
        exact mem_image.mpr ⟨n,hn,rfl⟩
      · intro n m hn hm he
        exact (kpair_inj (bijection_value_injective hb
          (kpair_mem_prod.mpr ⟨hi,hn⟩) (kpair_mem_prod.mpr ⟨hi,hm⟩) he)).2
      · intro y hy
        obtain ⟨n,hn,he⟩ := mem_image.mp hy
        exact ⟨n,hn,he.symm⟩
    exact (show EquinumerousSets omega (row i) from ⟨_,hiMap⟩).symm
  have hrowX : ∀ i, i ∈ˢ (omega : V) → row i ⊆ˢ X := by
    intro i hi y hy
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
    exact function_value_mem hb.1 (kpair_mem_prod.mpr ⟨hi,hn⟩)
  have h01 : row (vnat 1) ⊆ˢ diff X (row (vnat 0)) := by
    intro x hx
    refine mem_diff.mpr ⟨hrowX _ (vnat_mem_omega 1) x hx,?_⟩
    intro hz
    obtain ⟨n,hn,hen⟩ := mem_image.mp hx
    obtain ⟨m,hm,hem⟩ := mem_image.mp hz
    have hp := bijection_value_injective hb
      (kpair_mem_prod.mpr ⟨vnat_mem_omega 1,hn⟩)
      (kpair_mem_prod.mpr ⟨vnat_mem_omega 0,hm⟩) (hen.symm.trans hem)
    have hbad : (1 : Nat) = 0 := finiteOrdinal_eq_iff.mp (kpair_inj hp).1
    omega
  refine ⟨row (vnat 0),hrowX _ (vnat_mem_omega 0),hrow _ (vnat_mem_omega 0),?_⟩
  apply countable_iff_atMostCountable_and_infinite.mpr
  exact ⟨countable_subset_atMostCountable hX sep_subset,
    fun hf => (hrow _ (vnat_mem_omega 1)).infinite (finiteSet_subset hf h01)⟩

/-- **Source:** Jech, Chapter 7, retaining a large part while leaving infinitely many unused points, p.87.
**Statement:** A countably infinite ultrafilter member has a smaller member whose relative complement in it is infinite.
**Proof:** Split it into two infinite pieces and retain the side selected by the ultrafilter.
**Formalization:** The original member and its retained subset remain actual sets in the same filter family. -/
theorem IsUltrafilterOn.split_countable_member {D S X : V} (hD : IsUltrafilterOn D S)
    (hX : X ∈ˢ D) (hc : CountableSet X) :
    ∃ Y, Y ∈ˢ D ∧ Y ⊆ˢ X ∧ InfiniteSet (diff X Y) := by
  classical
  obtain ⟨Y,hYX,hYc,hXc⟩ := countable_infinite_split hc
  by_cases hY : Y ∈ˢ D
  · exact ⟨Y,hY,hYX,hXc.infinite⟩
  · have hYS : Y ⊆ˢ S := Subset.trans hYX (hD.mem_subset hX)
    have hcomp := (hD.not_mem_iff_complement hYS).mp hY
    have hdiff : diff X Y ∈ˢ D := by
      apply hD.upwards (hD.inter_mem hX hcomp) (Subset.trans sep_subset (hD.mem_subset hX))
      intro x hx
      exact mem_diff.mpr ⟨(mem_inter.mp hx).1,(mem_diff.mp (mem_inter.mp hx).2).2⟩
    refine ⟨diff X Y,hdiff,sep_subset,?_⟩
    rw [relativeComplement_involution hYX]
    exact hYc.infinite

end Jech.Chapter07
