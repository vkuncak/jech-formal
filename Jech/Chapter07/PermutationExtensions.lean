import Jech.Chapter07.CountableSplittings
import Jech.Chapter07.CountablePseudointersections
import Jech.Chapter07.RudinKeislerBasics

/-!
# Extending an injective large restriction

## Why an injection on a large set suffices

The definition of permutation equivalence requires a bijection of all of
$\omega$, whereas selectivity initially gives only an injection on one
large subset. The missing step is to shrink that subset, when necessary,
until both its domain complement and its image complement are infinite.
The two complements are then countably infinite, so a bijection between
them completes the partial map to a permutation.

Shrinking does not lose the information carried by the ultrafilter.
The retained set is still large, and two maps agreeing on a large set
have the same pushforward. This observation will supply the actual
permutation witnesses in both Rudin–Keisler exercises.

<details class="proof" markdown="1">
<summary>Leaving two countable complements and matching them</summary>

If the original large set is finite, its complement and the complement
of its finite image are already infinite. Otherwise split it into two
infinite pieces and retain the one selected by the ultrafilter. The
discarded piece witnesses infinitely many unused inputs. Its image also
has infinitely many points, by injectivity, and is disjoint from the
retained image. Thus it witnesses infinitely many unused outputs.

Choose one bijection between the two countably infinite complements.
Use the original function on the retained set and this bijection off it.
The images of these two parts are disjoint and cover $\omega$, proving
both injectivity and surjectivity. The formal construction is an actual
internal graph, with all four injectivity cases checked. This argument
requires no additional set-theoretic Axiom of Choice.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, permutation extension used in Exercises 7.11–7.12, p.87.
**Statement:** An injective large restriction can be shrunk to a large set with infinite domain and image complements.
**Proof:** In the infinite case retain one half of a countable split; the discarded half and its injective image witness both infinitudes.
**Formalization:** Both complements are actual subsets of internal omega, and the original filter membership is retained. -/
theorem IsUltrafilterOn.large_injection_with_infinite_complements {D f X : V}
    (hD : IsUltrafilterOn D omega) (hf : IsFunctionFrom f omega omega)
    (hX : X ∈ˢ D)
    (hi : ∀ x y, x ∈ˢ X → y ∈ˢ X → value f x = value f y → x = y) :
    ∃ Y, Y ∈ˢ D ∧ Y ⊆ˢ X ∧ InfiniteSet (diff omega Y) ∧
      InfiniteSet (diff omega (image (value f) Y)) := by
  classical
  by_cases hfin : FiniteSet X
  · exact ⟨X,hX,Subset.refl X,
      InfiniteSet.diff_finite omega_countable.infinite hfin,
      InfiniteSet.diff_finite omega_countable.infinite (finiteSet_image hfin (value f))⟩
  · have hc : CountableSet X := countable_iff_atMostCountable_and_infinite.mpr
      ⟨countable_subset_atMostCountable omega_countable (hD.mem_subset hX),hfin⟩
    obtain ⟨Y,hY,hYX,hZ⟩ := hD.split_countable_member hX hc
    have hZW : diff X Y ⊆ˢ omega := Subset.trans sep_subset (hD.mem_subset hX)
    have hZc : CountableSet (diff X Y) := countable_iff_atMostCountable_and_infinite.mpr
      ⟨countable_subset_atMostCountable omega_countable hZW,hZ⟩
    have hb : IsBijectionFrom (graph (diff X Y) (value f))
        (diff X Y) (image (value f) (diff X Y)) := by
      apply graph_isBijectionFrom
      · intro x hx
        exact mem_image.mpr ⟨x,hx,rfl⟩
      · intro x y hx hy he
        exact hi x y (mem_diff.mp hx).1 (mem_diff.mp hy).1 he
      · intro y hy
        obtain ⟨x,hx,he⟩ := mem_image.mp hy
        exact ⟨x,hx,he.symm⟩
    have hImage : CountableSet (image (value f) (diff X Y)) :=
      (show EquinumerousSets (diff X Y) (image (value f) (diff X Y)) from ⟨_,hb⟩).symm.trans hZc
    refine ⟨Y,hY,hYX,?_,?_⟩
    · intro hbad
      apply hZ
      apply finiteSet_subset hbad
      intro x hx
      exact mem_diff.mpr ⟨hZW x hx,(mem_diff.mp hx).2⟩
    · intro hbad
      apply hImage.infinite
      apply finiteSet_subset hbad
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      refine mem_diff.mpr ⟨function_value_mem hf (hZW x hx),?_⟩
      intro hy
      obtain ⟨y,hy,he⟩ := mem_image.mp hy
      have hexy := hi x y (mem_diff.mp hx).1 (hYX y hy) he
      exact (mem_diff.mp hx).2 (hexy.symm ▸ hy)

/-- **Source:** Jech, Chapter 7, completing a partial permutation, p.87.
**Statement:** An injective restriction with infinite domain and image complements extends to a permutation of omega.
**Proof:** Match the two countably infinite complements and combine the two maps on disjoint pieces.
**Formalization:** Exhibits a bijective internal graph agreeing with the given function at every point of the specified subset. -/
theorem extend_injection_to_natural_permutation {f Y : V}
    (hf : IsFunctionFrom f omega omega) (hY : Y ⊆ˢ omega)
    (hi : ∀ x y, x ∈ˢ Y → y ∈ˢ Y → value f x = value f y → x = y)
    (hdom : InfiniteSet (diff omega Y))
    (hran : InfiniteSet (diff omega (image (value f) Y))) :
    ∃ g, IsBijectionFrom g omega omega ∧ ∀ x, x ∈ˢ Y → value g x = value f x := by
  classical
  let R := image (value f) Y
  have hdc : CountableSet (diff omega Y) := countable_iff_atMostCountable_and_infinite.mpr
    ⟨countable_subset_atMostCountable omega_countable sep_subset,hdom⟩
  have hrc : CountableSet (diff omega R) := countable_iff_atMostCountable_and_infinite.mpr
    ⟨countable_subset_atMostCountable omega_countable sep_subset,hran⟩
  obtain ⟨b,hb⟩ := hdc.trans hrc.symm
  let H := fun x => if x ∈ˢ Y then value f x else value b x
  have hHyes : ∀ x, x ∈ˢ Y → H x = value f x := fun x hx => ite_eq_left hx
  have hHno : ∀ x, ¬ x ∈ˢ Y → H x = value b x := fun x hx => ite_eq_right hx
  have hmap : ∀ x, x ∈ˢ omega → H x ∈ˢ omega := by
    intro x hx
    by_cases hy : x ∈ˢ Y
    · rw [hHyes x hy]
      exact function_value_mem hf hx
    · rw [hHno x hy]
      exact (mem_diff.mp (function_value_mem hb.1 (mem_diff.mpr ⟨hx,hy⟩))).1
  have hbij : IsBijectionFrom (graph omega H) omega omega := by
    apply graph_isBijectionFrom hmap
    · intro x y hx hy he
      by_cases hxY : x ∈ˢ Y <;> by_cases hyY : y ∈ˢ Y
      · exact hi x y hxY hyY ((hHyes x hxY).symm.trans (he.trans (hHyes y hyY)))
      · have hnot := (mem_diff.mp (function_value_mem hb.1 (mem_diff.mpr ⟨hy,hyY⟩))).2
        have he' : value f x = value b y := (hHyes x hxY).symm.trans (he.trans (hHno y hyY))
        exact (hnot (he' ▸ mem_image.mpr ⟨x,hxY,rfl⟩)).elim
      · have hnot := (mem_diff.mp (function_value_mem hb.1 (mem_diff.mpr ⟨hx,hxY⟩))).2
        have he' : value b x = value f y := (hHno x hxY).symm.trans (he.trans (hHyes y hyY))
        exact (hnot (he'.symm ▸ mem_image.mpr ⟨y,hyY,rfl⟩)).elim
      · exact bijection_value_injective hb (mem_diff.mpr ⟨hx,hxY⟩) (mem_diff.mpr ⟨hy,hyY⟩)
          ((hHno x hxY).symm.trans (he.trans (hHno y hyY)))
    · intro z hz
      by_cases hzR : z ∈ˢ R
      · obtain ⟨x,hx,he⟩ := mem_image.mp hzR
        exact ⟨x,hY x hx,(hHyes x hx).trans he.symm⟩
      · have hz' : z ∈ˢ ran b := hb.2.2.symm ▸ mem_diff.mpr ⟨hz,hzR⟩
        obtain ⟨x,hx⟩ := mem_ran.mp hz'
        have hx' : x ∈ˢ diff omega Y := hb.1.2.1 ▸ mem_dom.mpr ⟨z,hx⟩
        exact ⟨x,(mem_diff.mp hx').1,(hHno x (mem_diff.mp hx').2).trans (value_eq_of_pair hb.1.1 hx)⟩
  refine ⟨graph omega H,hbij,?_⟩
  intro x hx
  exact (value_eq_of_pair hbij.1.1 (kpair_mem_graph.mpr ⟨hY x hx,rfl⟩)).trans (hHyes x hx)

/-- **Source:** Jech, Chapter 7, permutation witnesses for Exercises 7.11–7.12, p.87.
**Statement:** If a natural function is injective on an ultrafilter member, some permutation has exactly the same pushforward.
**Proof:** Retain a large restriction with infinite complements, extend it to a permutation, and use agreement on a large set.
**Formalization:** Applies to principal and nonprincipal ultrafilters and adds no Choice hypothesis. -/
theorem IsUltrafilterOn.permutation_of_injective_large_set {D f X : V}
    (hD : IsUltrafilterOn D omega) (hf : IsFunctionFrom f omega omega)
    (hX : X ∈ˢ D)
    (hi : ∀ x y, x ∈ˢ X → y ∈ˢ X → value f x = value f y → x = y) :
    ∃ g, IsBijectionFrom g omega omega ∧
      pushforwardFilter g D omega = pushforwardFilter f D omega := by
  obtain ⟨Y,hY,hYX,hdom,hran⟩ := hD.large_injection_with_infinite_complements hf hX hi
  obtain ⟨g,hg,he⟩ := extend_injection_to_natural_permutation hf (hD.mem_subset hY)
    (fun x y hx hy => hi x y (hYX x hx) (hYX y hy)) hdom hran
  exact ⟨g,hg,pushforwardFilter_eq_of_agree hD.toIsFilterOn hg.1 hf hY he⟩

end Jech.Chapter07
