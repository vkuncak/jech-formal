import Jech.Chapter10.NormalMeasures
import Jech.Chapter10.CompleteUltrafilterUnions
import Jech.Chapter09.PartitionRelations

/-!
# Combining homogeneous tails with a normal measure

## The two selection mechanisms in Theorem 10.22

The proof that measurable cardinals are Ramsey uses two
properties of a normal measure in different places.
Completeness chooses a large fibre when the color set has
size below $\kappa$. Normality combines $\kappa$ many
previously chosen large sets by diagonal intersection.

Suppose that to each $\alpha<\kappa$ we have assigned a large
set $X_\alpha$ on whose $n$-element configurations the color
of adjoining $\alpha$ is a fixed value $c_\alpha$. A diagonal
intersection ensures that whenever
$\alpha<\beta_1<\cdots<\beta_n$ are selected points, all the
$\beta_j$ lie in $X_\alpha$. If we also restrict to a large
set where $c_\alpha$ is constant, the resulting set is
homogeneous for $(n+1)$-element configurations.

The gluing argument itself is separate from the way we obtain
the large constant-color set. For Theorem 10.22 it comes from
the small size of the color set. For Exercise 10.6 it will
come instead from regressiveness and normality. Keeping these
two steps distinct explains why the exercise can allow
$\kappa$ many possible values.

<details class="proof" markdown="1">
<summary>Proof of the fibre and diagonal gluing lemmas</summary>

For a function on a large set, form its actual family of
fibres indexed by the color carrier. Their union is exactly
the large domain. The fibre family is smaller than $\kappa$,
so the complete-ultrafilter small-union theorem supplies a
large fibre.

For gluing, intersect the actual diagonal intersection of
the selected large sets with the proposed constant-color
fibre. A successor-sized finite subset has a least point
$\alpha$, and deleting that point leaves exactly $n$
members. Each remaining point lies above $\alpha$, so
diagonal membership places it in $X_\alpha$. Apply the
local color equality to this remaining configuration and
then reinsert its least point. Its color is the fixed color
of $\alpha$, independent of the configuration.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07 Jech.Chapter08 Jech.Chapter09

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, the small-color fibre selections in Theorem 10.22, p.136.
**Statement:** A function on a large set into a color carrier smaller than kappa has a large constant fibre in a kappa-complete ultrafilter.
**Proof:** Its actual family of fibres is small and has union equal to the large domain, so one fibre is large.
**Formalization:** The color carrier may be any internal set; no ordinal enumeration or additional Choice is required. -/
theorem completeUltrafilter_small_fibre {U S k B I f : V} (hk : IsCardinal k)
    (hU : IsUltrafilterOn U S) (hc : IsKappaCompleteFilterOn U S k)
    (hB : B ∈ˢ U) (hf : IsFunctionFrom f B I) (hI : CardinalLT I k) :
    ∃ i, i ∈ˢ I ∧ stationaryFiber f B i ∈ˢ U := by
  let H := image (fun i => stationaryFiber f B i) I
  have hH : H ⊆ˢ power S := by
    intro A hA
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    exact mem_power.mpr (Subset.trans sep_subset (hU.mem_subset hB))
  have he : sUnion H = B := by
    apply Subset.antisymm
    · intro a ha
      obtain ⟨A, hA, ha⟩ := mem_sUnion.mp ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp hA
      exact (mem_stationaryFiber.mp ha).1
    · intro a ha
      exact mem_sUnion.mpr ⟨stationaryFiber f B (value f a),
        mem_image.mpr ⟨value f a, function_value_mem hf ha, rfl⟩,
        mem_stationaryFiber.mpr ⟨ha, rfl⟩⟩
  have hlarge : sUnion H ∈ˢ U := by
    rw [he]
    exact hB
  obtain ⟨A, hA, hAU⟩ := completeUltrafilter_small_union_member hk hU hc hH
    (cardinalSmall_image hk hI _) hlarge
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
  exact ⟨i, hi, hAU⟩

/-- **Source:** Jech, Chapter 10, least-point decomposition in Theorem 10.22, p.136.
**Statement:** Every successor-sized finite subset of an ordinal has a least point, whose deletion leaves exactly the predecessor size and only larger points.
**Proof:** The ordinal well-order supplies the least point and the established finite-removal theorem gives the size.
**Formalization:** All finite configurations are internal sets and the deleted remainder is the actual relative difference. -/
theorem ordinal_successor_subset_minimum {k A n X : V} (hk : IsOrdinal k)
    (hA : A ⊆ˢ k) (hn : n ∈ˢ (omega : V)) (hX : X ∈ˢ subsetsOfSize A (vsucc n)) :
    ∃ a, a ∈ˢ X ∧ HasSize (diff X (sing a)) n ∧
      ∀ x, x ∈ˢ diff X (sing a) → a ∈ˢ x := by
  obtain ⟨hXA, f, hf⟩ := mem_subsetsOfSize.mp hX
  have hne : ∃ a, a ∈ˢ X :=
    ⟨value f n, function_value_mem hf.1 (self_mem_vsucc n)⟩
  obtain ⟨a, ha, hmin⟩ := hk.wellOrder.least X (Subset.trans hXA hA) hne
  refine ⟨a, ha, hasSize_diff_singleton hn ⟨f, hf⟩ ha, ?_⟩
  intro x hx
  have hd := mem_diff.mp hx
  rcases hmin x hd.1 with he | h
  · exact (hd.2 (mem_sing.mpr he)).elim
  · exact h

/-- **Source:** Jech, Chapter 10, reassembling a configuration in Theorem 10.22, p.136.
**Statement:** Deleting and then adjoining a member recovers the original set.
**Proof:** Check the two inclusions, separating the deleted point from the remaining members.
**Formalization:** Uses the actual difference and unordered union operations. -/
theorem deleted_point_adjoin_eq {X a : V} (ha : a ∈ˢ X) :
    binUnion (diff X (sing a)) (sing a) = X := by
  apply ext
  intro x
  constructor
  · intro hx
    rcases mem_binUnion.mp hx with h | h
    · exact (mem_diff.mp h).1
    · exact (mem_sing.mp h).symm ▸ ha
  · intro hx
    by_cases he : x = a
    · exact mem_binUnion.mpr (Or.inr (mem_sing.mpr he))
    · exact mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hx, fun h => he (mem_sing.mp h)⟩))

/-- **Source:** Jech, Chapter 10, the diagonal-intersection step in Theorem 10.22 and Exercise 10.6, pp.136–137.
**Statement:** A large constant fibre of local extension colors, together with a carrier-indexed family of large homogeneous tails, gives a large homogeneous set at the next arity.
**Proof:** Intersect the actual diagonal set with that fibre, remove the least point of each finite configuration, and apply its selected local color equality.
**Formalization:** Constructs the final homogeneous set explicitly; the later induction supplies the family and constant fibre from the original coloring. -/
theorem normalMeasure_diagonal_homogeneous {U k n f X C i : V} (hk : IsOrdinal k)
    (hU : IsNormalMeasure U k) (hn : n ∈ˢ (omega : V))
    (hX : IsFunctionFrom X k U) (hC : stationaryFiber C k i ∈ˢ U)
    (hlocal : ∀ a, a ∈ˢ k → ∀ Y, Y ∈ˢ subsetsOfSize (value X a) n →
      value f (binUnion Y (sing a)) = value C a) :
    ∃ H, H ∈ˢ U ∧ IsHomogeneousOn f H (vsucc n) := by
  let H := inter (diagonalInter k X) (stationaryFiber C k i)
  have hH : H ∈ˢ U := hU.inter_mem (hU.normal.diagonal_mem hX) hC
  have hHk := hU.mem_subset hH
  refine ⟨H, hH, IsMonochromaticOn.homogeneous (i := i) ?_⟩
  intro Y hY
  obtain ⟨a, haY, hsize, hmin⟩ := ordinal_successor_subset_minimum hk hHk hn hY
  have haH := (mem_subsetsOfSize.mp hY).1 a haY
  have hrest : diff Y (sing a) ⊆ˢ value X a := by
    intro b hb
    have hbH := (mem_subsetsOfSize.mp hY).1 b (mem_diff.mp hb).1
    exact (mem_diagonalInter.mp (mem_inter.mp hbH).1).2 a (hmin b hb)
  have hv := hlocal a (hHk a haH) _ (mem_subsetsOfSize.mpr ⟨hrest, hsize⟩)
  rw [deleted_point_adjoin_eq haY] at hv
  exact hv.trans (mem_stationaryFiber.mp (mem_inter.mp haH).2).2

end Jech.Chapter10

