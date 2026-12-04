import Jech.Chapter04.DyadicOrdinalRadiiBridge
import Jech.Chapter04.MeasureOperations
import Jech.Chapter11.OpenCoverApproximation

/-!
# Exercise 11.8

**Statement.** There is a Lebesgue null set of reals whose complement is
meager.

<details class="proof" markdown="1">
<summary>Solution: approximate the dense rational set from outside</summary>

The countable set of rational reals is null. Take an open superset of it
at each positive dyadic measure bound. Each such set is dense because it
contains the rational reals. Their intersection is null because the bounds
tend to zero, and its complement is the union of closed nowhere dense
complements of the chosen open sets.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

private theorem denseOpen_complement_nowhereDense {T X O : V} (hT : IsTopologyOn T X)
    (hO : O ∈ˢ T) (hd : IsTopologicallyDense T X O) : IsNowhereDense T X (diff X O) := by
  have hC := hT.closed_complement hO
  refine ⟨hC.1, ?_⟩
  rw [closure_eq_of_closed hT hC]
  let U := topologicalInterior T (diff X O)
  apply Classical.byContradiction
  intro hUne
  obtain ⟨x, hxU, hxO⟩ := hd.2 U (hT.interior_open _) hUne
  exact (mem_diff.mp (topologicalInterior_subset T (diff X O) x hxU)).2 hxO

/-- **Source:** Jech, Chapter 11, Exercise 11.8, p.153.
**Statement:** The real line has a null G-delta subset whose complement is meager.
**Proof:** For each dyadic radius, choose a small open set covering the null rational reals. Its complement is nowhere dense because that open set is dense. Intersect the open sets and use the arbitrarily small radii to show nullness.
**Formalization:** The bounds, open covering function, intersection, and complementary union are all internal. -/
theorem exercise_11_8 (hCC : CountableChoice V) :
    ∃ A, IsGDelta realTopology (realSet : V) A ∧ value lebesgueOuterMeasure A = realZero ∧
      IsFirstCategory realTopology realSet (diff realSet A) := by
  let Q := (rationalRealImage : V)
  have hQ := orderDense_topologicallyDense real_dense real_noEndpoints (rationalRealImage_dense (V := V))
  have houter := lebesgueOuter_isOuterMeasure (V := V) hCC
  have hQ0 := houter.countable_null hQ.1 (Or.inr rationalRealImage_countable)
    (fun x hx => lebesgueOuter_singleton hCC (hQ.1 x hx))
  let spec := fun n O => Q ⊆ˢ O ∧ value lebesgueOuterMeasure O ⊆ˢ dyadicOrdinalRadius n
  obtain ⟨F, hF, hs⟩ := hCC.select (realTopology : V) spec (by
    intro n hn
    have hlt : CutLT (value lebesgueOuterMeasure Q) (dyadicOrdinalRadius n) :=
      hQ0.symm ▸ dyadicOrdinalRadius_pos hn
    obtain ⟨O, hO, hQO, hmass⟩ := lebesgue_outer_openUpper hCC hQ.1 (dyadicOrdinalRadius_mem hn) hlt
    exact ⟨O, hO, hQO, hmass⟩)
  let A := familyInter (realSet : V) (ran F)
  have hA := familyInter_subset (realSet : V) (ran F)
  refine ⟨A, ⟨F, hF, rfl⟩, ?_, ?_⟩
  · have hbound : ∀ n, n ∈ˢ (omega : V) → value (lebesgueOuterMeasure : V) A ⊆ˢ dyadicOrdinalRadius n := by
      intro n hn
      have hO := real_topology.open_subset (function_value_mem hF hn)
      exact Subset.trans (houter.monotone _ _ hA hO (fun x hx => (mem_familyInter.mp hx).2 _
        (value_mem_ran hF.1 (hF.2.1.symm ▸ hn)))) (hs n hn).2
    have hfin := enn_finite_of_subset_real (houter.value_mem hA)
      (dyadicOrdinalRadius_mem (empty_mem_omega (V := V))) (hbound empty empty_mem_omega)
    have h0 := enn_nonnegative (houter.value_mem hA)
    apply Classical.byContradiction
    intro hne
    obtain ⟨n, hn, hsmall⟩ := dyadicOrdinalRadius_small hfin ⟨h0, fun he => hne he.symm⟩
    exact hsmall.2 (Subset.antisymm hsmall.1 (hbound n hn))
  · let G := graph (omega : V) (fun n => diff realSet (value F n))
    have hG : IsFunctionFrom G omega (power (realSet : V)) :=
      graph_isFunctionFrom (fun _ _ => mem_power.mpr sep_subset)
    refine ⟨G, hG, ?_, ?_⟩
    · intro n hn
      rw [show value G n = diff realSet (value F n) from value_graph_on _ _ hn]
      have hFn := function_value_mem hF hn
      apply denseOpen_complement_nowhereDense real_topology hFn
      refine ⟨real_topology.open_subset hFn, ?_⟩
      intro U hU hUne
      obtain ⟨x, hxU, hxQ⟩ := hQ.2 U hU hUne
      exact ⟨x, hxU, (hs n hn).1 x hxQ⟩
    · apply ext
      intro x
      rw [mem_diff, mem_familyInter, ran_graph_eq_image]
      constructor
      · rintro ⟨hxR, hxA⟩
        have hex : ∃ n, n ∈ˢ (omega : V) ∧ ¬ x ∈ˢ value F n := by
          apply Classical.byContradiction
          intro hnone
          apply hxA
          refine ⟨hxR, ?_⟩
          intro U hU
          obtain ⟨n, hp⟩ := mem_ran.mp hU
          have hn := hF.2.1 ▸ mem_dom.mpr ⟨U, hp⟩
          rw [← value_eq_of_pair hF.1 hp]
          exact Classical.byContradiction (fun h => hnone ⟨n, hn, h⟩)
        obtain ⟨n, hn, hxN⟩ := hex
        exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨n, hn, rfl⟩, mem_diff.mpr ⟨hxR, hxN⟩⟩
      · intro hx
        obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hU
        obtain ⟨hxR, hxN⟩ := mem_diff.mp hxU
        exact ⟨hxR, fun h => hxN (h.2 _ (value_mem_ran hF.1 (hF.2.1.symm ▸ hn)))⟩

end Jech.Chapter11
