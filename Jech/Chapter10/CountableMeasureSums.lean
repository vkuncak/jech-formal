import Jech.Chapter10.TotalMeasures
import Jech.Chapter04.OrdinalNonnegativeSeriesBridge
import Jech.Chapter04.SeriesReindexing

/-!
# Countable sums of total measures

A sequence of measures on the whole power set of the same carrier
can be summed at every subset, including when the sum is infinite.
For countable additivity, the doubly indexed array records the value
of each component measure on each member of the disjoint sequence.
Either order of summation gives the total of the same array: swap
the two coordinates of an enumeration of the internal omega square.
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

private theorem doubleSeries_as_flattened (u : V → V → V)
    (hu : ∀ i, i ∈ˢ (omega : V) → ∀ j, j ∈ˢ (omega : V) → u i j ∈ˢ (ennrealSet : V))
    {p : V} (hp : IsBijectionFrom p omega (prod omega omega)) :
    ennSum (graph omega (fun i => ennSum (graph omega (u i)))) =
      ennSum (graph omega (fun i => u (pairFirst (value p i)) (pairSecond (value p i)))) := by
  let a : V := graph (prod omega omega) (fun p => u (pairFirst p) (pairSecond p))
  have ha : IsFunctionFrom a (prod omega omega) ennrealSet := by
    apply graph_isFunctionFrom
    intro z hz
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_prod.mp hz
    rw [pairFirst_kpair, pairSecond_kpair]
    exact hu i hi j hj
  have hrows : ennSum (graph omega (fun i => ennSum (graph omega (u i)))) =
      ennSum (graph omega (fun i => ennSum (ennRow a i))) := by
    apply ennSum_congr (graph_isFunctionFrom (fun i hi => ennSum_mem (graph_isFunctionFrom (hu i hi))))
      (graph_isFunctionFrom (fun _ hi => ennSum_mem (ennRow_function ha hi)))
    intro i hi
    rw [value_graph_on _ _ hi, value_graph_on _ _ hi]
    apply ennSum_congr (graph_isFunctionFrom (hu i hi)) (ennRow_function ha hi)
    intro j hj
    rw [ennRow, value_graph_on _ _ hj, value_graph_on _ _ hj,
      show value a (kpair i j) = u (pairFirst (kpair i j)) (pairSecond (kpair i j)) from
        value_graph_on _ _ (kpair_mem_prod.mpr ⟨hi, hj⟩), pairFirst_kpair, pairSecond_kpair]
  rw [hrows, ennSum_double ha hp]
  apply ennSum_congr (ennFlatten_function ha hp.1) (graph_isFunctionFrom ?_) ?_
  · intro i hi
    obtain ⟨x, hx, y, hy, he⟩ := mem_prod.mp (function_value_mem hp.1 hi)
    rw [he, pairFirst_kpair, pairSecond_kpair]
    exact hu x hx y hy
  · intro i hi
    rw [ennFlatten, value_graph_on _ _ hi, value_graph_on _ _ hi]
    exact value_graph_on _ _ (function_value_mem hp.1 hi)

/-- **Source:** Jech, Chapter 10, combining translated local measures in the Lebesgue extension, p. 131.
**Statement:** An internal nonnegative double series has the same value in either order of summation.
**Proof:** Use a bijection from omega onto its square for the first order and exchange the two coordinates of that bijection for the second order.
**Formalization:** Both orders are actual nested graph sums, including infinite totals. -/
theorem ennDoubleSeries_swap (u : V → V → V)
    (hu : ∀ i, i ∈ˢ (omega : V) → ∀ j, j ∈ˢ (omega : V) → u i j ∈ˢ (ennrealSet : V)) :
    ennSum (graph omega (fun i => ennSum (graph omega (u i)))) =
      ennSum (graph omega (fun j => ennSum (graph omega (fun i => u i j)))) := by
  obtain ⟨p, hp⟩ := (omega_square_equinumerous (V := V)).symm
  let w := prod (omega : V) omega
  let swap := fun z : V => kpair (pairSecond z) (pairFirst z)
  have hswap (z : V) (hz : z ∈ˢ w) : swap z ∈ˢ w := by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hz
    unfold swap
    rw [pairFirst_kpair, pairSecond_kpair]
    exact kpair_mem_prod.mpr ⟨hy, hx⟩
  have hinvolution (z : V) (hz : z ∈ˢ w) : swap (swap z) = z := by
    obtain ⟨x, _, y, _, rfl⟩ := mem_prod.mp hz
    simp only [swap, pairFirst_kpair, pairSecond_kpair]
  let q := graph omega (fun i => swap (value p i))
  have hq : IsBijectionFrom q omega w := by
    apply graph_isBijectionFrom (A := (omega : V)) (B := w) (F := fun i => swap (value p i))
      (fun i hi => hswap _ (function_value_mem hp.1 hi)) ?_ ?_
    · intro i j hi hj he
      apply bijection_value_injective hp hi hj
      have h := congrArg swap he
      rwa [hinvolution _ (function_value_mem hp.1 hi), hinvolution _ (function_value_mem hp.1 hj)] at h
    · intro z hz
      obtain ⟨i, hi, he⟩ := surjection_value_surjective ⟨hp.1, hp.2.2⟩ (hswap z hz)
      exact ⟨i, hi, (congrArg swap he).trans (hinvolution z hz)⟩
  rw [doubleSeries_as_flattened u hu hp, doubleSeries_as_flattened (fun j i => u i j)
    (fun j hj i hi => hu i hi j hj) hq]
  have hgood (i : V) (hi : i ∈ˢ (omega : V)) : u (pairFirst (value p i)) (pairSecond (value p i)) ∈ˢ (ennrealSet : V) := by
    obtain ⟨x, hx, y, hy, he⟩ := mem_prod.mp (function_value_mem hp.1 hi)
    rw [he, pairFirst_kpair, pairSecond_kpair]
    exact hu x hx y hy
  have hgood' (i : V) (hi : i ∈ˢ (omega : V)) : u (pairSecond (value q i)) (pairFirst (value q i)) ∈ˢ (ennrealSet : V) := by
    obtain ⟨x, hx, y, hy, he⟩ := mem_prod.mp (function_value_mem hq.1 hi)
    rw [he, pairFirst_kpair, pairSecond_kpair]
    exact hu y hy x hx
  apply ennSum_congr (graph_isFunctionFrom hgood) (graph_isFunctionFrom hgood')
  intro i hi
  rw [value_graph_on _ _ hi, value_graph_on _ _ hi,
    show value q i = swap (value p i) from value_graph_on _ _ hi]
  simp only [swap, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 10, combining translated local measures in the Lebesgue extension, p. 131.
**Definition:** The countable sum graph evaluates the series of the component measure values at each carrier subset.
**Rationale:** This combines the measures of disjoint pieces that need not have a common finite total.
**Formalization:** The component sequence and the sum graph are actual internal functions. -/
noncomputable def countableTotalMeasureSum (S F : V) : V :=
  graph (power S) (fun A => ennOrdinalSum (graph omega (fun i => value (value F i) A)))

/-- **Source:** Jech, Chapter 10, combining translated local measures in the Lebesgue extension, p. 131.
**Statement:** At a carrier subset, the countable sum graph evaluates to the series of the component values.
**Proof:** Evaluate the graph on its domain and compare the two presentations of the extended nonnegative series.
**Formalization:** The defining series can have infinite value. -/
theorem countableTotalMeasureSum_value {S F A : V} (hA : A ⊆ˢ S) :
    value (countableTotalMeasureSum S F) A = ennSum (graph omega (fun i => value (value F i) A)) := by
  rw [countableTotalMeasureSum, value_graph_on _ _ (mem_power.mpr hA), ennOrdinalSum_eq]

/-- **Source:** Jech, Chapter 10, combining translated local measures in the Lebesgue extension, p. 131.
**Statement:** A countable sum of total measures on the same set is a total countably additive measure.
**Proof:** Every component vanishes on the empty set. For a disjoint sequence apply component additivity and exchange the two orders of summation.
**Formalization:** The domain is the entire power set, and no finiteness assumption on the sum is required. -/
theorem countableTotalMeasureSum_isMeasure {S F : V}
    (hF : ∀ i, i ∈ˢ (omega : V) → IsMeasureOn (value F i) (power S) S) :
    IsMeasureOn (countableTotalMeasureSum S F) (power S) S := by
  have hvalues (A : V) (hA : A ⊆ˢ S) :
      IsFunctionFrom (graph omega (fun i => value (value F i) A)) omega ennrealSet :=
    graph_isFunctionFrom (fun i hi => function_value_mem (hF i hi).function (mem_power.mpr hA))
  have hf : IsFunctionFrom (countableTotalMeasureSum S F) (power S) ennrealSet := by
    apply graph_isFunctionFrom
    intro A hA
    rw [ennOrdinalSum_eq]
    exact ennSum_mem (hvalues A (mem_power.mp hA))
  refine ⟨power_isSigmaAlgebra S, hf, ?_, ?_⟩
  · rw [countableTotalMeasureSum_value (empty_subset S)]
    apply (ennSum_eq_zero_iff (hvalues empty (empty_subset S))).mpr
    intro i hi
    rw [value_graph_on _ _ hi, (hF i hi).empty_eq]
  · intro G hG hd
    let u := fun i j => value (value F i) (value G j)
    have hu (i : V) (hi : i ∈ˢ (omega : V)) (j : V) (hj : j ∈ˢ (omega : V)) : u i j ∈ˢ (ennrealSet : V) :=
      function_value_mem (hF i hi).function (function_value_mem hG hj)
    rw [countableTotalMeasureSum_value (setSequenceUnion_subset hG)]
    calc
      _ = ennSum (graph omega (fun i => ennSum (graph omega (u i)))) := by
        apply ennSum_congr (hvalues _ (setSequenceUnion_subset hG))
          (graph_isFunctionFrom (fun i hi => ennSum_mem (graph_isFunctionFrom (hu i hi))))
        intro i hi
        rw [value_graph_on _ _ hi, value_graph_on _ _ hi]
        exact (hF i hi).countable_add G hG hd
      _ = ennSum (graph omega (fun j => ennSum (graph omega (fun i => u i j)))) := ennDoubleSeries_swap u hu
      _ = _ := by
        apply ennSum_congr (graph_isFunctionFrom (fun j hj => ennSum_mem (graph_isFunctionFrom
          (fun i hi => hu i hi j hj))))
          (graph_isFunctionFrom (fun _ hj => function_value_mem hf (function_value_mem hG hj)))
        intro j hj
        rw [value_graph_on _ _ hj, value_graph_on _ _ hj,
          countableTotalMeasureSum_value (mem_power.mp (function_value_mem hG hj))]

end Jech.Chapter10
