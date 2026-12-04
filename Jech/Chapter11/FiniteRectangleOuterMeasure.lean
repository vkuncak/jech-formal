import Jech.Chapter11.FinitePolishProducts
import Jech.Chapter11.PlaneOuterMeasure
import Jech.Chapter04.RealOrdinalMultiplicationBridge

/-!
# Rectangle outer measure in finite dimension

A code is a graph on an internal finite ordinal assigning a half-open
interval to each coordinate. The rectangle has the same iterated Cartesian
carrier as the corresponding finite product of real lines. Its volume is
an internal natural iteration of multiplication of the coordinate lengths,
starting with the unit volume of the empty product. In positive dimension
a constant degenerate code supplies zero-cost padding for countable covers.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 11, Euclidean rectangles in (11.15), p. 147.
**Definition:** The finite Cartesian carrier for a family of factor sets.
**Rationale:** It uses the same association and singleton unit as the finite Polish product.
**Formalization:** The supplied factor assignment forms an internal graph on omega and its finite product is evaluated at the given ordinal. -/
noncomputable def finiteCartesian (A : V → V) (n : V) : V :=
  pairSecond (finitePolishProduct (graph omega (fun i => kpair empty (A i))) n)

/-- **Source:** Jech, Chapter 11, finite Euclidean products, p. 147.
**Statement:** The zero-coordinate Cartesian carrier is the fixed singleton.
**Proof:** Evaluate the empty finite product.
**Formalization:** The unit is the same set for every factor assignment. -/
theorem finiteCartesian_zero (A : V → V) :
    finiteCartesian A empty = sing (baireExtend empty empty) :=
  (finitePolishProduct_zero _).1

/-- **Source:** Jech, Chapter 11, Cartesian rectangles in (11.15), p. 147.
**Statement:** The successor Cartesian carrier appends one factor by ordinary Cartesian product.
**Proof:** Decode the finite product successor and the factor graph at its current index.
**Formalization:** The recursion index is an internal natural ordinal. -/
theorem finiteCartesian_succ (A : V → V) {n : V} (hn : n ∈ˢ (omega : V)) :
    finiteCartesian A (vsucc n) = prod (finiteCartesian A n) (A n) := by
  rw [finiteCartesian, finitePolishProduct_succ _ hn, pairSecond_kpair, value_graph_on _ _ hn, pairSecond_kpair]
  rfl

/-- **Source:** Jech, Chapter 11, inclusions of Cartesian rectangles, p. 147.
**Statement:** Coordinatewise inclusion gives inclusion between finite Cartesian carriers.
**Proof:** Induct on the length and use monotonicity of binary Cartesian product.
**Formalization:** Only the factors at members of the finite ordinal matter. -/
theorem finiteCartesian_subset {A B : V → V} {n : V} (hn : n ∈ˢ (omega : V))
    (hAB : ∀ i, i ∈ˢ n → A i ⊆ˢ B i) : finiteCartesian A n ⊆ˢ finiteCartesian B n := by
  apply natural_induction (fun n => (∀ i, i ∈ˢ n → A i ⊆ˢ B i) → finiteCartesian A n ⊆ˢ finiteCartesian B n)
    ?_ ?_ hn hAB
  · intro _
    rw [finiteCartesian_zero, finiteCartesian_zero]
    exact Subset.refl _
  · intro n hn ih hAB
    rw [finiteCartesian_succ _ hn, finiteCartesian_succ _ hn]
    exact product_subset (ih (fun i hi => hAB i (mem_vsucc.mpr (Or.inl hi)))) (hAB n (self_mem_vsucc n))

/-- **Source:** Jech, Chapter 11, finite Euclidean products, p. 147.
**Statement:** Equal factor sets at all retained coordinates give equal finite Cartesian carriers.
**Proof:** Apply coordinatewise inclusion in both directions.
**Formalization:** Equality of the full assignments outside the finite ordinal is unnecessary. -/
theorem finiteCartesian_congr {A B : V → V} {n : V} (hn : n ∈ˢ (omega : V))
    (hAB : ∀ i, i ∈ˢ n → A i = B i) : finiteCartesian A n = finiteCartesian B n :=
  Subset.antisymm (finiteCartesian_subset hn (fun i hi => hAB i hi ▸ Subset.refl _))
    (finiteCartesian_subset hn (fun i hi => (hAB i hi).symm ▸ Subset.refl _))

/-- **Source:** Jech, Chapter 11, finite-dimensional rectangle codes, p. 147.
**Definition:** Each rectangle code is a function from the dimension ordinal into the half-open interval codes.
**Rationale:** Its domain records all coordinate intervals exactly once.
**Formalization:** The code carrier is the actual internal function set. -/
noncomputable def finiteRectangleCodes (n : V) : V := functionSet n lebesgueIntervalCodes

/-- **Source:** Jech, Chapter 11, finite-dimensional rectangle sets, p. 147.
**Definition:** Interpret the rectangle code as the Cartesian carrier of its coordinate intervals.
**Rationale:** This constructs the generators of the Euclidean outer measure.
**Formalization:** The intervals retain their actual cut endpoints and half-open convention. -/
noncomputable def finiteRectangle (n p : V) : V :=
  finiteCartesian (fun i => value lebesgueCoverSets (value p i)) n

private noncomputable def volumeStep (p z : V) : V :=
  kpair (vsucc (pairFirst z)) (realOrdinalMul (pairSecond z) (value lebesgueCoverCosts (value p (pairFirst z))))

private noncomputable def volumeStates (p : V) : V :=
  omegaIteration (volumeStep p) (kpair empty realOrdinalOne)

private theorem volumeStates_index (p : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    pairFirst (value (volumeStates p) n) = n := by
  apply natural_induction (fun n => pairFirst (value (volumeStates p) n) = n) ?_ ?_ hn
  · rw [volumeStates, omegaIteration_zero, pairFirst_kpair]
  · intro n hn ih
    change pairFirst (value (omegaIteration _ _) (vsucc n)) = _
    rw [omegaIteration_succ _ _ hn]
    change pairFirst (kpair (vsucc (pairFirst (value (volumeStates p) n))) _) = _
    rw [pairFirst_kpair, ih]

/-- **Source:** Jech, Chapter 11, rectangle volume in (11.15), p. 147.
**Definition:** The volume of a code is the finite ordinal product of its coordinate lengths.
**Rationale:** These finite nonnegative values price the countable covers.
**Formalization:** The state stores the next ordinal coordinate and the accumulated product of ordinal real cuts. -/
noncomputable def finiteRectangleVolume (n p : V) : V := pairSecond (value (volumeStates p) n)

/-- **Source:** Jech, Chapter 11, finite products of interval lengths, p. 147.
**Statement:** The zero-factor volume is the multiplicative unit.
**Proof:** Evaluate the initial state of the ordinal recursion.
**Formalization:** The ordinal real unit equals the real unit used by the outer measure interface. -/
theorem finiteRectangleVolume_zero (p : V) : finiteRectangleVolume empty p = realOne := by
  rw [finiteRectangleVolume, volumeStates, omegaIteration_zero, pairSecond_kpair, realOrdinalOne_eq]

/-- **Source:** Jech, Chapter 11, rectangle volume in (11.15), p. 147.
**Statement:** The next volume multiplies by the length of the appended coordinate interval.
**Proof:** Evaluate the successor state, its ordinal index and the exact real multiplication comparison.
**Formalization:** The underlying product is made from actual ordinal real operations. -/
theorem finiteRectangleVolume_succ (p : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    finiteRectangleVolume (vsucc n) p = realMul (finiteRectangleVolume n p) (value lebesgueCoverCosts (value p n)) := by
  change pairSecond (value (omegaIteration _ _) (vsucc n)) = _
  rw [omegaIteration_succ _ _ hn]
  change pairSecond (volumeStep p (value (volumeStates p) n)) = _
  rw [volumeStep, pairSecond_kpair, volumeStates_index p hn, realOrdinalMul_eq]
  rfl

/-- **Source:** Jech, Chapter 11, bounded rectangle volume, p. 147.
**Statement:** A valid finite rectangle has finite nonnegative volume.
**Proof:** Start at one, and use closure and nonnegativity of products of finite side lengths.
**Formalization:** The result belongs to the actual real carrier and contains the zero cut. -/
theorem finiteRectangleVolume_valid {n p : V} (hn : n ∈ˢ (omega : V))
    (h : ∀ i, i ∈ˢ n → value p i ∈ˢ lebesgueIntervalCodes) :
    finiteRectangleVolume n p ∈ˢ realSet ∧ realZero ⊆ˢ finiteRectangleVolume n p := by
  apply natural_induction (fun n => (∀ i, i ∈ˢ n → value p i ∈ˢ lebesgueIntervalCodes) →
    finiteRectangleVolume n p ∈ˢ realSet ∧ realZero ⊆ˢ finiteRectangleVolume n p) ?_ ?_ hn h
  · intro _
    rw [finiteRectangleVolume_zero]
    exact ⟨real_zero_one_mem.2, by simpa only [realOrdinalZero_eq, realOrdinalOne_eq] using (realOrdinalZero_lt_one (V := V)).1⟩
  · intro n hn ih h
    obtain ⟨hR, hp⟩ := ih (fun i hi => h i (mem_vsucc.mpr (Or.inl hi)))
    have hk := h n (self_mem_vsucc n)
    have hl := intervalCost_real hk
    rw [finiteRectangleVolume_succ _ hn]
    exact ⟨realMul_mem_realSet hR hl,
      realMul_nonnegative hR hl hp (enn_nonnegative (function_value_mem lebesgueCoverCosts_function hk))⟩

/-- **Source:** Jech, Chapter 11, the Euclidean carrier for (11.15), p. 147.
**Definition:** The dimension's carrier is the finite Cartesian product of copies of the real line.
**Rationale:** Every rectangle is a subset of this actual Euclidean carrier.
**Formalization:** The product uses the unit and successor conventions of `finitePolishProduct`. -/
noncomputable def finiteRectangleSpace (n : V) : V := finiteCartesian (fun _ => realSet) n

/-- **Source:** Jech, Chapter 11, countable rectangle covers, p. 147.
**Definition:** The cover-set graph interprets the dimension's rectangle codes.
**Rationale:** Countable families of graph values cover subsets of the product.
**Formalization:** The graph's exact domain is the internal rectangle-code carrier. -/
noncomputable def finiteRectangleCoverSets (n : V) : V := graph (finiteRectangleCodes n) (finiteRectangle n)

/-- **Source:** Jech, Chapter 11, countable rectangle cover costs, p. 147.
**Definition:** The cover-cost graph assigns each rectangle its finite ordinal volume.
**Rationale:** Countable sums of these costs are used in the outer infimum.
**Formalization:** The volume computation uses internal natural indices and real cuts. -/
noncomputable def finiteRectangleCoverCosts (n : V) : V := graph (finiteRectangleCodes n) (finiteRectangleVolume n)

/-- **Source:** Jech, Chapter 11, Euclidean rectangle covers, p. 147.
**Statement:** Each valid rectangle lies in the finite-dimensional Euclidean carrier.
**Proof:** Each side lies in the real line, and finite products are monotone in their factors.
**Formalization:** The interpretation is a function into the actual power set. -/
theorem finiteRectangleCoverSets_function {n : V} (hn : n ∈ˢ (omega : V)) :
    IsFunctionFrom (finiteRectangleCoverSets n) (finiteRectangleCodes n) (power (finiteRectangleSpace n)) := by
  apply graph_isFunctionFrom
  intro p hp
  apply mem_power.mpr
  apply finiteCartesian_subset hn
  intro i hi
  exact mem_power.mp (function_value_mem lebesgueCoverSets_function (function_value_mem (mem_functionSet.mp hp) hi))

/-- **Source:** Jech, Chapter 11, Euclidean rectangle cover costs, p. 147.
**Statement:** The assigned volumes are extended nonnegative real values.
**Proof:** Every valid rectangle has finite nonnegative volume.
**Formalization:** This supplies the codomain needed for the countable-cover outer measure. -/
theorem finiteRectangleCoverCosts_function {n : V} (hn : n ∈ˢ (omega : V)) :
    IsFunctionFrom (finiteRectangleCoverCosts n) (finiteRectangleCodes n) ennrealSet := by
  apply graph_isFunctionFrom
  intro p hp
  exact mem_ennrealSet.mpr (Or.inl (finiteRectangleVolume_valid hn
    (fun i hi => function_value_mem (mem_functionSet.mp hp) hi)))

private noncomputable def degenerateRectangle (n : V) : V := graph n (fun _ => kpair realZero realZero)

private theorem degenerateRectangle_mem (n : V) : degenerateRectangle n ∈ˢ finiteRectangleCodes n :=
  mem_functionSet.mpr (graph_isFunctionFrom (fun _ _ => lebesgue_zero_code.1))

private theorem degenerateRectangle_volume {n : V} (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) :
    value (finiteRectangleCoverCosts n) (degenerateRectangle n) = realZero := by
  rw [show value (finiteRectangleCoverCosts n) (degenerateRectangle n) = finiteRectangleVolume n (degenerateRectangle n)
    from value_graph_on _ _ (degenerateRectangle_mem n)]
  obtain ⟨m, hm, rfl⟩ := natural_is_successor hn hn0
  have hV := (finiteRectangleVolume_valid (p := degenerateRectangle (vsucc m)) hm
    (fun i hi => function_value_mem (mem_functionSet.mp (degenerateRectangle_mem (vsucc m)))
      (mem_vsucc.mpr (Or.inl hi)))).1
  have he : value (degenerateRectangle (vsucc m)) m = kpair realZero realZero :=
    value_graph_on _ _ (self_mem_vsucc m)
  rw [finiteRectangleVolume_succ _ hm, he, lebesgue_zero_code.2.2, realMul_zero hV]

/-- **Source:** Jech, Chapter 11, finite-dimensional Lebesgue outer measure, p. 147.
**Definition:** Take the infimum of countable rectangle cover costs in the indicated dimension.
**Rationale:** This is the rectangle-cover construction on finite Euclidean products.
**Formalization:** The ambient carrier is the actual iterated Cartesian product of real lines. -/
noncomputable def finiteRectangleOuterMeasure (n : V) : V := coverOuterMeasure
  (finiteRectangleCoverSets n) (finiteRectangleCoverCosts n) (finiteRectangleCodes n) (finiteRectangleSpace n)

/-- **Source:** Jech, Chapter 11, finite-dimensional Lebesgue outer measure, p. 147.
**Statement:** The rectangle-cover graph is an outer measure in every positive finite dimension.
**Proof:** The countable-cover theorem applies with the degenerate zero-volume code.
**Formalization:** The dimension is a nonzero member of omega, and the only set-choice premise is CountableChoice. -/
theorem finiteRectangleOuter_isOuterMeasure (hCC : CountableChoice V) {n : V}
    (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) :
    IsOuterMeasure (finiteRectangleOuterMeasure n) (finiteRectangleSpace n) :=
  coverOuterMeasure_isOuterMeasure (finiteRectangleCoverSets_function hn) (finiteRectangleCoverCosts_function hn)
    hCC (degenerateRectangle_mem n) (degenerateRectangle_volume hn hn0)

/-- **Source:** Jech, Chapter 11, one-rectangle outer estimate in (11.15), p. 147.
**Statement:** The outer value of a rectangle is at most its assigned volume.
**Proof:** The rectangle itself is a cover, padded by a degenerate rectangle.
**Formalization:** This uses the actual cost graph and holds for each valid code in positive finite dimension. -/
theorem finiteRectangleOuter_le_volume {n p : V} (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty)
    (hp : p ∈ˢ finiteRectangleCodes n) : value (finiteRectangleOuterMeasure n) (finiteRectangle n p) ⊆ˢ
      finiteRectangleVolume n p := by
  have hs := value_graph_on (finiteRectangleCodes n) (finiteRectangle n) hp
  have hc := value_graph_on (finiteRectangleCodes n) (finiteRectangleVolume n) hp
  have hbox := function_value_mem (finiteRectangleCoverSets_function hn) hp
  change value (graph (finiteRectangleCodes n) (finiteRectangle n)) p ∈ˢ power (finiteRectangleSpace n) at hbox
  rw [hs] at hbox
  have h := coverOuterValue_le_generator (U := finiteRectangleCoverSets n)
    (finiteRectangleCoverCosts_function hn) hp (degenerateRectangle_mem n) (degenerateRectangle_volume hn hn0)
  change coverOuterValue (finiteRectangleCoverSets n) (finiteRectangleCoverCosts n) (finiteRectangleCodes n)
    (value (graph (finiteRectangleCodes n) (finiteRectangle n)) p) ⊆ˢ
    value (graph (finiteRectangleCodes n) (finiteRectangleVolume n)) p at h
  rw [hs, hc] at h
  rw [finiteRectangleOuterMeasure, coverOuterMeasure, value_graph_on _ _ hbox]
  exact h

end Jech.Chapter11
