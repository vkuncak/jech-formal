import Jech.Chapter04.RealOrdinalMetric

/-!
# Metric completeness of the ordinal real line

For a Cauchy sequence of ordinal real cuts, separate its eventual
strict lower bounds from the real carrier. A sufficiently late term
minus the radius is one such lower bound. The same term plus the
radius bounds the whole family above. Its supremum is therefore within
these two endpoints. Using a smaller positive radius gives strict
inequalities and hence convergence in the distance graph.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, metric convergence, pp. 40 and 42–44.
**Definition:** An internal sequence converges if every positive ordinal real radius eventually bounds the distance to the proposed limit.
**Rationale:** This expresses the radius-and-tail definition for an actual sequence graph.
**Formalization:** Radii lie in the ordinal cut carrier, distance is evaluation of the distance graph, and the tail is indexed by omega. -/
def RealOrdinalMetricConverges (d X f x : V) : Prop :=
  IsFunctionFrom f omega X ∧ x ∈ˢ X ∧
    ∀ e, e ∈ˢ (realOrdinalSet : V) → CutLT realOrdinalZero e →
      ∃ N, N ∈ˢ (omega : V) ∧ ∀ n, n ∈ˢ (omega : V) → N ⊆ˢ n →
        CutLT (ordinalMetricDistance d (value f n) x) e

/-- **Source:** Jech, Chapter 4, Cauchy sequences, pp. 40 and 42–44.
**Definition:** An internal omega-sequence is Cauchy if every positive ordinal real radius eventually bounds the distance between any two terms.
**Rationale:** The condition refers only to the sequence and distance graph.
**Formalization:** Both stages, their common threshold, and the distances and radii are internal sets. -/
def IsRealOrdinalCauchySequence (d X f : V) : Prop :=
  IsFunctionFrom f omega X ∧
    ∀ e, e ∈ˢ (realOrdinalSet : V) → CutLT realOrdinalZero e →
      ∃ N, N ∈ˢ (omega : V) ∧ ∀ m, m ∈ˢ (omega : V) → N ⊆ˢ m →
        ∀ n, n ∈ˢ (omega : V) → N ⊆ˢ n →
          CutLT (ordinalMetricDistance d (value f m) (value f n)) e

/-- **Source:** Jech, Chapter 4, completeness of the real metric, p. 40.
**Definition:** The eventual strict lower bounds of a sequence are the ordinal reals below every term of some natural tail.
**Rationale:** Their supremum gives the proposed limit of the Cauchy sequence.
**Formalization:** Separation constructs a subset of the internal ordinal real carrier. -/
noncomputable def realOrdinalEventualLowerBounds (f : V) : V :=
  sep (realOrdinalSet : V) (fun a => ∃ N, N ∈ˢ (omega : V) ∧
    ∀ n, n ∈ˢ (omega : V) → N ⊆ˢ n → CutLT a (value f n))

/-- **Source:** Jech, Chapter 4, eventual lower bounds in the metric completeness proof, p. 40.
**Statement:** A member of the eventual-lower-bound set is an ordinal real with the stated strict inequality on a tail.
**Proof:** Read membership in Separation.
**Formalization:** The witnessing threshold is an internal natural ordinal. -/
theorem mem_realOrdinalEventualLowerBounds {f a : V} : a ∈ˢ realOrdinalEventualLowerBounds f ↔
    a ∈ˢ (realOrdinalSet : V) ∧ ∃ N, N ∈ˢ (omega : V) ∧
      ∀ n, n ∈ˢ (omega : V) → N ⊆ˢ n → CutLT a (value f n) := mem_sep

private theorem common_ordinal_tail {m n : V} (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) :
    ∃ k, k ∈ˢ (omega : V) ∧ m ⊆ˢ k ∧ n ⊆ˢ k := by
  rcases (ordinal_natural hm).subset_total (ordinal_natural hn) with hmn | hnm
  · exact ⟨n, hn, hmn, Subset.refl n⟩
  · exact ⟨m, hm, Subset.refl m, hnm⟩

/-- **Source:** Jech, Chapter 4, arbitrarily small positive real radii, pp. 39–40.
**Statement:** Below any positive ordinal real radius lies a positive rational principal cut.
**Proof:** Choose a positive rational member of the given cut. Its principal cut is properly contained in that cut.
**Formalization:** The witness belongs to the actual image of the ordinal rationals and to the ordinal real carrier. -/
theorem realOrdinal_positive_principal_below {e : V} (he : e ∈ˢ (realOrdinalSet : V))
    (hep : CutLT realOrdinalZero e) :
    ∃ r, r ∈ˢ principalCutImage RationalOrdinalLT rationalOrdinalSet ∧ r ∈ˢ realOrdinalSet ∧
      CutLT realOrdinalZero r ∧ CutLT r e := by
  obtain ⟨q, hq, hqp, hqe⟩ := realOrdinal_positive_member he hep
  let r := rationalOrdinalReal q
  have hn : ¬ q ∈ˢ r := by
    intro h
    exact rationalOrdinalLT_linearOrder.irrefl hq (mem_principalCut.mp h).2
  refine ⟨r, mem_image.mpr ⟨q, hq, rfl⟩, rationalOrdinalReal_mem hq,
    (principalCut_order_iff rationalOrdinalLT_linearOrder rationalOrdinalZero_mem hq).mp hqp, ?_⟩
  refine ⟨?_, fun h => hn (h.symm ▸ hqe)⟩
  intro p hp
  have hp' : p ∈ˢ (rationalOrdinalSet : V) ∧ RationalOrdinalLT p q := mem_principalCut.mp hp
  exact (mem_dedekindCuts.mp he).downward _ hp'.1 _ hqe hp'.2

section IntervalCriterion

variable {d : V}
variable (interval : ∀ {x y e : V}, x ∈ˢ (realOrdinalSet : V) →
  y ∈ˢ realOrdinalSet → e ∈ˢ realOrdinalSet →
    (CutLT (ordinalMetricDistance d x y) e ↔
      CutLT (realOrdinalSub x e) y ∧ CutLT y (realOrdinalAdd x e)))
include interval

/-- **Source:** Jech, Chapter 4, the interval form of the real Cauchy condition, p. 40.
**Statement:** With the real interval criterion, each Cauchy tail lies inside the radius interval around each of its terms.
**Proof:** Apply the exact interval comparison to each pair in the Cauchy tail.
**Formalization:** Indices, terms, endpoints, and distances are internal. -/
theorem realOrdinal_cauchy_tail_bounds {f e : V}
    (hf : IsRealOrdinalCauchySequence d realOrdinalSet f) (he : e ∈ˢ (realOrdinalSet : V))
    (hep : CutLT realOrdinalZero e) :
    ∃ N, N ∈ˢ (omega : V) ∧ ∀ m, m ∈ˢ (omega : V) → N ⊆ˢ m →
      ∀ n, n ∈ˢ (omega : V) → N ⊆ˢ n →
        CutLT (realOrdinalSub (value f m) e) (value f n) ∧
        CutLT (value f n) (realOrdinalAdd (value f m) e) := by
  obtain ⟨N, hN, ht⟩ := hf.2 e he hep
  refine ⟨N, hN, ?_⟩
  intro m hm hNm n hn hNn
  exact (interval (function_value_mem hf.1 hm) (function_value_mem hf.1 hn) he).mp
    (ht m hm hNm n hn hNn)

/-- **Source:** Jech, Chapter 4, bounding eventual lower bounds of a real Cauchy sequence, p. 40.
**Statement:** Each sufficiently late term minus the radius belongs to the eventual-lower-bound set. Its sum with the radius bounds the set above.
**Proof:** The interval property gives the lower bound. To compare any eventual lower bound with the upper endpoint, evaluate a term past both thresholds.
**Formalization:** Both thresholds and the single common index lie in omega. -/
theorem realOrdinal_cauchy_eventual_bounds {f e : V}
    (hf : IsRealOrdinalCauchySequence d realOrdinalSet f) (he : e ∈ˢ (realOrdinalSet : V))
    (hep : CutLT realOrdinalZero e) :
    ∃ N, N ∈ˢ (omega : V) ∧ ∀ m, m ∈ˢ (omega : V) → N ⊆ˢ m →
      realOrdinalSub (value f m) e ∈ˢ realOrdinalEventualLowerBounds f ∧
        IsUpperBoundOf CutLT realOrdinalSet (realOrdinalEventualLowerBounds f)
          (realOrdinalAdd (value f m) e) := by
  obtain ⟨N, hN, ht⟩ := realOrdinal_cauchy_tail_bounds interval hf he hep
  refine ⟨N, hN, ?_⟩
  intro m hm hNm
  have hmR := function_value_mem hf.1 hm
  constructor
  · exact mem_realOrdinalEventualLowerBounds.mpr ⟨realOrdinalAdd_mem hmR (realOrdinalNeg_mem he),
      N, hN, fun n hn hNn => (ht m hm hNm n hn hNn).1⟩
  · have hup := realOrdinalAdd_mem hmR he
    refine ⟨hup, ?_⟩
    intro a ha
    obtain ⟨haR, M, hM, haTail⟩ := mem_realOrdinalEventualLowerBounds.mp ha
    obtain ⟨n, hn, hNn, hMn⟩ := common_ordinal_tail hN hM
    exact Or.inr (realOrdinalSet_complete.toIsLinearOrderOn.trans haR (function_value_mem hf.1 hn) hup
      (haTail n hn hMn) (ht m hm hNm n hn hNn).2)

/-- **Source:** Jech, Chapter 4, metric completeness of the real line, p. 40.
**Statement:** Every ordinal real Cauchy sequence for a graph with the real interval criterion converges in the ordinal real carrier.
**Proof:** Take the supremum of the nonempty bounded set of eventual lower bounds. Late terms trap the supremum between their two radius endpoints. A strictly smaller radius makes the required endpoint bounds strict.
**Formalization:** The supremum is the internal cut supplied by ordinal real order completeness. -/
theorem realOrdinal_cauchy_limit_of_interval {f : V} (hf : IsRealOrdinalCauchySequence d realOrdinalSet f) :
    ∃ x, RealOrdinalMetricConverges d realOrdinalSet f x := by
  obtain ⟨N, hN, hbound⟩ := realOrdinal_cauchy_eventual_bounds interval hf realOrdinalOne_mem realOrdinalZero_lt_one
  have hstart := hbound N hN (Subset.refl N)
  obtain ⟨x, hsup⟩ := realOrdinalSet_complete.supremum (realOrdinalEventualLowerBounds f)
    sep_subset ⟨realOrdinalSub (value f N) realOrdinalOne, hstart.1⟩
    ⟨realOrdinalAdd (value f N) realOrdinalOne, hstart.2⟩
  have hx := hsup.1.1
  refine ⟨x, hf.1, hx, ?_⟩
  intro e he hep
  obtain ⟨r, _, hr, hrp, hre⟩ := realOrdinal_positive_principal_below he hep
  obtain ⟨M, hM, htail⟩ := realOrdinal_cauchy_eventual_bounds interval hf hr hrp
  refine ⟨M, hM, ?_⟩
  intro n hn hMn
  have hnR := function_value_mem hf.1 hn
  have hlower : realOrdinalSub (value f n) r ⊆ˢ x :=
    cut_le_iff.mp (hsup.1.2 _ (htail n hn hMn).1)
  have hupper : x ⊆ˢ realOrdinalAdd (value f n) r :=
    cut_le_iff.mp (hsup.2 _ (htail n hn hMn).2)
  have hleft := realOrdinalAdd_lt_add_left (realOrdinalNeg_mem he) (realOrdinalNeg_mem hr)
    hnR (realOrdinalNeg_lt hr he hre)
  have hright := realOrdinalAdd_lt_add_left hr he hnR hre
  exact (interval hnR hx he).mpr
    ⟨hleft.of_lt_of_subset hlower, CutLT.of_subset_of_lt hupper hright⟩

end IntervalCriterion

/-- **Source:** Jech, Chapter 4, complete metric spaces, pp. 40 and 42–44.
**Definition:** A native metric is complete if every internal Cauchy sequence converges to a point of its carrier.
**Rationale:** This makes completeness a property of the chosen distance graph and carrier.
**Formalization:** The metric, sequences and limits all use the ordinal-real metric interface. -/
def IsCompleteRealOrdinalMetric (d X : V) : Prop :=
  IsRealOrdinalMetricOn d X ∧ ∀ f, IsRealOrdinalCauchySequence d X f → ∃ x, RealOrdinalMetricConverges d X f x

private theorem realOrdinalMetric_interval {x y e : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hy : y ∈ˢ realOrdinalSet) (he : e ∈ˢ realOrdinalSet) :
    CutLT (ordinalMetricDistance realOrdinalMetric x y) e ↔
      CutLT (realOrdinalSub x e) y ∧ CutLT y (realOrdinalAdd x e) := by
  rw [realOrdinalDistance_eval hx hy]
  exact realOrdinalDistance_lt_iff hx hy he

/-- **Source:** Jech, Chapter 4, completeness of the real metric, p. 40.
**Statement:** Every Cauchy sequence for the ordinal real metric has a limit in the ordinal real carrier.
**Proof:** Use the exact interval criterion for the constructed graph and the supremum of eventual lower bounds.
**Formalization:** Distances are values of the bounded native metric graph. -/
theorem realOrdinal_cauchy_has_limit {f : V} (hf : IsRealOrdinalCauchySequence realOrdinalMetric realOrdinalSet f) :
    ∃ x, RealOrdinalMetricConverges realOrdinalMetric realOrdinalSet f x :=
  realOrdinal_cauchy_limit_of_interval realOrdinalMetric_interval hf

/-- **Source:** Jech, Chapter 4, completeness of the usual real metric, p. 40.
**Statement:** The ordinal real metric graph is complete.
**Proof:** Combine its metric laws with convergence of every internal Cauchy sequence.
**Formalization:** The proof uses the complete order of the ordinal rational cuts. -/
theorem realOrdinalMetric_complete : IsCompleteRealOrdinalMetric (realOrdinalMetric : V) realOrdinalSet :=
  ⟨realOrdinal_metric, fun _ hf => realOrdinal_cauchy_has_limit hf⟩

end Jech.Chapter04
