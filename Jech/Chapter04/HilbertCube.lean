import Jech.Chapter04.UnitInterval
import Jech.Chapter04.DyadicOrdinalRadiiBridge
import Jech.Chapter04.RealOrdinalMultiplicationBridge

/-!
# The Hilbert cube

## Countably many interval coordinates

The **Hilbert cube** is $[0,1]^\omega$: a point gives one real number
between zero and one at each natural coordinate. Here a point is an
actual internal function graph with domain $\omega$ and values in the
unit interval. Its topology is the usual product topology, in which
a basic neighborhood imposes open conditions at only finitely many
coordinates.

A convenient metric for this topology is
$$
d_H(f,g)=\sup_{n\in\omega}
       2^{-(n+1)}|f(n)-g(n)|.
$$
The weights are positive and tend to zero. Each coordinate difference
is at most one, so the displayed family is bounded and has a real
supremum. A small value of this metric controls every fixed finite
group of coordinates. Conversely, sufficiently close values in a
long enough initial group of coordinates make the whole metric small:
the remaining coordinates have small weights regardless of their values.

The supremum is formed as the union of the actual lower cuts in the
weighted family. This is the Dedekind supremum construction already
proved for the real carrier, rather than an additional real-number
operation supplied by assumption.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem ordinal_add_left_reflects_lt {a b c : V} (ha : a ∈ˢ realOrdinalSet)
    (hb : b ∈ˢ realOrdinalSet) (hc : c ∈ˢ realOrdinalSet)
    (h : CutLT (realOrdinalAdd c a) (realOrdinalAdd c b)) : CutLT a b := by
  have hsub := h.1
  rw [realOrdinalAdd_comm c a, realOrdinalAdd_comm c b] at hsub
  exact ⟨(realOrdinalAdd_subset_iff ha hb hc).mp hsub,
    fun he => h.2 (congrArg (realOrdinalAdd c) he)⟩

private theorem ordinal_mul_lt_of_positive {a b c : V} (ha : a ∈ˢ realOrdinalSet)
    (hb : b ∈ˢ realOrdinalSet) (hc : c ∈ˢ realOrdinalSet)
    (hc0 : CutLT realOrdinalZero c) (hab : CutLT a b) :
    CutLT (realOrdinalMul c a) (realOrdinalMul c b) := by
  have hn := realOrdinalNeg_mem ha
  have hdiff := realOrdinalAdd_lt_add_left ha hb hn hab
  rw [realOrdinalNeg_add_cancel ha] at hdiff
  have hm := realOrdinalMul_pos hc (realOrdinalAdd_mem hn hb) hc0 hdiff
  rw [realOrdinalMul_add hc hn hb] at hm
  have he : realOrdinalAdd (realOrdinalMul c (realOrdinalNeg a)) (realOrdinalMul c a) = realOrdinalZero := by
    rw [← realOrdinalMul_add hc hn ha, realOrdinalNeg_add_cancel ha, realOrdinalMul_zero hc]
  rw [← he] at hm
  exact ordinal_add_left_reflects_lt (realOrdinalMul_mem_realOrdinalSet hc ha)
    (realOrdinalMul_mem_realOrdinalSet hc hb) (realOrdinalMul_mem_realOrdinalSet hc hn) hm

/-- **Source:** Jech, Chapter 4, weighted coordinate estimates for the Hilbert cube, pp.44–45.
**Statement:** Multiplication by a positive ordinal real preserves and reflects strict order.
**Proof:** A positive multiple of the positive difference is positive.
Additive cancellation identifies the products, and trichotomy gives reflection.
**Formalization:** The arithmetic is on the ordinal rational cuts. -/
theorem realOrdinalMul_lt_mul_left_iff {a b c : V} (ha : a ∈ˢ realOrdinalSet)
    (hb : b ∈ˢ realOrdinalSet) (hc : c ∈ˢ realOrdinalSet) (ha0 : CutLT realOrdinalZero a) :
    CutLT (realOrdinalMul a b) (realOrdinalMul a c) ↔ CutLT b c := by
  constructor
  · intro h
    rcases realOrdinalSet_complete.toIsLinearOrderOn.trichotomy hb hc with hbc | he | hcb
    · exact hbc
    · exact (h.2 (congrArg (realOrdinalMul a) he)).elim
    · exact (h.2 (Subset.antisymm h.1 (ordinal_mul_lt_of_positive hc hb ha ha0 hcb).1)).elim
  · exact ordinal_mul_lt_of_positive hb hc ha ha0

/-- **Source:** Jech, Chapter 4, coordinate estimates for the Hilbert cube, pp.44–45.
**Statement:** The product of two nonnegative reals is nonnegative.
**Proof:** Use the nonnegative ordinal product, which contains the zero cut,
and transport the comparison through equality of the operations.
**Formalization:** Both signs are cut inclusions. -/
theorem realMul_nonnegative {a b : V} (_ha : a ∈ˢ realSet) (_hb : b ∈ˢ realSet)
    (ha0 : realZero ⊆ˢ a) (hb0 : realZero ⊆ˢ b) : realZero ⊆ˢ realMul a b := by
  rw [← realOrdinalZero_eq] at ha0 hb0 ⊢
  rw [← realOrdinalMul_eq, realOrdinalMul_of_nonneg ha0 hb0]
  exact realOrdinalPosMul_nonneg a b

/-- **Source:** Jech, Chapter 4, weighted coordinate estimates, pp.44–45.
**Statement:** Multiplication by a nonnegative real preserves non-strict comparison.
**Proof:** If the factor is zero the products coincide. If the factor is positive,
apply preservation of strict order or retain the original equality.
**Formalization:** The comparisons use inclusions of actual real cuts. -/
theorem realMul_mono_left_of_nonneg {a b c : V} (ha : a ∈ˢ realSet)
    (hb : b ∈ˢ realSet) (hc : c ∈ˢ realSet) (ha0 : realZero ⊆ˢ a) (hbc : b ⊆ˢ c) :
    realMul a b ⊆ˢ realMul a c := by
  rw [← realOrdinalSet_eq_realSet] at ha hb hc
  rw [← realOrdinalZero_eq] at ha0
  rw [← realOrdinalMul_eq, ← realOrdinalMul_eq]
  by_cases he : (realOrdinalZero : V) = a
  · subst a
    rw [realOrdinalZero_mul hb, realOrdinalZero_mul hc]
    exact Subset.refl _
  · by_cases hbc' : b = c
    · exact hbc' ▸ Subset.refl _
    · exact ((realOrdinalMul_lt_mul_left_iff ha hb hc ⟨ha0, he⟩).mpr ⟨hbc, hbc'⟩).1

/-- **Source:** Jech, Chapter 4, coordinate recovery from weighted distances, pp.44–45.
**Statement:** A common positive real factor can be removed from a strict comparison.
**Proof:** Transfer the order comparison to the ordinal rational cut product and cancel.
**Formalization:** Positivity of the factor is an explicit cut comparison. -/
theorem realMul_lt_mul_left_iff {a b c : V} (ha : a ∈ˢ realSet)
    (hb : b ∈ˢ realSet) (hc : c ∈ˢ realSet) (ha0 : RealLT realZero a) :
    RealLT (realMul a b) (realMul a c) ↔ RealLT b c := by
  rw [← realOrdinalSet_eq_realSet] at ha hb hc
  rw [← realOrdinalZero_eq] at ha0
  rw [← realOrdinalMul_eq, ← realOrdinalMul_eq]
  exact realOrdinalMul_lt_mul_left_iff ha hb hc ha0

/-- **Source:** Jech, Chapter 4, supremum construction used in the Hilbert cube, pp.39,44.
**Statement:** The union of a nonempty bounded internal family of real cuts is a real cut.
**Proof:** Apply the earlier explicit supremum theorem for Dedekind cuts.
**Formalization:** The bound and every family member belong to the actual real carrier. -/
theorem real_sUnion_mem {A b : V} (hA : A ⊆ˢ realSet) (hne : ∃ a, a ∈ˢ A)
    (hb : b ∈ˢ realSet) (hbound : ∀ a, a ∈ˢ A → a ⊆ˢ b) : sUnion A ∈ˢ realSet :=
  (dedekindCuts_union_supremum hA hne
    ⟨hb, fun a ha => cut_le_iff.mpr (hbound a ha)⟩).1.1

/-- **Source:** Jech, Chapter 4, supremum estimates for weighted metric families, pp.39,44.
**Statement:** Every member of a cut family is below its union.
**Proof:** Each cut member witnesses membership in the union.
**Formalization:** The comparison is the actual cut inclusion. -/
theorem real_sUnion_upper {A a : V} (ha : a ∈ˢ A) : a ⊆ˢ sUnion A :=
  fun _x hx => mem_sUnion.mpr ⟨a, ha, hx⟩

/-- **Source:** Jech, Chapter 4, supremum estimates for weighted metric families, pp.39,44.
**Statement:** Any common cut upper bound of a family bounds its union.
**Proof:** Unpack a union member and apply the given constituent bound.
**Formalization:** This is the least-upper-bound inclusion law used in metric estimates. -/
theorem real_sUnion_le {A b : V} (hb : ∀ a, a ∈ˢ A → a ⊆ˢ b) : sUnion A ⊆ˢ b := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := mem_sUnion.mp hx
  exact hb a ha x hxa

/-- **Source:** Jech, Chapter 4, Hilbert-cube weights, pp.44–45.
**Statement:** Every natural dyadic weight is strictly below one.
**Proof:** The dyadic denominator exceeds one, so its ordinal rational
weight is below one. The principal-cut comparison transfers the estimate.
**Formalization:** The index, the weight and the comparison use internal sets. -/
theorem dyadicRadius_lt_one {n : V} (hn : n ∈ˢ omega) : RealLT (dyadicRadius n) realOne := by
  rw [← dyadicOrdinalRadius_eq hn, ← realOrdinalOne_eq]
  exact (principalCut_order_iff rationalOrdinalLT_linearOrder (dyadicOrdinalWeight_mem hn)
    (rationalOrdinalNat_mem (vsucc_mem_omega empty_mem_omega))).mp (dyadicOrdinalWeight_lt_one hn)

/-- **Source:** Jech, Chapter 4, the Hilbert cube among Polish examples, p.44.
**Definition:** The Hilbert cube is the carrier of internal omega-sequences in the unit interval.
**Rationale:** Each point has one interval coordinate at every natural index.
**Formalization:** Uses the actual internal function space, not an external sequence type. -/
noncomputable def hilbertCube : V := functionSet omega unitInterval

/-- **Source:** Jech, Chapter 4, Hilbert-cube carrier, p.44.
**Statement:** Cube membership is exactly the internal function-from condition on omega and the interval.
**Proof:** Apply function-space membership.
**Formalization:** Exposes the exact domain and coordinate codomain. -/
theorem mem_hilbertCube {f : V} :
    f ∈ˢ hilbertCube ↔ IsFunctionFrom f omega unitInterval := mem_functionSet

/-- **Source:** Jech, Chapter 4, interval coordinates of the Hilbert cube, p.44.
**Statement:** Every natural coordinate of a cube point belongs to the unit interval.
**Proof:** Evaluate its internal function graph on its domain.
**Formalization:** Supplies the carrier premise for all coordinate estimates. -/
theorem hilbertCube_coordinate {f n : V} (hf : f ∈ˢ hilbertCube) (hn : n ∈ˢ omega) :
    value f n ∈ˢ unitInterval := function_value_mem (mem_hilbertCube.mp hf) hn

/-- **Source:** Jech, Chapter 4, metric on the Hilbert cube, p.44.
**Definition:** A weighted coordinate distance is the usual coordinate distance times its dyadic weight.
**Rationale:** Later coordinates have less influence on the metric.
**Formalization:** The weight, coordinate values, and product are all internal real cuts. -/
noncomputable def hilbertCoordinateDistance (f g n : V) : V :=
  realMul (dyadicRadius n) (realDistance (value f n) (value g n))

/-- **Source:** Jech, Chapter 4, weighted metric closure, p.44.
**Statement:** A weighted coordinate distance between cube points is real and nonnegative.
**Proof:** Coordinate values are real, absolute differences are nonnegative, and weights are positive.
**Formalization:** Checks the arithmetic premises before forming the family supremum. -/
theorem hilbertCoordinateDistance_nonnegative {f g n : V} (hf : f ∈ˢ hilbertCube)
    (hg : g ∈ˢ hilbertCube) (hn : n ∈ˢ omega) :
    hilbertCoordinateDistance f g n ∈ˢ realSet ∧ realZero ⊆ˢ hilbertCoordinateDistance f g n := by
  have hfn := unitInterval_subset _ (hilbertCube_coordinate hf hn)
  have hgn := unitInterval_subset _ (hilbertCube_coordinate hg hn)
  exact ⟨realMul_mem_realSet (dyadicRadius_mem n) (realDistance_mem hfn hgn),
    realMul_nonnegative (dyadicRadius_mem n) (realDistance_mem hfn hgn)
      (dyadicRadius_pos n).1 (realAbs_nonnegative (realSub_mem_realSet hfn hgn))⟩

/-- **Source:** Jech, Chapter 4, uniform tail control in the Hilbert cube, pp.44–45.
**Statement:** A weighted coordinate distance is at most its weight.
**Proof:** Unit-interval coordinate distances are at most one; multiply this bound by the positive weight.
**Formalization:** The estimate is independent of the two chosen coordinate values. -/
theorem hilbertCoordinateDistance_le_weight {f g n : V} (hf : f ∈ˢ hilbertCube)
    (hg : g ∈ˢ hilbertCube) (hn : n ∈ˢ omega) :
    hilbertCoordinateDistance f g n ⊆ˢ dyadicRadius n := by
  have hfn := hilbertCube_coordinate hf hn
  have hgn := hilbertCube_coordinate hg hn
  have h := realMul_mono_left_of_nonneg (dyadicRadius_mem n)
    (realDistance_mem (unitInterval_subset _ hfn) (unitInterval_subset _ hgn)) real_zero_one_mem.2
    (dyadicRadius_pos n).1 (unitInterval_distance_bound hfn hgn)
  rw [realMul_one (dyadicRadius_mem n)] at h
  exact h

/-- **Source:** Jech, Chapter 4, explicit Hilbert-cube distance, p.44.
**Definition:** The cube distance is the supremum of all weighted coordinate distances.
**Rationale:** The family is nonempty and bounded, so real completeness supplies its value.
**Formalization:** The supremum is the union of the actual Replacement family of lower cuts. -/
noncomputable def hilbertDistance (f g : V) : V :=
  sUnion (image (hilbertCoordinateDistance f g) omega)

/-- **Source:** Jech, Chapter 4, real-valued Hilbert-cube distance, p.44.
**Statement:** The distance between cube points is a real cut.
**Proof:** Its weighted-coordinate family is nonempty and bounded above by one.
**Formalization:** Applies the explicit Dedekind union construction. -/
theorem hilbertDistance_mem {f g : V} (hf : f ∈ˢ hilbertCube) (hg : g ∈ˢ hilbertCube) :
    hilbertDistance f g ∈ˢ realSet := by
  apply real_sUnion_mem (b := realOne)
  · intro a ha
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ha
    exact (hilbertCoordinateDistance_nonnegative hf hg hn).1
  · exact ⟨hilbertCoordinateDistance f g empty, mem_image.mpr ⟨empty, empty_mem_omega, rfl⟩⟩
  · exact real_zero_one_mem.2
  · intro a ha
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ha
    exact Subset.trans (hilbertCoordinateDistance_le_weight hf hg hn) (dyadicRadius_lt_one hn).1

/-- **Source:** Jech, Chapter 4, coordinate bounds from the cube metric, pp.44–45.
**Statement:** Each weighted coordinate distance is at most the cube distance.
**Proof:** Each weighted value is a member of the family defining the supremum.
**Formalization:** The coordinate index belongs to the actual internal omega. -/
theorem hilbertCoordinateDistance_le {f g n : V} (hn : n ∈ˢ omega) :
    hilbertCoordinateDistance f g n ⊆ˢ hilbertDistance f g :=
  real_sUnion_upper (mem_image.mpr ⟨n, hn, rfl⟩)

/-- **Source:** Jech, Chapter 4, Hilbert-cube supremum bound, pp.44–45.
**Statement:** A common upper bound for all weighted coordinate distances bounds the cube distance.
**Proof:** It bounds every constituent of the cut union.
**Formalization:** The bound is expressed entirely by internal comparisons. -/
theorem hilbertDistance_le {f g e : V}
    (h : ∀ n, n ∈ˢ omega → hilbertCoordinateDistance f g n ⊆ˢ e) :
    hilbertDistance f g ⊆ˢ e := by
  apply real_sUnion_le
  intro a ha
  obtain ⟨n, hn, rfl⟩ := mem_image.mp ha
  exact h n hn

/-- **Source:** Jech, Chapter 4, nonnegative cube distances, p.44.
**Statement:** Cube distances are nonnegative.
**Proof:** The zero-index weighted distance is nonnegative and lies below the supremum.
**Formalization:** Uses one specified coordinate, without any supremum approximation choice. -/
theorem hilbertDistance_nonnegative {f g : V} (hf : f ∈ˢ hilbertCube) (hg : g ∈ˢ hilbertCube) :
    realZero ⊆ˢ hilbertDistance f g :=
  Subset.trans (hilbertCoordinateDistance_nonnegative hf hg empty_mem_omega).2
    (hilbertCoordinateDistance_le empty_mem_omega)

/-- **Source:** Jech, Chapter 4, symmetry of the cube metric, p.44.
**Statement:** Interchanging cube points does not change their distance.
**Proof:** Every coordinate distance is symmetric, hence the two weighted families have the same union.
**Formalization:** Proves equality of the explicitly constructed real cuts. -/
theorem hilbertDistance_symmetry {f g : V} (hf : f ∈ˢ hilbertCube) (hg : g ∈ˢ hilbertCube) :
    hilbertDistance f g = hilbertDistance g f := by
  have hcoord : ∀ n, n ∈ˢ omega → hilbertCoordinateDistance f g n = hilbertCoordinateDistance g f n := by
    intro n hn
    unfold hilbertCoordinateDistance
    rw [realDistance_symmetry (unitInterval_subset _ (hilbertCube_coordinate hf hn))
      (unitInterval_subset _ (hilbertCube_coordinate hg hn))]
  apply Subset.antisymm
  · apply hilbertDistance_le
    intro n hn
    rw [hcoord n hn]
    exact hilbertCoordinateDistance_le hn
  · apply hilbertDistance_le
    intro n hn
    rw [← hcoord n hn]
    exact hilbertCoordinateDistance_le hn

/-- **Source:** Jech, Chapter 4, separation in the cube metric, p.44.
**Statement:** Two cube points have zero distance exactly when their internal function graphs agree.
**Proof:** A zero supremum forces every positive-weighted coordinate distance to vanish;
real separation and function extensionality then identify all coordinates and the graphs.
**Formalization:** Uses positivity of every weight, including the zero-index weight. -/
theorem hilbertDistance_zero_iff {f g : V} (hf : f ∈ˢ hilbertCube) (hg : g ∈ˢ hilbertCube) :
    hilbertDistance f g = realZero ↔ f = g := by
  classical
  constructor
  · intro he
    have hfun := mem_hilbertCube.mp hf
    have gfun := mem_hilbertCube.mp hg
    apply function_ext hfun.1 gfun.1 (hfun.2.1.trans gfun.2.1.symm)
    intro n hn
    have hnω := hfun.2.1 ▸ hn
    have hfn := unitInterval_subset _ (hilbertCube_coordinate hf hnω)
    have hgn := unitInterval_subset _ (hilbertCube_coordinate hg hnω)
    have hzero : hilbertCoordinateDistance f g n = realZero :=
      Subset.antisymm (he ▸ hilbertCoordinateDistance_le hnω)
        (hilbertCoordinateDistance_nonnegative hf hg hnω).2
    have hdz : realDistance (value f n) (value g n) = realZero := by
      apply Classical.byContradiction
      intro hnz
      have hp : RealLT realZero (realDistance (value f n) (value g n)) :=
        ⟨realAbs_nonnegative (realSub_mem_realSet hfn hgn), fun hz => hnz hz.symm⟩
      have hprod := realMul_pos (dyadicRadius_mem n) (realDistance_mem hfn hgn) (dyadicRadius_pos n) hp
      exact hprod.2 hzero.symm
    apply (real_metric.zero_iff _ hfn _ hgn).mp
    rw [metricDistance_realMetric hfn hgn]
    exact hdz
  · intro he
    subst g
    apply Subset.antisymm _ (hilbertDistance_nonnegative hf hf)
    apply hilbertDistance_le
    intro n hn
    have hfn := unitInterval_subset _ (hilbertCube_coordinate hf hn)
    have hzero := real_metric.self_distance hfn
    rw [metricDistance_realMetric hfn hfn] at hzero
    unfold hilbertCoordinateDistance
    rw [hzero, realMul_zero (dyadicRadius_mem n)]
    exact Subset.refl _

/-- **Source:** Jech, Chapter 4, triangle inequality for the cube metric, p.44.
**Statement:** The distance from one cube point to a third is bounded by the detour through a second.
**Proof:** Weight each coordinate triangle inequality and bound both resulting
weighted terms by their respective suprema, then take the supremum.
**Formalization:** Uses only the established real product, sum, and cut-union estimates. -/
theorem hilbertDistance_triangle {f g h : V} (hf : f ∈ˢ hilbertCube)
    (hg : g ∈ˢ hilbertCube) (hh : h ∈ˢ hilbertCube) :
    hilbertDistance f h ⊆ˢ realAdd (hilbertDistance f g) (hilbertDistance g h) := by
  apply hilbertDistance_le
  intro n hn
  have hfn := unitInterval_subset _ (hilbertCube_coordinate hf hn)
  have hgn := unitInterval_subset _ (hilbertCube_coordinate hg hn)
  have hhn := unitInterval_subset _ (hilbertCube_coordinate hh hn)
  have htri := realMul_mono_left_of_nonneg (dyadicRadius_mem n)
    (realDistance_mem hfn hhn)
    (realAdd_mem_realSet (realDistance_mem hfn hgn) (realDistance_mem hgn hhn))
    (dyadicRadius_pos n).1 (realDistance_triangle hfn hgn hhn)
  rw [realMul_add (dyadicRadius_mem n) (realDistance_mem hfn hgn) (realDistance_mem hgn hhn)] at htri
  exact Subset.trans htri (realAdd_mono (hilbertCoordinateDistance_le hn) (hilbertCoordinateDistance_le hn))

/-- **Source:** Jech, Chapter 4, internal Hilbert-cube metric, p.44.
**Definition:** The metric graph assigns the proved supremum distance to each cube pair.
**Rationale:** It makes the distance assignment a set function on the exact carrier square.
**Formalization:** Replacement supplies the actual graph in the same set universe. -/
noncomputable def hilbertMetric : V :=
  graph (prod hilbertCube hilbertCube) (fun p => hilbertDistance (pairFirst p) (pairSecond p))

/-- **Source:** Jech, Chapter 4, Hilbert-cube metric evaluation, p.44.
**Statement:** Evaluating the metric graph gives the explicit weighted supremum distance.
**Proof:** Evaluate its defining graph at a pair of cube members.
**Formalization:** Connects graph-based metric notation to the established two-point expression. -/
theorem metricDistance_hilbertMetric {f g : V} (hf : f ∈ˢ hilbertCube) (hg : g ∈ˢ hilbertCube) :
    metricDistance (hilbertMetric : V) f g = hilbertDistance f g := by
  rw [metricDistance, hilbertMetric, value_graph_on _ _ (kpair_mem_prod.mpr ⟨hf, hg⟩),
    pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, the Hilbert-cube metric laws, p.44.
**Statement:** The stated weighted-supremum graph is a metric on the Hilbert cube.
**Proof:** Assemble real-valuedness, nonnegativity, separation, symmetry, and the triangle inequality.
**Formalization:** Every metric requirement is proved for actual internal function points. -/
theorem hilbert_metric : IsMetricOn (hilbertMetric : V) hilbertCube := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply graph_isFunctionFrom
    intro p hp
    obtain ⟨f, hf, g, hg, rfl⟩ := mem_prod.mp hp
    simp only [pairFirst_kpair, pairSecond_kpair]
    exact hilbertDistance_mem hf hg
  · intro f hf g hg
    rw [metricDistance_hilbertMetric hf hg]
    exact hilbertDistance_nonnegative hf hg
  · intro f hf g hg
    rw [metricDistance_hilbertMetric hf hg]
    exact hilbertDistance_zero_iff hf hg
  · intro f hf g hg
    rw [metricDistance_hilbertMetric hf hg, metricDistance_hilbertMetric hg hf]
    exact hilbertDistance_symmetry hf hg
  · intro f hf g hg h hh
    rw [metricDistance_hilbertMetric hf hh, metricDistance_hilbertMetric hf hg,
      metricDistance_hilbertMetric hg hh]
    exact hilbertDistance_triangle hf hg hh

/-!
## Finite coordinates determine the neighborhoods

Two estimates identify the product topology. First, the weighted
distance at coordinate $n$ never exceeds the whole cube distance.
Thus a cube ball of radius $2^{-(n+1)}\varepsilon$ controls that
coordinate within $\varepsilon$.

Second, suppose the first $N$ coordinate differences are at most
$r$, and the weight at $N$ is at most $r$. Every earlier weighted
difference is at most its unweighted difference, while every later
weighted difference is at most its weight. All are therefore at
most $r$, so their supremum is at most $r$. A sufficiently small
dyadic $r$ makes this a neighborhood inside any prescribed cube ball.
-/

/-- **Source:** Jech, Chapter 4, finite-coordinate estimates for the Hilbert cube, pp.44–45.
**Statement:** A weighted coordinate distance is at most the ordinary coordinate distance.
**Proof:** The weight is at most one and the coordinate distance is nonnegative.
**Formalization:** This bound is independent of how early the coordinate is. -/
theorem hilbertCoordinateDistance_le_coordinate {f g n : V} (hf : f ∈ˢ hilbertCube)
    (hg : g ∈ˢ hilbertCube) (hn : n ∈ˢ omega) :
    hilbertCoordinateDistance f g n ⊆ˢ realDistance (value f n) (value g n) := by
  have hfn := unitInterval_subset _ (hilbertCube_coordinate hf hn)
  have hgn := unitInterval_subset _ (hilbertCube_coordinate hg hn)
  have hdR := realDistance_mem hfn hgn
  have h := realMul_mono_left_of_nonneg hdR (dyadicRadius_mem n) real_zero_one_mem.2
    (realAbs_nonnegative (realSub_mem_realSet hfn hgn)) (dyadicRadius_lt_one hn).1
  rw [realMul_one hdR, realMul_comm hdR (dyadicRadius_mem n)] at h
  exact h

/-- **Source:** Jech, Chapter 4, recovery of a coordinate from the cube metric, pp.44–45.
**Statement:** If the cube distance is below the coordinate weight times a real radius,
the ordinary coordinate distance is below that radius.
**Proof:** Bound the weighted coordinate by the supremum and cancel its positive weight.
**Formalization:** Gives the exact local modulus for coordinate projections. -/
theorem hilbertDistance_controls_coordinate {f g n e : V} (hf : f ∈ˢ hilbertCube)
    (hg : g ∈ˢ hilbertCube) (hn : n ∈ˢ omega) (he : e ∈ˢ realSet)
    (h : RealLT (hilbertDistance f g) (realMul (dyadicRadius n) e)) :
    RealLT (realDistance (value f n) (value g n)) e := by
  have hfn := unitInterval_subset _ (hilbertCube_coordinate hf hn)
  have hgn := unitInterval_subset _ (hilbertCube_coordinate hg hn)
  exact (realMul_lt_mul_left_iff (dyadicRadius_mem n) (realDistance_mem hfn hgn)
    he (dyadicRadius_pos n)).mp (RealLT.of_subset_of_lt (hilbertCoordinateDistance_le hn) h)

/-- **Source:** Jech, Chapter 4, finite-prefix control of the Hilbert-cube metric, pp.44–45.
**Statement:** If the first N coordinate distances and the weight at N are at most r,
the entire cube distance is at most r.
**Proof:** Earlier weights are at most one; later weights are at most the weight at N.
**Formalization:** The initial group of coordinates is the internal natural ordinal N. -/
theorem hilbertDistance_le_of_prefix {f g N r : V} (hf : f ∈ˢ hilbertCube)
    (hg : g ∈ˢ hilbertCube) (hN : N ∈ˢ omega) (htail : dyadicRadius N ⊆ˢ r)
    (hprefix : ∀ n, n ∈ˢ N → realDistance (value f n) (value g n) ⊆ˢ r) :
    hilbertDistance f g ⊆ˢ r := by
  apply hilbertDistance_le
  intro n hn
  rcases (ordinal_natural hn).trichotomy (ordinal_natural hN) with hnN | he | hNn
  · exact Subset.trans (hilbertCoordinateDistance_le_coordinate hf hg hn) (hprefix n hnN)
  · subst n
    exact Subset.trans (hilbertCoordinateDistance_le_weight hf hg hN) htail
  · exact Subset.trans (hilbertCoordinateDistance_le_weight hf hg hn)
      (Subset.trans (dyadicRadius_antitone hN hn ((ordinal_natural hn).subset_of_mem hNn)) htail)

/-- **Source:** Jech, Chapter 4, coordinate projection from the Hilbert cube, p.44.
**Definition:** The nth projection graph reads the value at natural coordinate n.
**Rationale:** These maps determine the product topology.
**Formalization:** The projection is an actual graph on the complete cube carrier. -/
noncomputable def hilbertProjection (n : V) : V := graph hilbertCube (fun f => value f n)

/-- **Source:** Jech, Chapter 4, internal coordinate projection, p.44.
**Statement:** Every natural projection is a function from the cube into the unit interval.
**Proof:** Each cube coordinate has the interval codomain.
**Formalization:** Supplies the exact graph-domain condition. -/
theorem hilbertProjection_isFunction {n : V} (hn : n ∈ˢ omega) :
    IsFunctionFrom (hilbertProjection n) hilbertCube (unitInterval : V) :=
  graph_isFunctionFrom (fun _ hf => hilbertCube_coordinate hf hn)

/-- **Source:** Jech, Chapter 4, exact coordinate projection value, p.44.
**Statement:** The projection graph evaluates to the named function coordinate.
**Proof:** Evaluate the graph on a cube member.
**Formalization:** Connects the projection map to internal function evaluation. -/
theorem value_hilbertProjection {f n : V} (hf : f ∈ˢ hilbertCube) :
    value (hilbertProjection n) f = value f n := value_graph_on _ _ hf

/-- **Source:** Jech, Chapter 4, Hilbert-cube topology, p.44.
**Definition:** Use the topology induced by the weighted-supremum metric on cube points.
**Rationale:** The coordinate and finite-prefix theorems identify it with the usual product topology.
**Formalization:** The open sets form an actual bounded internal family. -/
noncomputable def hilbertTopology : V := metricTopology hilbertMetric hilbertCube

/-- **Source:** Jech, Chapter 4, Hilbert-cube topology laws, p.44.
**Statement:** The stated cube open-set family is a topology on its carrier.
**Proof:** Apply the metric-topology construction to the proved cube metric.
**Formalization:** Both the carrier and topology are internal sets. -/
theorem hilbert_isTopology : IsTopologyOn (hilbertTopology : V) hilbertCube :=
  metricTopology_isTopology hilbert_metric

/-- **Source:** Jech, Chapter 4, continuity of the Hilbert-cube coordinates, pp.44–45.
**Statement:** Every natural coordinate projection is continuous into the usual unit interval.
**Proof:** A radius epsilon interval ball pulls back to a neighborhood containing
a cube ball of radius its positive coordinate weight times epsilon.
**Formalization:** Establishes continuity of the actual projection graph. -/
theorem hilbertProjection_continuous {n : V} (hn : n ∈ˢ omega) :
    IsContinuousFrom (hilbertProjection n) hilbertCube hilbertTopology (unitInterval : V) unitIntervalTopology := by
  have hp := hilbertProjection_isFunction hn
  refine ⟨hp, ?_⟩
  intro U hU
  rw [← unitIntervalMetric_topology] at hU
  apply mem_metricTopology.mpr
  refine ⟨preimage_subset hp U, ?_⟩
  intro f hf
  obtain ⟨hfH, hfU⟩ := (preimage_mem_iff hp).mp hf
  rw [value_hilbertProjection hfH] at hfU
  obtain ⟨e, he, hep, hball⟩ := (mem_metricTopology.mp hU).2 _ hfU
  refine ⟨realMul (dyadicRadius n) e, realMul_mem_realSet (dyadicRadius_mem n) he,
    realMul_pos (dyadicRadius_mem n) he (dyadicRadius_pos n) hep, ?_⟩
  intro g hg
  obtain ⟨hgH, hfg⟩ := mem_metricBall.mp hg
  rw [metricDistance_hilbertMetric hfH hgH] at hfg
  apply (preimage_mem_iff hp).mpr
  refine ⟨hgH, ?_⟩
  rw [value_hilbertProjection hgH]
  apply hball _
  refine mem_metricBall.mpr ⟨hilbertCube_coordinate hgH hn, ?_⟩
  rw [unitIntervalMetric,
    metricDistance_restricted real_metric unitInterval_subset
      (hilbertCube_coordinate hfH hn) (hilbertCube_coordinate hgH hn),
    metricDistance_realMetric (unitInterval_subset _ (hilbertCube_coordinate hfH hn))
      (unitInterval_subset _ (hilbertCube_coordinate hgH hn))]
  exact hilbertDistance_controls_coordinate hfH hgH hn he hfg

private theorem finite_coordinate_tail {P : V → V → Prop} {N : V} (hN : N ∈ˢ omega)
    (h : ∀ n, n ∈ˢ N → ∃ K, K ∈ˢ omega ∧
      ∀ m, m ∈ˢ omega → K ⊆ˢ m → P n m) :
    ∃ K, K ∈ˢ omega ∧ ∀ n, n ∈ˢ N → ∀ m, m ∈ˢ omega → K ⊆ˢ m → P n m := by
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hN
  induction k with
  | zero => exact ⟨empty, empty_mem_omega, fun n hn => (not_mem_empty n hn).elim⟩
  | succ k ih =>
    obtain ⟨K, hK, hprefix⟩ := ih (vnat_mem_omega k)
      (fun n hn => h n (mem_vsucc.mpr (Or.inl hn)))
    obtain ⟨L, hL, hlast⟩ := h (vnat k) (mem_vsucc.mpr (Or.inr rfl))
    have hmax : ∃ M, M ∈ˢ omega ∧ K ⊆ˢ M ∧ L ⊆ˢ M := by
      rcases (ordinal_natural hK).subset_total (ordinal_natural hL) with hKL | hLK
      · exact ⟨L, hL, hKL, Subset.refl _⟩
      · exact ⟨K, hK, Subset.refl _, hLK⟩
    obtain ⟨M, hM, hKM, hLM⟩ := hmax
    refine ⟨M, hM, ?_⟩
    intro n hn m hm hMm
    rcases mem_vsucc.mp hn with hn | he
    · exact hprefix n hn m hm (Subset.trans hKM hMm)
    · subst n
      exact hlast m hm (Subset.trans hLM hMm)

/-!
## Completeness by uniquely determined coordinate limits

Let a sequence of cube points be Cauchy. Each fixed coordinate is a
Cauchy sequence in $[0,1]$, by the coordinate-control estimate. The
complete interval metric gives it a unique limit. Collecting these
uniquely determined limits gives another actual cube point.

<details class="proof" markdown="1">
<summary>Why coordinate limits give convergence in the cube metric</summary>

Given $\varepsilon>0$, choose $N$ whose dyadic weight is less than
$\varepsilon$, and use that weight as a common error bound on the
first $N$ coordinates. Each of those finitely many coordinates has a
convergence tail; a finite induction gives one tail that works for
all of them. The finite-prefix estimate then bounds the full cube
distance by the weight at $N$, hence strictly below $\varepsilon$.

The coordinate-limit assignment uses uniqueness of metric limits.
It is not a choice of one element from each member of an arbitrary
countable family. The only combination of tail indices is finite.

</details>
-/

/-- **Source:** Jech, Chapter 4, interval coordinates in Hilbert-cube completeness, p.44.
**Statement:** The interval metric distance is the ordinary absolute coordinate difference.
**Proof:** Evaluate the restricted real metric on two interval members.
**Formalization:** Connects the coordinate metric graph to the existing real-distance expression. -/
theorem metricDistance_unitInterval {x y : V} (hx : x ∈ˢ unitInterval) (hy : y ∈ˢ unitInterval) :
    metricDistance (unitIntervalMetric : V) x y = realDistance x y := by
  rw [unitIntervalMetric, metricDistance_restricted real_metric unitInterval_subset hx hy,
    metricDistance_realMetric (unitInterval_subset _ hx) (unitInterval_subset _ hy)]

/-- **Source:** Jech, Chapter 4, coordinate sequences in the Hilbert cube, p.44.
**Definition:** At coordinate n, read that coordinate from every term of an internal sequence.
**Rationale:** Completeness can be checked separately in the complete interval coordinates.
**Formalization:** The resulting sequence is again an actual omega-domain graph. -/
noncomputable def hilbertCoordinateSequence (F n : V) : V :=
  graph omega (fun m => value (value F m) n)

/-- **Source:** Jech, Chapter 4, coordinate-sequence carrier, p.44.
**Statement:** Every coordinate sequence of a cube-valued sequence is interval-valued.
**Proof:** Evaluate the outer sequence and then its selected natural coordinate.
**Formalization:** Both exact function-from conditions are checked. -/
theorem hilbertCoordinateSequence_isFunction {F n : V}
    (hF : IsFunctionFrom F omega hilbertCube) (hn : n ∈ˢ omega) :
    IsFunctionFrom (hilbertCoordinateSequence F n) omega (unitInterval : V) :=
  graph_isFunctionFrom (fun _ hm => hilbertCube_coordinate (function_value_mem hF hm) hn)

/-- **Source:** Jech, Chapter 4, coordinate Cauchy sequences, p.44.
**Statement:** Each coordinate of a Cauchy cube sequence is Cauchy in the interval metric.
**Proof:** Apply the cube Cauchy condition at the positive weight times the desired coordinate radius.
**Formalization:** The coordinate-control inequality supplies the entire tail estimate. -/
theorem hilbertCoordinateSequence_cauchy {F n : V}
    (hF : IsCauchySequence hilbertMetric hilbertCube F) (hn : n ∈ˢ omega) :
    IsCauchySequence (unitIntervalMetric : V) unitInterval (hilbertCoordinateSequence F n) := by
  refine ⟨hilbertCoordinateSequence_isFunction hF.1 hn, ?_⟩
  intro e he hep
  obtain ⟨K, hK, htail⟩ := hF.2 (realMul (dyadicRadius n) e)
    (realMul_mem_realSet (dyadicRadius_mem n) he)
    (realMul_pos (dyadicRadius_mem n) he (dyadicRadius_pos n) hep)
  refine ⟨K, hK, ?_⟩
  intro i hi hKi j hj hKj
  have hiH := function_value_mem hF.1 hi
  have hjH := function_value_mem hF.1 hj
  have h := htail i hi hKi j hj hKj
  rw [metricDistance_hilbertMetric hiH hjH] at h
  rw [hilbertCoordinateSequence, value_graph_on _ _ hi, value_graph_on _ _ hj,
    metricDistance_unitInterval (hilbertCube_coordinate hiH hn) (hilbertCube_coordinate hjH hn)]
  exact hilbertDistance_controls_coordinate hiH hjH hn he h

/-- **Source:** Jech, Chapter 4, canonical cube limits, p.44.
**Definition:** The coordinate limit is the unique interval-metric limit of the coordinate sequence.
**Rationale:** Completeness will establish existence on the Cauchy-sequence domain.
**Formalization:** Reuses the limit assignment whose uniqueness was already proved for internal metrics. -/
noncomputable def hilbertCoordinateLimit (F n : V) : V :=
  metricLimit unitIntervalMetric unitInterval (hilbertCoordinateSequence F n)

/-- **Source:** Jech, Chapter 4, coordinate-limit specification, p.44.
**Statement:** Every natural coordinate sequence of a Cauchy cube sequence converges to its assigned limit.
**Proof:** Use interval completeness and the coordinate Cauchy theorem.
**Formalization:** Existence and the exact carrier membership are proved, not assumed. -/
theorem hilbertCoordinateLimit_spec {F n : V}
    (hF : IsCauchySequence hilbertMetric hilbertCube F) (hn : n ∈ˢ omega) :
    MetricConverges (unitIntervalMetric : V) unitInterval (hilbertCoordinateSequence F n)
      (hilbertCoordinateLimit F n) :=
  metricLimit_spec unitIntervalMetric_complete (hilbertCoordinateSequence_cauchy hF hn)

/-- **Source:** Jech, Chapter 4, internal limit of a Cauchy cube sequence, p.44.
**Definition:** Collect the uniquely determined interval coordinate limits in an omega-domain graph.
**Rationale:** This is the candidate limit cube point.
**Formalization:** Replacement collects a specified assignment of unique limits; no arbitrary countable choice is used. -/
noncomputable def hilbertLimit (F : V) : V := graph omega (hilbertCoordinateLimit F)

/-- **Source:** Jech, Chapter 4, cube-limit carrier membership, p.44.
**Statement:** The candidate limit of a Cauchy cube sequence belongs to the Hilbert cube.
**Proof:** Each coordinate limit belongs to the complete unit interval.
**Formalization:** Verifies the exact function-space condition for the resulting graph. -/
theorem hilbertLimit_mem {F : V} (hF : IsCauchySequence hilbertMetric hilbertCube F) :
    hilbertLimit F ∈ˢ (hilbertCube : V) :=
  mem_hilbertCube.mpr (graph_isFunctionFrom (fun _ hn => (hilbertCoordinateLimit_spec hF hn).2.1))

/-- **Source:** Jech, Chapter 4, convergence of a Cauchy sequence in the Hilbert cube, p.44.
**Statement:** Every Cauchy cube sequence converges to the graph of its coordinate limits.
**Proof:** Combine finitely many coordinate convergence tails, then use the vanishing weight bound
for all remaining coordinates.
**Formalization:** The common-tail construction is a proved finite induction on an internal natural prefix. -/
theorem hilbertLimit_converges {F : V} (hF : IsCauchySequence hilbertMetric hilbertCube F) :
    MetricConverges (hilbertMetric : V) hilbertCube F (hilbertLimit F) := by
  refine ⟨hF.1, hilbertLimit_mem hF, ?_⟩
  intro e he hep
  obtain ⟨N, hN, hNe⟩ := dyadicRadius_small he hep
  have hlocal : ∀ n, n ∈ˢ N → ∃ K, K ∈ˢ omega ∧
      ∀ m, m ∈ˢ omega → K ⊆ˢ m →
        RealLT (realDistance (value (value F m) n) (hilbertCoordinateLimit F n)) (dyadicRadius N) := by
    intro n hn
    have hnω := omega_transitive N n hN hn
    have hc := hilbertCoordinateLimit_spec hF hnω
    obtain ⟨K, hK, htail⟩ := hc.2.2 (dyadicRadius N) (dyadicRadius_mem N) (dyadicRadius_pos N)
    refine ⟨K, hK, ?_⟩
    intro m hm hKm
    have h := htail m hm hKm
    rw [hilbertCoordinateSequence, value_graph_on _ _ hm,
      metricDistance_unitInterval (hilbertCube_coordinate (function_value_mem hF.1 hm) hnω) hc.2.1] at h
    exact h
  obtain ⟨K, hK, htail⟩ := finite_coordinate_tail hN hlocal
  refine ⟨K, hK, ?_⟩
  intro m hm hKm
  have hmH := function_value_mem hF.1 hm
  rw [metricDistance_hilbertMetric hmH (hilbertLimit_mem hF)]
  apply RealLT.of_subset_of_lt _ hNe
  apply hilbertDistance_le_of_prefix hmH (hilbertLimit_mem hF) hN (Subset.refl _)
  intro n hn
  rw [hilbertLimit, value_graph_on _ _ (omega_transitive N n hN hn)]
  exact (htail n hn m hm hKm).1

/-- **Source:** Jech, Chapter 4, completeness of the Hilbert cube, p.44.
**Statement:** The weighted-supremum Hilbert-cube metric is complete.
**Proof:** Every internal Cauchy sequence converges to its specified coordinate-limit graph.
**Formalization:** The conclusion includes both the metric laws and the full internal sequence quantifier. -/
theorem hilbertMetric_complete : IsCompleteMetric (hilbertMetric : V) hilbertCube :=
  ⟨hilbert_metric, fun _ hF => ⟨hilbertLimit _, hilbertLimit_converges hF⟩⟩

/-!
## A countable dense family of finite rational descriptions

A cube point with only finitely many nonzero coordinates, all rational,
has a finite description. Form all finite sequences of rational interval
points and extend each by zeros. Their images form an at most countable
family, because finite sequences from the rational image are countable.

<details class="proof" markdown="1">
<summary>Proof that finite rational descriptions are dense</summary>

For a requested cube error, choose a natural prefix whose remaining
weights are already smaller than that error. Approximate the finitely
many coordinates in the prefix by rational interval points, and fill
all later coordinates with zero. The finite-prefix distance bound puts
the resulting point in the requested cube ball.

The finite coefficient graph is constructed by induction on its finite
length, adjoining one rational approximation at a time. This is finite
choice justified by the induction; no sequence of independent arbitrary
rational choices is postulated.

</details>
-/

/-- **Source:** Jech, Chapter 4, countable dense coordinates for the Hilbert cube, p.44.
**Definition:** Rational interval coordinates are the interval's intersection with the canonical rational image.
**Rationale:** They provide a countable collection of approximating coordinate values.
**Formalization:** This is an actual internal intersection of the two established carriers. -/
noncomputable def rationalIntervalPoints : V := inter unitInterval rationalRealImage

/-- **Source:** Jech, Chapter 4, finite rational descriptions of cube points, p.44.
**Definition:** Extend a finite coordinate graph by the real value zero at every remaining natural index.
**Rationale:** The finite graph then determines a full cube point.
**Formalization:** The extension is an actual omega-domain graph, not an external infinite sequence. -/
noncomputable def hilbertPad (s : V) : V := by
  classical
  exact graph omega (fun n => if n ∈ˢ dom s then value s n else realZero)

/-- **Source:** Jech, Chapter 4, finite-description extension, p.44.
**Statement:** Padding preserves every coordinate belonging to the original domain.
**Proof:** Evaluate the graph and the successful domain-membership branch.
**Formalization:** The natural-domain premise and the original domain membership are both explicit. -/
theorem value_hilbertPad_on {s n : V} (hn : n ∈ˢ omega) (hns : n ∈ˢ dom s) :
    value (hilbertPad s) n = value s n := by
  classical
  rw [hilbertPad, value_graph_on _ _ hn, ite_eq_left hns]

/-- **Source:** Jech, Chapter 4, finite-description extension, p.44.
**Statement:** Padding assigns zero outside the original finite domain.
**Proof:** Evaluate the unsuccessful domain-membership branch.
**Formalization:** Zero is the actual interval endpoint, rather than an external default value. -/
theorem value_hilbertPad_off {s n : V} (hn : n ∈ˢ omega) (hns : ¬ n ∈ˢ dom s) :
    value (hilbertPad s) n = realZero := by
  classical
  rw [hilbertPad, value_graph_on _ _ hn, ite_eq_right hns]

/-- **Source:** Jech, Chapter 4, cube membership of finite rational descriptions, p.44.
**Statement:** Padding a finite sequence of rational interval points gives a cube point.
**Proof:** Original values are interval points and every new value is zero.
**Formalization:** Checks the full omega-domain function-from condition for the padded graph. -/
theorem hilbertPad_mem {s : V} (hs : s ∈ˢ finiteSequences rationalIntervalPoints) :
    hilbertPad s ∈ˢ (hilbertCube : V) := by
  classical
  obtain ⟨N, _, hsN⟩ := mem_finiteSequences.mp hs
  apply mem_hilbertCube.mpr
  unfold hilbertPad
  apply graph_isFunctionFrom
  intro n _hn
  by_cases hns : n ∈ˢ dom s
  · rw [ite_eq_left hns]
    exact (mem_inter.mp (function_value_mem hsN (hsN.2.1 ▸ hns))).1
  · rw [ite_eq_right hns]
    exact unitInterval_zero_one.1

private theorem finite_rational_approximation {f e k : V} (hf : f ∈ˢ hilbertCube)
    (he : e ∈ˢ realSet) (hep : RealLT realZero e) (hk : k ∈ˢ (omega : V)) :
    ∃ s, IsFunctionFrom s k rationalIntervalPoints ∧
      ∀ n, n ∈ˢ k → RealLT (realDistance (value f n) (value s n)) e := by
  refine natural_induction (fun k => ∃ s, IsFunctionFrom s k rationalIntervalPoints ∧
    ∀ n, n ∈ˢ k → RealLT (realDistance (value f n) (value s n)) e) ?_ ?_ hk
  · refine ⟨graph empty (fun _ => realZero), graph_isFunctionFrom ?_, ?_⟩
    · intro n hn
      exact (not_mem_empty n hn).elim
    · intro n hn
      exact (not_mem_empty n hn).elim
  · intro n hn ih
    obtain ⟨s, hs, happ⟩ := ih
    obtain ⟨q, hq, hfq⟩ := unitInterval_rational_approximation (hilbertCube_coordinate hf hn) he hep
    have hseq : IsSequence s n := ⟨ordinal_natural hn, hs.1, hs.2.1⟩
    have ht := hseq.append q
    refine ⟨sequenceAppend s n q, ⟨ht.2.1, ht.2.2, ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨i, hi⟩ := mem_ran.mp ha
      rcases kpair_mem_sequenceAppend.mp hi with hi | ⟨_, rfl⟩
      · exact hs.2.2 a (mem_ran.mpr ⟨i, hi⟩)
      · exact hq
    · intro i hi
      rcases mem_vsucc.mp hi with hi | rfl
      · rw [value_sequenceAppend_of_mem hseq q hi]
        exact happ i hi
      · rwa [value_sequenceAppend_last hseq q]

/-- **Source:** Jech, Chapter 4, the countable dense set in the Hilbert cube, p.44.
**Definition:** The dense candidate is the family of all zero-padded finite rational interval sequences.
**Rationale:** Each point has a finite rational description.
**Formalization:** Replacement forms the image of the actual finite-function carrier. -/
noncomputable def hilbertRationalDense : V := image hilbertPad (finiteSequences rationalIntervalPoints)

/-- **Source:** Jech, Chapter 4, counting the dense cube family, p.44.
**Statement:** The finite rational-description family is at most countable.
**Proof:** Its finite sequences form a subset of the countable finite sequences in the rational image;
their padding image is therefore at most countable.
**Formalization:** Uses one explicit covering assignment on an internal countable carrier. -/
theorem hilbertRationalDense_countable : AtMostCountable (hilbertRationalDense : V) :=
  atMostCountable_image
    (atMostCountable_subset (Or.inr (finiteSequences_countable rationalRealImage_countable))
      (finiteSequences_mono (inter_subset_right unitInterval rationalRealImage))) hilbertPad

/-- **Source:** Jech, Chapter 4, rational approximation in the Hilbert cube, p.44.
**Statement:** Every positive cube ball contains a member with a finite rational description.
**Proof:** Approximate a sufficiently long finite prefix and set all later coordinates to zero.
**Formalization:** The finite choices are carried out by an explicit induction on the prefix length. -/
theorem hilbertRationalDense_approximation {f e : V} (hf : f ∈ˢ hilbertCube)
    (he : e ∈ˢ realSet) (hep : RealLT realZero e) :
    ∃ g, g ∈ˢ hilbertRationalDense ∧ RealLT (hilbertDistance f g) e := by
  obtain ⟨N, hN, hNe⟩ := dyadicOrdinalRadius_small he hep
  rw [dyadicOrdinalRadius_eq hN] at hNe
  obtain ⟨s, hs, happ⟩ := finite_rational_approximation hf
    (dyadicRadius_mem N) (dyadicRadius_pos N) hN
  have hsfin : s ∈ˢ finiteSequences rationalIntervalPoints :=
    mem_finiteSequences.mpr ⟨N, hN, hs⟩
  refine ⟨hilbertPad s, mem_image.mpr ⟨s, hsfin, rfl⟩, ?_⟩
  apply RealLT.of_subset_of_lt _ hNe
  apply hilbertDistance_le_of_prefix hf (hilbertPad_mem hsfin) hN (Subset.refl _)
  intro n hn
  rw [value_hilbertPad_on (omega_transitive _ _ hN hn) (hs.2.1.symm ▸ hn)]
  exact (happ n hn).1

/-- **Source:** Jech, Chapter 4, density of the finite rational cube descriptions, p.44.
**Statement:** The stated at most countable family is topologically dense in the cube.
**Proof:** A nonempty metric-open set contains a ball about one of its points;
the approximation theorem supplies a finite-description point in that ball.
**Formalization:** Verifies carrier inclusion and every nonempty-open-set intersection. -/
theorem hilbertRationalDense_dense :
    IsTopologicallyDense (hilbertTopology : V) hilbertCube hilbertRationalDense := by
  refine ⟨?_, ?_⟩
  · intro g hg
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hg
    exact hilbertPad_mem hs
  · intro U hU hne
    obtain ⟨f, hf⟩ := nonempty_iff_ne_empty.mpr hne
    obtain ⟨hUH, hlocal⟩ := mem_metricTopology.mp hU
    obtain ⟨e, he, hep, hball⟩ := hlocal f hf
    obtain ⟨g, hg, hfg⟩ := hilbertRationalDense_approximation (hUH f hf) he hep
    obtain ⟨s, hs, heq⟩ := mem_image.mp hg
    have hgH : g ∈ˢ hilbertCube := heq.symm ▸ hilbertPad_mem hs
    refine ⟨g, hball g (mem_metricBall.mpr ⟨hgH, ?_⟩), hg⟩
    rw [metricDistance_hilbertMetric (hUH f hf) hgH]
    exact hfg

/-- **Source:** Jech, Chapter 4, separability of the Hilbert cube, p.44.
**Statement:** The weighted-supremum cube metric is separable.
**Proof:** Use the actual dense family of padded finite rational sequences.
**Formalization:** Its countability and density have both been checked independently. -/
theorem hilbertMetric_separable : IsSeparableMetric (hilbertMetric : V) hilbertCube :=
  ⟨hilbert_metric, hilbertRationalDense, hilbertRationalDense_dense, hilbertRationalDense_countable⟩

/-- **Source:** Jech, Chapter 4, Polish examples after Definition 4.12, p.44.
**Statement:** The Hilbert cube is Polish.
**Proof:** Its explicitly given weighted-supremum metric is complete and separable.
**Formalization:** The coordinate-topology characterization identifies the specified topology with the usual product topology. -/
theorem hilbert_polish : IsPolishSpace (hilbertTopology : V) hilbertCube :=
  complete_separable_metric_isPolish hilbertMetric_complete hilbertMetric_separable.2

/-!
## The defining property of the product topology

The metric topology just constructed is the usual product topology:
for any topological space, a map into the cube is continuous if and
only if each of its coordinate maps is continuous. One direction
follows from continuity of the projections. In the other direction,
a sufficiently long finite prefix controls a cube neighborhood, and
the intersection of the finitely many coordinate preimages is open.

This characterization matters because Polishness is a property of
the specified topology. We have constructed a complete separable
metric for the ordinary product, rather than choosing an unrelated
topology on its underlying function set.

<details class="proof" markdown="1">
<summary>Proof of the coordinate continuity criterion</summary>

Let an open cube set contain the image of a source point. Choose a
cube ball inside that set and then a dyadic radius small enough for
the ball. Restrict each coordinate before its index to an interval
ball of that smaller radius. The inverse image of each coordinate
ball is open by the assumed coordinate continuity. Their finite
intersection contains the source point, and the finite-prefix
distance estimate sends it into the original cube ball. Such local
open neighborhoods establish continuity of the original map.

</details>
-/

/-- **Source:** Jech, Chapter 4, product topology of the Hilbert cube, pp.44–45.
**Statement:** A map into the Hilbert cube is continuous exactly when all its
natural coordinate maps are continuous into the usual unit interval.
**Proof:** Compose with the continuous projections in one direction; in the
other, use finite intersections of coordinate neighborhoods and the prefix estimate.
**Formalization:** The map, projections, compositions, and finite intersection families are actual internal graphs and sets. -/
theorem continuous_to_hilbert_iff {F X T : V} (hT : IsTopologyOn T X)
    (hF : IsFunctionFrom F X hilbertCube) :
    IsContinuousFrom F X T hilbertCube (hilbertTopology : V) ↔
      ∀ n, n ∈ˢ omega → IsContinuousFrom (compose (hilbertProjection n) F)
        X T unitInterval unitIntervalTopology := by
  constructor
  · intro hc n hn
    exact (hilbertProjection_continuous hn).comp hc
  · intro hcoordinates
    refine ⟨hF, ?_⟩
    intro U hU
    apply hT.open_of_local
    intro x hx
    obtain ⟨hxX, hfxU⟩ := (preimage_mem_iff hF).mp hx
    have hfxH := function_value_mem hF hxX
    obtain ⟨e, he, hep, hball⟩ := (mem_metricTopology.mp hU).2 _ hfxU
    obtain ⟨N, hN, hNe⟩ := dyadicRadius_small he hep
    let C := fun n : V => inverseImage (compose (hilbertProjection n) F)
      (metricBall unitIntervalMetric unitInterval (value (value F x) n) (dyadicRadius N))
    have hCopen : ∀ n, n ∈ˢ N → C n ∈ˢ T := by
      intro n hn
      have hnω := omega_transitive N n hN hn
      apply (hcoordinates n hnω).2
      rw [← unitIntervalMetric_topology]
      exact metricBall_open unitInterval_metric (hilbertCube_coordinate hfxH hnω) (dyadicRadius_mem N)
    have hxC : ∀ n, n ∈ˢ N → x ∈ˢ C n := by
      intro n hn
      have hnω := omega_transitive N n hN hn
      apply (preimage_mem_iff (hcoordinates n hnω).1).mpr
      refine ⟨hxX, ?_⟩
      rw [value_compose_from (hilbertProjection_isFunction hnω) hF hxX,
        value_hilbertProjection hfxH]
      exact metricBall_center unitInterval_metric (hilbertCube_coordinate hfxH hnω) (dyadicRadius_pos N)
    refine ⟨familyInter X (image C N),
      hT.finite_familyInter (finiteSet_image (natural_finiteSet hN) C) ?_,
      mem_familyInter.mpr ⟨hxX, ?_⟩, ?_⟩
    · intro W hW
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hW
      exact hCopen n hn
    · intro W hW
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hW
      exact hxC n hn
    · intro y hy
      obtain ⟨hyX, hyC⟩ := mem_familyInter.mp hy
      have hfyH := function_value_mem hF hyX
      apply (preimage_mem_iff hF).mpr
      refine ⟨hyX, hball _ (mem_metricBall.mpr ⟨hfyH, ?_⟩)⟩
      rw [metricDistance_hilbertMetric hfxH hfyH]
      apply RealLT.of_subset_of_lt _ hNe
      apply hilbertDistance_le_of_prefix hfxH hfyH hN (Subset.refl _)
      intro n hn
      have hnω := omega_transitive N n hN hn
      have hyCn := hyC (C n) (mem_image.mpr ⟨n, hn, rfl⟩)
      have hyball := ((preimage_mem_iff (hcoordinates n hnω).1).mp hyCn).2
      rw [value_compose_from (hilbertProjection_isFunction hnω) hF hyX,
        value_hilbertProjection hfyH] at hyball
      have hclose := (mem_metricBall.mp hyball).2
      rw [metricDistance_unitInterval (hilbertCube_coordinate hfxH hnω)
        (hilbertCube_coordinate hfyH hnω)] at hclose
      exact hclose.1

end Jech.Chapter04
