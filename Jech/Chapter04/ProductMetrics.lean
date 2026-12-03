import Jech.Chapter04.PolishEmbedding

/-!
# Finite products of metric spaces

## Adding the coordinate distances

The real plane used for the unit-circle example is a product of two
real lines. More generally, if $d$ and $e$ are metrics on $X$ and
$Y$, their sum gives a metric on the actual pair carrier $X\times Y$:
$$D((x,y),(x',y'))=d(x,x')+e(y,y').$$
Each coordinate distance is bounded by $D$. Conversely, small
distances in both coordinates give small $D$. These two estimates
identify its topology with the ordinary product topology, whose
basic open neighborhoods are products of two open sets.

Completeness and separability also pass to this finite product. A
Cauchy sequence has two Cauchy coordinate sequences, whose limits
form its limit pair. The product of two specified countable dense
sets is itself countable and dense. Only two witnesses are combined;
there is no choice of witnesses indexed by an arbitrary family.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, pair carriers in the Polish examples, p.44.
**Statement:** A product member has its first and second coordinates in the respective factors
and equals their ordered pair.
**Proof:** Decode the product membership witness and evaluate the pair accessors.
**Formalization:** The accessors refer to the established internal ordered-pair representation. -/
theorem prod_coordinates {X Y p : V} (hp : p ∈ˢ prod X Y) :
    pairFirst p ∈ˢ X ∧ pairSecond p ∈ˢ Y ∧ p = kpair (pairFirst p) (pairSecond p) := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
  rw [pairFirst_kpair, pairSecond_kpair]
  exact ⟨hx, hy, rfl⟩

/-- **Source:** Jech, Chapter 4, product metric for the Polish examples, p.44.
**Definition:** The product distance is the sum of the two coordinate distances.
**Rationale:** It both controls each coordinate and is controlled by their combined errors.
**Formalization:** Uses actual graph evaluations and the constructed real addition. -/
noncomputable def productDistance (d e p q : V) : V :=
  realAdd (metricDistance d (pairFirst p) (pairFirst q))
    (metricDistance e (pairSecond p) (pairSecond q))

/-- **Source:** Jech, Chapter 4, internal product metric, p.44.
**Definition:** The product metric is the product-distance graph on the square of the pair carrier.
**Rationale:** Its exact domain consists of pairs of points of X times Y.
**Formalization:** Replacement makes the distance assignment an internal function. -/
noncomputable def productMetric (d X e Y : V) : V :=
  graph (prod (prod X Y) (prod X Y)) (fun p => productDistance d e (pairFirst p) (pairSecond p))

/-- **Source:** Jech, Chapter 4, product metric evaluation, p.44.
**Statement:** The internal metric graph evaluates to the stated sum of coordinate distances.
**Proof:** Evaluate its graph at a carrier pair.
**Formalization:** Both product membership premises are explicit. -/
theorem metricDistance_product {d X e Y p q : V} (hp : p ∈ˢ prod X Y) (hq : q ∈ˢ prod X Y) :
    metricDistance (productMetric d X e Y) p q = productDistance d e p q := by
  rw [metricDistance, productMetric, value_graph_on _ _ (kpair_mem_prod.mpr ⟨hp, hq⟩),
    pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, coordinate bounds for product metrics, p.44.
**Statement:** Each coordinate distance is at most the product distance.
**Proof:** The other summand is nonnegative, and addition preserves order.
**Formalization:** Both bounds are inclusions of actual real cuts. -/
theorem productDistance_coordinate_bounds {d X e Y p q : V} (hd : IsMetricOn d X) (he : IsMetricOn e Y)
    (hp : p ∈ˢ prod X Y) (hq : q ∈ˢ prod X Y) :
    metricDistance d (pairFirst p) (pairFirst q) ⊆ˢ productDistance d e p q ∧
      metricDistance e (pairSecond p) (pairSecond q) ⊆ˢ productDistance d e p q := by
  obtain ⟨hpx, hpy, _⟩ := prod_coordinates hp
  obtain ⟨hqx, hqy, _⟩ := prod_coordinates hq
  constructor
  · have h := realAdd_mono (Subset.refl (metricDistance d (pairFirst p) (pairFirst q)))
      (he.nonnegative _ hpy _ hqy)
    rwa [realAdd_zero (hd.distance_mem hpx hqx)] at h
  · have h := realAdd_mono (hd.nonnegative _ hpx _ hqx)
      (Subset.refl (metricDistance e (pairSecond p) (pairSecond q)))
    rwa [realZero_add (he.distance_mem hpy hqy)] at h

/-- **Source:** Jech, Chapter 4, metric laws for finite products, p.44.
**Statement:** The sum-distance graph is a metric on the product carrier.
**Proof:** Add nonnegativity and triangle inequalities; zero sum forces both nonnegative
coordinate distances to be zero, and symmetry holds coordinatewise.
**Formalization:** All five metric laws hold for the same internal graph. -/
theorem productMetric_isMetric {d X e Y : V} (hd : IsMetricOn d X) (he : IsMetricOn e Y) :
    IsMetricOn (productMetric d X e Y) (prod X Y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply graph_isFunctionFrom
    intro w hw
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_prod.mp hw
    rw [pairFirst_kpair, pairSecond_kpair]
    exact realAdd_mem_realSet (hd.distance_mem (prod_coordinates hp).1 (prod_coordinates hq).1)
      (he.distance_mem (prod_coordinates hp).2.1 (prod_coordinates hq).2.1)
  · intro p hp q hq
    rw [metricDistance_product hp hq]
    have h := realAdd_mono (hd.nonnegative _ (prod_coordinates hp).1 _ (prod_coordinates hq).1)
      (he.nonnegative _ (prod_coordinates hp).2.1 _ (prod_coordinates hq).2.1)
    rwa [realAdd_zero real_zero_one_mem.1] at h
  · intro p hp q hq
    rw [metricDistance_product hp hq]
    constructor
    · intro hz
      have hbounds := productDistance_coordinate_bounds hd he hp hq
      rw [hz] at hbounds
      have hx := (hd.zero_iff _ (prod_coordinates hp).1 _ (prod_coordinates hq).1).mp
        (Subset.antisymm hbounds.1 (hd.nonnegative _ (prod_coordinates hp).1 _ (prod_coordinates hq).1))
      have hy := (he.zero_iff _ (prod_coordinates hp).2.1 _ (prod_coordinates hq).2.1).mp
        (Subset.antisymm hbounds.2 (he.nonnegative _ (prod_coordinates hp).2.1 _ (prod_coordinates hq).2.1))
      have hpq : kpair (pairFirst p) (pairSecond p) = kpair (pairFirst q) (pairSecond q) := by rw [hx, hy]
      exact (prod_coordinates hp).2.2.trans (hpq.trans (prod_coordinates hq).2.2.symm)
    · rintro rfl
      rw [productDistance, hd.self_distance (prod_coordinates hp).1,
        he.self_distance (prod_coordinates hp).2.1, realAdd_zero real_zero_one_mem.1]
  · intro p hp q hq
    rw [metricDistance_product hp hq, metricDistance_product hq hp, productDistance, productDistance,
      hd.symmetry _ (prod_coordinates hp).1 _ (prod_coordinates hq).1,
      he.symmetry _ (prod_coordinates hp).2.1 _ (prod_coordinates hq).2.1]
  · intro p hp q hq r hr
    rw [metricDistance_product hp hr, metricDistance_product hp hq, metricDistance_product hq hr]
    have h := realAdd_mono
      (hd.triangle _ (prod_coordinates hp).1 _ (prod_coordinates hq).1 _ (prod_coordinates hr).1)
      (he.triangle _ (prod_coordinates hp).2.1 _ (prod_coordinates hq).2.1 _ (prod_coordinates hr).2.1)
    rw [realAdd_add_add] at h
    exact h

private theorem product_sum_lt {a b r : V} (ha : a ∈ˢ realSet) (hb : b ∈ˢ realSet)
    (hr : r ∈ˢ realSet) (har : RealLT a r) (hbr : RealLT b r) :
    RealLT (realAdd a b) (realAdd r r) :=
  (realAdd_lt_add_right ha hr hb har).trans (realAdd_lt_add_left hb hr hr hbr)

/-!
## Completeness is coordinatewise

<details class="proof" markdown="1">
<summary>Proof of product completeness</summary>

Project a Cauchy sequence onto each factor. Since either coordinate
distance is at most the sum distance, both projections are Cauchy.
Choose their two limits. For a prescribed positive product error,
take a smaller positive radius whose double is below that error and
pass beyond both coordinate convergence thresholds. The sum distance
to the pair of limits is then below the prescribed error.

</details>
-/

/-- **Source:** Jech, Chapter 4, product completeness prerequisite, p.44.
**Definition:** The first coordinate sequence of an internal pair-valued sequence.
**Rationale:** Completeness can be applied separately to the two factors.
**Formalization:** Its exact domain is the internal omega. -/
noncomputable def productFirstSequence (f : V) : V := graph omega (fun n => pairFirst (value f n))

/-- **Source:** Jech, Chapter 4, product completeness prerequisite, p.44.
**Definition:** The second coordinate sequence of an internal pair-valued sequence.
**Rationale:** It carries the second component of the Cauchy information.
**Formalization:** Uses the same internal omega as the original sequence. -/
noncomputable def productSecondSequence (f : V) : V := graph omega (fun n => pairSecond (value f n))

/-- **Source:** Jech, Chapter 4, coordinate Cauchy sequences, p.44.
**Statement:** The first coordinate sequence of a product Cauchy sequence is Cauchy.
**Proof:** Its distance is bounded by the product distance on every tail.
**Formalization:** Verifies the coordinate graph's carrier and exact domain. -/
theorem productFirstSequence_cauchy {d X e Y f : V} (hd : IsMetricOn d X) (he : IsMetricOn e Y)
    (hf : IsCauchySequence (productMetric d X e Y) (prod X Y) f) :
    IsCauchySequence d X (productFirstSequence f) := by
  refine ⟨graph_isFunctionFrom (fun _ hn => (prod_coordinates (function_value_mem hf.1 hn)).1), ?_⟩
  intro r hr hrp
  obtain ⟨N, hN, htail⟩ := hf.2 r hr hrp
  refine ⟨N, hN, ?_⟩
  intro m hm hNm n hn hNn
  rw [show value (productFirstSequence f) m = pairFirst (value f m) from value_graph_on _ _ hm,
    show value (productFirstSequence f) n = pairFirst (value f n) from value_graph_on _ _ hn]
  have h := htail m hm hNm n hn hNn
  rw [metricDistance_product (function_value_mem hf.1 hm) (function_value_mem hf.1 hn)] at h
  exact RealLT.of_subset_of_lt
    (productDistance_coordinate_bounds hd he (function_value_mem hf.1 hm) (function_value_mem hf.1 hn)).1 h

/-- **Source:** Jech, Chapter 4, coordinate Cauchy sequences, p.44.
**Statement:** The second coordinate sequence of a product Cauchy sequence is Cauchy.
**Proof:** Its distance is bounded by the product distance on every tail.
**Formalization:** Proves the second coordinate graph's full Cauchy condition. -/
theorem productSecondSequence_cauchy {d X e Y f : V} (hd : IsMetricOn d X) (he : IsMetricOn e Y)
    (hf : IsCauchySequence (productMetric d X e Y) (prod X Y) f) :
    IsCauchySequence e Y (productSecondSequence f) := by
  refine ⟨graph_isFunctionFrom (fun _ hn => (prod_coordinates (function_value_mem hf.1 hn)).2.1), ?_⟩
  intro r hr hrp
  obtain ⟨N, hN, htail⟩ := hf.2 r hr hrp
  refine ⟨N, hN, ?_⟩
  intro m hm hNm n hn hNn
  rw [show value (productSecondSequence f) m = pairSecond (value f m) from value_graph_on _ _ hm,
    show value (productSecondSequence f) n = pairSecond (value f n) from value_graph_on _ _ hn]
  have h := htail m hm hNm n hn hNn
  rw [metricDistance_product (function_value_mem hf.1 hm) (function_value_mem hf.1 hn)] at h
  exact RealLT.of_subset_of_lt
    (productDistance_coordinate_bounds hd he (function_value_mem hf.1 hm) (function_value_mem hf.1 hn)).2 h

private theorem product_common_tail {N M : V} (hN : N ∈ˢ omega) (hM : M ∈ˢ omega) :
    ∃ K, K ∈ˢ omega ∧ N ⊆ˢ K ∧ M ⊆ˢ K := by
  rcases (ordinal_omega.mem hN).subset_total (ordinal_omega.mem hM) with h | h
  · exact ⟨M, hM, h, Subset.refl _⟩
  · exact ⟨N, hN, Subset.refl _, h⟩

/-- **Source:** Jech, Chapter 4, convergence in product metrics, p.44.
**Statement:** Convergence of the two coordinate sequences implies convergence to the pair of limits.
**Proof:** Pass beyond both coordinate thresholds at a radius whose double is below the requested error.
**Formalization:** Combines exactly two internal natural tail bounds. -/
theorem productMetric_converges {d X e Y f x y : V} (hd : IsMetricOn d X) (he : IsMetricOn e Y)
    (hf : IsFunctionFrom f omega (prod X Y)) (hx : MetricConverges d X (productFirstSequence f) x)
    (hy : MetricConverges e Y (productSecondSequence f) y) :
    MetricConverges (productMetric d X e Y) (prod X Y) f (kpair x y) := by
  have hxy := kpair_mem_prod.mpr ⟨hx.2.1, hy.2.1⟩
  refine ⟨hf, hxy, ?_⟩
  intro r hr hrp
  obtain ⟨s, hs, hsp, hss⟩ := real_positive_small_sum hr hrp
  obtain ⟨N, hN, hxtail⟩ := hx.2.2 s hs hsp
  obtain ⟨M, hM, hytail⟩ := hy.2.2 s hs hsp
  obtain ⟨K, hK, hNK, hMK⟩ := product_common_tail hN hM
  refine ⟨K, hK, ?_⟩
  intro n hn hKn
  have hnx := hxtail n hn (Subset.trans hNK hKn)
  have hny := hytail n hn (Subset.trans hMK hKn)
  rw [show value (productFirstSequence f) n = pairFirst (value f n) from value_graph_on _ _ hn] at hnx
  rw [show value (productSecondSequence f) n = pairSecond (value f n) from value_graph_on _ _ hn] at hny
  rw [metricDistance_product (function_value_mem hf hn) hxy, productDistance,
    pairFirst_kpair, pairSecond_kpair]
  exact (product_sum_lt (hd.distance_mem (prod_coordinates (function_value_mem hf hn)).1 hx.2.1)
    (he.distance_mem (prod_coordinates (function_value_mem hf hn)).2.1 hy.2.1) hs hnx hny).trans hss

/-- **Source:** Jech, Chapter 4, completeness of finite metric products, p.44.
**Statement:** The sum metric on a product of two complete metric spaces is complete.
**Proof:** Take limits of the two Cauchy coordinate sequences and use convergence to their pair.
**Formalization:** Completeness is proved for all actual internal Cauchy graphs. -/
theorem productMetric_complete {d X e Y : V} (hd : IsCompleteMetric d X) (he : IsCompleteMetric e Y) :
    IsCompleteMetric (productMetric d X e Y) (prod X Y) := by
  refine ⟨productMetric_isMetric hd.1 he.1, ?_⟩
  intro f hf
  obtain ⟨x, hx⟩ := hd.2 _ (productFirstSequence_cauchy hd.1 he.1 hf)
  obtain ⟨y, hy⟩ := he.2 _ (productSecondSequence_cauchy hd.1 he.1 hf)
  exact ⟨kpair x y, productMetric_converges hd.1 he.1 hf.1 hx hy⟩

/-- **Source:** Jech, Chapter 4, dense sets in metric products, p.44.
**Statement:** The product of two dense subsets is dense for the sum metric.
**Proof:** Inside a small product ball, choose one nearby center from each of the two dense sets.
**Formalization:** Density is proved directly from the open-set condition. -/
theorem productMetric_dense {d X e Y D E : V} (hd : IsMetricOn d X) (he : IsMetricOn e Y)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hE : IsTopologicallyDense (metricTopology e Y) Y E) :
    IsTopologicallyDense (metricTopology (productMetric d X e Y) (prod X Y)) (prod X Y) (prod D E) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    exact kpair_mem_prod.mpr ⟨hD.1 x hx, hE.1 y hy⟩
  · intro U hU hne
    obtain ⟨p, hpU⟩ := nonempty_iff_ne_empty.mpr hne
    have hp := (mem_metricTopology.mp hU).1 p hpU
    obtain ⟨r, hr, hrp, hball⟩ := (mem_metricTopology.mp hU).2 p hpU
    obtain ⟨s, hs, hsp, hss⟩ := real_positive_small_sum hr hrp
    obtain ⟨x, hxD, hpx⟩ := dense_center_in_ball hd hD (prod_coordinates hp).1 hs hsp
    obtain ⟨y, hyE, hpy⟩ := dense_center_in_ball he hE (prod_coordinates hp).2.1 hs hsp
    have hxy := kpair_mem_prod.mpr ⟨hD.1 x hxD, hE.1 y hyE⟩
    refine ⟨kpair x y, hball _ (mem_metricBall.mpr ⟨hxy, ?_⟩), kpair_mem_prod.mpr ⟨hxD, hyE⟩⟩
    rw [metricDistance_product hp hxy, productDistance, pairFirst_kpair, pairSecond_kpair]
    exact (product_sum_lt (hd.distance_mem (prod_coordinates hp).1 (hD.1 x hxD))
      (he.distance_mem (prod_coordinates hp).2.1 (hE.1 y hyE)) hs hpx hpy).trans hss

/-- **Source:** Jech, Chapter 4, separability of finite metric products, p.44.
**Statement:** The product of two separable metric spaces is separable for the sum metric.
**Proof:** Use the product of the given at most countable dense sets.
**Formalization:** Product countability was proved by internal natural-pair coding in Chapter 3. -/
theorem productMetric_separable {d X e Y : V} (hd : IsMetricOn d X) (he : IsMetricOn e Y)
    (hsd : IsSeparable (metricTopology d X) X) (hse : IsSeparable (metricTopology e Y) Y) :
    IsSeparable (metricTopology (productMetric d X e Y) (prod X Y)) (prod X Y) := by
  obtain ⟨D, hD, hDc⟩ := hsd
  obtain ⟨E, hE, hEc⟩ := hse
  exact ⟨prod D E, productMetric_dense hd he hD hE, atMostCountable_prod hDc hEc⟩

/-!
## The usual product topology

Open rectangles form a basis for the sum metric. A product of two
open sets contains a product-metric ball around each of its points:
take the smaller of two coordinate ball radii. Conversely, a sum-
metric ball contains the product of two sufficiently small coordinate
balls. Thus the topology used here is exactly the ordinary product
topology, not an unrelated topology on the same pair carrier.
-/

/-- **Source:** Jech, Chapter 4, ordinary product neighborhoods in the Polish examples, p.44.
**Statement:** A product of two coordinate-open sets is open for the sum metric.
**Proof:** Use the minimum of two positive local coordinate radii and the coordinate distance bounds.
**Formalization:** The rectangle is the actual internal Cartesian product. -/
theorem productMetric_rectangle_open {d X e Y A B : V} (hd : IsMetricOn d X) (he : IsMetricOn e Y)
    (hA : A ∈ˢ metricTopology d X) (hB : B ∈ˢ metricTopology e Y) :
    prod A B ∈ˢ metricTopology (productMetric d X e Y) (prod X Y) := by
  have hAX := (mem_metricTopology.mp hA).1
  have hBY := (mem_metricTopology.mp hB).1
  apply mem_metricTopology.mpr
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    exact kpair_mem_prod.mpr ⟨hAX x hx, hBY y hy⟩
  · intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    have hxy := kpair_mem_prod.mpr ⟨hAX x hx, hBY y hy⟩
    obtain ⟨r, hr, hrp, hrA⟩ := (mem_metricTopology.mp hA).2 x hx
    obtain ⟨s, hs, hsp, hsB⟩ := (mem_metricTopology.mp hB).2 y hy
    refine ⟨realMin r s, realMin_mem hr hs, realMin_pos hr hs hrp hsp, ?_⟩
    intro q hq
    obtain ⟨hqXY, hdist⟩ := mem_metricBall.mp hq
    rw [metricDistance_product hxy hqXY] at hdist
    have hbounds := productDistance_coordinate_bounds hd he hxy hqXY
    rw [pairFirst_kpair, pairSecond_kpair] at hbounds
    have hqx := hrA _ (mem_metricBall.mpr ⟨(prod_coordinates hqXY).1,
      (RealLT.of_subset_of_lt hbounds.1 hdist).of_lt_of_subset (realMin_le_left r s)⟩)
    have hqy := hsB _ (mem_metricBall.mpr ⟨(prod_coordinates hqXY).2.1,
      (RealLT.of_subset_of_lt hbounds.2 hdist).of_lt_of_subset (realMin_le_right r s)⟩)
    rw [(prod_coordinates hqXY).2.2]
    exact kpair_mem_prod.mpr ⟨hqx, hqy⟩

/-- **Source:** Jech, Chapter 4, product-topology identification, p.44.
**Statement:** Every sum-metric open neighborhood contains a coordinate-open rectangle around its point.
**Proof:** Choose two equal small positive coordinate radii whose sum is below a local product radius.
**Formalization:** Supplies the exact rectangle carrier and its inclusion in the given open set. -/
theorem productMetric_local_rectangle {d X e Y U p : V} (hd : IsMetricOn d X) (he : IsMetricOn e Y)
    (hU : U ∈ˢ metricTopology (productMetric d X e Y) (prod X Y)) (hpU : p ∈ˢ U) :
    ∃ A B, A ∈ˢ metricTopology d X ∧ B ∈ˢ metricTopology e Y ∧ p ∈ˢ prod A B ∧ prod A B ⊆ˢ U := by
  have hp := (mem_metricTopology.mp hU).1 p hpU
  obtain ⟨r, hr, hrp, hball⟩ := (mem_metricTopology.mp hU).2 p hpU
  obtain ⟨s, hs, hsp, hss⟩ := real_positive_small_sum hr hrp
  refine ⟨metricBall d X (pairFirst p) s, metricBall e Y (pairSecond p) s,
    metricBall_open hd (prod_coordinates hp).1 hs,
    metricBall_open he (prod_coordinates hp).2.1 hs, ?_, ?_⟩
  · exact mem_prod.mpr ⟨pairFirst p, metricBall_center hd (prod_coordinates hp).1 hsp,
      pairSecond p, metricBall_center he (prod_coordinates hp).2.1 hsp, (prod_coordinates hp).2.2⟩
  · intro q hq
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hq
    obtain ⟨hxX, hpx⟩ := mem_metricBall.mp hx
    obtain ⟨hyY, hpy⟩ := mem_metricBall.mp hy
    have hxy := kpair_mem_prod.mpr ⟨hxX, hyY⟩
    apply hball _ (mem_metricBall.mpr ⟨hxy, ?_⟩)
    rw [metricDistance_product hp hxy, productDistance, pairFirst_kpair, pairSecond_kpair]
    exact (product_sum_lt (hd.distance_mem (prod_coordinates hp).1 hxX)
      (he.distance_mem (prod_coordinates hp).2.1 hyY) hs hpx hpy).trans hss

/-- **Source:** Jech, Chapter 4, product topology for the Polish examples, p.44.
**Statement:** A pair-carrier subset is sum-metric open exactly when every point has a coordinate-open
rectangle contained in it.
**Proof:** Apply the local rectangle theorem in one direction and openness of rectangles in the other.
**Formalization:** This is the defining open-neighborhood characterization of the usual product topology. -/
theorem mem_productMetricTopology_iff {d X e Y U : V} (hd : IsMetricOn d X) (he : IsMetricOn e Y) :
    U ∈ˢ metricTopology (productMetric d X e Y) (prod X Y) ↔
      ∀ p, p ∈ˢ U → ∃ A B, A ∈ˢ metricTopology d X ∧ B ∈ˢ metricTopology e Y ∧
        p ∈ˢ prod A B ∧ prod A B ⊆ˢ U := by
  constructor
  · exact fun hU _ hp => productMetric_local_rectangle hd he hU hp
  · intro hlocal
    apply (metricTopology_isTopology (productMetric_isMetric hd he)).open_of_local
    intro p hp
    obtain ⟨A, B, hA, hB, hpAB, hAB⟩ := hlocal p hp
    exact ⟨prod A B, productMetric_rectangle_open hd he hA hB, hpAB, hAB⟩

end Jech.Chapter04
