import Jech.Chapter04.ProductMetrics
import Jech.Chapter04.ClosedPolishSubspaces
import Jech.Chapter04.CantorMetric
import Jech.Chapter04.RealOrdinalMultiplicationBridge
import Jech.Chapter04.RealOrdinalSignedProducts

/-!
# The real plane and the unit circle

## The examples following Definition 4.12

The real line, Baire space, Cantor space, the unit interval, and the
Hilbert cube have already been supplied with complete separable
metrics compatible with their stated topologies. The remaining
listed example is the **unit circle**.

We use its literal real-plane carrier
$$\mathbb T=\{(x,y)\in\mathbb R^2:x^2+y^2=1\}.$$
The real plane carries the sum of the two ordinary real distances.
The product-metric theorem identifies its topology with the usual
product topology and proves completeness and separability. The
circle inherits the corresponding subspace topology and restricted
metric.

To justify its closedness, we prove continuity of the defining
polynomial $x^2+y^2$. The required estimates use only the constructed
real field and its absolute value. No trigonometric parameterization,
external real universe, or unproved field structure is introduced.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, real metric and the unit-circle example, pp.40,44.
**Statement:** Absolute value preserves multiplication of real cuts.
**Proof:** Express each input as a nonnegative real or its negative, and use the proved sign laws.
**Formalization:** The equality refers to the actual cut multiplication and absolute-value definitions. -/
theorem realAbs_mul {x y : V} (hx : x ∈ˢ realSet) (hy : y ∈ˢ realSet) :
    realAbs (realMul x y) = realMul (realAbs x) (realAbs y) := by
  obtain ⟨a, ha, ha0, hxa⟩ := real_signed_nonnegative hx
  obtain ⟨b, hb, hb0, hyb⟩ := real_signed_nonnegative hy
  have hab0 := realMul_nonnegative ha hb ha0 hb0
  rcases hxa with rfl | rfl <;> rcases hyb with rfl | rfl
  · rw [realAbs_of_nonneg hab0, realAbs_of_nonneg ha0, realAbs_of_nonneg hb0]
  · rw [realMul_neg_right ha hb, realAbs_neg (realMul_mem_realSet ha hb), realAbs_neg hb,
      realAbs_of_nonneg hab0, realAbs_of_nonneg ha0, realAbs_of_nonneg hb0]
  · rw [realMul_neg_left ha hb, realAbs_neg (realMul_mem_realSet ha hb), realAbs_neg ha,
      realAbs_of_nonneg hab0, realAbs_of_nonneg ha0, realAbs_of_nonneg hb0]
  · rw [realMul_neg_left ha (realNeg_mem_realSet hb), realMul_neg_right ha hb,
      realNeg_neg (realMul_mem_realSet ha hb), realAbs_neg ha, realAbs_neg hb,
      realAbs_of_nonneg hab0, realAbs_of_nonneg ha0, realAbs_of_nonneg hb0]

/-- **Source:** Jech, Chapter 4, local bounds for real polynomial continuity, p.44.
**Statement:** The magnitude of y is at most the magnitude of x plus their distance.
**Proof:** Write y as y minus x plus x and apply the absolute-value triangle inequality.
**Formalization:** All terms are operations on the same real-cut carrier. -/
theorem realAbs_le_add_distance {x y : V} (hx : x ∈ˢ realSet) (hy : y ∈ˢ realSet) :
    realAbs y ⊆ˢ realAdd (realAbs x) (realDistance x y) := by
  have h := realAbs_triangle (realSub_mem_realSet hy hx) hx
  rw [realSub_add_cancel hy hx] at h
  change realAbs y ⊆ˢ realAdd (realDistance y x) (realAbs x) at h
  rwa [realDistance_symmetry hy hx, realAdd_comm] at h

/-- **Source:** Jech, Chapter 4, arithmetic prerequisite for the unit circle, p.44.
**Statement:** The difference of two squares in the ordinal cut field factors as the difference times the sum.
**Proof:** Distribute the two products, commute the mixed factors, and cancel the opposite terms.
**Formalization:** Every term is an operation on an internal ordinal rational cut. -/
theorem realOrdinal_square_difference {x y : V} (hx : x ∈ˢ (realOrdinalSet : V)) (hy : y ∈ˢ realOrdinalSet) :
    realOrdinalAdd (realOrdinalMul x x) (realOrdinalNeg (realOrdinalMul y y)) =
      realOrdinalMul (realOrdinalAdd x (realOrdinalNeg y)) (realOrdinalAdd x y) := by
  have hny := realOrdinalNeg_mem hy
  have hxy := realOrdinalMul_mem_realOrdinalSet hx hy
  have hnyy := realOrdinalNeg_mem (realOrdinalMul_mem_realOrdinalSet hy hy)
  symm
  rw [realOrdinalMul_add_left hx hny (realOrdinalAdd_mem hx hy), realOrdinalMul_add hx hx hy,
    realOrdinalMul_add hny hx hy, realOrdinalMul_neg_left hy hx, realOrdinalMul_neg_left hy hy,
    realOrdinalMul_comm hy hx, realOrdinalAdd_assoc,
    ← realOrdinalAdd_assoc (realOrdinalMul x y) (realOrdinalNeg (realOrdinalMul x y))
      (realOrdinalNeg (realOrdinalMul y y)), realOrdinalAdd_neg_cancel hxy, realOrdinalZero_add hnyy]

/-- **Source:** Jech, Chapter 4, arithmetic prerequisite for the unit circle, p.44.
**Statement:** The difference of two real squares factors as the difference times the sum.
**Proof:** Apply the ordinal cut identity and compare the two presentations of the real operations.
**Formalization:** The comparison is equality of actual cut values. -/
theorem real_square_difference {x y : V} (hx : x ∈ˢ realSet) (hy : y ∈ˢ realSet) :
    realSub (realMul x x) (realMul y y) = realMul (realSub x y) (realAdd x y) := by
  have hc := realOrdinalSet_eq_realSet (V := V)
  simpa only [realSub, realOrdinalAdd_eq, realOrdinalNeg_eq, realOrdinalMul_eq] using
    realOrdinal_square_difference (hc.symm ▸ hx) (hc.symm ▸ hy)

/-- **Source:** Jech, Chapter 4, real polynomial continuity, p.44.
**Statement:** The distance between squares equals the input distance times the magnitude of their sum.
**Proof:** Factor the difference of squares and distribute absolute value across multiplication.
**Formalization:** An exact estimate rather than an assumed continuity law. -/
theorem realDistance_squares {x y : V} (hx : x ∈ˢ realSet) (hy : y ∈ˢ realSet) :
    realDistance (realMul x x) (realMul y y) = realMul (realDistance x y) (realAbs (realAdd x y)) := by
  unfold realDistance
  rw [real_square_difference hx hy, realAbs_mul (realSub_mem_realSet hx hy) (realAdd_mem_realSet hx hy)]

/-!
## Why squaring is continuous

Near a fixed real $x$, restrict to $|x-y|<1$. Then
$|x+y|\leq 2|x|+1$. Factoring the difference of squares gives
$$|x^2-y^2|=|x-y|\,|x+y|
 \leq |x-y|(2|x|+1).$$
The factor $2|x|+1$ is positive. Thus, for a target error
$\varepsilon>0$, the radius
$\min\{1,\varepsilon/(2|x|+1)\}$ suffices. These explicit
bounds are useful because continuity of multiplication has not been
assumed as part of the algebraic ordered-field package.

<details class="proof" markdown="1">
<summary>Proof of the polynomial-continuity estimate</summary>

The triangle inequality bounds $|y|$ by $|x|+|x-y|$ and then
$|x+y|$ by $2|x|+|x-y|$. Under the radius-one condition this is
at most $2|x|+1$. Multiply this bound by the nonnegative distance
$|x-y|$, and use the strict quotient-radius bound. Cancellation
of the nonzero positive denominator gives the requested error.
For two coordinates, make each square error smaller than a radius
whose double is below the desired total error, and use the smaller
of the two coordinate input radii.

</details>
-/

/-- **Source:** Jech, Chapter 4, local modulus for the circle's defining polynomial, p.44.
**Statement:** Squaring has a positive local metric modulus at every real input.
**Proof:** Use min(1,epsilon/(2|x|+1)) and the factored difference-of-squares estimate.
**Formalization:** The modulus is constructed using the actual positive reciprocal and minimum. -/
theorem real_square_modulus {x e : V} (hx : x ∈ˢ realSet) (he : e ∈ˢ realSet)
    (hep : RealLT realZero e) :
    ∃ s, s ∈ˢ realSet ∧ RealLT realZero s ∧ ∀ y, y ∈ˢ realSet →
      RealLT (realDistance x y) s → RealLT (realDistance (realMul x x) (realMul y y)) e := by
  let M := realAdd (realAdd (realAbs x) (realAbs x)) realOne
  have hax := realAbs_mem_realSet hx
  have hsum := realAdd_mem_realSet hax hax
  have hM : M ∈ˢ realSet := realAdd_mem_realSet hsum real_zero_one_mem.2
  have hsum0 : realZero ⊆ˢ realAdd (realAbs x) (realAbs x) := by
    have h := realAdd_mono (realAbs_nonnegative hx) (realAbs_nonnegative hx)
    rwa [realAdd_zero real_zero_one_mem.1] at h
  have hMp : RealLT realZero M := by
    dsimp [M]
    rw [realAdd_comm]
    exact realAdd_pos_of_pos_nonneg real_zero_one_mem.2 hsum realZero_lt_one hsum0
  have hq : realDiv e M ∈ˢ realSet := realDiv_mem_realSet he hM
  have hqp : RealLT realZero (realDiv e M) :=
    realMul_pos he (realInv_mem_realSet hM) hep (realInv_pos hM hMp)
  refine ⟨realMin realOne (realDiv e M), realMin_mem real_zero_one_mem.2 hq,
    realMin_pos real_zero_one_mem.2 hq realZero_lt_one hqp, ?_⟩
  intro y hy hdist
  have hdist1 := hdist.of_lt_of_subset (realMin_le_left realOne (realDiv e M))
  have hdistq := hdist.of_lt_of_subset (realMin_le_right realOne (realDiv e M))
  have hdR := realDistance_mem hx hy
  have hfactor : realAbs (realAdd x y) ⊆ˢ M := by
    have h := Subset.trans (realAbs_triangle hx hy)
      (realAdd_mono (Subset.refl (realAbs x)) (realAbs_le_add_distance hx hy))
    rw [← realAdd_assoc] at h
    exact Subset.trans h (realAdd_mono (Subset.refl _) hdist1.1)
  have hbound := realMul_mono_left_of_nonneg hdR (realAbs_mem_realSet (realAdd_mem_realSet hx hy))
    hM (realAbs_nonnegative (realSub_mem_realSet hx hy)) hfactor
  have hstrict := realMul_lt_mul_right hdR hq hM hMp hdistq
  rw [realDiv_mul_cancel he hM (fun heq => hMp.2 heq.symm)] at hstrict
  rw [realDistance_squares hx hy]
  exact RealLT.of_subset_of_lt hbound hstrict

/-- **Source:** Jech, Chapter 4, addition estimates for the circle polynomial, p.44.
**Statement:** The distance between two sums is at most the sum of the coordinate distances.
**Proof:** Regroup their difference as the sum of two differences and use the absolute-value triangle inequality.
**Formalization:** The regrouping is an identity of the already constructed real operations. -/
theorem realDistance_add_bound {a b c d : V} (ha : a ∈ˢ realSet) (hb : b ∈ˢ realSet)
    (hc : c ∈ˢ realSet) (hd : d ∈ˢ realSet) :
    realDistance (realAdd a b) (realAdd c d) ⊆ˢ realAdd (realDistance a c) (realDistance b d) := by
  unfold realDistance realSub
  rw [realNeg_add hc hd, realAdd_add_add]
  exact realAbs_triangle (realSub_mem_realSet ha hc) (realSub_mem_realSet hb hd)

/-!
## The real plane

We now specialize the product construction to two copies of the real
line. The points are internal ordered pairs of real cuts. Although
the chosen compatible distance is $|x-x'|+|y-y'|$, its open sets
are exactly the usual unions of open rectangles. This is enough to
use it for the ordinary topology of the plane and its unit circle.
-/

/-- **Source:** Jech, Chapter 4, ambient plane for the unit-circle example, p.44.
**Definition:** The real plane is the internal Cartesian square of the constructed real carrier.
**Rationale:** Circle points have two real coordinates.
**Formalization:** Uses the established ordered-pair product representation in the same V. -/
noncomputable def realPlane : V := prod realSet realSet

/-- **Source:** Jech, Chapter 4, compatible real-plane metric, p.44.
**Definition:** The plane metric sums the two ordinary real-coordinate distances.
**Rationale:** This metric is complete and induces the usual product topology.
**Formalization:** It is the already verified internal product-metric graph. -/
noncomputable def realPlaneMetric : V := productMetric realMetric realSet realMetric realSet

/-- **Source:** Jech, Chapter 4, real-plane metric laws, p.44.
**Statement:** The chosen plane distance is an internal metric on the real-plane carrier.
**Proof:** Apply the product-metric theorem to the two real metrics.
**Formalization:** Reuses the exact metric graphs, without choosing new real operations. -/
theorem realPlane_metric : IsMetricOn (realPlaneMetric : V) realPlane :=
  productMetric_isMetric real_metric real_metric

/-- **Source:** Jech, Chapter 4, topology of the real-plane example, p.44.
**Definition:** The real-plane topology is induced by the sum metric.
**Rationale:** The rectangle characterization below identifies it with the usual product topology.
**Formalization:** The open-set family is an actual internal set. -/
noncomputable def realPlaneTopology : V := metricTopology realPlaneMetric realPlane

/-- **Source:** Jech, Chapter 4, real-plane topology, p.44.
**Statement:** The plane open-set family is a topology on the plane.
**Proof:** Apply the general metric-topology construction.
**Formalization:** Uses the proved metric on the specified carrier. -/
theorem realPlane_isTopology : IsTopologyOn (realPlaneTopology : V) realPlane :=
  metricTopology_isTopology realPlane_metric

/-- **Source:** Jech, Chapter 4, usual topology of the plane underlying the circle, p.44.
**Statement:** A plane set is open exactly when each point has an open real rectangle contained in it.
**Proof:** Specialize the product-metric rectangle criterion and identify the real metric topology.
**Formalization:** This proves compatibility with the ordinary product topology explicitly. -/
theorem mem_realPlaneTopology_iff {U : V} :
    U ∈ˢ realPlaneTopology ↔ ∀ p, p ∈ˢ U →
      ∃ A B, A ∈ˢ realTopology ∧ B ∈ˢ realTopology ∧ p ∈ˢ prod A B ∧ prod A B ⊆ˢ U := by
  have h := mem_productMetricTopology_iff (U := U) (real_metric (V := V)) (real_metric (V := V))
  rw [realMetric_topology] at h
  exact h

/-- **Source:** Jech, Chapter 4, completeness of the ambient real plane, p.44.
**Statement:** The chosen real-plane metric is complete.
**Proof:** Both real-coordinate metrics are complete.
**Formalization:** The product completeness theorem returns limits of actual pair-valued sequences. -/
theorem realPlaneMetric_complete : IsCompleteMetric (realPlaneMetric : V) realPlane :=
  productMetric_complete realMetric_complete realMetric_complete

/-- **Source:** Jech, Chapter 4, separability of the ambient real plane, p.44.
**Statement:** The real-plane topology is separable.
**Proof:** The product of the two rational dense sets is countable and dense.
**Formalization:** The finite-product proof combines only the two given counting witnesses. -/
theorem realPlane_separable : IsSeparable (realPlaneTopology : V) realPlane :=
  productMetric_separable real_metric real_metric realMetric_separable.2 realMetric_separable.2

/-- **Source:** Jech, Chapter 4, metric control of real-plane coordinates, p.44.
**Statement:** Each coordinate's ordinary real distance is at most the plane distance.
**Proof:** A nonnegative summand is at most the sum of the coordinate distances.
**Formalization:** Both endpoints are actual real-plane members. -/
theorem realPlane_coordinate_bounds {p q : V} (hp : p ∈ˢ realPlane) (hq : q ∈ˢ realPlane) :
    realDistance (pairFirst p) (pairFirst q) ⊆ˢ metricDistance realPlaneMetric p q ∧
      realDistance (pairSecond p) (pairSecond q) ⊆ˢ metricDistance realPlaneMetric p q := by
  have h := productDistance_coordinate_bounds real_metric real_metric hp hq
  rw [metricDistance_realMetric (prod_coordinates hp).1 (prod_coordinates hq).1,
    metricDistance_realMetric (prod_coordinates hp).2.1 (prod_coordinates hq).2.1,
    ← metricDistance_product hp hq] at h
  exact h

/-- **Source:** Jech, Chapter 4, polynomial defining the unit circle, p.44.
**Definition:** The squared norm of a real pair is the sum of its coordinate squares.
**Rationale:** The circle is the level set at one of this polynomial.
**Formalization:** This derived expression uses the proved internal real addition and multiplication. -/
noncomputable def planeSquaredNorm (p : V) : V :=
  realAdd (realMul (pairFirst p) (pairFirst p)) (realMul (pairSecond p) (pairSecond p))

/-- **Source:** Jech, Chapter 4, real-valued circle polynomial, p.44.
**Statement:** The squared norm of a plane point is a real cut.
**Proof:** Real multiplication and addition are closed on the real carrier.
**Formalization:** Supplies the polynomial graph's exact codomain bound. -/
theorem planeSquaredNorm_mem {p : V} (hp : p ∈ˢ realPlane) : planeSquaredNorm p ∈ˢ realSet :=
  realAdd_mem_realSet (realMul_mem_realSet (prod_coordinates hp).1 (prod_coordinates hp).1)
    (realMul_mem_realSet (prod_coordinates hp).2.1 (prod_coordinates hp).2.1)

/-- **Source:** Jech, Chapter 4, internal circle polynomial, p.44.
**Definition:** The squared-norm map is its evaluation graph on the actual plane.
**Rationale:** Continuity and closed preimages can then be applied to an internal function.
**Formalization:** The graph is obtained by the established Replacement bridge. -/
noncomputable def planeSquaredNormMap : V := graph realPlane planeSquaredNorm

/-- **Source:** Jech, Chapter 4, circle polynomial as a function, p.44.
**Statement:** The squared-norm graph maps the real plane into the real carrier.
**Proof:** Every polynomial value is real.
**Formalization:** The function has exactly the real plane as its domain. -/
theorem planeSquaredNormMap_isFunction : IsFunctionFrom (planeSquaredNormMap : V) realPlane realSet :=
  graph_isFunctionFrom (fun _ hp => planeSquaredNorm_mem hp)

/-- **Source:** Jech, Chapter 4, continuity of the circle's defining polynomial, p.44.
**Statement:** The squared-norm map is continuous from the usual real plane to the usual real line.
**Proof:** Use a local square modulus in each coordinate and add their two small errors.
**Formalization:** The metric modulus is proved from exact field and absolute-value estimates. -/
theorem planeSquaredNormMap_continuous :
    IsContinuousFrom (planeSquaredNormMap : V) realPlane realPlaneTopology realSet realTopology := by
  rw [← realMetric_topology]
  apply metric_continuous_of_modulus planeSquaredNormMap_isFunction
  intro p hp e he hep
  have hpx := (prod_coordinates hp).1
  have hpy := (prod_coordinates hp).2.1
  obtain ⟨r, hr, hrp, hrr⟩ := real_positive_small_sum he hep
  obtain ⟨s, hs, hsp, hscontrol⟩ := real_square_modulus hpx hr hrp
  obtain ⟨t, ht, htp, htcontrol⟩ := real_square_modulus hpy hr hrp
  refine ⟨realMin s t, realMin_mem hs ht, realMin_pos hs ht hsp htp, ?_⟩
  intro q hq hpq
  have hqx := (prod_coordinates hq).1
  have hqy := (prod_coordinates hq).2.1
  have hbounds := realPlane_coordinate_bounds hp hq
  have hxsmall := hscontrol _ hqx
    ((RealLT.of_subset_of_lt hbounds.1 hpq).of_lt_of_subset (realMin_le_left s t))
  have hysmall := htcontrol _ hqy
    ((RealLT.of_subset_of_lt hbounds.2 hpq).of_lt_of_subset (realMin_le_right s t))
  have hxR := realDistance_mem (realMul_mem_realSet hpx hpx) (realMul_mem_realSet hqx hqx)
  have hyR := realDistance_mem (realMul_mem_realSet hpy hpy) (realMul_mem_realSet hqy hqy)
  have hsum := (realAdd_lt_add_right hxR hr hyR hxsmall).trans (realAdd_lt_add_left hyR hr hr hysmall)
  rw [show value (planeSquaredNormMap : V) p = planeSquaredNorm p from value_graph_on _ _ hp,
    show value (planeSquaredNormMap : V) q = planeSquaredNorm q from value_graph_on _ _ hq,
    metricDistance_realMetric (planeSquaredNorm_mem hp) (planeSquaredNorm_mem hq)]
  exact RealLT.of_subset_of_lt (realDistance_add_bound
    (realMul_mem_realSet hpx hpx) (realMul_mem_realSet hpy hpy)
    (realMul_mem_realSet hqx hqx) (realMul_mem_realSet hqy hqy)) (hsum.trans hrr)

/-!
## The unit circle is Polish

The singleton $\{1\}$ is closed in the real line. Its preimage
under the continuous squared-norm map is exactly $\mathbb T$, so
the circle is a closed subset of the complete separable real plane.
Its restricted metric is therefore complete. The preceding closed-
subspace theorem supplies a countable dense set without an arbitrary
choice of a point from each open rectangle.

<details class="proof" markdown="1">
<summary>Proof of the unit-circle example</summary>

The pair $(1,0)$ lies on the circle, so the carrier is nonempty.
Closedness follows from the defining polynomial's continuity and
the closed singleton at one. Restriction of the plane metric gives
a compatible complete metric on the circle. For separability, take
the closed preimage of the circle under the already constructed
continuous Baire surjection onto the plane. Its canonical least-
successor branches form a countable dense family; their images
are countable and dense in the circle. Thus its usual subspace
topology satisfies the definition of a Polish space.

</details>
-/

/-- **Source:** Jech, Chapter 4, unit-circle example following Definition 4.12, p.44.
**Definition:** The unit circle is the set of real pairs whose coordinate squares sum to one.
**Rationale:** This is the ordinary geometric circle in the real plane.
**Formalization:** Separation gives the literal subset of the canonical real-pair carrier. -/
noncomputable def unitCircle : V := sep realPlane (fun p => planeSquaredNorm p = realOne)

/-- **Source:** Jech, Chapter 4, membership in the unit-circle example, p.44.
**Statement:** Circle membership means plane membership and the exact equation x squared plus y squared equals one.
**Proof:** Unpack the defining Separation.
**Formalization:** The equation uses the already constructed real field operations. -/
theorem mem_unitCircle {p : V} : p ∈ˢ unitCircle ↔ p ∈ˢ realPlane ∧ planeSquaredNorm p = realOne := mem_sep

/-- **Source:** Jech, Chapter 4, the unit circle as a subspace, p.44.
**Statement:** The unit circle is contained in the real plane.
**Proof:** It was separated from that carrier.
**Formalization:** Supplies the exact ambient bound used by metric restriction. -/
theorem unitCircle_subset : (unitCircle : V) ⊆ˢ realPlane := sep_subset

/-- **Source:** Jech, Chapter 4, nonemptiness of the unit-circle example, p.44.
**Statement:** The real pair (one,zero) lies on the circle.
**Proof:** One squared is one, zero squared is zero, and adding zero changes nothing.
**Formalization:** Exhibits a concrete internal pair, not an assumed point. -/
theorem unitCircle_point : kpair (realOne : V) realZero ∈ˢ unitCircle := by
  apply mem_unitCircle.mpr
  refine ⟨kpair_mem_prod.mpr ⟨real_zero_one_mem.2, real_zero_one_mem.1⟩, ?_⟩
  rw [planeSquaredNorm, pairFirst_kpair, pairSecond_kpair, realMul_one real_zero_one_mem.2,
    realMul_zero real_zero_one_mem.1, realAdd_zero real_zero_one_mem.2]

/-- **Source:** Jech, Chapter 4, closedness of the unit-circle example, p.44.
**Statement:** The unit circle is closed in the usual real-plane topology.
**Proof:** It is precisely the preimage of the closed singleton at one under the continuous squared-norm map.
**Formalization:** Proves equality between that graph preimage and the literal circle carrier. -/
theorem unitCircle_closed : IsClosed (realPlaneTopology : V) realPlane unitCircle := by
  have hsing := metricTopology_t1 (real_metric (V := V)) realOne real_zero_one_mem.2
  rw [realMetric_topology] at hsing
  have hpre := planeSquaredNormMap_continuous.closed_preimage hsing
  have heq : inverseImage (planeSquaredNormMap : V) (sing realOne) = unitCircle := by
    apply ext
    intro p
    rw [preimage_mem_iff planeSquaredNormMap_isFunction, mem_unitCircle]
    constructor
    · rintro ⟨hp, hv⟩
      rw [show value (planeSquaredNormMap : V) p = planeSquaredNorm p from value_graph_on _ _ hp] at hv
      exact ⟨hp, mem_sing.mp hv⟩
    · rintro ⟨hp, he⟩
      refine ⟨hp, ?_⟩
      rw [show value (planeSquaredNormMap : V) p = planeSquaredNorm p from value_graph_on _ _ hp]
      exact mem_sing.mpr he
  exact heq ▸ hpre

/-- **Source:** Jech, Chapter 4, topology of the unit-circle example, p.44.
**Definition:** The circle carries its usual real-plane subspace topology.
**Rationale:** This specifies the topology of the example independently of its completeness proof.
**Formalization:** It is the actual family of open plane traces on the literal circle. -/
noncomputable def unitCircleTopology : V := subspaceTopology realPlaneTopology unitCircle

/-- **Source:** Jech, Chapter 4, compatible circle metric, p.44.
**Definition:** Restrict the complete plane metric to the circle.
**Rationale:** Closedness will preserve completeness.
**Formalization:** Restriction applies to the actual distance graph on the carrier square. -/
noncomputable def unitCircleMetric : V := restrictedMetric realPlaneMetric unitCircle

/-- **Source:** Jech, Chapter 4, completeness of the unit-circle example, p.44.
**Statement:** The restricted circle metric is complete.
**Proof:** The plane metric is complete and the circle is closed.
**Formalization:** The theorem quantifies over all internal Cauchy sequences on the circle. -/
theorem unitCircleMetric_complete : IsCompleteMetric (unitCircleMetric : V) unitCircle :=
  restrictedMetric_complete realPlaneMetric_complete unitCircle_closed

/-- **Source:** Jech, Chapter 4, compatibility of the circle metric, p.44.
**Statement:** The topology induced by the circle metric is exactly its stated subspace topology.
**Proof:** Metric restriction agrees with topological restriction to a carrier subset.
**Formalization:** An equality of the two internal open-set families. -/
theorem unitCircleMetric_topology : metricTopology (unitCircleMetric : V) unitCircle = unitCircleTopology :=
  restrictedMetric_topology realPlane_metric unitCircle_subset

/-- **Source:** Jech, Chapter 4, separability of the unit-circle example, p.44.
**Statement:** The unit circle is separable in its usual subspace topology.
**Proof:** Apply the closed-subspace separability construction to the complete separable plane.
**Formalization:** Its dense set is justified by canonical closed-tree branches, without countable Choice. -/
theorem unitCircle_separable : IsSeparable (unitCircleTopology : V) unitCircle :=
  closed_subspace_separable realPlaneMetric_complete realPlane_separable unitCircle_closed

/-- **Source:** Jech, Chapter 4, unit circle among the Polish examples following Definition 4.12, p.44.
**Statement:** The ordinary unit circle with its real-plane subspace topology is Polish.
**Proof:** Its compatible restricted metric is complete and its topology is separable.
**Formalization:** Uses the literal x squared plus y squared equals one carrier in the same canonical V. -/
theorem unitCircle_polish : IsPolishSpace (unitCircleTopology : V) unitCircle :=
  closed_subspace_polish realPlaneMetric_complete realPlane_separable unitCircle_closed

/-- **Source:** Jech, Chapter 4, all listed Polish examples following Definition 4.12, p.44.
**Statement:** The real line, Baire space, Cantor space, unit interval, unit circle, and Hilbert cube are Polish.
**Proof:** Assemble the constructed compatible complete separable metric presentations for the six actual carriers.
**Formalization:** Every conjunct retains the topology already used in its chapter construction. -/
theorem polish_examples :
    IsPolishSpace (realTopology : V) realSet ∧
    IsPolishSpace (baireTopology : V) baireSpace ∧
    IsPolishSpace (cantorTopology : V) cantorSpace ∧
    IsPolishSpace (unitIntervalTopology : V) unitInterval ∧
    IsPolishSpace (unitCircleTopology : V) unitCircle ∧
    IsPolishSpace (hilbertTopology : V) hilbertCube :=
  ⟨real_polish, baire_polish, cantor_polish, unitInterval_polish, unitCircle_polish, hilbert_polish⟩

end Jech.Chapter04
