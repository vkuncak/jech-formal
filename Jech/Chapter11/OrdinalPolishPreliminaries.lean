import Jech.Chapter04.RealOrdinalPolish
import Jech.Chapter04.ClosedPolishSubspaces
import Jech.Chapter04.HomeomorphismTransport

/-!
# Compatible complete metrics in the ordinal-real presentation

A homeomorphism transports a complete metric to the original carrier
of a Polish space. Bounded Separation builds the new distance graph
from distances between the images of the endpoints. Both tail
estimates and their limits then transfer along the same bijection.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 11, Polish preliminaries, p.139.
**Definition:** Pull back an ordinal real distance graph along an internal function graph.
**Rationale:** The transported distance compares the images of two points while keeping the original carrier.
**Formalization:** Bounded Separation uses the product of the carrier square and the ordinal real carrier. -/
noncomputable def pullbackOrdinalMetric (d f X : V) : V :=
  boundedGraph (prod X X) realOrdinalSet (fun p =>
    ordinalMetricDistance d (value f (pairFirst p)) (value f (pairSecond p)))

private theorem pulled_distance_mem {d f X Y x y : V} (hd : IsRealOrdinalMetricOn d Y)
    (hf : IsFunctionFrom f X Y) (hx : x ∈ˢ X) (hy : y ∈ˢ X) :
    ordinalMetricDistance d (value f x) (value f y) ∈ˢ (realOrdinalSet : V) :=
  function_value_mem hd.function (kpair_mem_prod.mpr ⟨function_value_mem hf hx, function_value_mem hf hy⟩)

/-- **Source:** Jech, Chapter 11, compatible metric transport, p.139.
**Statement:** Transported distance is the distance between the two images.
**Proof:** Read the value of the bounded graph at the endpoint pair.
**Formalization:** The original metric's codomain bounds the transported value. -/
theorem ordinalMetricDistance_pullback {d f X Y x y : V} (hd : IsRealOrdinalMetricOn d Y)
    (hf : IsFunctionFrom f X Y) (hx : x ∈ˢ X) (hy : y ∈ˢ X) :
    ordinalMetricDistance (pullbackOrdinalMetric d f X) x y =
      ordinalMetricDistance d (value f x) (value f y) := by
  have hr : ordinalMetricDistance d (value f (pairFirst (kpair x y))) (value f (pairSecond (kpair x y))) ∈ˢ
      (realOrdinalSet : V) := by
    rw [pairFirst_kpair, pairSecond_kpair]
    exact pulled_distance_mem hd hf hx hy
  unfold ordinalMetricDistance pullbackOrdinalMetric
  rw [value_boundedGraph (kpair_mem_prod.mpr ⟨hx, hy⟩) hr, pairFirst_kpair, pairSecond_kpair]
  rfl

/-- **Source:** Jech, Chapter 11, metric presentations of Polish spaces, p.139.
**Statement:** Pulling back a native metric along an internal bijection gives a native metric.
**Proof:** Evaluate the distance graph on images. The zero condition uses injectivity and the remaining laws come from the original metric.
**Formalization:** The new graph has the exact original carrier square as domain. -/
theorem pullbackOrdinalMetric_isMetric {d f X Y : V} (hd : IsRealOrdinalMetricOn d Y)
    (hf : IsBijectionFrom f X Y) : IsRealOrdinalMetricOn (pullbackOrdinalMetric d f X) X := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply boundedGraph_isFunctionFrom
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    rw [pairFirst_kpair, pairSecond_kpair]
    exact pulled_distance_mem hd hf.1 hx hy
  · intro x hx y hy
    rw [ordinalMetricDistance_pullback hd hf.1 hx hy]
    exact hd.nonnegative _ (function_value_mem hf.1 hx) _ (function_value_mem hf.1 hy)
  · intro x hx y hy
    rw [ordinalMetricDistance_pullback hd hf.1 hx hy,
      hd.zero_iff _ (function_value_mem hf.1 hx) _ (function_value_mem hf.1 hy)]
    exact ⟨bijection_value_injective hf hx hy, fun e => congrArg (value f) e⟩
  · intro x hx y hy
    rw [ordinalMetricDistance_pullback hd hf.1 hx hy, ordinalMetricDistance_pullback hd hf.1 hy hx]
    exact hd.symmetry _ (function_value_mem hf.1 hx) _ (function_value_mem hf.1 hy)
  · intro x hx y hy z hz
    rw [ordinalMetricDistance_pullback hd hf.1 hx hz, ordinalMetricDistance_pullback hd hf.1 hx hy,
      ordinalMetricDistance_pullback hd hf.1 hy hz]
    exact hd.triangle _ (function_value_mem hf.1 hx) _ (function_value_mem hf.1 hy)
      _ (function_value_mem hf.1 hz)

/-- **Source:** Jech, Chapter 11, topology of transported metrics, p.139.
**Statement:** A transported ball is the inverse image of the ball at the image center.
**Proof:** Apply the exact distance evaluation law and the membership equation for inverse images.
**Formalization:** This is equality of actual subsets of the source carrier. -/
theorem pullbackOrdinalMetric_ball {d f X Y x e : V} (hd : IsRealOrdinalMetricOn d Y)
    (hf : IsFunctionFrom f X Y) (hx : x ∈ˢ X) :
    ordinalMetricBall (pullbackOrdinalMetric d f X) X x e =
      inverseImage f (ordinalMetricBall d Y (value f x) e) := by
  apply ext
  intro y
  constructor
  · intro hy
    obtain ⟨hyX, hlt⟩ := mem_ordinalMetricBall.mp hy
    rw [ordinalMetricDistance_pullback hd hf hx hyX] at hlt
    exact (preimage_mem_iff hf).mpr ⟨hyX, mem_ordinalMetricBall.mpr ⟨function_value_mem hf hyX, hlt⟩⟩
  · intro hy
    obtain ⟨hyX, hyB⟩ := (preimage_mem_iff hf).mp hy
    refine mem_ordinalMetricBall.mpr ⟨hyX, ?_⟩
    rw [ordinalMetricDistance_pullback hd hf hx hyX]
    exact (mem_ordinalMetricBall.mp hyB).2

/-- **Source:** Jech, Chapter 11, compatible Polish metrics, p.139.
**Statement:** The native metric pulled back along a homeomorphism induces the source topology.
**Proof:** Continuity pulls back image-centered balls. For the reverse inclusion, openness of the homeomorphism gives a target ball in the image of each source neighborhood.
**Formalization:** Both topologies are families of subsets of the original carrier. -/
theorem pullbackOrdinalMetric_topology {d f X T Y : V} (hT : IsTopologyOn T X)
    (hd : IsRealOrdinalMetricOn d Y) (hf : IsHomeomorphismFrom f X T Y (ordinalMetricTopology d Y)) :
    ordinalMetricTopology (pullbackOrdinalMetric d f X) X = T := by
  apply ext
  intro U
  constructor
  · intro hU
    obtain ⟨hUX, hloc⟩ := mem_ordinalMetricTopology.mp hU
    apply hT.open_of_local
    intro x hx
    obtain ⟨r, hr, hrp, hball⟩ := hloc x hx
    refine ⟨ordinalMetricBall (pullbackOrdinalMetric d f X) X x r, ?_, ?_, hball⟩
    · rw [pullbackOrdinalMetric_ball hd hf.1.1 (hUX x hx)]
      exact hf.2.1.2 _ (ordinalMetricBall_open hd (function_value_mem hf.1.1 (hUX x hx)) hr)
    · exact ordinalMetricBall_center (pullbackOrdinalMetric_isMetric hd hf.1) (hUX x hx) hrp
  · intro hU
    have hUX := hT.open_subset hU
    have himage := hf.open_image hT hU
    refine mem_ordinalMetricTopology.mpr ⟨hUX, ?_⟩
    intro x hx
    obtain ⟨r, hr, hrp, hball⟩ := (mem_ordinalMetricTopology.mp himage).2 (value f x)
      (mem_image.mpr ⟨x, hx, rfl⟩)
    refine ⟨r, hr, hrp, ?_⟩
    intro z hz
    rw [pullbackOrdinalMetric_ball hd hf.1.1 (hUX x hx)] at hz
    obtain ⟨hzX, hzB⟩ := (preimage_mem_iff hf.1.1).mp hz
    obtain ⟨w, hw, e⟩ := mem_image.mp (hball _ hzB)
    exact (bijection_value_injective hf.1 hzX (hUX w hw) e) ▸ hw

/-- **Source:** Jech, Chapter 11, completeness of compatible metrics, p.139.
**Statement:** Pulling back a complete native metric along an internal bijection preserves completeness.
**Proof:** Compose a Cauchy sequence with the bijection. Its target limit has a preimage, and the distance equation carries convergence back.
**Formalization:** The sequence, its composite and the inverse witness are internal. -/
theorem pullbackOrdinalMetric_complete {d f X Y : V} (hd : IsCompleteRealOrdinalMetric d Y)
    (hf : IsBijectionFrom f X Y) : IsCompleteRealOrdinalMetric (pullbackOrdinalMetric d f X) X := by
  refine ⟨pullbackOrdinalMetric_isMetric hd.1 hf, ?_⟩
  intro s hs
  have hc : IsRealOrdinalCauchySequence d Y (compose f s) := by
    refine ⟨compose_isFunctionFrom hf.1 hs.1, ?_⟩
    intro e he hep
    obtain ⟨N, hN, htail⟩ := hs.2 e he hep
    refine ⟨N, hN, ?_⟩
    intro m hm hNm n hn hNn
    rw [value_compose_from hf.1 hs.1 hm, value_compose_from hf.1 hs.1 hn]
    have ht := htail m hm hNm n hn hNn
    rw [ordinalMetricDistance_pullback hd.1 hf.1 (function_value_mem hs.1 hm) (function_value_mem hs.1 hn)] at ht
    exact ht
  obtain ⟨y, hy⟩ := hd.2 _ hc
  obtain ⟨x, hx, hxy⟩ := surjection_value_surjective ⟨hf.1, hf.2.2⟩ hy.2.1
  refine ⟨x, hs.1, hx, ?_⟩
  intro e he hep
  obtain ⟨N, hN, htail⟩ := hy.2.2 e he hep
  refine ⟨N, hN, ?_⟩
  intro n hn hNn
  rw [ordinalMetricDistance_pullback hd.1 hf.1 (function_value_mem hs.1 hn) hx, hxy]
  have ht := htail n hn hNn
  rwa [value_compose_from hf.1 hs.1 hn] at ht

/-- **Source:** Jech, Chapter 11, compatible complete Polish metric, p.139.
**Statement:** A native Polish space has a complete separable ordinal real metric on its own carrier.
**Proof:** Transport the complete target metric through the homeomorphism and use its inverse to carry the countable dense set back.
**Formalization:** The pulled distance graph lives on the stated carrier and induces exactly its original topology. -/
theorem ordinalPolish_complete_metric {T X : V} (hP : IsRealOrdinalPolishSpace T X) :
    ∃ d, IsCompleteRealOrdinalMetric d X ∧ IsSeparable (ordinalMetricTopology d X) X ∧
      ordinalMetricTopology d X = T := by
  obtain ⟨hT, Y, d, f, hd, hs, hf⟩ := hP
  have ht := pullbackOrdinalMetric_topology hT hd.1 hf
  refine ⟨pullbackOrdinalMetric d f X, pullbackOrdinalMetric_complete hd hf.1, ?_, ht⟩
  rw [ht]
  have hi := inverse_isBijectionFrom hf.1
  exact hs.continuous_image hT ⟨hi.1, hi.2.2⟩ hf.2.2

private theorem ordinal_sum_lt_sum {a b c d : V} (ha : a ∈ˢ (realOrdinalSet : V)) (hb : b ∈ˢ realOrdinalSet)
    (hc : c ∈ˢ realOrdinalSet) (hd : d ∈ˢ realOrdinalSet) (hab : CutLT a b) (hcd : CutLT c d) :
    CutLT (realOrdinalAdd a c) (realOrdinalAdd b d) := by
  have h := realOrdinalAdd_lt_add_left ha hb hc hab
  rw [realOrdinalAdd_comm c a, realOrdinalAdd_comm c b] at h
  exact h.trans (realOrdinalAdd_lt_add_left hc hd hb hcd)

private theorem ordinal_rational_small_radius {e : V} (he : e ∈ˢ (realOrdinalSet : V))
    (hep : CutLT realOrdinalZero e) :
    ∃ r, r ∈ˢ principalCutImage RationalOrdinalLT rationalOrdinalSet ∧ r ∈ˢ realOrdinalSet ∧
      CutLT realOrdinalZero r ∧ CutLT (realOrdinalAdd r r) e := by
  obtain ⟨a, _, ha, hap, hae⟩ := realOrdinal_positive_principal_below he hep
  let b := realOrdinalSub e a
  have hb : b ∈ˢ realOrdinalSet := realOrdinalSub_mem he ha
  have hb0 : CutLT realOrdinalZero b := by
    have h := realOrdinalAdd_lt_add_right_iff realOrdinalZero_mem hb ha
    rw [realOrdinalZero_add ha, realOrdinalSub_add_cancel he ha] at h
    exact h.mp hae
  have hsmall : ∃ r, r ∈ˢ principalCutImage RationalOrdinalLT rationalOrdinalSet ∧
      r ∈ˢ realOrdinalSet ∧ CutLT realOrdinalZero r ∧ CutLT r a ∧ CutLT r b := by
    rcases realOrdinal_subset_total ha hb with hab | hba
    · obtain ⟨r, hrP, hr, hr0, hra⟩ := realOrdinal_positive_principal_below ha hap
      exact ⟨r, hrP, hr, hr0, hra, hra.of_lt_of_subset hab⟩
    · obtain ⟨r, hrP, hr, hr0, hrb⟩ := realOrdinal_positive_principal_below hb hb0
      exact ⟨r, hrP, hr, hr0, hrb.of_lt_of_subset hba, hrb⟩
  obtain ⟨r, hrP, hr, hr0, hra, hrb⟩ := hsmall
  have h1 := realOrdinalAdd_lt_add_left hr ha hr hra
  have h2 := realOrdinalAdd_lt_add_left hr hb ha hrb
  have heq : realOrdinalAdd a b = e :=
    (realOrdinalAdd_comm _ _).trans (realOrdinalSub_add_cancel he ha)
  rw [realOrdinalAdd_comm r a] at h1
  rw [heq] at h2
  exact ⟨r, hrP, hr, hr0, h1.trans h2⟩

private noncomputable def positiveOrdinalRationalRadii : V :=
  sep (principalCutImage RationalOrdinalLT (rationalOrdinalSet : V)) (CutLT realOrdinalZero)

/-- **Source:** Jech, Chapter 11, countable bases of Polish spaces, p.139.
**Definition:** Use balls with centers in the given dense set and positive ordinal rational principal-cut radii.
**Rationale:** One countable family supplies all neighborhood refinements.
**Formalization:** The centers and principal-cut radii are actual internal sets. -/
noncomputable def ordinalDenseMetricBasis (d X D : V) : V :=
  image (fun p => ordinalMetricBall d X (pairFirst p) (pairSecond p))
    (prod D positiveOrdinalRationalRadii)

private theorem principal_radius_mem {e : V} (he : e ∈ˢ (positiveOrdinalRationalRadii : V)) :
    e ∈ˢ (realOrdinalSet : V) := by
  obtain ⟨q, hq, rfl⟩ := mem_image.mp (mem_sep.mp he).1
  exact rationalOrdinalReal_mem hq

/-- **Source:** Jech, Chapter 11, countable bases of metric spaces, p.139.
**Statement:** Balls in the native rational-radius family form a basis when the centers are dense.
**Proof:** Inside an open neighborhood choose a positive rational radius whose double is smaller than the neighborhood radius. A dense center this close to the point gives an included ball by the triangle inequality.
**Formalization:** The proof uses only ordinal real cut radii and graph-valued distances. -/
theorem ordinalDenseMetricBasis_isBasis {d X D : V} (hd : IsRealOrdinalMetricOn d X)
    (hD : IsTopologicallyDense (ordinalMetricTopology d X) X D) :
    IsBasisOn (ordinalDenseMetricBasis d X D) (ordinalMetricTopology d X) X := by
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hU
    obtain ⟨x, hx, e, he, rfl⟩ := mem_prod.mp hp
    rw [pairFirst_kpair, pairSecond_kpair]
    exact ordinalMetricBall_open hd (hD.1 x hx) (principal_radius_mem he)
  · intro U hU
    obtain ⟨p, _, rfl⟩ := mem_image.mp hU
    exact mem_power.mpr sep_subset
  · intro U hU x hx
    obtain ⟨hUX, hlocal⟩ := mem_ordinalMetricTopology.mp hU
    have hxX := hUX x hx
    obtain ⟨e, he, hep, heU⟩ := hlocal x hx
    obtain ⟨r, hrP, hr, hrp, hrs⟩ := ordinal_rational_small_radius he hep
    have hxB := ordinalMetricBall_center hd hxX hrp
    have hne : ordinalMetricBall d X x r ≠ empty := ne_empty_of_mem hxB
    obtain ⟨y, hyB, hyD⟩ := hD.2 _ (ordinalMetricBall_open hd hxX hr) hne
    obtain ⟨hyX, hxy⟩ := mem_ordinalMetricBall.mp hyB
    have hyx : x ∈ˢ ordinalMetricBall d X y r := mem_ordinalMetricBall.mpr
      ⟨hxX, (hd.symmetry x hxX y hyX) ▸ hxy⟩
    have hrBound : r ∈ˢ positiveOrdinalRationalRadii := mem_sep.mpr ⟨hrP, hrp⟩
    refine ⟨ordinalMetricBall d X y r, mem_image.mpr ⟨kpair y r, kpair_mem_prod.mpr ⟨hyD, hrBound⟩, ?_⟩,
      hyx, ?_⟩
    · rw [pairFirst_kpair, pairSecond_kpair]
    intro z hz
    obtain ⟨hzX, hyz⟩ := mem_ordinalMetricBall.mp hz
    have hxyR : ordinalMetricDistance d x y ∈ˢ (realOrdinalSet : V) :=
      function_value_mem hd.function (kpair_mem_prod.mpr ⟨hxX, hyX⟩)
    have hyzR : ordinalMetricDistance d y z ∈ˢ (realOrdinalSet : V) :=
      function_value_mem hd.function (kpair_mem_prod.mpr ⟨hyX, hzX⟩)
    have hsmall := ordinal_sum_lt_sum hxyR hr hyzR hr hxy hyz
    have hdist := CutLT.of_subset_of_lt (hd.triangle x hxX y hyX z hzX) (hsmall.trans hrs)
    exact heU z (mem_ordinalMetricBall.mpr ⟨hzX, hdist⟩)

/-- **Source:** Jech, Chapter 11, countability of metric bases, p.139.
**Statement:** The native rational-radius basis is at most countable when its centers are.
**Proof:** The parameter set is the product of the centers and a subset of the at most countable principal rational cuts.
**Formalization:** Bounded parameter sets give a countable internal image. -/
theorem ordinalDenseMetricBasis_atMostCountable {d X D : V} (hD : AtMostCountable D) :
    AtMostCountable (ordinalDenseMetricBasis d X D) :=
  atMostCountable_image
    (atMostCountable_prod hD (atMostCountable_subset rationalOrdinalPrincipalCuts_atMostCountable sep_subset)) _

/-- **Source:** Jech, Chapter 11, Polish countable bases, p.139.
**Statement:** A native Polish space is second countable.
**Proof:** Put the compatible metric on the original carrier and use the basis of rational-radius balls around a countable dense set.
**Formalization:** The distance graph, the ball family and its indexing data are internal. -/
theorem ordinalPolish_secondCountable {T X : V} (hP : IsRealOrdinalPolishSpace T X) : IsSecondCountable T X := by
  obtain ⟨d, hd, hs, ht⟩ := ordinalPolish_complete_metric hP
  obtain ⟨D, hD, hc⟩ := hs
  rw [← ht]
  exact ⟨ordinalDenseMetricBasis d X D, ordinalDenseMetricBasis_isBasis hd.1 hD, ordinalDenseMetricBasis_atMostCountable hc⟩

private theorem ordinal_distance_positive {d X x y : V} (hd : IsRealOrdinalMetricOn d X)
    (hx : x ∈ˢ X) (hy : y ∈ˢ X) (hne : x ≠ y) :
    CutLT realOrdinalZero (ordinalMetricDistance d x y) :=
  ⟨hd.nonnegative x hx y hy, fun e => hne ((hd.zero_iff x hx y hy).mp e.symm)⟩

private theorem ordinalMetricTopology_t1 {d X : V} (hd : IsRealOrdinalMetricOn d X) :
    IsT1Space (ordinalMetricTopology d X) X := by
  intro x hx
  refine ⟨?_, mem_ordinalMetricTopology.mpr ⟨relativeComplement_subset X (sing x), ?_⟩⟩
  · intro y hy
    exact (mem_sing.mp hy).symm ▸ hx
  · intro y hy
    obtain ⟨hyX, hyn⟩ := mem_diff.mp hy
    have hne : y ≠ x := fun e => hyn (mem_sing.mpr e)
    have hdR : ordinalMetricDistance d y x ∈ˢ (realOrdinalSet : V) :=
      function_value_mem hd.function (kpair_mem_prod.mpr ⟨hyX, hx⟩)
    refine ⟨ordinalMetricDistance d y x, hdR, ordinal_distance_positive hd hyX hx hne, ?_⟩
    intro z hz
    obtain ⟨hzX, hzy⟩ := mem_ordinalMetricBall.mp hz
    refine mem_diff.mpr ⟨hzX, ?_⟩
    intro h
    obtain rfl := mem_sing.mp h
    exact hzy.2 rfl

private theorem ordinalMetricTopology_hausdorff {d X : V} (hd : IsRealOrdinalMetricOn d X) :
    IsHausdorffSpace (ordinalMetricTopology d X) X := by
  intro x hx y hy hne
  have hdR : ordinalMetricDistance d x y ∈ˢ (realOrdinalSet : V) :=
    function_value_mem hd.function (kpair_mem_prod.mpr ⟨hx, hy⟩)
  obtain ⟨r, _, hr, hrp, hrr⟩ := ordinal_rational_small_radius hdR (ordinal_distance_positive hd hx hy hne)
  refine ⟨ordinalMetricBall d X x r, ordinalMetricBall d X y r,
    ordinalMetricBall_open hd hx hr, ordinalMetricBall_open hd hy hr,
    ordinalMetricBall_center hd hx hrp, ordinalMetricBall_center hd hy hrp, ?_⟩
  apply eq_empty
  intro z hz
  obtain ⟨hzX, hxz⟩ := mem_ordinalMetricBall.mp (mem_inter.mp hz).1
  have hyz := (mem_ordinalMetricBall.mp (mem_inter.mp hz).2).2
  have hzy : CutLT (ordinalMetricDistance d z y) r := (hd.symmetry y hy z hzX) ▸ hyz
  have hxzR : ordinalMetricDistance d x z ∈ˢ (realOrdinalSet : V) :=
    function_value_mem hd.function (kpair_mem_prod.mpr ⟨hx, hzX⟩)
  have hzyR : ordinalMetricDistance d z y ∈ˢ (realOrdinalSet : V) :=
    function_value_mem hd.function (kpair_mem_prod.mpr ⟨hzX, hy⟩)
  have hsum := ordinal_sum_lt_sum hxzR hr hzyR hr hxz hzy
  exact (CutLT.of_subset_of_lt (hd.triangle x hx z hzX y hy) (hsum.trans hrr)).2 rfl

/-- **Source:** Jech, Chapter 11, separation of Polish spaces, p.139.
**Statement:** Singletons in a native Polish space are closed.
**Proof:** Transport its complete metric to the original topology and use the punctured ball at each other point.
**Formalization:** The separating radii are native real cuts read from the metric graph. -/
theorem ordinalPolish_t1 {T X : V} (hP : IsRealOrdinalPolishSpace T X) : IsT1Space T X := by
  obtain ⟨d, hd, _, ht⟩ := ordinalPolish_complete_metric hP
  exact ht ▸ ordinalMetricTopology_t1 hd.1

/-- **Source:** Jech, Chapter 11, Hausdorff Polish spaces, p.139.
**Statement:** A native Polish space is Hausdorff.
**Proof:** In its compatible metric, choose a positive radius whose double is smaller than the distance between two distinct points. The resulting balls are disjoint by the triangle inequality.
**Formalization:** The neighborhoods are actual subsets in the original topology. -/
theorem ordinalPolish_hausdorff {T X : V} (hP : IsRealOrdinalPolishSpace T X) : IsHausdorffSpace T X := by
  obtain ⟨d, hd, _, ht⟩ := ordinalPolish_complete_metric hP
  exact ht ▸ ordinalMetricTopology_hausdorff hd.1

end Jech.Chapter11
