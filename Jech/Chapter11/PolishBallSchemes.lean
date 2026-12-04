import Jech.Chapter11.PolishPreliminaries
import Jech.Chapter04.PolishBaireImage
import Jech.Chapter04.DyadicOrdinalRadiiBridge

/-!
# A metric prefix scheme for Lemma 11.1

Label each nonempty finite sequence by a closed ball and its open companion.
Both root regions are the whole space. The open companions cover their
parent's open region, and each closed child lies inside that region. Thus the
closed balls are nested and their diameters shrink. The unique intersection
along a branch gives the continuous surjection from Baire space.

In the printed (11.1)(ii), the parent being covered is itself a closed ball.
For a fixed arbitrary metric that demand together with (i) and (iii) is too
strong. The three clauses force nesting: for a point in a descendant ball,
keep following children that cover it, and their centers converge to the
point from inside every closed ancestor. In the Euclidean plane a smaller
contained disk meets the boundary of its positive-radius parent in at most
one point. A countable family of such disks cannot cover that boundary.
The open companions give the required surjectivity without imposing that
closed-ball cover condition on the metric.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, the finite closed-ball scheme in (11.1), p. 139.
**Definition:** Read the ball parameter of a nonempty finite prefix by extending the prefix by zeros.
**Rationale:** Its parameter depends only on its finitely many coordinates.
**Formalization:** Both the zero extension and the preceding length are actual internal sets. -/
noncomputable def polishPrefixParameter (d X D q s : V) : V :=
  baireImageParameter d X D q (baireExtend s empty) (sUnion (dom s))

/-- **Source:** Jech, the finite closed-ball scheme in (11.1), p. 139.
**Definition:** The open region at the root is the whole space and at each nonempty prefix is the open ball of its parameter.
**Rationale:** The open regions admit the countable local refinement used for surjectivity.
**Formalization:** A single graph over the actual finite natural sequences stores all the regions. -/
noncomputable def polishOpenBallScheme (d X D q : V) : V := by
  classical
  exact graph (finiteSequences omega) (fun s => if s = empty then X else
    parameterBall d X (polishPrefixParameter d X D q s))

/-- **Source:** Jech, the finite closed-ball scheme in (11.1), p. 139.
**Definition:** The closed region at the root is the whole space and at each nonempty prefix is the closed ball of its parameter.
**Rationale:** Completeness supplies an intersection point for the shrinking closed regions along a branch.
**Formalization:** All the closed regions are stored in one internal graph. -/
noncomputable def polishClosedBallScheme (d X D q : V) : V := by
  classical
  exact graph (finiteSequences omega) (fun s => if s = empty then X else
    parameterClosedBall d X (polishPrefixParameter d X D q s))

private theorem prefixParameter_eq {d X D q s f n : V}
    (hn : n ∈ˢ (omega : V)) (hs : IsFunctionFrom s (vsucc n) omega)
    (hf : f ∈ˢ (baireSpace : V)) (hsf : s ⊆ˢ f) :
    polishPrefixParameter d X D q s = baireImageParameter d X D q f n := by
  classical
  rw [polishPrefixParameter, hs.2.1, (ordinal_natural hn).union_succ]
  apply baireImageParameter_prefix d X D q hn
  intro i hi
  have hiω := ordinal_omega.transitive _ _ (vsucc_mem_omega hn) hi
  rw [baireExtend_value _ _ hiω, ite_eq_left (hs.2.1.symm ▸ hi)]
  exact ((function_subset_iff hs.1 (mem_baireSpace.mp hf).1).mp hsf).2 i (hs.2.1.symm ▸ hi)

private theorem eq_empty_of_functionOn_empty {s : V} (hs : IsFunctionFrom s empty omega) : s = empty := by
  apply eq_empty
  intro p hp
  obtain ⟨i, y, rfl⟩ := hs.1.1 _ hp
  exact not_mem_empty _ (hs.2.1 ▸ mem_dom.mpr ⟨y, hp⟩)

private theorem nonempty_of_functionOn_succ {s n : V} (hs : IsFunctionFrom s (vsucc n) (omega : V)) :
    s ≠ empty := by
  intro he
  have hpair := pair_value_mem hs.1 (hs.2.1.symm ▸ self_mem_vsucc n)
  exact not_mem_empty _ (he ▸ hpair)

private theorem append_function {s n k : V} (hn : n ∈ˢ (omega : V))
    (hs : IsFunctionFrom s n omega) (hk : k ∈ˢ (omega : V)) :
    IsFunctionFrom (sequenceAppend s n k) (vsucc n) omega := by
  have hs' : IsSequence s n := ⟨ordinal_natural hn, hs.1, hs.2.1⟩
  refine ⟨(hs'.append k).2.1, (hs'.append k).2.2, ?_⟩
  intro y hy
  obtain ⟨i, hi⟩ := mem_ran.mp hy
  rcases kpair_mem_sequenceAppend.mp hi with hp | ⟨_, rfl⟩
  · exact hs.2.2 _ (mem_ran.mpr ⟨i, hp⟩)
  · exact hk

private theorem openScheme_value {d X D q s : V} (hs : s ∈ˢ finiteSequences (omega : V)) :
    value (polishOpenBallScheme d X D q) s = (by
      classical
      exact if s = empty then X else parameterBall d X (polishPrefixParameter d X D q s)) :=
  value_graph_on _ _ hs

private theorem closedScheme_value {d X D q s : V} (hs : s ∈ˢ finiteSequences (omega : V)) :
    value (polishClosedBallScheme d X D q) s = (by
      classical
      exact if s = empty then X else parameterClosedBall d X (polishPrefixParameter d X D q s)) :=
  value_graph_on _ _ hs

/-- **Source:** Jech, the root region preceding (11.1), p. 139.
**Statement:** The root's two regions are the whole metric carrier.
**Proof:** Evaluate the scheme graphs at the empty sequence.
**Formalization:** No diameter bound is imposed at the root. -/
theorem polishBallScheme_root (d X D q : V) :
    value (polishClosedBallScheme d X D q) empty = X ∧ value (polishOpenBallScheme d X D q) empty = X := by
  classical
  constructor
  · rw [closedScheme_value empty_mem_finiteSequences_omega, ite_eq_left rfl]
  · rw [openScheme_value empty_mem_finiteSequences_omega, ite_eq_left rfl]

/-- **Source:** Jech, the reciprocal length bound in (11.1)(i), p. 139.
**Definition:** The reciprocal cut at positive length is the principal cut of the reduced fraction with numerator one and that ordinal denominator.
**Rationale:** This expresses `1/n` directly as an internal cut.
**Formalization:** The diameter theorem only uses the function at nonzero finite lengths. -/
noncomputable def polishReciprocalLength (n : V) : V :=
  rationalOrdinalReal (kpair (sumLeft (vsucc empty)) n)

private theorem prefixDenominator_bound {n : V} (hn : n ∈ˢ (omega : V)) :
    vsucc n ⊆ˢ dyadicOrdinalDenominator n := by
  apply natural_induction (fun n => vsucc n ⊆ˢ dyadicOrdinalDenominator n) ?_ ?_ hn
  · have hd := ordinal_natural (dyadicOrdinalDenominator_mem (V := V) empty_mem_omega)
    exact hd.succ_subset_iff.mpr (hd.transitive _ _ (one_mem_dyadicOrdinalDenominator empty_mem_omega) (self_mem_vsucc empty))
  · intro n hn ih
    let a := dyadicOrdinalDenominator n
    have ha := ordinal_natural (dyadicOrdinalDenominator_mem hn)
    have hp : a ≠ empty := ne_empty_of_mem (one_mem_dyadicOrdinalDenominator hn)
    have he : dyadicOrdinalDenominator (vsucc n) = ordinalAdd a a := by
      unfold dyadicOrdinalDenominator
      rw [ordinalPower_succ _ (ordinal_natural hn).succ]
      change ordinalMul a (vsucc (vsucc empty)) = ordinalAdd a a
      rw [ordinalMul_succ _ ordinal_empty.succ, ordinalMul_one ha]
    rw [he]
    have hlt := ordinalAdd_lt_of_ne_zero ha ha hp
    apply (ordinal_add ha ha).succ_subset_iff.mpr
    rcases ((ordinal_natural hn).succ.subset_iff ha).mp ih with h | h
    · exact h.symm ▸ hlt
    · exact (ordinal_add ha ha).transitive _ _ hlt h

private theorem reciprocalLength_antitone {m n : V} (hm : m ∈ˢ (omega : V))
    (hn : n ∈ˢ (omega : V)) (hm0 : m ≠ empty) (hn0 : n ≠ empty) (hmn : m ⊆ˢ n) :
    polishReciprocalLength n ⊆ˢ polishReciprocalLength m := by
  rcases ((ordinal_natural hm).subset_iff (ordinal_natural hn)).mp hmn with rfl | h
  · exact Subset.refl _
  · have intMem (k : V) (hk : k ∈ˢ (omega : V)) : sumLeft k ∈ˢ integerSet :=
      mem_cardinalSumCarrier.mpr (Or.inl ⟨k, hk, rfl⟩)
    have fractionMem {k : V} (hk : k ∈ˢ (omega : V)) (hk0 : k ≠ empty) :
        kpair (sumLeft (vsucc empty)) k ∈ˢ rationalOrdinalSet := by
      refine kpair_mem_rationalOrdinalSet.mpr ⟨intMem _ (vsucc_mem_omega empty_mem_omega), hk, hk0, ?_⟩
      intro j hj hjd _
      rw [integerAbsoluteOrdinal_left] at hjd
      exact finiteOrdinalDivides_one hj hjd
    have hrat : RationalOrdinalLT (kpair (sumLeft (vsucc empty)) n) (kpair (sumLeft (vsucc empty)) m) := by
      unfold RationalOrdinalLT
      simp only [pairFirst_kpair, pairSecond_kpair, integerOrdinalOne_mul (intMem _ hm),
        integerOrdinalOne_mul (intMem _ hn), IntegerOrdinalLT,
        (integerOrdinalParts_left _).1, (integerOrdinalParts_left _).2, ordinalAdd_zero]
      exact h
    exact ((principalCut_order_iff rationalOrdinalLT_linearOrder (fractionMem hn hn0) (fractionMem hm hm0)).mp hrat).1

private theorem dyadicRadius_le_reciprocalLength {n : V} (hn : n ∈ˢ (omega : V)) :
    dyadicRadius n ⊆ˢ polishReciprocalLength (vsucc n) := by
  rw [← dyadicOrdinalRadius_eq hn]
  exact reciprocalLength_antitone (vsucc_mem_omega hn) (dyadicOrdinalDenominator_mem hn)
    (vsucc_ne_empty n) (ne_empty_of_mem (one_mem_dyadicOrdinalDenominator hn)) (prefixDenominator_bound hn)

private theorem reciprocalLengths_small_tail {e : V} (he : e ∈ˢ (realSet : V)) (hep : RealLT realZero e) :
    ∃ M, M ∈ˢ (omega : V) ∧ ∀ n, n ∈ˢ (omega : V) → M ⊆ˢ n →
      RealLT (polishReciprocalLength (vsucc n)) e := by
  obtain ⟨k, hk, hsmall⟩ := dyadicOrdinalRadius_small he hep
  let M := dyadicOrdinalDenominator k
  have hM := dyadicOrdinalDenominator_mem hk
  refine ⟨M, hM, ?_⟩
  intro n hn hMn
  have hsub := reciprocalLength_antitone hM (vsucc_mem_omega hn)
    (ne_empty_of_mem (one_mem_dyadicOrdinalDenominator hk)) (vsucc_ne_empty n)
    (Subset.trans hMn (fun _ hi => mem_vsucc.mpr (Or.inl hi)))
  exact RealLT.of_subset_of_lt hsub hsmall

section Metric

variable {d X D q : V}

private theorem prefixParameter_valid (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D) (hX : ∃ x, x ∈ˢ X)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) {s n : V}
    (hn : n ∈ˢ (omega : V)) (hs : IsFunctionFrom s (vsucc n) omega) :
    polishPrefixParameter d X D q s ∈ˢ metricBallParameters D ∧
      RealLT (realAdd (pairSecond (polishPrefixParameter d X D q s))
        (pairSecond (polishPrefixParameter d X D q s))) (dyadicRadius n) := by
  have hfin := mem_finiteSequences.mpr ⟨vsucc n, vsucc_mem_omega hn, hs⟩
  rw [prefixParameter_eq hn hs (baireExtend_mem hfin empty_mem_omega)
    (subset_baireExtend hfin empty_mem_omega)]
  exact baireImageParameter_spec hd hD hX hq _ hn

/-- **Source:** Jech, (11.1)(i), p. 139.
**Statement:** Each positive-length closed region is a closed ball whose pairwise distances lie below the dyadic scale at its preceding length.
**Proof:** The doubled radius satisfies the bound and controls every distance in the closed ball.
**Formalization:** The diameter statement is expressed as a bound on all internal pairs of points. -/
theorem polishBallScheme_closed_dyadic (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D) (hX : ∃ x, x ∈ˢ X)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) {s n : V}
    (hn : n ∈ˢ (omega : V)) (hs : IsFunctionFrom s (vsucc n) omega) :
    let p := polishPrefixParameter d X D q s
    value (polishClosedBallScheme d X D q) s = parameterClosedBall d X p ∧
      ∀ x, x ∈ˢ value (polishClosedBallScheme d X D q) s →
        ∀ y, y ∈ˢ value (polishClosedBallScheme d X D q) s → RealLT (metricDistance d x y) (dyadicRadius n) := by
  classical
  have he := closedScheme_value (d := d) (X := X) (D := D) (q := q)
    (mem_finiteSequences.mpr ⟨_, vsucc_mem_omega hn, hs⟩)
  rw [ite_eq_right (nonempty_of_functionOn_succ hs)] at he
  refine ⟨he, ?_⟩
  intro x hx y hy
  rw [he] at hx hy
  have hp := prefixParameter_valid hd hD hX hq hn hs
  exact RealLT.of_subset_of_lt (closedMetricBall_pair_bound hd (hD.1 _ (metricBallParameters_spec hp.1).1) hx hy) hp.2

/-- **Source:** Jech, the diameter bound in (11.1)(i), p. 139.
**Statement:** At positive length the closed region has diameter bounded by the reciprocal of that length.
**Proof:** The diameter is below the dyadic bound, whose power denominator is at least the length.
**Formalization:** The point distances, dyadic bound, and reciprocal are actual cuts. -/
theorem polishBallScheme_diameter (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D) (hX : ∃ x, x ∈ˢ X)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) {s n x y : V}
    (hn : n ∈ˢ (omega : V)) (hs : IsFunctionFrom s (vsucc n) omega)
    (hx : x ∈ˢ value (polishClosedBallScheme d X D q) s)
    (hy : y ∈ˢ value (polishClosedBallScheme d X D q) s) :
    metricDistance d x y ⊆ˢ polishReciprocalLength (vsucc n) :=
  Subset.trans ((polishBallScheme_closed_dyadic hd hD hX hq hn hs).2 x hx y hy).1
    (dyadicRadius_le_reciprocalLength hn)

private theorem openScheme_open (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D) (hX : ∃ x, x ∈ˢ X)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) {s : V}
    (hs : s ∈ˢ finiteSequences (omega : V)) : value (polishOpenBallScheme d X D q) s ∈ˢ metricTopology d X := by
  classical
  obtain ⟨n, hn, hsn⟩ := mem_finiteSequences.mp hs
  rw [openScheme_value hs]
  by_cases hz : n = empty
  · rw [ite_eq_left (eq_empty_of_functionOn_empty (hz ▸ hsn))]
    exact (metricTopology_isTopology hd).whole_mem
  · obtain ⟨m, hm, rfl⟩ := natural_is_successor hn hz
    rw [ite_eq_right (nonempty_of_functionOn_succ hsn)]
    have hp := metricBallParameters_spec (prefixParameter_valid hd hD hX hq hm hsn).1
    exact metricBall_open hd (hD.1 _ hp.1) hp.2.1

private theorem prefixParameter_append {s n k : V} (hn : n ∈ˢ (omega : V))
    (hs : IsFunctionFrom s n omega) (hk : k ∈ˢ (omega : V)) :
    polishPrefixParameter d X D q (sequenceAppend s n k) =
      metricBallCoverValue d X D (value (polishOpenBallScheme d X D q) s) (dyadicRadius n) q k := by
  classical
  let t := sequenceAppend s n k
  let f := baireExtend t empty
  have ht := append_function hn hs hk
  have htF := mem_finiteSequences.mpr ⟨_, vsucc_mem_omega hn, ht⟩
  have hf := baireExtend_mem htF empty_mem_omega
  have htf := subset_baireExtend htF empty_mem_omega
  have hsn : s ∈ˢ finiteSequences (omega : V) := mem_finiteSequences.mpr ⟨n, hn, hs⟩
  have hsf : s ⊆ˢ f := Subset.trans (fun _ hx => mem_binUnion.mpr (Or.inl hx)) htf
  have hval : value f n = k := by
    have he := ((function_subset_iff ht.1 (mem_baireSpace.mp hf).1).mp htf).2 n
      (ht.2.1.symm ▸ self_mem_vsucc n)
    exact he.symm.trans (value_sequenceAppend_last ⟨ordinal_natural hn, hs.1, hs.2.1⟩ k)
  change polishPrefixParameter d X D q t = _
  rw [prefixParameter_eq hn ht hf htf, openScheme_value hsn]
  by_cases hz : n = empty
  · subst n
    rw [ite_eq_left (eq_empty_of_functionOn_empty hs), baireImageParameter_zero, baireImageRoot, hval]
  · obtain ⟨m, hm, rfl⟩ := natural_is_successor hn hz
    rw [ite_eq_right (nonempty_of_functionOn_succ hs), baireImageParameter_succ d X D q f hm,
      prefixParameter_eq hm hs hf hsf, hval]

/-- **Source:** Jech, the covering purpose of (11.1)(ii), p. 139.
**Statement:** Each point of a parent's open region belongs to the open region of an immediate child, and every
closed child lies inside that parent's open region.
**Proof:** The successful coded parameter enumeration covers each open region and gives the stronger closed-child inclusion.
**Formalization:** Immediate children are internal finite sequences obtained by appending one natural entry. -/
theorem polishBallScheme_children (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D) (hX : ∃ x, x ∈ˢ X)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) {s n : V}
    (hn : n ∈ˢ (omega : V)) (hs : IsFunctionFrom s n omega) :
    (∀ x, x ∈ˢ value (polishOpenBallScheme d X D q) s → ∃ k, k ∈ˢ (omega : V) ∧
      x ∈ˢ value (polishOpenBallScheme d X D q) (sequenceAppend s n k)) ∧
    ∀ k, k ∈ˢ (omega : V) → value (polishClosedBallScheme d X D q) (sequenceAppend s n k) ⊆ˢ
      value (polishOpenBallScheme d X D q) s := by
  classical
  let U := value (polishOpenBallScheme d X D q) s
  have hfin := mem_finiteSequences.mpr ⟨n, hn, hs⟩
  have hU : U ∈ˢ metricTopology d X := openScheme_open hd hD hX hq hfin
  have hUne : ∃ x, x ∈ˢ U := by
    dsimp only [U]
    rw [openScheme_value hfin]
    by_cases hz : n = empty
    · rw [ite_eq_left (eq_empty_of_functionOn_empty (hz ▸ hs))]
      exact hX
    · obtain ⟨m, hm, rfl⟩ := natural_is_successor hn hz
      rw [ite_eq_right (nonempty_of_functionOn_succ hs)]
      have hp := metricBallParameters_spec (prefixParameter_valid hd hD hX hq hm hs).1
      exact ⟨_, metricBall_center hd (hD.1 _ hp.1) hp.2.2⟩
  constructor
  · intro x hx
    obtain ⟨k, hk, hxk⟩ := metricBallCover_covers hd hD hU hx (dyadicRadius_mem n) (dyadicRadius_pos n) hq
    have ht := append_function hn hs hk
    refine ⟨k, hk, ?_⟩
    rw [openScheme_value (mem_finiteSequences.mpr ⟨_, vsucc_mem_omega hn, ht⟩),
      ite_eq_right (nonempty_of_functionOn_succ ht), prefixParameter_append hn hs hk]
    rw [metricBallCover, value_graph_on _ _ hk] at hxk
    exact hxk
  · intro k hk
    have ht := append_function hn hs hk
    rw [closedScheme_value (mem_finiteSequences.mpr ⟨_, vsucc_mem_omega hn, ht⟩),
      ite_eq_right (nonempty_of_functionOn_succ ht), prefixParameter_append hn hs hk]
    exact (metricBallCoverValue_spec hd hD hU hUne (dyadicRadius_mem n) (dyadicRadius_pos n) hq).inside


/-- **Source:** Jech, (11.1)(iii), p. 139.
**Statement:** The center at a positive-length descendant belongs to every ancestor's closed region.
**Proof:** Extend the descendant by zeros and identify the two parameters along the same decoded branch.
The closed-ball nesting sends the descendant's center into the ancestor's ball.
**Formalization:** The ancestor relation is inclusion between internal sequence graphs. -/
theorem polishBallScheme_descendant_center (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D) (hX : ∃ x, x ∈ˢ X)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) {s t n : V}
    (hs : s ∈ˢ finiteSequences (omega : V)) (hn : n ∈ˢ (omega : V))
    (ht : IsFunctionFrom t (vsucc n) omega) (hst : s ⊆ˢ t) :
    pairFirst (polishPrefixParameter d X D q t) ∈ˢ value (polishClosedBallScheme d X D q) s := by
  classical
  have hfin := mem_finiteSequences.mpr ⟨_, vsucc_mem_omega hn, ht⟩
  let f := baireExtend t empty
  have hf := baireExtend_mem hfin empty_mem_omega
  have htf := subset_baireExtend hfin empty_mem_omega
  have hp := metricBallParameters_spec (prefixParameter_valid hd hD hX hq hn ht).1
  have hc := hD.1 _ hp.1
  obtain ⟨m, hm, hsm⟩ := mem_finiteSequences.mp hs
  rw [closedScheme_value hs]
  by_cases hz : m = empty
  · rw [ite_eq_left (eq_empty_of_functionOn_empty (hz ▸ hsm))]
    exact hc
  · obtain ⟨j, hj, rfl⟩ := natural_is_successor hm hz
    rw [ite_eq_right (nonempty_of_functionOn_succ hsm)]
    have hsubs := dom_mono hst
    rw [hsm.2.1, ht.2.1] at hsubs
    have hjn : j ⊆ˢ n := by
      rcases mem_vsucc.mp (hsubs _ (self_mem_vsucc j)) with h | rfl
      · exact (ordinal_natural hn).subset_of_mem h
      · exact Subset.refl _
    have hcenter := closedMetricBall_center hd hc hp.2.2.1
    rw [prefixParameter_eq hn ht hf htf] at hcenter ⊢
    rw [prefixParameter_eq hj hsm hf (Subset.trans hst htf)]
    exact baireImageParameter_nested hd hD hX hq f hj hn hjn _ hcenter

private theorem closedScheme_on_branch (d X D q : V) {f n : V}
    (hf : f ∈ˢ (baireSpace : V)) (hn : n ∈ˢ (omega : V)) :
    value (polishClosedBallScheme d X D q) (bairePrefix f (vsucc n)) =
      parameterClosedBall d X (baireImageParameter d X D q f n) := by
  classical
  have ha := bairePrefix_function hf (vsucc_mem_omega hn)
  rw [closedScheme_value (bairePrefix_mem hf (vsucc_mem_omega hn)),
    ite_eq_right (nonempty_of_functionOn_succ ha),
    prefixParameter_eq hn ha hf (restrict_subset f (vsucc n))]

/-- **Source:** Jech, branch interpretation after (11.1), p. 139.
**Statement:** Every Baire branch has exactly one point in all its closed regions, and this point is the
value of the continuous Baire decoding map.
**Proof:** At positive lengths the closed regions are precisely the nested balls of the decoded branch.
Their center sequence converges and arbitrarily small diameters give uniqueness.
**Formalization:** The equality identifies the actual point of the internal function graph. -/
theorem polishBallScheme_branch_iff (hc : IsCompleteMetric d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D) (hX : ∃ x, x ∈ˢ X)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) {f x : V}
    (hf : f ∈ˢ (baireSpace : V)) :
    (∀ n, n ∈ˢ (omega : V) → x ∈ˢ value (polishClosedBallScheme d X D q) (bairePrefix f n)) ↔
      x = value (baireImageMap d X D q) f := by
  have he : value (baireImageMap d X D q) f = baireImagePoint d X D q f := value_graph_on _ _ hf
  rw [he]
  have hzero := eq_empty_of_functionOn_empty (bairePrefix_function hf empty_mem_omega)
  constructor
  · intro h
    have hx : x ∈ˢ X := by
      simpa only [hzero, (polishBallScheme_root d X D q).1] using h empty empty_mem_omega
    apply baireImagePoint_unique hc hD hX hq f hx
    intro n hn
    simpa only [closedScheme_on_branch d X D q hf hn] using h (vsucc n) (vsucc_mem_omega hn)
  · rintro rfl n hn
    have hfLim := baireImagePoint_spec hc hD hX hq f
    by_cases hz : n = empty
    · simpa only [hz, hzero, (polishBallScheme_root d X D q).1] using hfLim.1.2.1
    · obtain ⟨m, hm, rfl⟩ := natural_is_successor hn hz
      rw [closedScheme_on_branch d X D q hf hm]
      exact hfLim.2 m hm

/-- **Source:** Jech, Lemma 11.1 and the branch construction following (11.1), p. 139.
**Statement:** A nonempty Polish space has a compatible complete metric and internal open and closed ball schemes
whose closed intersections are exactly the values of a continuous Baire surjection.
**Proof:** Choose one compatible complete separable metric, one countable dense set and one coding of its ball parameters.
The branch theorem identifies the limits, and the explicit pointed-branch construction proves surjectivity.
**Formalization:** All witnesses live on the original Polish carrier and are actual internal graphs. -/
theorem polish_baire_ball_scheme {T X : V} (hP : IsPolishSpace T X) (hne : X ≠ empty) :
    ∃ d D q, IsCompleteMetric d X ∧ metricTopology d X = T ∧
      IsTopologicallyDense T X D ∧ IsInjectionFrom q (metricBallParameters D) omega ∧
      IsFunctionOnto (baireImageMap d X D q) baireSpace X ∧
      IsContinuousFrom (baireImageMap d X D q) baireSpace baireTopology X T ∧
      ∀ f, f ∈ˢ baireSpace → ∀ x,
        (∀ n, n ∈ˢ (omega : V) → x ∈ˢ value (polishClosedBallScheme d X D q) (bairePrefix f n)) ↔
          x = value (baireImageMap d X D q) f := by
  classical
  obtain ⟨d, hd, hs, ht⟩ := polish_complete_metric hP
  obtain ⟨D, hD, hDc⟩ := hs
  obtain ⟨q, hq⟩ := (metricBallParameters_countable hDc).cardinalLE
  have hX : ∃ x, x ∈ˢ X := by
    apply Classical.byContradiction
    intro h
    exact hne (eq_empty (fun x hx => h ⟨x, hx⟩))
  exact ⟨d, D, q, hd, ht, ht ▸ hD, hq, baireImageMap_onto hd hD hX hq,
    ht ▸ baireImageMap_continuous hd hD hX hq, fun _ hf _ => polishBallScheme_branch_iff hd hD hX hq hf⟩

private theorem literalCover_extends {C x : V}
    (hcover : ∀ s n, n ∈ˢ (omega : V) → IsFunctionFrom s n omega →
      x ∈ˢ value C s → ∃ k, k ∈ˢ (omega : V) ∧ x ∈ˢ value C (sequenceAppend s n k))
    {N : V} (hN : N ∈ˢ (omega : V)) :
    ∀ t, t ∈ˢ finiteSequences (omega : V) → dom t ⊆ˢ N → x ∈ˢ value C t →
      ∃ u, IsFunctionFrom u N omega ∧ t ⊆ˢ u ∧ x ∈ˢ value C u := by
  apply natural_induction (fun N => ∀ t, t ∈ˢ finiteSequences (omega : V) → dom t ⊆ˢ N →
    x ∈ˢ value C t → ∃ u, IsFunctionFrom u N omega ∧ t ⊆ˢ u ∧ x ∈ˢ value C u) ?_ ?_ hN
  · intro t ht hsub hx
    obtain ⟨n, _, htn⟩ := mem_finiteSequences.mp ht
    have hdom : n = empty := htn.2.1.symm.trans (Subset.antisymm hsub (empty_subset _))
    exact ⟨t, hdom ▸ htn, Subset.refl _, hx⟩
  · intro n hn ih t ht hsub hx
    obtain ⟨m, hm, htm⟩ := mem_finiteSequences.mp ht
    rw [htm.2.1] at hsub
    rcases ((ordinal_natural hm).subset_iff (ordinal_natural (vsucc_mem_omega hn))).mp hsub with h | h
    · exact ⟨t, h ▸ htm, Subset.refl _, hx⟩
    · have hmn : m ⊆ˢ n := by
        rcases mem_vsucc.mp h with h | rfl
        · exact (ordinal_natural hn).subset_of_mem h
        · exact Subset.refl _
      obtain ⟨u, hu, htu, hxu⟩ := ih t ht (htm.2.1.symm ▸ hmn) hx
      obtain ⟨k, hk, hxk⟩ := hcover u n hn hu hxu
      exact ⟨sequenceAppend u n k, append_function hn hu hk,
        Subset.trans htu (fun _ h => mem_binUnion.mpr (Or.inl h)), hxk⟩

/-- **Source:** Jech, the literal closed-region clauses of (11.1), p. 139.
**Statement:** If closed regions satisfy the printed shrinking diameter, coverage, and descendant-center clauses,
then every descendant region is contained in its ancestor.
**Proof:** Otherwise an exterior point has a positive ball disjoint from the ancestor. Extend its descendant prefix to a
sufficiently long one still containing the point. Its center is in the ancestor but its diameter puts that center inside the disjoint ball.
**Formalization:** Only finite extensions at internal natural lengths are needed for the obstruction. -/
theorem literalClosedBallScheme_forces_nesting {C K : V}
    (hclosed : ∀ s, s ∈ˢ finiteSequences (omega : V) → IsClosed (metricTopology d X) X (value C s))
    (hself : ∀ s n, n ∈ˢ (omega : V) → IsFunctionFrom s (vsucc n) omega → value K s ∈ˢ value C s)
    (hdiam : ∀ s n, n ∈ˢ (omega : V) → IsFunctionFrom s (vsucc n) omega →
      ∀ x, x ∈ˢ value C s → ∀ y, y ∈ˢ value C s → metricDistance d x y ⊆ˢ polishReciprocalLength (vsucc n))
    (hcover : ∀ s n, n ∈ˢ (omega : V) → IsFunctionFrom s n omega →
      ∀ x, x ∈ˢ value C s → ∃ k, k ∈ˢ (omega : V) ∧ x ∈ˢ value C (sequenceAppend s n k))
    (hdesc : ∀ s t, s ∈ˢ finiteSequences (omega : V) → t ∈ˢ finiteSequences (omega : V) →
      s ⊆ˢ t → s ≠ t → value K t ∈ˢ value C s)
    {s t : V} (hs : s ∈ˢ finiteSequences (omega : V)) (ht : t ∈ˢ finiteSequences (omega : V))
    (hst : s ⊆ˢ t) : value C t ⊆ˢ value C s := by
  classical
  intro x hx
  by_cases hst_eq : s = t
  · exact hst_eq.symm ▸ hx
  apply Classical.byContradiction
  intro hnot
  have hxX := (hclosed t ht).1 x hx
  obtain ⟨e, he, hep, hball⟩ := (mem_metricTopology.mp (hclosed s hs).2).2 x (mem_diff.mpr ⟨hxX, hnot⟩)
  obtain ⟨M, hM, htail⟩ := reciprocalLengths_small_tail he hep
  obtain ⟨m, hm, htm⟩ := mem_finiteSequences.mp ht
  have hbounds : ∃ n, n ∈ˢ (omega : V) ∧ M ⊆ˢ n ∧ dom t ⊆ˢ vsucc n := by
    rcases (ordinal_natural hM).subset_total (ordinal_natural hm) with h | h
    · refine ⟨m, hm, h, ?_⟩
      rw [htm.2.1]
      exact fun _ hi => mem_vsucc.mpr (Or.inl hi)
    · refine ⟨M, hM, Subset.refl _, ?_⟩
      rw [htm.2.1]
      exact fun j hj => mem_vsucc.mpr (Or.inl (h j hj))
  obtain ⟨n, hn, hMn, htn⟩ := hbounds
  obtain ⟨u, hu, htu, hxu⟩ := literalCover_extends (fun a b hb ha => hcover a b hb ha x)
    (vsucc_mem_omega hn) t ht htn hx
  have huF := mem_finiteSequences.mpr ⟨_, vsucc_mem_omega hn, hu⟩
  have hsu := Subset.trans hst htu
  have hsu_ne : s ≠ u := fun he => hst_eq (Subset.antisymm hst (he.symm ▸ htu))
  have hKs := hdesc s u hs huF hsu hsu_ne
  have hKX := (hclosed s hs).1 _ hKs
  have hdK := hdiam u n hn hu x hxu (value K u) (hself u n hn hu)
  have hb := hball _ (mem_metricBall.mpr ⟨hKX, RealLT.of_subset_of_lt hdK (htail n hn hMn)⟩)
  exact (mem_diff.mp hb).2 hKs

end Metric

end Jech.Chapter11
