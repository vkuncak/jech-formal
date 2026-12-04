import Jech.Chapter11.PolishPreliminaries
import Jech.Chapter04.PolishBaireImage
import Jech.Chapter04.DyadicOrdinalRadiiBridge
import Jech.Chapter04.BaireCategory

/-!
# The Baire category theorem for Polish spaces

Choose a compatible complete separable metric. Every nonempty open
set meets the first dense open requirement. Inside that intersection
choose a ball with closed ball contained in the intersection. At each
successor, intersect the preceding open ball with the next dense open
set and refine again. Bounds from the ordinal dyadic radii force the
diameters to tend to zero. The centers converge and their limit
belongs to all the closed balls.

The ball parameters have fixed natural codes, so each step can use a
least-coded admissible parameter. The iteration is a function on the
internal set of natural ordinals.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

private theorem parameterBall_subset_closed (d X p : V) :
    parameterBall d X p ⊆ˢ parameterClosedBall d X p :=
  fun _ hx => mem_closedMetricBall.mpr ⟨(mem_metricBall.mp hx).1, (mem_metricBall.mp hx).2.1⟩

private theorem completeSeparableMetric_meets_open_sequence {d X F U : V}
    (hd : IsCompleteMetric d X) (hs : IsSeparable (metricTopology d X) X)
    (hF : IsFunctionFrom F omega (metricTopology d X))
    (hDense : ∀ n, n ∈ˢ (omega : V) → IsTopologicallyDense (metricTopology d X) X (value F n))
    (hU : U ∈ˢ metricTopology d X) (hUne : U ≠ empty) :
    ∃ x, x ∈ˢ U ∧ x ∈ˢ familyInter X (ran F) := by
  obtain ⟨D, hD, hDcount⟩ := hs
  obtain ⟨q, hq⟩ := (metricBallParameters_countable hDcount).cardinalLE
  have hT := metricTopology_isTopology hd.1
  let pick := fun n R => metricBallCoverValue d X D R (dyadicOrdinalRadius n) q empty
  have hpick : ∀ n, n ∈ˢ (omega : V) → ∀ R, R ∈ˢ metricTopology d X → R ≠ empty →
      IsMetricBallRefinement d X D R (dyadicOrdinalRadius n) (pick n R) :=
    fun _ hn _ hR hne => metricBallCoverValue_spec hd.1 hD hR
      (nonempty_iff_ne_empty.mpr hne) (dyadicOrdinalRadius_mem hn) (dyadicOrdinalRadius_pos hn) hq
  let start := pick empty (inter U (value F empty))
  let step := fun s =>
    kpair (vsucc (pairFirst s))
      (pick (vsucc (pairFirst s))
        (inter (parameterBall d X (pairSecond s)) (value F (vsucc (pairFirst s)))))
  let state := omegaIteration step (kpair empty start)
  let p := fun n => pairSecond (value state n)
  have hcounter : ∀ n, n ∈ˢ (omega : V) → pairFirst (value state n) = n := by
    intro n hn
    apply natural_induction (fun i => pairFirst (value state i) = i) ?_ ?_ hn
    · change pairFirst (value (omegaIteration step (kpair empty start)) empty) = empty
      rw [omegaIteration_zero, pairFirst_kpair]
    · intro i hi ih
      rw [show value state (vsucc i) = step (value state i) from omegaIteration_succ _ _ hi]
      change pairFirst (kpair (vsucc (pairFirst (value state i))) _) = vsucc i
      rw [pairFirst_kpair, ih]
  have hp₀ : p empty = start := by
    change pairSecond (value (omegaIteration step (kpair empty start)) empty) = start
    rw [omegaIteration_zero, pairSecond_kpair]
  have hpₛ : ∀ n, n ∈ˢ (omega : V) →
      p (vsucc n) = pick (vsucc n) (inter (parameterBall d X (p n)) (value F (vsucc n))) := by
    intro n hn
    change pairSecond (value state (vsucc n)) =
      pick (vsucc n) (inter (parameterBall d X (p n)) (value F (vsucc n)))
    rw [show value state (vsucc n) = step (value state n) from omegaIteration_succ _ _ hn]
    change pairSecond (kpair (vsucc (pairFirst (value state n)))
      (pick (vsucc (pairFirst (value state n)))
        (inter (parameterBall d X (p n)) (value F (vsucc (pairFirst (value state n))))))) = _
    rw [pairSecond_kpair, hcounter n hn]
  have hbase : IsMetricBallRefinement d X D (inter U (value F empty)) (dyadicOrdinalRadius empty) (p empty) := by
    obtain ⟨x, hxU, hxF⟩ := (hDense empty empty_mem_omega).2 U hU hUne
    rw [hp₀]
    exact hpick empty empty_mem_omega _ (hT.inter_mem hU (function_value_mem hF empty_mem_omega))
      (ne_empty_of_mem (mem_inter.mpr ⟨hxU, hxF⟩))
  have hrefine : ∀ n, n ∈ˢ (omega : V) → p n ∈ˢ metricBallParameters D →
      IsMetricBallRefinement d X D (inter (parameterBall d X (p n)) (value F (vsucc n)))
        (dyadicOrdinalRadius (vsucc n)) (p (vsucc n)) := by
    intro n hn hparam
    obtain ⟨hc, hr, hrpos⟩ := metricBallParameters_spec hparam
    have hcX := hD.1 _ hc
    have hopen : parameterBall d X (p n) ∈ˢ metricTopology d X := metricBall_open hd.1 hcX hr
    have hne : parameterBall d X (p n) ≠ empty := ne_empty_of_mem (metricBall_center hd.1 hcX hrpos)
    have hs := vsucc_mem_omega hn
    obtain ⟨x, hx, hxF⟩ := (hDense _ hs).2 _ hopen hne
    rw [hpₛ n hn]
    exact hpick _ hs _ (hT.inter_mem hopen (function_value_mem hF hs))
      (ne_empty_of_mem (mem_inter.mpr ⟨hx, hxF⟩))
  have hinvariant : ∀ n, n ∈ˢ (omega : V) → p n ∈ˢ metricBallParameters D ∧
      parameterClosedBall d X (p n) ⊆ˢ value F n ∧
      RealLT (realAdd (pairSecond (p n)) (pairSecond (p n))) (dyadicOrdinalRadius n) := by
    intro n hn
    apply natural_induction (fun n => p n ∈ˢ metricBallParameters D ∧
      parameterClosedBall d X (p n) ⊆ˢ value F n ∧
      RealLT (realAdd (pairSecond (p n)) (pairSecond (p n))) (dyadicOrdinalRadius n)) ?_ ?_ hn
    · exact ⟨hbase.parameter, Subset.trans hbase.inside (inter_subset_right _ _), hbase.small⟩
    · intro i hi ih
      have h := hrefine i hi ih.1
      exact ⟨h.parameter, Subset.trans h.inside (inter_subset_right _ _), h.small⟩
  have hnest : ∀ m, m ∈ˢ (omega : V) → ∀ n, n ∈ˢ (omega : V) → m ⊆ˢ n →
      parameterClosedBall d X (p n) ⊆ˢ parameterClosedBall d X (p m) := by
    intro m hm n hn hmn
    apply natural_induction (fun i => m ⊆ˢ i →
      parameterClosedBall d X (p i) ⊆ˢ parameterClosedBall d X (p m)) ?_ ?_ hn hmn
    · intro hh
      have he : m = empty := Subset.antisymm hh (empty_subset _)
      rw [he]
      exact Subset.refl _
    · intro i hi ih hh
      rcases ((ordinal_natural hm).subset_iff (ordinal_natural hi).succ).mp hh with he | hmem
      · rw [he]
        exact Subset.refl _
      · have hmi : m ⊆ˢ i := ((ordinal_natural hm).subset_iff (ordinal_natural hi)).mpr
          (mem_vsucc.mp hmem).symm
        have h := hrefine i hi (hinvariant i hi).1
        exact Subset.trans h.inside (Subset.trans (inter_subset_left _ _)
          (Subset.trans (parameterBall_subset_closed d X (p i)) (ih hmi)))
  let c := fun n => pairFirst (p n)
  let r := fun n => pairSecond (p n)
  have hparam := fun n hn => metricBallParameters_spec (hinvariant n hn).1
  have hsmall : ∀ e, e ∈ˢ (realSet : V) → RealLT realZero e →
      ∃ N, N ∈ˢ (omega : V) ∧ RealLT (realAdd (r N) (r N)) e := by
    intro e he hep
    obtain ⟨N, hN, hNe⟩ := dyadicOrdinalRadius_small he hep
    exact ⟨N, hN, (hinvariant N hN).2.2.trans hNe⟩
  obtain ⟨hlimit, hballs⟩ := nested_closedMetricBalls_limit hd c r
    (fun n hn => hD.1 _ (hparam n hn).1) (fun n hn => (hparam n hn).2.1)
    (fun n hn => (hparam n hn).2.2.1) hnest hsmall
  let x := metricLimit d X (graph omega c)
  refine ⟨x, (mem_inter.mp (hbase.inside _ (hballs empty empty_mem_omega))).1,
    mem_familyInter.mpr ⟨hlimit.2.1, ?_⟩⟩
  intro R hR
  obtain ⟨n, hn⟩ := mem_ran.mp hR
  have hnω : n ∈ˢ (omega : V) := hF.2.1 ▸ mem_dom.mpr ⟨R, hn⟩
  rw [← value_eq_of_pair hF.1 hn]
  exact (hinvariant n hnω).2.1 _ (hballs n hnω)

/-- **Source:** Jech, Chapter 11, Baire category theorem for Polish spaces, p.148.
**Statement:** The intersection of an internal omega sequence of open dense sets in a Polish space is dense.
**Proof:** Start in an arbitrary nonempty open set and meet the next dense open requirement at each least-coded closed-ball refinement. Completeness gives a common point because the diameters tend to zero.
**Formalization:** The entire refinement sequence is obtained by omega recursion on set-coded states. -/
theorem polish_baire_category {T X F : V} (hP : IsPolishSpace T X)
    (hF : IsFunctionFrom F omega T)
    (hD : ∀ n, n ∈ˢ (omega : V) → IsTopologicallyDense T X (value F n)) :
    IsTopologicallyDense T X (familyInter X (ran F)) := by
  obtain ⟨d, hd, hs, ht⟩ := polish_complete_metric hP
  subst T
  exact ⟨familyInter_subset _ _, fun U => completeSeparableMetric_meets_open_sequence hd hs hF hD⟩

/-- **Source:** Jech, Chapter 11, open sets are of second category in a Polish space, p.148.
**Statement:** Every nonempty open set in a Polish space is nonmeager.
**Proof:** The complements of the closures of the alleged covering nowhere dense sets are open dense. Their intersection meets the given open set, contradicting the cover.
**Formalization:** The nowhere dense sequence and its complementary sequence are both internal omega-domain graphs. -/
theorem polish_open_nonmeager {T X U : V} (hP : IsPolishSpace T X)
    (hU : U ∈ˢ T) (hne : U ≠ empty) : ¬ IsFirstCategory T X U := by
  rintro ⟨F, hF, hnowhere, hcover⟩
  have hT := hP.1
  let C := fun n => diff X (topologicalClosure T X (value F n))
  let G := graph omega C
  have hCD : ∀ n, n ∈ˢ (omega : V) → C n ∈ˢ T ∧ IsTopologicallyDense T X (C n) :=
    fun n hn => (hnowhere n hn).open_dense_complement_closure hT
  have hG : IsFunctionFrom G omega T := graph_isFunctionFrom (fun n hn => (hCD n hn).1)
  have hden := polish_baire_category hP hG (fun n hn =>
    (value_graph_on omega C hn).symm ▸ (hCD n hn).2)
  obtain ⟨x, hxU, hx⟩ := hden.2 U hU hne
  obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp (hcover ▸ hxU)
  obtain ⟨n, hnA⟩ := mem_ran.mp hA
  have hn : n ∈ˢ (omega : V) := hF.2.1 ▸ mem_dom.mpr ⟨A, hnA⟩
  have hv : value F n = A := value_eq_of_pair hF.1 hnA
  have hxC := (mem_familyInter.mp hx).2 (C n)
    (mem_ran.mpr ⟨n, kpair_mem_graph.mpr ⟨hn, rfl⟩⟩)
  exact (mem_diff.mp hxC).2 (subset_topologicalClosure hT
    (mem_power.mp (function_value_mem hF hn)) x (hv.symm ▸ hxA))

end Jech.Chapter11
