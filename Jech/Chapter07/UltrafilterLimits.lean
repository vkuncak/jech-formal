import Jech.Chapter07.FreeUltrafilters
import Jech.Chapter07.FilterMaps
import Jech.Chapter04.IntervalCompactness

/-!
# Limits selected by an ultrafilter

## Compactness supplies a limit

An ordinary sequence limit eventually satisfies every neighborhood
condition. An ultrafilter limit replaces “eventually” by “on a set of
indices belonging to the ultrafilter.” The ultrafilter decides which
side of every proposed condition is large, so it can select a limit
even when the ordinary sequence oscillates.

The topological reason for existence is compactness. If an ultrafilter
is carried by a compact set $K$, some point of $K$ has every open
neighborhood large after intersection with $K$. Otherwise the bad
neighborhoods would cover $K$. A finite subcover would express the
whole large carrier as a finite union of small sets, contradicting
finite-union primeness. This argument uses all bad neighborhoods as
one bounded family; it does not choose a neighborhood separately for
each point.

<details class="proof" markdown="1">
<summary>Proof of the compactness and uniqueness assertions</summary>

Form the family of open sets $O$ for which $K\cap O$ is outside the
ultrafilter. If no point is a limit, this family covers $K$. Compactness
gives a finite subcover. Its traces on $K$ form a finite family with
union $K$, so one trace must belong to the ultrafilter, a contradiction.

For a function into $K$, first push the ultrafilter forward along the
function. A large neighborhood trace in the target is precisely a
large inverse image in the original index set. In a Hausdorff space,
two distinct proposed limits have disjoint open neighborhoods. Their
inverse images cannot both be large, since their intersection is empty.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, compactness mechanism for Exercise 7.6, p.86.
**Statement:** An ultrafilter on a compact carrier has a point whose every open neighborhood has large trace on that carrier.
**Proof:** A finite subcover of the bad neighborhoods contradicts finite-union primeness.
**Formalization:** The entire bad-neighborhood family is defined by Separation, without choosing individual witnesses. -/
theorem compact_ultrafilter_limit {T X K U : V}
    (hK : IsCompactSet T X K) (hU : IsUltrafilterOn U K) :
    ∃ x, x ∈ˢ K ∧ ∀ O, O ∈ˢ T → x ∈ˢ O → inter K O ∈ˢ U := by
  classical
  apply Classical.byContradiction
  intro hnot
  let C := sep T (fun O => ¬ inter K O ∈ˢ U)
  have hcover : K ⊆ˢ sUnion C := by
    intro x hx
    apply Classical.byContradiction
    intro hn
    apply hnot
    refine ⟨x, hx, ?_⟩
    intro O hO hxO
    by_cases hg : inter K O ∈ˢ U
    · exact hg
    · exact (hn (mem_sUnion.mpr ⟨O, mem_sep.mpr ⟨hO, hg⟩, hxO⟩)).elim
  obtain ⟨D, hDfin, hDC, hKD⟩ := hK.2 C sep_subset hcover
  let H := image (fun O => inter K O) D
  have hH : H ⊆ˢ power K := by
    intro A hA
    obtain ⟨O, _hO, rfl⟩ := mem_image.mp hA
    exact mem_power.mpr (inter_subset_left K O)
  have he : sUnion H = K := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
      exact mem_power.mp (hH A hA) x hxA
    · intro hx
      obtain ⟨O, hO, hxO⟩ := mem_sUnion.mp (hKD x hx)
      exact mem_sUnion.mpr ⟨inter K O, mem_image.mpr ⟨O, hO, rfl⟩,
        mem_inter.mpr ⟨hx, hxO⟩⟩
  obtain ⟨A, hA, hAU⟩ := hU.finite_union_mem
    (finiteSet_image hDfin (fun O => inter K O)) hH (he.symm ▸ hU.whole_mem)
  obtain ⟨O, hO, rfl⟩ := mem_image.mp hA
  exact (mem_sep.mp (hDC O hO)).2 hAU

/-- **Source:** Jech, Chapter 7, neighborhood formulation of Exercise 7.6, p.86.
**Definition:** A point is a topological ultrafilter limit when every open neighborhood has large inverse image.
**Rationale:** This is the neighborhood version of the source epsilon condition.
**Formalization:** The point lies in the declared target carrier; function and ultrafilter hypotheses are supplied to theorems. -/
def IsTopologicalUltrafilterLimit (U f X T a : V) : Prop :=
  a ∈ˢ X ∧ ∀ O, O ∈ˢ T → a ∈ˢ O → inverseImage f O ∈ˢ U

/-- **Source:** Jech, Chapter 7, existence argument for Exercise 7.6, p.86.
**Statement:** Any function into a compact subset has an ultrafilter limit in that subset.
**Proof:** Push the ultrafilter forward and apply compactness to the target carrier.
**Formalization:** The function is an actual internal graph; no additional Choice premise is used. -/
theorem compact_ultrafilter_map_limit {U S f T X K : V}
    (hK : IsCompactSet T X K) (hU : IsUltrafilterOn U S)
    (hf : IsFunctionFrom f S K) :
    ∃ a, a ∈ˢ K ∧ IsTopologicalUltrafilterLimit U f X T a := by
  obtain ⟨a, ha, hlim⟩ := compact_ultrafilter_limit hK (exercise_7_5 hU hf)
  refine ⟨a, ha, hK.1 a ha, ?_⟩
  intro O hO haO
  have hp := (mem_pushforwardFilter.mp (hlim O hO haO)).2
  have he : inverseImage f (inter K O) = inverseImage f O := by
    apply ext
    intro x
    constructor
    · intro hx
      have hh := (preimage_mem_iff hf).mp hx
      exact (preimage_mem_iff hf).mpr ⟨hh.1, (mem_inter.mp hh.2).2⟩
    · intro hx
      have hh := (preimage_mem_iff hf).mp hx
      exact (preimage_mem_iff hf).mpr
        ⟨hh.1, mem_inter.mpr ⟨function_value_mem hf hh.1, hh.2⟩⟩
  exact he ▸ hp

/-- **Source:** Jech, Chapter 7, uniqueness mechanism for Exercise 7.6, p.86.
**Statement:** A proper filter cannot give two different limits in a Hausdorff target.
**Proof:** The inverse images of disjoint separating neighborhoods would be disjoint filter members.
**Formalization:** Uniqueness requires only the proper-filter axioms, not ultrafilter maximality. -/
theorem IsFilterOn.topological_limit_unique {U S f X T a b : V}
    (hU : IsFilterOn U S) (hf : IsFunctionFrom f S X)
    (hhaus : IsHausdorffSpace T X)
    (ha : IsTopologicalUltrafilterLimit U f X T a)
    (hb : IsTopologicalUltrafilterLimit U f X T b) : a = b := by
  classical
  apply Classical.byContradiction
  intro hne
  obtain ⟨O, W, hO, hW, haO, hbW, hdis⟩ := hhaus a ha.1 b hb.1 hne
  obtain ⟨n, hn⟩ := nonempty_iff_ne_empty.mpr
    (hU.member_ne_empty (hU.inter_mem (ha.2 O hO haO) (hb.2 W hW hbW)))
  have hh := mem_inter.mp hn
  have hz := mem_inter.mpr
    ⟨((preimage_mem_iff hf).mp hh.1).2, ((preimage_mem_iff hf).mp hh.2).2⟩
  exact not_mem_empty (value f n) (hdis ▸ hz)

/-!
## Exercise 7.6: a unique limit for every bounded real sequence

**Statement.** Let $U$ be an ultrafilter on $\omega$ and let
$(a_n)_{n\in\omega}$ be a bounded real sequence. There is a unique
real $a$ such that, for every positive real $\varepsilon$,

$$\{n\in\omega:|a_n-a|<\varepsilon\}\in U.$$

This real is the **$U$-limit** of the sequence. The ultrafilter may
be principal; in that case it simply selects the corresponding term.
For nonprincipal ultrafilters, the condition ignores every finite
set of indices. No ordinary convergence assumption is needed.

Boundedness puts the whole sequence into a closed real interval.
Chapter 4 proved that such intervals are compact. The general argument
above therefore supplies a limit, and the real metric makes the target
Hausdorff. The next bridge verifies that the topological description is
exactly the displayed absolute-value condition, including the order of
the subtraction.

<details class="proof" markdown="1">
<summary>Solution</summary>

Push $U$ forward by the sequence into a closed interval containing
its range. Compactness supplies a point at which every open neighborhood
has large inverse image. In particular, the inverse image of the open
ball of radius $\varepsilon$ is large. Symmetry of the real distance
identifies that inverse image with the displayed set of indices.

Conversely, every open neighborhood of a real point contains a positive
ball, so the epsilon condition implies the topological condition by
upward closure. Two distinct limits have disjoint open neighborhoods,
whose large inverse images would have empty intersection. This proves
existence and uniqueness with no new set-theoretic Choice premise.

</details>
-/

/-- **Source:** Jech, Chapter 7, Exercise 7.6, p.86.
**Definition:** A real ultrafilter limit satisfies the exact positive-epsilon absolute-difference condition.
**Rationale:** Makes the displayed source condition an explicit predicate.
**Formalization:** The set of good indices is actual bounded Separation; the index carrier may be arbitrary. -/
def IsRealUltrafilterLimit (U S f a : V) : Prop :=
  a ∈ˢ (realSet : V) ∧ ∀ e, e ∈ˢ (realSet : V) → RealLT realZero e →
    sep S (fun n => RealLT (realAbs (realSub (value f n) a)) e) ∈ˢ U

/-- **Source:** Jech, Chapter 7, epsilon-neighborhood identity in Exercise 7.6, p.86.
**Statement:** The good-index set is the inverse image of the real metric ball.
**Proof:** Expand inverse-image and ball membership and use symmetry of real distance.
**Formalization:** This proves equality of actual sets, retaining the source's subtraction order. -/
theorem real_ultrafilter_ball_preimage {S f a : V}
    (hf : IsFunctionFrom f S realSet) (ha : a ∈ˢ (realSet : V)) (e : V) :
    sep S (fun n => RealLT (realAbs (realSub (value f n) a)) e) =
      inverseImage f (metricBall realMetric realSet a e) := by
  apply ext
  intro n
  constructor
  · intro hn
    have hh := mem_sep.mp hn
    have hv := function_value_mem hf hh.1
    apply (preimage_mem_iff hf).mpr
    refine ⟨hh.1, mem_metricBall.mpr ⟨hv, ?_⟩⟩
    rw [metricDistance_realMetric ha hv, realDistance_symmetry ha hv]
    exact hh.2
  · intro hn
    have hh := (preimage_mem_iff hf).mp hn
    have hm := mem_metricBall.mp hh.2
    apply mem_sep.mpr
    refine ⟨hh.1, ?_⟩
    rw [metricDistance_realMetric ha hm.1, realDistance_symmetry ha hm.1] at hm
    exact hm.2

/-- **Source:** Jech, Chapter 7, topological interpretation of Exercise 7.6, p.86.
**Statement:** For a proper filter and a real-valued graph, the epsilon and neighborhood limit conditions are equivalent.
**Proof:** Open balls are open neighborhoods, and every neighborhood contains a positive ball.
**Formalization:** Uses the proved equality of the real order and metric topologies. -/
theorem real_ultrafilter_limit_iff_topological {U S f a : V}
    (hU : IsFilterOn U S) (hf : IsFunctionFrom f S realSet) :
    IsRealUltrafilterLimit U S f a ↔
      IsTopologicalUltrafilterLimit U f realSet realTopology a := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro O hO haO
    have hm : O ∈ˢ metricTopology (realMetric : V) realSet :=
      (realMetric_topology (V := V)).symm ▸ hO
    obtain ⟨e, he, hep, hbO⟩ := (mem_metricTopology.mp hm).2 a haO
    have hb := h.2 e he hep
    rw [real_ultrafilter_ball_preimage hf h.1 e] at hb
    apply hU.upwards hb (preimage_subset hf O)
    intro n hn
    have hh := (preimage_mem_iff hf).mp hn
    exact (preimage_mem_iff hf).mpr ⟨hh.1, hbO _ hh.2⟩
  · intro h
    refine ⟨h.1, ?_⟩
    intro e he hep
    rw [real_ultrafilter_ball_preimage hf h.1 e]
    apply h.2 (metricBall realMetric realSet a e)
    · exact (realMetric_topology (V := V)) ▸ metricBall_open real_metric h.1 he
    · exact metricBall_center real_metric h.1 hep

/-- **Source:** Jech, Chapter 7, Exercise 7.6, p.86.
**Statement:** Every bounded real sequence has exactly one ultrafilter limit, with the source's absolute-value condition.
**Proof:** Use compactness of a closed interval containing the range, then Hausdorff uniqueness and the epsilon bridge.
**Formalization:** Boundedness supplies actual real endpoints and range inclusion in their closed interval; the sequence and ultrafilter are internal.
**Axiom note:** No additional set-theoretic Choice premise is needed once the ultrafilter is given. -/
theorem exercise_7_6 {U f a b : V} (hU : IsUltrafilterOn U omega)
    (hf : IsFunctionFrom f omega realSet)
    (ha : a ∈ˢ (realSet : V)) (hb : b ∈ˢ (realSet : V))
    (hbound : ran f ⊆ˢ closedOrderInterval RealLT realSet a b) :
    ∃ x, IsRealUltrafilterLimit U omega f x ∧
      ∀ y, IsRealUltrafilterLimit U omega f y → y = x := by
  have hfK : IsFunctionFrom f omega (closedOrderInterval RealLT realSet a b) :=
    ⟨hf.1, hf.2.1, hbound⟩
  obtain ⟨x, _hxK, hx⟩ := compact_ultrafilter_map_limit
    (real_closedInterval_compact ha hb) hU hfK
  refine ⟨x, (real_ultrafilter_limit_iff_topological hU.toIsFilterOn hf).mpr hx, ?_⟩
  intro y hy
  have hhaus : IsHausdorffSpace (realTopology : V) realSet :=
    (realMetric_topology (V := V)) ▸ metricTopology_hausdorff real_metric
  exact hU.toIsFilterOn.topological_limit_unique hf hhaus
    ((real_ultrafilter_limit_iff_topological hU.toIsFilterOn hf).mp hy) hx

end Jech.Chapter07
