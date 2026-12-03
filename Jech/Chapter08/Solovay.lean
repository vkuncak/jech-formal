import Jech.Chapter08.Nonreflection

/-!
# Solovay's stationary splitting theorem

## Equation (8.6): variable-length cofinal sequences

The fixed-cofinality argument uses fewer than $\kappa$
coordinates. The remaining case has a different domain at each
stationary argument: at a regular stage $\alpha$, a continuous
increasing cofinal sequence has length $\alpha$ itself.

Suppose these normal sequences avoid the stationary argument set
$W$. There is still a coordinate with stationary high tails.
A coordinate $i$ is tested only at arguments $\alpha>i$,
where it belongs to the sequence's actual domain. This domain
condition is implicit in the source and explicit below.

<details class="proof" markdown="1">
<summary>The diagonal argument for equation (8.6)</summary>

If every coordinate failed, choose a bound $\eta(i)$ and a
club $C_i$ avoiding its high-value tail. Diagonalize the clubs
and intersect with the club of closure points of the internal
bound map $\eta:\kappa\to\kappa$.

Choose two stationary arguments $\gamma<\alpha$ in this
intersection. For every $i<\gamma$, the $\alpha$-sequence's
$i$-th value is at most $\eta(i)$, which is below $\gamma$
because $\gamma$ is a closure point of $\eta$. Normality at
the positive limit $\gamma$ therefore forces the
$\alpha$-sequence's value at $\gamma$ to equal $\gamma$.
This contradicts its avoidance of $W$, since $\gamma\in W$.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, defined-coordinate qualification in equation (8.6), p.95.
**Definition:** The coordinate domain consists of stationary arguments strictly above the specified coordinate.
**Rationale:** A sequence with domain a can be evaluated at i only when i is below a.
**Formalization:** An actual intersection with a strict final segment records this boundary. -/
noncomputable def coordinateDomain (k W i : V) : V := inter W (finalSegment k i)

/-- **Source:** Jech, Chapter 8, equation (8.6), p.95.
**Statement:** The variable coordinate domain retains original membership, the ambient bound, and the strict index comparison.
**Proof:** Expand intersection and final-segment membership.
**Formalization:** Keeps all three conditions accessible for graph evaluation. -/
theorem mem_coordinateDomain {k W i a : V} :
    a ∈ˢ coordinateDomain k W i ↔ a ∈ˢ W ∧ a ∈ˢ k ∧ i ∈ˢ a := by
  rw [coordinateDomain, mem_inter, mem_finalSegment]

private theorem ordinal_le_lt_mem {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | h
  · exact he.symm ▸ hbc
  · exact hc.transitive _ _ hbc h

/-- **Source:** Jech, Chapter 8, equation (8.6) in Theorem 8.10, p.95.
**Statement:** A stationary family of variable-length normal sequences avoiding its positive-limit argument set has a coordinate whose every high-value tail is stationary.
**Proof:** Diagonalize clubs avoiding the alleged failed tails, intersect with closure points of their bound map, and find two stationary arguments; the smaller becomes a forbidden fixed value in the larger argument's normal sequence.
**Formalization:** Coordinates are restricted to their actual domains, and the bound map and avoiding clubs are internal selected graphs.
**Axiom note:** The two simultaneous selections use the explicit Choice argument. -/
theorem variable_normal_high_coordinate (hAC : AxiomOfChoice V) {k W F : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hW : IsStationary k W)
    (hlim : ∀ a, a ∈ˢ W → IsLimitOrdinal a ∧ a ≠ empty)
    (hF : ∀ a, a ∈ˢ W → IsNormalOn (value F a) a)
    (havoid : ∀ a, a ∈ˢ W → ∀ i, i ∈ˢ a → ¬ value (value F a) i ∈ˢ W) :
    ∃ i, i ∈ˢ k ∧ ∀ b, b ∈ˢ k →
      IsStationary k (highValues (cofinalCoordinate F (coordinateDomain k W i) i)
        (coordinateDomain k W i) b) := by
  classical
  apply Classical.byContradiction
  intro hnone
  have hbad : ∀ i, i ∈ˢ k → ∃ b, b ∈ˢ k ∧
      ¬ IsStationary k (highValues (cofinalCoordinate F (coordinateDomain k W i) i)
        (coordinateDomain k W i) b) := by
    intro i hi
    apply Classical.byContradiction
    intro hn
    apply hnone
    refine ⟨i, hi, ?_⟩
    intro b hb
    apply Classical.byContradiction
    intro hf
    exact hn ⟨b, hb, hf⟩
  obtain ⟨e, he, hbad_e⟩ := hAC.select k k
    (fun i b => ¬ IsStationary k (highValues (cofinalCoordinate F (coordinateDomain k W i) i)
      (coordinateDomain k W i) b)) hbad
  obtain ⟨C, _, hC⟩ := hAC.select k (power k)
    (fun i D => IsClub k D ∧ ∀ a, a ∈ˢ highValues
      (cofinalCoordinate F (coordinateDomain k W i) i) (coordinateDomain k W i) (value e i) → ¬ a ∈ˢ D) (by
      intro i hi
      have hsub : highValues (cofinalCoordinate F (coordinateDomain k W i) i)
          (coordinateDomain k W i) (value e i) ⊆ˢ k :=
        fun a ha => (mem_coordinateDomain.mp (mem_highValues.mp ha).1).2.1
      obtain ⟨D, hD, hav⟩ := (nonstationary_iff_avoidingClub hsub).mp (hbad_e i hi)
      exact ⟨D, mem_power.mpr hD.subset, hD, hav⟩)
  have hd := isClub_diagonalInter hk hu (fun i hi => (hC i hi).1)
  have hcl := closurePoints_isClub hk hu he
  have hstat := hW.inter_club (hd.inter hcl hk hu) hk hu
  have hkl := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  obtain ⟨g, hg⟩ := hstat.inhabited hkl
  obtain ⟨a, ha, hga⟩ := (cofinalSubset_iff_above hk.1.ordinal hstat.subset).mp
    (hstat.unbounded hkl) g (hstat.subset g hg)
  have hgW := (mem_inter.mp hg).1
  have haW := (mem_inter.mp ha).1
  have hgClosure := mem_closurePoints.mp (mem_inter.mp (mem_inter.mp hg).2).2
  have haDiag := mem_diagonalInter.mp (mem_inter.mp (mem_inter.mp ha).2).1
  have hcoord : ∀ i, i ∈ˢ g → value (value F a) i ∈ˢ g := by
    intro i hig
    have higk := hk.1.ordinal.transitive _ _ (hstat.subset g hg) hig
    have hia := (hk.1.ordinal.mem (hstat.subset a ha)).transitive _ _ hga hig
    have haDom : a ∈ˢ coordinateDomain k W i := mem_coordinateDomain.mpr ⟨haW, hstat.subset a ha, hia⟩
    have hnot : ¬ value e i ⊆ˢ value (value F a) i := by
      intro hge
      apply (hC i higk).2 a ?_ (haDiag.2 i hia)
      refine mem_highValues.mpr ⟨haDom, ?_⟩
      rwa [show value (cofinalCoordinate F (coordinateDomain k W i) i) a =
        value (value F a) i from value_graph_on _ _ haDom]
    have hvO := (hF a haW).ordinal.mem (function_value_mem (hF a haW).function hia)
    have heO := hk.1.ordinal.mem (function_value_mem he higk)
    have hle : value (value F a) i ⊆ˢ value e i := by
      rcases hvO.subset_total heO with h | h
      · exact h
      · exact (hnot h).elim
    exact ordinal_le_lt_mem hvO heO (hlim g hgW).1.1 hle (hgClosure.2 i hig)
  have hfixed := (hF a haW).fixed_of_limit_closure hga (hlim g hgW).1 (hlim g hgW).2 hcoord
  exact havoid a haW g hga (hfixed.symm ▸ hgW)

/-!
## Turning nonreflection into avoiding normal sequences

At a regular stage $\alpha$ where $W\cap\alpha$ is
nonstationary, choose a club in $\alpha$ avoiding it. Its
unique normal enumeration has domain $\alpha$ and avoids
$W$ at every value. All such graphs are bounded by the common
set $\mathcal P(\kappa\times\kappa)$, so an explicit
Choice application assembles them into one internal family.

The variable-coordinate theorem supplies a regressive coordinate
with stationary high tails. The previously proved fibre criterion
then partitions any containing carrier subset into exactly
$\kappa$ stationary pieces, including its leftover points.
-/

/-- **Source:** Jech, Chapter 8, nonreflecting regular case in Theorem 8.10, p.95.
**Statement:** A stationary set of regular uncountable stages, nonreflecting at each of its members, yields an exact stationary partition of any containing carrier subset.
**Proof:** Select normal enumerations of locally avoiding clubs, apply the variable-coordinate theorem, and use the high stationary fibre partition construction.
**Formalization:** Bounds all selected enumeration graphs in the power set of the ambient square and restricts each coordinate to its valid domain.
**Axiom note:** The explicit Choice argument is used for the normal-sequence family and subsequent pressing down. -/
theorem stationary_partition_of_nonreflecting_regular (hAC : AxiomOfChoice V)
    {k S W : V} (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k)
    (hS : S ⊆ˢ k) (hW : IsStationary k W) (hWS : W ⊆ˢ S)
    (hreg : ∀ a, a ∈ˢ W → IsRegularCardinal a ∧ (omega : V) ∈ˢ a)
    (hnon : ∀ a, a ∈ˢ W → ¬ IsStationary a (inter W a)) :
    ∃ P, IsStationaryPartition P k S := by
  obtain ⟨F, _, hF⟩ := hAC.select W (power (prod k k))
    (fun a s => IsNormalOn s a ∧ ∀ i, i ∈ˢ a → ¬ value s i ∈ˢ W) (by
      intro a ha
      obtain ⟨C, hC, hav⟩ := (nonstationary_iff_avoidingClub (inter_subset_right W a)).mp (hnon a ha)
      have hn := clubEnumeration_normal (hreg a ha).1 hC
      have hi := clubEnumeration_isomorphism (hreg a ha).1 hC
      refine ⟨clubEnumeration C, mem_power.mpr ?_, hn, ?_⟩
      · intro p hp
        obtain ⟨i, hii, y, hya, rfl⟩ := mem_prod.mp (function_subset_prod hn.function p hp)
        exact kpair_mem_prod.mpr ⟨hk.1.ordinal.transitive _ _ (hW.subset a ha) hii,
          hk.1.ordinal.transitive _ _ (hW.subset a ha) hya⟩
      · intro i hii hvalW
        exact hav _ (mem_inter.mpr ⟨hvalW, function_value_mem hn.function hii⟩)
          (function_value_mem hi.1.1 hii))
  have hpoints : ∀ a, a ∈ˢ W → IsLimitOrdinal a ∧ a ≠ empty := by
    intro a ha
    have hr := hreg a ha
    exact ⟨infinite_cardinal_isLimit hr.1.1
      ((ordinal_infinite_iff_omega_subset hr.1.1.ordinal).mpr hr.1.2.1), ne_empty_of_mem hr.2⟩
  obtain ⟨i, _, hhigh⟩ := variable_normal_high_coordinate hAC hk hu hW hpoints
    (fun a ha => (hF a ha).1) (fun a ha => (hF a ha).2)
  let T := coordinateDomain k W i
  let f := cofinalCoordinate F T i
  have hTS : T ⊆ˢ S := fun a ha => hWS a (mem_coordinateDomain.mp ha).1
  have hf : IsRegressiveOn f T := by
    refine ⟨graph_isFunction _ _, dom_graph _ _, ?_, ?_⟩
    · intro a ha
      have hh := mem_coordinateDomain.mp ha
      rw [show value f a = value (value F a) i from value_graph_on T _ ha]
      exact (hF a hh.1).1.ordinal.mem (function_value_mem (hF a hh.1).1.function hh.2.2)
    · intro a ha _
      have hh := mem_coordinateDomain.mp ha
      rw [show value f a = value (value F a) i from value_graph_on T _ ha]
      exact function_value_mem (hF a hh.1).1.function hh.2.2
  exact stationaryPartition_of_highValues hAC hk hu hS hTS hf hhigh

/-!
## Theorem 8.10: every stationary set splits

**Statement.** Every stationary subset of a regular uncountable
cardinal $\kappa$ is the disjoint union of $\kappa$
stationary subsets.

The argument now separates the two possible cofinality patterns.
First keep only positive limit points above $\omega$, which
is a club restriction and preserves stationarity. If the points
whose cofinality is smaller than themselves form a stationary
part, the singular-ordinal reduction applies. Otherwise the
remaining stationary part consists of regular uncountable
cardinals. Lemma 8.9 supplies stationary nonreflection points
there, and the variable-coordinate construction handles them.

<details class="proof" markdown="1">
<summary>Assembling the cases</summary>

At a positive limit ordinal, cofinality is an infinite regular
cardinal and is at most the ordinal. Thus failure of strict
inequality means equality and makes that ordinal regular.
The final-segment restriction above $\omega$ gives the needed
uncountability of these regular stages.

Apply Lemma 8.9 to this regular stationary part $R$, obtaining
$T\subseteq R$ such that $R\cap\alpha$ is nonstationary
for every $\alpha\in T$. Its subset $T\cap\alpha$ is
also nonstationary. The previous theorem partitions the original
stationary set, using the stationary fibres inside $T$ and the
default label for everything left over. Each case returns a
single internal graph with pairwise disjoint stationary values
and union equal to the full original set.

</details>
-/

/-- **Source:** Jech, Chapter 8, Theorem 8.10 (Solovay), p.95.
**Statement:** Every stationary subset of a regular uncountable cardinal admits an exact cardinal-indexed partition into pairwise disjoint stationary sets.
**Proof:** Restrict to positive limits above omega, split according to strictness of cofinality, use Fodor's fixed-cofinality case on one side and stationary nonreflection plus variable normal sequences on the other.
**Formalization:** Returns the complete internal partition structure, including exact union coverage and all size/domain boundaries.
**Axiom note:** Every simultaneous selection and pressing-down application consumes the explicit Choice premise. -/
theorem solovay_stationary_partition (hAC : AxiomOfChoice V) {k A : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hA : IsStationary k A) :
    ∃ P, IsStationaryPartition P k A := by
  have hkl := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  have hlimClub := isClub_limitPoints hk hu (isClub_whole hkl).unbounded
  have htail := isClub_finalSegment hkl hu
  let B := inter A (inter (limitPoints k k) (finalSegment k omega))
  have hB : IsStationary k B := hA.inter_club (hlimClub.inter htail hk hu) hk hu
  have hBA : B ⊆ˢ A := inter_subset_left _ _
  have hpoints : ∀ a, a ∈ˢ B → IsLimitOrdinal a ∧ a ≠ empty ∧ (omega : V) ∈ˢ a := by
    intro a ha
    have hh := mem_inter.mp (mem_inter.mp ha).2
    have hp := (mem_limitPoints.mp hh.1).2
    exact ⟨hp.1, hp.2.1, (mem_finalSegment.mp hh.2).2⟩
  rcases hB.either_part hk hu (fun a => cofinality a ∈ˢ a) with hsing | hregular
  · apply stationary_partition_of_regressive_cofinality hAC hk hu hA.subset hsing
      (Subset.trans sep_subset hBA)
    intro a ha
    have hh := mem_sep.mp ha
    have hp := hpoints a hh.1
    exact ⟨hp.1, hp.2.1, hh.2⟩
  · let R := sep B (fun a => ¬ cofinality a ∈ˢ a)
    have hreg : ∀ a, a ∈ˢ R → IsRegularCardinal a ∧ (omega : V) ∈ˢ a := by
      intro a ha
      have hh := mem_sep.mp ha
      have hp := hpoints a hh.1
      have hc := cofinality_regular hp.1 hp.2.1
      have hle := cofinality_le hp.1 hp.2.1
      have he : cofinality a = a := by
        rcases (hc.1.ordinal.subset_iff hp.1.1).mp hle with he | hlt
        · exact he
        · exact (hh.2 hlt).elim
      exact ⟨he ▸ hc, hp.2.2⟩
    have hT := stationary_nonreflection hk hu hregular hreg
    have hTA : nonreflectionPoints R ⊆ˢ A :=
      Subset.trans sep_subset (Subset.trans sep_subset hBA)
    apply stationary_partition_of_nonreflecting_regular hAC hk hu hA.subset hT hTA
      (fun a ha => hreg a (mem_nonreflectionPoints.mp ha).1)
    intro a ha hstat
    have hnon := (mem_nonreflectionPoints.mp ha).2
    apply hnon
    apply hstat.mono ?_ (inter_subset_right R a)
    intro x hx
    have hh := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_nonreflectionPoints.mp hh.1).1, hh.2⟩

end Jech.Chapter08
