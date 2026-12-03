import Jech.Chapter08.TraceQuotient
import Jech.Chapter05.DependentChoice

/-!
# The reflection comparison is well founded

## Theorem 8.20

**Statement.** The comparison of stationary subsets by
reflection is well founded. Equivalently, every nonempty
family of stationary subsets has a member with no smaller
member in that family. The same holds on the actual stationary
quotient classes.

Suppose there were an infinite descending sequence
$A_0>A_1>A_2>\cdots$. For each step, choose a club $C_n$
such that $A_n\cap C_n\subseteq\operatorname{Tr}(A_{n+1})$.
Refining the sets by clubs makes these almost-inclusions
literal trace inclusions. The least points of the refined
stationary sets would then form a descending sequence of
ordinals, which is impossible.

<details class="proof" markdown="1">
<summary>Refining all steps at once</summary>

The source intersects $A_n$ with the successive derived clubs
$C_n$, $\operatorname{Lim}(C_{n+1})$,
$\operatorname{Lim}^2(C_{n+2})$, and so on. We can package
the same limit-point argument with a common club. Put
$D=\bigcap_{n<\omega}C_n$, let
$L=\operatorname{Lim}(D)$, and put $B_n=A_n\cap L$.
Both $D$ and $L$ are club, so every $B_n$ is stationary.

If $\alpha\in B_n$, then closedness gives
$\alpha\in D\subseteq C_n$, hence
$\alpha\in\operatorname{Tr}(A_{n+1})$. In particular
$\operatorname{cf}\alpha>\omega$. Because $\alpha$ is a
limit point of $D$, the restriction $D\cap\alpha$ is club
in $\alpha$; its limit points are exactly $L\cap\alpha$
and are club there. Therefore
$B_{n+1}\cap\alpha=A_{n+1}\cap L\cap\alpha$ is
stationary. We have proved
$B_n\subseteq\operatorname{Tr}(B_{n+1})$.

Let $\alpha_n$ be the least member of $B_n$. Local
stationarity below $\alpha_n$ supplies a member of
$B_{n+1}$ below $\alpha_n$, and so
$\alpha_{n+1}<\alpha_n$. All selections of least ordinals
are canonical and form an actual internal sequence.

The argument first excludes internal descending omega
sequences. To obtain the book's full subset-minimality notion
of well-foundedness, we use the previously proved implication
from Dependent Choice; the explicit Axiom of Choice premise
supplies DC. Finally the representative bridge transports
minimality to actual quotient classes without selecting a
representative simultaneously for every class.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

private theorem ordinal_le_lt_mem {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive b a hbc hm

/-- **Source:** Jech, Chapter 8, derived-club restrictions in the proof of Theorem 8.20, p.100.
**Statement:** At an uncountable-cofinality limit point of a club, the restricted set of its limit points is club in that point.
**Proof:** Restrict the original club below the limit point, take its local limit-point club, and use the exact restriction identity.
**Formalization:** This is the local derivative fact underlying both the printed refinement and the common-club refinement. -/
theorem limitPoints_club_below {k C a : V} (hk : IsOrdinal k) (hC : IsClub k C)
    (ha : a ∈ˢ limitPoints k C) (hu : (omega : V) ∈ˢ cofinality a) :
    IsClub a (inter (limitPoints k C) a) := by
  have hd := mem_limitPoints.mp ha
  have hCa := hC.toIsClosedIn.club_below_limitPoint hk hd.1 hd.2
  have hL := limitPoints_isClub_ordinal hd.2.1 hd.2.2.1 hu hCa.unbounded
  rwa [← limitPoints_restrict hk hd.1] at hL

/-- **Source:** Jech, Chapter 8, stationary refinement in the proof of Theorem 8.20, p.100.
**Definition:** The refined stage is the original stage intersected with the limit points of the common intersection of the witnessing clubs.
**Rationale:** A single derived common club makes all consecutive almost-reflection steps literal.
**Formalization:** The common intersection and each refined stage are actual internal sets. -/
noncomputable def reflectionClubRefinement (k A C n : V) : V :=
  inter (value A n) (limitPoints k (indexedInter k omega C))

/-- **Source:** Jech, Chapter 8, literal trace inclusions in Theorem 8.20, p.100.
**Statement:** A sequence of stationary sets with club-witnessed descending reflection steps has stationary refinements each included in the trace of the next refinement.
**Proof:** Intersect all witnessing clubs, take its club of limit points, and use the local derived-club restriction at each reflection point.
**Formalization:** Proves both stationarity and literal inclusion for every actual omega coordinate. -/
theorem reflectionClubRefinement_spec {k A C : V} (hk : IsRegularCardinal k)
    (hu : (omega : V) ∈ˢ k) (hA : IsFunctionFrom A omega (stationarySubsets k))
    (hC : ∀ n, n ∈ˢ (omega : V) → IsClub k (value C n))
    (hstep : ∀ n, n ∈ˢ (omega : V) → ∀ a, a ∈ˢ value A n → a ∈ˢ value C n →
      a ∈ˢ stationaryTrace k (value A (vsucc n))) :
    ∀ n, n ∈ˢ (omega : V) → IsStationary k (reflectionClubRefinement k A C n) ∧
      reflectionClubRefinement k A C n ⊆ˢ stationaryTrace k (reflectionClubRefinement k A C (vsucc n)) := by
  let D := indexedInter k omega C
  have hD : IsClub k D := isClub_indexedInter hk hu hu hC
  have hL := isClub_limitPoints hk hu hD.unbounded
  have hstat : ∀ n, n ∈ˢ (omega : V) → IsStationary k (reflectionClubRefinement k A C n) := by
    intro n hn
    exact (mem_stationarySubsets.mp (function_value_mem hA hn)).inter_club hL hk hu
  intro n hn
  refine ⟨hstat n hn, ?_⟩
  intro a ha
  have haA := (mem_inter.mp ha).1
  have haL := (mem_inter.mp ha).2
  have hpa := mem_limitPoints.mp haL
  have haD := hD.mem_of_limitPoint a hpa.1 hpa.2
  have haC := (mem_indexedInter.mp haD).2 n hn
  have haTr := mem_stationaryTrace.mp (hstep n hn a haA haC)
  have hlocalL := limitPoints_club_below hk.1.ordinal hD haL haTr.2.1
  have hlocal := haTr.2.2.inter_club_ordinal hlocalL hpa.2.1 hpa.2.2.1 haTr.2.1
  refine mem_stationaryTrace.mpr ⟨hpa.1, haTr.2.1, hlocal.mono ?_ (inter_subset_right _ a)⟩
  intro x hx
  have hleft := mem_inter.mp (mem_inter.mp hx).1
  have hright := mem_inter.mp (mem_inter.mp hx).2
  exact mem_inter.mpr ⟨mem_inter.mpr ⟨hleft.1, hright.1⟩, hleft.2⟩

/-- **Source:** Jech, Chapter 8, descending-minima contradiction in Theorem 8.20, p.100.
**Statement:** There is no internal omega sequence of stationary sets descending in the reflection comparison.
**Proof:** Select witnessing clubs, form the stationary common-club refinements, and take their least members; literal trace inclusion forces those minima to descend as ordinals.
**Formalization:** Both the original sequence and the contradictory minima sequence are actual full-domain internal graphs.
**Axiom note:** Choice is used explicitly to select the countable family of witnessing clubs. -/
theorem stationaryBelow_no_descending (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    ¬ ∃ A : V, IsFunctionFrom A omega (stationarySubsets k) ∧
      ∀ n, n ∈ˢ (omega : V) → StationaryBelow k (value A (vsucc n)) (value A n) := by
  rintro ⟨A, hA, hdesc⟩
  obtain ⟨C, _, hC⟩ := hAC.select (omega : V) (power k)
    (fun n X => IsClub k X ∧ ∀ a, a ∈ˢ value A n → a ∈ˢ X →
      a ∈ˢ stationaryTrace k (value A (vsucc n))) (by
        intro n hn
        obtain ⟨_, _, X, hX, hstep⟩ := stationaryBelow_iff_club.mp (hdesc n hn)
        exact ⟨X, mem_power.mpr hX.subset, hX, hstep⟩)
  have hB := reflectionClubRefinement_spec hk hu hA (fun n hn => (hC n hn).1)
    (fun n hn => (hC n hn).2)
  have hkl := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  let M := fun n => ordinalLeast k (fun a => a ∈ˢ reflectionClubRefinement k A C n)
  have hM : ∀ n, n ∈ˢ (omega : V) → M n ∈ˢ k ∧ M n ∈ˢ reflectionClubRefinement k A C n ∧
      ∀ a, a ∈ˢ reflectionClubRefinement k A C n → M n ⊆ˢ a := by
    intro n hn
    obtain ⟨a, ha⟩ := (hB n hn).1.inhabited hkl
    have hspec := ordinalLeast_spec hk.1.ordinal (fun a => a ∈ˢ reflectionClubRefinement k A C n)
      ⟨a, (hB n hn).1.subset a ha, ha⟩
    refine ⟨hspec.1, hspec.2.1, ?_⟩
    intro x hx
    rcases hspec.2.2 x ((hB n hn).1.subset x hx) hx with he | hm
    · exact he ▸ Subset.refl _
    · exact (hk.1.ordinal.mem ((hB n hn).1.subset x hx)).subset_of_mem hm
  have hMf : IsFunctionFrom (graph omega M) omega k := graph_isFunctionFrom (fun n hn => (hM n hn).1)
  apply hk.1.ordinal.wellOrder.no_descending_sequence
  refine ⟨graph omega M, hMf, ?_⟩
  intro n hn
  rw [value_graph_on omega M hn, value_graph_on omega M (vsucc_mem_omega hn)]
  have href := mem_stationaryTrace.mp ((hB n hn).2 (M n) (hM n hn).2.1)
  have hpos := positive_limit_of_cofinality_ne_empty (hk.1.ordinal.mem (hM n hn).1)
    (ne_empty_of_mem href.2.1)
  obtain ⟨x, hx⟩ := href.2.2.inhabited hpos.1
  have hxb := (mem_inter.mp hx).1
  have hxn := (mem_inter.mp hx).2
  exact ordinal_le_lt_mem (hk.1.ordinal.mem (hM (vsucc n) (vsucc_mem_omega hn)).1)
    (hpos.1.1.mem hxn) hpos.1.1 ((hM (vsucc n) (vsucc_mem_omega hn)).2.2 x hxb) hxn

/-- **Source:** Jech, Chapter 8, Theorem 8.20 (Jech), p.100.
**Statement:** The reflection comparison is well founded on the actual set of stationary subsets.
**Proof:** The descending-sequence contradiction and the established DC equivalence give subset minimality.
**Formalization:** The conclusion is the Chapter 2 IsWellFoundedOn predicate, not merely absence of a displayed descending sequence.
**Axiom note:** The explicit Axiom of Choice premise supplies both the club selections and Dependent Choice. -/
theorem theorem_8_20 (hAC : AxiomOfChoice V) {k : V} (hk : IsRegularCardinal k)
    (hu : (omega : V) ∈ˢ k) : IsWellFoundedOn (StationaryBelow k) (stationarySubsets k) :=
  wellFounded_of_no_descending hAC.dependentChoice (stationaryBelow_no_descending hAC hk hu)

/-- **Source:** Jech, Chapter 8, well-founded quotient ordering in Theorem 8.20, p.100.
**Statement:** The reflection comparison on actual stationary quotient classes is well founded.
**Proof:** Pull a nonempty class family back to all of its stationary representatives, take a minimal representative, and use the exact class-comparison bridge.
**Formalization:** The preimage contains all representatives, so no global selection of one representative per class is needed. -/
theorem stationaryClassBelow_wellFounded (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    IsWellFoundedOn (StationaryClassBelow k) (stationaryQuotient k) := by
  intro U hU hne
  let X := sep (stationarySubsets k) (fun S => setIdealClass k (nonstationaryIdeal k) S ∈ˢ U)
  have hXne : ∃ S, S ∈ˢ X := by
    obtain ⟨Q, hQ⟩ := hne
    obtain ⟨S, hS, he⟩ := mem_stationaryQuotient.mp (hU Q hQ)
    exact ⟨S, mem_sep.mpr ⟨mem_stationarySubsets.mpr hS, he ▸ hQ⟩⟩
  obtain ⟨S, hS, hmin⟩ := theorem_8_20 hAC hk hu X sep_subset hXne
  have hSd := mem_sep.mp hS
  have hs := mem_stationarySubsets.mp hSd.1
  refine ⟨setIdealClass k (nonstationaryIdeal k) S, hSd.2, ?_⟩
  intro Q hQ hQS
  obtain ⟨T, ht, he⟩ := mem_stationaryQuotient.mp (hU Q hQ)
  have hTX : T ∈ˢ X := mem_sep.mpr ⟨mem_stationarySubsets.mpr ht, he ▸ hQ⟩
  rw [he] at hQS
  exact hmin T hTX ((stationaryClassBelow_iff hk hu ht.subset hs.subset).mp hQS)

/-- **Source:** Jech, Chapter 8, set-coded quotient order in Theorem 8.20, p.100.
**Statement:** The actual ordered-pair graph on stationary quotient classes is well founded on its carrier.
**Proof:** Any graph predecessor is a predecessor under the already well-founded class predicate.
**Formalization:** Completes the relation-graph bridge for the source's well-founded quotient ordering. -/
theorem stationaryQuotientOrder_wellFounded (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    IsWellFoundedOn (RelationHolds (stationaryQuotientOrder k)) (stationaryQuotient k) := by
  intro U hU hne
  obtain ⟨Q, hQ, hmin⟩ := stationaryClassBelow_wellFounded hAC hk hu U hU hne
  refine ⟨Q, hQ, ?_⟩
  intro R hR hRQ
  exact hmin R hR (relationHolds_graph.mp hRQ).2.2

end Jech.Chapter08
