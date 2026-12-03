import Jech.Chapter08.SilverProfiles
import Jech.Chapter08.ClosurePoints
import Jech.Chapter05.SingularCardinalHypothesis

/-!
# Closing the local power bounds

## Why normality matters in Silver's argument

The preceding family lemmas turn stationary coordinate estimates
into a bound on a full function space. We now obtain those
estimates from the hypotheses of Lemma 8.14. Write
$\lambda=\operatorname{cf}\kappa$ and let
$\langle\kappa_i:i<\lambda\rangle$ be the given normal
cofinal cardinal sequence. At a positive limit index $a$,
normality says that $\kappa_a$ is the supremum of the earlier
values. In particular its cofinality is at most $a$, and thus
strictly below $\lambda$.

There is a club of positive limit indices $a$ for which every
smaller cardinal $\mu<\kappa_a$ satisfies
$\mu^\lambda<\kappa_a$. The point is that the global power
bound can be closed locally. For each $i$ choose the least later
coordinate whose value exceeds $\kappa_i^\lambda$. Any
positive limit index closed under this assignment has the
required local property.

On a final segment we also have $\lambda<\kappa_a$.
The cardinal-power calculation from Chapter 5 then identifies
$\kappa_a^\lambda$ with
$\kappa_a^{\operatorname{cf}\kappa_a}$. Intersecting this
club with the stationary set in Lemma 8.14 gives exactly the
successor-power coordinates required by the profile argument.

<details class="proof" markdown="1">
<summary>The local closure argument</summary>

Given $\mu<\kappa_a$, continuity first places $\mu$ below
some $\kappa_i$ with $i<a$. Closure supplies an index
$j<a$ with $\kappa_i^\lambda<\kappa_j$. Monotonicity of
cardinal powers gives
$\mu^\lambda\leq\kappa_i^\lambda<\kappa_j<\kappa_a$.
For closedness of the set of such indices, move above this same
$i$ to a previously closed index below the proposed limit point.
Its local bound is already below the final sequence value.

All choices here are least positions in an actual ordinal
domain. The argument adds no new choice assumption beyond the
explicit Axiom of Choice already used by cardinal arithmetic.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private theorem ordinal_le_lt_mem {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive b a hbc hm

/-- **Source:** Jech, Chapter 8, normal sequence estimates in Lemma 8.14, pp.96–98.
**Statement:** Each index of a strictly increasing cardinal sequence is at most its value.
**Proof:** Map its earlier indices increasingly into that value and compare ordinal order types.
**Formalization:** Uses the actual initial-domain graph rather than identifying indices and values. -/
theorem IsNormalCardinalSequence.index_le_value {K l k a : V}
    (hK : IsNormalCardinalSequence K l k) (ha : a ∈ˢ l) : a ⊆ˢ value K a := by
  have hao := hK.cofinal.2.1.1.mem ha
  have hsub := hK.cofinal.2.1.1.subset_of_mem ha
  have h := orderType_le_of_increasing_assignment hao.wellOrder
    (hK.cardinal a ha).ordinal (value K)
    (fun i hi => hK.cofinal.2.2.2 i (hsub i hi) a ha hi)
    (fun i hi j hj hij => hK.cofinal.2.2.2 i (hsub i hi) j (hsub j hj) hij)
  rwa [orderType_ordinal hao] at h

/-- **Source:** Jech, Chapter 8, continuity of the normal sequence in Lemma 8.14, pp.96–98.
**Statement:** At a positive limit index the earlier values form a cofinal map into the current value.
**Proof:** Strict increase supplies the range bound and continuity supplies its supremum.
**Formalization:** The restricted prefix is an actual graph with the exact initial ordinal domain. -/
theorem IsNormalCardinalSequence.limit_prefix {K l k a : V}
    (hK : IsNormalCardinalSequence K l k) (ha : a ∈ˢ l)
    (hal : IsLimitOrdinal a) (han : a ≠ empty) :
    IsCofinalMap (graph a (value K)) a (value K a) := by
  refine ⟨graph_isFunctionFrom ?_, (hK.continuous a ha hal han).symm⟩
  intro i hi
  exact hK.cofinal.2.2.2 i (hK.cofinal.2.1.1.transitive a i ha hi) a ha hi

/-- **Source:** Jech, Chapter 8, cofinality bounds at limit indices, pp.97–98.
**Statement:** A positive limit coordinate is infinite; its cofinality equals that of the index and is at most the index.
**Proof:** The coordinate dominates its index, and its strictly increasing prefix is cofinal by normality.
**Formalization:** Establishes both the exact cofinality identity and the weaker bound needed by the power calculation. -/
theorem IsNormalCardinalSequence.limit_cofinality {K l k a : V}
    (hK : IsNormalCardinalSequence K l k) (ha : a ∈ˢ l)
    (hal : IsLimitOrdinal a) (han : a ≠ empty) :
    (omega : V) ⊆ˢ value K a ∧ cofinality (value K a) = cofinality a ∧
      cofinality (value K a) ⊆ˢ a := by
  have hω := Subset.trans (omega_subset_nonzero_limit hal han) (hK.index_le_value ha)
  have hc := hK.cardinal a ha
  have hlim := infinite_cardinal_isLimit hc ((ordinal_infinite_iff_omega_subset hc.ordinal).mpr hω)
  have hne := ne_empty_of_mem (hω _ empty_mem_omega)
  have hp := hK.limit_prefix ha hal han
  refine ⟨hω, ?_, cofinality_le_of_cofinalMap hlim hne hal.1 hp⟩
  apply (cofinality_eq_of_nondecreasing hlim hne hal han hp ?_).symm
  intro i hi j hj hij
  rw [value_graph_on a (value K) hi, value_graph_on a (value K) hj]
  have hil := hK.cofinal.2.1.1.transitive a i ha hi
  have hjl := hK.cofinal.2.1.1.transitive a j ha hj
  exact (hK.cardinal j hjl).ordinal.subset_of_mem (hK.cofinal.2.2.2 i hil j hjl hij)

/-- **Source:** Jech, Chapter 8, the closure club C in the general proof of Lemma 8.14, p.98.
**Definition:** The power-closure indices are positive limits whose sequence values contain every smaller-cardinal power at the common exponent.
**Rationale:** At these coordinates the Chapter 5 calculation reduces the displayed power to gimel.
**Formalization:** Both cardinal quantification and strict bounds are retained in the predicate. -/
noncomputable def silverPowerClosureIndices (hAC : AxiomOfChoice V) (l K : V) : V :=
  sep l (fun a => IsLimitOrdinal a ∧ a ≠ empty ∧
    ∀ m, IsCardinal m → m ∈ˢ value K a → cardinalPow hAC m l ∈ˢ value K a)

/-- **Source:** Jech, Chapter 8, closedness of the power-closure club, p.98.
**Statement:** The positive-limit power-closure indices of a normal cardinal sequence form a closed subset of its domain.
**Proof:** Place a smaller cardinal below an earlier sequence value and then below a power-closed index approaching the limit point.
**Formalization:** Proves closedness of the exact displayed set, not merely the existence of a club contained in it. -/
theorem silverPowerClosureIndices_closed (hAC : AxiomOfChoice V) {l K k : V}
    (hK : IsNormalCardinalSequence K l k) :
    IsClosedIn l (silverPowerClosureIndices hAC l K) := by
  refine ⟨sep_subset, ?_⟩
  intro a ha hp
  refine mem_sep.mpr ⟨ha, hp.1, hp.2.1, ?_⟩
  intro m hm hma
  have hprefix := hK.limit_prefix ha hp.1 hp.2.1
  obtain ⟨i, hi, hmi⟩ := (cofinalMap_iff_above (hK.cardinal a ha).ordinal hprefix.1).mp
    hprefix m hma
  rw [value_graph_on a (value K) hi] at hmi
  obtain ⟨b, hb, hba, hib⟩ := (isLimitPoint_iff_above hp.1 hp.2.1).mp hp i hi
  have hbd := mem_sep.mp hb
  have hil := hK.cofinal.2.1.1.transitive a i ha hi
  have hmb := (hK.cardinal b hbd.1).ordinal.transitive (value K i) m
    (hK.cofinal.2.2.2 i hil b hbd.1 hib) hmi
  exact (hK.cardinal a ha).ordinal.transitive (value K b) (cardinalPow hAC m l)
    (hK.cofinal.2.2.2 b hbd.1 a ha hba) (hbd.2.2.2 m hm hmb)

/-- **Source:** Jech, Chapter 8, the club C in the general proof of Lemma 8.14, p.98.
**Statement:** If every coordinate power is below the target, the exact set of positive-limit power-closure indices is club.
**Proof:** For each coordinate take the least index above its power and close positive limit indices under that internal self-function.
**Formalization:** Uses the previously proved closure-point club and establishes the exact source closure set's unboundedness. -/
theorem silverPowerClosureIndices_isClub (hAC : AxiomOfChoice V) {l K k : V}
    (hl : IsRegularCardinal l) (hu : (omega : V) ∈ˢ l) (hk : IsCardinal k)
    (hK : IsNormalCardinalSequence K l k)
    (hp : ∀ i, i ∈ˢ l → cardinalPow hAC (value K i) l ∈ˢ k) :
    IsClub l (silverPowerClosureIndices hAC l K) := by
  let H := fun i => ordinalLeast l (fun j => cardinalPow hAC (value K i) l ∈ˢ value K j)
  have hH : ∀ i, i ∈ˢ l → H i ∈ˢ l ∧ cardinalPow hAC (value K i) l ∈ˢ value K (H i) := by
    intro i hi
    obtain ⟨j, hj, hpj⟩ := (cofinalMap_iff_above hk.ordinal hK.cofinal.1.1).mp
      hK.cofinal.1 _ (hp i hi)
    exact (ordinalLeast_spec hl.1.ordinal _ ⟨j, hj, hpj⟩).imp_right And.left
  have hmap := graph_isFunctionFrom (fun i hi => (hH i hi).1)
  have hcl := closurePoints_isClub hl hu hmap
  have hlim := hK.cofinal.2.1
  have hpos := isClub_limitPoints hl hu (isClub_whole hlim).unbounded
  have hboth := hcl.inter hpos hl hu
  have hsub : inter (closurePoints l (graph l H)) (limitPoints l l) ⊆ˢ
      silverPowerClosureIndices hAC l K := by
    intro a ha
    have hca := mem_closurePoints.mp (mem_inter.mp ha).1
    have hpa := (mem_limitPoints.mp (mem_inter.mp ha).2).2
    refine mem_sep.mpr ⟨hca.1, hpa.1, hpa.2.1, ?_⟩
    intro m hm hma
    have hprefix := hK.limit_prefix hca.1 hpa.1 hpa.2.1
    obtain ⟨i, hi, hmi⟩ := (cofinalMap_iff_above (hK.cardinal a hca.1).ordinal hprefix.1).mp
      hprefix m hma
    rw [value_graph_on a (value K) hi] at hmi
    have hil := hl.1.ordinal.transitive a i hca.1 hi
    have hHa := hca.2 i hi
    rw [value_graph_on l H hil] at hHa
    have hpower : cardinalPow hAC m l ⊆ˢ cardinalPow hAC (value K i) l :=
      cardinalPow_mono_base hAC l (cardinalLE_of_subset ((hK.cardinal i hil).ordinal.subset_of_mem hmi))
    have hpk : cardinalPow hAC (value K i) l ∈ˢ value K a :=
      (hK.cardinal a hca.1).ordinal.transitive _ _
        (hK.cofinal.2.2.2 (H i) (hH i hil).1 a hca.1 hHa) (hH i hil).2
    exact ordinal_le_lt_mem (cardinality_isCardinal hAC (functionSet l m)).ordinal
      (cardinality_isCardinal hAC (functionSet l (value K i))).ordinal
      (hK.cardinal a hca.1).ordinal hpower hpk
  refine ⟨silverPowerClosureIndices_closed hAC hK, ?_⟩
  apply (cofinalSubset_iff_above hl.1.ordinal sep_subset).mpr
  intro x hx
  obtain ⟨a, ha, hxa⟩ := (cofinalSubset_iff_above hl.1.ordinal hboth.subset).mp hboth.unbounded x hx
  exact ⟨a, hsub a ha, hxa⟩

/-!
## Lemma 8.14: the general Silver power bound

**Statement.** Let $\kappa$ be singular with uncountable
cofinality $\lambda$. Suppose $\mu^\lambda<\kappa$
for every cardinal $\mu<\kappa$. Let
$\langle\kappa_a:a<\lambda\rangle$ be a normal cofinal
sequence of cardinals. If

$$\{a<\lambda:
  \kappa_a^{\operatorname{cf}\kappa_a}=\kappa_a^+\}$$

is stationary, then $\kappa^\lambda=\kappa^+$.

This is the full general-cofinality lemma. The special sequence
of alephs indexed by $\omega_1$ used to simplify the printed
proof is not an extra assumption.

<details class="proof" markdown="1">
<summary>Proof</summary>

Intersect the given stationary set with the power-closure club
and with a final segment on which $\kappa_a>\lambda$.
At every remaining coordinate the Chapter 5 power formula gives
$\kappa_a^\lambda=\kappa_a^{\operatorname{cf}\kappa_a}
=\kappa_a^+$. The truncation profiles and Lemma 8.15 give
$\kappa^\lambda\leq\kappa^+$. König's strict inequality
$\kappa<\kappa^{\operatorname{cf}\kappa}$ gives the reverse
successor-cardinal bound, hence equality.

</details>
-/

/-- **Source:** Jech, Chapter 8, Lemma 8.14, pp.96–98.
**Statement:** The source's small-power and stationary local-gimel assumptions imply the successor value of the singular cardinal's cofinality power.
**Proof:** Intersect with the verified power-closure club and a sufficiently high final segment, reduce coordinate powers to gimel, apply the full profile bound, and use König for the lower bound.
**Formalization:** Uses the exact normal internal cardinal sequence and the actual cofinality as exponent; no special aleph-index representation is assumed.
**Axiom note:** Axiom of Choice is explicit through cardinal arithmetic and the verified function-family comparison. -/
theorem lemma_8_14 (hAC : AxiomOfChoice V) {k K : V}
    (hk : IsSingularCardinal k) (hu : (omega : V) ∈ˢ cofinality k)
    (hclosed : ∀ m, IsCardinal m → m ∈ˢ k → cardinalPow hAC m (cofinality k) ∈ˢ k)
    (hK : IsNormalCardinalSequence K (cofinality k) k)
    (hS : IsStationary (cofinality k)
      (sep (cofinality k) (fun a => gimel hAC (value K a) = cardinalSuccessor (value K a)))) :
    cardinalPow hAC k (cofinality k) = cardinalSuccessor k := by
  have hkl := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  have hkn := ne_empty_of_mem (hk.2.1 _ empty_mem_omega)
  have hl := cofinality_regular hkl hkn
  have hp := fun i hi => hclosed (value K i) (hK.cardinal i hi) (function_value_mem hK.cofinal.1.1 hi)
  have hC := silverPowerClosureIndices_isClub hAC hl hu hk.1 hK hp
  obtain ⟨q, hq, hlq⟩ := (cofinalMap_iff_above hk.1.ordinal hK.cofinal.1.1).mp hK.cofinal.1
    (cofinality k) hk.2.2
  have htail := isClub_finalSegment hK.cofinal.2.1 hq
  have hT := hS.inter_club (hC.inter htail hl hu) hl hu
  have hgood : IsStationary (cofinality k) (silverPowerCoordinates hAC (cofinality k) K) := by
    apply hT.mono ?_ sep_subset
    intro a ha
    have hsa := mem_sep.mp (mem_inter.mp ha).1
    have hca := mem_sep.mp (mem_inter.mp (mem_inter.mp ha).2).1
    have hqa := (mem_finalSegment.mp (mem_inter.mp (mem_inter.mp ha).2).2).2
    have hlKa := (hK.cardinal a hsa.1).ordinal.transitive _ _
      (hK.cofinal.2.2.2 q hq a hsa.1 hqa) hlq
    have hdata := hK.limit_cofinality hsa.1 hca.2.1 hca.2.2.1
    refine mem_sep.mpr ⟨hsa.1, ne_empty_of_mem hlKa, ?_⟩
    rw [cardinalPow_eq_gimel_of_closed_bases hAC (hK.cardinal a hsa.1) hl.1
      hdata.1 hl.2.1 hlKa (Subset.trans hdata.2.2 (hl.1.ordinal.subset_of_mem hsa.1)) hca.2.2.2]
    exact hsa.2
  exact Subset.antisymm (silver_power_le_successor hAC hl hu hk.1 hk.2.1 hK hp hgood)
    (cardinalSuccessor_le_gimel hAC hk.1 hk.2.1)

end Jech.Chapter08
