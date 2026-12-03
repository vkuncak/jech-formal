import Jech.Chapter07.Ultrafilters
import Jech.Chapter05.CardinalArithmeticSubsets
import Jech.Chapter05.SmallAvoidance

/-!
# Uniform ultrafilters and co-small sets

## Uniformity at regular and singular cardinals

An ultrafilter on a cardinal $\kappa$ is **uniform** when every one of
its members has cardinality $\kappa$. It therefore contains no smaller
subset. Since an ultrafilter decides every subset against its complement,
uniformity is equivalent to containing every co-small set:

$$X\subseteq\kappa,\quad |\kappa\setminus X|<\kappa
\quad\Longrightarrow\quad X\in D.$$

These co-small sets form a proper filter for every infinite cardinal,
including a singular one. Only finite unions of small exceptional sets
are needed here. Regularity would be needed to union an arbitrary family
of fewer than $\kappa$ small sets, but it is unnecessary for finite unions.
This distinction matters because the uniform-ultrafilter counting theorem
will apply to every infinite cardinal.

<details class="proof" markdown="1">
<summary>Finite exceptional sets of sizes below kappa remain small</summary>

At $\kappa=\omega$, smaller sets are finite and finite unions are finite.
If $\kappa>\omega$, bound the two member cardinals and $\omega$ by their
maximum $\mu<\kappa$. The disjoint tagged sum of the two sets has size at
most $\mu+\mu=\mu$, so their ordinary union also has size below $\kappa$.
The empty set is small, and subsets of small sets remain small. Thus the
small subsets form a proper ideal, and relative complementation gives the
co-small filter.

If a uniform ultrafilter omitted a co-small set, it would contain its
small complement, contradicting uniformity. Conversely, suppose an
ultrafilter contains the co-small filter. A member that were smaller
than $\kappa$ would have its complement in the ultrafilter as well, which
is impossible for a proper filter. Every member already injects into
$\kappa$, so exclusion of strict inequality gives the desired bijection.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private theorem union_le_sum (A B : V) :
    CardinalLE (binUnion A B) (cardinalSumCarrier A B) := by
  classical
  let F := fun x => if x ∈ˢ A then sumLeft x else sumRight x
  have hvalue : ∀ x, pairSecond (F x) = x := by
    intro x
    by_cases hx : x ∈ˢ A <;> simp only [F,hx,ite_true,ite_false,sumLeft,sumRight,pairSecond_kpair]
  refine ⟨graph (binUnion A B) F,graph_isInjectionFrom ?_ ?_⟩
  · intro x hx
    by_cases ha : x ∈ˢ A
    · simpa only [F,ite_eq_left ha] using sumLeft_mem (B := B) ha
    · simpa only [F,ite_eq_right ha] using sumRight_mem (A := A) ((mem_binUnion.mp hx).resolve_left ha)
  · intro x y _hx _hy he
    have h := congrArg pairSecond he
    rwa [hvalue x,hvalue y] at h

/-- **Source:** Jech, Chapter 7, finite consistency in (7.5), p.76.
**Statement:** The union of two sets of size below an infinite cardinal still has size below that cardinal.
**Proof:** At omega use finite unions; otherwise use the infinite maximum of both sizes and omega as a common smaller bound.
**Formalization:** No regularity assumption is imposed.
**Axiom note:** AC is explicit for cardinal representatives of arbitrary sets. -/
theorem cardinalLT_binUnion (hAC : AxiomOfChoice V) {A B k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (hA : CardinalLT A k) (hB : CardinalLT B k) : CardinalLT (binUnion A B) k := by
  have hcA : cardinality hAC A ∈ˢ k := by
    have h := (cardinality_lt_iff hAC).mpr hA
    rwa [cardinality_of_cardinal hAC hk] at h
  have hcB : cardinality hAC B ∈ˢ k := by
    have h := (cardinality_lt_iff hAC).mpr hB
    rwa [cardinality_of_cardinal hAC hk] at h
  by_cases he : k = omega
  · have hfA := (finiteSet_iff_cardinality_mem_omega hAC).mpr (he ▸ hcA)
    have hfB := (finiteSet_iff_cardinality_mem_omega hAC).mpr (he ▸ hcB)
    have hf := (finiteSet_iff_cardinality_mem_omega hAC).mp (finiteSet_binUnion hfA hfB)
    apply (cardinality_lt_iff hAC).mp
    rw [cardinality_of_cardinal hAC hk,he]
    exact hf
  have hωk : (omega : V) ∈ˢ k := by
    rcases (ordinal_omega.subset_iff hk.ordinal).mp hω with h | h
    · exact (he h.symm).elim
    · exact h
  let l := ordinalMax (cardinality hAC A) (cardinality hAC B)
  have hl : IsCardinal l := by
    change IsCardinal (ordinalMax (cardinality hAC A) (cardinality hAC B))
    rcases ordinalMax_eq_either (cardinality_isCardinal hAC A).ordinal
      (cardinality_isCardinal hAC B).ordinal with h | h
    · exact h.symm ▸ cardinality_isCardinal hAC A
    · exact h.symm ▸ cardinality_isCardinal hAC B
  have hlk : l ∈ˢ k := (ordinalMax_mem_iff
    (cardinality_isCardinal hAC A).ordinal (cardinality_isCardinal hAC B).ordinal hk.ordinal).mpr ⟨hcA,hcB⟩
  let m := ordinalMax l (omega : V)
  have hm : IsCardinal m := by
    change IsCardinal (ordinalMax l (omega : V))
    rcases ordinalMax_eq_either hl.ordinal ordinal_omega with h | h
    · exact h.symm ▸ hl
    · exact h.symm ▸ omega_isCardinal
  have hmk : m ∈ˢ k := (ordinalMax_mem_iff hl.ordinal ordinal_omega hk.ordinal).mpr ⟨hlk,hωk⟩
  have hwm : (omega : V) ⊆ˢ m := fun _ hx => mem_binUnion.mpr (Or.inr hx)
  have hAm : CardinalLE A m := (cardinality_equinumerous hAC A).cardinalLE.trans
    (cardinalLE_of_subset (fun _ hx => mem_binUnion.mpr (Or.inl (mem_binUnion.mpr (Or.inl hx)))))
  have hBm : CardinalLE B m := (cardinality_equinumerous hAC B).cardinalLE.trans
    (cardinalLE_of_subset (fun _ hx => mem_binUnion.mpr (Or.inl (mem_binUnion.mpr (Or.inr hx)))))
  have hu := (union_le_sum A B).trans (cardinalSum_le_infinite_cardinal hm hwm hAm hBm)
  apply cardinalLT_iff.mpr
  exact ⟨hu.trans (cardinalLE_of_subset (hk.ordinal.subset_of_mem hmk)),
    fun h => hk.not_cardinalLE_smaller hmk (h.trans hu)⟩

/-- **Source:** Jech, Chapter 7, small complements in equation (7.5), p.76.
**Definition:** The small-set family consists of carrier subsets that inject strictly below k.
**Rationale:** This defines the exceptional sets independently of a chosen cardinal-representative function.
**Formalization:** CardinalLT retains its injection and non-equinumerosity meaning. -/
noncomputable def smallSetIdeal (S k : V) : V := sep (power S) (fun A => CardinalLT A k)

/-- **Source:** Jech, Chapter 7, small-subset ideal examples, pp.76–77.
**Statement:** Membership in the small-set family is precisely carrier containment and strict cardinal comparison.
**Proof:** Expand Separation and the power-set predicate.
**Formalization:** No representative or Choice parameter occurs in the family definition. -/
theorem mem_smallSetIdeal {S k A : V} :
    A ∈ˢ smallSetIdeal S k ↔ A ⊆ˢ S ∧ CardinalLT A k := by
  rw [smallSetIdeal,mem_sep,mem_power]
  rfl

/-- **Source:** Jech, Chapter 7, relation with the small-subset carrier of (5.11), p.77.
**Statement:** For a cardinal bound, the injection-based small-set family equals the previously defined small-cardinal-subset carrier.
**Proof:** Translate strict comparison into membership of cardinal representatives.
**Formalization:** This identifies the two actual sets, rather than duplicating their mathematical meaning. -/
theorem smallSetIdeal_eq_smallCardinalSubsets (hAC : AxiomOfChoice V) {S k : V}
    (hk : IsCardinal k) : smallSetIdeal S k = smallCardinalSubsets hAC S k := by
  apply ext
  intro A
  rw [mem_smallSetIdeal,mem_smallCardinalSubsets]
  have h := cardinality_lt_iff (A := A) (B := k) hAC
  rw [cardinality_of_cardinal hAC hk] at h
  exact and_congr_right (fun _ => h.symm)

/-- **Source:** Jech, Chapter 7, properness of co-small generators in (7.5), p.76.
**Statement:** Subsets smaller than an infinite cardinal form a proper ideal on that cardinal, even when it is singular.
**Proof:** Empty size and downward closure are immediate; binary closure is the finite cardinal-union theorem.
**Formalization:** This asserts only ideal closure, not singular-cardinal completeness. -/
theorem smallSetIdeal_isIdeal (hAC : AxiomOfChoice V) {k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) : IsIdealOn (smallSetIdeal k k) k := by
  refine ⟨sep_subset,?_,?_,?_,?_⟩
  · apply mem_smallSetIdeal.mpr
    refine ⟨empty_subset k,?_⟩
    apply (cardinality_lt_iff hAC).mp
    rw [cardinality_empty,cardinality_of_cardinal hAC hk]
    exact hω empty empty_mem_omega
  · intro h
    exact (mem_smallSetIdeal.mp h).2.2 (EquinumerousSets.refl k)
  · intro A B hA hB
    have ha := mem_smallSetIdeal.mp hA
    have hb := mem_smallSetIdeal.mp hB
    exact mem_smallSetIdeal.mpr
      ⟨fun x hx => (mem_binUnion.mp hx).elim (ha.1 x) (hb.1 x),cardinalLT_binUnion hAC hk hω ha.2 hb.2⟩
  · intro A B hA hBA
    have ha := mem_smallSetIdeal.mp hA
    have hle := cardinalLE_of_subset hBA
    exact mem_smallSetIdeal.mpr ⟨Subset.trans hBA ha.1,
      cardinalLT_iff.mpr ⟨hle.trans ha.2.1,fun h => (cardinalLT_iff.mp ha.2).2 (h.trans hle)⟩⟩

/-- **Source:** Jech, Chapter 7, co-small part of equation (7.5), p.76.
**Definition:** The co-small family is dual to the ideal of subsets smaller than the cardinal.
**Rationale:** Every desired uniform ultrafilter must contain these sets.
**Formalization:** The family itself does not require a Choice parameter. -/
noncomputable def coSmallFilter (k : V) : V := dualFamily k (smallSetIdeal k k)

/-- **Source:** Jech, Chapter 7, equation (7.5), p.76.
**Statement:** A set is co-small exactly when it lies in k and its relative complement is smaller than k.
**Proof:** Expand dual-family membership and the small-set family.
**Formalization:** The complement is the actual internal difference. -/
theorem mem_coSmallFilter {k A : V} :
    A ∈ˢ coSmallFilter k ↔ A ⊆ˢ k ∧ CardinalLT (diff k A) k := by
  rw [coSmallFilter,mem_dualFamily,mem_smallSetIdeal]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,
    fun h => ⟨h.1,fun _ hx => (mem_diff.mp hx).1,h.2⟩⟩

/-- **Source:** Jech, Chapter 7, co-small generators in (7.5), p.76.
**Statement:** Co-small subsets form a proper filter on every infinite cardinal.
**Proof:** Dualize the small-set ideal.
**Formalization:** Singular cardinals are included. -/
theorem coSmallFilter_isFilter (hAC : AxiomOfChoice V) {k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) : IsFilterOn (coSmallFilter k) k :=
  (smallSetIdeal_isIdeal hAC hk hω).dual

/-- **Source:** Jech, Chapter 7, uniform ultrafilters preceding Theorem 7.6, p.75.
**Definition:** A uniform ultrafilter has every member equinumerous with the carrier.
**Rationale:** It cannot concentrate on a smaller subset.
**Formalization:** Uniformity is a property of actual member sets, with internal bijection witnesses. -/
structure IsUniformUltrafilterOn (U k : V) : Prop extends IsUltrafilterOn U k where
  uniform : ∀ {A : V}, A ∈ˢ U → EquinumerousSets A k

/-- **Source:** Jech, Chapter 7, uniformity in the proof of Theorem 7.6, p.76.
**Statement:** A uniform ultrafilter contains every co-small set.
**Proof:** Otherwise its small complement would be a member of full carrier size.
**Formalization:** This implication needs no additional Choice or cardinalhood hypothesis. -/
theorem IsUniformUltrafilterOn.contains_coSmall {U k : V} (hU : IsUniformUltrafilterOn U k) :
    coSmallFilter k ⊆ˢ U := by
  intro A hA
  have ha := mem_coSmallFilter.mp hA
  rcases hU.decides ha.1 with h | h
  · exact h
  · exact (ha.2.2 (hU.uniform h)).elim

/-- **Source:** Jech, Chapter 7, uniformity in the proof of Theorem 7.6, p.76.
**Statement:** An ultrafilter extending the co-small filter is uniform.
**Proof:** A smaller member would have its complement in the ultrafilter, contradicting properness.
**Formalization:** The existing injection into the carrier turns failure of equinumerosity into strict smallness. -/
theorem IsUltrafilterOn.uniform_of_coSmall {U k : V} (hU : IsUltrafilterOn U k)
    (hext : coSmallFilter k ⊆ˢ U) : IsUniformUltrafilterOn U k := by
  refine ⟨hU,?_⟩
  intro A hA
  apply Classical.byContradiction
  intro hne
  have ha := hU.mem_subset hA
  have hc : diff k A ∈ˢ coSmallFilter k := mem_coSmallFilter.mpr
    ⟨fun _ hx => (mem_diff.mp hx).1,
      (relativeComplement_involution ha).symm ▸ ⟨cardinalLE_of_subset ha,hne⟩⟩
  exact hU.complement_not_mem hA (hext _ hc)

end Jech.Chapter07
