import Jech.Chapter08.SilverClosure
import Jech.Chapter08.NormalCofinalSequences
import Jech.Chapter05.StrongLimits

/-!
# Silver's theorems

## Theorem 8.12: GCH cannot first fail at uncountable singular cofinality

**Statement.** Let $\kappa$ be singular and suppose
$\operatorname{cf}\kappa>\omega$. If
$2^\mu=\mu^+$ for every infinite cardinal $\mu<\kappa$,
then $2^\kappa=\kappa^+$.

Here GCH has its customary infinite-cardinal scope. Reading the
source's phrase “all cardinals” as including every finite
cardinal would introduce false finite equalities and make the
hypothesis impossible. Finite power sets are handled separately
by their already proved finiteness.

The key distinction is between a successor cardinal and a
successor ordinal. A singular infinite cardinal is a limit
cardinal under Choice, although every infinite cardinal is
already a limit ordinal. Consequently every smaller cardinal's
successor is still below $\kappa$. Local GCH therefore makes
$\kappa$ a strong limit.

<details class="proof" markdown="1">
<summary>Proof of Theorem 8.12</summary>

Strong-limit closure gives
$\mu^{\operatorname{cf}\kappa}<\kappa$ for every
cardinal $\mu<\kappa$. Choose a normal cofinal cardinal
sequence of length $\operatorname{cf}\kappa$. At every
positive limit coordinate its value is an infinite cardinal
below $\kappa$. The inequalities

$$\mu^+\leq\mu^{\operatorname{cf}\mu}
  \leq2^\mu=\mu^+$$

give the local gimel equality. Positive limit positions form a
club, so Lemma 8.14 applies. Finally continuum at a strong limit
equals gimel, yielding $2^\kappa=\kappa^+$.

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

/-- **Source:** Jech, Chapter 8, clubs as stationary sets, pp.93,96–98.
**Statement:** Every club in a regular uncountable cardinal is stationary.
**Proof:** Its intersection with any other club is unbounded and therefore inhabited.
**Formalization:** Supplies the exact club-meeting witness without a choice of points from an arbitrary family. -/
theorem IsClub.stationary {l C : V} (hC : IsClub l C)
    (hl : IsRegularCardinal l) (hu : (omega : V) ∈ˢ l) : IsStationary l C := by
  refine ⟨hC.subset, ?_⟩
  intro D hD
  have hI := hC.inter hD hl hu
  obtain ⟨x, hx, _⟩ := (cofinalSubset_iff_above hl.1.ordinal hI.subset).mp hI.unbounded
    empty (hl.2.1 empty empty_mem_omega)
  exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩

/-- **Source:** Jech, Chapter 8, strong-limit reduction in Theorem 8.12, pp.96–97.
**Statement:** Local GCH below a singular cardinal makes that cardinal a strong limit.
**Proof:** Smaller infinite successors remain below the limit cardinal; finite continuum values remain finite.
**Formalization:** States local GCH only for infinite cardinals and proves the finite boundary separately. -/
theorem singular_strongLimit_of_localGCH (hAC : AxiomOfChoice V) {k : V}
    (hk : IsSingularCardinal k)
    (hGCH : ∀ m, IsCardinal m → (omega : V) ⊆ˢ m → m ∈ˢ k →
      continuum hAC m = cardinalSuccessor m) : IsStrongLimitCardinal hAC k := by
  have hlimit := IsSingularCardinal.isLimitCardinal hAC hk
  refine ⟨hk.1, hk.2.1, ?_⟩
  intro m hm hmk
  have hinf : (omega : V) ⊆ˢ m → continuum hAC m ∈ˢ k := by
    intro hωm
    rw [hGCH m hm hωm hmk]
    exact limitCardinal_successor_below hlimit hmk
  rcases hm.ordinal.trichotomy ordinal_omega with hfin | he | hω
  · exact hk.2.1 _ (continuum_finite hAC hfin)
  · exact hinf (he.symm ▸ Subset.refl omega)
  · exact hinf (hm.ordinal.subset_of_mem hω)

/-- **Source:** Jech, Chapter 8, Theorem 8.12 (Silver), pp.96–98.
**Statement:** GCH below a singular cardinal of uncountable cofinality implies GCH at that cardinal.
**Proof:** Derive strong-limit closure, construct the normal cofinal cardinal sequence, use the local GCH sandwich on the club of positive limit positions, apply Lemma 8.14, and identify continuum with gimel.
**Formalization:** The infinite-cardinal interpretation of local GCH is explicit; no cofinal sequence is assumed as an additional premise.
**Axiom note:** Axiom of Choice remains an explicit argument throughout. -/
theorem theorem_8_12 (hAC : AxiomOfChoice V) {k : V}
    (hk : IsSingularCardinal k) (hu : (omega : V) ∈ˢ cofinality k)
    (hGCH : ∀ m, IsCardinal m → (omega : V) ⊆ˢ m → m ∈ˢ k →
      continuum hAC m = cardinalSuccessor m) : continuum hAC k = cardinalSuccessor k := by
  have hs := singular_strongLimit_of_localGCH hAC hk hGCH
  have hkl := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  have hl := cofinality_regular hkl (ne_empty_of_mem (hk.2.1 _ empty_mem_omega))
  obtain ⟨K, hK⟩ := singular_normal_cardinal_sequence_exists hAC hk
  have hclosed : ∀ m, IsCardinal m → m ∈ˢ k → cardinalPow hAC m (cofinality k) ∈ˢ k :=
    fun m hm hmk => IsStrongLimitCardinal.power_closed hAC hs hm hl.1 hmk hk.2.2
  have hpos := isClub_limitPoints hl hu (isClub_whole hK.cofinal.2.1).unbounded
  have hstat : IsStationary (cofinality k)
      (sep (cofinality k) (fun a => gimel hAC (value K a) = cardinalSuccessor (value K a))) := by
    apply (hpos.stationary hl hu).mono ?_ sep_subset
    intro a ha
    have hd := mem_limitPoints.mp ha
    have hωa := (hK.limit_cofinality hd.1 hd.2.1 hd.2.2.1).1
    have he := hGCH (value K a) (hK.cardinal a hd.1) hωa (function_value_mem hK.cofinal.1.1 hd.1)
    refine mem_sep.mpr ⟨hd.1, Subset.antisymm ?_ (cardinalSuccessor_le_gimel hAC (hK.cardinal a hd.1) hωa)⟩
    rw [← he]
    exact gimel_le_continuum hAC (hK.cardinal a hd.1) hωa
  rw [strongLimit_continuum_eq_gimel hAC hs]
  exact lemma_8_14 hAC hk hu hclosed hK hstat

/-!
## The countable-cofinality coordinates

The proof of the second theorem needs stationary many sequence
values with cofinality $\omega$. Along a normal cardinal
sequence, a positive limit coordinate has exactly the cofinality
of its index. Indices of cofinality $\omega$ form a stationary
set in every regular uncountable domain. Intersecting with a
positive-limit club and a sufficiently high final segment
therefore gives the source's stationary set

$$\{a<\lambda:
  \operatorname{cf}\kappa_a=\omega
  \text{ and }2^{\aleph_0}<\kappa_a\}.$$

This step explains precisely why countable-cofinality instances
of SCH can supply all the local equalities required by
Lemma 8.14.
-/

/-- **Source:** Jech, Chapter 8, stationary set S in the proof of Theorem 8.13, p.97.
**Statement:** Along a normal cofinal cardinal sequence of regular uncountable length, values of countable cofinality above the continuum form a stationary set whenever the target exceeds that continuum.
**Proof:** Intersect the stationary countable-cofinality index class with the positive-limit club and a high final segment, then use continuity to identify cofinalities.
**Formalization:** Establishes stationarity of the exact source predicate on actual coordinate values. -/
theorem normal_cardinals_countable_cofinality_stationary (hAC : AxiomOfChoice V)
    {l K k : V} (hl : IsRegularCardinal l) (hu : (omega : V) ∈ˢ l)
    (hk : IsCardinal k) (hK : IsNormalCardinalSequence K l k)
    (hC : continuum hAC (omega : V) ∈ˢ k) :
    IsStationary l (sep l (fun a => cofinality (value K a) = omega ∧
      continuum hAC (omega : V) ∈ˢ value K a)) := by
  have hωreg : IsRegularCardinal (omega : V) := ⟨omega_isCardinal, Subset.refl _, cofinality_omega⟩
  have hE := isStationary_cofinalityClass hl hωreg hu
  have hpos := isClub_limitPoints hl hu (isClub_whole hK.cofinal.2.1).unbounded
  obtain ⟨q, hq, hCq⟩ := (cofinalMap_iff_above hk.ordinal hK.cofinal.1.1).mp hK.cofinal.1 _ hC
  have htail := isClub_finalSegment hK.cofinal.2.1 hq
  have hT := hE.inter_club (hpos.inter htail hl hu) hl hu
  apply hT.mono ?_ sep_subset
  intro a ha
  have hea := mem_cofinalityClass.mp (mem_inter.mp ha).1
  have hpa := (mem_limitPoints.mp (mem_inter.mp (mem_inter.mp ha).2).1).2
  have hqa := (mem_finalSegment.mp (mem_inter.mp (mem_inter.mp ha).2).2).2
  exact mem_sep.mpr ⟨hea.1, (hK.limit_cofinality hea.1 hpa.1 hpa.2.1).2.1.trans hea.2,
    (hK.cardinal a hea.1).ordinal.transitive _ _ (hK.cofinal.2.2.2 q hq a hea.1 hqa) hCq⟩

/-- **Source:** Jech, Chapter 8, local gimel equalities in Theorem 8.13, p.97.
**Statement:** SCH at countable cofinality supplies stationary many local gimel-successor coordinates along any suitable normal cardinal sequence.
**Proof:** On the exact stationary set just constructed, the coordinate is singular of cofinality omega and its binary cofinality power is strictly smaller than it.
**Formalization:** Verifies singularity and the continuum inequality before using the countable-cofinality hypothesis. -/
theorem silver_local_gimel_of_countable_sch (hAC : AxiomOfChoice V)
    (hcountable : ∀ m, IsSingularCardinal m → cofinality m = omega →
      continuum hAC (omega : V) ∈ˢ m → gimel hAC m = cardinalSuccessor m)
    {l K k : V} (hl : IsRegularCardinal l) (hu : (omega : V) ∈ˢ l)
    (hk : IsCardinal k) (hK : IsNormalCardinalSequence K l k)
    (hC : continuum hAC (omega : V) ∈ˢ k) :
    IsStationary l (sep l (fun a => gimel hAC (value K a) = cardinalSuccessor (value K a))) := by
  apply (normal_cardinals_countable_cofinality_stationary hAC hl hu hk hK hC).mono ?_ sep_subset
  intro a ha
  have hd := mem_sep.mp ha
  have hωa := (hK.cardinal a hd.1).ordinal.transitive _ _ hd.2.2 (cardinal_lt_continuum hAC omega_isCardinal)
  have hsing : IsSingularCardinal (value K a) :=
    ⟨hK.cardinal a hd.1, (hK.cardinal a hd.1).ordinal.subset_of_mem hωa, hd.2.1.symm ▸ hωa⟩
  exact mem_sep.mpr ⟨hd.1, hcountable _ hsing hd.2.1 hd.2.2⟩

/-!
## Theorem 8.13: countable cofinality controls SCH

**Statement.** If the Singular Cardinals Hypothesis holds at
every singular cardinal of cofinality $\omega$, then it holds
at every singular cardinal.

Recall the precise content of SCH: when $\kappa$ is singular
and $2^{\operatorname{cf}\kappa}<\kappa$, it asserts
$\kappa^{\operatorname{cf}\kappa}=\kappa^+$. The binary
cofinality-power inequality is part of the assertion's
hypothesis; no extra conclusion is claimed when it fails.

The remaining obstacle to applying Lemma 8.14 is its smaller
power bound. The Chapter 5 classification says that a power
of infinite cardinals is either the exponent's continuum, its
base, or a gimel value at a cardinal no larger than the base.
This makes an induction on the cardinal argument particularly
convenient. The source organizes the same reduction by
cofinality and an inner induction on bases; the proof below
packages those reductions as one ordinal induction. Its local
stationary set is exactly the countable-cofinality set used in
the printed argument.

<details class="proof" markdown="1">
<summary>Proof of Theorem 8.13</summary>

Suppose SCH has already been proved below a singular $\kappa$
and let $\lambda=\operatorname{cf}\kappa$, with
$2^\lambda<\kappa$. The case $\lambda=\omega$ is the
given hypothesis. Otherwise $\lambda$ is regular and
uncountable.

Fix a cardinal $\mu<\kappa$. If $\mu\leq2^\lambda$,
then $\mu^\lambda\leq(2^\lambda)^\lambda=2^\lambda
<\kappa$. Otherwise $\mu$ is infinite. The three-value
classification handles the binary-power and unchanged-base
possibilities immediately. In the remaining case the power
is $\gimel(\rho)$, where
$\rho\leq\mu$, $\operatorname{cf}\rho\leq\lambda<\rho$.
The witness must exceed $2^\lambda$: if it did not, its gimel
value would be at most $(2^\lambda)^{\operatorname{cf}\rho}
=2^\lambda$, contradicting the lower bound by $\mu$.
Thus $\rho$ is singular and satisfies SCH's binary-power
hypothesis. The induction hypothesis gives
$\gimel(\rho)=\rho^+<\kappa$, since $\kappa$ is a limit
cardinal. All smaller powers are now strictly bounded.

Construct a normal cofinal cardinal sequence in $\kappa$.
On the stationary set of coordinate values of cofinality
$\omega$ above $2^{\aleph_0}$, the original countable-case
hypothesis supplies the local gimel equalities. Lemma 8.14
finishes the induction step and therefore the theorem.

</details>
-/

/-- **Source:** Jech, Chapter 8, inductive smaller-power bound in the proof of Theorem 8.13, p.97.
**Statement:** If SCH holds at all smaller singular cardinals and the exponent's continuum is below a singular cardinal, then every smaller cardinal base has power below that singular cardinal.
**Proof:** Absorb bases below continuum, then use the three-value classification; its gimel witness is smaller and satisfies SCH, so its successor remains below the limit cardinal.
**Formalization:** The local induction hypothesis is bounded by the actual target ordinal and is never promoted to an assumed global SCH. -/
theorem silver_smaller_powers_of_smaller_sch (hAC : AxiomOfChoice V) {k l : V}
    (hk : IsSingularCardinal k) (hl : IsCardinal l) (hωl : (omega : V) ⊆ˢ l)
    (hCk : continuum hAC l ∈ˢ k)
    (hIH : ∀ r, r ∈ˢ k → IsSingularCardinal r → continuum hAC (cofinality r) ∈ˢ r →
      gimel hAC r = cardinalSuccessor r) :
    ∀ m, IsCardinal m → m ∈ˢ k → cardinalPow hAC m l ∈ˢ k := by
  classical
  have hlim := IsSingularCardinal.isLimitCardinal hAC hk
  have hC := continuum_isCardinal hAC l
  intro m hm hmk
  by_cases hmC : m ⊆ˢ continuum hAC l
  · have hp := cardinalPow_mono_base hAC l (cardinalLE_of_subset hmC)
    rw [continuum_power_absorb hAC hl hl hωl hωl (Subset.refl l)] at hp
    exact ordinal_le_lt_mem (cardinality_isCardinal hAC (functionSet l m)).ordinal
      hC.ordinal hk.1.ordinal hp hCk
  have hCm : continuum hAC l ∈ˢ m := by
    rcases hC.ordinal.trichotomy hm.ordinal with h | he | h
    · exact h
    · exact (hmC (he ▸ Subset.refl (continuum hAC l))).elim
    · exact (hmC (hC.ordinal.subset_of_mem h)).elim
  have hωm := Subset.trans (omega_subset_continuum hAC hl hωl) (hm.ordinal.subset_of_mem hCm)
  rcases cardinalPow_three_values_bounded hAC hm hl hωm hωl with hbinary | hself | hthird
  · exact hbinary.symm ▸ hCk
  · exact hself.symm ▸ hmk
  · obtain ⟨r, hr, hωr, hrm, hcfr, hlr, he⟩ := hthird
    have hrk := ordinal_le_lt_mem hr.ordinal hm.ordinal hk.1.ordinal hrm hmk
    have hc := infiniteCardinal_cofinality_data hr hωr
    have hnot : ¬ r ⊆ˢ continuum hAC l := by
      intro hrC
      have hp := cardinalPow_mono_base hAC (cofinality r) (cardinalLE_of_subset hrC)
      rw [continuum_power_absorb hAC hl hc.1 hωl hc.2.1 hcfr] at hp
      have hbase := cardinal_base_le_power hAC hm (ne_empty_of_mem (hωl _ empty_mem_omega))
      rw [he] at hbase
      exact hC.ordinal.not_mem_self ((Subset.trans hbase hp) _ hCm)
    have hCr : continuum hAC l ∈ˢ r := by
      rcases hC.ordinal.trichotomy hr.ordinal with h | heq | h
      · exact h
      · exact (hnot (heq ▸ Subset.refl (continuum hAC l))).elim
      · exact (hnot (hC.ordinal.subset_of_mem h)).elim
    have hrs : IsSingularCardinal r :=
      ⟨hr, hωr, ordinal_le_lt_mem hc.1.ordinal hl.ordinal hr.ordinal hcfr hlr⟩
    have hsmall : continuum hAC (cofinality r) ∈ˢ r :=
      ordinal_le_lt_mem (continuum_isCardinal hAC _).ordinal hC.ordinal hr.ordinal
        (continuum_mono hAC hcfr) hCr
    rw [he, hIH r hrk hrs hsmall]
    exact limitCardinal_successor_below hlim hrk

/-- **Source:** Jech, Chapter 8, Theorem 8.13 (Silver), pp.96–98.
**Statement:** SCH at all singular cardinals of countable cofinality implies the full Singular Cardinals Hypothesis.
**Proof:** Induct on the target cardinal, use the bounded three-value classification to prove all smaller power bounds, obtain the source's stationary countable-cofinality coordinates, and apply Lemma 8.14.
**Formalization:** The conclusion is the exact Chapter 5 SCH predicate; the countable premise includes its required strict binary-power inequality.
**Axiom note:** Axiom of Choice is explicit. No large-cardinal or consistency assertion is used. -/
theorem theorem_8_13 (hAC : AxiomOfChoice V)
    (hcountable : ∀ m, IsSingularCardinal m → cofinality m = omega →
      continuum hAC (omega : V) ∈ˢ m → gimel hAC m = cardinalSuccessor m) :
    SingularCardinalHypothesis hAC := by
  have hAll : ∀ k : V, IsOrdinal k → IsSingularCardinal k →
      continuum hAC (cofinality k) ∈ˢ k → gimel hAC k = cardinalSuccessor k := by
    apply ordinal_induction
    intro k _ ih hk hsmall
    have hc := infiniteCardinal_cofinality_data hk.1 hk.2.1
    by_cases he : cofinality k = omega
    · exact hcountable k hk he (he ▸ hsmall)
    have hu : (omega : V) ∈ˢ cofinality k :=
      ordinal_omega.mem_of_subset_of_ne hc.1.ordinal hc.2.1 (fun h => he h.symm)
    have hkl := infinite_cardinal_isLimit hk.1
      ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
    have hl := cofinality_regular hkl (ne_empty_of_mem (hk.2.1 _ empty_mem_omega))
    have hclosed := silver_smaller_powers_of_smaller_sch hAC hk hc.1 hc.2.1 hsmall ih
    obtain ⟨K, hK⟩ := singular_normal_cardinal_sequence_exists hAC hk
    have hCω : continuum hAC (omega : V) ∈ˢ k :=
      ordinal_le_lt_mem (continuum_isCardinal hAC _).ordinal
        (continuum_isCardinal hAC _).ordinal hk.1.ordinal (continuum_mono hAC hc.2.1) hsmall
    have hstat := silver_local_gimel_of_countable_sch hAC hcountable hl hu hk.1 hK hCω
    exact lemma_8_14 hAC hk hu hclosed hK hstat
  intro k hk hsmall
  exact hAll k hk.1.ordinal hk hsmall

end Jech.Chapter08
