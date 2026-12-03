import Jech.Chapter05.StrongLimits
import Jech.Chapter05.SingularCardinalHypothesis
import Jech.Chapter03.FiniteSequenceOrders

/-!
# Exercises on bounded cardinal powers

## Counting all shorter functions

The notation $\kappa^{<\kappa}$ is a supremum of cardinal
powers, not a new function-space primitive. We already formed it
as the union of the powers with smaller cardinal exponents. The
following exercises compare this supremum with $2^{<\kappa}$.

Two preliminary observations make the finite boundaries explicit.
A function from a finite ordinal into an infinite cardinal is a
finite sequence, and all finite sequences have the cardinality of
that infinite cardinal. Thus even exponent zero gives a power at
most the base. At a regular cardinal, every smaller exponent gives
bounded-range functions, and the smaller-base estimates can all be
bounded by $2^{<\kappa}$. These observations yield
$\kappa^{<\kappa}=2^{<\kappa}$ for regular infinite cardinals.

<details class="proof" markdown="1">
<summary>The regular-cardinal bounded-power estimate</summary>

For a finite exponent, include its function set in the existing set
of all finite sequences. For an infinite exponent $\lambda<\kappa$,
regularity gives $\lambda<\operatorname{cf}\kappa$. Given a
smaller base $\mu$, set $\rho=\max(\mu,\lambda)<\kappa$.
Then $\mu^\lambda\leq2^\rho\leq2^{<\kappa}$. The
bounded-range union theorem bounds $\kappa^\lambda$ by the same
cardinal, since $\kappa\leq2^{<\kappa}$. Taking the supremum
proves one direction; increasing the base from two to $\kappa$
proves the other.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem ordinal_le_lt_mem {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive _ _ hbc hm

private theorem cardinal_max {a b : V} (ha : IsCardinal a) (hb : IsCardinal b) :
    IsCardinal (ordinalMax a b) := by
  rcases ordinalMax_eq_either ha.ordinal hb.ordinal with he | he
  · exact he.symm ▸ ha
  · exact he.symm ▸ hb

/-- **Source:** Jech, Chapter 5, finite exponent boundary for Exercises 5.14 and 5.21, p.60.
**Statement:** Every finite power of an infinite cardinal is at most that cardinal.
**Proof:** Include the function set in all finite sequences and use the proved finite-sequence cardinality theorem.
**Formalization:** The inclusion is between actual internal graph carriers and includes exponent zero. -/
theorem cardinalPow_finite_exponent_le (hAC : AxiomOfChoice V) {k n : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) (hn : n ∈ˢ (omega : V)) :
    cardinalPow hAC k n ⊆ˢ k := by
  have hi : CardinalLE (functionSet n k) k :=
    (cardinalLE_of_subset (fun f hf => mem_finiteSequences.mpr ⟨n, hn, mem_functionSet.mp hf⟩)).trans
      (finiteSequences_infinite_cardinal hk hω).cardinalLE
  have h := (cardinality_le_iff hAC).mpr hi
  rwa [cardinality_of_cardinal hAC hk] at h

/-- **Source:** Jech, Chapter 5, base comparison in Exercises 5.21–5.23, pp.60–61.
**Statement:** At an infinite cardinal, bounded continuum is at most its bounded self-power.
**Proof:** Increase every binary base to the infinite cardinal and then include the corresponding term in the supremum.
**Formalization:** Compares the two actual bounded cardinal-power constructions. -/
theorem continuumBelow_le_selfPowerBelow (hAC : AxiomOfChoice V) {k : V}
    (hω : (omega : V) ⊆ˢ k) : continuumBelow hAC k ⊆ˢ cardinalPowBelow hAC k k := by
  apply cardinalPowBelow_le hAC
  intro m hm hmk
  exact Subset.trans (cardinalPow_mono_base hAC m
    (cardinalLE_of_subset (Subset.trans (ordinal_omega.subset_of_mem (vnat_mem_omega 2)) hω)))
    (cardinalPow_le_below hAC hm hmk)

/-- **Source:** Jech, Chapter 5, regular bounded-power calculation in Exercise 5.21, p.60.
**Statement:** At every regular infinite cardinal, bounded self-power equals bounded continuum.
**Proof:** Use finite-sequence bounds for finite exponents and the bounded-range union theorem for infinite exponents below regular cofinality.
**Formalization:** Strengthens the source's limit-cardinal case and proves all finite exponent boundaries. -/
theorem regular_selfPowerBelow (hAC : AxiomOfChoice V) {k : V} (hk : IsRegularCardinal k) :
    cardinalPowBelow hAC k k = continuumBelow hAC k := by
  apply Subset.antisymm _ (continuumBelow_le_selfPowerBelow hAC hk.2.1)
  apply cardinalPowBelow_le hAC
  intro l hl hlk
  have hfinite : l ∈ˢ (omega : V) → cardinalPow hAC k l ⊆ˢ continuumBelow hAC k := by
    intro hlω
    exact Subset.trans (cardinalPow_finite_exponent_le hAC hk.1 hk.2.1 hlω)
      (ordinal_subset_continuumBelow hAC hk.1.ordinal)
  have hinfinite : (omega : V) ⊆ˢ l → cardinalPow hAC k l ⊆ˢ continuumBelow hAC k := by
    intro hωl
    have hlcf : l ∈ˢ cofinality k := hk.2.2.symm ▸ hlk
    apply bounded_power_le hAC hk.1 hk.2.1 hlcf (continuumBelow_isCardinal hAC k)
      (Subset.trans hk.2.1 (ordinal_subset_continuumBelow hAC hk.1.ordinal))
      (ordinal_subset_continuumBelow hAC hk.1.ordinal)
    intro m hm hmk
    let r := ordinalMax m l
    have hr : IsCardinal r := cardinal_max hm hl
    have hmr : m ⊆ˢ r := fun _ hx => mem_binUnion.mpr (Or.inl hx)
    have hlr : l ⊆ˢ r := fun _ hx => mem_binUnion.mpr (Or.inr hx)
    have hωr : (omega : V) ⊆ˢ r := Subset.trans hωl hlr
    have hrk : r ∈ˢ k := (ordinalMax_mem_iff hm.ordinal hl.ordinal hk.1.ordinal).mpr ⟨hmk, hlk⟩
    exact Subset.trans (cardinalPow_mono_base hAC l (cardinalLE_of_subset hmr))
      (Subset.trans (cardinalPow_bounds hAC hr hωr (ne_empty_of_mem (hωl _ empty_mem_omega))
        (cardinalLE_of_subset hlr)).2 (continuum_le_below hAC hr hrk))
  rcases hl.ordinal.trichotomy ordinal_omega with h | he | h
  · exact hfinite h
  · exact hinfinite (he.symm ▸ Subset.refl omega)
  · exact hinfinite (hl.ordinal.subset_of_mem h)

/-!
## Exercise 5.14

**Statement.** Assume GCH. Prove (i) $2^{<\kappa}=\kappa$
for every infinite cardinal $\kappa$, and (ii)
$\kappa^{<\kappa}=\kappa$ for every regular infinite cardinal
$\kappa$.

<details class="proof" markdown="1">
<summary>Solution</summary>

Each infinite smaller argument $\mu$ has continuum $\mu^+$,
which is at most $\kappa$. Finite arguments give finite continuum
values. Thus $2^{<\kappa}\leq\kappa$, while the general lower
bound gives equality. For a regular cardinal, the preceding equality
of bounded self-power with bounded continuum proves part (ii).

</details>
-/

/-- **Source:** Jech, Chapter 5, Exercise 5.14(i), p.60.
**Statement:** Under GCH, bounded continuum equals every infinite cardinal bound.
**Proof:** Bound infinite terms by their successor cardinals and finite terms by omega, then use the general lower bound.
**Formalization:** Includes successor cardinal bounds and the first infinite cardinal. -/
theorem gch_continuumBelow (hAC : AxiomOfChoice V) (hGCH : GeneralizedContinuumHypothesis hAC)
    {k : V} (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) : continuumBelow hAC k = k := by
  apply Subset.antisymm _ (ordinal_subset_continuumBelow hAC hk.ordinal)
  apply cardinalPowBelow_le hAC
  intro m hm hmk
  have hfinite : m ∈ˢ (omega : V) → continuum hAC m ⊆ˢ k := by
    intro hmω
    exact Subset.trans (ordinal_omega.subset_of_mem (continuum_finite hAC hmω)) hω
  have hinfinite : (omega : V) ⊆ˢ m → continuum hAC m ⊆ˢ k := by
    intro hωm
    rw [hGCH m hm hωm]
    exact cardinalSuccessor_minimal hk hmk
  rcases hm.ordinal.trichotomy ordinal_omega with h | he | h
  · exact hfinite h
  · exact hinfinite (he.symm ▸ Subset.refl omega)
  · exact hinfinite (hm.ordinal.subset_of_mem h)

/-- **Source:** Jech, Chapter 5, Exercise 5.14(ii), p.60.
**Statement:** Under GCH, bounded self-power equals each regular infinite cardinal.
**Proof:** Identify it with bounded continuum and apply part (i).
**Formalization:** Uses the proved regular bounded-range estimate, including finite exponents. -/
theorem gch_regular_selfPowerBelow (hAC : AxiomOfChoice V)
    (hGCH : GeneralizedContinuumHypothesis hAC) {k : V} (hk : IsRegularCardinal k) :
    cardinalPowBelow hAC k k = k := by
  rw [regular_selfPowerBelow hAC hk, gch_continuumBelow hAC hGCH hk.1 hk.2.1]

/-!
## Exercise 5.21

**Statement.** If $\kappa$ is regular and limit, prove
$\kappa^{<\kappa}=2^{<\kappa}$. If $\kappa$ is regular
and strong limit, prove $\kappa^{<\kappa}=\kappa$.

<details class="proof" markdown="1">
<summary>Solution</summary>

The preliminary regular-cardinal calculation proves the first
identity, even without the limit-cardinal assumption. At a strong
limit, bounded continuum equals the cardinal, so the second identity
follows by substitution. No GCH premise is needed in this exercise.

</details>
-/

/-- **Source:** Jech, Chapter 5, Exercise 5.21, first assertion, p.60.
**Statement:** A regular limit cardinal has bounded self-power equal to bounded continuum.
**Proof:** Specialize the proved regular-cardinal identity.
**Formalization:** Retains the source limit-cardinal hypothesis even though the verified result is stronger. -/
theorem exercise_5_21_regular_limit (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (_hlimit : IsLimitCardinal k) :
    cardinalPowBelow hAC k k = continuumBelow hAC k := regular_selfPowerBelow hAC hk

/-- **Source:** Jech, Chapter 5, Exercise 5.21, second assertion, p.60.
**Statement:** A regular strong-limit cardinal has bounded self-power equal to itself.
**Proof:** Combine regular bounded-power equality with strong-limit bounded-continuum equality.
**Formalization:** Includes omega and does not assume GCH. -/
theorem exercise_5_21_regular_strongLimit (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hstrong : IsStrongLimitCardinal hAC k) :
    cardinalPowBelow hAC k k = k := by
  rw [regular_selfPowerBelow hAC hk, hstrong.continuumBelow hAC]

/-!
## Exercise 5.22

**Statement.** If $\kappa$ is singular and is not strong limit,
prove $\kappa^{<\kappa}=2^{<\kappa}>\kappa$.

<details class="proof" markdown="1">
<summary>Solution</summary>

Failure of the strong-limit condition supplies $\mu<\kappa$ with
$\kappa\leq2^\mu$. Enlarge $\mu$ to a cardinal
$\rho<\kappa$ at least $\operatorname{cf}\kappa$; singularity
permits this. Then
$\gimel(\kappa)\leq(2^\rho)^{\operatorname{cf}\kappa}=2^\rho$.
Since $\kappa<\gimel(\kappa)$, an earlier continuum value
already strictly exceeds $\kappa$, proving $\kappa<2^{<\kappa}$.

For any smaller exponent $\lambda$, enlarge $\rho$ again to
include $\lambda$. The base and exponent comparisons give
$\kappa^\lambda\leq(2^\rho)^\rho=2^\rho\leq2^{<\kappa}$.
Take the supremum, and use the always-valid reverse comparison from
the two-element base to finish.

</details>
-/

/-- **Source:** Jech, Chapter 5, Exercise 5.22, p.60.
**Statement:** At a singular cardinal that is not strong limit, bounded self-power equals bounded continuum and both exceed the cardinal.
**Proof:** Find an earlier continuum containing the base, enlarge its argument past cofinality, and absorb every smaller exponent there.
**Formalization:** The failure witness, singularity bounds, and finite-exponent extensions are all explicit. -/
theorem exercise_5_22 (hAC : AxiomOfChoice V) {k : V} (hk : IsSingularCardinal k)
    (hnot : ¬ IsStrongLimitCardinal hAC k) :
    cardinalPowBelow hAC k k = continuumBelow hAC k ∧ k ∈ˢ continuumBelow hAC k := by
  classical
  have hex : ∃ m, IsCardinal m ∧ m ∈ˢ k ∧ k ⊆ˢ continuum hAC m := by
    apply Classical.byContradiction
    intro hno
    apply hnot
    refine ⟨hk.1, hk.2.1, ?_⟩
    intro m hm hmk
    rcases (continuum_isCardinal hAC m).ordinal.trichotomy hk.1.ordinal with h | he | h
    · exact h
    · exact False.elim (hno ⟨m, hm, hmk, he.symm ▸ Subset.refl k⟩)
    · exact False.elim (hno ⟨m, hm, hmk, (continuum_isCardinal hAC m).ordinal.subset_of_mem h⟩)
  obtain ⟨m, hm, hmk, hkm⟩ := hex
  have hc := infiniteCardinal_cofinality_data hk.1 hk.2.1
  let r := ordinalMax m (cofinality k)
  have hr : IsCardinal r := cardinal_max hm hc.1
  have hmr : m ⊆ˢ r := fun _ hx => mem_binUnion.mpr (Or.inl hx)
  have hcr : cofinality k ⊆ˢ r := fun _ hx => mem_binUnion.mpr (Or.inr hx)
  have hωr := Subset.trans hc.2.1 hcr
  have hrk : r ∈ˢ k := (ordinalMax_mem_iff hm.ordinal hc.1.ordinal hk.1.ordinal).mpr ⟨hmk, hk.2.2⟩
  have hkr : k ⊆ˢ continuum hAC r := Subset.trans hkm (continuum_mono hAC hmr)
  have hg : gimel hAC k ⊆ˢ continuum hAC r := by
    have h := cardinalPow_mono_base hAC (cofinality k) (cardinalLE_of_subset hkr)
    rwa [continuum_power_absorb hAC hr hc.1 hωr hc.2.1 hcr] at h
  refine ⟨?_, continuum_le_below hAC hr hrk k (hg _ (cardinal_lt_gimel hAC hk.1 hk.2.1))⟩
  apply Subset.antisymm _ (continuumBelow_le_selfPowerBelow hAC hk.2.1)
  apply cardinalPowBelow_le hAC
  intro n hn hnk
  let t := ordinalMax r n
  have ht : IsCardinal t := cardinal_max hr hn
  have hrt : r ⊆ˢ t := fun _ hx => mem_binUnion.mpr (Or.inl hx)
  have hnt : n ⊆ˢ t := fun _ hx => mem_binUnion.mpr (Or.inr hx)
  have hωt := Subset.trans hωr hrt
  have htk : t ∈ˢ k := (ordinalMax_mem_iff hr.ordinal hn.ordinal hk.1.ordinal).mpr ⟨hrk, hnk⟩
  have hkt : k ⊆ˢ continuum hAC t := Subset.trans hkr (continuum_mono hAC hrt)
  have hpow := Subset.trans (cardinalPow_mono_base hAC n (cardinalLE_of_subset hkt))
    (cardinalPow_mono_exponent_nonempty_base hAC
      (ne_empty_of_mem (cardinal_lt_continuum hAC ht)) (cardinalLE_of_subset hnt))
  rw [continuum_power_absorb hAC ht ht hωt hωt (Subset.refl t)] at hpow
  exact Subset.trans hpow (continuum_le_below hAC ht htk)

/-!
## Exercise 5.23

**Statement.** If $\kappa$ is singular and strong limit, prove
$2^{<\kappa}=\kappa$ and $\kappa^{<\kappa}=\gimel(\kappa)$.

<details class="proof" markdown="1">
<summary>Solution</summary>

The first identity is strong-limit closure. For the second, the
cofinality exponent occurs strictly below the singular cardinal, so
gimel is one of the powers in the supremum. Each finite exponent
gives at most $\kappa$. For an infinite smaller exponent, all
smaller-base powers stay below $\kappa$ by strong-limit exponent
closure. Theorem 5.20 then makes its value either $\kappa$ or
$\gimel(\kappa)$ according to the cofinality comparison. Thus
every term is at most gimel and the supremum equals it.

</details>
-/

/-- **Source:** Jech, Chapter 5, Exercise 5.23, p.61.
**Statement:** At a singular strong limit, bounded continuum equals the cardinal and bounded self-power equals gimel.
**Proof:** Use strong-limit bounded continuum, the cofinality term as a lower bound, and Theorem 5.20 plus finite-sequence bounds for all upper terms.
**Formalization:** The singularity premise ensures that cofinality is one of the allowed smaller cardinal exponents. -/
theorem exercise_5_23 (hAC : AxiomOfChoice V) {k : V} (hk : IsSingularCardinal k)
    (hstrong : IsStrongLimitCardinal hAC k) :
    continuumBelow hAC k = k ∧ cardinalPowBelow hAC k k = gimel hAC k := by
  have hc := infiniteCardinal_cofinality_data hk.1 hk.2.1
  refine ⟨hstrong.continuumBelow hAC, Subset.antisymm ?_ (cardinalPow_le_below hAC hc.1 hk.2.2)⟩
  apply cardinalPowBelow_le hAC
  intro l hl hlk
  have hkg : k ⊆ˢ gimel hAC k := (gimel_isCardinal hAC k).ordinal.subset_of_mem
    (cardinal_lt_gimel hAC hk.1 hk.2.1)
  have hfinite : l ∈ˢ (omega : V) → cardinalPow hAC k l ⊆ˢ gimel hAC k :=
    fun hlω => Subset.trans (cardinalPow_finite_exponent_le hAC hk.1 hk.2.1 hlω) hkg
  have hinfinite : (omega : V) ⊆ˢ l → cardinalPow hAC k l ⊆ˢ gimel hAC k := by
    intro hωl
    have hclosed : ∀ m, IsCardinal m → m ∈ˢ k → cardinalPow hAC m l ∈ˢ k :=
      fun _ hm hmk => hstrong.power_closed hAC hm hl hmk hlk
    rcases hl.ordinal.trichotomy hc.1.ordinal with h | he | h
    · rw [cardinalPow_eq_self_of_closed_bases hAC hk.1 hk.2.1
        (ne_empty_of_mem (hωl _ empty_mem_omega)) h hclosed]
      exact hkg
    · rw [cardinalPow_eq_gimel_of_closed_bases hAC hk.1 hl hk.2.1 hωl hlk
        (he ▸ Subset.refl l) hclosed]
      exact Subset.refl _
    · rw [cardinalPow_eq_gimel_of_closed_bases hAC hk.1 hl hk.2.1 hωl hlk
        (hl.ordinal.subset_of_mem h) hclosed]
      exact Subset.refl _
  rcases hl.ordinal.trichotomy ordinal_omega with h | he | h
  · exact hfinite h
  · exact hinfinite (he.symm ▸ Subset.refl omega)
  · exact hinfinite (hl.ordinal.subset_of_mem h)

end Jech.Chapter05
