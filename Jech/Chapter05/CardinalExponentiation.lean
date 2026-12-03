import Jech.Chapter05.ContinuumLimits

/-!
# Computing arbitrary infinite cardinal powers

## The supremum of the earlier base powers

Fix an infinite cardinal exponent $\lambda$. To compute
$\kappa^\lambda$, it is useful to know the powers of all smaller
cardinal bases. Write

$$M=\sup\{\mu^\lambda:\mu<\kappa,\ \mu\text{ a cardinal}\}.$$

**Lemma 5.19.** If $\kappa$ is a limit cardinal and
$\operatorname{cf}\kappa\leq\lambda$, then

$$\kappa^\lambda=M^{\operatorname{cf}\kappa}.$$

We prove the equality by constructing the product comparison in the
source argument. A cofinal sequence of nonempty smaller ordinal
carriers has a product into which $\kappa$ injects: at each coordinate,
record an element when it belongs to that carrier, and otherwise record
zero. A sufficiently large coordinate records any given two elements
faithfully, proving injectivity. Raising this product to $\lambda$
and interchanging coordinates gives the required upper bound by
$M^{\operatorname{cf}\kappa}$.

<details class="proof" markdown="1">
<summary>The two inequalities in Lemma 5.19</summary>

Start with an increasing cofinal map into $\kappa$, and replace each
value by its ordinal successor. The new values remain below the
infinite cardinal $\kappa$, are nonempty, and are still cofinal.
The truncation map described above embeds $\kappa$ in their product.
Each factor's cardinality is below $\kappa$, so each factor raised
to $\lambda$ is at most $M$. This gives
$\kappa^\lambda\leq M^{\operatorname{cf}\kappa}$.

Conversely, $M\leq\kappa^\lambda$ by base monotonicity. Since
$\operatorname{cf}\kappa\leq\lambda$ and both exponents are
infinite cardinals,

$$ (\kappa^\lambda)^{\operatorname{cf}\kappa}
   =\kappa^{\lambda\cdot\operatorname{cf}\kappa}
   =\kappa^\lambda. $$

Our uniform supremum convention allows the same proof for every
infinite cardinal base under the stated exponent bound. The source's
limit-cardinal instance is recorded separately.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, supremum in Lemma 5.19, p.57.
**Definition:** The smaller-base power supremum is the union of all lambda-th cardinal powers of cardinals below kappa.
**Rationale:** Encodes exactly the already computed base powers used in the inductive calculation.
**Formalization:** Separation bounds the cardinal bases by kappa; Replacement and Union form the supremum. -/
noncomputable def smallerBasePowerSup (hAC : AxiomOfChoice V) (k l : V) : V :=
  sUnion (image (fun m => cardinalPow hAC m l) (sep k IsCardinal))

/-- **Source:** Jech, Chapter 5, cardinal supremum in Lemma 5.19, p.57.
**Statement:** The smaller-base power supremum is a cardinal.
**Proof:** Each term is a cardinal power, and cardinals are closed under set suprema.
**Formalization:** Includes an empty set of smaller bases. -/
theorem smallerBasePowerSup_isCardinal (hAC : AxiomOfChoice V) (k l : V) :
    IsCardinal (smallerBasePowerSup hAC k l) := by
  apply cardinal_sup
  intro p hp
  obtain ⟨m, _, rfl⟩ := mem_image.mp hp
  exact cardinality_isCardinal hAC _

/-- **Source:** Jech, Chapter 5, term bounds in Lemma 5.19, p.57.
**Statement:** The power at each smaller cardinal base is included in the smaller-base supremum.
**Proof:** It is one of the cardinals being united.
**Formalization:** Retains the cardinalhood and strict-base hypotheses. -/
theorem cardinalPow_le_smallerBaseSup (hAC : AxiomOfChoice V) {m k l : V}
    (hm : IsCardinal m) (hmk : m ∈ˢ k) :
    cardinalPow hAC m l ⊆ˢ smallerBasePowerSup hAC k l :=
  subset_union_of_mem (mem_image.mpr ⟨m, mem_sep.mpr ⟨hmk, hm⟩, rfl⟩)

/-- **Source:** Jech, Chapter 5, supremum upper bounds in Lemma 5.19, p.57.
**Statement:** A common upper bound for all smaller cardinal-base powers bounds their supremum.
**Proof:** Unpack membership in the Replacement image and Union.
**Formalization:** The containing set need not itself be a cardinal. -/
theorem smallerBasePowerSup_le (hAC : AxiomOfChoice V) {k l B : V}
    (h : ∀ m, IsCardinal m → m ∈ˢ k → cardinalPow hAC m l ⊆ˢ B) :
    smallerBasePowerSup hAC k l ⊆ˢ B := by
  intro x hx
  obtain ⟨p, hp, hxp⟩ := mem_sUnion.mp hx
  obtain ⟨m, hm, rfl⟩ := mem_image.mp hp
  exact h m (mem_sep.mp hm).2 (mem_sep.mp hm).1 x hxp

/-- **Source:** Jech, Chapter 5, monotonicity bound in Lemma 5.19, p.57.
**Statement:** The smaller-base supremum is at most the power of the full ordinal base.
**Proof:** Include every smaller cardinal in the ordinal base and apply power monotonicity.
**Formalization:** The comparison is between the actual canonical cardinal outputs. -/
theorem smallerBasePowerSup_le_power (hAC : AxiomOfChoice V) {k l : V} (hk : IsOrdinal k) :
    smallerBasePowerSup hAC k l ⊆ˢ cardinalPow hAC k l :=
  smallerBasePowerSup_le hAC (fun _ _ hm =>
    cardinalPow_mono_base hAC l (cardinalLE_of_subset (hk.subset_of_mem hm)))

private theorem ordinal_le_lt_mem {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive _ _ hbc hm

/-- **Source:** Jech, Chapter 5, product comparison in the proof of Lemma 5.19, p.57.
**Statement:** An ordinal with a cofinal family of nonempty earlier ordinals injects into the product of that family.
**Proof:** At each coordinate record the element if it belongs to that ordinal and otherwise zero; a coordinate above two inputs distinguishes them.
**Formalization:** Constructs the injection as an internal graph of internal tuple graphs and uses no AC premise for the supplied family. -/
theorem cofinalMap_cardinalLE_product {k I F : V} (hk : IsOrdinal k)
    (hF : IsCofinalMap F I k) (hne : ∀ i, i ∈ˢ I → value F i ≠ empty) :
    CardinalLE k (indexedProduct I F) := by
  classical
  let T := fun x => graph I (fun i => if x ∈ˢ value F i then x else empty)
  refine ⟨graph k T, graph_isInjectionFrom ?_ ?_⟩
  · intro x _
    apply graph_mem_indexedProduct
    intro i hi
    by_cases hx : x ∈ˢ value F i
    · rw [ite_eq_left hx]
      exact hx
    · rw [ite_eq_right hx]
      exact (hk.mem (function_value_mem hF.1 hi)).zero_mem_iff.mpr (hne i hi)
  · intro x y hx hy he
    have hxO := hk.mem hx
    have hyO := hk.mem hy
    have hm : ordinalMax x y ∈ˢ k := (ordinalMax_mem_iff hxO hyO hk).mpr ⟨hx, hy⟩
    obtain ⟨i, hi, hmFi⟩ := (cofinalMap_iff_above hk hF.1).mp hF (ordinalMax x y) hm
    have hiO := hk.mem (function_value_mem hF.1 hi)
    have hxFi : x ∈ˢ value F i := ordinal_le_lt_mem hxO (ordinal_max hxO hyO) hiO
      (fun _ hz => mem_binUnion.mpr (Or.inl hz)) hmFi
    have hyFi : y ∈ˢ value F i := ordinal_le_lt_mem hyO (ordinal_max hxO hyO) hiO
      (fun _ hz => mem_binUnion.mpr (Or.inr hz)) hmFi
    have hv := congrArg (fun g => value g i) he
    change value (graph I _) i = value (graph I _) i at hv
    rwa [value_graph_on I _ hi, value_graph_on I _ hi,
      ite_eq_left hxFi, ite_eq_left hyFi] at hv

/-- **Source:** Jech, Chapter 5, Lemma 5.19, p.57.
**Statement:** If the infinite cardinal exponent is at least cofinality, a power equals the smaller-base power supremum raised to cofinality.
**Proof:** Use the explicit cofinal-product injection for the upper bound, then curry and absorb the cofinality exponent for the reverse bound.
**Formalization:** A stronger infinite-cardinal form of the source's limit-cardinal lemma, using actual internal cofinal and product graphs. -/
theorem cardinalPow_smallerBaseSup (hAC : AxiomOfChoice V) {k l : V}
    (hk : IsCardinal k) (hl : IsCardinal l) (hωk : (omega : V) ⊆ˢ k)
    (hωl : (omega : V) ⊆ˢ l) (hcf : cofinality k ⊆ˢ l) :
    cardinalPow hAC k l = cardinalPow hAC (smallerBasePowerSup hAC k l) (cofinality k) := by
  have hc := infiniteCardinal_cofinality_data hk hωk
  have hlim := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.ordinal).mpr hωk)
  have hkn : k ≠ empty := ne_empty_of_mem (hωk _ empty_mem_omega)
  apply Subset.antisymm
  · obtain ⟨F, hF⟩ := (cofinality_spec hlim hkn).1
    let G := graph (cofinality k) (fun i => vsucc (value F i))
    have hGfun : IsFunctionFrom G (cofinality k) k :=
      graph_isFunctionFrom (fun i hi => hlim.succ_mem (function_value_mem hF.1.1 hi))
    have hG : IsCofinalMap G (cofinality k) k := by
      apply (cofinalMap_iff_above hk.ordinal hGfun).mpr
      intro x hx
      obtain ⟨i, hi, hxi⟩ := (cofinalMap_iff_above hk.ordinal hF.1.1).mp hF.1 x hx
      refine ⟨i, hi, ?_⟩
      change x ∈ˢ value (graph (cofinality k) (fun i => vsucc (value F i))) i
      rw [value_graph_on _ _ hi]
      exact mem_vsucc.mpr (Or.inl hxi)
    have hGn : ∀ i, i ∈ˢ cofinality k → value G i ≠ empty := by
      intro i hi
      change value (graph (cofinality k) (fun i => vsucc (value F i))) i ≠ empty
      rw [value_graph_on _ _ hi]
      exact vsucc_ne_empty _
    have hp := cardinalPow_mono_base hAC l (cofinalMap_cardinalLE_product hk.ordinal hG hGn)
    have hswap := cardinalPow_indexedProduct hAC l (cofinality k) G
    change cardinalPow hAC (cardinality hAC (indexedProduct (cofinality k) G)) l = _ at hswap
    rw [cardinalPow_cardinality_base] at hswap
    rw [hswap] at hp
    apply Subset.trans hp
    rw [← indexedCardinalProduct_constant hAC (cofinality k) (smallerBasePowerSup hAC k l)]
    apply cardinality_mono hAC
    apply indexedProduct_mono
    intro i hi
    rw [value_graph_on (cofinality k) (fun i => cardinalPow hAC (value G i) l) hi,
      value_graph_on (cofinality k) (fun _ => smallerBasePowerSup hAC k l) hi]
    have hb := cardinalPow_le_smallerBaseSup (l := l) hAC
      (cardinality_isCardinal hAC (value G i))
      (cardinality_ordinal_lt hAC hk.ordinal (function_value_mem hGfun hi))
    rwa [cardinalPow_cardinality_base] at hb
  · have hm := cardinalPow_mono_base hAC (cofinality k)
      (cardinalLE_of_subset (smallerBasePowerSup_le_power (l := l) hAC hk.ordinal))
    rw [cardinalPow_power] at hm
    have he := (infinite_cardinalAdd_cardinalMul hAC hl hc.1 hωl hc.2.1).2
    rw [ordinalMax_eq_left hcf] at he
    rwa [he] at hm

/-- **Source:** Jech, Chapter 5, exact Lemma 5.19, p.57.
**Statement:** The stated smaller-base supremum formula holds at every limit cardinal when the infinite exponent is at least cofinality.
**Proof:** Specialize the stronger cofinal-product theorem.
**Formalization:** Preserves the source's limit-cardinal and exponent hypotheses. -/
theorem limit_cardinalPow_smallerBaseSup (hAC : AxiomOfChoice V) {k l : V}
    (hk : IsLimitCardinal k) (hl : IsCardinal l) (hωl : (omega : V) ⊆ˢ l)
    (hcf : cofinality k ⊆ˢ l) :
    cardinalPow hAC k l = cardinalPow hAC (smallerBasePowerSup hAC k l) (cofinality k) := by
  obtain ⟨a, ha, rfl⟩ := hk
  exact cardinalPow_smallerBaseSup hAC (aleph_cardinal ha.1) hl (omega_subset_aleph ha.1) hωl hcf

/-!
## The three possibilities in the inductive calculation

**Theorem 5.20.** Fix an infinite cardinal $\lambda$ and let
$\kappa$ be an infinite cardinal.

1. If $\kappa\leq\lambda$, then $\kappa^\lambda=2^\lambda$.
2. If some cardinal $\mu<\kappa$ already satisfies
   $\kappa\leq\mu^\lambda$, then
   $\kappa^\lambda=\mu^\lambda$.
3. Otherwise, suppose $\lambda<\kappa$ and every smaller cardinal
   base satisfies $\mu^\lambda<\kappa$. If
   $\lambda<\operatorname{cf}\kappa$, then
   $\kappa^\lambda=\kappa$. If
   $\operatorname{cf}\kappa\leq\lambda$, then
   $\kappa^\lambda=\gimel(\kappa)$.

The second case explains why an unexpectedly large earlier power
propagates to later bases. Once it contains $\kappa$, raising it
again to the same infinite exponent does not enlarge it, so it
squeezes $\kappa^\lambda$ to that same value.

<details class="proof" markdown="1">
<summary>Proof of Theorem 5.20</summary>

The first case is Lemma 5.6. For the second, monotonicity gives

$$\mu^\lambda\leq\kappa^\lambda
  \leq(\mu^\lambda)^\lambda=\mu^\lambda.$$

In the third case, a below-cofinality exponent is handled by the
bounded-range theorem. If the exponent is at least cofinality but
still below $\kappa$, the cardinal cannot be a successor: successor
regularity would make cofinality equal to $\kappa$. It is therefore
a limit cardinal. Its smaller cardinals are cofinal, and their positive
powers lie between themselves and $\kappa$. The supremum of those
powers is exactly $\kappa$, so Lemma 5.19 gives gimel.

The cofinal-cardinal argument includes $\omega$: each natural ordinal
has a larger natural ordinal still below $\omega$. For a nonzero
limit aleph index, use the earlier alephs in the limit recursion.

</details>
-/

/-- **Source:** Jech, Chapter 5, cofinal smaller cardinals in Theorem 5.20, p.57.
**Statement:** Below a limit cardinal, every ordinal is below a still smaller cardinal.
**Proof:** At omega take the next natural; at a nonzero limit aleph index use the defining union of earlier alephs.
**Formalization:** Includes omega explicitly rather than assuming an uncountable limit cardinal. -/
theorem limitCardinal_cofinal_cardinals {k x : V} (hk : IsLimitCardinal k) (hx : x ∈ˢ k) :
    ∃ m, IsCardinal m ∧ m ∈ˢ k ∧ x ∈ˢ m := by
  classical
  obtain ⟨a, ha, rfl⟩ := hk
  by_cases haz : a = empty
  · subst a
    rw [aleph_zero] at hx ⊢
    exact ⟨vsucc x, natural_isCardinal (vsucc_mem_omega hx), vsucc_mem_omega hx, self_mem_vsucc x⟩
  · obtain ⟨b, hb, hxb⟩ := (mem_aleph_limit_iff ha haz).mp hx
    exact ⟨aleph b, aleph_cardinal (ha.1.mem hb), aleph_strict (ha.1.mem hb) ha.1 hb, hxb⟩

/-- **Source:** Jech, Chapter 5, successor bounds below limit cardinals, pp.57–58.
**Statement:** The cardinal successor of a smaller cardinal is still below a limit cardinal.
**Proof:** Find a larger cardinal still below the limit and use successor minimality.
**Formalization:** Covers finite smaller cardinals as well as infinite ones. -/
theorem limitCardinal_successor_below {k m : V} (hk : IsLimitCardinal k) (hm : m ∈ˢ k) :
    cardinalSuccessor m ∈ˢ k := by
  obtain ⟨n, hn, hnk, hmn⟩ := limitCardinal_cofinal_cardinals hk hm
  obtain ⟨a, ha, rfl⟩ := hk
  exact ordinal_le_lt_mem (cardinalSuccessor_isCardinal m).ordinal hn.ordinal (aleph_ordinal ha.1)
    (cardinalSuccessor_minimal hn hmn) hnk

/-- **Source:** Jech, Chapter 5, supremum calculation in Theorem 5.20(iii), p.57.
**Statement:** At a limit cardinal, if all smaller positive powers are bounded by the cardinal, their supremum equals it.
**Proof:** Cofinal smaller cardinal bases lie below their positive powers, while the hypothesized bounds contain the supremum.
**Formalization:** Exponent positivity is explicit and the supremum is the actual Replacement union. -/
theorem smallerBasePowerSup_eq_self (hAC : AxiomOfChoice V) {k l : V}
    (hk : IsLimitCardinal k) (hln : l ≠ empty)
    (hbound : ∀ m, IsCardinal m → m ∈ˢ k → cardinalPow hAC m l ⊆ˢ k) :
    smallerBasePowerSup hAC k l = k := by
  apply Subset.antisymm (smallerBasePowerSup_le hAC hbound)
  intro x hx
  obtain ⟨m, hm, hmk, hxm⟩ := limitCardinal_cofinal_cardinals hk hx
  exact cardinalPow_le_smallerBaseSup hAC hm hmk x (cardinal_base_le_power hAC hm hln x hxm)

/-- **Source:** Jech, Chapter 5, Theorem 5.20(ii), p.57.
**Statement:** If a smaller base's power already contains a larger base, the larger base has the same power at that infinite exponent.
**Proof:** Sandwich the larger power between the smaller power and its repeated power, then use repeat-exponent absorption.
**Formalization:** This stronger form requires actual base inclusion and does not require the bases themselves to be cardinals. -/
theorem cardinalPow_eq_of_reached_base (hAC : AxiomOfChoice V) {m k l : V}
    (hl : IsCardinal l) (hωl : (omega : V) ⊆ˢ l) (hmk : m ⊆ˢ k)
    (hreach : k ⊆ˢ cardinalPow hAC m l) : cardinalPow hAC k l = cardinalPow hAC m l := by
  apply Subset.antisymm
  · have h := cardinalPow_mono_base hAC l (cardinalLE_of_subset hreach)
    rwa [cardinalPow_repeat_exponent hAC m hl hωl] at h
  · exact cardinalPow_mono_base hAC l (cardinalLE_of_subset hmk)

/-- **Source:** Jech, Chapter 5, Theorem 5.20(iii)(b), p.57.
**Statement:** If all smaller cardinal-base powers stay below k, and the infinite exponent lies between cf k and k, then the power is gimel of k.
**Proof:** Successor regularity forces k to be a limit cardinal; the smaller-base supremum is k, so apply Lemma 5.19.
**Formalization:** Every use of regular-successor behavior consumes the proved AC consequence. -/
theorem cardinalPow_eq_gimel_of_closed_bases (hAC : AxiomOfChoice V) {k l : V}
    (hk : IsCardinal k) (hl : IsCardinal l) (hωk : (omega : V) ⊆ˢ k)
    (hωl : (omega : V) ⊆ˢ l) (hlk : l ∈ˢ k) (hcf : cofinality k ⊆ˢ l)
    (hclosed : ∀ m, IsCardinal m → m ∈ˢ k → cardinalPow hAC m l ∈ˢ k) :
    cardinalPow hAC k l = gimel hAC k := by
  have hlim : IsLimitCardinal k := by
    rcases infinite_cardinal_successor_or_limit hk hωk with hs | hlim
    · obtain ⟨a, ha, he⟩ := hs
      have hr : IsRegularCardinal k := he.symm ▸ aleph_succ_regular hAC ha
      have hlcf : l ∈ˢ cofinality k := hr.2.2.symm ▸ hlk
      exact False.elim (hl.ordinal.not_mem_self (hcf _ hlcf))
    · exact hlim
  have hsup := smallerBasePowerSup_eq_self hAC hlim
    (ne_empty_of_mem (hωl _ empty_mem_omega))
    (fun m hm hmk => hk.ordinal.subset_of_mem (hclosed m hm hmk))
  rw [cardinalPow_smallerBaseSup hAC hk hl hωk hωl hcf, hsup]
  rfl

/-- **Source:** Jech, Chapter 5, Theorem 5.20(iii)(a), p.57.
**Statement:** If all smaller cardinal-base powers stay below k and the positive exponent is below cf k, the power is k.
**Proof:** Apply the bounded-range equality with the strict bounds weakened to inclusions.
**Formalization:** The proved function-set union supplies the upper bound, rather than an assumed continuity law for exponentiation. -/
theorem cardinalPow_eq_self_of_closed_bases (hAC : AxiomOfChoice V) {k l : V}
    (hk : IsCardinal k) (hωk : (omega : V) ⊆ˢ k) (hln : l ≠ empty)
    (hlcf : l ∈ˢ cofinality k)
    (hclosed : ∀ m, IsCardinal m → m ∈ˢ k → cardinalPow hAC m l ∈ˢ k) :
    cardinalPow hAC k l = k :=
  bounded_power_eq_self hAC hk hωk hlcf hln
    (fun m hm hmk => hk.ordinal.subset_of_mem (hclosed m hm hmk))

/-- **Source:** Jech, Chapter 5, complete Theorem 5.20(i)–(iii), p.57.
**Statement:** The dominant-exponent, reached-base, and closed-smaller-base cases give the source's complete inductive calculation of an infinite cardinal power.
**Proof:** Combine Lemma 5.6, repeat-exponent absorption, bounded ranges, and the cofinal-product formula.
**Formalization:** The infinite-cardinal context and every subcase comparison appear explicitly. -/
theorem cardinal_exponentiation_cases (hAC : AxiomOfChoice V) {k l : V}
    (hk : IsCardinal k) (hl : IsCardinal l) (hωk : (omega : V) ⊆ˢ k)
    (hωl : (omega : V) ⊆ˢ l) :
    (k ⊆ˢ l → cardinalPow hAC k l = continuum hAC l) ∧
    (∀ m, IsCardinal m → m ∈ˢ k → k ⊆ˢ cardinalPow hAC m l →
      cardinalPow hAC k l = cardinalPow hAC m l) ∧
    (l ∈ˢ k → (∀ m, IsCardinal m → m ∈ˢ k → cardinalPow hAC m l ∈ˢ k) →
      (l ∈ˢ cofinality k → cardinalPow hAC k l = k) ∧
      (cofinality k ⊆ˢ l → cardinalPow hAC k l = gimel hAC k)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact cardinalPow_eq_binary hAC hl hωl
      (Subset.trans (ordinal_omega.subset_of_mem (vnat_mem_omega 2)) hωk)
  · intro m _ hmk hreach
    exact cardinalPow_eq_of_reached_base hAC hl hωl (hk.ordinal.subset_of_mem hmk) hreach
  · intro hlk hclosed
    exact ⟨fun hcf => cardinalPow_eq_self_of_closed_bases hAC hk hωk
        (ne_empty_of_mem (hωl _ empty_mem_omega)) hcf hclosed,
      fun hcf => cardinalPow_eq_gimel_of_closed_bases hAC hk hl hωk hωl hlk hcf hclosed⟩

/-!
## Corollary 5.21: the possible values

**Statement.** For infinite cardinals $\kappa$ and $\lambda$,
the value of $\kappa^\lambda$ is either $2^\lambda$, or
$\kappa$, or $\gimel(\mu)$ for an infinite cardinal $\mu$
with $\operatorname{cf}\mu\leq\lambda<\mu$.

The corollary does not say which case occurs without further
information. It identifies where the remaining uncertainty resides:
after the elementary binary-power and unchanged-base possibilities,
it is captured by gimel at an appropriate cardinal.

<details class="proof" markdown="1">
<summary>The least base attaining the power</summary>

If neither of the first two equalities holds, choose the least cardinal
$\mu$ such that $\mu^\lambda=\kappa^\lambda$. Such a cardinal
exists because $\kappa$ itself qualifies. Leastness gives
$\mu\leq\kappa$. It also forces $\lambda<\mu$: any base
at most $\lambda$ has power at most $2^\lambda$, while the original
infinite base has power at least $2^\lambda$.

Every smaller cardinal $\nu<\mu$ must satisfy
$\nu^\lambda<\mu$. Otherwise the reached-base case of Theorem
5.20 would give $\nu^\lambda=\mu^\lambda$, contradicting
leastness. If $\lambda<\operatorname{cf}\mu$, the bounded case
would make the power equal to $\mu\leq\kappa$, hence equal to
$\kappa$, another excluded possibility. Thus
$\operatorname{cf}\mu\leq\lambda$, and the remaining case of
Theorem 5.20 gives $\mu^\lambda=\gimel(\mu)$.

</details>
-/

/-- **Source:** Jech, Chapter 5, Corollary 5.21, p.58.
**Statement:** Every power of two infinite cardinals is a binary power, its base, or gimel at an infinite cardinal whose cofinality is at most the exponent and which exceeds the exponent.
**Proof:** Choose the least cardinal base attaining the given power and apply all cases of Theorem 5.20, ruling out earlier attainment and unchanged-base outcomes.
**Formalization:** Uses the proved ordinal class least-member theorem, not a set of all cardinals or a new minimization axiom. -/
theorem cardinalPow_three_values_bounded (hAC : AxiomOfChoice V) {k l : V}
    (hk : IsCardinal k) (hl : IsCardinal l) (hωk : (omega : V) ⊆ˢ k)
    (hωl : (omega : V) ⊆ˢ l) :
    cardinalPow hAC k l = continuum hAC l ∨ cardinalPow hAC k l = k ∨
      ∃ m, IsCardinal m ∧ (omega : V) ⊆ˢ m ∧ m ⊆ˢ k ∧ cofinality m ⊆ˢ l ∧ l ∈ˢ m ∧
        cardinalPow hAC k l = gimel hAC m := by
  classical
  by_cases hbinary : cardinalPow hAC k l = continuum hAC l
  · exact Or.inl hbinary
  by_cases hself : cardinalPow hAC k l = k
  · exact Or.inr (Or.inl hself)
  apply Or.inr
  apply Or.inr
  have hln : l ≠ empty := ne_empty_of_mem (hωl _ empty_mem_omega)
  have h2k : (vnat 2 : V) ⊆ˢ k :=
    Subset.trans (ordinal_omega.subset_of_mem (vnat_mem_omega 2)) hωk
  have hbinaryLower : continuum hAC l ⊆ˢ cardinalPow hAC k l :=
    cardinalPow_mono_base hAC l (cardinalLE_of_subset h2k)
  obtain ⟨m, ⟨hm, hmpow⟩, hleast⟩ := ordinal_class_least
    (fun m => IsCardinal m ∧ cardinalPow hAC m l = cardinalPow hAC k l)
    (fun _ h => h.1.ordinal) ⟨k, hk, rfl⟩
  have hmk : m ⊆ˢ k := by
    rcases hleast k ⟨hk, rfl⟩ with he | hmK
    · rw [he]
      exact Subset.refl m
    · exact hk.ordinal.subset_of_mem hmK
  have hnotEarlier : ∀ n, IsCardinal n → n ∈ˢ m →
      cardinalPow hAC n l ≠ cardinalPow hAC k l := by
    intro n hn hnm heq
    rcases hleast n ⟨hn, heq⟩ with he | hmn
    · subst n
      exact hm.ordinal.not_mem_self hnm
    · exact hm.ordinal.mem_asymm hnm hmn
  have hnotml : ¬ m ⊆ˢ l := by
    intro hml
    have hb := cardinalPow_mono_base hAC l (cardinalLE_of_subset hml)
    have hll := cardinalPow_eq_binary hAC hl hωl
      (Subset.trans (ordinal_omega.subset_of_mem (vnat_mem_omega 2)) hωl) (Subset.refl l)
    rw [hmpow, hll] at hb
    exact hbinary (Subset.antisymm hb hbinaryLower)
  have hlm : l ∈ˢ m := by
    rcases hl.ordinal.trichotomy hm.ordinal with h | he | h
    · exact h
    · exact False.elim (hnotml (he ▸ Subset.refl l))
    · exact False.elim (hnotml (hl.ordinal.subset_of_mem h))
  have hωm : (omega : V) ⊆ˢ m := Subset.trans hωl (hm.ordinal.subset_of_mem hlm)
  have hclosed : ∀ n, IsCardinal n → n ∈ˢ m → cardinalPow hAC n l ∈ˢ m := by
    intro n hn hnm
    have hp := (cardinality_isCardinal hAC (cardinalPowerCarrier n l)).ordinal
    have hbad : m ⊆ˢ cardinalPow hAC n l → False := by
      intro hreach
      have heq := cardinalPow_eq_of_reached_base hAC hl hωl (hm.ordinal.subset_of_mem hnm) hreach
      exact hnotEarlier n hn hnm (heq.symm.trans hmpow)
    rcases hp.trichotomy hm.ordinal with h | he | h
    · exact h
    · exact False.elim (hbad (he.symm ▸ Subset.refl m))
    · exact False.elim (hbad (hp.subset_of_mem h))
  have hc := infiniteCardinal_cofinality_data hm hωm
  have hcf : cofinality m ⊆ˢ l := by
    rcases hl.ordinal.trichotomy hc.1.ordinal with h | he | h
    · have heq := cardinalPow_eq_self_of_closed_bases hAC hm hωm hln h hclosed
      have hKm : cardinalPow hAC k l = m := hmpow.symm.trans heq
      have hupper : cardinalPow hAC k l ⊆ˢ k := by
        rw [hKm]
        exact hmk
      exact False.elim (hself (Subset.antisymm hupper (cardinal_base_le_power hAC hk hln)))
    · exact he ▸ Subset.refl l
    · exact hl.ordinal.subset_of_mem h
  exact ⟨m, hm, hωm, hmk, hcf, hlm, hmpow.symm.trans
    (cardinalPow_eq_gimel_of_closed_bases hAC hm hl hωm hωl hlm hcf hclosed)⟩

/-- **Source:** Jech, Chapter 5, exact Corollary 5.21, p.58.
**Statement:** Every infinite cardinal power is the exponent's binary power, the base, or gimel at a cardinal with cofinality at most the exponent but greater than that exponent.
**Proof:** Discard the additional bound on the least witnessing base in the proved stronger classification.
**Formalization:** Retains precisely the three alternatives displayed in the source; the stronger theorem also records that the gimel argument is no larger than the original base. -/
theorem cardinalPow_three_values (hAC : AxiomOfChoice V) {k l : V}
    (hk : IsCardinal k) (hl : IsCardinal l) (hωk : (omega : V) ⊆ˢ k)
    (hωl : (omega : V) ⊆ˢ l) :
    cardinalPow hAC k l = continuum hAC l ∨ cardinalPow hAC k l = k ∨
      ∃ m, IsCardinal m ∧ (omega : V) ⊆ˢ m ∧ cofinality m ⊆ˢ l ∧ l ∈ˢ m ∧
        cardinalPow hAC k l = gimel hAC m := by
  rcases cardinalPow_three_values_bounded hAC hk hl hωk hωl with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨m, hm, hωm, _, hcf, hlm, he⟩ := h
    exact Or.inr (Or.inr ⟨m, hm, hωm, hcf, hlm, he⟩)

end Jech.Chapter05
