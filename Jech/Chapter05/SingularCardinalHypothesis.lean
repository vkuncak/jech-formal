import Jech.Chapter05.CardinalExponentiation

/-!
# The Singular Cardinal Hypothesis

## The smallest permitted cofinal power

For an infinite cardinal $\kappa$, the cofinal diagonal argument
forces $\kappa<\kappa^{\operatorname{cf}\kappa}$. If
$2^{\operatorname{cf}\kappa}<\kappa$, the smallest possible value
is therefore $\kappa^+$. The **Singular Cardinal Hypothesis**, or
**SCH**, asserts that this smallest value occurs whenever $\kappa$
is singular:

$$2^{\operatorname{cf}\kappa}<\kappa
  \quad\Longrightarrow\quad
  \kappa^{\operatorname{cf}\kappa}=\kappa^+.$$

The antecedent matters. If $\kappa\leq2^{\operatorname{cf}\kappa}$,
the elementary exponent sandwich already determines the cofinal power
as $2^{\operatorname{cf}\kappa}$. GCH implies SCH because GCH
sets every infinite gimel value to the successor cardinal. SCH is
formulated separately: its consequences below assume SCH explicitly,
without assuming GCH.

The source later relates failures of SCH to large-cardinal consistency
strength. Those later metamathematical results are not hypotheses or
new axioms of this development.

<details class="proof" markdown="1">
<summary>The two elementary cofinal-power bounds</summary>

König's strict lower bound and successor minimality give
$\kappa^+\leq\gimel(\kappa)$. If the binary cofinality power
already contains the base, Lemma 5.6's stronger sandwich gives
$\gimel(\kappa)=2^{\operatorname{cf}\kappa}$. Otherwise SCH
postulates exactly the remaining minimal-value equality, restricted
to singular cardinals. Its implication from GCH is the previously
proved equality of gimel with the successor under GCH.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, stronger base sandwich preceding SCH, pp.51,58.
**Statement:** An infinite base contained in the binary power of an infinite cardinal exponent has that same power.
**Proof:** Translate the base inclusion into an injection into the binary function carrier and apply the proved stronger sandwich.
**Formalization:** The target comparison is converted through the canonical cardinal representative bijection. -/
theorem cardinalPow_eq_continuum_of_base_le_continuum (hAC : AxiomOfChoice V) {k l : V}
    (hl : IsCardinal l) (hωk : (omega : V) ⊆ˢ k) (hωl : (omega : V) ⊆ˢ l)
    (hbound : k ⊆ˢ continuum hAC l) : cardinalPow hAC k l = continuum hAC l :=
  cardinalPow_eq_binary_of_bounds hAC hl hωl
    (cardinalLE_of_subset (Subset.trans (ordinal_omega.subset_of_mem (vnat_mem_omega 2)) hωk))
    ((cardinalLE_of_subset hbound).trans
      (cardinality_equinumerous hAC (cardinalPowerCarrier (vnat 2) l)).symm.cardinalLE)

/-- **Source:** Jech, Chapter 5, Singular Cardinal Hypothesis, p.58.
**Definition:** SCH assigns the successor-cardinal value to gimel at every singular cardinal whose binary cofinality power is smaller than the cardinal.
**Rationale:** This is the smallest value permitted by the cofinal diagonal theorem in that case.
**Formalization:** A named proposition over the existing set universe, with the AC premise explicit and no additional axioms asserted. -/
def SingularCardinalHypothesis (hAC : AxiomOfChoice V) : Prop :=
  ∀ k, IsSingularCardinal k → continuum hAC (cofinality k) ∈ˢ k →
    gimel hAC k = cardinalSuccessor k

/-- **Source:** Jech, Chapter 5, GCH implies SCH, p.58.
**Statement:** The Generalized Continuum Hypothesis implies the Singular Cardinal Hypothesis.
**Proof:** Under GCH, gimel is the successor at every infinite cardinal, in particular at each singular cardinal satisfying the SCH antecedent.
**Formalization:** Proves an implication between the two explicit propositions rather than assuming either. -/
theorem gch_implies_sch (hAC : AxiomOfChoice V) (hGCH : GeneralizedContinuumHypothesis hAC) :
    SingularCardinalHypothesis hAC := by
  intro k hk _
  exact hGCH.gimel hAC hk.1 hk.2.1

/-- **Source:** Jech, Chapter 5, SCH boundary preceding Theorem 5.22, p.58.
**Statement:** If a cardinal is at most the binary power of its cofinality, its gimel value is exactly that binary power.
**Proof:** Apply the stronger cardinal-power sandwich to its infinite cardinal cofinality.
**Formalization:** Applies to all infinite cardinals and uses no SCH premise. -/
theorem gimel_eq_cofinality_continuum_of_le (hAC : AxiomOfChoice V) {k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (hle : k ⊆ˢ continuum hAC (cofinality k)) :
    gimel hAC k = continuum hAC (cofinality k) := by
  have hc := infiniteCardinal_cofinality_data hk hω
  exact cardinalPow_eq_continuum_of_base_le_continuum hAC hc.1 hω hc.2.1 hle

/-- **Source:** Jech, Chapter 5, least permitted SCH value, p.58.
**Statement:** The successor of an infinite cardinal is always at most its gimel value.
**Proof:** Gimel is a cardinal strictly larger than the base, so successor minimality applies.
**Formalization:** No SCH or GCH premise is needed for this lower bound. -/
theorem cardinalSuccessor_le_gimel (hAC : AxiomOfChoice V) {k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) : cardinalSuccessor k ⊆ˢ gimel hAC k :=
  cardinalSuccessor_minimal (gimel_isCardinal hAC k) (cardinal_lt_gimel hAC hk hω)

/-!
## Theorem 5.22(i): continuum at singular cardinals

**Statement.** Assume SCH and let $\kappa$ be singular. Then

1. $2^\kappa=2^{<\kappa}$ if continuum is eventually constant
   below $\kappa$;
2. $2^\kappa=(2^{<\kappa})^+$ otherwise.

Thus, once the earlier continuum values are known, SCH permits no
further ambiguity at a singular cardinal: take their attained value
when they eventually settle, and their supremum's successor otherwise.

<details class="proof" markdown="1">
<summary>Proof of the two singular-continuum cases</summary>

The plateau case is Corollary 5.17 and does not require SCH. In the
other case put $M=2^{<\kappa}$. The nonconstant-sequence theorem
gives $\operatorname{cf}M=\operatorname{cf}\kappa$ and
$2^\kappa=\gimel(M)$. Since $\kappa\leq M$ and
$\operatorname{cf}\kappa<\kappa$, the cardinal $M$ is singular.
Moreover $2^{\operatorname{cf}\kappa}<M$, because every earlier
continuum value is strictly below this unattained supremum. SCH at
$M$ now gives $\gimel(M)=M^+$.

The printed proof's sentence assigning the cofinal-power case to
“eventually constant” has its two cases reversed. The cofinality
calculation just used belongs to the **not eventually constant**
case, exactly as in the theorem statement.

</details>
-/

/-- **Source:** Jech, Chapter 5, Theorem 5.22(i)(b), p.59.
**Statement:** Under SCH, continuum at a singular cardinal with no eventual plateau is the successor of bounded continuum.
**Proof:** Bounded continuum is singular with the same cofinality, and its binary cofinality power is strictly below it; apply SCH there.
**Formalization:** Proves all hypotheses of SCH at the new supremum cardinal from the actual nonconstant approximant graph. -/
theorem sch_continuum_nonconstant (hAC : AxiomOfChoice V) (hSCH : SingularCardinalHypothesis hAC)
    {k : V} (hk : IsSingularCardinal k) (he : ¬ IsEventuallyConstantContinuum hAC k) :
    continuum hAC k = cardinalSuccessor (continuumBelow hAC k) := by
  have hM := continuumBelow_isCardinal hAC k
  have hkM := ordinal_subset_continuumBelow hAC hk.1.ordinal
  have hωM := Subset.trans hk.2.1 hkM
  have hcf := continuumBelow_cofinality_of_not_eventual hAC hk.1 hk.2.1 he
  have hsing : IsSingularCardinal (continuumBelow hAC k) := by
    refine ⟨hM, hωM, ?_⟩
    rw [hcf]
    exact hkM _ hk.2.2
  have hc := infiniteCardinal_cofinality_data hk.1 hk.2.1
  have hsmall : continuum hAC (cofinality (continuumBelow hAC k)) ∈ˢ continuumBelow hAC k := by
    rw [hcf]
    exact continuum_lt_below_of_not_eventual hAC he hc.1 hk.2.2
  exact (continuum_eq_gimel_below_of_not_eventual hAC hk.1 hk.2.1 he).trans
    (hSCH _ hsing hsmall)

/-- **Source:** Jech, Chapter 5, complete Theorem 5.22(i)(a)–(b), p.59.
**Statement:** Under SCH, a singular continuum value is bounded continuum on an eventual plateau and its successor otherwise.
**Proof:** Combine Corollary 5.17 with the SCH calculation at the unattained supremum.
**Formalization:** Records both implications of the source's case distinction. -/
theorem sch_continuum_cases (hAC : AxiomOfChoice V) (hSCH : SingularCardinalHypothesis hAC)
    {k : V} (hk : IsSingularCardinal k) :
    (IsEventuallyConstantContinuum hAC k → continuum hAC k = continuumBelow hAC k) ∧
    (¬ IsEventuallyConstantContinuum hAC k →
      continuum hAC k = cardinalSuccessor (continuumBelow hAC k)) :=
  ⟨continuum_eq_below_of_singular_eventual hAC hk, sch_continuum_nonconstant hAC hSCH hk⟩

private theorem ordinal_le_lt_mem {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive _ _ hbc hm

/-!
## Theorem 5.22(ii): arbitrary infinite powers under SCH

**Statement.** Assume SCH, and let $\kappa$ and $\lambda$ be
infinite cardinals. Then:

1. if $\kappa\leq2^\lambda$, then $\kappa^\lambda=2^\lambda$;
2. if $2^\lambda<\kappa$ and $\lambda<\operatorname{cf}\kappa$,
   then $\kappa^\lambda=\kappa$;
3. if $2^\lambda<\kappa$ and $\operatorname{cf}\kappa\leq\lambda$,
   then $\kappa^\lambda=\kappa^+$.

The first line is the elementary exponent sandwich. For the other
two, the earlier classification of all powers gives a short proof.
Its least-base construction records that a possible gimel argument
$\mu$ is at most the original base $\kappa$.

<details class="proof" markdown="1">
<summary>Proof using the least-base classification</summary>

Suppose $2^\lambda<\kappa$. The binary-power alternative is
impossible because $\kappa\leq\kappa^\lambda$. If the power
is $\gimel(\mu)$, the classification supplies
$\mu\leq\kappa$ and $\operatorname{cf}\mu\leq\lambda<\mu$.
The cardinal $\mu$ must exceed $2^\lambda$: otherwise

$$\gimel(\mu)
 \leq(2^\lambda)^{\operatorname{cf}\mu}=2^\lambda,$$

contradicting the lower bound by $\kappa$. Thus $\mu$ is singular
and $2^{\operatorname{cf}\mu}\leq2^\lambda<\mu$; SCH gives
$\gimel(\mu)=\mu^+$.

If $\mu<\kappa$, this power is at most $\kappa$, hence equals
$\kappa$. If $\mu=\kappa$, it is $\kappa^+$ and the
classification already requires $\operatorname{cf}\kappa\leq\lambda$.
Finally, the cofinal diagonal theorem rules out the unchanged-base
value when $\operatorname{cf}\kappa\leq\lambda$. This proves
the second and third lines.

The source presents an induction using Hausdorff at successors and
Theorem 5.20 at limits. Those ingredients have already been proved;
the least-base corollary packages their inductive content and yields
the same complete statement here.

</details>
-/

/-- **Source:** Jech, Chapter 5, gimel reduction in Theorem 5.22(ii), p.59.
**Statement:** Under SCH, a gimel witness for a power above the exponent's continuum is a successor-cardinal value.
**Proof:** The witness must exceed that continuum; its cofinality is at most the exponent and the exponent is below it, so SCH applies.
**Formalization:** Proves singularity and the strict binary-cofinality-power hypothesis before invoking SCH. -/
theorem sch_gimel_witness (hAC : AxiomOfChoice V) (hSCH : SingularCardinalHypothesis hAC)
    {k l m : V} (hk : IsCardinal k) (hl : IsCardinal l) (hm : IsCardinal m)
    (hωl : (omega : V) ⊆ˢ l) (hωm : (omega : V) ⊆ˢ m)
    (hCk : continuum hAC l ∈ˢ k) (hcf : cofinality m ⊆ˢ l) (hlm : l ∈ˢ m)
    (he : cardinalPow hAC k l = gimel hAC m) :
    cardinalPow hAC k l = cardinalSuccessor m := by
  have hc := infiniteCardinal_cofinality_data hm hωm
  have hC := continuum_isCardinal hAC l
  have hnot : ¬ m ⊆ˢ continuum hAC l := by
    intro hmC
    have hp := cardinalPow_mono_base hAC (cofinality m) (cardinalLE_of_subset hmC)
    rw [continuum_power_absorb hAC hl hc.1 hωl hc.2.1 hcf] at hp
    have hbase := cardinal_base_le_power hAC hk (ne_empty_of_mem (hωl _ empty_mem_omega))
    rw [he] at hbase
    exact hC.ordinal.not_mem_self ((Subset.trans hbase hp) _ hCk)
  have hCm : continuum hAC l ∈ˢ m := by
    rcases hC.ordinal.trichotomy hm.ordinal with h | heq | h
    · exact h
    · exact False.elim (hnot (heq ▸ Subset.refl (continuum hAC l)))
    · exact False.elim (hnot (hC.ordinal.subset_of_mem h))
  have hsing : IsSingularCardinal m :=
    ⟨hm, hωm, ordinal_le_lt_mem hc.1.ordinal hl.ordinal hm.ordinal hcf hlm⟩
  have hsmall : continuum hAC (cofinality m) ∈ˢ m :=
    ordinal_le_lt_mem (continuum_isCardinal hAC _).ordinal hC.ordinal hm.ordinal
      (continuum_mono hAC hcf) hCm
  exact he.trans (hSCH m hsing hsmall)

/-- **Source:** Jech, Chapter 5, Theorem 5.22(ii)(b)–(c), p.59.
**Statement:** Under SCH, a base above the exponent's continuum has power equal to itself below cofinality and to its successor at or above cofinality.
**Proof:** Use the least-base three-value classification, reduce its gimel witness by SCH, and distinguish whether that witness is the original base.
**Formalization:** The cofinal diagonal supplies the strictness needed to exclude the unchanged-base case. -/
theorem sch_power_above_continuum (hAC : AxiomOfChoice V) (hSCH : SingularCardinalHypothesis hAC)
    {k l : V} (hk : IsCardinal k) (hl : IsCardinal l) (hωk : (omega : V) ⊆ˢ k)
    (hωl : (omega : V) ⊆ˢ l) (hCk : continuum hAC l ∈ˢ k) :
    (l ∈ˢ cofinality k → cardinalPow hAC k l = k) ∧
    (cofinality k ⊆ˢ l → cardinalPow hAC k l = cardinalSuccessor k) := by
  have hbase := cardinal_base_le_power hAC hk (ne_empty_of_mem (hωl _ empty_mem_omega))
  rcases cardinalPow_three_values_bounded hAC hk hl hωk hωl with hbinary | hself | hthird
  · rw [hbinary] at hbase
    exact False.elim ((continuum_isCardinal hAC l).ordinal.not_mem_self (hbase _ hCk))
  · refine ⟨fun _ => hself, ?_⟩
    intro hcf
    have hgt := cardinalPow_gt_of_cofinality_le hAC hk hωk (cardinalLE_of_subset hcf)
    rw [hself] at hgt
    exact False.elim (hk.ordinal.not_mem_self hgt)
  · obtain ⟨m, hm, hωm, hmk, hcfm, hlm, he⟩ := hthird
    have hsucc := sch_gimel_witness hAC hSCH hk hl hm hωl hωm hCk hcfm hlm he
    refine ⟨?_, ?_⟩
    · intro hlcf
      have hmlt : m ∈ˢ k := by
        rcases (hm.ordinal.subset_iff hk.ordinal).mp hmk with heq | hlt
        · subst m
          exact False.elim (hl.ordinal.not_mem_self (hcfm _ hlcf))
        · exact hlt
      apply Subset.antisymm _ hbase
      rw [hsucc]
      exact cardinalSuccessor_minimal hk hmlt
    · intro hcfk
      have hgt := cardinalPow_gt_of_cofinality_le hAC hk hωk (cardinalLE_of_subset hcfk)
      rcases (hm.ordinal.subset_iff hk.ordinal).mp hmk with heq | hlt
      · rwa [heq] at hsucc
      · have hupper : cardinalPow hAC k l ⊆ˢ k := by
          rw [hsucc]
          exact cardinalSuccessor_minimal hk hlt
        exact False.elim (hk.ordinal.not_mem_self (hupper _ hgt))

/-- **Source:** Jech, Chapter 5, complete Theorem 5.22(ii)(a)–(c), p.59.
**Statement:** SCH gives the binary-power value below the exponent's continuum, the unchanged-base value above it with small exponent, and the successor value above it with cofinal exponent.
**Proof:** Combine the unconditional stronger sandwich with the two proved SCH cases above continuum.
**Formalization:** All three displayed hypotheses and both infinite-cardinal assumptions are explicit. -/
theorem sch_cardinal_exponentiation (hAC : AxiomOfChoice V) (hSCH : SingularCardinalHypothesis hAC)
    {k l : V} (hk : IsCardinal k) (hl : IsCardinal l) (hωk : (omega : V) ⊆ˢ k)
    (hωl : (omega : V) ⊆ˢ l) :
    (k ⊆ˢ continuum hAC l → cardinalPow hAC k l = continuum hAC l) ∧
    (continuum hAC l ∈ˢ k → l ∈ˢ cofinality k → cardinalPow hAC k l = k) ∧
    (continuum hAC l ∈ˢ k → cofinality k ⊆ˢ l →
      cardinalPow hAC k l = cardinalSuccessor k) :=
  ⟨cardinalPow_eq_continuum_of_base_le_continuum hAC hl hωk hωl,
    fun hCk => (sch_power_above_continuum hAC hSCH hk hl hωk hωl hCk).1,
    fun hCk => (sch_power_above_continuum hAC hSCH hk hl hωk hωl hCk).2⟩

end Jech.Chapter05
