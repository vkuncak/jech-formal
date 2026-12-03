import Jech.Chapter05.AdvancedCardinalExercises

/-!
# Exercises on powers of early alephs

The next three exercises compare two adjacent infinite cardinal
exponents. The comparison is especially effective while the aleph
index is smaller than the larger exponent. At a limit index in this
range, the index has cardinality at most the smaller exponent; so
does the cofinality of its aleph. This is the reason for the bounds
on the indices in the exercise statements.

We prove the common assertion first. If $\mu$ is an infinite
cardinal, $\theta=\mu^+$, and $\alpha<\theta$, then

$$\aleph_\alpha^\theta
 =\aleph_\alpha^\mu\cdot2^\theta.$$

The product on the right is the maximum of its two infinite
factors. Both factors are always lower bounds for the left side.
The work is to establish the matching upper bound.

<details class="proof" markdown="1">
<summary>Induction on the aleph index</summary>

At index zero, the base is at most both exponents, and the binary
power calculation applies. At a successor index, Hausdorff's
formula says that the new power is the maximum of the preceding
power and the new base. Both are bounded by the proposed answer.

At a positive limit index, write $\kappa=\aleph_\alpha$ and
$\delta=\operatorname{cf}\kappa$. The index bound implies
$\delta\leq\mu$. Let
$D=\max(\kappa^\mu,2^\theta)$. Every smaller infinite
base is an earlier aleph, so induction bounds its $\theta$-power
by $D$; finite bases satisfy the same bound directly. Lemma 5.19
therefore gives $\kappa^\theta\leq D^\delta$.
If $D=\kappa^\mu$, currying and $\mu\delta=\mu$
give $D^\delta=D$. If $D=2^\theta$, the equality follows
from $\delta\leq\theta$. This finishes the induction.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem cardinal_max {a b : V} (ha : IsCardinal a) (hb : IsCardinal b) :
    IsCardinal (ordinalMax a b) := by
  rcases ordinalMax_eq_either ha.ordinal hb.ordinal with he | he
  · exact he.symm ▸ ha
  · exact he.symm ▸ hb

private theorem infinite_power {A B : V} (hAC : AxiomOfChoice V) (hA : IsCardinal A)
    (hω : (omega : V) ⊆ˢ A) (hB : B ≠ empty) :
    (omega : V) ⊆ˢ cardinalPow hAC A B :=
  Subset.trans hω (cardinal_base_le_power hAC hA hB)

/-- **Source:** Jech, Chapter 5, common induction behind Exercises 5.18–5.20, p.60.
**Statement:** Below the successor of an infinite cardinal exponent, an aleph's power at that successor is its smaller power times the successor's continuum.
**Proof:** Transfinite induction uses the binary calculation at zero, Hausdorff at successors, and the smaller-base supremum formula at limits whose cofinality is at most the smaller exponent.
**Formalization:** Proves the common result for every infinite cardinal exponent, retaining explicit AC and internal cardinal powers. -/
theorem aleph_power_successor_exponent (hAC : AxiomOfChoice V) {m a : V}
    (hm : IsCardinal m) (hωm : (omega : V) ⊆ˢ m) (ha : IsOrdinal a)
    (ham : a ∈ˢ cardinalSuccessor m) :
    cardinalPow hAC (aleph a) (cardinalSuccessor m) =
      cardinalMul hAC (cardinalPow hAC (aleph a) m) (continuum hAC (cardinalSuccessor m)) := by
  let t := cardinalSuccessor m
  have ht : IsCardinal t := cardinalSuccessor_isCardinal m
  have hmt : m ⊆ˢ t := ht.ordinal.subset_of_mem (cardinalSuccessor_gt hm.ordinal)
  have hωt := Subset.trans hωm hmt
  have hmn : m ≠ empty := ne_empty_of_mem (hωm _ empty_mem_omega)
  have htC := continuum_isCardinal hAC t
  have hωC := omega_subset_continuum hAC ht hωt
  have htwo : (vnat 2 : V) ⊆ˢ omega := ordinal_omega.subset_of_mem (vnat_mem_omega 2)
  have hlow : ∀ b, IsOrdinal b →
      ordinalMax (cardinalPow hAC (aleph b) m) (continuum hAC t) ⊆ˢ
        cardinalPow hAC (aleph b) t := by
    intro b hb x hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact cardinalPow_mono_exponent hAC (aleph b) hmn (cardinalLE_of_subset hmt) x hx
    · exact cardinalPow_mono_base hAC t
        (cardinalLE_of_subset (Subset.trans htwo (omega_subset_aleph hb))) x hx
  have hmain : ∀ b, IsOrdinal b → b ∈ˢ t →
      cardinalPow hAC (aleph b) t =
        ordinalMax (cardinalPow hAC (aleph b) m) (continuum hAC t) := by
    apply transfinite_induction
    · intro _
      apply Subset.antisymm _ (hlow empty ordinal_empty)
      rw [aleph_zero, cardinalPow_eq_binary hAC ht hωt htwo hωt]
      exact fun _ hx => mem_binUnion.mpr (Or.inr hx)
    · intro b hb ih hbt
      have hbsmall : b ∈ˢ t := ht.ordinal.transitive _ _ hbt (self_mem_vsucc b)
      have hi := ih hbsmall
      apply Subset.antisymm _ (hlow (vsucc b) hb.succ)
      let k := cardinalSuccessor (aleph b)
      have hk : IsCardinal k := cardinalSuccessor_isCardinal (aleph b)
      have hbk : aleph b ⊆ˢ k := hk.ordinal.subset_of_mem (cardinalSuccessor_gt (aleph_ordinal hb))
      have hωk := Subset.trans (omega_subset_aleph hb) hbk
      have hp := (cardinalArithmetic_isCardinal hAC (aleph b) t).2.2
      have hωp := infinite_power hAC (aleph_cardinal hb) (omega_subset_aleph hb)
        (ne_empty_of_mem (hωt _ empty_mem_omega))
      rw [aleph_succ hb, hausdorff_cardinalPower hAC (aleph_cardinal hb) ht
        (omega_subset_aleph hb) hωt,
        (infinite_cardinalAdd_cardinalMul hAC hp hk hωp hωk).2]
      intro x hx
      rcases mem_binUnion.mp hx with hx | hx
      · rw [hi] at hx
        rcases mem_binUnion.mp hx with hx | hx
        · exact mem_binUnion.mpr (Or.inl
            (cardinalPow_mono_base hAC m (cardinalLE_of_subset hbk) x hx))
        · exact mem_binUnion.mpr (Or.inr hx)
      · exact mem_binUnion.mpr (Or.inl (cardinal_base_le_power hAC hk hmn x hx))
    · intro b hb hbn ih hbt
      have hk := aleph_cardinal hb.1
      have hωk := omega_subset_aleph hb.1
      have hc := infiniteCardinal_cofinality_data hk hωk
      have hcfm : cofinality (aleph b) ⊆ˢ m := by
        rw [cofinality_aleph_limit hb hbn]
        exact (cardinalLE_iff_subset_of_cardinals (cofinality_isCardinal hb hbn) hm).mp
          ((cardinalLE_of_subset (cofinality_le hb hbn)).trans (mem_hartogs_iff.mp hbt).2)
      let D := ordinalMax (cardinalPow hAC (aleph b) m) (continuum hAC t)
      have hp := (cardinalArithmetic_isCardinal hAC (aleph b) m).2.2
      have hsmall : smallerBasePowerSup hAC (aleph b) t ⊆ˢ D := by
        apply smallerBasePowerSup_le hAC
        intro n hn hnk
        have hfinite : n ∈ˢ (omega : V) → cardinalPow hAC n t ⊆ˢ D := by
          intro hnω
          have hnC := cardinalPow_mono_base hAC t
            (cardinalLE_of_subset (Subset.trans (ordinal_omega.subset_of_mem hnω) hωm))
          rw [cardinalPow_eq_binary hAC ht hωt (Subset.trans htwo hωm) hmt] at hnC
          exact fun x hx => mem_binUnion.mpr (Or.inr (hnC x hx))
        have hinfinite : (omega : V) ⊆ˢ n → cardinalPow hAC n t ⊆ˢ D := by
          intro hωn
          obtain ⟨c, hcO, rfl⟩ := infinite_cardinal_is_aleph hn hωn
          have hcb := (aleph_mem_iff hcO hb.1).mp hnk
          rw [ih c hcb (ht.ordinal.transitive _ _ hbt hcb)]
          intro x hx
          rcases mem_binUnion.mp hx with hx | hx
          · exact mem_binUnion.mpr (Or.inl (cardinalPow_mono_base hAC m
              (cardinalLE_of_subset (hk.ordinal.subset_of_mem hnk)) x hx))
          · exact mem_binUnion.mpr (Or.inr hx)
        rcases hn.ordinal.trichotomy ordinal_omega with h | he | h
        · exact hfinite h
        · exact hinfinite (he.symm ▸ Subset.refl omega)
        · exact hinfinite (hn.ordinal.subset_of_mem h)
      have hDabsorb : cardinalPow hAC D (cofinality (aleph b)) = D := by
        rcases ordinalMax_eq_either hp.ordinal htC.ordinal with he | he
        · change D = cardinalPow hAC (aleph b) m at he
          rw [he, cardinalPow_power]
          have hmcf := (infinite_cardinalAdd_cardinalMul hAC hm hc.1 hωm hc.2.1).2
          rw [ordinalMax_eq_left hcfm] at hmcf
          rw [hmcf]
        · change D = continuum hAC t at he
          rw [he]
          exact continuum_power_absorb hAC ht hc.1 hωt hc.2.1 (Subset.trans hcfm hmt)
      apply Subset.antisymm _ (hlow b hb.1)
      rw [cardinalPow_smallerBaseSup hAC hk ht hωk hωt (Subset.trans hcfm hmt)]
      have h := cardinalPow_mono_base hAC (cofinality (aleph b)) (cardinalLE_of_subset hsmall)
      rwa [hDabsorb] at h
  rw [(infinite_cardinalAdd_cardinalMul hAC
    (cardinalArithmetic_isCardinal hAC (aleph a) m).2.2 htC
    (infinite_power hAC (aleph_cardinal ha) (omega_subset_aleph ha) hmn) hωC).2]
  exact hmain a ha ham

private theorem first_successor : cardinalSuccessor (omega : V) = aleph (vnat 1) := by
  change cardinalSuccessor (omega : V) = aleph (vsucc empty)
  rw [aleph_succ ordinal_empty, aleph_zero]

private theorem second_successor : cardinalSuccessor (aleph (vnat 1) : V) = aleph (vnat 2) := by
  change cardinalSuccessor (aleph (vnat 1) : V) = aleph (vsucc (vnat 1))
  rw [aleph_succ (ordinal_natural (vnat_mem_omega 1))]

private theorem omega_below_first : (omega : V) ∈ˢ aleph (vnat 1) := by
  rw [← first_successor]
  exact cardinalSuccessor_gt ordinal_omega

/-!
## Exercise 5.18

**Statement.** Prove
$\aleph_\omega^{\aleph_1}
 =\aleph_\omega^{\aleph_0}\cdot2^{\aleph_1}$.

The smaller exponent is countable, but the larger one is the first
uncountable cardinal. The omega-indexed aleph has countable
cofinality, which makes it a natural first example of the limit
step in the preceding induction.

<details class="proof" markdown="1">
<summary>Solution</summary>

Apply the general identity with $\mu=\omega$ and
$\alpha=\omega<\omega_1$. The successor cardinal of
$\omega$ is $\aleph_1$.

</details>
-/

/-- **Source:** Jech, Chapter 5, Exercise 5.18, p.60.
**Statement:** The aleph-one power of the omega-indexed aleph is its countable power times the continuum at aleph one.
**Proof:** Specialize the general adjacent-exponent induction to omega and its successor cardinal.
**Formalization:** Uses the actual omega ordinal as both index and smaller exponent. -/
theorem exercise_5_18 (hAC : AxiomOfChoice V) :
    cardinalPow hAC (aleph (omega : V)) (aleph (vnat 1)) =
      cardinalMul hAC (cardinalPow hAC (aleph omega) omega) (continuum hAC (aleph (vnat 1))) := by
  have h := aleph_power_successor_exponent hAC omega_isCardinal (Subset.refl omega)
    ordinal_omega (cardinalSuccessor_gt ordinal_omega)
  rwa [first_successor] at h

/-!
## Exercise 5.19

**Statement.** If $\alpha<\omega_1$, prove
$\aleph_\alpha^{\aleph_1}
 =\aleph_\alpha^{\aleph_0}\cdot2^{\aleph_1}$.

<details class="proof" markdown="1">
<summary>Solution</summary>

Use the same adjacent-exponent identity with $\mu=\omega$,
now keeping the arbitrary countable ordinal index. The index bound
is precisely the hypothesis needed in the limit step.

</details>
-/

/-- **Source:** Jech, Chapter 5, Exercise 5.19, p.60.
**Statement:** Every countable ordinal index satisfies the displayed aleph-one versus countable power identity.
**Proof:** Use the general theorem at omega and identify its cardinal successor with aleph one.
**Formalization:** The index is any member of the actual first uncountable ordinal. -/
theorem exercise_5_19 (hAC : AxiomOfChoice V) {a : V} (ha : a ∈ˢ aleph (vnat 1)) :
    cardinalPow hAC (aleph a) (aleph (vnat 1)) =
      cardinalMul hAC (cardinalPow hAC (aleph a) omega) (continuum hAC (aleph (vnat 1))) := by
  have h := aleph_power_successor_exponent hAC omega_isCardinal (Subset.refl omega)
    ((aleph_ordinal (ordinal_natural (vnat_mem_omega 1))).mem ha)
    ((first_successor (V := V)).symm ▸ ha)
  rwa [first_successor] at h

/-!
## Exercise 5.20

**Statement.** If $\alpha<\omega_2$, prove
$\aleph_\alpha^{\aleph_2}
 =\aleph_\alpha^{\aleph_1}\cdot2^{\aleph_2}$.

<details class="proof" markdown="1">
<summary>Solution</summary>

Set $\mu=\aleph_1$ in the general result. Its successor is
$\aleph_2$, and the allowed indices are exactly those below
the ordinal $\omega_2$.

</details>
-/

/-- **Source:** Jech, Chapter 5, Exercise 5.20, p.60.
**Statement:** Below omega two, the aleph-two power of an indexed aleph is its aleph-one power times the continuum at aleph two.
**Proof:** Apply the adjacent-exponent induction at the first uncountable cardinal.
**Formalization:** Identifies omega two with the second infinite cardinal ordinal via the aleph successor recursion. -/
theorem exercise_5_20 (hAC : AxiomOfChoice V) {a : V} (ha : a ∈ˢ aleph (vnat 2)) :
    cardinalPow hAC (aleph a) (aleph (vnat 2)) =
      cardinalMul hAC (cardinalPow hAC (aleph a) (aleph (vnat 1)))
        (continuum hAC (aleph (vnat 2))) := by
  have h := aleph_power_successor_exponent hAC
    (aleph_cardinal (ordinal_natural (vnat_mem_omega 1)))
    (omega_subset_aleph (ordinal_natural (vnat_mem_omega 1)))
    ((aleph_ordinal (ordinal_natural (vnat_mem_omega 2))).mem ha)
    ((second_successor (V := V)).symm ▸ ha)
  rwa [second_successor] at h

/-!
## Exercise 5.24

**Statement.** If $2^{\aleph_0}>\aleph_\omega$, prove
$\aleph_\omega^{\aleph_0}=2^{\aleph_0}$.

<details class="proof" markdown="1">
<summary>Solution</summary>

The base is infinite and at most the binary power of the exponent.
The general binary sandwich therefore gives the equality directly.
The same argument would work under a weak inequality.

</details>
-/

/-- **Source:** Jech, Chapter 5, Exercise 5.24, p.61.
**Statement:** If countable continuum exceeds the omega-indexed aleph, that aleph's countable power is countable continuum.
**Proof:** Apply the binary-power sandwich with the stated continuum upper bound on the base.
**Formalization:** Keeps the source's strict antecedent, although the underlying theorem allows equality. -/
theorem exercise_5_24 (hAC : AxiomOfChoice V)
    (h : aleph (omega : V) ∈ˢ continuum hAC omega) :
    cardinalPow hAC (aleph (omega : V)) omega = continuum hAC omega :=
  cardinalPow_eq_continuum_of_base_le_continuum hAC omega_isCardinal
    (omega_subset_aleph ordinal_omega) (Subset.refl omega)
    ((continuum_isCardinal hAC omega).ordinal.subset_of_mem h)

private theorem countable_power_alephOmega_above_alephTwo (hAC : AxiomOfChoice V) :
    aleph (vnat 2) ⊆ˢ cardinalPow hAC (aleph (omega : V)) omega :=
  Subset.trans (aleph_mono (ordinal_natural (vnat_mem_omega 2)) ordinal_omega
    (ordinal_omega.subset_of_mem (vnat_mem_omega 2)))
    (cardinal_base_le_power hAC (aleph_cardinal ordinal_omega) omega_ne_zero)

private theorem alephOmega_power_alephOne_of_continuum (hAC : AxiomOfChoice V)
    (hC : continuum hAC (aleph (vnat 1)) = aleph (vnat 2)) :
    cardinalPow hAC (aleph (omega : V)) (aleph (vnat 1)) =
      cardinalPow hAC (aleph (omega : V)) omega := by
  rw [exercise_5_18 hAC, hC,
    (infinite_cardinalAdd_cardinalMul hAC
      (cardinalArithmetic_isCardinal hAC (aleph (omega : V)) omega).2.2
      (aleph_cardinal (ordinal_natural (vnat_mem_omega 2)))
      (infinite_power hAC (aleph_cardinal ordinal_omega) (omega_subset_aleph ordinal_omega) omega_ne_zero)
      (omega_subset_aleph (ordinal_natural (vnat_mem_omega 2)))).2,
    ordinalMax_eq_left (countable_power_alephOmega_above_alephTwo hAC)]

/-!
## Exercise 5.25

**Statement.** If $2^{\aleph_1}=\aleph_2$ and
$\aleph_\omega^{\aleph_0}>\aleph_{\omega_1}$, prove
$\aleph_{\omega_1}^{\aleph_1}=\aleph_\omega^{\aleph_0}$.

<details class="proof" markdown="1">
<summary>Solution</summary>

Exercise 5.18 and the continuum assumption show that
$\aleph_\omega^{\aleph_1}=\aleph_\omega^{\aleph_0}$:
the latter cardinal already dominates $\aleph_2$. The larger
base $\aleph_{\omega_1}$ lies between $\aleph_\omega$
and this power. Increasing the base anywhere in that interval
does not change its $\aleph_1$-power, by Theorem 5.20(ii).

</details>
-/

/-- **Source:** Jech, Chapter 5, Exercise 5.25, p.61.
**Statement:** Under the given continuum and large countable-power assumptions, the omega-one-indexed aleph's aleph-one power is the countable power of the omega-indexed aleph.
**Proof:** Collapse the product in Exercise 5.18 and apply reached-base absorption to the intermediate base.
**Formalization:** The omega-one index is the actual aleph-one ordinal, not a natural-number index. -/
theorem exercise_5_25 (hAC : AxiomOfChoice V)
    (hC : continuum hAC (aleph (vnat 1)) = aleph (vnat 2))
    (hB : aleph (aleph (vnat 1)) ∈ˢ cardinalPow hAC (aleph (omega : V)) omega) :
    cardinalPow hAC (aleph (aleph (vnat 1))) (aleph (vnat 1)) =
      cardinalPow hAC (aleph (omega : V)) omega := by
  have h1 := ordinal_natural (V := V) (vnat_mem_omega 1)
  have hpower := alephOmega_power_alephOne_of_continuum hAC hC
  have hreach := (cardinalArithmetic_isCardinal hAC (aleph (omega : V)) omega).2.2.ordinal.subset_of_mem hB
  rw [← hpower] at hreach
  exact (cardinalPow_eq_of_reached_base hAC (aleph_cardinal h1) (omega_subset_aleph h1)
    (aleph_mono ordinal_omega (aleph_ordinal h1) (omega_subset_aleph h1)) hreach).trans hpower

/-- **Source:** Jech, Chapter 5, cofinality calculation used in Exercises 5.26–5.27, p.61.
**Statement:** The aleph at index omega one has cofinality omega one.
**Proof:** Preserve cofinality through the normal aleph map and use regularity of the first successor cardinal.
**Formalization:** Uses the proved AC consequence that successor cardinals are regular. -/
theorem cofinality_aleph_omegaOne (hAC : AxiomOfChoice V) :
    cofinality (aleph (aleph (vnat 1) : V)) = aleph (vnat 1) := by
  have h1 := ordinal_natural (V := V) (vnat_mem_omega 1)
  rw [cofinality_aleph_limit (aleph_isLimit h1) (aleph_ne_zero h1)]
  exact (aleph_succ_regular hAC ordinal_empty).2.2

/-!
## Exercise 5.26

**Statement.** If $2^{\aleph_0}\geq\aleph_{\omega_1}$,
prove $\gimel(\aleph_\omega)=2^{\aleph_0}$ and
$\gimel(\aleph_{\omega_1})=2^{\aleph_1}$.

<details class="proof" markdown="1">
<summary>Solution</summary>

The two bases have cofinalities $\omega$ and $\omega_1$,
respectively. The assumed bound places the first base below
$2^\omega$, and places the second below $2^{\omega_1}$
by monotonicity of continuum. Apply the binary sandwich to each
cofinality exponent.

</details>
-/

/-- **Source:** Jech, Chapter 5, Exercise 5.26, p.61.
**Statement:** A countable continuum at least the omega-one-indexed aleph determines both displayed gimel values.
**Proof:** Compute the two cofinalities, compare their bases with the appropriate binary powers, and apply the sandwich theorem.
**Formalization:** Gives both requested conclusions as a conjunction with the same source premise. -/
theorem exercise_5_26 (hAC : AxiomOfChoice V)
    (h : aleph (aleph (vnat 1)) ⊆ˢ continuum hAC (omega : V)) :
    gimel hAC (aleph (omega : V)) = continuum hAC omega ∧
      gimel hAC (aleph (aleph (vnat 1))) = continuum hAC (aleph (vnat 1)) := by
  have h1 := ordinal_natural (V := V) (vnat_mem_omega 1)
  constructor
  · unfold gimel
    rw [cofinality_aleph_omega]
    exact cardinalPow_eq_continuum_of_base_le_continuum hAC omega_isCardinal
      (omega_subset_aleph ordinal_omega) (Subset.refl omega)
      (Subset.trans (aleph_mono ordinal_omega (aleph_ordinal h1) (omega_subset_aleph h1)) h)
  · unfold gimel
    rw [cofinality_aleph_omegaOne hAC]
    exact cardinalPow_eq_continuum_of_base_le_continuum hAC (aleph_cardinal h1)
      (omega_subset_aleph (aleph_ordinal h1)) (omega_subset_aleph h1)
      (Subset.trans h (continuum_mono hAC (omega_subset_aleph h1)))

/-!
## Exercise 5.27

**Statement.** If $2^{\aleph_1}=\aleph_2$, prove
$\aleph_\omega^{\aleph_0}\ne\aleph_{\omega_1}$.

<details class="proof" markdown="1">
<summary>Solution</summary>

The preceding product calculation gives
$\aleph_\omega^{\aleph_1}=\aleph_\omega^{\aleph_0}$.
If this common value were $K=\aleph_{\omega_1}$, currying
would imply $K^{\aleph_1}=K$, since
$\aleph_0\cdot\aleph_1=\aleph_1$. But
$\operatorname{cf}K=\aleph_1$, and König's strict
cofinality-power inequality says $K^{\aleph_1}>K$.

</details>
-/

/-- **Source:** Jech, Chapter 5, Exercise 5.27, p.61.
**Statement:** If continuum at aleph one is aleph two, the countable power of the omega-indexed aleph cannot be the omega-one-indexed aleph.
**Proof:** The supposed equality and currying would make the latter cardinal equal to its own cofinality power, contradicting the cofinal diagonal theorem.
**Formalization:** Uses actual cardinal multiplication of the two exponents and the independently proved cofinality computation. -/
theorem exercise_5_27 (hAC : AxiomOfChoice V)
    (hC : continuum hAC (aleph (vnat 1)) = aleph (vnat 2)) :
    cardinalPow hAC (aleph (omega : V)) omega ≠ aleph (aleph (vnat 1)) := by
  intro he
  have h1 := ordinal_natural (V := V) (vnat_mem_omega 1)
  have hpower := alephOmega_power_alephOne_of_continuum hAC hC
  have hmul := (infinite_cardinalAdd_cardinalMul hAC omega_isCardinal (aleph_cardinal h1)
    (Subset.refl omega) (omega_subset_aleph h1)).2
  rw [ordinalMax_eq_right (omega_subset_aleph h1)] at hmul
  have hcurr := cardinalPow_power hAC (aleph (omega : V)) omega (aleph (vnat 1))
  rw [he, hmul, hpower, he] at hcurr
  have hstrict := cardinal_lt_gimel hAC (aleph_cardinal (aleph_ordinal h1))
    (omega_subset_aleph (aleph_ordinal h1))
  unfold gimel at hstrict
  rw [cofinality_aleph_omegaOne hAC, hcurr] at hstrict
  exact (aleph_ordinal (aleph_ordinal h1)).not_mem_self hstrict

end Jech.Chapter05
