import Jech.Chapter05.SingularCardinalHypothesis

/-!
# Exercises comparing gimel values

Gimel is not asserted to increase with its argument. The exponent
is the cofinality of that argument, and cofinality itself can drop
at a limit. The final two exercises identify situations in which
ordinary monotonicity of cardinal exponentiation still controls
the relevant gimel values.

## Exercise 5.28

**Statement.** Let $\kappa$ be a singular cardinal. If
$\lambda<\kappa<\gimel(\lambda)$ and
$\operatorname{cf}\kappa\leq\operatorname{cf}\lambda$,
prove $\gimel(\kappa)\leq\gimel(\lambda)$.
As throughout these cardinal-arithmetic exercises, the cardinals
under discussion are infinite.

<details class="proof" markdown="1">
<summary>Solution</summary>

Increase both the base and the exponent:

$$\kappa^{\operatorname{cf}\kappa}
 \leq\kappa^{\operatorname{cf}\lambda}
 \leq\bigl(\lambda^{\operatorname{cf}\lambda}\bigr)
          ^{\operatorname{cf}\lambda}
 =\lambda^{\operatorname{cf}\lambda}.$$

The last equality uses the infinite-square identity for
$\operatorname{cf}\lambda$. The proof actually needs only
the stated cofinality comparison and the upper bound on the base;
we retain the other hypotheses to match the exercise.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, Exercise 5.28, p.61.
**Statement:** Under the displayed base and cofinality comparisons, gimel of the singular cardinal is at most gimel of the smaller infinite cardinal.
**Proof:** Enlarge the exponent, enlarge the base to the smaller cardinal's gimel value, and absorb the repeated cofinality exponent.
**Formalization:** Keeps the source hypotheses explicit and obtains infinite cardinality of both cofinalities from the proved cofinality theory. -/
theorem exercise_5_28 (hAC : AxiomOfChoice V) {k l : V}
    (hk : IsSingularCardinal k) (hl : IsCardinal l) (hωl : (omega : V) ⊆ˢ l)
    (_hlk : l ∈ˢ k) (hkg : k ∈ˢ gimel hAC l) (hcf : cofinality k ⊆ˢ cofinality l) :
    gimel hAC k ⊆ˢ gimel hAC l := by
  have hcK := infiniteCardinal_cofinality_data hk.1 hk.2.1
  have hcL := infiniteCardinal_cofinality_data hl hωl
  have h := Subset.trans (cardinalPow_mono_exponent hAC k
    (ne_empty_of_mem (hcK.2.1 _ empty_mem_omega)) (cardinalLE_of_subset hcf))
    (cardinalPow_mono_base hAC (cofinality l)
      (cardinalLE_of_subset ((gimel_isCardinal hAC l).ordinal.subset_of_mem hkg)))
  change cardinalPow hAC k (cofinality k) ⊆ˢ
    cardinalPow hAC (cardinalPow hAC l (cofinality l)) (cofinality l) at h
  rwa [cardinalPow_repeat_exponent hAC l hcL.1 hcL.2.1] at h

/-!
## Exercise 5.29

**Statement.** Suppose $\kappa$ is singular and
$2^{\operatorname{cf}\kappa}<\kappa\leq
\lambda^{\operatorname{cf}\kappa}$ for some cardinal
$\lambda<\kappa$. Let $\lambda_0$ be the least cardinal
whose $\operatorname{cf}\kappa$-power is at least $\kappa$.
Prove $\gimel(\kappa)=\gimel(\lambda_0)$.

The least base is part of the mathematical conclusion. It exists
because the hypothesis provides a candidate, and a nonempty class
of ordinals has a least member. In particular, the least base is
no larger than the supplied candidate and is still below
$\kappa$.

<details class="proof" markdown="1">
<summary>Solution</summary>

Put $\delta=\operatorname{cf}\kappa$. A base at most
$\delta$ has $\delta$-power at most $2^\delta<\kappa$,
so $\delta<\lambda_0$. Since
$\lambda_0<\kappa\leq\lambda_0^\delta$, reached-base
absorption gives $\kappa^\delta=\lambda_0^\delta$.

Every smaller base $\mu<\lambda_0$ has
$\mu^\delta<\lambda_0$. Otherwise the same absorption
would give $\lambda_0^\delta=\mu^\delta$, contradicting
minimality. If $\delta<\operatorname{cf}\lambda_0$, the
bounded-range case of Theorem 5.20 would then force
$\lambda_0^\delta=\lambda_0<\kappa$, another contradiction.
Consequently $\operatorname{cf}\lambda_0\leq\delta$.
The remaining case of Theorem 5.20 gives
$\lambda_0^\delta=\gimel(\lambda_0)$, as required.

</details>
-/

/-- **Source:** Jech, Chapter 5, Exercise 5.29, p.61, least-base calculation.
**Statement:** For a supplied least cardinal base reaching the singular cardinal at its cofinality exponent, the two gimel values agree.
**Proof:** Prove the least base exceeds the exponent, show all smaller-base powers stay below it, and use the appropriate cofinality case of Theorem 5.20.
**Formalization:** Leastness is an explicit mathematical premise here; the following theorem constructs a base satisfying it from the exercise hypotheses. -/
theorem gimel_eq_of_least_reaching_base (hAC : AxiomOfChoice V) {k l : V}
    (hk : IsSingularCardinal k) (hbinary : continuum hAC (cofinality k) ∈ˢ k)
    (hl : IsCardinal l) (hlk : l ∈ˢ k)
    (hreach : k ⊆ˢ cardinalPow hAC l (cofinality k))
    (hmin : ∀ m, IsCardinal m → m ∈ˢ l → ¬ k ⊆ˢ cardinalPow hAC m (cofinality k)) :
    gimel hAC k = gimel hAC l := by
  have hc := infiniteCardinal_cofinality_data hk.1 hk.2.1
  have hnot : ¬ l ⊆ˢ cofinality k := by
    intro hlcf
    have hbound := cardinalPow_mono_base hAC (cofinality k) (cardinalLE_of_subset hlcf)
    rw [cardinalPow_eq_binary hAC hc.1 hc.2.1
      (Subset.trans (ordinal_omega.subset_of_mem (vnat_mem_omega 2)) hc.2.1)
      (Subset.refl (cofinality k))] at hbound
    exact (continuum_isCardinal hAC (cofinality k)).ordinal.not_mem_self
      (hbound _ (hreach _ hbinary))
  have hcfl : cofinality k ∈ˢ l := by
    rcases hc.1.ordinal.trichotomy hl.ordinal with h | he | h
    · exact h
    · exact False.elim (hnot (he ▸ Subset.refl (cofinality k)))
    · exact False.elim (hnot (hc.1.ordinal.subset_of_mem h))
  have hωl := Subset.trans hc.2.1 (hl.ordinal.subset_of_mem hcfl)
  have hclosed : ∀ m, IsCardinal m → m ∈ˢ l → cardinalPow hAC m (cofinality k) ∈ˢ l := by
    intro m hm hml
    have hp := (cardinalArithmetic_isCardinal hAC m (cofinality k)).2.2.ordinal
    have hbad : l ⊆ˢ cardinalPow hAC m (cofinality k) → False := by
      intro hreachL
      have he := cardinalPow_eq_of_reached_base hAC hc.1 hc.2.1 (hl.ordinal.subset_of_mem hml) hreachL
      exact hmin m hm hml (he ▸ hreach)
    rcases hp.trichotomy hl.ordinal with h | he | h
    · exact h
    · exact False.elim (hbad (he.symm ▸ Subset.refl l))
    · exact False.elim (hbad (hp.subset_of_mem h))
  have hcL := infiniteCardinal_cofinality_data hl hωl
  have hcf : cofinality l ⊆ˢ cofinality k := by
    rcases hc.1.ordinal.trichotomy hcL.1.ordinal with h | he | h
    · have hself := cardinalPow_eq_self_of_closed_bases hAC hl hωl
        (ne_empty_of_mem (hc.2.1 _ empty_mem_omega)) h hclosed
      have hkl : k ⊆ˢ l := hself ▸ hreach
      exact False.elim (hl.ordinal.not_mem_self (hkl _ hlk))
    · exact he ▸ Subset.refl (cofinality k)
    · exact hc.1.ordinal.subset_of_mem h
  exact (cardinalPow_eq_of_reached_base hAC hc.1 hc.2.1
    (hk.1.ordinal.subset_of_mem hlk) hreach).trans
    (cardinalPow_eq_gimel_of_closed_bases hAC hl hc.1 hωl hc.2.1 hcfl hcf hclosed)

/-- **Source:** Jech, Chapter 5, Exercise 5.29, p.61.
**Statement:** Under the exercise's strict binary bound and smaller reaching-base hypothesis, there is a least such cardinal base below k, and its gimel equals gimel of k.
**Proof:** Take the least ordinal in the nonempty class of reaching cardinal bases, compare it with the supplied witness, and apply the least-base calculation.
**Formalization:** Constructs the least base and records its global leastness, its bound by the supplied base, and the requested equality without assuming a set of all cardinals. -/
theorem exercise_5_29 (hAC : AxiomOfChoice V) {k l : V}
    (hk : IsSingularCardinal k) (hbinary : continuum hAC (cofinality k) ∈ˢ k)
    (hl : IsCardinal l) (hlk : l ∈ˢ k)
    (hreach : k ⊆ˢ cardinalPow hAC l (cofinality k)) :
    ∃ m, IsCardinal m ∧ m ∈ˢ k ∧ m ⊆ˢ l ∧
      k ⊆ˢ cardinalPow hAC m (cofinality k) ∧
      (∀ n, IsCardinal n → k ⊆ˢ cardinalPow hAC n (cofinality k) → m ⊆ˢ n) ∧
      gimel hAC k = gimel hAC m := by
  obtain ⟨m, ⟨hm, hmreach⟩, hleast⟩ := ordinal_class_least
    (fun m => IsCardinal m ∧ k ⊆ˢ cardinalPow hAC m (cofinality k))
    (fun _ h => h.1.ordinal) ⟨l, hl, hreach⟩
  have hle : ∀ n, IsCardinal n → k ⊆ˢ cardinalPow hAC n (cofinality k) → m ⊆ˢ n := by
    intro n hn hreachN
    rcases hleast n ⟨hn, hreachN⟩ with he | h
    · exact he ▸ Subset.refl m
    · exact hn.ordinal.subset_of_mem h
  have hml := hle l hl hreach
  have hmk : m ∈ˢ k := by
    rcases (hm.ordinal.subset_iff hl.ordinal).mp hml with he | h
    · exact he.symm ▸ hlk
    · exact hk.1.ordinal.transitive _ _ hlk h
  refine ⟨m, hm, hmk, hml, hmreach, hle, ?_⟩
  apply gimel_eq_of_least_reaching_base hAC hk hbinary hm hmk hmreach
  intro n hn hnm hreachN
  exact hn.ordinal.not_mem_self (hle n hn hreachN _ hnm)

end Jech.Chapter05
