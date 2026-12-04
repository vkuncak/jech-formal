import Jech.Chapter02.Arithmetic

/-!
# Leading terms of Cantor normal form

The leading power locates the interval of an ordinal. Division by
that power gives its positive finite coefficient and a smaller
remainder. These facts apply to both graph and list formulations
of the expansion.
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

/-!
### Finding the leading power

For every positive ordinal $\alpha$, there is an exponent $\beta$
with

$$\omega^\beta\leq\alpha<\omega^{\beta+1}.$$

This is the greatest exponent whose power does not exceed $\alpha$.
Its existence is a real step: an arbitrary increasing function can jump
at a limit, so merely taking a supremum of possible exponents would not
settle the issue. Continuity of omega exponentiation supplies what is
needed.

<details class="proof" markdown="1">
<summary>Proof that a leading exponent exists</summary>

Choose the least ordinal $\gamma$ with $\alpha<\omega^\gamma$.
There is such an ordinal: normality gives
$\alpha+1\leq\omega^{\alpha+1}$. It is not zero, since
$\omega^0=1\leq\alpha$.

For every $\xi<\gamma$, minimality gives
$\omega^\xi\leq\alpha$. The ordinal $\gamma$ cannot be a limit:
at a limit its power is the union of the earlier powers, so
$\alpha<\omega^\gamma$ would already put $\alpha$ below one of
those earlier powers. Therefore $\gamma=\beta+1$, giving the two
required bounds. Since every normal function is extensive,
$\beta\leq\omega^\beta\leq\alpha$ as well.

</details>
-/

/-- **Source:** Jech, Chapter 2, leading-exponent step in Theorem 2.26,
p. 24. **Statement:** Every positive ordinal lies between an omega power
and the next omega power, and the lower exponent is at most the ordinal.
**Proof:** The least exponent with a strictly larger power is nonzero and
cannot be a limit by continuity. **Formalization:** The least ordinal is
selected from a class predicate; no set of all exponents is introduced. -/
theorem cantor_leading_exponent {a : V} (ha : IsOrdinal a) (hne : a ≠ empty) :
    ∃ b, IsOrdinal b ∧ ordinalPower omega b ⊆ˢ a ∧
      a ∈ˢ ordinalPower omega (vsucc b) ∧ b ⊆ˢ a := by
  have hex : ∃ c : V, IsOrdinal c ∧ a ∈ˢ ordinalPower omega c :=
    ⟨vsucc a, ha.succ, omegaPower_extensive ha.succ a (self_mem_vsucc a)⟩
  obtain ⟨c, hc, hmin⟩ := ordinal_class_least
    (fun c => IsOrdinal c ∧ a ∈ˢ ordinalPower omega c) (fun _ hc => hc.1) hex
  have hbelow : ∀ b, b ∈ˢ c → ordinalPower omega b ⊆ˢ a := by
    intro b hbc
    have hb := hc.1.mem hbc
    rcases (ordinal_power ordinal_omega hb).trichotomy ha with hlt | he | hgt
    · exact ha.subset_of_mem hlt
    · exact he ▸ Subset.refl a
    · rcases hmin b ⟨hb, hgt⟩ with he | hcb
      · subst b
        exact (hc.1.not_mem_self hbc).elim
      · exact (hc.1.mem_asymm hbc hcb).elim
  have hcne : c ≠ empty := by
    intro he
    have hval := hc.2
    rw [he, ordinalPower_zero] at hval
    rcases mem_vsucc.mp hval with hbad | hae
    · exact not_mem_empty a hbad
    · exact hne hae
  have hclim : ¬ IsLimitOrdinal c := by
    intro hlim
    have hval := hc.2
    rw [omegaPower_normal.continuous c hlim hcne] at hval
    obtain ⟨z, hz, haz⟩ := mem_sUnion.mp hval
    obtain ⟨b, hbc, rfl⟩ := mem_image.mp hz
    exact ha.not_mem_self (hbelow b hbc a haz)
  rcases hc.1.eq_union_or_succ_union with he | he
  · exact (hclim (hc.1.limit_iff_union_eq.mpr he.symm)).elim
  · have hb : IsOrdinal (sUnion c) := ordinal_union (fun _ hx => hc.1.mem hx)
    have hbc : sUnion c ∈ˢ c :=
      Eq.mpr (congrArg (fun z : V => sUnion c ∈ˢ z) he) (self_mem_vsucc (sUnion c))
    have hbase := hbelow (sUnion c) hbc
    refine ⟨sUnion c, hb, hbase, ?_, ?_⟩
    · exact he ▸ hc.2
    · exact fun z hz => hbase z (omegaPower_extensive hb z hz)

/-!
### Why the leading coefficient is finite and positive

Divide $\alpha$ on the left by the leading power:

$$\alpha=\omega^\beta\cdot k+\rho,
\qquad\rho<\omega^\beta.$$

The quotient-and-remainder theorem gives this decomposition uniquely.
The bounds defining the leading power force $0<k<\omega$.

<details class="proof" markdown="1">
<summary>Proof of the coefficient bounds and smaller remainder</summary>

If $k=0$, then $\alpha=\rho<\omega^\beta$, contradicting the
lower leading-power bound. If $k\geq\omega$, monotonicity of
multiplication gives

$$\omega^{\beta+1}=\omega^\beta\cdot\omega
\leq\omega^\beta\cdot k\leq\alpha,$$

contradicting the upper leading-power bound. Hence $k$ is a positive
finite ordinal. Finally, $\rho<\omega^\beta\leq\alpha$ ensures
$\rho<\alpha$, so transfinite induction can be applied to the remainder.

</details>
-/

/-- **Source:** Jech, Chapter 2, division step in the proof of Theorem 2.26,
p. 24. **Statement:** A positive ordinal has a leading omega-power term
with a positive finite coefficient and a remainder below both that power
and the original ordinal. **Proof:** Divide by the leading power, then
exclude zero and infinite quotients using its two bounds.
**Formalization:** Exponent, coefficient, and remainder are internal sets. -/
theorem cantor_leading_term {a : V} (ha : IsOrdinal a) (hne : a ≠ empty) :
    ∃ b k r, IsOrdinal b ∧ b ⊆ˢ a ∧ k ∈ˢ omega ∧ k ≠ empty ∧
      r ∈ˢ ordinalPower omega b ∧ r ∈ˢ a ∧
      a = ordinalAdd (ordinalMul (ordinalPower omega b) k) r := by
  obtain ⟨b, hb, hbase, htop, hba⟩ := cantor_leading_exponent ha hne
  have hB := ordinal_power ordinal_omega hb
  have hBpos := ordinalPower_ne_zero ordinal_omega omega_ne_zero hb
  obtain ⟨k, r, hk, hr, he, _⟩ := ordinal_division hB hBpos ha
  have hrO := hB.mem hr
  have hkpos : k ≠ empty := by
    intro hkzero
    have he' := he
    rw [hkzero, ordinalMul_zero, ordinalAdd_zero_left hrO] at he'
    have hra := hbase r hr
    rw [he'] at hra
    exact hrO.not_mem_self hra
  have hnot : ¬ (omega : V) ⊆ˢ k := by
    intro hle
    have hmul := ordinalMul_mono_right hB ordinal_omega hk hle
    have hpart : ordinalMul (ordinalPower omega b) k ⊆ˢ a := by
      rw [he]
      exact ordinalAdd_left_subset (ordinal_mul hB hk) hrO
    rw [← omegaPower_mul_omega hb] at htop
    exact ha.not_mem_self (hpart a (hmul a htop))
  have hkfin : k ∈ˢ omega := by
    rcases hk.trichotomy ordinal_omega with hlt | heq | hgt
    · exact hlt
    · exact (hnot (heq.symm ▸ Subset.refl (omega : V))).elim
    · exact (hnot (hk.subset_of_mem hgt)).elim
  exact ⟨b, k, r, hb, hba, hkfin, hkpos, hr, hbase r hr, he⟩

/-- **Source:** Jech, Chapter 2, finite coefficient bound in Theorem 2.26,
p. 24. **Statement:** A finite multiple of an omega power followed by a
smaller remainder is below the next omega power.
**Proof:** Bound it by the next finite multiple, which is still below
multiplication by omega. **Formalization:** Uses the strict arithmetic
comparison laws and the exact successor-power equation. -/
theorem cantor_term_remainder_lt {b k r : V} (hb : IsOrdinal b)
    (hk : k ∈ˢ omega) (hr : r ∈ˢ ordinalPower omega b) :
    ordinalAdd (ordinalMul (ordinalPower omega b) k) r ∈ˢ
      ordinalPower omega (vsucc b) := by
  have hB := ordinal_power ordinal_omega hb
  have hkO := ordinal_natural hk
  have hstep := ordinalAdd_strictMono (ordinal_mul hB hkO) hB hr
  rw [← ordinalMul_succ _ hkO] at hstep
  have hnext := ordinalMul_strictMono hB
    (ordinalPower_ne_zero ordinal_omega omega_ne_zero hb) ordinal_omega
    (vsucc_mem_omega hk)
  have htotal := (ordinal_mul hB ordinal_omega).transitive _ _ hnext hstep
  rw [omegaPower_mul_omega hb] at htotal
  exact htotal

end Jech.Chapter02
