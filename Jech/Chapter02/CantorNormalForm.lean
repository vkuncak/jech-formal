import Jech.Chapter02.Arithmetic

/-!
# Cantor normal form

## A finite expansion in decreasing powers of omega

Finite base expansions represent numbers by collecting terms of different
sizes. Cantor normal form gives a related representation for every
nonzero ordinal, using powers of $\omega$:

$$\alpha=\omega^{\beta_1}\cdot k_1+\cdots+
\omega^{\beta_n}\cdot k_n.$$

**Theorem 2.26.** The expansion exists and is unique when $n\geq1$,
the exponents are ordinals with
$\alpha\geq\beta_1>\cdots>\beta_n$, and each coefficient $k_i$
is a nonzero finite ordinal.

The order of the terms matters: ordinal addition is not commutative.
The largest exponent comes first, so smaller terms describe the part
remaining after the leading blocks. Coefficients record finitely many
copies of the same block. An infinite coefficient would belong to the
next power of omega and would therefore change the leading exponent.

The proof below uses finite lists to organize induction on an expansion.
Its entries are pairs of actual sets: an ordinal exponent and a positive
finite-ordinal coefficient. The following representation module turns
these lists into actual internal sequences with a common finite ordinal
domain and proves the correspondence. Thus finite lists are proof
machinery, while the textbook sequences remain set-coded functions.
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

/-!
## Finite expansions and their value

We allow the empty expansion as a convenient representation of zero.
A nonempty expansion is **normalized** when every exponent is an ordinal,
every coefficient is a positive member of $\omega$, and every exponent
in its tail is strictly below its leading exponent. Repeating this
condition in the tail makes all exponents strictly decreasing.

The value is the sum of the displayed terms in their written order.
The recursive definition below groups the sum from the right; associativity
of ordinal addition makes this equal to the usual unparenthesized finite
sum. Allowing an empty tail therefore gives an ordinary one-term
expansion, since adding zero changes nothing.
-/

/-- **Source:** Jech, Chapter 2, finite normalized expansion in Theorem 2.26,
p. 24. **Definition:** A normalized list has ordinal exponents, positive
finite-ordinal coefficients, and strictly decreasing exponents.
**Rationale:** The tail condition rules out repeated or increasing powers.
**Formalization:** List entries are pairs of internal sets; the separate
finite-sequence bridge recovers the book's internal representation. -/
def IsCantorTerms : List (V × V) → Prop
  | [] => True
  | (b, k) :: ts => IsOrdinal b ∧ k ∈ˢ omega ∧ k ≠ empty ∧
      IsCantorTerms ts ∧ ∀ t, t ∈ ts → t.1 ∈ˢ b

/-- **Source:** Jech, Chapter 2, finite sum in Theorem 2.26, p. 24.
**Definition:** The value of an expansion is the ordered finite sum of
its omega-power terms, with zero for the empty expansion.
**Rationale:** The written order matters for ordinal addition.
**Formalization:** This structurally recursive fold uses the already proved
ordinal arithmetic operations. -/
noncomputable def cantorValue : List (V × V) → V
  | [] => empty
  | (b, k) :: ts => ordinalAdd (ordinalMul (ordinalPower omega b) k) (cantorValue ts)

/-- **Source:** Jech, Chapter 2, finite ordinal sum in Theorem 2.26, p. 24.
**Statement:** Every normalized expansion has an ordinal value.
**Proof:** Induct on the finite list using closure under powers,
multiplication, and addition. **Formalization:** Includes the empty expansion. -/
theorem cantorValue_ordinal {ts : List (V × V)} (ht : IsCantorTerms ts) :
    IsOrdinal (cantorValue ts) := by
  induction ts with
  | nil => exact ordinal_empty
  | cons t ts ih =>
    obtain ⟨b, k⟩ := t
    exact ordinal_add (ordinal_mul (ordinal_power ordinal_omega ht.1)
      (ordinal_natural ht.2.1)) (ih ht.2.2.2.1)

/-- **Source:** Jech, Chapter 2, leading term in Theorem 2.26, p. 24.
**Statement:** A nonempty normalized expansion has value at least its
leading omega power. **Proof:** Its positive coefficient is at least one,
and adding the tail cannot reduce the leading product.
**Formalization:** Non-strict ordinal comparison is inclusion. -/
theorem cantorValue_leading_power {b k : V} {ts : List (V × V)}
    (ht : IsCantorTerms ((b, k) :: ts)) :
    ordinalPower omega b ⊆ˢ cantorValue ((b, k) :: ts) := by
  have hk := ordinal_natural ht.2.1
  have hB := ordinal_power ordinal_omega ht.1
  have hone : vsucc empty ⊆ˢ k := hk.succ_subset_iff.mpr (hk.zero_mem_iff.mpr ht.2.2.1)
  have hmul := ordinalMul_mono_right hB ordinal_empty.succ hk hone
  rw [ordinalMul_one hB] at hmul
  have hpart := ordinalAdd_left_subset (ordinal_mul hB hk)
    (cantorValue_ordinal ht.2.2.2.1)
  exact fun z hz => hpart z (hmul z hz)

/-- **Source:** Jech, Chapter 2, positive finite expansion in Theorem 2.26,
p. 24. **Statement:** A nonempty normalized expansion has nonzero value.
**Proof:** Its leading omega power is nonzero and is included in the value.
**Formalization:** This distinguishes the empty representation of zero. -/
theorem cantorValue_cons_ne_zero {b k : V} {ts : List (V × V)}
    (ht : IsCantorTerms ((b, k) :: ts)) : cantorValue ((b, k) :: ts) ≠ empty := by
  have hB := ordinal_power ordinal_omega ht.1
  have hBpos := ordinalPower_ne_zero ordinal_omega omega_ne_zero ht.1
  exact ne_empty_of_mem (cantorValue_leading_power ht empty (hB.zero_mem_iff.mpr hBpos))

/-- **Source:** Jech, Chapter 2, zero convention for finite expansions in
Theorem 2.26, p. 24. **Statement:** A normalized expansion has value zero
exactly when it is empty. **Proof:** A nonempty expansion has positive
leading power. **Formalization:** Supports induction without adding a
zero coefficient to the normal form. -/
theorem cantorValue_eq_zero_iff {ts : List (V × V)} (ht : IsCantorTerms ts) :
    cantorValue ts = empty ↔ ts = [] := by
  cases ts with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons t ts =>
    obtain ⟨b, k⟩ := t
    exact ⟨fun he => (cantorValue_cons_ne_zero ht he).elim, fun he => nomatch he⟩

/-!
## Bounds on an arbitrary normalized expansion

To prove uniqueness, we must recognize the leading exponent from the
value, not merely from how an expansion was constructed. Every normalized
expansion beginning with exponent $\beta$ satisfies

$$\omega^\beta\leq\text{value}<\omega^{\beta+1}.$$

Its tail is smaller than $\omega^\beta$. This makes the leading
coefficient and the tail value precisely the quotient and remainder
upon division by the leading power.

<details class="proof" markdown="1">
<summary>Proof of the bounds for normalized expansions</summary>

Induct on the finite list. An empty sum is zero and is below every
omega power. For a nonempty list with leading exponent $\gamma$,
the induction hypothesis bounds its tail by $\omega^\gamma$.
Consequently, for its finite leading coefficient $k$,

$$\omega^\gamma\cdot k+\text{tail}
<\omega^\gamma\cdot(k+1)
<\omega^\gamma\cdot\omega=\omega^{\gamma+1}.$$

If all exponents are below an ordinal $\beta$, then
$\gamma+1\leq\beta$, so normality gives a bound by
$\omega^\beta$. This proves the tail assertion and the desired upper
leading-power bound. The lower bound follows because a positive
coefficient includes at least one copy of the leading power.

Every term's power is also at most the value of the whole expansion:
for the leading term use the lower bound; for a later term apply the
induction hypothesis to the tail and use that a sum is at least its
right summand. Therefore, if the whole value is below $\omega^\beta$,
every exponent in the list is below $\beta$.

</details>
-/

/-- **Source:** Jech, Chapter 2, coefficient and exponent conditions in
Theorem 2.26, p. 24. **Statement:** Every term of a normalized expansion
has an ordinal exponent and a positive finite coefficient.
**Proof:** Inspect the leading term or induct into the tail.
**Formalization:** Gives a uniform membership interface for the finite list. -/
theorem cantorTerms_member {ts : List (V × V)} (ht : IsCantorTerms ts)
    {t : V × V} (hm : t ∈ ts) : IsOrdinal t.1 ∧ t.2 ∈ˢ omega ∧ t.2 ≠ empty := by
  induction ts with
  | nil => exact (List.not_mem_nil hm).elim
  | cons p ts ih =>
    obtain ⟨b, k⟩ := p
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨ht.1, ht.2.1, ht.2.2.1⟩
    · exact ih ht.2.2.2.1 hm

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

/-- **Source:** Jech, Chapter 2, bound on the lower-exponent tail in
Theorem 2.26, p. 24. **Statement:** If all exponents of a normalized
expansion are below an ordinal, its value is below that omega power.
**Proof:** Induct on the list, bounding the leading term plus its tail by
the next leading power and comparing exponents.
**Formalization:** Includes the empty sum and all ordinal bounds. -/
theorem cantorValue_lt_power {ts : List (V × V)} (ht : IsCantorTerms ts)
    {a : V} (ha : IsOrdinal a) (hbound : ∀ t, t ∈ ts → t.1 ∈ˢ a) :
    cantorValue ts ∈ˢ ordinalPower omega a := by
  induction ts generalizing a with
  | nil =>
    exact (ordinal_power ordinal_omega ha).zero_mem_iff.mpr
      (ordinalPower_ne_zero ordinal_omega omega_ne_zero ha)
  | cons p ts ih =>
    obtain ⟨b, k⟩ := p
    have htail := ih ht.2.2.2.1 ht.1 ht.2.2.2.2
    have htop := cantor_term_remainder_lt ht.1 ht.2.1 htail
    have hba := hbound (b, k) List.mem_cons_self
    have hpow := omegaPower_normal.monotone ht.1.succ ha
      (ha.succ_subset_iff.mpr hba)
    exact hpow _ htop

/-- **Source:** Jech, Chapter 2, leading-power interval in Theorem 2.26,
p. 24. **Statement:** Every nonempty normalized expansion lies between
its leading omega power and the next omega power.
**Proof:** Combine the leading lower bound with the tail bound and the
finite-coefficient upper bound. **Formalization:** Applies to arbitrary
normalized expansions, not just the one produced by the existence proof. -/
theorem cantorValue_leading_interval {b k : V} {ts : List (V × V)}
    (ht : IsCantorTerms ((b, k) :: ts)) :
    ordinalPower omega b ⊆ˢ cantorValue ((b, k) :: ts) ∧
      cantorValue ((b, k) :: ts) ∈ˢ ordinalPower omega (vsucc b) :=
  ⟨cantorValue_leading_power ht,
    cantor_term_remainder_lt ht.1 ht.2.1
      (cantorValue_lt_power ht.2.2.2.1 ht.1 ht.2.2.2.2)⟩

/-- **Source:** Jech, Chapter 2, exponent bounds in Theorem 2.26, p. 24.
**Statement:** Every term's omega power is included in the value of its
normalized expansion. **Proof:** For the leading term use its positive
coefficient; for a tail term use induction and the right-summand bound.
**Formalization:** This concerns a term's power, before its coefficient. -/
theorem cantorValue_term_power_le {ts : List (V × V)} (ht : IsCantorTerms ts)
    {t : V × V} (hm : t ∈ ts) : ordinalPower omega t.1 ⊆ˢ cantorValue ts := by
  induction ts with
  | nil => exact (List.not_mem_nil hm).elim
  | cons p ts ih =>
    obtain ⟨b, k⟩ := p
    rcases List.mem_cons.mp hm with rfl | hm
    · exact cantorValue_leading_power ht
    · have htail := ih ht.2.2.2.1 hm
      have hsum := ordinalAdd_right_subset
        (ordinal_mul (ordinal_power ordinal_omega ht.1) (ordinal_natural ht.2.1))
        (cantorValue_ordinal ht.2.2.2.1)
      exact fun z hz => hsum z (htail z hz)

/-- **Source:** Jech, Chapter 2, induction on the remainder in Theorem 2.26,
p. 24. **Statement:** If an expansion's value is below an omega power,
every exponent in that expansion is smaller than its exponent.
**Proof:** A term with an equal or larger exponent would contribute a
power at least as large as the proposed bound.
**Formalization:** Uses ordinal comparison and the term-power lower bound. -/
theorem cantorTerms_exponent_below {ts : List (V × V)} (ht : IsCantorTerms ts)
    {b : V} (hb : IsOrdinal b) (hval : cantorValue ts ∈ˢ ordinalPower omega b)
    {t : V × V} (hm : t ∈ ts) : t.1 ∈ˢ b := by
  have htO := (cantorTerms_member ht hm).1
  have hle := cantorValue_term_power_le ht hm
  have hvo := cantorValue_ordinal ht
  rcases htO.trichotomy hb with hlt | he | hgt
  · exact hlt
  · rw [he] at hle
    exact (hvo.not_mem_self (hle _ hval)).elim
  · have hpow := omegaPower_normal.monotone hb htO (htO.subset_of_mem hgt)
    exact (hvo.not_mem_self (hle _ (hpow _ hval))).elim

/-!
## Existence of the complete finite expansion

The leading-term construction leaves a strictly smaller remainder. Apply
transfinite induction to that remainder and put the leading term in
front of its expansion. Because the remainder is below the leading
power, all exponents in its expansion are strictly smaller than the
new leading exponent.

<details class="proof" markdown="1">
<summary>Proof of existence</summary>

Use transfinite induction on $\alpha$, allowing the empty list when
$\alpha=0$. For positive $\alpha$, obtain
$\alpha=\omega^\beta k+\rho$ with $0<k<\omega$ and
$\rho<\omega^\beta\leq\alpha$. The induction hypothesis gives
a finite normalized expansion of $\rho$.

Every exponent in that expansion is below $\beta$, by the preceding
bound. Prepending $(\beta,k)$ therefore gives a normalized expansion
whose value is $\alpha$. The result is finite because the induction
hypothesis supplies a finite list and this step adds one term.
No assumption that the division process terminates after a chosen
number of steps is needed.

</details>
-/

/-- **Source:** Jech, Chapter 2, existence in Theorem 2.26, p. 24.
**Statement:** Every ordinal has a finite normalized expansion, with the
empty expansion allowed for zero.
**Proof:** Transfinite induction applies to the smaller division remainder
and prefixes its leading term. **Formalization:** Produces an actual finite
list; existence is not conditional on an expansion being given. -/
theorem cantor_expansion_exists : ∀ a : V, IsOrdinal a →
    ∃ ts : List (V × V), IsCantorTerms ts ∧ cantorValue ts = a := by
  classical
  apply ordinal_induction
  intro a ha ih
  by_cases hzero : a = empty
  · exact ⟨[], True.intro, hzero.symm⟩
  · obtain ⟨b, k, r, hb, _, hk, hkpos, hrB, hra, he⟩ := cantor_leading_term ha hzero
    obtain ⟨ts, ht, hval⟩ := ih r hra
    refine ⟨(b, k) :: ts, ⟨hb, hk, hkpos, ht, ?_⟩, ?_⟩
    · intro t hm
      apply cantorTerms_exponent_below ht hb _ hm
      rw [hval]
      exact hrB
    · change ordinalAdd (ordinalMul (ordinalPower omega b) k) (cantorValue ts) = a
      rw [hval]
      exact he.symm

/-!
## Uniqueness of every exponent and coefficient

Two expansions of the same ordinal have the same leading exponent.
Otherwise, the upper leading-power bound of the smaller exponent lies
at or below the lower leading-power bound of the larger exponent, so
their values cannot be equal. Once the leading exponent agrees, ordinal
division gives equality of the two coefficients and of the two tail
values. Repeat this argument on the finite tails.

<details class="proof" markdown="1">
<summary>Proof of uniqueness</summary>

Induct on one normalized list. If it is empty, its value is zero; the
other list must also be empty because every nonempty normalized list has
positive value.

For two nonempty lists, suppose their leading exponents are
$\beta<\gamma$. Then $\beta+1\leq\gamma$, so the first value is
strictly below $\omega^{\beta+1}\leq\omega^\gamma$, whereas the
second value is at least $\omega^\gamma$. This contradicts equality.
The opposite strict comparison is excluded in the same way, so the
leading exponents agree.

Both tail values are strictly smaller than this common leading power.
Thus the two leading coefficients and tail values are two
quotient-and-remainder decompositions by the same divisor. Their
uniqueness identifies both coefficients and both tail values. The
induction hypothesis identifies the tail lists, hence the complete lists.

</details>
-/

/-- **Source:** Jech, Chapter 2, leading-exponent uniqueness in Theorem 2.26,
p. 24. **Statement:** Equal values of nonempty normalized expansions have
equal leading exponents. **Proof:** Distinct leading exponents give
disjoint leading-power intervals.
**Formalization:** Uses the full interval bounds proved for arbitrary lists. -/
theorem cantor_leading_exponent_unique {b k c l : V} {ts us : List (V × V)}
    (ht : IsCantorTerms ((b, k) :: ts)) (hu : IsCantorTerms ((c, l) :: us))
    (he : cantorValue ((b, k) :: ts) = cantorValue ((c, l) :: us)) : b = c := by
  have hbt := cantorValue_leading_interval ht
  have hcu := cantorValue_leading_interval hu
  rcases ht.1.trichotomy hu.1 with hbc | heq | hcb
  · have hpow := omegaPower_normal.monotone ht.1.succ hu.1
      (hu.1.succ_subset_iff.mpr hbc)
    have hself := hcu.1 _ (hpow _ hbt.2)
    rw [he] at hself
    exact ((cantorValue_ordinal hu).not_mem_self hself).elim
  · exact heq
  · have hpow := omegaPower_normal.monotone hu.1.succ ht.1
      (ht.1.succ_subset_iff.mpr hcb)
    have hself := hbt.1 _ (hpow _ hcu.2)
    rw [← he] at hself
    exact ((cantorValue_ordinal ht).not_mem_self hself).elim

/-- **Source:** Jech, Chapter 2, uniqueness in Theorem 2.26, p. 24.
**Statement:** Two normalized finite lists with the same value are equal.
**Proof:** Leading intervals identify exponents; division identifies
coefficients and remainders; list induction identifies tails.
**Formalization:** Equality includes length and every exponent/coefficient,
not merely equality of the resulting ordinal values. -/
theorem cantor_expansion_unique {ts us : List (V × V)}
    (ht : IsCantorTerms ts) (hu : IsCantorTerms us)
    (he : cantorValue ts = cantorValue us) : ts = us := by
  induction ts generalizing us with
  | nil => exact ((cantorValue_eq_zero_iff hu).mp he.symm).symm
  | cons t ts ih =>
    obtain ⟨b, k⟩ := t
    cases us with
    | nil => exact (cantorValue_cons_ne_zero ht he).elim
    | cons u us =>
      obtain ⟨c, l⟩ := u
      have hbc := cantor_leading_exponent_unique ht hu he
      subst c
      have htr := cantorValue_lt_power ht.2.2.2.1 ht.1 ht.2.2.2.2
      have hur := cantorValue_lt_power hu.2.2.2.1 hu.1 hu.2.2.2.2
      obtain ⟨hkl, htails⟩ := ordinal_division_unique
        (ordinal_power ordinal_omega ht.1) (ordinal_natural ht.2.1)
        (ordinal_natural hu.2.1) htr hur he
      subst l
      have htu := ih ht.2.2.2.1 hu.2.2.2.1 htails
      rw [htu]

/-- **Source:** Jech, Chapter 2, Theorem 2.26, p. 24.
**Definition:** A normal-form expansion is a normalized finite list with
the stated ordinal value. **Rationale:** Separates normalization from the
equation represented by the list.
**Formalization:** The following bridge gives the corresponding internal
finite-sequence predicate and unique existence theorem. -/
def IsCantorNormalForm (a : V) (ts : List (V × V)) : Prop :=
  IsCantorTerms ts ∧ cantorValue ts = a

/-- **Source:** Jech, Chapter 2, Theorem 2.26, p. 24.
**Statement:** Every nonzero ordinal has a unique nonempty normalized
expansion, and its leading exponent is at most the original ordinal.
**Proof:** Existence and positivity give a leading term; the leading-power
bound and extensivity bound its exponent; uniqueness identifies any other
expansion. **Formalization:** This proves the complete finite-list form,
including the source's exponent bound; the internal sequence form follows
in the representation bridge. -/
theorem cantor_normal_form {a : V} (ha : IsOrdinal a) (hne : a ≠ empty) :
    ∃ b k ts, IsCantorNormalForm a ((b, k) :: ts) ∧ b ⊆ˢ a ∧
      ∀ us, IsCantorNormalForm a us → us = (b, k) :: ts := by
  obtain ⟨ls, hl, hval⟩ := cantor_expansion_exists a ha
  cases ls with
  | nil => exact (hne hval.symm).elim
  | cons t ts =>
    obtain ⟨b, k⟩ := t
    have hbase := cantorValue_leading_power hl
    rw [hval] at hbase
    refine ⟨b, k, ts, ⟨hl, hval⟩, ?_, ?_⟩
    · exact fun z hz => hbase z (omegaPower_extensive hl.1 z hz)
    · intro us hu
      exact cantor_expansion_unique hu.1 hl (hu.2.trans hval.symm)

/-!
## Exercise 2.13: indecomposable nonzero limits

**Statement.** A nonzero limit ordinal $\gamma$ is called
**indecomposable** when no two smaller ordinals have sum $\gamma$.
Prove the equivalences

$$\gamma\text{ is indecomposable}
\quad\Longleftrightarrow\quad
\alpha+\gamma=\gamma\text{ for every }\alpha<\gamma
\quad\Longleftrightarrow\quad
\gamma=\omega^\beta\text{ for some ordinal }\beta.$$

The nonzero-limit hypothesis is part of the exercise and is retained
throughout. Under that hypothesis the exponent in the final description
is automatically positive: the zeroth power is one, which is a successor.

The first condition says that the ordinal cannot be assembled by placing
two shorter lengths end to end. The second describes an absorption law:
putting any shorter length in front of it does not change its order type.
The last says that these special lengths are exactly the single pure
powers of omega among nonzero limits.

<details class="proof" markdown="1">
<summary>Solution</summary>

Suppose first that $\gamma$ is indecomposable, and write its Cantor
normal form with leading exponent $\beta$ and coefficient $k$.
If the remaining tail is positive, the leading term and that tail are
both strictly below $\gamma$, yet their sum is $\gamma$. This is
forbidden. Hence the tail is empty and $\gamma=\omega^\beta k$.
If $k>1$, write the positive finite coefficient as $j+1$. Then

$$\gamma=\omega^\beta j+\omega^\beta$$

again expresses it as a sum of two smaller ordinals. Thus $k=1$ and
$\gamma=\omega^\beta$.

Now suppose $\gamma=\omega^\beta$ and $\alpha<\gamma$.
We already proved that the sum of two ordinals below an omega power
remains below that power. Since $\gamma$ is a nonzero limit,
continuity of addition gives

$$\alpha+\gamma=\sup_{\xi<\gamma}(\alpha+\xi)\leq\gamma.$$

The reverse inequality holds because a sum is at least its right
summand. Therefore $\alpha+\gamma=\gamma$.

Finally, assume this absorption law and take $\alpha,\xi<\gamma$.
Strict increase of addition in the right argument gives
$\alpha+\xi<\alpha+\gamma=\gamma$. In particular their sum
cannot equal $\gamma$, proving indecomposability.

</details>
-/

/-- **Source:** Jech, Chapter 2, definition preceding Exercise 2.13, p. 26.
**Definition:** An indecomposable ordinal is a nonzero limit that cannot
be written as the sum of two smaller ordinals.
**Rationale:** The source's nonzero-limit qualification is part of the
predicate, not silently dropped. **Formalization:** Smaller summands are
members of the ordinal and hence are themselves ordinals. -/
def IsIndecomposableOrdinal (g : V) : Prop :=
  IsLimitOrdinal g ∧ g ≠ empty ∧
    ∀ a b, a ∈ˢ g → b ∈ˢ g → ordinalAdd a b ≠ g

/-- **Source:** Jech, Chapter 2, Exercise 2.13, p. 26.
**Statement:** Every indecomposable nonzero limit is a pure omega power.
**Proof:** Cantor normal form cannot have a positive tail or a coefficient
larger than one, since either would split the ordinal into two smaller
summands. **Formalization:** Uses the proved unconditional normal-form
existence theorem and the finite nature of its leading coefficient. -/
theorem IsIndecomposableOrdinal.omegaPower {g : V} (hg : IsIndecomposableOrdinal g) :
    ∃ b, IsOrdinal b ∧ g = ordinalPower omega b := by
  classical
  obtain ⟨b, k, ts, hform, _, _⟩ := cantor_normal_form hg.1.1 hg.2.1
  have ht := hform.1
  have hval := hform.2
  have hB := ordinal_power ordinal_omega ht.1
  have hBpos := ordinalPower_ne_zero ordinal_omega omega_ne_zero ht.1
  have hk := ordinal_natural ht.2.1
  have htailO := cantorValue_ordinal ht.2.2.2.1
  have htailB := cantorValue_lt_power ht.2.2.2.1 ht.1 ht.2.2.2.2
  have hbase := cantorValue_leading_power ht
  rw [hval] at hbase
  have htailZero : cantorValue ts = empty := by
    apply Classical.byContradiction
    intro htailpos
    have hhead := ordinalAdd_lt_of_ne_zero (ordinal_mul hB hk) htailO htailpos
    change ordinalMul (ordinalPower omega b) k ∈ˢ cantorValue ((b, k) :: ts) at hhead
    rw [hval] at hhead
    have htail := hbase _ htailB
    exact hg.2.2 (ordinalMul (ordinalPower omega b) k) (cantorValue ts)
      hhead htail hval
  have hts : ts = [] := (cantorValue_eq_zero_iff ht.2.2.2.1).mp htailZero
  subst ts
  change ordinalAdd (ordinalMul (ordinalPower omega b) k) empty = g at hval
  rw [ordinalAdd_zero] at hval
  have hkone : k = vsucc empty := by
    apply Classical.byContradiction
    intro hknot
    have honele : vsucc empty ⊆ˢ k :=
      hk.succ_subset_iff.mpr (hk.zero_mem_iff.mpr ht.2.2.1)
    have honek : vsucc empty ∈ˢ k :=
      ordinal_empty.succ.mem_of_subset_of_ne hk honele (Ne.symm hknot)
    have hBmem := ordinalMul_strictMono hB hBpos hk honek
    rw [ordinalMul_one hB, hval] at hBmem
    obtain ⟨j, hj, hkj⟩ := natural_is_successor ht.2.1 ht.2.2.1
    have hjk : j ∈ˢ k := hkj.symm ▸ self_mem_vsucc j
    have hpart := ordinalMul_strictMono hB hBpos hk hjk
    rw [hval] at hpart
    apply hg.2.2 (ordinalMul (ordinalPower omega b) j) (ordinalPower omega b) hpart hBmem
    have he := hval
    rw [hkj, ordinalMul_succ _ (ordinal_natural hj)] at he
    exact he
  refine ⟨b, ht.1, ?_⟩
  rw [hkone, ordinalMul_one hB] at hval
  exact hval.symm

/-- **Source:** Jech, Chapter 2, Exercise 2.13, p. 26.
**Statement:** A pure omega power that is a nonzero limit absorbs every
smaller ordinal added on its left.
**Proof:** Continuity at the limit expresses the sum as a union of smaller
sums, all below the same power by additive closure; the right-summand
bound gives the reverse inclusion.
**Formalization:** Retains the exercise's nonzero-limit hypotheses explicitly. -/
theorem omegaPower_absorbs_below {g b : V} (hg : IsLimitOrdinal g)
    (hne : g ≠ empty) (hb : IsOrdinal b) (he : g = ordinalPower omega b) :
    ∀ a, a ∈ˢ g → ordinalAdd a g = g := by
  intro a ha
  apply ext
  intro x
  constructor
  · intro hx
    rw [ordinalAdd_limit a hg hne, ran_graph_eq_image] at hx
    obtain ⟨z, hz, hxz⟩ := mem_sUnion.mp hx
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hz
    have hac : ordinalAdd a c ∈ˢ g := by
      rw [he] at ha hc ⊢
      exact omegaPower_add_closed hb ha hc
    exact hg.1.transitive _ _ hac hxz
  · exact ordinalAdd_right_subset (hg.1.mem ha) hg.1 x

/-- **Source:** Jech, Chapter 2, Exercise 2.13, p. 26.
**Statement:** A nonzero limit absorbing every smaller left summand is
indecomposable. **Proof:** A sum of two smaller ordinals is strictly below
the absorbed sum with the whole limit on the right.
**Formalization:** Uses strict monotonicity in the right summand. -/
theorem indecomposable_of_absorbs {g : V} (hg : IsLimitOrdinal g)
    (hne : g ≠ empty) (habs : ∀ a, a ∈ˢ g → ordinalAdd a g = g) :
    IsIndecomposableOrdinal g := by
  refine ⟨hg, hne, ?_⟩
  intro a b ha hb he
  have hlt := ordinalAdd_strictMono (hg.1.mem ha) hg.1 hb
  rw [habs a ha, he] at hlt
  exact hg.1.not_mem_self hlt

/-- **Source:** Jech, Chapter 2, first equivalence in Exercise 2.13, p. 26.
**Statement:** A nonzero limit is indecomposable exactly when it absorbs
every smaller ordinal added on the left.
**Proof:** Indecomposability gives a pure power by Cantor normal form;
power closure gives absorption; strict increase gives the converse.
**Formalization:** The source's nonzero-limit assumptions remain visible. -/
theorem indecomposable_iff_absorbs {g : V} (hg : IsLimitOrdinal g) (hne : g ≠ empty) :
    IsIndecomposableOrdinal g ↔ ∀ a, a ∈ˢ g → ordinalAdd a g = g := by
  constructor
  · intro hi
    obtain ⟨b, hb, he⟩ := hi.omegaPower
    exact omegaPower_absorbs_below hg hne hb he
  · exact indecomposable_of_absorbs hg hne

/-- **Source:** Jech, Chapter 2, second equivalence in Exercise 2.13, p. 26.
**Statement:** A nonzero limit absorbs all smaller left summands exactly
when it is a pure omega power.
**Proof:** Absorption gives indecomposability and hence a pure power;
the reverse implication uses continuity and additive closure.
**Formalization:** The exponent is an ordinal in the same internal universe. -/
theorem absorbs_iff_omegaPower {g : V} (hg : IsLimitOrdinal g) (hne : g ≠ empty) :
    (∀ a, a ∈ˢ g → ordinalAdd a g = g) ↔
      ∃ b, IsOrdinal b ∧ g = ordinalPower omega b := by
  constructor
  · intro habs
    exact (indecomposable_of_absorbs hg hne habs).omegaPower
  · rintro ⟨b, hb, he⟩
    exact omegaPower_absorbs_below hg hne hb he

/-- **Source:** Jech, Chapter 2, Exercise 2.13, p. 26.
**Statement:** A nonzero limit is indecomposable exactly when it is a
pure omega power. **Proof:** Compose the two proved equivalences.
**Formalization:** States the direct first-to-third characterization as well. -/
theorem indecomposable_iff_omegaPower {g : V} (hg : IsLimitOrdinal g) (hne : g ≠ empty) :
    IsIndecomposableOrdinal g ↔ ∃ b, IsOrdinal b ∧ g = ordinalPower omega b :=
  (indecomposable_iff_absorbs hg hne).trans (absorbs_iff_omegaPower hg hne)

/-- **Source:** Jech, Chapter 2, nonzero-limit restriction in Exercise 2.13,
p. 26. **Statement:** The exponent describing an indecomposable ordinal
can be chosen nonzero. **Proof:** Exponent zero would make the ordinal
one, contradicting its limit property.
**Formalization:** Records the consequence of the source's retained
limit hypothesis, rather than silently allowing a successor case. -/
theorem IsIndecomposableOrdinal.positive_omegaPower {g : V}
    (hg : IsIndecomposableOrdinal g) :
    ∃ b, IsOrdinal b ∧ b ≠ empty ∧ g = ordinalPower omega b := by
  obtain ⟨b, hb, he⟩ := hg.omegaPower
  refine ⟨b, hb, ?_, he⟩
  intro hbzero
  rw [hbzero, ordinalPower_zero] at he
  exact hg.1.2 empty ordinal_empty he

end Jech.Chapter02
