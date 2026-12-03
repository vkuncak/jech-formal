import Jech.Chapter03.Cofinality
import Jech.Chapter03.Alephs
import Jech.Chapter03.Countability

/-!
# Cofinality examples and the aleph sequence

## Normal functions preserve cofinality at positive limits

A normal ordinal function is strictly increasing and continuous at
nonzero limits. Consequently, if $\alpha>0$ is a limit, the sequence
$\langle F(\xi):\xi<\alpha\rangle$ is increasing and cofinal
in $F(\alpha)$. Lemma 3.7(ii) therefore gives

$$\operatorname{cf}F(\alpha)=\operatorname{cf}\alpha.$$

This one observation explains several examples in the chapter. Addition
by a fixed ordinal on the left is normal in its right argument, so
$\operatorname{cf}(\beta+\omega)=\omega$. In particular,
$\operatorname{cf}(\omega+\omega)=\omega$. The aleph assignment
is also normal, so $\operatorname{cf}\aleph_\omega=\omega$.
These examples show that an ordinal, and even a cardinal, can be much
larger than the length needed to approach it cofinally.

<details class="proof" markdown="1">
<summary>Proof of preservation under a normal function</summary>

Strict increase puts every $F(\xi)$ below $F(\alpha)$.
Continuity identifies the union of the range with $F(\alpha)$.
Normality sends a positive limit to a positive limit, so all the domain
and target hypotheses of Lemma 3.7(ii) hold. Its cofinality equality
applies directly. For addition and alephs, use the corresponding normality
theorems already proved, and then $\operatorname{cf}\omega=\omega$.

</details>
-/

namespace Jech.Chapter03

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 3, cofinality examples and Exercise 3.12,
pp. 31, 35. **Statement:** A normal function restricted to a positive
limit is an increasing cofinal sequence in its value there.
**Proof:** Strictness bounds and orders the values; continuity identifies
their supremum. **Formalization:** The restriction is an internal graph
formed on the ordinal domain. -/
theorem normal_increasing_cofinal {F : V → V} (hF : IsNormalOrdinalFunction F)
    {a : V} (ha : IsLimitOrdinal a) (han : a ≠ empty) :
    IsIncreasingCofinalSequence (graph a F) a (F a) := by
  have hf : IsFunctionFrom (graph a F) a (F a) :=
    graph_isFunctionFrom (fun i hi => hF.strict (ha.1.mem hi) ha.1 hi)
  refine ⟨⟨hf, ?_⟩, ha, han, ?_⟩
  · rw [sequenceSup_graph]
    exact (hF.continuous a ha han).symm
  · intro i hi j hj hij
    rw [value_graph_on a F hi, value_graph_on a F hj]
    exact hF.strict (ha.1.mem hi) (ha.1.mem hj) hij

/-- **Source:** Jech, Chapter 3, Lemma 3.7(ii) applied to normal functions,
pp. 31–33, and Exercise 3.12, p. 35.
**Statement:** A normal ordinal function preserves cofinality at every
nonzero limit argument. **Proof:** Its restricted graph is an increasing
cofinal sequence, so apply the nondecreasing-sequence equality.
**Formalization:** Positivity and limit status of the image are proved
from normality before cofinality is used. -/
theorem cofinality_normal_image {F : V → V} (hF : IsNormalOrdinalFunction F)
    {a : V} (ha : IsLimitOrdinal a) (han : a ≠ empty) :
    cofinality (F a) = cofinality a := by
  have hs := normal_increasing_cofinal hF ha han
  apply (cofinality_eq_of_nondecreasing (hF.map_limit ha han)
    (hF.map_ne_zero ha.1 han) ha han hs.1 ?_).symm
  intro i hi j hj hij
  have hval := function_value_mem hs.1.1 hj
  exact ((hF.ordinal a ha.1).mem hval).subset_of_mem (hs.2.2.2 i hi j hj hij)

/-- **Source:** Jech, Chapter 3, cofinality examples, p. 31.
**Statement:** Adding omega on the right of any ordinal gives an ordinal
of cofinality omega. **Proof:** Addition in the right argument is normal
and preserves cofinality at omega.
**Formalization:** This includes, and slightly generalizes, the printed
example with left argument omega. -/
theorem cofinality_add_omega {a : V} (ha : IsOrdinal a) :
    cofinality (ordinalAdd a omega) = omega := by
  rw [cofinality_normal_image (ordinalAdd_normal ha) limit_omega omega_ne_zero,
    cofinality_omega]

/-- **Source:** Jech, Chapter 3, first displayed cofinality example, p. 31.
**Statement:** Omega plus omega has cofinality omega.
**Proof:** Specialize the normal-addition calculation.
**Formalization:** The addition is ordinal addition, not cardinal addition. -/
theorem cofinality_omega_add_omega :
    cofinality (ordinalAdd (omega : V) omega) = omega :=
  cofinality_add_omega ordinal_omega

/-!
## Exercise 3.12: cofinality of a limit aleph

**Statement.** If $\aleph_\alpha$ is an uncountable limit cardinal,
prove that $\operatorname{cf}\omega_\alpha=
\operatorname{cf}\alpha$ and that $\omega_\alpha$ is the limit
of a cofinal sequence of cardinals of length
$\operatorname{cf}\alpha$.

The two notations $\omega_\alpha$ and $\aleph_\alpha$ name the
same initial ordinal here. An uncountable limit aleph has a nonzero
limit index. Keeping that condition explicit excludes $\aleph_0$,
where the index is zero and the positive-limit definition of
cofinality does not apply to it.

<details class="proof" markdown="1">
<summary>Solution</summary>

Normality of the aleph assignment gives the cofinality equality.
Choose an increasing cofinal sequence
$\langle\xi_\nu:\nu<\operatorname{cf}\alpha\rangle$ in
$\alpha$. Composing it with the increasing cofinal restriction of
the aleph function gives
$\langle\aleph_{\xi_\nu}:\nu<\operatorname{cf}\alpha\rangle$.
Composition preserves strict increase and cofinality, and every value
is a cardinal by the aleph construction. Thus the assertion includes
an actual cardinal-valued cofinal sequence, not just equality of two
cofinality numbers.

</details>
-/

/-- **Source:** Jech, Chapter 3, Exercise 3.12, p. 35.
**Statement:** At a nonzero limit index, an aleph has the cofinality of
its index. **Proof:** The aleph assignment is normal; use preservation
of cofinality at positive limits.
**Formalization:** These are exactly the indices of uncountable limit
alephs; the zero-index boundary is excluded explicitly. -/
theorem cofinality_aleph_limit {a : V} (ha : IsLimitOrdinal a) (han : a ≠ empty) :
    cofinality (aleph a) = cofinality a :=
  cofinality_normal_image aleph_normal ha han

/-- **Source:** Jech, Chapter 3, Exercise 3.12, p. 35.
**Statement:** A nonzero limit aleph admits an increasing cofinal sequence
of cardinals whose length is the cofinality of its index.
**Proof:** Compose a least-length cofinal sequence in the index with the
aleph assignment restricted to that index.
**Formalization:** The conclusion includes the internal sequence graph and
proves cardinality of each of its values. -/
theorem aleph_limit_cofinal_cardinals {a : V} (ha : IsLimitOrdinal a)
    (han : a ≠ empty) :
    ∃ s, IsIncreasingCofinalSequence s (cofinality a) (aleph a) ∧
      ∀ i, i ∈ˢ cofinality a → IsCardinal (value s i) := by
  obtain ⟨f, hf⟩ := (cofinality_spec ha han).1
  have hg := normal_increasing_cofinal (aleph_normal (V := V)) ha han
  refine ⟨compose (graph a aleph) f,
    increasing_cofinal_comp (aleph_ordinal ha.1) hg hf, ?_⟩
  intro i hi
  rw [value_compose_from hg.1.1 hf.1.1 hi,
    value_graph_on a aleph (function_value_mem hf.1.1 hi)]
  exact aleph_cardinal (ha.1.mem (function_value_mem hf.1.1 hi))

/-- **Source:** Jech, Chapter 3, hypothesis of Exercise 3.12, p. 35.
**Statement:** An uncountable limit aleph has a nonzero limit ordinal index.
**Proof:** Its limit-cardinal witness has a limit index, identified with the
given index by aleph injectivity; index zero would give omega itself.
**Formalization:** Connects the source's cardinal terminology to the explicit
index hypotheses used in the cofinality calculation. -/
theorem uncountable_limit_aleph_index {a : V} (ha : IsOrdinal a)
    (hl : IsLimitCardinal (aleph a)) (hu : (omega : V) ∈ˢ aleph a) :
    IsLimitOrdinal a ∧ a ≠ empty := by
  obtain ⟨b, hb, he⟩ := hl
  have hab := aleph_injective ha hb.1 he
  refine ⟨hab.symm ▸ hb, ?_⟩
  intro hz
  rw [hz, aleph_zero] at hu
  exact ordinal_omega.not_mem_self hu

/-- **Source:** Jech, Chapter 3, Exercise 3.12, p. 35.
**Statement:** An uncountable limit aleph has the cofinality of its index
and is the limit of a cofinal cardinal-valued sequence of that length.
**Proof:** Translate the uncountable-limit hypothesis to a positive limit
index, then combine the equality and the constructed cardinal sequence.
**Formalization:** Packages both requested conclusions under the source's
original cardinal hypotheses. -/
theorem exercise_3_12 {a : V} (ha : IsOrdinal a)
    (hl : IsLimitCardinal (aleph a)) (hu : (omega : V) ∈ˢ aleph a) :
    cofinality (aleph a) = cofinality a ∧
      ∃ s, IsIncreasingCofinalSequence s (cofinality a) (aleph a) ∧
        ∀ i, i ∈ˢ cofinality a → IsCardinal (value s i) := by
  obtain ⟨hl, hn⟩ := uncountable_limit_aleph_index ha hl hu
  exact ⟨cofinality_aleph_limit hl hn, aleph_limit_cofinal_cardinals hl hn⟩

/-- **Source:** Jech, Chapter 3, cofinality examples, p. 31.
**Statement:** The omega-indexed aleph has cofinality omega.
**Proof:** Apply the limit-aleph equality at omega and its regularity.
**Formalization:** The value is an initial ordinal as well as a cardinal. -/
theorem cofinality_aleph_omega : cofinality (aleph (omega : V)) = omega := by
  rw [cofinality_aleph_limit limit_omega omega_ne_zero, cofinality_omega]

/-!
## Singular cardinals occur arbitrarily high

For every ordinal $\alpha$, the cardinal
$\aleph_{\alpha+\omega}$ has cofinality $\omega$ and is
singular. These examples occur above every prescribed ordinal.

<details class="proof" markdown="1">
<summary>Proof</summary>

The index $\alpha+\omega$ is a nonzero limit of cofinality
$\omega$. The normal aleph assignment preserves this cofinality.
Its value is strictly larger than $\aleph_0=\omega$, making it
singular. Finally $\alpha<\alpha+\omega\leq
\aleph_{\alpha+\omega}$, so the example exceeds the given bound.

</details>

This does not decide the cofinalities of successor cardinals. The book
postpones their regularity under the Axiom of Choice to Chapter 5;
no successor-regularity assumption is used here.
-/

/-- **Source:** Jech, Chapter 3, singular-cardinal examples after Lemma 3.9,
p. 32. **Statement:** Every aleph with index alpha plus omega has cofinality
omega and is singular. **Proof:** Addition gives a positive limit index
of cofinality omega; aleph preserves that cofinality and strictly exceeds
its zeroth value. **Formalization:** The sum in the index is ordinal addition. -/
theorem aleph_add_omega_singular {a : V} (ha : IsOrdinal a) :
    cofinality (aleph (ordinalAdd a omega)) = omega ∧
      IsSingularCardinal (aleph (ordinalAdd a omega)) := by
  have hN := ordinalAdd_normal ha
  have hl := hN.map_limit (limit_omega (V := V)) omega_ne_zero
  have hn := hN.map_ne_zero ordinal_omega omega_ne_zero
  have hcf : cofinality (aleph (ordinalAdd a omega)) = omega := by
    rw [cofinality_aleph_limit hl hn, cofinality_add_omega ha]
  have hω : (omega : V) ∈ˢ aleph (ordinalAdd a omega) := by
    have h := aleph_strict ordinal_empty hl.1 (hl.1.zero_mem_iff.mpr hn)
    rwa [aleph_zero] at h
  exact ⟨hcf, aleph_cardinal hl.1, omega_subset_aleph hl.1, hcf.symm ▸ hω⟩

/-- **Source:** Jech, Chapter 3, arbitrarily large singular cardinals, p. 32.
**Statement:** Above every ordinal there is a singular cardinal of cofinality
omega. **Proof:** Use the aleph at index alpha plus omega; the index already
exceeds alpha and is included in its aleph by normality.
**Formalization:** The witness is an internal cardinal; no set of all such
cardinals is formed. -/
theorem arbitrarily_large_singular_cardinals {a : V} (ha : IsOrdinal a) :
    ∃ k, IsSingularCardinal k ∧ a ∈ˢ k ∧ cofinality k = omega := by
  have hb := ordinal_add ha (ordinal_omega (V := V))
  have hs := aleph_add_omega_singular ha
  exact ⟨aleph (ordinalAdd a omega), hs.2,
    aleph_extensive hb a (ordinalAdd_lt_of_ne_zero ha ordinal_omega omega_ne_zero), hs.1⟩

/-!
## Weakly inaccessible cardinals must be aleph fixed points

An uncountable cardinal is **weakly inaccessible** when it is both a
limit cardinal and regular. Every such cardinal is a fixed point of the
aleph assignment: $\aleph_\kappa=\kappa$.

<details class="proof" markdown="1">
<summary>Proof of the fixed-point condition</summary>

Write $\kappa=\aleph_\alpha$. Its index is a nonzero limit.
Exercise 3.12 and regularity give

$$\aleph_\alpha=\operatorname{cf}\aleph_\alpha
=\operatorname{cf}\alpha\leq\alpha\leq\aleph_\alpha.$$

Hence $\alpha=\aleph_\alpha=\kappa$, so
$\aleph_\kappa=\kappa$.

</details>

This is a necessary condition; the normal aleph function has arbitrarily
large fixed points, and regularity is a further demand. The least fixed
point constructed below is singular.

The book's observation that ZFC does not prove the existence of weakly
inaccessible cardinals concerns metamathematical strength. The present
theorems prove the stated consequences of the definition and introduce
no inaccessible-cardinal existence axiom.
-/

/-- **Source:** Jech, Chapter 3, weak inaccessible terminology, p. 33.
**Definition:** A weakly inaccessible cardinal is regular, is uncountable,
and is a limit cardinal. **Rationale:** For an initial ordinal, being above
omega expresses uncountability.
**Formalization:** Regularity and limit-cardinal status are separate proved
notions; no existence is built into the definition. -/
def IsWeaklyInaccessible (k : V) : Prop :=
  IsRegularCardinal k ∧ (omega : V) ∈ˢ k ∧ IsLimitCardinal k

/-- **Source:** Jech, Chapter 3, fixed-point calculation for inaccessible
cardinals, p. 33. **Statement:** A regular aleph at a positive limit index
equals its index. **Proof:** Its cofinality equals both the aleph and the
index's cofinality, which is at most the index; normality gives the reverse
inclusion. **Formalization:** This isolates the exact equality behind the
source's fixed-point conclusion. -/
theorem regular_limit_aleph_eq_index {a : V} (ha : IsLimitOrdinal a)
    (han : a ≠ empty) (hr : IsRegularCardinal (aleph a)) : aleph a = a := by
  have hle : cofinality (aleph a) ⊆ˢ a := by
    rw [cofinality_aleph_limit ha han]
    exact cofinality_le ha han
  rw [hr.2.2] at hle
  exact Subset.antisymm hle (aleph_extensive ha.1)

/-- **Source:** Jech, Chapter 3, necessary fixed-point condition for weak
inaccessibility, p. 33. **Statement:** Every weakly inaccessible cardinal
is a fixed point of the aleph assignment.
**Proof:** Its nonzero limit index equals the cardinal by regularity and
the preceding cofinality calculation.
**Formalization:** A conditional consequence, not an existence assertion. -/
theorem weaklyInaccessible_aleph_fixed {k : V} (hk : IsWeaklyInaccessible k) :
    aleph k = k := by
  obtain ⟨a, ha, he⟩ := hk.2.2
  have han : a ≠ empty := by
    intro h
    have hω := hk.2.1
    rw [he, h, aleph_zero] at hω
    exact ordinal_omega.not_mem_self hω
  have hidx := regular_limit_aleph_eq_index ha han (he ▸ hk.1)
  exact (congrArg aleph he).trans ((congrArg aleph hidx).trans he.symm)

/-- **Source:** Jech, Chapter 3, fixed points of the aleph sequence, p. 33.
**Statement:** The aleph assignment has fixed points above every ordinal.
**Proof:** It is normal, so the general omega-iteration fixed-point theorem
applies. **Formalization:** No regularity of these fixed points is asserted. -/
theorem arbitrarily_large_aleph_fixed_points {a : V} (ha : IsOrdinal a) :
    ∃ b, IsOrdinal b ∧ a ∈ˢ b ∧ aleph b = b :=
  aleph_normal.arbitrarily_large_fixed_points ha

/-!
## The least aleph fixed point has cofinality omega

Start at $\kappa_0=\omega$, put
$\kappa_{n+1}=\aleph_{\kappa_n}$, and take
$\kappa=\sup_{n<\omega}\kappa_n$. Thus the first terms are

$$\omega,\quad\omega_\omega,\quad
\omega_{\omega_\omega},\quad\ldots.$$

The fixed-point construction for normal functions proves
$\aleph_\kappa=\kappa$. It is the **least** aleph fixed point:
every fixed point is at least $\omega$, and induction keeps all
these iterates below any such fixed point.

Here the iteration is strictly increasing. The first inequality is
$\omega<\aleph_\omega$, and normality propagates it at each
successor step. Therefore every term lies below the supremum. This
gives a cofinal map from $\omega$ to the positive limit $\kappa$,
so its cofinality is exactly $\omega$. Since
$\omega<\kappa$, this fixed point is a singular cardinal. Having
a fixed-point position in the aleph enumeration by itself does not
make a cardinal regular.

<details class="proof" markdown="1">
<summary>Proof of the strict-iteration cofinality calculation</summary>

The argument applies to any normal function $F$ started at an ordinal
$a$ with $a<F(a)$. Induction gives
$a_n<a_{n+1}$ at each natural stage. The next term witnesses that
$a_n$ belongs to the union of the range, so every term is strictly
below the supremum. The sequence-supremum criterion makes that
supremum a limit, and the first term makes it nonzero.

The original internal iteration graph is now a cofinal map on
$\omega$. The unrestricted length bound gives cofinality at most
$\omega$, while every cofinality is a nonzero limit and hence at
least $\omega$. Apply this to the aleph iteration. The earlier
fixed-point and leastness theorems supply the remaining assertions.

</details>
-/

/-- **Source:** Jech, Chapter 3, least-aleph-fixed-point construction,
p. 33. **Statement:** If a normal iteration begins with a strict increase,
every finite iterate lies below the supremum of all iterates.
**Proof:** Normality propagates the adjacent strict comparisons, and the
next iterate witnesses membership in the range union.
**Formalization:** Induction and sequence positions use internal omega. -/
theorem normal_iteration_terms_below {F : V → V} (hF : IsNormalOrdinalFunction F)
    {a : V} (ha : IsOrdinal a) (hstart : a ∈ˢ F a) :
    ∀ n, n ∈ˢ (omega : V) →
      value (omegaIteration F a) n ∈ˢ sequenceSup (omegaIteration F a) := by
  let s := omegaIteration F a
  have hs := omegaIteration_sequence F a
  have ho (n : V) (hn : n ∈ˢ (omega : V)) : IsOrdinal (value s n) :=
    omegaIteration_ordinal F ha hF.ordinal hn
  have hstep : ∀ n, n ∈ˢ (omega : V) → value s n ∈ˢ F (value s n) := by
    intro n hn
    apply natural_induction (fun n => value s n ∈ˢ F (value s n)) _ _ hn
    · rw [show s = omegaIteration F a from rfl, omegaIteration_zero]
      exact hstart
    · intro n hn ih
      rw [show s = omegaIteration F a from rfl, omegaIteration_succ F a hn]
      exact hF.strict (ho n hn) (hF.ordinal _ (ho n hn)) ih
  intro n hn
  apply (mem_sequenceSup hs.2.1).mpr
  refine ⟨vsucc n, hs.2.2.symm ▸ vsucc_mem_omega hn, ?_⟩
  rw [omegaIteration_succ F a hn]
  exact hstep n hn

/-- **Source:** Jech, Chapter 3, cofinality of the least aleph fixed point,
p. 33. **Statement:** A strictly started omega iteration of a normal
ordinal function has supremum of cofinality omega.
**Proof:** Its terms lie below their supremum, which is a nonzero limit;
the iteration graph is a cofinal map of length omega, the least possible
positive limit length. **Formalization:** The strict-start assumption
excludes stationary fixed-point iterations. -/
theorem normal_iteration_cofinality_omega {F : V → V} (hF : IsNormalOrdinalFunction F)
    {a : V} (ha : IsOrdinal a) (hstart : a ∈ˢ F a) :
    cofinality (sequenceSup (omegaIteration F a)) = omega := by
  let s := omegaIteration F a
  have hs : IsSequence s omega := omegaIteration_sequence F a
  have hbelow := normal_iteration_terms_below hF ha hstart
  have hlim : IsLimitOrdinal (sequenceSup s) :=
    sequenceSup_limit_of_terms_below hs.2.1
      (fun n hn => omegaIteration_ordinal F ha hF.ordinal (hs.2.2 ▸ hn))
      (fun n hn => hbelow n (hs.2.2 ▸ hn))
  have hne : sequenceSup s ≠ empty := ne_empty_of_mem (hbelow empty empty_mem_omega)
  have hm : IsFunctionFrom s omega (sequenceSup s) := by
    refine ⟨hs.2.1, hs.2.2, ?_⟩
    intro y hy
    obtain ⟨n, hn, rfl⟩ := (sequence_enumerates_range hs).mp hy
    exact hbelow n hn
  have hle := cofinality_le_of_cofinalMap hlim hne ordinal_omega ⟨hm, rfl⟩
  have hc := cofinality_isLimit hlim hne
  exact Subset.antisymm hle (omega_subset_nonzero_limit hc.1 hc.2)

/-- **Source:** Jech, Chapter 3, least fixed point of the aleph sequence,
p. 33. **Definition:** The least aleph fixed point is the supremum of
omega iteration of aleph starting at omega.
**Rationale:** The next theorems prove fixedness and leastness of this
explicit construction. **Formalization:** Both iteration and supremum
are internal sets, not an external limit convention. -/
noncomputable def leastAlephFixed : V :=
  sequenceSup (omegaIteration aleph omega)

/-- **Source:** Jech, Chapter 3, displayed iteration at the end of the
cofinality section, p. 33.
**Statement:** The defining iteration is an omega-sequence with first
value omega and next value the aleph indexed by its preceding value.
**Proof:** Specialize the proved bounded iteration equations.
**Formalization:** Records the actual set-coded sequence behind the display. -/
theorem leastAlephFixed_iteration :
    IsSequence (omegaIteration (aleph : V → V) omega) omega ∧
      value (omegaIteration (aleph : V → V) omega) empty = omega ∧
      ∀ n, n ∈ˢ (omega : V) →
        value (omegaIteration aleph omega) (vsucc n) =
          aleph (value (omegaIteration aleph omega) n) :=
  ⟨omegaIteration_sequence aleph omega, omegaIteration_zero aleph omega,
    fun _ hn => omegaIteration_succ aleph omega hn⟩

/-- **Source:** Jech, Chapter 3, least aleph fixed point, p. 33.
**Statement:** The constructed supremum is an ordinal and an aleph fixed
point, and lies at most every ordinal aleph fixed point.
**Proof:** Normal iteration gives ordinalhood and fixedness; every aleph
fixed point contains omega, so the general iteration leastness theorem
applies. **Formalization:** Leastness covers all ordinal fixed points,
not only those above a separately imposed starting bound. -/
theorem leastAlephFixed_spec :
    IsOrdinal (leastAlephFixed : V) ∧ aleph (leastAlephFixed : V) = leastAlephFixed ∧
      ∀ b, IsOrdinal b → aleph b = b → (leastAlephFixed : V) ⊆ˢ b := by
  refine ⟨omegaIteration_sup_ordinal aleph ordinal_omega aleph_normal.ordinal,
    aleph_normal.iteration_sup_fixed ordinal_omega, ?_⟩
  intro b hb hfix
  have hω : (omega : V) ⊆ˢ b := hfix ▸ omega_subset_aleph hb
  exact aleph_normal.iteration_sup_le_fixed ordinal_omega hb hω hfix

/-- **Source:** Jech, Chapter 3, cofinality of the least aleph fixed point,
p. 33. **Statement:** The least aleph fixed point has cofinality omega.
**Proof:** Omega is strictly below its omega-indexed aleph, so the
strict-iteration calculation applies.
**Formalization:** The first strict comparison follows from aleph normality
between index zero and index omega. -/
theorem cofinality_leastAlephFixed : cofinality (leastAlephFixed : V) = omega := by
  have hstart : (omega : V) ∈ˢ aleph omega := by
    have h := aleph_strict (ordinal_empty (V := V)) ordinal_omega empty_mem_omega
    rwa [aleph_zero] at h
  exact normal_iteration_cofinality_omega aleph_normal ordinal_omega hstart

/-- **Source:** Jech, Chapter 3, least fixed-point example contrasting
regularity with fixedness, p. 33.
**Statement:** The least aleph fixed point is a singular cardinal strictly
above omega. **Proof:** Fixedness gives cardinality, its first iterate lies
below the supremum, and its cofinality is omega.
**Formalization:** The strict inequality is proved from the concrete
iteration, not inferred just from the fixed-point equation. -/
theorem leastAlephFixed_singular :
    IsSingularCardinal (leastAlephFixed : V) ∧ (omega : V) ∈ˢ leastAlephFixed := by
  have hs := leastAlephFixed_spec (V := V)
  have hstart : (omega : V) ∈ˢ aleph omega := by
    have h := aleph_strict (ordinal_empty (V := V)) ordinal_omega empty_mem_omega
    rwa [aleph_zero] at h
  have hω : (omega : V) ∈ˢ leastAlephFixed := by
    have h := normal_iteration_terms_below aleph_normal ordinal_omega hstart
      empty empty_mem_omega
    rwa [omegaIteration_zero] at h
  exact ⟨⟨hs.2.1 ▸ aleph_cardinal hs.1,
    hs.2.1 ▸ omega_subset_aleph hs.1, (cofinality_leastAlephFixed (V := V)).symm ▸ hω⟩, hω⟩

/-!
## Exercise 3.13: omega two is not a countable union of countable sets

**Statement.** (ZF) Prove that $\omega_2$ cannot be a countable
union of countable sets.

The source marks this exercise **ZF** because the conclusion does not
require the Axiom of Choice. A countable family of individually countable
sets need not supply one simultaneous family of enumerations. The
proof therefore uses the inherited ordinal orders of the subsets.
It also works if some covering sets are finite or empty.

<details class="proof" markdown="1">
<summary>Solution</summary>

Suppose $\omega_2=\bigcup_{n<\omega}S_n$, where each $S_n$
is at most countable. Let $\alpha_n$ be the order type of $S_n$
in its inherited membership order. This order type injects into
$\omega$, because it is equinumerous with $S_n$. Hartogs' theorem
therefore gives $\alpha_n<\omega_1$.

The canonical pair map from Lemma 3.10 sends an element to its first
covering index and its position in that covering set. It gives an
injection of $\omega_2$ into $\omega\times\omega_1$.
The infinite-cardinal product theorem identifies the size of this
product with $\omega_1$. This contradicts initiality of $\omega_2$.

Equivalently, following the source's suggested bound, one may first
take $\alpha=\sup_n\alpha_n\leq\omega_1$ and use the smaller
product $\omega\times\alpha$. The formal theorem below directly
uses the common bound $\omega_1$; all order-type positions already
lie below it. No countable choice of enumerations is introduced.

</details>

The same proof shows that an ordinal covered by countably many at most
countable subsets has cardinality at most $\aleph_1$. This bound leaves
open the source's contrasting question about covering $\omega_1$
itself, whose negative answer requires additional choice strength.
-/

/-- **Source:** Jech, Chapter 3, Exercise 3.13 and its hint, p. 35.
**Statement:** An ordinal that is a countable union of subsets each
injecting into omega has cardinality at most the first uncountable ordinal.
**Proof:** Each inherited order type is below Hartogs of omega; the
canonical least-index/order-position map injects the union into omega
times that Hartogs ordinal, whose square has the same infinite size.
**Formalization:** Each individual injection is used only to prove a
canonical order-type bound; no uniform family of injections is selected. -/
theorem countable_union_ordinal_cardinal_bound {F k : V} (hk : IsOrdinal k)
    (hF : IsFunctionFrom F (omega : V) (power k))
    (hcover : sUnion (ran F) = k)
    (hsmall : ∀ n, n ∈ˢ (omega : V) → CardinalLE (value F n) (omega : V)) :
    CardinalLE k (hartogs (omega : V)) := by
  have hH := hartogs_ordinal (omega : V)
  have hC := hartogs_cardinal (omega : V)
  have hωH : (omega : V) ⊆ˢ hartogs omega :=
    hH.subset_of_mem (ordinal_mem_hartogs ordinal_omega)
  have htypes : ∀ n, n ∈ˢ (omega : V) →
      orderType Mem (value F n) ⊆ˢ hartogs omega := by
    intro n hn
    have hsub : value F n ⊆ˢ k := mem_power.mp (function_value_mem hF hn)
    have hW := hk.wellOrder.mono hsub
    have hi := (orderTypeMap_isomorphism hW).inverse
    have hle : CardinalLE (orderType Mem (value F n)) (omega : V) :=
      (EquinumerousSets.cardinalLE ⟨_, hi.1⟩).trans (hsmall n hn)
    exact hH.subset_of_mem (mem_hartogs_iff.mpr ⟨orderType_isOrdinal hW, hle⟩)
  exact (ordinal_cover_injection hk ordinal_omega hF hcover htypes).trans
    (cardinalProduct_le_infinite_cardinal hC hωH
      (cardinalLE_of_subset hωH) (CardinalLE.refl _))

/-- **Source:** Jech, Chapter 3, Exercise 3.13 (ZF), p. 35.
**Statement:** The second uncountable initial ordinal is not a countable
union of at most countable subsets, hence not a countable union of
countable sets. **Proof:** Such a union would inject into Hartogs of omega,
which is the first uncountable aleph, contradicting initiality of the
second one. **Formalization:** The family is an actual omega-domain graph;
the proof uses no set-theoretic Choice axiom. -/
theorem exercise_3_13 :
    ¬ ∃ F : V,
      IsFunctionFrom F omega (power (aleph (vsucc (vsucc (empty : V))))) ∧
      sUnion (ran F) = aleph (vsucc (vsucc (empty : V))) ∧
      ∀ n, n ∈ˢ (omega : V) → AtMostCountable (value F n) := by
  rintro ⟨F, hF, hcover, hcount⟩
  have htwo := (ordinal_empty (V := V)).succ.succ
  have hone := (ordinal_empty (V := V)).succ
  have hle := countable_union_ordinal_cardinal_bound (aleph_ordinal htwo)
    hF hcover (fun n hn => (hcount n hn).cardinalLE)
  have he : aleph (vsucc (empty : V)) = hartogs (omega : V) := by
    rw [aleph_succ ordinal_empty, aleph_zero]
    rfl
  rw [← he] at hle
  exact (aleph_cardinal htwo).not_cardinalLE_smaller
    (aleph_strict hone htwo (self_mem_vsucc (vsucc empty))) hle

end Jech.Chapter03
