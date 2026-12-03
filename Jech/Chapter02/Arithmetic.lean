import Jech.Chapter02.NormalFunctions

/-!
# Ordinal arithmetic

## Building an ordered length one stage at a time

Ordinal addition extends a well-ordered length by placing another length
after it. Multiplication repeats a length, and exponentiation repeats
multiplication. These descriptions suggest recursive definitions in the
second argument. Zero supplies the initial value, a successor adds one
more step, and a nonzero limit collects everything attained earlier.

The last clause uses the union of the earlier ordinal values. For a set
of ordinals, union is its least upper bound. Thus the definitions remain
inside the same universe of sets; neither a separate type of ordinals
nor a set of all ordinals is needed.

The recursion theorem guarantees that each specification determines an
operation. The implementation first packages a rule with an initial
value and a successor step, taking the union of previous values at a
nonzero limit. Transfinite induction then proves that its values are
ordinals whenever the initial value and successor step preserve ordinals.

<details class="proof" markdown="1">
<summary>Why these recursive specifications define operations</summary>

The input to the recursion rule is the complete earlier function $f$.
Its domain reveals the current stage. If that domain is zero, return the
initial value. If it is a successor, its union is the predecessor, so
evaluate $f$ there and apply the successor rule. At a nonzero limit,
return the union of the range of $f$.

Theorem 2.15 supplies a unique assignment satisfying this rule. At each
ordinal stage the three cases are precisely zero, successor, and nonzero
limit. An induction proves that all values are ordinals: this holds for
the initial value, is preserved by the successor step, and follows at
limits because a union of ordinals is an ordinal.

</details>
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def arithmeticRule (z : V) (step : V → V) (f : V) : V := by
  classical
  exact if dom f = empty then z else
    if IsLimitOrdinal (dom f) then sUnion (ran f)
    else step (value f (sUnion (dom f)))

private noncomputable def arithmeticIterate (z : V) (step : V → V) (b : V) : V :=
  ordinalRecursion (arithmeticRule z step) b

private theorem arithmeticIterate_zero (z : V) (step : V → V) :
    arithmeticIterate z step empty = z := by
  rw [arithmeticIterate, ordinalRecursion_equation _ ordinal_empty]
  unfold arithmeticRule
  rw [dom_graph, ite_eq_left rfl]

private theorem arithmeticIterate_succ (z : V) (step : V → V)
    {b : V} (hb : IsOrdinal b) :
    arithmeticIterate z step (vsucc b) = step (arithmeticIterate z step b) := by
  rw [arithmeticIterate, ordinalRecursion_equation _ hb.succ]
  unfold arithmeticRule
  rw [dom_graph, ite_eq_right (vsucc_ne_empty b)]
  have hnlim : ¬ IsLimitOrdinal (vsucc b) := fun h => h.2 b hb rfl
  rw [ite_eq_right hnlim, hb.union_succ, value_graph_on _ _ (self_mem_vsucc b)]
  rfl

private theorem arithmeticIterate_limit (z : V) (step : V → V)
    {b : V} (hb : IsLimitOrdinal b) (hne : b ≠ empty) :
    arithmeticIterate z step b =
      sUnion (ran (graph b (arithmeticIterate z step))) := by
  rw [arithmeticIterate, ordinalRecursion_equation _ hb.1]
  unfold arithmeticRule
  rw [dom_graph, ite_eq_right hne, ite_eq_left hb]
  rfl

private theorem mem_union_range_graph {A x : V} {F : V → V} :
    x ∈ˢ sUnion (ran (graph A F)) ↔ ∃ a, a ∈ˢ A ∧ x ∈ˢ F a := by
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion.mp hx
    obtain ⟨a, hay⟩ := mem_ran.mp hy
    obtain ⟨ha, rfl⟩ := kpair_mem_graph.mp hay
    exact ⟨a, ha, hxy⟩
  · rintro ⟨a, ha, hx⟩
    exact mem_sUnion.mpr ⟨F a, mem_ran.mpr ⟨a,
      kpair_mem_graph.mpr ⟨ha, rfl⟩⟩, hx⟩

private theorem ordinal_arithmeticIterate {z : V} (hz : IsOrdinal z)
    (step : V → V) (hstep : ∀ a, IsOrdinal a → IsOrdinal (step a)) :
    ∀ b, IsOrdinal b → IsOrdinal (arithmeticIterate z step b) := by
  apply transfinite_induction
  · rw [arithmeticIterate_zero]
    exact hz
  · intro b hb ih
    rw [arithmeticIterate_succ z step hb]
    exact hstep _ ih
  · intro b hb hne ih
    rw [arithmeticIterate_limit z step hb hne]
    apply ordinal_union
    intro x hx
    obtain ⟨a, hax⟩ := mem_ran.mp hx
    obtain ⟨ha, rfl⟩ := kpair_mem_graph.mp hax
    exact ih a ha

/-!
## Addition

**Definition 2.18.** Fix an ordinal $\alpha$. Ordinal addition is
specified by

$$\alpha+0=\alpha,$$

$$\alpha+(\beta+1)=(\alpha+\beta)+1,$$

and, for every nonzero limit ordinal $\lambda$,

$$\alpha+\lambda=\bigcup_{\xi<\lambda}(\alpha+\xi).$$

It is the second argument that controls the recursion. The successor
equation describes appending one point at the right end. The definition
does not permit interchanging the arguments; commutativity must not be
inferred from the familiar notation.
-/

/-- **Source:** Jech, Chapter 2, Definition 2.18, p.23.
**Definition:** Addition starts at the left argument, takes successors,
and unions earlier values at nonzero limits. **Rationale:** It measures
appending the right ordered length after the left. **Formalization:**
Uses the proved class recursion theorem on the original set universe. -/
noncomputable def ordinalAdd (a b : V) : V := arithmeticIterate a vsucc b

/-- **Source:** Jech, Chapter 2, Definition 2.18(i), p.23.
**Statement:** Adding zero on the right leaves the left argument unchanged.
**Proof:** The zero branch returns the initial value. **Formalization:**
The equation holds even before imposing ordinalhood on the left argument. -/
theorem ordinalAdd_zero (a : V) : ordinalAdd a empty = a :=
  arithmeticIterate_zero a vsucc

/-- **Source:** Jech, Chapter 2, Definition 2.18(ii), p.23.
**Statement:** Adding a successor takes the successor of the previous sum.
**Proof:** Apply the recursive successor equation. **Formalization:**
Successor is the existing set operation `vsucc`. -/
theorem ordinalAdd_succ (a : V) {b : V} (hb : IsOrdinal b) :
    ordinalAdd a (vsucc b) = vsucc (ordinalAdd a b) :=
  arithmeticIterate_succ a vsucc hb

/-- **Source:** Jech, Chapter 2, Definition 2.18(iii), p.23.
**Statement:** Addition is continuous in the right argument at a nonzero
limit. **Proof:** Apply the limit branch of recursion. **Formalization:**
The supremum is the union of an actual sequence range; zero is excluded. -/
theorem ordinalAdd_limit (a : V) {b : V} (hb : IsLimitOrdinal b)
    (hne : b ≠ empty) :
    ordinalAdd a b = sUnion (ran (graph b (ordinalAdd a))) :=
  arithmeticIterate_limit a vsucc hb hne

/-- **Source:** Jech, Chapter 2, Definition 2.18, p.23.
**Statement:** The sum of two ordinals is an ordinal. **Proof:** Induct
using the left ordinal at zero, successor closure, and unions at limits.
**Formalization:** Ordinal-valuedness is proved in the original set type. -/
theorem ordinal_add {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    IsOrdinal (ordinalAdd a b) :=
  ordinal_arithmeticIterate ha vsucc (fun _ hx => hx.succ) b hb

/-!
## Multiplication

**Definition 2.19.** Multiplication repeats the left-hand length:

$$\alpha\cdot0=0,$$

$$\alpha\cdot(\beta+1)=\alpha\cdot\beta+\alpha,$$

and, for every nonzero limit ordinal $\lambda$,

$$\alpha\cdot\lambda=\bigcup_{\xi<\lambda}\alpha\cdot\xi.$$

The successor step appends another copy of $\alpha$ after all earlier
copies. This order of addition is essential. When $\alpha=0$, every
product is zero. Consequently multiplication is strictly increasing in
the second argument only when the fixed left factor is positive.
-/

/-- **Source:** Jech, Chapter 2, Definition 2.19, p.23.
**Definition:** Multiplication starts at zero and repeatedly adds the fixed
left factor on the right, taking unions at nonzero limits. **Rationale:**
It counts copies of the left length. **Formalization:** The addition order
matches the book and is not reversed. -/
noncomputable def ordinalMul (a b : V) : V :=
  arithmeticIterate empty (fun x => ordinalAdd x a) b

/-- **Source:** Jech, Chapter 2, Definition 2.19(i), p.23.
**Statement:** Multiplication by zero on the right is zero. **Proof:**
The recursive initial value is zero. **Formalization:** An equality of sets. -/
theorem ordinalMul_zero (a : V) : ordinalMul a empty = empty :=
  arithmeticIterate_zero empty (fun x => ordinalAdd x a)

/-- **Source:** Jech, Chapter 2, Definition 2.19(ii), p.23.
**Statement:** Multiplication at a successor appends one further left factor.
**Proof:** Apply the recursive successor equation. **Formalization:**
The right side preserves the asymmetric order of ordinal addition. -/
theorem ordinalMul_succ (a : V) {b : V} (hb : IsOrdinal b) :
    ordinalMul a (vsucc b) = ordinalAdd (ordinalMul a b) a :=
  arithmeticIterate_succ empty (fun x => ordinalAdd x a) hb

/-- **Source:** Jech, Chapter 2, Definition 2.19(iii), p.23.
**Statement:** Multiplication is continuous in the right argument at a
nonzero limit. **Proof:** Apply the limit branch of recursion.
**Formalization:** Continuity holds also for zero left factor; strict
increase will require positivity separately. -/
theorem ordinalMul_limit (a : V) {b : V} (hb : IsLimitOrdinal b)
    (hne : b ≠ empty) :
    ordinalMul a b = sUnion (ran (graph b (ordinalMul a))) :=
  arithmeticIterate_limit empty (fun x => ordinalAdd x a) hb hne

/-- **Source:** Jech, Chapter 2, Definition 2.19, p.23.
**Statement:** The product of two ordinals is an ordinal. **Proof:**
Induct using ordinal addition at successors and unions at limits.
**Formalization:** Retains the same set universe throughout recursion. -/
theorem ordinal_mul {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    IsOrdinal (ordinalMul a b) :=
  ordinal_arithmeticIterate ordinal_empty (fun x => ordinalAdd x a)
    (fun _ hx => ordinal_add hx ha) b hb

/-!
## Exponentiation and the zero-base convention

**Definition 2.20.** For a nonzero ordinal $\alpha$, exponentiation is
specified by

$$\alpha^0=1,$$

$$\alpha^{\beta+1}=\alpha^\beta\cdot\alpha,$$

and, for every nonzero limit ordinal $\lambda$,

$$\alpha^\lambda=\bigcup_{\xi<\lambda}\alpha^\xi.$$

Here $1=0+1$. The zero base is assigned the conventional values
$0^0=1$ and $0^\beta=0$ when $\beta>0$. It needs a separate clause:
the union of *all* earlier powers at a nonzero limit would still include
$0^0=1$, and would therefore give an incorrect limit value. The printed
limit clause must be restricted to a nonzero base when adopting this
convention.

Strict increase in the exponent has a further restriction: the base must
be greater than one. Base one gives a constant sequence of ones, and the
zero base has just been handled separately. Continuity and strict
increase are therefore stated with their precise hypotheses, rather than
applying the book's blanket normality sentence to these exceptional bases.
-/

/-- **Source:** Jech, Chapter 2, Definition 2.20, p.23, with explicit
zero-base convention. **Definition:** Nonzero-base exponentiation starts
at one, multiplies by the base at successors, and unions earlier powers
at nonzero limits; zero to a positive exponent is zero. **Rationale:**
Separate zero so the earlier value `0^0 = 1` does not contaminate the limit
supremum. **Formalization:** Corrects the unqualified printed limit clause
at base zero while retaining all zero and successor equations. -/
noncomputable def ordinalPower (a b : V) : V := by
  classical
  exact if a = empty then (if b = empty then vsucc empty else empty)
    else arithmeticIterate (vsucc empty) (fun x => ordinalMul x a) b

/-- **Source:** Jech, Chapter 2, Definition 2.20(i), p.23.
**Statement:** Every base to exponent zero is one, including zero base.
**Proof:** Both defining base cases return one. **Formalization:**
One is represented by `vsucc empty`. -/
theorem ordinalPower_zero (a : V) : ordinalPower a empty = vsucc empty := by
  classical
  unfold ordinalPower
  by_cases ha : a = empty
  · rw [ite_eq_left ha, ite_eq_left rfl]
  · rw [ite_eq_right ha, arithmeticIterate_zero]

/-- **Source:** Jech, Chapter 2, Definition 2.20, p.23, zero-base convention.
**Statement:** Zero to a nonzero exponent is zero. **Proof:** Select the
nonzero-exponent branch. **Formalization:** Records the exceptional
convention alongside the positive-base limit clause. -/
theorem ordinalPower_zero_base {b : V} (hb : b ≠ empty) :
    ordinalPower (empty : V) b = empty := by
  unfold ordinalPower
  rw [ite_eq_left rfl, ite_eq_right hb]

/-- **Source:** Jech, Chapter 2, Definition 2.20(ii), p.23.
**Statement:** The power at a successor is the previous power times the
base on the right. **Proof:** Use the recursive successor equation; at
base zero both sides vanish. **Formalization:** Includes exponent zero
and base zero without exceptions. -/
theorem ordinalPower_succ (a : V) {b : V} (hb : IsOrdinal b) :
    ordinalPower a (vsucc b) = ordinalMul (ordinalPower a b) a := by
  classical
  by_cases ha : a = empty
  · subst a
    rw [ordinalPower_zero_base (vsucc_ne_empty b), ordinalMul_zero]
  · unfold ordinalPower
    rw [ite_eq_right ha, ite_eq_right ha, arithmeticIterate_succ _ _ hb]

/-- **Source:** Jech, Chapter 2, Definition 2.20(iii), p.23, with the
necessary nonzero-base qualification. **Statement:** At a nonzero limit,
a nonzero base raised to that limit is the supremum of its earlier powers.
**Proof:** Apply the recursive limit branch. **Formalization:** The
base-zero convention is not subjected to this all-earlier-values supremum. -/
theorem ordinalPower_limit {a b : V} (ha : a ≠ empty)
    (hb : IsLimitOrdinal b) (hne : b ≠ empty) :
    ordinalPower a b = sUnion (ran (graph b (ordinalPower a))) := by
  classical
  have he : ordinalPower a = arithmeticIterate (vsucc empty)
      (fun x => ordinalMul x a) := by
    funext x
    unfold ordinalPower
    rw [ite_eq_right ha]
  rw [he]
  exact arithmeticIterate_limit _ _ hb hne

/-- **Source:** Jech, Chapter 2, Definition 2.20, p.23.
**Statement:** An ordinal raised to an ordinal exponent is an ordinal.
**Proof:** Induct using ordinal multiplication for nonzero bases; for base
zero the result is zero or one. **Formalization:** Closure is proved in
the original set universe, including the exceptional base. -/
theorem ordinal_power {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    IsOrdinal (ordinalPower a b) := by
  classical
  unfold ordinalPower
  by_cases hae : a = empty
  · rw [ite_eq_left hae]
    by_cases hbe : b = empty
    · rw [ite_eq_left hbe]
      exact ordinal_empty.succ
    · rw [ite_eq_right hbe]
      exact ordinal_empty
  · rw [ite_eq_right hae]
    exact ordinal_arithmeticIterate ordinal_empty.succ
      (fun x => ordinalMul x a) (fun _ hx => ordinal_mul hx ha) b hb

/-!
## Why the defining clauses determine unique operations

The displayed equations are complete recursive specifications. Any other
assignment with the same initial value, the same successor step, and the
same unions at nonzero limits agrees with the constructed assignment at
every ordinal. This assertion concerns the ordinal inputs, where the
specification applies.

<details class="proof" markdown="1">
<summary>Proof of uniqueness</summary>

Induct on the argument. The initial-value equation gives equality at
zero. At a successor, equality at the predecessor and the common successor
rule give equality at the next stage. At a nonzero limit, the induction
hypothesis identifies the earlier graphs, so their ranges and their
unions agree. For exponentiation with base zero, the separately stated
zero-base convention already specifies every value.

</details>
-/

private theorem arithmeticIterate_unique (z : V) (step F : V → V)
    (hzero : F empty = z)
    (hsucc : ∀ b, IsOrdinal b → F (vsucc b) = step (F b))
    (hlimit : ∀ b, IsLimitOrdinal b → b ≠ empty →
      F b = sUnion (ran (graph b F))) :
    ∀ b, IsOrdinal b → F b = arithmeticIterate z step b := by
  apply transfinite_induction
  · rw [hzero, arithmeticIterate_zero]
  · intro b hb ih
    rw [hsucc b hb, arithmeticIterate_succ z step hb, ih]
  · intro b hb hne ih
    rw [hlimit b hb hne, arithmeticIterate_limit z step hb hne]
    exact congrArg (fun f => sUnion (ran f)) (graph_congr_on ih)

/-- **Source:** Jech, Chapter 2, Definition 2.18 and Theorem 2.15,
pp.22–23. **Statement:** The three addition clauses uniquely determine
addition on ordinal right arguments. **Proof:** Transfinite induction
identifies initial values, successor steps, and earlier graphs at limits.
**Formalization:** No values outside the ordinal domain are constrained. -/
theorem ordinalAdd_unique (a : V) (F : V → V) (hzero : F empty = a)
    (hsucc : ∀ b, IsOrdinal b → F (vsucc b) = vsucc (F b))
    (hlimit : ∀ b, IsLimitOrdinal b → b ≠ empty →
      F b = sUnion (ran (graph b F))) :
    ∀ b, IsOrdinal b → F b = ordinalAdd a b :=
  arithmeticIterate_unique a vsucc F hzero hsucc hlimit

/-- **Source:** Jech, Chapter 2, Definition 2.19 and Theorem 2.15,
pp.22–23. **Statement:** The three multiplication clauses uniquely
determine multiplication on ordinal right arguments. **Proof:** Apply
the uniqueness induction with the fixed successor step `x ↦ x + a`.
**Formalization:** Addition in the specification is the already verified
operation, so no circular definition is introduced. -/
theorem ordinalMul_unique (a : V) (F : V → V) (hzero : F empty = empty)
    (hsucc : ∀ b, IsOrdinal b → F (vsucc b) = ordinalAdd (F b) a)
    (hlimit : ∀ b, IsLimitOrdinal b → b ≠ empty →
      F b = sUnion (ran (graph b F))) :
    ∀ b, IsOrdinal b → F b = ordinalMul a b :=
  arithmeticIterate_unique empty (fun x => ordinalAdd x a) F hzero hsucc hlimit

/-- **Source:** Jech, Chapter 2, Definition 2.20 and Theorem 2.15,
pp.22–23, with the explicit zero-base convention.
**Statement:** The zero and successor clauses, positive-base limit clause,
and zero-base convention uniquely determine exponentiation on ordinals.
**Proof:** Use recursive uniqueness for nonzero bases and the explicit
convention for base zero. **Formalization:** The zero base is not subjected
to the invalid supremum of all earlier powers at a nonzero limit. -/
theorem ordinalPower_unique (a : V) (F : V → V)
    (hzero : F empty = vsucc empty)
    (hsucc : ∀ b, IsOrdinal b → F (vsucc b) = ordinalMul (F b) a)
    (hlimit : a ≠ empty → ∀ b, IsLimitOrdinal b → b ≠ empty →
      F b = sUnion (ran (graph b F)))
    (hbasezero : a = empty → ∀ b, IsOrdinal b → b ≠ empty → F b = empty) :
    ∀ b, IsOrdinal b → F b = ordinalPower a b := by
  classical
  by_cases hae : a = empty
  · intro b hb
    by_cases hbe : b = empty
    · subst b
      rw [hzero, ordinalPower_zero]
    · rw [hbasezero hae b hb hbe, hae, ordinalPower_zero_base hbe]
  · intro b hb
    unfold ordinalPower
    rw [ite_eq_right hae]
    exact arithmeticIterate_unique (vsucc empty) (fun x => ordinalMul x a)
      F hzero hsucc (hlimit hae) b hb

/-!
## Order properties and the role of the fixed argument

**Lemma 2.25(i).** If $\beta<\gamma$, then
$\alpha+\beta<\alpha+\gamma$.

An extra point at a successor stage makes the sum strictly larger. At a
limit stage, every earlier stage is followed by another stage still below
the limit, so every earlier sum belongs to a later one contributing to
the union. This proves strict increase throughout the right argument.

The corresponding non-strict assertion says that
$\beta\le\gamma$ implies $\alpha+\beta\le\alpha+\gamma$.
In particular, $\alpha\le\alpha+\beta$, with strict inequality when
$\beta>0$. These facts will also supply the strict successor growth of
multiplication with a positive left factor.

<details class="proof" markdown="1">
<summary>Proof of strict increase</summary>

Induct on $\gamma$. There is no comparison to check at zero. At
$\gamma=\delta+1$, an earlier $\beta$ is either $\delta$ itself or
is below it. In the first case the successor equation gives the result
directly; in the second, use the induction hypothesis and transitivity.
At a nonzero limit $\gamma$, the successor $\beta+1$ still lies below
$\gamma$. The value at $\beta$ belongs to the value at $\beta+1$,
which contributes to the union defining the value at $\gamma$.

This proof works for any ordinal-valued recursion whose successor steps
strictly increase and whose nonzero limit values are the unions of
earlier values. We use it again for multiplication and exponentiation
with the required positivity hypotheses.

</details>
-/

private theorem arithmeticIterate_strictMono (z : V) (step : V → V)
    (hord : ∀ b, IsOrdinal b → IsOrdinal (arithmeticIterate z step b))
    (hnext : ∀ b, IsOrdinal b →
      arithmeticIterate z step b ∈ˢ step (arithmeticIterate z step b)) :
    ∀ c, IsOrdinal c → ∀ b, b ∈ˢ c →
      arithmeticIterate z step b ∈ˢ arithmeticIterate z step c := by
  apply transfinite_induction
  · intro b hb
    exact (not_mem_empty b hb).elim
  · intro c hc ih b hb
    have hcnext : arithmeticIterate z step c ∈ˢ
        arithmeticIterate z step (vsucc c) := by
      rw [arithmeticIterate_succ z step hc]
      exact hnext c hc
    rcases mem_vsucc.mp hb with hb | rfl
    · exact (hord (vsucc c) hc.succ).transitive _ _ hcnext (ih b hb)
    · exact hcnext
  · intro c hc hne _ b hb
    rw [arithmeticIterate_limit z step hc hne]
    apply mem_union_range_graph.mpr
    refine ⟨vsucc b, hc.succ_mem hb, ?_⟩
    rw [arithmeticIterate_succ z step (hc.1.mem hb)]
    exact hnext b (hc.1.mem hb)

/-- **Source:** Jech, Chapter 2, Lemma 2.25(i), p.24.
**Statement:** Addition with a fixed ordinal on the left is strictly
increasing in the right argument. **Proof:** Induct on the larger right
argument, using strict successor growth and union at limits.
**Formalization:** Strict ordinal comparison is set membership. -/
theorem ordinalAdd_strictMono {a b c : V} (ha : IsOrdinal a)
    (hc : IsOrdinal c) (hbc : b ∈ˢ c) :
    ordinalAdd a b ∈ˢ ordinalAdd a c :=
  arithmeticIterate_strictMono a vsucc
    (fun _ hb => ordinal_add ha hb) (fun _ _ => self_mem_vsucc _) c hc b hbc

/-- **Source:** Jech, Chapter 2, Lemma 2.25(i), p.24, non-strict consequence.
**Statement:** Addition preserves inclusion of ordinal right arguments.
**Proof:** Such inclusion is equality or membership; apply equality or
strict increase accordingly. **Formalization:** Inclusion represents
non-strict ordinal comparison. -/
theorem ordinalAdd_mono_right {a b c : V} (ha : IsOrdinal a)
    (hb : IsOrdinal b) (hc : IsOrdinal c) (hbc : b ⊆ˢ c) :
    ordinalAdd a b ⊆ˢ ordinalAdd a c := by
  rcases (hb.subset_iff hc).mp hbc with rfl | hbc
  · exact fun _ hx => hx
  · exact (ordinal_add ha hc).subset_of_mem (ordinalAdd_strictMono ha hc hbc)

/-- **Source:** Jech, Chapter 2, arithmetic consequences of Definition 2.18
and Lemma 2.25(i), pp.23–24. **Statement:** A sum is at least its left
argument. **Proof:** Compare the right argument with zero.
**Formalization:** Non-strict comparison is set inclusion. -/
theorem ordinalAdd_left_subset {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    a ⊆ˢ ordinalAdd a b := by
  have h := ordinalAdd_mono_right ha ordinal_empty hb (empty_subset b)
  rw [ordinalAdd_zero] at h
  exact h

/-- **Source:** Jech, Chapter 2, arithmetic consequences of Lemma 2.25(i),
p.24. **Statement:** Adding a positive ordinal on the right strictly
increases an ordinal. **Proof:** Compare that argument with zero using
strict increase. **Formalization:** Positivity is inequality with empty. -/
theorem ordinalAdd_lt_of_ne_zero {a b : V} (ha : IsOrdinal a)
    (hb : IsOrdinal b) (hne : b ≠ empty) : a ∈ˢ ordinalAdd a b := by
  have h := ordinalAdd_strictMono ha hb (hb.zero_mem_iff.mpr hne)
  rw [ordinalAdd_zero] at h
  exact h

/-!
### Zero and one as left arguments

The recursive definitions immediately specify zero on the right. Their
familiar left-sided identities need proofs: $0+\beta=\beta$,
$0\cdot\beta=0$, and $1\cdot\beta=\beta$. Similarly,
$\alpha\cdot1=\alpha$ follows by taking one successor step from zero.

<details class="proof" markdown="1">
<summary>Proof of the basic identities</summary>

Induct on the right argument. The zero and successor cases are the
defining equations. At a nonzero limit, replace all earlier values by
their induction-hypothesis forms. The union of the earlier ordinals is
the limit itself; the union of any family of zero ordinals is zero.
The identity with right factor one is then one application of the
successor equation and $0+\alpha=\alpha$.

</details>
-/

/-- **Source:** Jech, Chapter 2, basic consequences of Definition 2.18,
p.23. **Statement:** Zero is a left identity for ordinal addition.
**Proof:** Transfinite induction, with the union characterization of a
limit in the limit case. **Formalization:** The limit argument compares
membership in the explicit earlier graph range. -/
theorem ordinalAdd_zero_left {b : V} (hb : IsOrdinal b) :
    ordinalAdd empty b = b := by
  apply transfinite_induction (fun b => ordinalAdd empty b = b) _ _ _ b hb
  · exact ordinalAdd_zero empty
  · intro c hc ih
    rw [ordinalAdd_succ _ hc, ih]
  · intro c hc hne ih
    rw [ordinalAdd_limit _ hc hne]
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨d, hd, hxd⟩ := mem_union_range_graph.mp hx
      rw [ih d hd] at hxd
      exact hc.1.transitive d x hd hxd
    · intro hx
      have hxU : x ∈ˢ sUnion c := (hc.1.limit_iff_union_eq.mp hc).symm ▸ hx
      obtain ⟨d, hd, hxd⟩ := mem_sUnion.mp hxU
      exact mem_union_range_graph.mpr ⟨d, hd, (ih d hd).symm ▸ hxd⟩

/-- **Source:** Jech, Chapter 2, basic consequences of Definition 2.19,
p.23. **Statement:** Zero is absorbing on the left for multiplication.
**Proof:** Induction gives only zero values at successors and limits.
**Formalization:** No positivity assumption is imposed on the right factor. -/
theorem ordinalMul_zero_left {b : V} (hb : IsOrdinal b) :
    ordinalMul empty b = empty := by
  apply transfinite_induction (fun b => ordinalMul empty b = empty) _ _ _ b hb
  · exact ordinalMul_zero empty
  · intro c hc ih
    rw [ordinalMul_succ _ hc, ordinalAdd_zero, ih]
  · intro c hc hne ih
    rw [ordinalMul_limit _ hc hne]
    apply eq_empty
    intro x hx
    obtain ⟨d, hd, hxd⟩ := mem_union_range_graph.mp hx
    rw [ih d hd] at hxd
    exact not_mem_empty x hxd

/-- **Source:** Jech, Chapter 2, basic consequences of Definition 2.19,
p.23. **Statement:** Multiplication by one on the right preserves an ordinal.
**Proof:** Take one successor step from zero and use the left identity
for addition. **Formalization:** One is `vsucc empty`. -/
theorem ordinalMul_one {a : V} (ha : IsOrdinal a) :
    ordinalMul a (vsucc empty) = a := by
  rw [ordinalMul_succ _ ordinal_empty, ordinalMul_zero, ordinalAdd_zero_left ha]

/-- **Source:** Jech, Chapter 2, basic consequences of Definition 2.18,
p.23. **Statement:** Adding one is taking the ordinal successor.
**Proof:** Apply the addition successor equation at zero.
**Formalization:** Connects the arithmetic operation to set successor. -/
theorem ordinalAdd_one (a : V) : ordinalAdd a (vsucc empty) = vsucc a := by
  rw [ordinalAdd_succ _ ordinal_empty, ordinalAdd_zero]

/-- **Source:** Jech, Chapter 2, basic consequences of Definition 2.19,
p.23. **Statement:** One is a left identity for ordinal multiplication.
**Proof:** Induct using addition by one and the union characterization of
a limit ordinal. **Formalization:** Treats one as the set successor of zero. -/
theorem ordinalMul_one_left {b : V} (hb : IsOrdinal b) :
    ordinalMul (vsucc empty) b = b := by
  apply transfinite_induction (fun b => ordinalMul (vsucc empty) b = b) _ _ _ b hb
  · exact ordinalMul_zero _
  · intro c hc ih
    rw [ordinalMul_succ _ hc, ordinalAdd_one, ih]
  · intro c hc hne ih
    rw [ordinalMul_limit _ hc hne]
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨d, hd, hxd⟩ := mem_union_range_graph.mp hx
      rw [ih d hd] at hxd
      exact hc.1.transitive d x hd hxd
    · intro hx
      have hxU : x ∈ˢ sUnion c := (hc.1.limit_iff_union_eq.mp hc).symm ▸ hx
      obtain ⟨d, hd, hxd⟩ := mem_sUnion.mp hxU
      exact mem_union_range_graph.mpr ⟨d, hd, (ih d hd).symm ▸ hxd⟩

/-!
**Lemma 2.25(iii).** If $\beta<\gamma$ and $\alpha>0$, then
$\alpha\cdot\beta<\alpha\cdot\gamma$.

Each successor step now appends the positive length $\alpha$, so it
strictly increases the previous product. The same induction used for
addition proves the result. The positivity premise cannot be dropped:
all products with zero on the left equal zero.
-/

/-- **Source:** Jech, Chapter 2, Lemma 2.25(iii), p.24.
**Statement:** Multiplication with a positive ordinal left factor is
strictly increasing in the right argument. **Proof:** Its successor step
adds a positive ordinal, and its limit step unions the earlier values.
**Formalization:** The necessary positivity premise is explicit. -/
theorem ordinalMul_strictMono {a b c : V} (ha : IsOrdinal a) (hne : a ≠ empty)
    (hc : IsOrdinal c) (hbc : b ∈ˢ c) : ordinalMul a b ∈ˢ ordinalMul a c :=
  arithmeticIterate_strictMono empty (fun x => ordinalAdd x a)
    (fun _ hb => ordinal_mul ha hb)
    (fun _ hb => ordinalAdd_lt_of_ne_zero (ordinal_mul ha hb) ha hne) c hc b hbc

/-- **Source:** Jech, Chapter 2, Lemma 2.25(iii), p.24, non-strict consequence.
**Statement:** Multiplication preserves inclusion of ordinal right factors.
**Proof:** For a zero left factor both sides are zero; otherwise use
strict increase or equality. **Formalization:** No positivity premise is
needed for this non-strict version. -/
theorem ordinalMul_mono_right {a b c : V} (ha : IsOrdinal a)
    (hb : IsOrdinal b) (hc : IsOrdinal c) (hbc : b ⊆ˢ c) :
    ordinalMul a b ⊆ˢ ordinalMul a c := by
  classical
  by_cases hae : a = empty
  · subst a
    rw [ordinalMul_zero_left hb, ordinalMul_zero_left hc]
    exact fun _ hx => hx
  · rcases (hb.subset_iff hc).mp hbc with rfl | hbc
    · exact fun _ hx => hx
    · exact (ordinal_mul ha hc).subset_of_mem (ordinalMul_strictMono ha hae hc hbc)

/-- **Source:** Jech, Chapter 2, Lemma 2.25(iii), p.24, positivity consequence.
**Statement:** The product of positive ordinals is positive.
**Proof:** Compare the right factor with zero under a positive left factor.
**Formalization:** Both positivity hypotheses are retained explicitly. -/
theorem ordinalMul_ne_zero {a b : V} (ha : IsOrdinal a) (hapos : a ≠ empty)
    (hb : IsOrdinal b) (hbpos : b ≠ empty) : ordinalMul a b ≠ empty := by
  have h := ordinalMul_strictMono ha hapos hb (hb.zero_mem_iff.mpr hbpos)
  rw [ordinalMul_zero] at h
  exact ne_empty_of_mem h

/-- **Source:** Jech, Chapter 2, Definition 2.20 and Lemma 2.25(v), pp.23–24.
**Statement:** Every ordinal power of a nonzero ordinal base is nonzero.
**Proof:** Induct using one at zero, positivity of products at successors,
and the earlier zeroth power at nonzero limits.
**Formalization:** Separates positivity from the stronger base-above-one
hypothesis needed for strict increase. -/
theorem ordinalPower_ne_zero {a b : V} (ha : IsOrdinal a) (hapos : a ≠ empty)
    (hb : IsOrdinal b) : ordinalPower a b ≠ empty := by
  apply transfinite_induction (fun b => ordinalPower a b ≠ empty) _ _ _ b hb
  · rw [ordinalPower_zero]
    exact vsucc_ne_empty empty
  · intro c hc ih
    rw [ordinalPower_succ a hc]
    exact ordinalMul_ne_zero (ordinal_power ha hc) ih ha hapos
  · intro c hc hne _
    apply ne_empty_of_mem (z := (empty : V))
    rw [ordinalPower_limit hapos hc hne]
    apply mem_union_range_graph.mpr
    refine ⟨empty, hc.1.zero_mem_iff.mpr hne, ?_⟩
    rw [ordinalPower_zero]
    exact self_mem_vsucc empty

/-!
**Lemma 2.25(v).** If $\beta<\gamma$ and $\alpha>1$, then
$\alpha^\beta<\alpha^\gamma$.

The earlier powers are positive. Multiplying a positive ordinal by a
factor greater than one gives a result strictly above multiplication by
one, hence strictly above the original ordinal. Successor powers therefore
strictly increase. The union argument at limits completes the proof.
-/

/-- **Source:** Jech, Chapter 2, Lemma 2.25(v), p.24.
**Statement:** Exponentiation is strictly increasing in its exponent when
the ordinal base is greater than one. **Proof:** Powers are positive, and
multiplication by a factor greater than one strictly exceeds multiplication
by one; apply the same successor-and-limit induction.
**Formalization:** The base-above-one premise is membership of `vsucc empty`. -/
theorem ordinalPower_strictMono {a b c : V} (ha : IsOrdinal a)
    (hone : vsucc empty ∈ˢ a) (hc : IsOrdinal c) (hbc : b ∈ˢ c) :
    ordinalPower a b ∈ˢ ordinalPower a c := by
  classical
  have hapos : a ≠ empty := ne_empty_of_mem hone
  have he : ordinalPower a = arithmeticIterate (vsucc empty)
      (fun x => ordinalMul x a) := by
    funext x
    unfold ordinalPower
    rw [ite_eq_right hapos]
  have hnext : ∀ d, IsOrdinal d → ordinalPower a d ∈ˢ ordinalMul (ordinalPower a d) a := by
    intro d hd
    have h := ordinalMul_strictMono (ordinal_power ha hd)
      (ordinalPower_ne_zero ha hapos hd) ha hone
    rw [ordinalMul_one (ordinal_power ha hd)] at h
    exact h
  rw [he] at hnext ⊢
  apply arithmeticIterate_strictMono _ _ _ hnext c hc b hbc
  intro d hd
  rw [← he]
  exact ordinal_power ha hd

/-!
### Comparing the left argument

Changing the left argument of addition has a weaker effect: if
$\alpha\le\beta$, then $\alpha+\gamma\le\beta+\gamma$.
This need not be strict. Later examples will show how a limit on the
right can absorb a smaller initial segment.

<details class="proof" markdown="1">
<summary>Proof</summary>

Induct on $\gamma$. The zero case is the given comparison. Successor
preserves inclusion between ordinals, so the successor equations carry
the induction hypothesis to the next stage. At a nonzero limit, every
earlier sum on the left is included in its corresponding sum on the
right; taking their unions preserves inclusion.

</details>
-/

private theorem ordinal_succ_mono {a b : V} (ha : IsOrdinal a)
    (hb : IsOrdinal b) (hab : a ⊆ˢ b) : vsucc a ⊆ˢ vsucc b := by
  apply hb.succ.succ_subset_iff.mpr
  rcases (ha.subset_iff hb).mp hab with rfl | hab
  · exact self_mem_vsucc a
  · exact mem_vsucc.mpr (Or.inl hab)

/-- **Source:** Jech, Chapter 2, arithmetic laws following Definition 2.18
and Lemma 2.25, pp.23–24. **Statement:** Addition is nondecreasing in the
left argument. **Proof:** Induct on the right argument, preserving
inclusion at successors and under unions.
**Formalization:** Only a non-strict conclusion is asserted. -/
theorem ordinalAdd_mono_left {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) : ordinalAdd a c ⊆ˢ ordinalAdd b c := by
  apply transfinite_induction (fun c => ordinalAdd a c ⊆ˢ ordinalAdd b c) _ _ _ c hc
  · rw [ordinalAdd_zero, ordinalAdd_zero]
    exact hab
  · intro d hd ih
    rw [ordinalAdd_succ _ hd, ordinalAdd_succ _ hd]
    exact ordinal_succ_mono (ordinal_add ha hd) (ordinal_add hb hd) ih
  · intro d hd hne ih
    rw [ordinalAdd_limit _ hd hne, ordinalAdd_limit _ hd hne]
    intro x hx
    obtain ⟨e, he, hxe⟩ := mem_union_range_graph.mp hx
    exact mem_union_range_graph.mpr ⟨e, he, ih e he x hxe⟩

/-- **Source:** Jech, Chapter 2, basic comparison properties of ordinal
addition, pp.23–24. **Statement:** A sum is at least its right argument.
**Proof:** Compare its left argument with zero and use the left identity.
**Formalization:** Together with `ordinalAdd_left_subset`, each summand
is included in the resulting ordinal. -/
theorem ordinalAdd_right_subset {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    b ⊆ˢ ordinalAdd a b := by
  have h := ordinalAdd_mono_left ordinal_empty ha hb (empty_subset a)
  rw [ordinalAdd_zero_left hb] at h
  exact h

/-!
## The intervals described by sums and products

Every point in the sum $\alpha+\beta$ has one of two descriptions:
it is already below $\alpha$, or it is $\alpha+\xi$ for a unique
$\xi<\beta$. In other words, the interval from $\alpha$ up to
$\alpha+\beta$ is enumerated by the sums $\alpha+\xi$.

This description makes the connection with ordered lengths precise. It
also gives an efficient route to the algebraic laws: a nested sum can be
analyzed by identifying which of its consecutive intervals contains a
point. The order and the locations of the intervals matter, but the way
we parenthesize their assembly does not.

<details class="proof" markdown="1">
<summary>Proof of the addition interval description</summary>

Induct on $\beta$. At zero only the original interval $\alpha$ remains.
A successor stage adds exactly one new point, namely $\alpha+\beta$.
At a nonzero limit, a point in the union comes from an earlier sum and
therefore has one of the asserted descriptions. Conversely, an original
point occurs already at stage zero. A point $\alpha+\xi$ occurs at
stage $\xi+1$, which is still below the limit.

</details>
-/

/-- **Source:** Jech, Chapter 2, interval interpretation of Definition 2.18
and the proof of Lemma 2.25(ii), pp.23–24. **Statement:** A member of a
sum is either below its left argument or is that left argument plus a
smaller right argument. **Proof:** Induct on the right argument, adding
one endpoint at successors and taking the union at limits.
**Formalization:** Gives a set-membership description used in the
geometric correspondence without assuming that correspondence. -/
theorem mem_ordinalAdd_iff {a b z : V} (_ha : IsOrdinal a) (hb : IsOrdinal b) :
    z ∈ˢ ordinalAdd a b ↔ z ∈ˢ a ∨ ∃ d, d ∈ˢ b ∧ z = ordinalAdd a d := by
  have hall : ∀ b, IsOrdinal b → ∀ z,
      z ∈ˢ ordinalAdd a b ↔ z ∈ˢ a ∨ ∃ d, d ∈ˢ b ∧ z = ordinalAdd a d := by
    apply transfinite_induction
    · intro z
      rw [ordinalAdd_zero]
      constructor
      · exact Or.inl
      · rintro (hz | ⟨d, hd, _⟩)
        · exact hz
        · exact (not_mem_empty d hd).elim
    · intro c hc ih z
      rw [ordinalAdd_succ _ hc, mem_vsucc]
      constructor
      · rintro (hz | hz)
        · rcases (ih z).mp hz with hz | ⟨d, hd, he⟩
          · exact Or.inl hz
          · exact Or.inr ⟨d, mem_vsucc.mpr (Or.inl hd), he⟩
        · exact Or.inr ⟨c, self_mem_vsucc c, hz⟩
      · rintro (hz | ⟨d, hd, he⟩)
        · exact Or.inl ((ih z).mpr (Or.inl hz))
        · rcases mem_vsucc.mp hd with hd | rfl
          · exact Or.inl ((ih z).mpr (Or.inr ⟨d, hd, he⟩))
          · exact Or.inr he
    · intro c hc hne ih z
      rw [ordinalAdd_limit _ hc hne]
      constructor
      · intro hz
        obtain ⟨d, hd, hzd⟩ := mem_union_range_graph.mp hz
        rcases (ih d hd z).mp hzd with hz | ⟨e, he, hze⟩
        · exact Or.inl hz
        · exact Or.inr ⟨e, hc.1.transitive d e hd he, hze⟩
      · rintro (hz | ⟨d, hd, rfl⟩)
        · apply mem_union_range_graph.mpr
          refine ⟨empty, hc.1.zero_mem_iff.mpr hne, ?_⟩
          rw [ordinalAdd_zero]
          exact hz
        · apply mem_union_range_graph.mpr
          refine ⟨vsucc d, hc.succ_mem hd, ?_⟩
          rw [ordinalAdd_succ _ (hc.1.mem hd)]
          exact self_mem_vsucc _
  exact hall b hb z

/-!
## Associativity of addition

**Lemma 2.21(i).** For all ordinals $\alpha,\beta,\gamma$,

$$\alpha+(\beta+\gamma)=(\alpha+\beta)+\gamma.$$

Associativity allows parentheses to be omitted in a sum of several
ordinals as long as the order of the summands is retained. It makes no
claim that the summands can be rearranged.

<details class="proof" markdown="1">
<summary>Proof</summary>

Induct on $\gamma$ and compare members of the two sides using the
interval description. A point on the left is either below $\alpha$,
has the form $\alpha+\xi$ with $\xi<\beta$, or has the form
$\alpha+(\beta+\eta)$ with $\eta<\gamma$. The first two cases
together describe the points below $\alpha+\beta$. In the third
case the induction hypothesis identifies the point with
$(\alpha+\beta)+\eta$. These are exactly the two kinds of points
in the interval description of the right side. Extensionality gives the
equality.

</details>
-/

/-- **Source:** Jech, Chapter 2, Lemma 2.21(i), p.23.
**Statement:** Ordinal addition is associative. **Proof:** Induct on the
last argument and compare the consecutive intervals on the two sides.
**Formalization:** Proves equality of the recursive set operations without
assuming a prior geometric order-type representation. -/
theorem ordinalAdd_assoc {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) :
    ordinalAdd a (ordinalAdd b c) = ordinalAdd (ordinalAdd a b) c := by
  apply ordinal_induction (fun c =>
    ordinalAdd a (ordinalAdd b c) = ordinalAdd (ordinalAdd a b) c) _ c hc
  intro c hc ih
  apply ext
  intro z
  rw [mem_ordinalAdd_iff ha (ordinal_add hb hc),
    mem_ordinalAdd_iff (ordinal_add ha hb) hc]
  constructor
  · rintro (hz | ⟨d, hd, rfl⟩)
    · exact Or.inl (ordinalAdd_left_subset ha hb z hz)
    · rcases (mem_ordinalAdd_iff hb hc).mp hd with hd | ⟨e, he, rfl⟩
      · exact Or.inl ((mem_ordinalAdd_iff ha hb).mpr (Or.inr ⟨d, hd, rfl⟩))
      · exact Or.inr ⟨e, he, ih e he⟩
  · rintro (hz | ⟨d, hd, rfl⟩)
    · rcases (mem_ordinalAdd_iff ha hb).mp hz with hz | ⟨e, he, rfl⟩
      · exact Or.inl hz
      · exact Or.inr ⟨e, ordinalAdd_left_subset hb hc e he, rfl⟩
    · exact Or.inr ⟨ordinalAdd b d, ordinalAdd_strictMono hb hc hd, (ih d hd).symm⟩

/-- **Source:** Jech, Chapter 2, Lemma 2.25(i)–(ii), p.24.
**Statement:** The same ordinal added on the left can be cancelled from
an equality of sums. **Proof:** Unequal right arguments are strictly
ordered, so their sums would be strictly ordered as well.
**Formalization:** This is cancellation of a common left summand only. -/
theorem ordinalAdd_left_cancel {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (he : ordinalAdd a b = ordinalAdd a c) : b = c := by
  rcases hb.trichotomy hc with hbc | hbc | hcb
  · have h := ordinalAdd_strictMono ha hc hbc
    rw [he] at h
    exact ((ordinal_add ha hc).not_mem_self h).elim
  · exact hbc
  · have h := ordinalAdd_strictMono ha hb hcb
    rw [he] at h
    exact ((ordinal_add ha hc).not_mem_self h).elim

/-!
## Subtraction on the right

**Lemma 2.25(ii).** If $\alpha<\beta$, there is a unique ordinal
$\delta$ such that $\alpha+\delta=\beta$.

The same conclusion holds when $\alpha=\beta$, with $\delta=0$.
Thus a smaller initial segment can be removed from an ordinal, leaving
a uniquely determined ordered length. The position of the unknown is
essential: this theorem solves $\alpha+\delta=\beta$.

<details class="proof" markdown="1">
<summary>Proof</summary>

The book identifies $\delta$ as the order type of the interval from
$\alpha$ to $\beta$. The interval description above gives an equivalent
direct proof from the recursion. Since $\beta\le\alpha+\beta$,
either $\beta=\alpha+\beta$ or $\beta$ is a member of
$\alpha+\beta$. The first case supplies $\delta=\beta$. In the
second case, the interval description says that $\beta<\alpha$ or
$\beta=\alpha+\delta$ for some $\delta<\beta$. The first alternative
contradicts $\alpha\le\beta$. Existence follows, and strict increase
in the right summand proves uniqueness.

</details>
-/

/-- **Source:** Jech, Chapter 2, Lemma 2.25(ii), p.24, including equality
of the two given ordinals. **Statement:** If `a` is included in `b`,
there is a unique ordinal `d` with `a + d = b`. **Proof:** Apply the
sum interval description to `b ≤ a + b`, then use strict increase for
uniqueness. **Formalization:** An equivalent recursive proof replaces
the book's appeal to the order type of the remaining interval. -/
theorem ordinalAdd_remainder {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hab : a ⊆ˢ b) :
    ∃ d, IsOrdinal d ∧ ordinalAdd a d = b ∧
      ∀ e, IsOrdinal e → ordinalAdd a e = b → e = d := by
  have hex : ∃ d, IsOrdinal d ∧ ordinalAdd a d = b := by
    rcases (hb.subset_iff (ordinal_add ha hb)).mp
        (ordinalAdd_right_subset ha hb) with he | hmem
    · exact ⟨b, hb, he.symm⟩
    · rcases (mem_ordinalAdd_iff ha hb).mp hmem with hba | ⟨d, hd, he⟩
      · exact (hb.not_mem_self (hab b hba)).elim
      · exact ⟨d, hb.mem hd, he.symm⟩
  obtain ⟨d, hd, he⟩ := hex
  refine ⟨d, hd, he, ?_⟩
  intro e heO heq
  exact ordinalAdd_left_cancel ha heO hd (heq.trans he.symm)

/-!
### The blocks in a product

Every point of $\alpha\cdot\beta$ lies in a block indexed by some
$\xi<\beta$. Within that block it has the form
$\alpha\cdot\xi+\rho$, where $\rho<\alpha$. Thus

$$z<\alpha\cdot\beta\quad\Longleftrightarrow\quad
\exists\xi<\beta\;\exists\rho<\alpha\;
z=\alpha\cdot\xi+\rho.$$

<details class="proof" markdown="1">
<summary>Proof of the block description</summary>

Induct on $\beta$. There are no blocks at zero. At a successor, the
equation $\alpha\cdot(\beta+1)=\alpha\cdot\beta+\alpha$
and the addition interval description add exactly the block indexed by
$\beta$. At a nonzero limit, each point comes from an earlier product.
Conversely, a proposed point in block $\xi$ occurs already in the product
with $\xi+1$ blocks, and $\xi+1$ is still below the limit.

</details>
-/

/-- **Source:** Jech, Chapter 2, block interpretation of Definition 2.19
and Lemma 2.25(iv), pp.23–24. **Statement:** A member of `a * b` has the
form `a * d + r` for `d ∈ b` and `r ∈ a`, and every such value is a member.
**Proof:** Induct on the right factor using the addition interval
description at successors and unions at limits. **Formalization:** The
recursive proof does not depend on the geometric product theorem. -/
theorem mem_ordinalMul_iff {a b z : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    z ∈ˢ ordinalMul a b ↔
      ∃ d, d ∈ˢ b ∧ ∃ r, r ∈ˢ a ∧ z = ordinalAdd (ordinalMul a d) r := by
  have hall : ∀ b, IsOrdinal b → ∀ z,
      z ∈ˢ ordinalMul a b ↔
        ∃ d, d ∈ˢ b ∧ ∃ r, r ∈ˢ a ∧ z = ordinalAdd (ordinalMul a d) r := by
    apply transfinite_induction
    · intro z
      rw [ordinalMul_zero]
      constructor
      · exact fun hz => (not_mem_empty z hz).elim
      · rintro ⟨d, hd, _⟩
        exact (not_mem_empty d hd).elim
    · intro c hc ih z
      rw [ordinalMul_succ _ hc, mem_ordinalAdd_iff (ordinal_mul ha hc) ha]
      constructor
      · rintro (hz | ⟨r, hr, he⟩)
        · obtain ⟨d, hd, r, hr, he⟩ := (ih z).mp hz
          exact ⟨d, mem_vsucc.mpr (Or.inl hd), r, hr, he⟩
        · exact ⟨c, self_mem_vsucc c, r, hr, he⟩
      · rintro ⟨d, hd, r, hr, he⟩
        rcases mem_vsucc.mp hd with hd | rfl
        · exact Or.inl ((ih z).mpr ⟨d, hd, r, hr, he⟩)
        · exact Or.inr ⟨r, hr, he⟩
    · intro c hc hne ih z
      rw [ordinalMul_limit _ hc hne]
      constructor
      · intro hz
        obtain ⟨d, hd, hzd⟩ := mem_union_range_graph.mp hz
        obtain ⟨e, he, r, hr, hze⟩ := (ih d hd z).mp hzd
        exact ⟨e, hc.1.transitive d e hd he, r, hr, hze⟩
      · rintro ⟨d, hd, r, hr, rfl⟩
        apply mem_union_range_graph.mpr
        refine ⟨vsucc d, hc.succ_mem hd, ?_⟩
        rw [ordinalMul_succ _ (hc.1.mem hd)]
        exact (mem_ordinalAdd_iff (ordinal_mul ha (hc.1.mem hd)) ha).mpr
          (Or.inr ⟨r, hr, rfl⟩)
  exact hall b hb z

/-!
## Exercise 2.8(i): multiplication distributes over a sum on the right

**Statement.** For all ordinals $\alpha,\beta,\gamma$, prove

$$\alpha\cdot(\beta+\gamma)
=\alpha\cdot\beta+\alpha\cdot\gamma.$$

<details class="proof" markdown="1">
<summary>Solution</summary>

Induct on $\gamma$ and use the block description. A block index below
$\beta+\gamma$ is either below $\beta$ or has the form
$\beta+\eta$ for $\eta<\gamma$. The first case gives a point below
$\alpha\cdot\beta$. In the second, the induction hypothesis and
addition associativity write a point as

$$\alpha\cdot(\beta+\eta)+\rho
=\alpha\cdot\beta+(\alpha\cdot\eta+\rho),$$

where $\rho<\alpha$. The term in the inner parentheses is exactly a
point of $\alpha\cdot\gamma$. These alternatives characterize the
sum on the right, and each construction reverses. Extensionality proves
the equality.

</details>
-/

/-- **Source:** Jech, Chapter 2, Exercise 2.8(i), p.26; also used in
Lemma 2.21(ii), p.23. **Statement:** Ordinal multiplication distributes
over addition in its right argument. **Proof:** Induct on the last
argument, decompose product blocks, and use addition associativity.
**Formalization:** This is the indicated one-sided distributive law. -/
theorem ordinalMul_add {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) :
    ordinalMul a (ordinalAdd b c) =
      ordinalAdd (ordinalMul a b) (ordinalMul a c) := by
  apply ordinal_induction (fun c => ordinalMul a (ordinalAdd b c) =
    ordinalAdd (ordinalMul a b) (ordinalMul a c)) _ c hc
  intro c hc ih
  apply ext
  intro z
  rw [mem_ordinalMul_iff ha (ordinal_add hb hc),
    mem_ordinalAdd_iff (ordinal_mul ha hb) (ordinal_mul ha hc)]
  constructor
  · rintro ⟨d, hd, r, hr, rfl⟩
    rcases (mem_ordinalAdd_iff hb hc).mp hd with hd | ⟨e, he, rfl⟩
    · exact Or.inl ((mem_ordinalMul_iff ha hb).mpr ⟨d, hd, r, hr, rfl⟩)
    · refine Or.inr ⟨ordinalAdd (ordinalMul a e) r,
        (mem_ordinalMul_iff ha hc).mpr ⟨e, he, r, hr, rfl⟩, ?_⟩
      rw [ih e he]
      exact (ordinalAdd_assoc (ordinal_mul ha hb)
        (ordinal_mul ha (hc.mem he)) (ha.mem hr)).symm
  · rintro (hz | ⟨d, hd, rfl⟩)
    · obtain ⟨e, he, r, hr, hze⟩ := (mem_ordinalMul_iff ha hb).mp hz
      exact ⟨e, ordinalAdd_left_subset hb hc e he, r, hr, hze⟩
    · obtain ⟨e, he, r, hr, rfl⟩ := (mem_ordinalMul_iff ha hc).mp hd
      refine ⟨ordinalAdd b e, ordinalAdd_strictMono hb hc he, r, hr, ?_⟩
      rw [ih e he]
      exact ordinalAdd_assoc (ordinal_mul ha hb)
        (ordinal_mul ha (hc.mem he)) (ha.mem hr)

/-!
## Associativity of multiplication

**Lemma 2.21(ii).** For all ordinals $\alpha,\beta,\gamma$,

$$\alpha\cdot(\beta\cdot\gamma)
=(\alpha\cdot\beta)\cdot\gamma.$$

The two expressions group the same nested blocks in different ways.
An inner block of length $\alpha$ sits inside a block made of $\beta$
such blocks, and there are $\gamma$ of the larger blocks.

<details class="proof" markdown="1">
<summary>Proof</summary>

Induct on $\gamma$. A point on the left has the form
$\alpha\cdot\xi+\sigma$, with $\xi<\beta\cdot\gamma$
and $\sigma<\alpha$. Write
$\xi=\beta\cdot\eta+\rho$, where $\eta<\gamma$ and
$\rho<\beta$. Distributivity, the induction hypothesis at $\eta$,
and addition associativity identify the point with

$$(\alpha\cdot\beta)\cdot\eta+
(\alpha\cdot\rho+\sigma).$$

The second summand belongs to $\alpha\cdot\beta$, so this is a
point in the right-hand product. Conversely, decompose a point in a
right-hand block in this way and reverse the equalities. The resulting
membership equivalence proves the two ordinal sets equal.

</details>
-/

/-- **Source:** Jech, Chapter 2, Lemma 2.21(ii), p.23.
**Statement:** Ordinal multiplication is associative. **Proof:** Induct
on the last factor, decompose nested blocks, and apply distributivity
and addition associativity. **Formalization:** No geometric order-type
representation or external ordinal implementation is assumed. -/
theorem ordinalMul_assoc {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) :
    ordinalMul a (ordinalMul b c) = ordinalMul (ordinalMul a b) c := by
  apply ordinal_induction (fun c =>
    ordinalMul a (ordinalMul b c) = ordinalMul (ordinalMul a b) c) _ c hc
  intro c hc ih
  apply ext
  intro z
  rw [mem_ordinalMul_iff ha (ordinal_mul hb hc),
    mem_ordinalMul_iff (ordinal_mul ha hb) hc]
  constructor
  · rintro ⟨d, hd, r, hr, rfl⟩
    obtain ⟨e, he, s, hs, rfl⟩ := (mem_ordinalMul_iff hb hc).mp hd
    refine ⟨e, he, ordinalAdd (ordinalMul a s) r,
      (mem_ordinalMul_iff ha hb).mpr ⟨s, hs, r, hr, rfl⟩, ?_⟩
    rw [ordinalMul_add ha (ordinal_mul hb (hc.mem he)) (hb.mem hs), ih e he]
    exact (ordinalAdd_assoc (ordinal_mul (ordinal_mul ha hb) (hc.mem he))
      (ordinal_mul ha (hb.mem hs)) (ha.mem hr)).symm
  · rintro ⟨d, hd, r, hr, rfl⟩
    obtain ⟨e, he, s, hs, rfl⟩ := (mem_ordinalMul_iff ha hb).mp hr
    refine ⟨ordinalAdd (ordinalMul b d) e,
      (mem_ordinalMul_iff hb hc).mpr ⟨d, hd, e, he, rfl⟩, s, hs, ?_⟩
    rw [ordinalMul_add ha (ordinal_mul hb (hc.mem hd)) (hb.mem he), ih d hd]
    exact ordinalAdd_assoc (ordinal_mul (ordinal_mul ha hb) (hc.mem hd))
      (ordinal_mul ha (hb.mem he)) (ha.mem hs)

/-- **Source:** Jech, Chapter 2, Exercise 2.10, p.26, multiplication part.
**Statement:** Multiplication is nondecreasing in its left argument.
**Proof:** Induct on the right argument, applying both monotonicity laws
for addition at successors and inclusion of unions at limits.
**Formalization:** The hypothesis and conclusion are non-strict inclusions,
which also cover the printed strict premise. -/
theorem ordinalMul_mono_left {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) : ordinalMul a c ⊆ˢ ordinalMul b c := by
  apply transfinite_induction (fun c => ordinalMul a c ⊆ˢ ordinalMul b c) _ _ _ c hc
  · rw [ordinalMul_zero, ordinalMul_zero]
    exact fun _ hx => hx
  · intro d hd ih
    rw [ordinalMul_succ _ hd, ordinalMul_succ _ hd]
    have h₁ := ordinalAdd_mono_left (ordinal_mul ha hd) (ordinal_mul hb hd) ha ih
    have h₂ := ordinalAdd_mono_right (ordinal_mul hb hd) ha hb hab
    exact fun x hx => h₂ x (h₁ x hx)
  · intro d hd hne ih
    rw [ordinalMul_limit _ hd hne, ordinalMul_limit _ hd hne]
    intro x hx
    obtain ⟨e, he, hxe⟩ := mem_union_range_graph.mp hx
    exact mem_union_range_graph.mpr ⟨e, he, ih e he x hxe⟩

/-- **Source:** Jech, Chapter 2, proof of Lemma 2.25(iv), p.24,
and Exercise 2.10, p.26. **Statement:** A positive left factor makes a
product at least its right factor. **Proof:** Compare the left factor
with one and use the left multiplicative identity.
**Formalization:** Provides an explicit bound for finding a quotient. -/
theorem ordinalMul_right_subset {a b : V} (ha : IsOrdinal a) (hapos : a ≠ empty)
    (hb : IsOrdinal b) : b ⊆ˢ ordinalMul a b := by
  have h := ordinalMul_mono_left ordinal_empty.succ ha hb
    (ha.succ_subset_iff.mpr (ha.zero_mem_iff.mpr hapos))
  rw [ordinalMul_one_left hb] at h
  exact h

/-- **Source:** Jech, Chapter 2, block ordering in Lemmas 2.24–2.25,
p.24. **Statement:** Every point in an earlier product block precedes
every point in a later block. **Proof:** The earlier point is below the
end of its block, which is at most the later block's start.
**Formalization:** Keeps the block indices and within-block coordinates
as explicit ordinal set parameters. -/
theorem ordinalMul_blocks_ordered {a b c r s : V} (ha : IsOrdinal a)
    (hb : IsOrdinal b) (hc : IsOrdinal c) (hbc : b ∈ˢ c)
    (hr : r ∈ˢ a) (hs : s ∈ˢ a) :
    ordinalAdd (ordinalMul a b) r ∈ˢ ordinalAdd (ordinalMul a c) s := by
  have h := ordinalAdd_strictMono (ordinal_mul ha hb) ha hr
  rw [← ordinalMul_succ a hb] at h
  have hbound := ordinalMul_mono_right ha hb.succ hc (hc.succ_subset_iff.mpr hbc)
  exact ordinalAdd_left_subset (ordinal_mul ha hc) (ha.mem hs) _ (hbound _ h)

/-!
## Quotients and remainders

**Lemma 2.25(iv).** If $\alpha>0$, then for every ordinal $\gamma$
there are unique ordinals $\beta$ and $\rho$ such that

$$\gamma=\alpha\cdot\beta+\rho,\qquad \rho<\alpha.$$

The quotient selects a block of length $\alpha$ and the remainder
selects a position within that block. This is ordinal division with the
divisor on the left. The statement includes $\gamma=0$, with quotient
and remainder both zero.

<details class="proof" markdown="1">
<summary>Proof</summary>

Since $1\le\alpha$, monotonicity in the left factor gives
$\gamma\le\alpha\cdot\gamma$. If equality holds, choose quotient
$\gamma$ and remainder zero. Otherwise $\gamma$ belongs to the product
$\alpha\cdot\gamma$, and its block description supplies a quotient
$\beta<\gamma$ and remainder $\rho<\alpha$.

For uniqueness, two different quotients select different blocks. Every
point of the earlier block lies below the beginning of the later block,
so they cannot name the same ordinal. Once the quotients agree, cancel
the common left summand $\alpha\cdot\beta$ to identify the remainders.
This is equivalent to choosing the greatest $\beta$ for which
$\alpha\cdot\beta\le\gamma$, as in the book.

</details>
-/

/-- **Source:** Jech, Chapter 2, uniqueness in Lemma 2.25(iv), p.24.
**Statement:** Two quotient-remainder representations with remainders
below the divisor have identical quotients and remainders.
**Proof:** Different quotients lie in strictly ordered blocks; equal
quotients allow additive cancellation. **Formalization:** Remainder
membership supplies its ordinalhood and already excludes a zero divisor. -/
theorem ordinal_division_unique {a b c r s : V} (ha : IsOrdinal a)
    (hb : IsOrdinal b) (hc : IsOrdinal c) (hr : r ∈ˢ a) (hs : s ∈ˢ a)
    (he : ordinalAdd (ordinalMul a b) r = ordinalAdd (ordinalMul a c) s) :
    b = c ∧ r = s := by
  have hbc : b = c := by
    rcases hb.trichotomy hc with hbc | hbc | hcb
    · have h := ordinalMul_blocks_ordered ha hb hc hbc hr hs
      rw [he] at h
      exact ((ordinal_add (ordinal_mul ha hc) (ha.mem hs)).not_mem_self h).elim
    · exact hbc
    · have h := ordinalMul_blocks_ordered ha hc hb hcb hs hr
      rw [he] at h
      exact ((ordinal_add (ordinal_mul ha hc) (ha.mem hs)).not_mem_self h).elim
  subst c
  exact ⟨rfl, ordinalAdd_left_cancel (ordinal_mul ha hb) (ha.mem hr) (ha.mem hs) he⟩

/-- **Source:** Jech, Chapter 2, Lemma 2.25(iv), p.24.
**Statement:** Division by a positive ordinal on the left gives a unique
ordinal quotient and a unique remainder below that divisor.
**Proof:** Compare the dividend with the product whose right factor is
the dividend, use the block description for existence, and use disjointness
of blocks for uniqueness. **Formalization:** Both witnesses are actual
sets; the remainder's membership implies its ordinalhood. -/
theorem ordinal_division {a g : V} (ha : IsOrdinal a) (hapos : a ≠ empty)
    (hg : IsOrdinal g) :
    ∃ b r, IsOrdinal b ∧ r ∈ˢ a ∧ g = ordinalAdd (ordinalMul a b) r ∧
      ∀ c s, IsOrdinal c → s ∈ˢ a → g = ordinalAdd (ordinalMul a c) s →
        c = b ∧ s = r := by
  have hex : ∃ b r, IsOrdinal b ∧ r ∈ˢ a ∧
      g = ordinalAdd (ordinalMul a b) r := by
    rcases (hg.subset_iff (ordinal_mul ha hg)).mp
        (ordinalMul_right_subset ha hapos hg) with he | hmem
    · refine ⟨g, empty, hg, ha.zero_mem_iff.mpr hapos, ?_⟩
      rw [ordinalAdd_zero]
      exact he
    · obtain ⟨b, hb, r, hr, he⟩ := (mem_ordinalMul_iff ha hg).mp hmem
      exact ⟨b, r, hg.mem hb, hr, he⟩
  obtain ⟨b, r, hb, hr, he⟩ := hex
  refine ⟨b, r, hb, hr, he, ?_⟩
  intro c s hc hs hgs
  exact ordinal_division_unique ha hc hb hs hr (hgs.symm.trans he)

/-!
## Normality with the correct hypotheses

The defining limit equations and the strict-increase theorems now give
the precise normality assertions:

* $\beta\mapsto\alpha+\beta$ is normal for every ordinal $\alpha$;
* $\beta\mapsto\alpha\cdot\beta$ is normal when $\alpha>0$;
* $\beta\mapsto\alpha^\beta$ is normal when $\alpha>1$.

In particular, $\beta\mapsto\omega^\beta$ is normal. The general
extensivity theorem for normal functions gives
$\beta\le\omega^\beta$. Its successor equation is
$\omega^{\beta+1}=\omega^\beta\cdot\omega$. These facts will
control the exponents and finite coefficients in Cantor normal form.
-/

/-- **Source:** Jech, Chapter 2, normality following Definitions 2.18–2.20,
p.23. **Statement:** Addition by a fixed left ordinal is a normal function.
**Proof:** Combine ordinal-valuedness, strict increase, and the defining
limit equation. **Formalization:** Converts the graph-range union to the
image union used in the normal-function API. -/
theorem ordinalAdd_normal {a : V} (ha : IsOrdinal a) :
    IsNormalOrdinalFunction (ordinalAdd a) := by
  refine ⟨fun _ hb => ordinal_add ha hb, fun _ hc hbc =>
    ordinalAdd_strictMono ha hc hbc, ?_⟩
  intro b hb hne
  rw [ordinalAdd_limit a hb hne, ran_graph_eq_image]

/-- **Source:** Jech, Chapter 2, normality following Definition 2.19,
p.23, with the positivity qualification in Lemma 2.25(iii), p.24.
**Statement:** Multiplication by a fixed positive left ordinal is normal.
**Proof:** Combine its three proved normality conditions.
**Formalization:** The zero left factor is correctly excluded. -/
theorem ordinalMul_normal {a : V} (ha : IsOrdinal a) (hapos : a ≠ empty) :
    IsNormalOrdinalFunction (ordinalMul a) := by
  refine ⟨fun _ hb => ordinal_mul ha hb, fun _ hc hbc =>
    ordinalMul_strictMono ha hapos hc hbc, ?_⟩
  intro b hb hne
  rw [ordinalMul_limit a hb hne, ran_graph_eq_image]

/-- **Source:** Jech, Chapter 2, normality following Definition 2.20,
p.23, with the base restriction in Lemma 2.25(v), p.24.
**Statement:** Exponentiation with a fixed ordinal base greater than one
is normal. **Proof:** Combine ordinal-valuedness, strict increase, and
positive-base continuity. **Formalization:** Excludes both exceptional
bases zero and one. -/
theorem ordinalPower_normal {a : V} (ha : IsOrdinal a)
    (hone : vsucc empty ∈ˢ a) : IsNormalOrdinalFunction (ordinalPower a) := by
  refine ⟨fun _ hb => ordinal_power ha hb, fun _ hc hbc =>
    ordinalPower_strictMono ha hone hc hbc, ?_⟩
  intro b hb hne
  rw [ordinalPower_limit (ne_empty_of_mem hone) hb hne, ran_graph_eq_image]

/-- **Source:** Jech, Chapter 2, Definition 2.20 and Theorem 2.26,
pp.23–24. **Statement:** Exponentiation with base omega is normal.
**Proof:** Omega is an ordinal containing one, so apply the general
normality theorem. **Formalization:** Uses the existing internal omega. -/
theorem omegaPower_normal : IsNormalOrdinalFunction (ordinalPower (omega : V)) :=
  ordinalPower_normal ordinal_omega (vsucc_mem_omega empty_mem_omega)

/-- **Source:** Jech, Chapter 2, exponent bound in Theorem 2.26, p.24.
**Statement:** Every ordinal is included in its corresponding omega power.
**Proof:** Apply extensivity of a normal function to omega exponentiation.
**Formalization:** Both the exponent and power are internal ordinal sets. -/
theorem omegaPower_extensive {a : V} (ha : IsOrdinal a) :
    a ⊆ˢ ordinalPower omega a := omegaPower_normal.extensive ha

/-- **Source:** Jech, Chapter 2, Definition 2.20(ii) and proof of
Theorem 2.26, pp.23–24. **Statement:** Multiplying an omega power on the
right by omega gives the next omega power. **Proof:** This is precisely
the exponentiation successor equation. **Formalization:** Oriented for
bounding coefficients in the normal-form proof. -/
theorem omegaPower_mul_omega {a : V} (ha : IsOrdinal a) :
    ordinalMul (ordinalPower omega a) omega = ordinalPower omega (vsucc a) :=
  (ordinalPower_succ omega ha).symm

/-!
### Finite coefficients and closure below an omega power

The sum of two finite ordinals is finite, as is their product. These
facts follow by ordinary induction because the recursive arithmetic
equations agree with the finite successor steps.

The next property is more distinctive. If $x,y<\omega^\beta$, then
$x+y<\omega^\beta$. Thus adding two shorter lengths cannot reach an
omega power. The assertion also holds for $\beta=0$, where the only
smaller ordinal is zero. For positive exponents it is the central
closure property behind additive indecomposability.

<details class="proof" markdown="1">
<summary>Proof of closure below omega powers</summary>

First observe that for any positive ordinal $p$, the ordinal $p\cdot\omega$
is closed under addition of smaller ordinals. Each such ordinal lies in
one of its finitely indexed blocks, hence below $p\cdot(n+1)$ for a
natural number $n$. If $x<p\cdot(n+1)$ and $y<p\cdot(m+1)$,
monotonicity and distributivity give

$$x+y\le p\cdot((n+1)+(m+1))<p\cdot\omega.$$

The last strict inequality holds because the sum of the two finite
indices is finite.

Now induct on $\beta$. At zero, both summands are zero. At a successor,
write $\omega^{\beta+1}=\omega^\beta\cdot\omega$ and use the
preceding observation. At a nonzero limit, each summand belongs to an
earlier omega power. The larger of those two exponents provides one
earlier power containing both summands. Apply the induction hypothesis
there, then use its inclusion in the limit power.

</details>
-/

/-- **Source:** Jech, Chapter 2, finite ordinal arithmetic used in
Theorem 2.26, pp.23–24. **Statement:** The ordinal sum of two natural
numbers is a natural number. **Proof:** Ordinary induction on the second
argument uses zero and successor closure of omega.
**Formalization:** Naturals remain members of the internal omega. -/
theorem ordinalAdd_mem_omega {a b : V} (ha : a ∈ˢ (omega : V))
    (hb : b ∈ˢ (omega : V)) : ordinalAdd a b ∈ˢ (omega : V) := by
  apply natural_induction (fun b => ordinalAdd a b ∈ˢ (omega : V)) _ _ hb
  · rw [ordinalAdd_zero]
    exact ha
  · intro c hc ih
    rw [ordinalAdd_succ a (ordinal_natural hc)]
    exact vsucc_mem_omega ih

/-- **Source:** Jech, Chapter 2, finite ordinal arithmetic used in
Theorem 2.26, pp.23–24. **Statement:** The ordinal product of two natural
numbers is a natural number. **Proof:** Ordinary induction reduces the
successor step to the already proved closure under addition.
**Formalization:** Uses internal ordinal multiplication and omega. -/
theorem ordinalMul_mem_omega {a b : V} (ha : a ∈ˢ (omega : V))
    (hb : b ∈ˢ (omega : V)) : ordinalMul a b ∈ˢ (omega : V) := by
  apply natural_induction (fun b => ordinalMul a b ∈ˢ (omega : V)) _ _ hb
  · rw [ordinalMul_zero]
    exact empty_mem_omega
  · intro c hc ih
    rw [ordinalMul_succ a (ordinal_natural hc)]
    exact ordinalAdd_mem_omega ih ha

private theorem ordinal_mem_of_subset_of_mem {a b c : V}
    (ha : IsOrdinal a) (hb : IsOrdinal b) (hc : IsOrdinal c)
    (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with rfl | hab
  · exact hbc
  · exact hc.transitive _ _ hbc hab

/-- **Source:** Jech, Chapter 2, block reasoning supporting Theorem 2.26
and Exercise 2.13, pp.24,26. **Statement:** The ordinal `a * omega` for
positive `a` is closed under sums of two smaller ordinals.
**Proof:** Bound the two ordinals by finite block endpoints, add these
bounds, and combine the endpoints by distributivity.
**Formalization:** The finite indices and their arithmetic are internal. -/
theorem ordinalMul_omega_add_closed {a x y : V} (ha : IsOrdinal a)
    (hapos : a ≠ empty) (hx : x ∈ˢ ordinalMul a omega)
    (hy : y ∈ˢ ordinalMul a omega) :
    ordinalAdd x y ∈ˢ ordinalMul a omega := by
  have hP := ordinal_mul ha ordinal_omega
  have hxO := hP.mem hx
  have hyO := hP.mem hy
  obtain ⟨n, hn, r, hr, hxe⟩ := (mem_ordinalMul_iff ha ordinal_omega).mp hx
  obtain ⟨m, hm, s, hs, hye⟩ := (mem_ordinalMul_iff ha ordinal_omega).mp hy
  have hnS := vsucc_mem_omega hn
  have hmS := vsucc_mem_omega hm
  have hnO := ordinal_natural hn
  have hmO := ordinal_natural hm
  have hxn : x ∈ˢ ordinalMul a (vsucc n) := by
    rw [hxe, ordinalMul_succ a hnO]
    exact ordinalAdd_strictMono (ordinal_mul ha hnO) ha hr
  have hym : y ∈ˢ ordinalMul a (vsucc m) := by
    rw [hye, ordinalMul_succ a hmO]
    exact ordinalAdd_strictMono (ordinal_mul ha hmO) ha hs
  have hN := ordinal_mul ha hnO.succ
  have hM := ordinal_mul ha hmO.succ
  have h₁ := ordinalAdd_mono_left hxO hN hyO (hN.subset_of_mem hxn)
  have h₂ := ordinalAdd_mono_right hN hyO hM (hM.subset_of_mem hym)
  have hbound : ordinalAdd x y ⊆ˢ
      ordinalMul a (ordinalAdd (vsucc n) (vsucc m)) := by
    rw [ordinalMul_add ha hnO.succ hmO.succ]
    exact fun z hz => h₂ z (h₁ z hz)
  have hindex := ordinalAdd_mem_omega hnS hmS
  exact ordinal_mem_of_subset_of_mem (ordinal_add hxO hyO)
    (ordinal_mul ha (ordinal_natural hindex)) hP hbound
    (ordinalMul_strictMono ha hapos ordinal_omega hindex)

/-- **Source:** Jech, Chapter 2, Theorem 2.26 and Exercise 2.13,
pp.24,26. **Statement:** A sum of two ordinals below an omega power remains
strictly below that omega power. **Proof:** Induct on the exponent; use
finite block bounds at successors and a common earlier power at limits.
**Formalization:** Includes exponent zero and supplies the precise
additive-closure property needed for normal forms. -/
theorem omegaPower_add_closed {a x y : V} (ha : IsOrdinal a)
    (hx : x ∈ˢ ordinalPower omega a) (hy : y ∈ˢ ordinalPower omega a) :
    ordinalAdd x y ∈ˢ ordinalPower omega a := by
  have hall : ∀ a : V, IsOrdinal a → ∀ x y,
      x ∈ˢ ordinalPower omega a → y ∈ˢ ordinalPower omega a →
      ordinalAdd x y ∈ˢ ordinalPower omega a := by
    apply transfinite_induction
    · intro x y hx hy
      rw [ordinalPower_zero] at hx hy ⊢
      have hxe : x = empty := (mem_vsucc.mp hx).resolve_left (not_mem_empty x)
      have hye : y = empty := (mem_vsucc.mp hy).resolve_left (not_mem_empty y)
      rw [hxe, hye, ordinalAdd_zero]
      exact self_mem_vsucc empty
    · intro b hb _ x y hx hy
      rw [ordinalPower_succ omega hb] at hx hy ⊢
      exact ordinalMul_omega_add_closed (ordinal_power ordinal_omega hb)
        (ordinalPower_ne_zero ordinal_omega omega_ne_zero hb) hx hy
    · intro b hb hne ih x y hx hy
      rw [ordinalPower_limit omega_ne_zero hb hne] at hx hy
      obtain ⟨c, hc, hxc⟩ := mem_union_range_graph.mp hx
      obtain ⟨d, hd, hyd⟩ := mem_union_range_graph.mp hy
      have hP := ordinal_power ordinal_omega hb.1
      rcases (hb.1.mem hc).subset_total (hb.1.mem hd) with hcd | hdc
      · have hxc' := omegaPower_normal.monotone (hb.1.mem hc) (hb.1.mem hd) hcd x hxc
        exact hP.transitive _ _ (omegaPower_normal.strict (hb.1.mem hd) hb.1 hd)
          (ih d hd x y hxc' hyd)
      · have hyd' := omegaPower_normal.monotone (hb.1.mem hd) (hb.1.mem hc) hdc y hyd
        exact hP.transitive _ _ (omegaPower_normal.strict (hb.1.mem hc) hb.1 hc)
          (ih c hc x y hxc hyd')
  exact hall a ha x y hx hy

end Jech.Chapter02
