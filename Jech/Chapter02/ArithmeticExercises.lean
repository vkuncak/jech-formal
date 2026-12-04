import Jech.Chapter02.Arithmetic

/-!
# Further arithmetic laws and examples

## Passing a normal function through a limit

The remaining arithmetic laws involve a recursion inside another
operation. At a limit stage, one must justify that the outer operation
preserves the supremum of the inner values. Normality supplies exactly
this mechanism. A normal function maps a nonzero limit to a nonzero
limit, and the composition of two normal functions is normal.

<details class="proof" markdown="1">
<summary>Proof of the composition principle</summary>

Let $F$ and $G$ be normal and let $\lambda$ be a nonzero limit.
Every value $G(\xi)$ with $\xi<\lambda$ lies strictly below
$G(\lambda)$, and their supremum is $G(\lambda)$. A supremum with
all its contributing ordinals strictly below it is a limit. It is
nonzero because $\lambda\le G(\lambda)$.

Continuity of $F$ expresses $F(G(\lambda))$ as the supremum of
$F(\eta)$ for $\eta<G(\lambda)$. Every such $\eta$ is below some
$G(\xi)$, by continuity of $G$. Monotonicity of $F$ therefore lets
us replace the full indexing set by the cofinal values $G(\xi)$.
This gives the supremum of $F(G(\xi))$ for $\xi<\lambda$, which
is the required continuity of the composition. Ordinal-valuedness and
strict increase are immediate from the same properties of both functions.

</details>
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

private theorem mem_sup_image {A z : V} {F : V → V} :
    z ∈ˢ sUnion (image F A) ↔ ∃ a, a ∈ˢ A ∧ z ∈ˢ F a := by
  constructor
  · intro hz
    obtain ⟨b, hb, hzb⟩ := mem_sUnion.mp hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    exact ⟨a, ha, hzb⟩
  · rintro ⟨a, ha, hz⟩
    exact mem_sUnion.mpr ⟨F a, mem_image.mpr ⟨a, ha, rfl⟩, hz⟩

/-- **Source:** Jech, Chapter 2, Definition 2.17 and the limit reasoning
in Exercise 2.8, pp.23,26. **Statement:** A normal ordinal function maps
a nonzero limit ordinal to a limit ordinal.
**Proof:** Its value is the supremum of a sequence of ordinals, all
strictly below that supremum. **Formalization:** Uses the proved internal
sequence-supremum criterion, not a separate topology on ordinals. -/
theorem IsNormalOrdinalFunction.map_limit {F : V → V}
    (hF : IsNormalOrdinalFunction F) {a : V} (ha : IsLimitOrdinal a)
    (hne : a ≠ empty) : IsLimitOrdinal (F a) := by
  have he : F a = sequenceSup (graph a F) := by
    rw [sequenceSup_graph]
    exact hF.continuous a ha hne
  rw [he]
  apply sequenceSup_limit_of_terms_below (graph_isFunction a F)
  · intro b hb
    have hbA : b ∈ˢ a := dom_graph a F ▸ hb
    rw [value_graph_on a F hbA]
    exact hF.ordinal b (ha.1.mem hbA)
  · intro b hb
    have hbA : b ∈ˢ a := dom_graph a F ▸ hb
    rw [value_graph_on a F hbA, ← he]
    exact hF.strict (ha.1.mem hbA) ha.1 hbA

/-- **Source:** Jech, Chapter 2, normal functions and arithmetic limits,
pp.23,26. **Statement:** A normal function sends a nonzero ordinal to a
nonzero ordinal. **Proof:** Extensivity includes the positive input in
the output. **Formalization:** Positivity is inequality with empty. -/
theorem IsNormalOrdinalFunction.map_ne_zero {F : V → V}
    (hF : IsNormalOrdinalFunction F) {a : V} (ha : IsOrdinal a)
    (hne : a ≠ empty) : F a ≠ empty :=
  ne_empty_of_mem (hF.extensive ha empty (ha.zero_mem_iff.mpr hne))

/-- **Source:** Jech, Chapter 2, Definition 2.17 and Exercise 2.8,
pp.23,26. **Statement:** The composition of two normal ordinal functions
is normal. **Proof:** Strictness composes; for continuity the inner values
are cofinal in their limit value, allowing the outer supremum to use
those values as indices. **Formalization:** The class assignments remain
external, with every indexed image an internal set. -/
theorem IsNormalOrdinalFunction.comp {F G : V → V}
    (hF : IsNormalOrdinalFunction F) (hG : IsNormalOrdinalFunction G) :
    IsNormalOrdinalFunction (fun a => F (G a)) := by
  refine ⟨fun a ha => hF.ordinal _ (hG.ordinal a ha), ?_, ?_⟩
  · intro a b ha hb hab
    exact hF.strict (hG.ordinal a ha) (hG.ordinal b hb) (hG.strict ha hb hab)
  · intro a ha hne
    rw [hF.continuous (G a) (hG.map_limit ha hne) (hG.map_ne_zero ha.1 hne)]
    apply ext
    intro z
    constructor
    · intro hz
      obtain ⟨b, hb, hzb⟩ := mem_sup_image.mp hz
      have hb' := hb
      rw [hG.continuous a ha hne] at hb'
      obtain ⟨c, hc, hbc⟩ := mem_sup_image.mp hb'
      have hFc := hF.ordinal _ (hG.ordinal c (ha.1.mem hc))
      have hcmp := hF.strict ((hG.ordinal a ha.1).mem hb)
        (hG.ordinal c (ha.1.mem hc)) hbc
      exact mem_sup_image.mpr ⟨c, hc, hFc.transitive _ _ hcmp hzb⟩
    · intro hz
      obtain ⟨b, hb, hzb⟩ := mem_sup_image.mp hz
      exact mem_sup_image.mpr ⟨G b, hG.strict (ha.1.mem hb) ha.1 hb, hzb⟩

/-!
## The exceptional bases zero and one

The exponent laws below include both exceptional bases. Base zero has
already been specified by $0^0=1$ and $0^\beta=0$ for $\beta>0$.
Base one satisfies $1^\beta=1$ for every ordinal $\beta$. It is
constant and therefore does not meet the strict-increase condition in
normality. We prove its value directly before applying normality to
bases greater than one.

<details class="proof" markdown="1">
<summary>Proof for base one</summary>

Induct on the exponent. The zeroth power is one. At a successor,
multiplication by one changes nothing. At a nonzero limit, every earlier
power is one and at least one earlier index exists, so their supremum
is one again. The identity $\alpha^1=\alpha$ follows from a single
successor step starting at one.

</details>
-/

/-- **Source:** Jech, Chapter 2, Definition 2.20 and Exercise 2.8,
pp.23,26. **Statement:** One to any ordinal exponent is one.
**Proof:** Induct using the multiplicative identity and the supremum of
a nonempty constant sequence. **Formalization:** Treats the non-normal
base-one case explicitly. -/
theorem ordinalPower_one_left {b : V} (hb : IsOrdinal b) :
    ordinalPower (vsucc empty) b = vsucc empty := by
  apply transfinite_induction
    (fun b => ordinalPower (vsucc empty) b = vsucc empty) _ _ _ b hb
  · exact ordinalPower_zero _
  · intro c hc ih
    rw [ordinalPower_succ _ hc, ordinalMul_one (ordinal_power ordinal_empty.succ hc), ih]
  · intro c hc hne ih
    rw [ordinalPower_limit (vsucc_ne_empty empty) hc hne, ran_graph_eq_image]
    apply ext
    intro z
    constructor
    · intro hz
      obtain ⟨d, hd, hzd⟩ := mem_sup_image.mp hz
      exact ih d hd ▸ hzd
    · intro hz
      refine mem_sup_image.mpr ⟨empty, hc.1.zero_mem_iff.mpr hne, ?_⟩
      rw [ordinalPower_zero]
      exact hz

/-- **Source:** Jech, Chapter 2, Definition 2.20(ii), p.23.
**Statement:** An ordinal to exponent one is itself.
**Proof:** Apply the successor equation at exponent zero and the left
multiplicative identity. **Formalization:** Includes the zero base. -/
theorem ordinalPower_one {a : V} (ha : IsOrdinal a) :
    ordinalPower a (vsucc empty) = a := by
  rw [ordinalPower_succ a ordinal_empty, ordinalPower_zero, ordinalMul_one_left ha]

private theorem one_mem_of_ne_zero_ne_one {a : V} (ha : IsOrdinal a)
    (hzero : a ≠ empty) (hone : a ≠ vsucc empty) : vsucc empty ∈ˢ a :=
  ordinal_empty.succ.mem_of_subset_of_ne ha
    (ha.succ_subset_iff.mpr (ha.zero_mem_iff.mpr hzero)) (Ne.symm hone)

/-!
## Exercise 2.8(ii): a sum of exponents

**Statement.** For all ordinals $\alpha,\beta,\gamma$, prove

$$\alpha^{\beta+\gamma}=\alpha^\beta\cdot\alpha^\gamma.$$

<details class="proof" markdown="1">
<summary>Solution</summary>

For base zero, if $\beta=0$ the claim is the multiplicative identity;
if $\beta>0$, both sides are zero. For base one, both sides are one.

For a base greater than one, induct on $\gamma$. At zero use the
zeroth-power and multiplicative identity equations. At a successor use
the addition successor equation, the power successor equation, and
associativity of multiplication. At a nonzero limit, both assignments
in $\gamma$ are normal compositions: the left side composes
exponentiation with addition by $\beta$, and the right side composes
positive left multiplication by $\alpha^\beta$ with exponentiation.
Their continuity reduces equality to the earlier values supplied by the
induction hypothesis.

</details>
-/

/-- **Source:** Jech, Chapter 2, Exercise 2.8(ii), p.26.
**Statement:** Raising an ordinal to a sum of exponents gives the product
of the corresponding powers in the stated order.
**Proof:** Induct on the final exponent, using multiplication associativity
and normal composition for the nontrivial bases; treat zero and one
explicitly. **Formalization:** Valid for all ordinal bases under the
documented zero-base convention. -/
theorem ordinalPower_add {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) :
    ordinalPower a (ordinalAdd b c) =
      ordinalMul (ordinalPower a b) (ordinalPower a c) := by
  classical
  by_cases hae : a = empty
  · subst a
    by_cases hbe : b = empty
    · subst b
      rw [ordinalAdd_zero_left hc, ordinalPower_zero,
        ordinalMul_one_left (ordinal_power ordinal_empty hc)]
    · have hsum : ordinalAdd b c ≠ empty :=
        ne_empty_of_mem (ordinalAdd_left_subset hb hc empty (hb.zero_mem_iff.mpr hbe))
      rw [ordinalPower_zero_base hsum, ordinalPower_zero_base hbe,
        ordinalMul_zero_left (ordinal_power ordinal_empty hc)]
  by_cases haone : a = vsucc empty
  · subst a
    rw [ordinalPower_one_left (ordinal_add hb hc), ordinalPower_one_left hb,
      ordinalPower_one_left hc, ordinalMul_one ordinal_empty.succ]
  have hone := one_mem_of_ne_zero_ne_one ha hae haone
  have hP := ordinalPower_normal ha hone
  have hL := hP.comp (ordinalAdd_normal hb)
  have hR := (ordinalMul_normal (ordinal_power ha hb)
    (ordinalPower_ne_zero ha hae hb)).comp hP
  apply transfinite_induction (fun c => ordinalPower a (ordinalAdd b c) =
    ordinalMul (ordinalPower a b) (ordinalPower a c)) _ _ _ c hc
  · rw [ordinalAdd_zero, ordinalPower_zero, ordinalMul_one (ordinal_power ha hb)]
  · intro d hd ih
    rw [ordinalAdd_succ b hd, ordinalPower_succ a (ordinal_add hb hd),
      ordinalPower_succ a hd, ih]
    exact (ordinalMul_assoc (ordinal_power ha hb) (ordinal_power ha hd) ha).symm
  · intro d hd hne ih
    rw [hL.continuous d hd hne, hR.continuous d hd hne]
    exact congrArg sUnion (image_congr ih)

/-!
## Exercise 2.8(iii): a power raised to a power

**Statement.** For all ordinals $\alpha,\beta,\gamma$, prove

$$(\alpha^\beta)^\gamma=\alpha^{\beta\cdot\gamma}.$$

<details class="proof" markdown="1">
<summary>Solution</summary>

Zero middle exponent reduces both sides to one. Bases zero and one are
handled by their explicit values. In the remaining case $\alpha>1$
and $\beta>0$, the base $\alpha^\beta$ is greater than one.
Induct on $\gamma$. The zero case is immediate. At a successor use
the multiplication successor equation and part (ii) to rewrite the right
side as $\alpha^{\beta\cdot\gamma}\cdot\alpha^\beta$;
the induction hypothesis identifies this with the left successor step.
At nonzero limits both sides are normal functions of $\gamma$, so
continuity and equality of their earlier values give equality again.

</details>
-/

/-- **Source:** Jech, Chapter 2, Exercise 2.8(iii), p.26.
**Statement:** A power raised to an ordinal exponent is obtained by
multiplying the exponents in the specified order.
**Proof:** Induct on the last exponent using the sum-of-exponents law
and normality; verify exceptional zero and one cases separately.
**Formalization:** Includes all zero arguments under `0^0 = 1`. -/
theorem ordinalPower_power {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) :
    ordinalPower (ordinalPower a b) c = ordinalPower a (ordinalMul b c) := by
  classical
  by_cases hbe : b = empty
  · subst b
    rw [ordinalPower_zero, ordinalMul_zero_left hc, ordinalPower_one_left hc,
      ordinalPower_zero]
  by_cases hae : a = empty
  · subst a
    rw [ordinalPower_zero_base hbe]
    by_cases hce : c = empty
    · subst c
      rw [ordinalMul_zero, ordinalPower_zero]
    · rw [ordinalPower_zero_base hce,
        ordinalPower_zero_base (ordinalMul_ne_zero hb hbe hc hce)]
  by_cases haone : a = vsucc empty
  · subst a
    rw [ordinalPower_one_left hb, ordinalPower_one_left hc,
      ordinalPower_one_left (ordinal_mul hb hc)]
  have hone := one_mem_of_ne_zero_ne_one ha hae haone
  have hP := ordinalPower_normal ha hone
  have hbase : vsucc empty ∈ˢ ordinalPower a b := by
    have h := hP.strict ordinal_empty hb (hb.zero_mem_iff.mpr hbe)
    rw [ordinalPower_zero] at h
    exact h
  have hL := ordinalPower_normal (ordinal_power ha hb) hbase
  have hR := hP.comp (ordinalMul_normal hb hbe)
  apply transfinite_induction (fun c => ordinalPower (ordinalPower a b) c =
    ordinalPower a (ordinalMul b c)) _ _ _ c hc
  · rw [ordinalPower_zero, ordinalMul_zero, ordinalPower_zero]
  · intro d hd ih
    rw [ordinalPower_succ _ hd, ordinalMul_succ b hd,
      ordinalPower_add ha (ordinal_mul hb hd) hb, ih]
  · intro d hd hne ih
    rw [hL.continuous d hd hne, hR.continuous d hd hne]
    exact congrArg sUnion (image_congr ih)

/-!
## Finite arithmetic and the first infinite examples

The operations agree with ordinary arithmetic when both arguments are
finite. Inducting through finitely many successor steps establishes
compatibility with the natural-number indexing used to name finite
ordinals. This compatibility is a theorem about the internal ordinal
operations, not a replacement of them by native arithmetic.

At the first infinite limit, finite changes on the left can disappear:
for every finite $n$, $n+\omega=\omega$; for every positive finite
$n$, $n\cdot\omega=\omega$; and for every finite $n>1$,
$n^\omega=\omega$.

<details class="proof" markdown="1">
<summary>Proof of the finite-limit identities</summary>

Finite sums, products, and powers remain finite by ordinary induction.
The corresponding operations at $\omega$ are the suprema of their
finite-stage values, so they are at most $\omega$. The reverse inclusion
comes from the already proved lower bounds for sums and positive
products, and from extensivity of normal exponentiation for bases
greater than one. Equality follows by extensionality.

</details>
-/

/-- **Source:** Jech, Chapter 2, finite arithmetic underlying the examples
on p.23 and Exercises 2.9–2.11, p.26. **Statement:** Internal ordinal
addition on finite ordinals agrees with natural-number addition.
**Proof:** Induct on the right finite index using the successor equation.
**Formalization:** `vnat` embeds finite indices into the set universe. -/
theorem ordinalAdd_vnat (m n : Nat) :
    ordinalAdd (vnat m : V) (vnat n) = vnat (m + n) := by
  induction n with
  | zero => exact ordinalAdd_zero _
  | succ n ih =>
      change ordinalAdd (vnat m : V) (vsucc (vnat n)) = vsucc (vnat (m + n))
      rw [ordinalAdd_succ _ (ordinal_natural (vnat_mem_omega n)), ih]

/-- **Source:** Jech, Chapter 2, finite arithmetic in the examples on
pp.23,26. **Statement:** Internal ordinal multiplication on finite
ordinals agrees with natural-number multiplication.
**Proof:** Induct using the product successor equation and finite addition
compatibility. **Formalization:** The equality is in the original set type. -/
theorem ordinalMul_vnat (m n : Nat) :
    ordinalMul (vnat m : V) (vnat n) = vnat (m * n) := by
  induction n with
  | zero => exact ordinalMul_zero _
  | succ n ih =>
      change ordinalMul (vnat m : V) (vsucc (vnat n)) = vnat (m * (n + 1))
      rw [ordinalMul_succ _ (ordinal_natural (vnat_mem_omega n)), ih,
        ordinalAdd_vnat, Nat.mul_succ]

/-- **Source:** Jech, Chapter 2, finite arithmetic in Exercises 2.9–2.11,
p.26. **Statement:** Internal finite ordinal exponentiation agrees with
natural-number exponentiation. **Proof:** Induct using the power successor
equation and finite multiplication compatibility.
**Formalization:** Includes the shared convention that the zeroth power is one. -/
theorem ordinalPower_vnat (m n : Nat) :
    ordinalPower (vnat m : V) (vnat n) = vnat (m ^ n) := by
  induction n with
  | zero => exact ordinalPower_zero _
  | succ n ih =>
      change ordinalPower (vnat m : V) (vsucc (vnat n)) = vnat (m ^ (n + 1))
      rw [ordinalPower_succ _ (ordinal_natural (vnat_mem_omega n)), ih,
        ordinalMul_vnat, Nat.pow_succ]

/-- **Source:** Jech, Chapter 2, finite powers used in Exercise 2.11(iii),
p.26. **Statement:** A natural number to a natural-number ordinal exponent
is a natural number. **Proof:** Ordinary induction uses multiplication
closure of omega. **Formalization:** Both hypotheses use internal omega. -/
theorem ordinalPower_mem_omega {a b : V} (ha : a ∈ˢ (omega : V))
    (hb : b ∈ˢ (omega : V)) : ordinalPower a b ∈ˢ (omega : V) := by
  apply natural_induction (fun b => ordinalPower a b ∈ˢ (omega : V)) _ _ hb
  · rw [ordinalPower_zero]
    exact vsucc_mem_omega empty_mem_omega
  · intro c hc ih
    rw [ordinalPower_succ a (ordinal_natural hc)]
    exact ordinalMul_mem_omega ih ha

private theorem one_mem_omega : (vsucc empty : V) ∈ˢ omega :=
  vsucc_mem_omega empty_mem_omega

private theorem two_mem_omega : (vsucc (vsucc empty) : V) ∈ˢ omega :=
  vsucc_mem_omega one_mem_omega

private theorem three_mem_omega : (vsucc (vsucc (vsucc empty)) : V) ∈ˢ omega :=
  vsucc_mem_omega two_mem_omega

private theorem four_mem_omega : (vsucc (vsucc (vsucc (vsucc empty))) : V) ∈ˢ omega :=
  vsucc_mem_omega three_mem_omega

/-- **Source:** Jech, Chapter 2, noncommutativity examples, p.23,
and Exercise 2.11(i), p.26. **Statement:** A finite ordinal added on the
left of omega is absorbed. **Proof:** All finite-stage sums are finite,
and the sum is at least its right argument.
**Formalization:** The identity includes the finite ordinal zero. -/
theorem ordinalAdd_nat_omega {n : V} (hn : n ∈ˢ (omega : V)) :
    ordinalAdd n omega = omega := by
  apply Subset.antisymm
  · rw [ordinalAdd_limit n limit_omega omega_ne_zero, ran_graph_eq_image]
    intro z hz
    obtain ⟨m, hm, hzm⟩ := mem_sup_image.mp hz
    exact ordinal_omega.transitive _ _ (ordinalAdd_mem_omega hn hm) hzm
  · exact ordinalAdd_right_subset (ordinal_natural hn) ordinal_omega

/-- **Source:** Jech, Chapter 2, noncommutativity examples, p.23,
and Exercise 2.11(ii), p.26. **Statement:** A positive finite left factor
times omega is omega. **Proof:** Finite-stage products give the upper
bound, and the positive-factor lower bound gives the reverse inclusion.
**Formalization:** The zero left factor is explicitly excluded. -/
theorem ordinalMul_nat_omega {n : V} (hn : n ∈ˢ (omega : V)) (hne : n ≠ empty) :
    ordinalMul n omega = omega := by
  apply Subset.antisymm
  · rw [ordinalMul_limit n limit_omega omega_ne_zero, ran_graph_eq_image]
    intro z hz
    obtain ⟨m, hm, hzm⟩ := mem_sup_image.mp hz
    exact ordinal_omega.transitive _ _ (ordinalMul_mem_omega hn hm) hzm
  · exact ordinalMul_right_subset (ordinal_natural hn) hne ordinal_omega

/-- **Source:** Jech, Chapter 2, Exercise 2.11(iii), p.26.
**Statement:** A finite base greater than one raised to omega is omega.
**Proof:** The finite powers give an upper bound of omega, while normality
gives the reverse bound. **Formalization:** The strict base restriction
excludes the constant base-one sequence and the zero-base convention. -/
theorem ordinalPower_nat_omega {n : V} (hn : n ∈ˢ (omega : V))
    (hone : vsucc empty ∈ˢ n) : ordinalPower n omega = omega := by
  apply Subset.antisymm
  · rw [ordinalPower_limit (ne_empty_of_mem hone) limit_omega omega_ne_zero,
      ran_graph_eq_image]
    intro z hz
    obtain ⟨m, hm, hzm⟩ := mem_sup_image.mp hz
    exact ordinal_omega.transitive _ _ (ordinalPower_mem_omega hn hm) hzm
  · exact (ordinalPower_normal (ordinal_natural hn) hone).extensive ordinal_omega

/-!
### Addition and multiplication are not commutative

The examples stated in the text are

$$1+\omega=\omega<\omega+1,$$

$$2\cdot\omega=\omega<\omega\cdot2=\omega+\omega.$$

Putting a finite initial segment before the first infinite limit does
not extend its ordered length. Appending a point after that limit does.
Likewise, omega many finite blocks have length omega, while two successive
omega-sized blocks have strictly greater length.

<details class="proof" markdown="1">
<summary>Proof</summary>

The finite-limit identities give $1+\omega=\omega$ and
$2\cdot\omega=\omega$. Adding one takes successor, which contains
its predecessor. Multiplication by two gives the sum of two copies; a
positive second summand strictly increases the first. These are strict
inequalities, so they supply the claimed failures of commutativity.

</details>
-/

/-- **Source:** Jech, Chapter 2, noncommutativity examples, p.23.
**Statement:** Multiplication by two is the sum of two copies of an ordinal.
**Proof:** Apply the successor equation at one and the identity at one.
**Formalization:** Two is the second successor of the empty ordinal. -/
theorem ordinalMul_two {a : V} (ha : IsOrdinal a) :
    ordinalMul a (vsucc (vsucc empty)) = ordinalAdd a a := by
  change ordinalMul a (vsucc (vsucc empty)) = ordinalAdd a a
  rw [ordinalMul_succ a ordinal_empty.succ, ordinalMul_one ha]

/-- **Source:** Jech, Chapter 2, noncommutativity of addition, p.23.
**Statement:** One plus omega is strictly less than omega plus one.
**Proof:** The first sum is omega and the second is its successor.
**Formalization:** A strict membership statement gives the explicit witness. -/
theorem one_add_omega_lt_omega_add_one :
    ordinalAdd (vsucc empty) (omega : V) ∈ˢ ordinalAdd omega (vsucc empty) := by
  rw [ordinalAdd_nat_omega (vsucc_mem_omega empty_mem_omega), ordinalAdd_one]
  exact self_mem_vsucc omega

/-- **Source:** Jech, Chapter 2, noncommutativity of multiplication, p.23.
**Statement:** Two times omega is strictly less than omega times two.
**Proof:** The first product is omega; the second is omega plus omega,
which is strictly larger. **Formalization:** Uses internal two and omega. -/
theorem two_mul_omega_lt_omega_mul_two :
    ordinalMul (vsucc (vsucc empty) : V) omega ∈ˢ ordinalMul omega (vsucc (vsucc empty)) := by
  rw [ordinalMul_nat_omega two_mem_omega (vsucc_ne_empty (vsucc empty)),
    ordinalMul_two ordinal_omega]
  exact ordinalAdd_lt_of_ne_zero ordinal_omega ordinal_omega omega_ne_zero

/-!
## Exercise 2.9(i): the other distributive law fails

**Statement.** Show that

$$(\omega+1)\cdot2\ne\omega\cdot2+1\cdot2.$$

The left side equals $\omega\cdot2+1$, whereas the right side equals
$\omega\cdot2+2$. They are consecutive ordinals in that order.

<details class="proof" markdown="1">
<summary>Solution</summary>

Multiplication by two gives
$(\omega+1)+(\omega+1)$. By associativity and $1+\omega=\omega$,
this is $\omega+\omega+1=\omega\cdot2+1$. Meanwhile,
$1\cdot2=2$. Strict increase of addition in the right argument
distinguishes the two results. Thus multiplication does not in general
distribute over a sum in its left argument.

</details>
-/

/-- **Source:** Jech, Chapter 2, Exercise 2.9(i), p.26, calculation helper.
**Statement:** A successor in the left argument of a sum with omega is
absorbed. **Proof:** Write the successor as addition by one, associate,
and use `1 + omega = omega`. **Formalization:** Valid for every ordinal
left argument, not only omega. -/
theorem ordinalAdd_succ_left_omega {a : V} (ha : IsOrdinal a) :
    ordinalAdd (vsucc a) omega = ordinalAdd a omega := by
  calc
    ordinalAdd (vsucc a) omega = ordinalAdd (ordinalAdd a (vsucc empty)) omega := by
      rw [ordinalAdd_one]
    _ = ordinalAdd a (ordinalAdd (vsucc empty) omega) :=
      (ordinalAdd_assoc ha ordinal_empty.succ ordinal_omega).symm
    _ = ordinalAdd a omega := by
      rw [ordinalAdd_nat_omega (vsucc_mem_omega empty_mem_omega)]

/-- **Source:** Jech, Chapter 2, Exercise 2.9(i), p.26.
**Statement:** Two copies of omega plus one have length omega times two
plus one. **Proof:** Expand multiplication by two, use the addition
successor equation, and absorb the middle one before omega.
**Formalization:** Records the exact value before proving inequality. -/
theorem omega_succ_mul_two :
    ordinalMul (vsucc (omega : V)) (vsucc (vsucc empty)) = vsucc (ordinalMul omega (vsucc (vsucc empty))) := by
  rw [ordinalMul_two ordinal_omega.succ, ordinalAdd_succ _ ordinal_omega,
    ordinalAdd_succ_left_omega ordinal_omega, ordinalMul_two ordinal_omega]

/-- **Source:** Jech, Chapter 2, Exercise 2.9(i), p.26.
**Statement:** `(omega + 1) * 2` differs from `omega * 2 + 1 * 2`.
**Proof:** The first is `omega * 2 + 1`, the second `omega * 2 + 2`,
and strict increase in the final summand distinguishes them.
**Formalization:** Demonstrates the failure of the unasserted distributive
law with exact internal ordinal expressions. -/
theorem exercise_2_9_i :
    ordinalMul (ordinalAdd (omega : V) (vsucc empty)) (vsucc (vsucc empty)) ≠
      ordinalAdd (ordinalMul omega (vsucc (vsucc empty))) (ordinalMul (vsucc empty) (vsucc (vsucc empty))) := by
  rw [ordinalAdd_one, omega_succ_mul_two,
    ordinalMul_one_left (ordinal_natural two_mem_omega)]
  have hp : IsOrdinal (ordinalMul (omega : V) (vsucc (vsucc empty))) :=
    ordinal_mul ordinal_omega (ordinal_natural two_mem_omega)
  have h := ordinalAdd_strictMono hp (ordinal_natural two_mem_omega)
    (self_mem_vsucc (vsucc empty))
  change ordinalAdd (ordinalMul (omega : V) (vsucc (vsucc empty))) (vsucc empty) ∈ˢ
    ordinalAdd (ordinalMul omega (vsucc (vsucc empty))) (vsucc (vsucc empty)) at h
  rw [ordinalAdd_one] at h
  intro he
  rw [he] at h
  exact (ordinal_add hp (ordinal_natural two_mem_omega)).not_mem_self h

/-!
## Exercise 2.9(ii): powers of a product cannot be separated this way

**Statement.** Show that

$$(\omega\cdot2)^2\ne\omega^2\cdot2^2.$$

In fact the left side is $\omega^2\cdot2$, and the right side is
$\omega^2\cdot4$.

<details class="proof" markdown="1">
<summary>Solution</summary>

Use the square equation and multiplication associativity to regroup
$(\omega\cdot2)(\omega\cdot2)$. The middle factor
$2\cdot\omega$ reduces to omega, leaving
$(\omega\cdot\omega)\cdot2=\omega^2\cdot2$.
Finite arithmetic gives $2^2=4$. Since $\omega^2$ is positive,
strict increase in the right factor distinguishes multiplication by
two from multiplication by four.

</details>
-/

/-- **Source:** Jech, Chapter 2, Exercise 2.9(ii), p.26, square calculation.
**Statement:** The second power of an ordinal is its product with itself.
**Proof:** Apply the power successor equation at exponent one.
**Formalization:** Includes zero and uses the internal finite ordinal two. -/
theorem ordinalPower_two {a : V} (ha : IsOrdinal a) :
    ordinalPower a (vsucc (vsucc empty)) = ordinalMul a a := by
  change ordinalPower a (vsucc (vsucc empty)) = ordinalMul a a
  rw [ordinalPower_succ a ordinal_empty.succ, ordinalPower_one ha]

/-- **Source:** Jech, Chapter 2, Exercise 2.9(ii), p.26.
**Statement:** The square of omega times two is omega squared times two.
**Proof:** Associate the four factors and absorb `2 * omega`.
**Formalization:** Records the exact value of the left-hand expression. -/
theorem omega_mul_two_square :
    ordinalPower (ordinalMul (omega : V) (vsucc (vsucc empty))) (vsucc (vsucc empty)) =
      ordinalMul (ordinalPower omega (vsucc (vsucc empty))) (vsucc (vsucc empty)) := by
  have htwo := ordinal_natural (two_mem_omega (V := V))
  have hp := ordinal_mul ordinal_omega htwo
  calc
    ordinalPower (ordinalMul omega (vsucc (vsucc empty))) (vsucc (vsucc empty)) =
        ordinalMul (ordinalMul omega (vsucc (vsucc empty))) (ordinalMul omega (vsucc (vsucc empty))) :=
      ordinalPower_two hp
    _ = ordinalMul omega (ordinalMul (vsucc (vsucc empty)) (ordinalMul omega (vsucc (vsucc empty)))) :=
      (ordinalMul_assoc ordinal_omega htwo hp).symm
    _ = ordinalMul omega (ordinalMul (ordinalMul (vsucc (vsucc empty)) omega) (vsucc (vsucc empty))) :=
      congrArg (ordinalMul omega) (ordinalMul_assoc htwo ordinal_omega htwo)
    _ = ordinalMul omega (ordinalMul omega (vsucc (vsucc empty))) := by
      rw [ordinalMul_nat_omega two_mem_omega (vsucc_ne_empty (vsucc empty))]
    _ = ordinalMul (ordinalMul omega omega) (vsucc (vsucc empty)) :=
      ordinalMul_assoc ordinal_omega ordinal_omega htwo
    _ = ordinalMul (ordinalPower omega (vsucc (vsucc empty))) (vsucc (vsucc empty)) := by
      rw [ordinalPower_two ordinal_omega]

/-- **Source:** Jech, Chapter 2, Exercise 2.9(ii), p.26.
**Statement:** The square of omega times two differs from omega squared
times two squared. **Proof:** The calculated left side is omega squared
times two, whereas finite exponentiation makes the right side omega
squared times four. **Formalization:** Strict multiplication monotonicity
at the positive factor omega squared proves inequality. -/
theorem exercise_2_9_ii :
    ordinalPower (ordinalMul (omega : V) (vsucc (vsucc empty))) (vsucc (vsucc empty)) ≠
      ordinalMul (ordinalPower omega (vsucc (vsucc empty))) (ordinalPower (vsucc (vsucc empty)) (vsucc (vsucc empty))) := by
  have htwo := ordinal_natural (two_mem_omega (V := V))
  rw [omega_mul_two_square, ordinalPower_two htwo, ordinalMul_two htwo,
    ordinalAdd_succ _ ordinal_empty.succ, ordinalAdd_one]
  change ordinalMul (ordinalPower (omega : V) (vsucc (vsucc empty))) (vsucc (vsucc empty)) ≠
    ordinalMul (ordinalPower omega (vsucc (vsucc empty))) (vsucc (vsucc (vsucc (vsucc empty))))
  have hfour := ordinal_natural (four_mem_omega (V := V))
  have hp := ordinal_power ordinal_omega htwo
  have h := ordinalMul_strictMono hp
    (ordinalPower_ne_zero ordinal_omega omega_ne_zero htwo) hfour
    (mem_vsucc.mpr (Or.inl (self_mem_vsucc (vsucc (vsucc empty)))))
  intro he
  rw [he] at h
  exact (ordinal_mul hp hfour).not_mem_self h

/-!
## Exercise 2.10: increasing the left argument

**Statement.** If $\alpha<\beta$, prove, for every ordinal $\gamma$,

$$\alpha+\gamma\le\beta+\gamma,\qquad
\alpha\cdot\gamma\le\beta\cdot\gamma,\qquad
\alpha^\gamma\le\beta^\gamma.$$

<details class="proof" markdown="1">
<summary>Solution</summary>

The non-strict addition and multiplication assertions were proved while
developing the basic arithmetic laws. For exponentiation, induct on
$\gamma$. At zero both sides are one. At a successor, apply
monotonicity of multiplication in each argument. At a nonzero limit,
take the union of the pointwise inclusions supplied by induction.
If the smaller base is zero, positive exponents instead give zero
directly; exponent zero still gives equality of the two ones. This
separate case respects the zero-base limit convention.

The proof in fact permits $\alpha=\beta$. None of these conclusions
is claimed to be strict; Exercise 2.11 gives nontrivial equalities with
different left arguments.

</details>
-/

/-- **Source:** Jech, Chapter 2, Exercise 2.10, p.26, exponentiation part.
**Statement:** Exponentiation is nondecreasing in its ordinal base.
**Proof:** Induct on the exponent using both multiplication monotonicity
laws and limit unions, with zero base handled separately.
**Formalization:** Includes equal bases and every zero argument. -/
theorem ordinalPower_mono_base {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) : ordinalPower a c ⊆ˢ ordinalPower b c := by
  classical
  by_cases hae : a = empty
  · subst a
    by_cases hce : c = empty
    · subst c
      rw [ordinalPower_zero, ordinalPower_zero]
      exact Subset.refl _
    · rw [ordinalPower_zero_base hce]
      exact empty_subset _
  have hbe : b ≠ empty := ne_empty_of_mem (hab empty (ha.zero_mem_iff.mpr hae))
  apply transfinite_induction (fun c => ordinalPower a c ⊆ˢ ordinalPower b c) _ _ _ c hc
  · rw [ordinalPower_zero, ordinalPower_zero]
    exact Subset.refl _
  · intro d hd ih
    rw [ordinalPower_succ a hd, ordinalPower_succ b hd]
    have h₁ := ordinalMul_mono_left (ordinal_power ha hd) (ordinal_power hb hd) ha ih
    have h₂ := ordinalMul_mono_right (ordinal_power hb hd) ha hb hab
    exact fun z hz => h₂ z (h₁ z hz)
  · intro d hd hne ih
    rw [ordinalPower_limit hae hd hne, ordinalPower_limit hbe hd hne,
      ran_graph_eq_image, ran_graph_eq_image]
    intro z hz
    obtain ⟨e, he, hze⟩ := mem_sup_image.mp hz
    exact mem_sup_image.mpr ⟨e, he, ih e he z hze⟩

/-- **Source:** Jech, Chapter 2, Exercise 2.10, p.26.
**Statement:** Increasing the left argument weakly increases the sum,
product, and power with a fixed right argument.
**Proof:** Apply the three non-strict monotonicity theorems to the subset
relation supplied by ordinal membership.
**Formalization:** Bundles all three conclusions of the printed exercise. -/
theorem exercise_2_10 {a b c : V} (hb : IsOrdinal b) (hc : IsOrdinal c)
    (hab : a ∈ˢ b) :
    ordinalAdd a c ⊆ˢ ordinalAdd b c ∧
      ordinalMul a c ⊆ˢ ordinalMul b c ∧
      ordinalPower a c ⊆ˢ ordinalPower b c :=
  ⟨ordinalAdd_mono_left (hb.mem hab) hb hc (hb.subset_of_mem hab),
   ordinalMul_mono_left (hb.mem hab) hb hc (hb.subset_of_mem hab),
   ordinalPower_mono_base (hb.mem hab) hb hc (hb.subset_of_mem hab)⟩

/-!
## Exercise 2.11: equal results from unequal left arguments

**Statement.** Find ordinals $\alpha<\beta$ and $\gamma$ such that
(i) $\alpha+\gamma=\beta+\gamma$, (ii)
$\alpha\cdot\gamma=\beta\cdot\gamma$, and (iii)
$\alpha^\gamma=\beta^\gamma$.

Take $\gamma=\omega$ throughout. For addition and multiplication,
take $\alpha=1$ and $\beta=2$. For exponentiation, take $\alpha=2$
and $\beta=3$. Every displayed value is then omega. These examples
use positive, distinct finite left arguments and a nonzero right argument.

<details class="proof" markdown="1">
<summary>Solution</summary>

The finite-limit identities apply to all the stated choices: a finite
left summand is absorbed by omega, a positive finite left factor times
omega is omega, and a finite base greater than one to the omega power
is omega. The ordinary inequalities $1<2$ and $2<3$ hold between their
internal finite ordinal representatives.

</details>
-/

/-- **Source:** Jech, Chapter 2, Exercise 2.11(i)–(iii), p.26.
**Statement:** The explicit witnesses `(1,2,omega)` for addition and
multiplication and `(2,3,omega)` for exponentiation give equality despite
strictly different left arguments. **Proof:** Apply the finite-limit
identities and finite ordinal comparisons.
**Formalization:** States all three witness equalities and their strict
comparisons, retaining internal finite ordinals. -/
theorem exercise_2_11 :
    (vsucc empty : V) ∈ˢ (vsucc (vsucc empty)) ∧
    ordinalAdd (vsucc empty : V) omega = ordinalAdd (vsucc (vsucc empty)) omega ∧
    ordinalMul (vsucc empty : V) omega = ordinalMul (vsucc (vsucc empty)) omega ∧
    (vsucc (vsucc empty) : V) ∈ˢ (vsucc (vsucc (vsucc empty))) ∧
    ordinalPower (vsucc (vsucc empty) : V) omega = ordinalPower (vsucc (vsucc (vsucc empty))) omega := by
  refine ⟨self_mem_vsucc (vsucc empty), ?_, ?_,
    self_mem_vsucc (vsucc (vsucc empty)), ?_⟩
  · rw [ordinalAdd_nat_omega one_mem_omega, ordinalAdd_nat_omega two_mem_omega]
  · rw [ordinalMul_nat_omega one_mem_omega (vsucc_ne_empty empty),
      ordinalMul_nat_omega two_mem_omega (vsucc_ne_empty (vsucc empty))]
  · rw [ordinalPower_nat_omega two_mem_omega
        (self_mem_vsucc (vsucc empty)),
      ordinalPower_nat_omega three_mem_omega
        (mem_vsucc.mpr (Or.inl (self_mem_vsucc (vsucc empty))))]

/-!
## Exercise 2.12: the first epsilon number

**Statement.** Let $\alpha_0=\omega$ and
$\alpha_{n+1}=\omega^{\alpha_n}$ for every natural number $n$.
Put

$$\varepsilon_0=\sup_{n<\omega}\alpha_n.$$

Prove that $\varepsilon_0$ is the least ordinal $\varepsilon$ for
which $\omega^\varepsilon=\varepsilon$.

This is the first fixed point of omega exponentiation. Each individual
stage is still an ordinary ordinal set. The sequence collecting its
finite stages is a function with domain omega, and its supremum is the
union of its range. Thus the displayed construction is an internal set,
even though it iterates a function defined on the proper class of ordinals.

<details class="proof" markdown="1">
<summary>Solution</summary>

Omega exponentiation is normal. The omega-iteration theorem from
Exercise 2.7 therefore makes the supremum of its iterates a fixed point.
The iteration begins at omega, exactly as specified here.

Suppose $\varepsilon$ is any ordinal fixed point. It is nonzero because
omega powers are nonzero. Hence $1\le\varepsilon$, and monotonicity
gives $\omega=\omega^1\le\omega^\varepsilon=\varepsilon$.
The initial stage is therefore at most $\varepsilon$. If a stage is
at most $\varepsilon$, applying the normal function preserves that
bound because $\varepsilon$ is fixed. Ordinary induction bounds every
stage, and their supremum is consequently at most $\varepsilon$.
This proves the required leastness among all ordinal fixed points.

</details>
-/

/-- **Source:** Jech, Chapter 2, Exercise 2.12, p.26.
**Definition:** The epsilon sequence iterates omega exponentiation from
omega through the natural numbers. **Rationale:** These are precisely
the stages in the printed construction of the first epsilon number.
**Formalization:** Reuses the internal omega-iteration graph. -/
noncomputable def epsilonSequence : V :=
  omegaIteration (ordinalPower omega) omega

/-- **Source:** Jech, Chapter 2, Exercise 2.12, p.26.
**Statement:** The epsilon sequence is a function with domain omega.
**Proof:** Apply the omega-iteration sequence theorem.
**Formalization:** Its graph is an actual set, not just an external list. -/
theorem epsilonSequence_sequence : IsSequence (epsilonSequence : V) omega :=
  omegaIteration_sequence (ordinalPower omega) omega

/-- **Source:** Jech, Chapter 2, Exercise 2.12, p.26.
**Statement:** The zeroth epsilon-sequence term is omega.
**Proof:** The omega-iteration initial value is its given starting set.
**Formalization:** Uses evaluation of the internal sequence graph. -/
theorem epsilonSequence_zero : value (epsilonSequence : V) empty = omega :=
  omegaIteration_zero (ordinalPower omega) omega

/-- **Source:** Jech, Chapter 2, Exercise 2.12, p.26.
**Statement:** Each next epsilon-sequence term is omega to the previous
term. **Proof:** Apply the omega-iteration successor equation.
**Formalization:** The index is an internal natural number. -/
theorem epsilonSequence_succ {n : V} (hn : n ∈ˢ (omega : V)) :
    value (epsilonSequence : V) (vsucc n) =
      ordinalPower omega (value epsilonSequence n) :=
  omegaIteration_succ (ordinalPower omega) omega hn

/-- **Source:** Jech, Chapter 2, Exercise 2.12, p.26.
**Definition:** Epsilon zero is the supremum of the epsilon sequence.
**Rationale:** It is the candidate least fixed point built by finite
iteration. **Formalization:** The supremum is the union of an internal
sequence range. -/
noncomputable def epsilonZero : V := sequenceSup epsilonSequence

/-- **Source:** Jech, Chapter 2, Exercise 2.12, p.26.
**Statement:** Epsilon zero is an ordinal.
**Proof:** Every iterate is an ordinal, so its sequence supremum is one.
**Formalization:** Proves ordinalhood of the explicitly constructed set. -/
theorem epsilonZero_ordinal : IsOrdinal (epsilonZero : V) :=
  omegaIteration_sup_ordinal (ordinalPower omega) ordinal_omega omegaPower_normal.ordinal

/-- **Source:** Jech, Chapter 2, Exercise 2.12, p.26.
**Statement:** Epsilon zero is a fixed point of omega exponentiation.
**Proof:** Apply the normal-function omega-iteration fixed-point theorem.
**Formalization:** The starting value is exactly omega as in the source. -/
theorem epsilonZero_fixed : ordinalPower omega (epsilonZero : V) = epsilonZero :=
  omegaPower_normal.iteration_sup_fixed ordinal_omega

/-- **Source:** Jech, Chapter 2, Exercise 2.12, p.26, leastness proof.
**Statement:** Every ordinal fixed point of omega exponentiation is at
least omega. **Proof:** Such a fixed point is positive, hence at least
one; apply monotonicity to `omega^1 = omega`.
**Formalization:** This removes any hidden lower-bound hypothesis from
the eventual leastness assertion. -/
theorem omega_subset_omegaPower_fixed {a : V} (ha : IsOrdinal a)
    (hfix : ordinalPower omega a = a) : (omega : V) ⊆ˢ a := by
  have hpos : a ≠ empty := by
    intro he
    exact ordinalPower_ne_zero ordinal_omega omega_ne_zero ha (hfix.trans he)
  have hone : vsucc empty ⊆ˢ a := ha.succ_subset_iff.mpr (ha.zero_mem_iff.mpr hpos)
  have h := omegaPower_normal.monotone ordinal_empty.succ ha hone
  rw [ordinalPower_one ordinal_omega, hfix] at h
  exact h

/-- **Source:** Jech, Chapter 2, Exercise 2.12, p.26.
**Statement:** Epsilon zero is at most every ordinal fixed point of
omega exponentiation. **Proof:** Every such fixed point bounds the
starting value omega, and hence bounds the complete iteration and its
supremum. **Formalization:** Together with ordinalhood and the fixed-point
equation this is the exact least-fixed-point conclusion. -/
theorem epsilonZero_least {a : V} (ha : IsOrdinal a)
    (hfix : ordinalPower omega a = a) : (epsilonZero : V) ⊆ˢ a :=
  omegaPower_normal.iteration_sup_le_fixed ordinal_omega ha
    (omega_subset_omegaPower_fixed ha hfix) hfix

end Jech.Chapter02
