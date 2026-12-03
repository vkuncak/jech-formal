import Jech.Chapter04.DyadicRadii

/-!
# Continued fractions and their rational intervals

## Positive digits and finite approximations

The continued fraction attached to a sequence of positive integers is

$$\frac{1}{a_0+\displaystyle\frac{1}{a_1+
\displaystyle\frac{1}{a_2+\cdots}}}.$$

A Baire point has natural entries, so its entry $b_i$ represents the
positive digit $a_i=b_i+1$. This shift is essential: positive digits
keep every denominator positive and force the approximating intervals
to shrink. It also gives an immediate coordinatewise correspondence
between natural sequences and the positive-integer sequences in the
source.

For a finite prefix, leave its remaining tail as a variable $t$ in
$[0,1]$. The resulting expression has the form

$$M(t)=\frac{pt+q}{rt+s},$$

where $p,q,r,s$ are natural numbers. Initially $M(t)=t$. Appending
the digit $a$ replaces $t$ by $1/(a+t)$, and therefore replaces the
four coefficients by

$$ (p,q,r,s)\longmapsto(q,p+aq,s,r+as). $$

The determinant $ps-qr$ is always $1$ or $-1$ and changes sign at
each step. Consequently the two endpoint values $M(0)$ and $M(1)$
are distinct neighboring rational numbers. Their closed interval is
the set of possible values allowed by that finite prefix. Further
digits produce nested intervals. Their widths tend to zero because
the denominators grow.

The rational arithmetic below uses the proved numerator/denominator
implementation as an auxiliary computation language. Later constructions
encode its values as actual rational and real members of the common
set universe. In particular, the final infinite sequence, endpoint
sequence, limit, and homeomorphism are internal sets.

<details class="proof" markdown="1">
<summary>Why the continuant identities control the construction</summary>

Cross multiplication verifies the displayed coefficient update. Its
determinant is the negative of the preceding determinant, so the
initial value $1$ gives absolute determinant one at every stage.
All bottom-right coefficients remain positive. The sum of the two
bottom coefficients grows by at least one at each step.

For two tail values, cross multiplication gives

$$M(y)-M(x)=\frac{(ps-qr)(y-x)}{(rx+s)(ry+s)}.$$

The denominators are positive on $[0,1]$. Thus the determinant
determines the orientation, and the endpoint width is exactly
$1/(s(r+s))$. A new positive digit sends $[0,1]$ inside $[0,1]$;
composition proves nesting. The increasing denominator sum provides
a uniform width bound tending to zero.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, continued-fraction construction, p.42.
**Definition:** Four natural continuants encode the fractional-linear
tail expression (p*t+q)/(r*t+s).
**Rationale:** Exact integer coefficients expose denominator growth and rational endpoints.
**Formalization:** This auxiliary arithmetic record is subsequently encoded
in the actual internal endpoint sequence; it is not a replacement real carrier. -/
structure ContinuedFractionMatrix where
  /-- Coefficient of the tail in the numerator. -/
  p : Nat
  /-- Constant numerator coefficient. -/
  q : Nat
  /-- Coefficient of the tail in the denominator. -/
  r : Nat
  /-- Constant denominator coefficient. -/
  s : Nat

/-- **Source:** Jech, Chapter 4, appending a continued-fraction digit, p.42.
**Definition:** The matrix step appends positive digit b+1 to a finite prefix.
**Rationale:** It substitutes 1/(b+1+t) for the previous tail variable.
**Formalization:** Expanded natural sums make positivity explicit. -/
def continuedFractionStep (M : ContinuedFractionMatrix) (b : Nat) : ContinuedFractionMatrix :=
  ⟨M.q, M.p + M.q + b * M.q, M.s, M.r + M.s + b * M.s⟩

/-- **Source:** Jech, Chapter 4, finite continued fractions, p.42.
**Definition:** The matrix of a natural digit stream and prefix length
is obtained by successively appending the corresponding positive digits.
**Rationale:** The empty prefix has the identity tail map.
**Formalization:** Finite natural recursion is later evaluated on the decoded internal Baire coordinates. -/
def continuedFractionMatrix (b : Nat → Nat) : Nat → ContinuedFractionMatrix
  | 0 => ⟨1, 0, 0, 1⟩
  | n + 1 => continuedFractionStep (continuedFractionMatrix b n) (b n)

/-- **Source:** Jech, Chapter 4, determinant identity for finite continued fractions, p.42.
**Statement:** Every continuant matrix has determinant plus or minus one.
**Proof:** The step interchanges the two determinant alternatives.
**Formalization:** Two natural equalities express the signed identity without truncated subtraction. -/
theorem continuedFractionMatrix_determinant (b : Nat → Nat) (n : Nat) :
    let M := continuedFractionMatrix b n
    M.p * M.s + 1 = M.q * M.r ∨ M.q * M.r + 1 = M.p * M.s := by
  induction n with
  | zero => exact Or.inr rfl
  | succ n ih =>
    change _ ∨ _
    simp only [continuedFractionMatrix, continuedFractionStep]
    rcases ih with h | h
    · right
      grind
    · left
      grind

/-- **Source:** Jech, Chapter 4, positive continued-fraction denominators, p.42.
**Statement:** The constant denominator coefficient is always positive.
**Proof:** It begins at one and the successor includes its previous value.
**Formalization:** Proves positivity before any rational divisions are used. -/
theorem continuedFractionMatrix_den_pos (b : Nat → Nat) (n : Nat) :
    0 < (continuedFractionMatrix b n).s := by
  induction n with
  | zero => exact Nat.zero_lt_succ 0
  | succ n ih =>
    simp only [continuedFractionMatrix, continuedFractionStep]
    omega

/-- **Source:** Jech, Chapter 4, denominator growth of continued fractions, p.42.
**Statement:** At prefix length n, the sum of the bottom coefficients
is at least n+1.
**Proof:** At each step this sum increases by at least the positive previous constant denominator.
**Formalization:** A uniform natural bound later forces all prefix intervals to shrink. -/
theorem continuedFractionMatrix_den_growth (b : Nat → Nat) (n : Nat) :
    n + 1 ≤ (continuedFractionMatrix b n).r + (continuedFractionMatrix b n).s := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    have hp := continuedFractionMatrix_den_pos b n
    simp only [continuedFractionMatrix, continuedFractionStep]
    omega

/-- **Source:** Jech, Chapter 4, dependence on a finite continued-fraction prefix, p.42.
**Statement:** Streams agreeing at the first n entries have the same n-th continuant matrix.
**Proof:** Induct on the shared prefix, using the identical appended entry.
**Formalization:** This finite-dependence statement connects later endpoint maps to cylinders. -/
theorem continuedFractionMatrix_congr {b c : Nat → Nat} {n : Nat}
    (h : ∀ i, i < n → b i = c i) :
    continuedFractionMatrix b n = continuedFractionMatrix c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [continuedFractionMatrix]
    rw [ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)]

/-- **Source:** Jech, Chapter 4, rational tail maps for continued fractions, p.42.
**Definition:** A continuant matrix acts on a rational tail by its fractional-linear formula.
**Rationale:** The endpoints zero and one give the rational prefix interval.
**Formalization:** This total rational operation is used only with proved positive denominators. -/
def continuedFractionAction (M : ContinuedFractionMatrix) (t : Rat) : Rat :=
  ((M.p : Rat) * t + M.q) / ((M.r : Rat) * t + M.s)

private theorem rational_nat_nonneg (n : Nat) : (0 : Rat) ≤ n :=
  Rat.natCast_le_natCast.mpr (Nat.zero_le n)

private theorem rational_nat_pos {n : Nat} (hn : 0 < n) : (0 : Rat) < n :=
  Rat.natCast_lt_natCast.mpr hn

/-- **Source:** Jech, Chapter 4, well-defined fractional-linear tail values, p.42.
**Statement:** A matrix with positive constant denominator has positive
denominator at every nonnegative rational tail.
**Proof:** The tail term is nonnegative and the constant term is positive.
**Formalization:** Gives the precise nonzero premise for all following divisions. -/
theorem continuedFractionAction_den_pos {M : ContinuedFractionMatrix}
    (hM : 0 < M.s) {t : Rat} (ht : 0 ≤ t) :
    0 < (M.r : Rat) * t + M.s := by
  have hm := Rat.mul_nonneg (rational_nat_nonneg M.r) ht
  have hs := rational_nat_pos hM
  grind

private theorem rational_div_compare {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) :
    a / b < c / d ↔ a * d < c * b := by
  rw [Rat.div_lt_iff hb]
  have he : c / d * b = (c * b) / d := by
    simp only [Rat.div_def]
    grind
  rw [he, Rat.lt_div_iff hd]

private theorem rational_mul_cancel_right {a b c : Rat} (hc : c ≠ 0)
    (h : a * c = b * c) : a = b := by
  have h' := congrArg (fun x : Rat => x * c⁻¹) h
  simpa only [Rat.mul_assoc, Rat.mul_inv_cancel c hc, Rat.mul_one] using h'

/-- **Source:** Jech, Chapter 4, exact finite continued-fraction expression, p.42.
**Statement:** Appending positive digit b+1 substitutes its reciprocal
tail map into the previous fractional-linear expression.
**Proof:** Clear the positive denominators and expand the coefficient update.
**Formalization:** Together with the identity initial matrix, this proves
the actual nested-fraction interpretation of every finite approximation. -/
theorem continuedFractionAction_step {M : ContinuedFractionMatrix} (hM : 0 < M.s)
    (b : Nat) {t : Rat} (ht : 0 ≤ t) :
    continuedFractionAction (continuedFractionStep M b) t =
      continuedFractionAction M (1 / ((b : Rat) + 1 + t)) := by
  let d : Rat := (b : Rat) + 1 + t
  have hd : 0 < d := by
    have hb := rational_nat_nonneg b
    dsimp [d]
    grind
  have hdinv : 0 ≤ 1 / d := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr hd)
  have hden := continuedFractionAction_den_pos hM hdinv
  have hstep : 0 < (continuedFractionStep M b).s := by
    simp only [continuedFractionStep]
    omega
  have hden' := continuedFractionAction_den_pos hstep ht
  have hid : 1 / d * d = 1 := Rat.div_mul_cancel (Rat.ne_of_gt hd)
  have hc : (M.r : Rat) + M.s * d =
      ((continuedFractionStep M b).r : Rat) * t + (continuedFractionStep M b).s := by
    simp only [continuedFractionStep, Rat.natCast_add, Rat.natCast_mul]
    dsimp [d]
    grind
  have hmul : ((M.r : Rat) * (1 / d) + M.s) * d =
      ((continuedFractionStep M b).r : Rat) * t + (continuedFractionStep M b).s := by
    rw [← hc]
    grind
  have hv := Rat.div_mul_cancel (a := (M.p : Rat) * (1 / d) + M.q) (Rat.ne_of_gt hden)
  have hv' := Rat.div_mul_cancel
    (a := ((continuedFractionStep M b).p : Rat) * t + (continuedFractionStep M b).q)
    (Rat.ne_of_gt hden')
  apply rational_mul_cancel_right (Rat.ne_of_gt hden')
  change _ = _
  rw [continuedFractionAction, hv']
  change _ = ((M.p : Rat) * (1 / d) + M.q) /
    ((M.r : Rat) * (1 / d) + M.s) * _
  rw [← hmul, ← Rat.mul_assoc, hv]
  simp only [continuedFractionStep, Rat.natCast_add, Rat.natCast_mul]
  dsimp [d] at hid ⊢
  grind

/-- **Source:** Jech, Chapter 4, orientation of continued-fraction intervals, p.42.
**Statement:** A matrix of determinant one strictly preserves order on nonnegative rational tails.
**Proof:** Cross multiplication leaves the positive difference of the tail values.
**Formalization:** Positive denominators justify every comparison. -/
theorem continuedFractionAction_increasing {M : ContinuedFractionMatrix}
    (hM : 0 < M.s) (hdet : M.q * M.r + 1 = M.p * M.s)
    {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    continuedFractionAction M x < continuedFractionAction M y ↔ x < y := by
  have hd := congrArg (fun n : Nat => (n : Rat)) hdet
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at hd
  have hmul := congrArg (fun z : Rat => z * (y - x)) hd
  have he : ((M.p : Rat) * x + M.q) * ((M.r : Rat) * y + M.s) + (y - x) =
      ((M.p : Rat) * y + M.q) * ((M.r : Rat) * x + M.s) := by grind
  rw [continuedFractionAction, continuedFractionAction,
    rational_div_compare (continuedFractionAction_den_pos hM hx)
      (continuedFractionAction_den_pos hM hy)]
  grind

/-- **Source:** Jech, Chapter 4, alternating orientation of continued fractions, p.42.
**Statement:** A matrix of determinant negative one strictly reverses
order on nonnegative rational tails.
**Proof:** Cross multiplication leaves the negative of the tail difference.
**Formalization:** This accounts for the alternating endpoint order of finite convergents. -/
theorem continuedFractionAction_decreasing {M : ContinuedFractionMatrix}
    (hM : 0 < M.s) (hdet : M.p * M.s + 1 = M.q * M.r)
    {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    continuedFractionAction M x < continuedFractionAction M y ↔ y < x := by
  have hd := congrArg (fun n : Nat => (n : Rat)) hdet
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at hd
  have hmul := congrArg (fun z : Rat => z * (y - x)) hd
  have he : ((M.p : Rat) * y + M.q) * ((M.r : Rat) * x + M.s) + (y - x) =
      ((M.p : Rat) * x + M.q) * ((M.r : Rat) * y + M.s) := by grind
  rw [continuedFractionAction, continuedFractionAction,
    rational_div_compare (continuedFractionAction_den_pos hM hx)
      (continuedFractionAction_den_pos hM hy)]
  grind

/-- **Source:** Jech, Chapter 4, rational endpoints of finite continued fractions, p.42.
**Statement:** The tail values zero and one give the two explicit rational endpoints.
**Proof:** Substitute zero and one in the fractional-linear formula.
**Formalization:** These formulas retain the unreduced natural numerator and denominator data. -/
theorem continuedFractionAction_endpoints (M : ContinuedFractionMatrix) :
    continuedFractionAction M 0 = (M.q : Rat) / M.s ∧
      continuedFractionAction M 1 = ((M.p : Rat) + M.q) / ((M.r : Rat) + M.s) := by
  simp only [continuedFractionAction, Rat.mul_zero, Rat.zero_add, Rat.mul_one, and_self]

/-- **Source:** Jech, Chapter 4, rational prefix intervals, p.42.
**Definition:** The lower endpoint is the lesser of the zero-tail and one-tail values.
**Rationale:** Tail orientation alternates, while the real interval always uses increasing endpoints.
**Formalization:** A rational minimum is later embedded into the actual real carrier. -/
def continuedFractionLeft (M : ContinuedFractionMatrix) : Rat :=
  min (continuedFractionAction M 0) (continuedFractionAction M 1)

/-- **Source:** Jech, Chapter 4, rational prefix intervals, p.42.
**Definition:** The upper endpoint is the greater of the zero-tail and one-tail values.
**Rationale:** It completes the closed interval of allowed tail values.
**Formalization:** Uses the same two exact rational endpoints. -/
def continuedFractionRight (M : ContinuedFractionMatrix) : Rat :=
  max (continuedFractionAction M 0) (continuedFractionAction M 1)

/-- **Source:** Jech, Chapter 4, nondegenerate continued-fraction intervals, p.42.
**Statement:** Every finite continued-fraction prefix has distinct ordered endpoints.
**Proof:** The determinant alternatives give strict order in one orientation or the other.
**Formalization:** Nondegeneracy is proved uniformly, including the empty prefix interval [0,1]. -/
theorem continuedFractionMatrix_endpoints_lt (b : Nat → Nat) (n : Nat) :
    continuedFractionLeft (continuedFractionMatrix b n) <
      continuedFractionRight (continuedFractionMatrix b n) := by
  have hp := continuedFractionMatrix_den_pos b n
  rcases continuedFractionMatrix_determinant b n with h | h
  · have ho := (continuedFractionAction_decreasing hp h
      (x := 1) (y := 0) (by decide) (by decide)).mpr (by decide)
    unfold continuedFractionLeft continuedFractionRight
    grind
  · have ho := (continuedFractionAction_increasing hp h
      (x := 0) (y := 1) (by decide) (by decide)).mpr (by decide)
    unfold continuedFractionLeft continuedFractionRight
    grind

/-!
## Why an infinite expansion cannot be rational

Two fractions with positive denominators and cross determinant one
are called **Farey neighbors**. A rational strictly between them must
have denominator at least the sum of their denominators. This is the
arithmetic obstruction that will prove irrationality of the infinite
limit: it lies inside every prefix interval, while those endpoint
denominators grow beyond any fixed denominator.

<details class="proof" markdown="1">
<summary>Proof of the denominator obstruction</summary>

Write the intermediate rational in reduced form $u/v$ and let the
ordered neighbors be $p/q<r/s$, with $rq-ps=1$. The positive integers
$uq-pv$ and $rv-us$ are each at least one. Multiplying them by $s$
and $q$, respectively, and adding gives

$$s(uq-pv)+q(rv-us)=v(rq-ps)=v.$$

Hence $v\geq s+q$. The proof needs only the displayed integer
identity and positivity; it does not rely on choosing a representation
of each real number or on an unproved continued-fraction theorem.

</details>
-/

/-- **Source:** Jech, Chapter 4, irrationality in the continued-fraction construction, p.42.
**Statement:** A rational strictly between determinant-one neighbors
with positive denominators has reduced denominator at least their denominator sum.
**Proof:** Two positive integer cross differences have a weighted sum equal to the intermediate denominator.
**Formalization:** Uses the pinned rational numerator/positive-denominator representation directly. -/
theorem rational_between_farey_denominator {p q r s : Nat}
    (hq : 0 < q) (hs : 0 < s) (hdet : p * s + 1 = r * q)
    (z : Rat) (hl : (p : Rat) / q < z) (hu : z < (r : Rat) / s) :
    q + s ≤ z.den := by
  have hzrepr : (z.num : Rat) / z.den = z := by
    rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have hzden := rational_nat_pos z.den_pos
  have hl' := (rational_div_compare (rational_nat_pos hq) hzden).mp (hzrepr.symm ▸ hl)
  have hu' := (rational_div_compare hzden (rational_nat_pos hs)).mp (hzrepr.symm ▸ hu)
  have hli : (p : Int) * z.den < z.num * q := by
    apply Rat.intCast_lt_intCast.mp
    simpa only [Rat.intCast_mul, Rat.intCast_natCast] using hl'
  have hui : z.num * s < (r : Int) * z.den := by
    apply Rat.intCast_lt_intCast.mp
    simpa only [Rat.intCast_mul, Rat.intCast_natCast] using hu'
  have hdi := congrArg (fun n : Nat => (n : Int)) hdet
  simp only [Int.natCast_add, Int.natCast_mul] at hdi
  let u : Int := z.num * q - (p : Int) * z.den
  let v : Int := (r : Int) * z.den - z.num * s
  have hu1 : 1 ≤ u := by dsimp [u]; omega
  have hv1 : 1 ≤ v := by dsimp [v]; omega
  have hm1 := Int.mul_le_mul_of_nonneg_right hu1 (Int.natCast_nonneg s)
  have hm2 := Int.mul_le_mul_of_nonneg_right hv1 (Int.natCast_nonneg q)
  have hmul := congrArg (fun x : Int => x * z.den) hdi
  have he : u * s + v * q = z.den := by
    dsimp [u, v]
    grind
  have hbound : (q : Int) + s ≤ z.den := by omega
  exact Int.ofNat_le.mp (by simpa only [Int.natCast_add] using hbound)

private theorem fraction_action_bounds {M : ContinuedFractionMatrix} (hM : 0 < M.s)
    (hdet : M.p * M.s + 1 = M.q * M.r ∨ M.q * M.r + 1 = M.p * M.s)
    {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    continuedFractionLeft M ≤ continuedFractionAction M t ∧
      continuedFractionAction M t ≤ continuedFractionRight M := by
  rcases hdet with h | h
  · have h0 := continuedFractionAction_decreasing hM h (x := 0) (by decide) ht0
    have h1 := continuedFractionAction_decreasing hM h ht0 (y := 1) (by decide)
    unfold continuedFractionLeft continuedFractionRight
    grind
  · have h0 := continuedFractionAction_increasing hM h ht0 (y := 0) (by decide)
    have h1 := continuedFractionAction_increasing hM h (x := 1) (by decide) ht0
    unfold continuedFractionLeft continuedFractionRight
    grind

private theorem fraction_action_strict_bounds {M : ContinuedFractionMatrix} (hM : 0 < M.s)
    (hdet : M.p * M.s + 1 = M.q * M.r ∨ M.q * M.r + 1 = M.p * M.s)
    {t : Rat} (ht0 : 0 < t) (ht1 : t < 1) :
    continuedFractionLeft M < continuedFractionAction M t ∧
      continuedFractionAction M t < continuedFractionRight M := by
  rcases hdet with h | h
  · have h0 := (continuedFractionAction_decreasing hM h (Rat.le_of_lt ht0)
      (y := 0) (by decide)).mpr ht0
    have h1 := (continuedFractionAction_decreasing hM h (x := 1) (by decide)
      (Rat.le_of_lt ht0)).mpr ht1
    unfold continuedFractionLeft continuedFractionRight
    grind
  · have h0 := (continuedFractionAction_increasing hM h (x := 0) (by decide)
      (Rat.le_of_lt ht0)).mpr ht0
    have h1 := (continuedFractionAction_increasing hM h (Rat.le_of_lt ht0)
      (y := 1) (by decide)).mpr ht1
    unfold continuedFractionLeft continuedFractionRight
    grind

private theorem positive_digit_tail (b : Nat) {t : Rat} (ht : 0 ≤ t) :
    0 < 1 / ((b : Rat) + 1 + t) ∧ 1 / ((b : Rat) + 1 + t) ≤ 1 := by
  have hb := rational_nat_nonneg b
  have hd : 0 < (b : Rat) + 1 + t := by grind
  have hp : 0 < 1 / ((b : Rat) + 1 + t) := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr hd
  refine ⟨hp, ?_⟩
  have hc := Rat.lt_div_iff (a := 1) (b := 1) hd
  grind

private theorem positive_digit_tail_strict (b : Nat) {t : Rat} (ht : 0 < t) :
    0 < 1 / ((b : Rat) + 1 + t) ∧ 1 / ((b : Rat) + 1 + t) < 1 := by
  refine ⟨(positive_digit_tail b (Rat.le_of_lt ht)).1, ?_⟩
  have hb := rational_nat_nonneg b
  have hd : 0 < (b : Rat) + 1 + t := by grind
  rw [Rat.div_lt_iff hd]
  grind

/-- **Source:** Jech, Chapter 4, nested continued-fraction intervals, p.42.
**Statement:** Appending one positive digit moves the lower endpoint
rightward and the upper endpoint leftward.
**Proof:** Both new tail endpoints lie in the original unit tail interval,
and the fractional-linear map is monotone in one of the two orientations.
**Formalization:** This rational endpoint theorem transfers directly to closed real interval inclusion. -/
theorem continuedFractionMatrix_nested (b : Nat → Nat) (n : Nat) :
    continuedFractionLeft (continuedFractionMatrix b n) ≤
      continuedFractionLeft (continuedFractionMatrix b (n + 1)) ∧
    continuedFractionRight (continuedFractionMatrix b (n + 1)) ≤
      continuedFractionRight (continuedFractionMatrix b n) := by
  have hp := continuedFractionMatrix_den_pos b n
  have hd := continuedFractionMatrix_determinant b n
  have ht0 := positive_digit_tail (b n) (t := 0) (by decide)
  have ht1 := positive_digit_tail (b n) (t := 1) (by decide)
  have h0 := fraction_action_bounds hp hd (Rat.le_of_lt ht0.1) ht0.2
  have h1 := fraction_action_bounds hp hd (Rat.le_of_lt ht1.1) ht1.2
  rw [← continuedFractionAction_step hp (b n) (t := 0) (by decide)] at h0
  rw [← continuedFractionAction_step hp (b n) (t := 1) (by decide)] at h1
  change _ ≤ continuedFractionLeft (continuedFractionStep _ _) ∧
    continuedFractionRight (continuedFractionStep _ _) ≤ _
  unfold continuedFractionLeft continuedFractionRight
  unfold continuedFractionLeft continuedFractionRight at h0 h1
  grind

/-- **Source:** Jech, Chapter 4, strict interior of continued-fraction prefix intervals, p.42.
**Statement:** Appending two positive digits places both new endpoints
strictly inside the preceding prefix interval.
**Proof:** The inner reciprocal tail is positive, so the second reciprocal
tail belongs to the open unit interval; strict monotonicity gives the result.
**Formalization:** This strict containment later excludes every finite rational endpoint from an infinite expansion. -/
theorem continuedFractionMatrix_strict_nested (b : Nat → Nat) (n : Nat) :
    continuedFractionLeft (continuedFractionMatrix b n) <
      continuedFractionLeft (continuedFractionMatrix b (n + 2)) ∧
    continuedFractionRight (continuedFractionMatrix b (n + 2)) <
      continuedFractionRight (continuedFractionMatrix b n) := by
  have hp := continuedFractionMatrix_den_pos b n
  have hp' := continuedFractionMatrix_den_pos b (n + 1)
  have hd := continuedFractionMatrix_determinant b n
  have hinner0 := positive_digit_tail (b (n + 1)) (t := 0) (by decide)
  have hinner1 := positive_digit_tail (b (n + 1)) (t := 1) (by decide)
  have houter0 := positive_digit_tail_strict (b n) hinner0.1
  have houter1 := positive_digit_tail_strict (b n) hinner1.1
  have h0 := fraction_action_strict_bounds hp hd houter0.1 houter0.2
  have h1 := fraction_action_strict_bounds hp hd houter1.1 houter1.2
  rw [← continuedFractionAction_step hp (b n) (Rat.le_of_lt hinner0.1),
    ← continuedFractionAction_step (M := continuedFractionStep (continuedFractionMatrix b n) (b n))
      hp' (b (n + 1)) (t := 0) (by decide)] at h0
  rw [← continuedFractionAction_step hp (b n) (Rat.le_of_lt hinner1.1),
    ← continuedFractionAction_step (M := continuedFractionStep (continuedFractionMatrix b n) (b n))
      hp' (b (n + 1)) (t := 1) (by decide)] at h1
  change continuedFractionLeft (continuedFractionMatrix b n) <
    continuedFractionAction (continuedFractionMatrix b (n + 2)) 0 ∧
    continuedFractionAction (continuedFractionMatrix b (n + 2)) 0 <
    continuedFractionRight (continuedFractionMatrix b n) at h0
  change continuedFractionLeft (continuedFractionMatrix b n) <
    continuedFractionAction (continuedFractionMatrix b (n + 2)) 1 ∧
    continuedFractionAction (continuedFractionMatrix b (n + 2)) 1 <
    continuedFractionRight (continuedFractionMatrix b n) at h1
  change _ < min _ _ ∧ max _ _ < _
  grind only [Rat.min_def, Rat.max_def]

/-- **Source:** Jech, Chapter 4, exact size of continued-fraction intervals, p.42.
**Statement:** The width of a prefix interval is the reciprocal of
s times r+s, where r and s are its bottom continuants.
**Proof:** Cross multiply the endpoint difference and use absolute determinant one.
**Formalization:** The denominator is strictly positive, including the empty-prefix case. -/
theorem continuedFractionMatrix_width (b : Nat → Nat) (n : Nat) :
    let M := continuedFractionMatrix b n
    continuedFractionRight M - continuedFractionLeft M =
      1 / ((M.s : Rat) * ((M.r : Rat) + M.s)) := by
  let M := continuedFractionMatrix b n
  have hs : 0 < (M.s : Rat) := rational_nat_pos (continuedFractionMatrix_den_pos b n)
  have hr := rational_nat_nonneg M.r
  have hrs : 0 < (M.r : Rat) + M.s := by grind
  have hD := Rat.mul_pos hs hrs
  have he0 : continuedFractionAction M 0 * (M.s : Rat) = M.q := by
    rw [(continuedFractionAction_endpoints M).1]
    exact Rat.div_mul_cancel (Rat.ne_of_gt hs)
  have he1 : continuedFractionAction M 1 * ((M.r : Rat) + M.s) = (M.p : Rat) + M.q := by
    rw [(continuedFractionAction_endpoints M).2]
    exact Rat.div_mul_cancel (Rat.ne_of_gt hrs)
  have he0' := congrArg (fun x : Rat => x * ((M.r : Rat) + M.s)) he0
  have he1' := congrArg (fun x : Rat => x * (M.s : Rat)) he1
  apply rational_mul_cancel_right (Rat.ne_of_gt hD)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hD)]
  rcases continuedFractionMatrix_determinant b n with h | h
  · have ho := (continuedFractionAction_decreasing
      (continuedFractionMatrix_den_pos b n) h (x := 1) (y := 0)
      (by decide) (by decide)).mpr (by decide)
    have hdet := congrArg (fun k : Nat => (k : Rat)) h
    simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at hdet
    change (M.p : Rat) * M.s + 1 = (M.q : Rat) * M.r at hdet
    change continuedFractionAction M 1 < continuedFractionAction M 0 at ho
    change (continuedFractionRight M - continuedFractionLeft M) * _ = _
    unfold continuedFractionLeft continuedFractionRight
    grind
  · have ho := (continuedFractionAction_increasing
      (continuedFractionMatrix_den_pos b n) h (x := 0) (y := 1)
      (by decide) (by decide)).mpr (by decide)
    have hdet := congrArg (fun k : Nat => (k : Rat)) h
    simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at hdet
    change (M.q : Rat) * M.r + 1 = (M.p : Rat) * M.s at hdet
    change continuedFractionAction M 0 < continuedFractionAction M 1 at ho
    change (continuedFractionRight M - continuedFractionLeft M) * _ = _
    unfold continuedFractionLeft continuedFractionRight
    grind

/-- **Source:** Jech, Chapter 4, shrinking continued-fraction approximations, p.42.
**Statement:** The width of the length-n interval is at most 1/(n+1).
**Proof:** Its denominator product is at least the growing denominator sum.
**Formalization:** This bound is uniform over all positive digit streams. -/
theorem continuedFractionMatrix_width_bound (b : Nat → Nat) (n : Nat) :
    continuedFractionRight (continuedFractionMatrix b n) -
      continuedFractionLeft (continuedFractionMatrix b n) ≤ 1 / ((n : Rat) + 1) := by
  let M := continuedFractionMatrix b n
  have hs := continuedFractionMatrix_den_pos b n
  have hg := continuedFractionMatrix_den_growth b n
  have hm := Nat.mul_le_mul_right (M.r + M.s) (show 1 ≤ M.s from hs)
  have hN : n + 1 ≤ M.s * (M.r + M.s) := by
    change n + 1 ≤ M.r + M.s at hg
    omega
  have hD := Rat.natCast_le_natCast.mpr hN
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at hD
  have hn : 0 < (n : Rat) + 1 := by
    have hh := rational_nat_nonneg n
    grind
  have hpos : 0 < (M.s : Rat) * ((M.r : Rat) + M.s) := by grind
  rw [continuedFractionMatrix_width]
  change 1 / ((M.s : Rat) * ((M.r : Rat) + M.s)) ≤ _
  have hh := rational_div_compare (a := 1) (c := 1) hn hpos
  grind

/-- **Source:** Jech, Chapter 4, vanishing continued-fraction mesh, p.42.
**Statement:** Beyond a sufficiently long prefix, every interval width
is smaller than any prescribed positive rational.
**Proof:** Use an arbitrarily small dyadic reciprocal and the uniform 1/(n+1) width bound.
**Formalization:** The natural length bound is independent of the digit stream. -/
theorem continuedFractionMatrix_width_small {e : Rat} (he : 0 < e) :
    ∃ N : Nat, ∀ b : Nat → Nat, ∀ n, N ≤ n →
      continuedFractionRight (continuedFractionMatrix b n) -
        continuedFractionLeft (continuedFractionMatrix b n) < e := by
  obtain ⟨k, hk⟩ := dyadicRational_small he
  let N := 2 ^ (k + 1)
  have hN : 0 < N := Nat.pow_pos (by decide)
  refine ⟨N, ?_⟩
  intro b n hNn
  have hbound := continuedFractionMatrix_width_bound b n
  have hcmp : (N : Rat) < (n : Rat) + 1 := by
    have h := Rat.natCast_lt_natCast.mpr (Nat.lt_succ_of_le hNn)
    simpa only [Nat.succ_eq_add_one, Rat.natCast_add, Rat.natCast_ofNat] using h
  have hn : 0 < (n : Rat) + 1 := by
    have hp := rational_nat_pos hN
    grind
  have hsmall : 1 / ((n : Rat) + 1) < 1 / (N : Rat) := by
    rw [rational_div_compare hn (rational_nat_pos hN)]
    grind
  have hdy : 1 / (N : Rat) = dyadicRational k := by
    simp only [N, dyadicRational, Rat.natCast_pow, Rat.natCast_ofNat]
  rw [hdy] at hsmall
  grind

/-- **Source:** Jech, Chapter 4, rational exclusion by long continued-fraction prefixes, p.42.
**Statement:** A rational strictly inside the length-n prefix interval
has reduced denominator at least n+2.
**Proof:** Its endpoints are determinant-one neighbors. The Farey bound
and growing continuants force the claimed denominator lower bound.
**Formalization:** This supplies the contradiction used to prove irrationality of the eventual real limit. -/
theorem continuedFractionMatrix_rational_denominator (b : Nat → Nat) (n : Nat) (z : Rat)
    (hl : continuedFractionLeft (continuedFractionMatrix b n) < z)
    (hu : z < continuedFractionRight (continuedFractionMatrix b n)) : n + 2 ≤ z.den := by
  let M := continuedFractionMatrix b n
  have hs : 0 < M.s := continuedFractionMatrix_den_pos b n
  have hrs : 0 < M.r + M.s := by omega
  have hg : n + 1 ≤ M.r + M.s := continuedFractionMatrix_den_growth b n
  have hbound : M.s + (M.r + M.s) ≤ z.den := by
    rcases continuedFractionMatrix_determinant b n with h | h
    · have ho := (continuedFractionAction_decreasing hs h (x := 1) (y := 0)
        (by decide) (by decide)).mpr (by decide)
      have hl' : continuedFractionAction M 1 < z := by
        change continuedFractionLeft M < z at hl
        unfold continuedFractionLeft at hl
        grind
      have hu' : z < continuedFractionAction M 0 := by
        change z < continuedFractionRight M at hu
        unfold continuedFractionRight at hu
        grind
      rw [(continuedFractionAction_endpoints M).2] at hl'
      rw [(continuedFractionAction_endpoints M).1] at hu'
      have hdet : (M.p + M.q) * M.s + 1 = M.q * (M.r + M.s) := by
        change M.p * M.s + 1 = M.q * M.r at h
        grind
      have hden := rational_between_farey_denominator hrs hs hdet z
        (by simpa only [Rat.natCast_add] using hl') hu'
      omega
    · have ho := (continuedFractionAction_increasing hs h (x := 0) (y := 1)
        (by decide) (by decide)).mpr (by decide)
      have hl' : continuedFractionAction M 0 < z := by
        change continuedFractionLeft M < z at hl
        unfold continuedFractionLeft at hl
        grind
      have hu' : z < continuedFractionAction M 1 := by
        change z < continuedFractionRight M at hu
        unfold continuedFractionRight at hu
        grind
      rw [(continuedFractionAction_endpoints M).1] at hl'
      rw [(continuedFractionAction_endpoints M).2] at hu'
      have hdet : M.q * (M.r + M.s) + 1 = (M.p + M.q) * M.s := by
        change M.q * M.r + 1 = M.p * M.s at h
        grind
      exact rational_between_farey_denominator hs hrs hdet z hl'
        (by simpa only [Rat.natCast_add] using hu')
  omega

/-!
## Different next digits separate the intervals

For a fixed prefix, next digits $a$ and $b$ with $a<b$ prescribe
disjoint open tail intervals. Their endpoints may coincide when
the digits are consecutive, but only at a rational endpoint. The
prefix map either preserves or reverses their order, and still
keeps their interiors disjoint. Infinite expansions lie strictly
inside their intervals, so different next digits cannot produce
the same infinite value. This will prove uniqueness of the digit
stream and identify prefix cylinders with irrational open intervals.

<details class="proof" markdown="1">
<summary>Proof of sibling interval separation</summary>

In natural-entry notation the tail interval for entry $b$ has
endpoints $1/(b+2)$ and $1/(b+1)$. If $a<b$, then
$1/(b+1)\leq1/(a+2)$. Thus the entire open tail interval for $b$
lies below that for $a$. Apply the strict monotonicity or strict
antitonicity of the prefix map. Taking the lesser and greater
endpoints gives the claimed weak separation of closed intervals,
which is sufficient to separate their interiors.

</details>
-/

private theorem fraction_action_le_increasing {M : ContinuedFractionMatrix}
    (hM : 0 < M.s) (hdet : M.q * M.r + 1 = M.p * M.s)
    {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y) :
    continuedFractionAction M x ≤ continuedFractionAction M y := by
  have h := continuedFractionAction_increasing hM hdet hy hx
  grind

private theorem fraction_action_le_decreasing {M : ContinuedFractionMatrix}
    (hM : 0 < M.s) (hdet : M.p * M.s + 1 = M.q * M.r)
    {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y) :
    continuedFractionAction M y ≤ continuedFractionAction M x := by
  have h := continuedFractionAction_decreasing hM hdet hx hy
  grind

private theorem child_intervals_separated_lt {M : ContinuedFractionMatrix} (hM : 0 < M.s)
    (hdet : M.p * M.s + 1 = M.q * M.r ∨ M.q * M.r + 1 = M.p * M.s)
    {a b : Nat} (hab : a < b) :
    continuedFractionRight (continuedFractionStep M a) ≤ continuedFractionLeft (continuedFractionStep M b) ∨
      continuedFractionRight (continuedFractionStep M b) ≤ continuedFractionLeft (continuedFractionStep M a) := by
  let a0 : Rat := 1 / ((a : Rat) + 1 + 0)
  let a1 : Rat := 1 / ((a : Rat) + 1 + 1)
  let b0 : Rat := 1 / ((b : Rat) + 1 + 0)
  let b1 : Rat := 1 / ((b : Rat) + 1 + 1)
  have ha0 := (positive_digit_tail a (t := 0) (by decide)).1
  have ha1 := (positive_digit_tail a (t := 1) (by decide)).1
  have hb0 := (positive_digit_tail b (t := 0) (by decide)).1
  have hb1 := (positive_digit_tail b (t := 1) (by decide)).1
  have had0 : 0 < (a : Rat) + 1 + 0 := by have h := rational_nat_nonneg a; grind
  have had1 : 0 < (a : Rat) + 1 + 1 := by have h := rational_nat_nonneg a; grind
  have hbd0 : 0 < (b : Rat) + 1 + 0 := by have h := rational_nat_nonneg b; grind
  have hbd1 : 0 < (b : Rat) + 1 + 1 := by have h := rational_nat_nonneg b; grind
  have ha : a1 < a0 := by
    rw [rational_div_compare had1 had0]
    grind
  have hb : b1 < b0 := by
    rw [rational_div_compare hbd1 hbd0]
    grind
  have hab' : b0 ≤ a1 := by
    have hnat := Rat.natCast_le_natCast.mpr (Nat.succ_le_of_lt hab)
    simp only [Nat.succ_eq_add_one, Rat.natCast_add, Rat.natCast_ofNat] at hnat
    have hh := rational_div_compare (a := 1) (c := 1) had1 hbd0
    dsimp [b0, a1]
    grind
  have heA0 := continuedFractionAction_step hM a (t := 0) (by decide)
  have heA1 := continuedFractionAction_step hM a (t := 1) (by decide)
  have heB0 := continuedFractionAction_step hM b (t := 0) (by decide)
  have heB1 := continuedFractionAction_step hM b (t := 1) (by decide)
  change continuedFractionAction (continuedFractionStep M a) 0 = continuedFractionAction M a0 at heA0
  change continuedFractionAction (continuedFractionStep M a) 1 = continuedFractionAction M a1 at heA1
  change continuedFractionAction (continuedFractionStep M b) 0 = continuedFractionAction M b0 at heB0
  change continuedFractionAction (continuedFractionStep M b) 1 = continuedFractionAction M b1 at heB1
  unfold continuedFractionLeft continuedFractionRight
  rw [heA0, heA1, heB0, heB1]
  rcases hdet with hd | hd
  · have hoA := (continuedFractionAction_decreasing hM hd
      (Rat.le_of_lt ha0) (Rat.le_of_lt ha1)).mpr ha
    have hoB := (continuedFractionAction_decreasing hM hd
      (Rat.le_of_lt hb0) (Rat.le_of_lt hb1)).mpr hb
    have hsep := fraction_action_le_decreasing hM hd (Rat.le_of_lt hb0) (Rat.le_of_lt ha1) hab'
    change continuedFractionAction M a0 < continuedFractionAction M a1 at hoA
    change continuedFractionAction M b0 < continuedFractionAction M b1 at hoB
    change continuedFractionAction M a1 ≤ continuedFractionAction M b0 at hsep
    exact Or.inl (by grind only [Rat.min_def, Rat.max_def])
  · have hoA := (continuedFractionAction_increasing hM hd
      (Rat.le_of_lt ha1) (Rat.le_of_lt ha0)).mpr ha
    have hoB := (continuedFractionAction_increasing hM hd
      (Rat.le_of_lt hb1) (Rat.le_of_lt hb0)).mpr hb
    have hsep := fraction_action_le_increasing hM hd (Rat.le_of_lt hb0) (Rat.le_of_lt ha1) hab'
    change continuedFractionAction M a1 < continuedFractionAction M a0 at hoA
    change continuedFractionAction M b1 < continuedFractionAction M b0 at hoB
    change continuedFractionAction M b0 ≤ continuedFractionAction M a1 at hsep
    exact Or.inr (by grind only [Rat.min_def, Rat.max_def])

/-- **Source:** Jech, Chapter 4, uniqueness of continued-fraction digits, p.42.
**Statement:** Distinct next natural entries give prefix intervals
whose interiors are disjoint, as witnessed by weak endpoint separation.
**Proof:** Compare the entries and transport their ordered reciprocal
tail intervals through the determinant-one prefix map.
**Formalization:** Equality of neighboring endpoints is allowed; infinite values later use strict interior membership. -/
theorem continuedFractionStep_separated {M : ContinuedFractionMatrix} (hM : 0 < M.s)
    (hdet : M.p * M.s + 1 = M.q * M.r ∨ M.q * M.r + 1 = M.p * M.s)
    {a b : Nat} (hne : a ≠ b) :
    continuedFractionRight (continuedFractionStep M a) ≤ continuedFractionLeft (continuedFractionStep M b) ∨
      continuedFractionRight (continuedFractionStep M b) ≤ continuedFractionLeft (continuedFractionStep M a) := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact child_intervals_separated_lt hM hdet h
  · exact (child_intervals_separated_lt hM hdet h).symm

/-- **Source:** Jech, Chapter 4, refinement by longer continued-fraction prefixes, p.42.
**Statement:** Every later prefix has its lower endpoint at least the
earlier lower endpoint and its upper endpoint at most the earlier upper endpoint.
**Proof:** Iterate the one-step endpoint nesting theorem by natural induction.
**Formalization:** This comparison supports exact cylinder-versus-interval membership. -/
theorem continuedFractionMatrix_interval_mono (b : Nat → Nat) {m n : Nat} (hmn : m ≤ n) :
    continuedFractionLeft (continuedFractionMatrix b m) ≤ continuedFractionLeft (continuedFractionMatrix b n) ∧
      continuedFractionRight (continuedFractionMatrix b n) ≤ continuedFractionRight (continuedFractionMatrix b m) := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hmn
    exact ⟨Rat.le_refl, Rat.le_refl⟩
  | succ n ih =>
    rcases Nat.le_or_eq_of_le_succ hmn with h | h
    · have hprev := ih h
      have hnext := continuedFractionMatrix_nested b n
      exact ⟨Rat.le_trans hprev.1 hnext.1, Rat.le_trans hnext.2 hprev.2⟩
    · subst m
      exact ⟨Rat.le_refl, Rat.le_refl⟩

end Jech.Chapter04
