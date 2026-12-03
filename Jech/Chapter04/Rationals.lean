import Jech.Chapter04.Integers
import Init.Data.Rat.Lemmas

/-!
# Rational numbers and their order

## Reduced fractions as sets

Represent a rational number by an integer numerator and a positive
natural denominator, with their common factors cancelled. Thus the
pair for $a/b$ is admitted exactly when $b\ne0$ and
$\gcd(|a|,b)=1$. Requiring a positive denominator fixes the sign
convention, and reducing the fraction makes its representation unique.

The **rational carrier** is obtained by Separation from the internal
product of the integer set and $\omega$. In particular, it is a set
of actual ordered-pair codes in $V$. Core Lean's normalized rational
arithmetic has precisely these numerator and denominator conditions.
We prove an exact correspondence with that auxiliary representation,
then use its proved arithmetic laws for the internal operations.

The order of the rationals is especially important for this chapter.
It is linear, has no least or greatest element, and has a point strictly
between any two different ordered points. These properties will allow
Dedekind cuts to fill all its gaps and produce the real line.

<details class="proof" markdown="1">
<summary>Why the rational carrier is countable</summary>

The integer set and the natural set are countable, so their Cartesian
product is at most countable. The rational carrier is a subset of that
product, giving the same upper bound. Conversely, each natural number
gives a different rational with denominator one. These two injections
give a bijection with $\omega$ by Cantor–Bernstein.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, rational-number prerequisite for the
continuum and its completion, pp. 37–39.
**Definition:** A rational number is coded by its reduced integer numerator
and its positive natural denominator.
**Rationale:** Normalization makes the fractional representation unique.
**Formalization:** Both coordinates and their ordered pair are sets in V. -/
noncomputable def rationalCode (q : Rat) : V := kpair (integerCode q.num) (vnat q.den)

/-- **Source:** Jech, Chapter 4, the rational carrier, pp. 37–39.
**Definition:** Separate reduced numerator/nonzero-denominator pairs from
the product of the integer carrier and omega.
**Rationale:** A nonzero natural denominator is positive; coprimality removes
duplicate fractional representations.
**Formalization:** The bounding set exists before any external representation
is decoded, so this constructs an actual internal rational set. -/
noncomputable def rationalSet : V :=
  sep (prod integerSet omega) (fun p =>
    naturalValue (pairSecond p) ≠ 0 ∧
      (integerValue (pairFirst p)).natAbs.Coprime (naturalValue (pairSecond p)))

/-- **Source:** Jech, Chapter 4, rational representation prerequisite,
pp. 37–39. **Statement:** Every normalized rational has a code in the
internal rational carrier. **Proof:** Its two coordinates belong to the
product and satisfy nonzero-denominator and coprimality conditions.
**Formalization:** Uses the verified integer and natural coding identities. -/
theorem rationalCode_mem (q : Rat) : rationalCode q ∈ˢ (rationalSet : V) := by
  refine mem_sep.mpr ⟨kpair_mem_prod.mpr ⟨integerCode_mem q.num, vnat_mem_omega q.den⟩, ?_⟩
  simp only [rationalCode, pairSecond_kpair, pairFirst_kpair, naturalValue_vnat, integerValue_code]
  exact ⟨q.den_nz, q.reduced⟩

/-- **Source:** Jech, Chapter 4, rational representation prerequisite,
pp. 37–39. **Statement:** Equal internal rational codes represent equal
rational numbers. **Proof:** Ordered-pair equality gives equal numerators
and denominators, which determine a normalized rational.
**Formalization:** Proves injectivity of the actual pair encoding. -/
theorem rationalCode_injective {p q : Rat} (he : (rationalCode p : V) = rationalCode q) :
    p = q := by
  obtain ⟨hn, hd⟩ := kpair_inj he
  exact Rat.ext (integerCode_injective hn) (finiteOrdinal_eq_iff.mp hd)

/-- **Source:** Jech, Chapter 4, rational representation prerequisite,
pp. 37–39. **Statement:** The members of the rational carrier are exactly
the normalized rational codes.
**Proof:** Decode the integer and natural coordinates of a member; its
separation conditions construct the corresponding normalized rational.
**Formalization:** Proves surjectivity, with no unbounded image of an external type. -/
theorem mem_rationalSet {x : V} :
    x ∈ˢ (rationalSet : V) ↔ ∃ q : Rat, x = rationalCode q := by
  constructor
  · intro hx
    obtain ⟨hp, hc⟩ := mem_sep.mp hx
    obtain ⟨z, hz, n, hn, rfl⟩ := mem_prod.mp hp
    obtain ⟨a, rfl⟩ := mem_integerSet.mp hz
    obtain ⟨b, rfl⟩ := mem_omega_iff.mp hn
    simp only [pairSecond_kpair, pairFirst_kpair, naturalValue_vnat, integerValue_code] at hc
    exact ⟨⟨a, b, hc.1, hc.2⟩, rfl⟩
  · rintro ⟨q, rfl⟩
    exact rationalCode_mem q

/-- **Source:** Jech, Chapter 4, rational representation bridge,
pp. 37–39. **Definition:** Decode the unique normalized rational represented
by an internal rational member, returning zero outside the carrier.
**Rationale:** The two proved directions of the coding determine this value.
**Formalization:** This auxiliary description has an irrelevant off-carrier default. -/
noncomputable def rationalValue (x : V) : Rat := by
  classical
  exact if h : ∃ q : Rat, x = rationalCode q then Classical.choose h else 0

/-- **Source:** Jech, Chapter 4, rational representation bridge,
pp. 37–39. **Statement:** Decoding a rational code returns the original
rational. **Proof:** Code injectivity identifies the unique witness.
**Formalization:** Gives exact arithmetic-value preservation. -/
theorem rationalValue_code (q : Rat) : rationalValue (rationalCode q : V) = q := by
  classical
  have he : ∃ p : Rat, (rationalCode q : V) = rationalCode p := ⟨q, rfl⟩
  rw [rationalValue, dite_eq_left he]
  exact (rationalCode_injective (Classical.choose_spec he)).symm

/-- **Source:** Jech, Chapter 4, rational representation bridge,
pp. 37–39. **Statement:** Re-encoding the value of a rational-carrier member
recovers the same internal set. **Proof:** Name the member and decode its code.
**Formalization:** Completes the two-sided correspondence. -/
theorem rationalCode_value {x : V} (hx : x ∈ˢ (rationalSet : V)) :
    rationalCode (rationalValue x) = x := by
  obtain ⟨q, rfl⟩ := mem_rationalSet.mp hx
  rw [rationalValue_code]

/-- **Source:** Jech, Chapter 4, rational representation bridge,
pp. 37–39. **Statement:** Equal decoded rational values identify members
of the rational carrier. **Proof:** Re-encode them.
**Formalization:** Equality is recovered in the canonical set universe. -/
theorem rationalValue_injective {x y : V} (hx : x ∈ˢ (rationalSet : V))
    (hy : y ∈ˢ (rationalSet : V)) (he : rationalValue x = rationalValue y) : x = y := by
  rw [← rationalCode_value hx, ← rationalCode_value hy, he]

/-- **Source:** Jech, Chapter 4, countability of Q, pp. 37–38.
**Statement:** The internal rational set is countable.
**Proof:** It is a subset of the countable integer-natural product, and
natural numbers inject through denominator-one rational codes.
**Formalization:** Cantor–Bernstein supplies an internal bijection with omega. -/
theorem rational_countable : CountableSet (rationalSet : V) := by
  have hu : AtMostCountable (rationalSet : V) :=
    atMostCountable_subset
      (atMostCountable_prod (Or.inr integer_countable) (Or.inr omega_countable))
      (fun _ hx => (mem_sep.mp hx).1)
  apply cantor_bernstein hu.cardinalLE
  refine ⟨graph omega (fun n => rationalCode (Rat.ofInt (Int.ofNat (naturalValue n)))),
    graph_isInjectionFrom (fun _ _ => rationalCode_mem _) ?_⟩
  intro n m hn hm he
  have hq := rationalCode_injective he
  have hz := congrArg Rat.num hq
  exact naturalValue_injective hn hm (Int.ofNat.inj hz)

/-!
## Density and the absence of endpoints

**Proposition.** The rational order is a countable dense linear order
with neither a first nor a last point.

<details class="proof" markdown="1">
<summary>Proof</summary>

Linearity is the usual comparison of rational values, transported
through the exact coding. If $a<b$, their midpoint $(a+b)/2$ lies
strictly between them: multiplying by the positive number two reduces
the two inequalities to $a+a<a+b$ and $a+b<b+b$. For any rational
$a$, the points $a-1$ and $a+1$ are strictly below and above it.
All these constructions are rational, so their internal codes provide
the required points in the carrier.

</details>
-/

/-- **Source:** Jech, Chapter 4, ordering of Q, pp. 38–39.
**Definition:** Compare rational codes by their decoded rational values.
**Rationale:** This is the familiar order of normalized fractions.
**Formalization:** Carrier-relative statements use the actual rational set. -/
def RationalLT (x y : V) : Prop := rationalValue x < rationalValue y

/-- **Source:** Jech, Chapter 4, rational-order bridge, pp. 38–39.
**Statement:** Rational coding preserves and reflects strict order.
**Proof:** Decode both rational names.
**Formalization:** The result is an equivalence, suitable for order transport. -/
theorem rationalCode_lt_iff (p q : Rat) :
    RationalLT (rationalCode p : V) (rationalCode q) ↔ p < q := by
  unfold RationalLT
  rw [rationalValue_code, rationalValue_code]

private theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c := by
  apply Rat.lt_iff_le_and_not_ge.mpr
  refine ⟨Rat.le_trans (Rat.le_of_lt hab) (Rat.le_of_lt hbc), ?_⟩
  intro hca
  exact (Rat.not_le.mpr hab) (Rat.le_trans (Rat.le_of_lt hbc) hca)

/-- **Source:** Jech, Chapter 4, ordering of Q, pp. 38–39.
**Statement:** The rational-code order is a strict linear order.
**Proof:** Transfer rational irreflexivity, transitivity, and total comparison;
code/value injectivity recovers equality in the middle case.
**Formalization:** Uses the established carrier-relative Chapter 2 order interface. -/
theorem rational_linearOrder : IsLinearOrderOn (RationalLT (V := V)) rationalSet := by
  refine { irrefl := ?_, trans := ?_, trichotomy := ?_ }
  · intro x _
    exact Rat.lt_irrefl
  · intro x y z _ _ _ hxy hyz
    exact rat_lt_trans hxy hyz
  · intro x y hx hy
    rcases Rat.le_total (a := rationalValue x) (b := rationalValue y) with h | h
    · rcases Rat.le_iff_lt_or_eq.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (rationalValue_injective hx hy h))
    · rcases Rat.le_iff_lt_or_eq.mp h with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl (rationalValue_injective hx hy h.symm))

private theorem rat_midpoint_between {a b : Rat} (hab : a < b) :
    a < (a + b) / 2 ∧ (a + b) / 2 < b := by
  have htwo : (0 : Rat) < 2 := by decide
  have he : (2 : Rat) = 1 + 1 := Rat.intCast_add 1 1
  constructor
  · apply (Rat.lt_div_iff htwo).mpr
    rw [he, Rat.mul_add, Rat.mul_one]
    exact Rat.add_lt_add_left.mpr hab
  · apply (Rat.div_lt_iff htwo).mpr
    rw [he, Rat.mul_add, Rat.mul_one]
    exact Rat.add_lt_add_right.mpr hab

/-- **Source:** Jech, Chapter 4, density of Q and Definition 4.2,
pp. 38–39. **Statement:** Between two strictly ordered rational codes lies
another rational code. **Proof:** Encode their rational midpoint.
**Formalization:** The witness belongs to the actual internal carrier. -/
theorem rational_between {a b : V} (ha : a ∈ˢ (rationalSet : V))
    (hb : b ∈ˢ (rationalSet : V)) (hab : RationalLT a b) :
    ∃ c, c ∈ˢ (rationalSet : V) ∧ RationalLT a c ∧ RationalLT c b := by
  obtain ⟨p, rfl⟩ := mem_rationalSet.mp ha
  obtain ⟨q, rfl⟩ := mem_rationalSet.mp hb
  have h := rat_midpoint_between ((rationalCode_lt_iff p q).mp hab)
  exact ⟨rationalCode ((p + q) / 2), rationalCode_mem _,
    (rationalCode_lt_iff _ _).mpr h.1, (rationalCode_lt_iff _ _).mpr h.2⟩

private theorem rat_lt_add_one (q : Rat) : q < q + 1 := by
  have h := (Rat.add_lt_add_left (a := 0) (b := 1) (c := q)).mpr (by decide : (0 : Rat) < 1)
  simpa only [Rat.add_zero] using h

/-- **Source:** Jech, Chapter 4, absence of rational endpoints, p. 38.
**Statement:** Each rational-carrier member has a strictly smaller member.
**Proof:** Subtract one from its rational value and encode the result.
**Formalization:** Supplies the source carrier's lower-endpoint witness. -/
theorem rational_below {a : V} (ha : a ∈ˢ (rationalSet : V)) :
    ∃ b, b ∈ˢ (rationalSet : V) ∧ RationalLT b a := by
  obtain ⟨q, rfl⟩ := mem_rationalSet.mp ha
  refine ⟨rationalCode (q - 1), rationalCode_mem _, (rationalCode_lt_iff _ _).mpr ?_⟩
  exact Rat.sub_lt_iff.mpr (rat_lt_add_one q)

/-- **Source:** Jech, Chapter 4, absence of rational endpoints, p. 38.
**Statement:** Each rational-carrier member has a strictly larger member.
**Proof:** Add one to its rational value and encode the result.
**Formalization:** Supplies the upper-endpoint witness independently of completion. -/
theorem rational_above {a : V} (ha : a ∈ˢ (rationalSet : V)) :
    ∃ b, b ∈ˢ (rationalSet : V) ∧ RationalLT a b := by
  obtain ⟨q, rfl⟩ := mem_rationalSet.mp ha
  exact ⟨rationalCode (q + 1), rationalCode_mem _,
    (rationalCode_lt_iff _ _).mpr (rat_lt_add_one q)⟩

/-!
## The ordered-field operations

The field operations are addition, multiplication, additive inverse, and
reciprocal. We take the reciprocal of zero to be zero as a harmless
totalization; the identity $q\,q^{-1}=1$ is asserted only when
$q\ne0$. Subtraction and division are derived in the usual way.

**Proposition.** With these operations and the rational order, the
internal rational carrier is an ordered field. The integer embedding
preserves zero, one, addition, multiplication, and order. Natural
numbers embed through this same integer inclusion.

An ordered-field package below merely groups the familiar laws on a
stated carrier. It is not an additional axiom: the theorem for the
rational carrier proves every field and order law from the exact
normalized-fraction bridge. All the operations also have internal graph
witnesses on their corresponding domains.

<details class="proof" markdown="1">
<summary>Proof of the field laws</summary>

For each operation, decoding its output yields the corresponding
ordinary rational operation on the decoded inputs. Name the finitely
many inputs by their unique normalized fractions and apply the proved
core rational identity. Equality of rational values gives equality of
their internal codes. Positivity and invariance of inequalities under
addition transfer through the order equivalence in the same way.

The embedding of an integer is its fraction with denominator one.
The fraction identities for integer addition and multiplication prove
that this is a ring embedding, and cross multiplication by the unit
denominators proves preservation and reflection of order.

</details>
-/

/-- **Source:** Jech, Chapter 4, ordered-field characterization of the
number systems, pp. 37–38.
**Definition:** An ordered field on an internal carrier has closed field
operations, the commutative field identities, a strict linear order,
positive unit, translation invariance, and positivity of products.
**Rationale:** This records exactly the algebraic properties used in the chapter.
**Formalization:** The record packages propositions; the concrete rational
instance below proves all fields, and operation graphs are separately constructed. -/
structure IsOrderedFieldOn (r : V → V → Prop) (A zero one : V)
    (add mul : V → V → V) (neg inv : V → V) : Prop extends IsLinearOrderOn r A where
  zero_mem : zero ∈ˢ A
  one_mem : one ∈ˢ A
  add_closed : ∀ {a b}, a ∈ˢ A → b ∈ˢ A → add a b ∈ˢ A
  mul_closed : ∀ {a b}, a ∈ˢ A → b ∈ˢ A → mul a b ∈ˢ A
  neg_closed : ∀ {a}, a ∈ˢ A → neg a ∈ˢ A
  inv_closed : ∀ {a}, a ∈ˢ A → inv a ∈ˢ A
  add_assoc : ∀ {a b c}, a ∈ˢ A → b ∈ˢ A → c ∈ˢ A → add (add a b) c = add a (add b c)
  add_comm : ∀ {a b}, a ∈ˢ A → b ∈ˢ A → add a b = add b a
  add_zero : ∀ {a}, a ∈ˢ A → add a zero = a
  neg_add_cancel : ∀ {a}, a ∈ˢ A → add (neg a) a = zero
  mul_assoc : ∀ {a b c}, a ∈ˢ A → b ∈ˢ A → c ∈ˢ A → mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ {a b}, a ∈ˢ A → b ∈ˢ A → mul a b = mul b a
  mul_one : ∀ {a}, a ∈ˢ A → mul a one = a
  mul_add : ∀ {a b c}, a ∈ˢ A → b ∈ˢ A → c ∈ˢ A →
    mul a (add b c) = add (mul a b) (mul a c)
  inv_zero : inv zero = zero
  mul_inv_cancel : ∀ {a}, a ∈ˢ A → a ≠ zero → mul a (inv a) = one
  zero_lt_one : r zero one
  add_lt_add_left : ∀ {a b c}, a ∈ˢ A → b ∈ˢ A → c ∈ˢ A →
    r a b → r (add c a) (add c b)
  mul_pos : ∀ {a b}, a ∈ˢ A → b ∈ˢ A → r zero a → r zero b → r zero (mul a b)

/-- **Source:** Jech, Chapter 4, rational field prerequisite, pp. 37–39.
**Definition:** Rational zero is the reduced fraction zero over one.
**Rationale:** It is the field's additive identity.
**Formalization:** Its code belongs to the internal rational carrier. -/
noncomputable def rationalZero : V := rationalCode 0

/-- **Source:** Jech, Chapter 4, rational field prerequisite, pp. 37–39.
**Definition:** Rational one is the reduced fraction one over one.
**Rationale:** It is the field's multiplicative identity.
**Formalization:** Uses the same normalized pair convention as every rational. -/
noncomputable def rationalOne : V := rationalCode 1

/-- **Source:** Jech, Chapter 4, rational field prerequisite, pp. 37–39.
**Definition:** Add two rational codes by encoding the sum of their values.
**Rationale:** Core normalized addition supplies the reduced result.
**Formalization:** The associated restricted graph is an internal function. -/
noncomputable def rationalAdd (x y : V) : V := rationalCode (rationalValue x + rationalValue y)

/-- **Source:** Jech, Chapter 4, rational field prerequisite, pp. 37–39.
**Definition:** Multiply rational codes by encoding their value product.
**Rationale:** Normalization keeps the result in the reduced carrier.
**Formalization:** No alternative number universe enters the result. -/
noncomputable def rationalMul (x y : V) : V := rationalCode (rationalValue x * rationalValue y)

/-- **Source:** Jech, Chapter 4, rational field prerequisite, pp. 37–39.
**Definition:** Negate a rational code by encoding the negated value.
**Rationale:** This gives its additive inverse.
**Formalization:** Totalized off the carrier without affecting its internal graph. -/
noncomputable def rationalNeg (x : V) : V := rationalCode (-rationalValue x)

/-- **Source:** Jech, Chapter 4, rational field prerequisite, pp. 37–39.
**Definition:** Take the reciprocal of a rational value and encode it.
**Rationale:** Nonzero rationals have multiplicative inverses.
**Formalization:** Zero has reciprocal zero; cancellation requires nonzero input. -/
noncomputable def rationalInv (x : V) : V := rationalCode (rationalValue x)⁻¹

/-- **Source:** Jech, Chapter 4, rational arithmetic prerequisite, pp. 37–39.
**Definition:** Subtract rational values and encode the result.
**Rationale:** This operation agrees with addition of the additive inverse.
**Formalization:** Its exact code-preservation law is proved below. -/
noncomputable def rationalSub (x y : V) : V := rationalCode (rationalValue x - rationalValue y)

/-- **Source:** Jech, Chapter 4, rational arithmetic prerequisite, pp. 37–39.
**Definition:** Divide rational values and encode the result.
**Rationale:** This agrees with multiplication by the reciprocal.
**Formalization:** As for core rational division, a zero divisor gives zero. -/
noncomputable def rationalDiv (x y : V) : V := rationalCode (rationalValue x / rationalValue y)

/-- **Source:** Jech, Chapter 4, rational arithmetic representation bridge,
pp. 37–39. **Statement:** Addition preserves the represented rational sum.
**Proof:** Decode both names. **Formalization:** An exact internal equality. -/
theorem rationalAdd_code (p q : Rat) :
    rationalAdd (rationalCode p : V) (rationalCode q) = rationalCode (p + q) := by
  unfold rationalAdd
  rw [rationalValue_code, rationalValue_code]

/-- **Source:** Jech, Chapter 4, rational arithmetic representation bridge,
pp. 37–39. **Statement:** Multiplication preserves the represented product.
**Proof:** Decode both names. **Formalization:** Includes zero products. -/
theorem rationalMul_code (p q : Rat) :
    rationalMul (rationalCode p : V) (rationalCode q) = rationalCode (p * q) := by
  unfold rationalMul
  rw [rationalValue_code, rationalValue_code]

/-- **Source:** Jech, Chapter 4, rational arithmetic representation bridge,
pp. 37–39. **Statement:** Negation preserves the represented additive inverse.
**Proof:** Decode the name. **Formalization:** An exact operation bridge. -/
theorem rationalNeg_code (p : Rat) :
    rationalNeg (rationalCode p : V) = rationalCode (-p) := by
  unfold rationalNeg
  rw [rationalValue_code]

/-- **Source:** Jech, Chapter 4, rational arithmetic representation bridge,
pp. 37–39. **Statement:** Reciprocal preserves the represented inverse.
**Proof:** Decode the name. **Formalization:** Preserves the zero convention too. -/
theorem rationalInv_code (p : Rat) :
    rationalInv (rationalCode p : V) = rationalCode p⁻¹ := by
  unfold rationalInv
  rw [rationalValue_code]

/-- **Source:** Jech, Chapter 4, rational arithmetic representation bridge,
pp. 37–39. **Statement:** Subtraction preserves the represented difference.
**Proof:** Decode both names. **Formalization:** Useful for order and metric formulas. -/
theorem rationalSub_code (p q : Rat) :
    rationalSub (rationalCode p : V) (rationalCode q) = rationalCode (p - q) := by
  unfold rationalSub
  rw [rationalValue_code, rationalValue_code]

/-- **Source:** Jech, Chapter 4, rational arithmetic representation bridge,
pp. 37–39. **Statement:** Division preserves the represented quotient.
**Proof:** Decode both names. **Formalization:** Nonzero hypotheses are required
only for subsequent cancellation laws. -/
theorem rationalDiv_code (p q : Rat) :
    rationalDiv (rationalCode p : V) (rationalCode q) = rationalCode (p / q) := by
  unfold rationalDiv
  rw [rationalValue_code, rationalValue_code]

/-- **Source:** Jech, Chapter 4, rational field construction, pp. 37–39.
**Statement:** The internal rational carrier with its defined operations
is an ordered field. **Proof:** Transport each checked normalized-rational
field identity and order law through the exact code/value correspondence.
**Formalization:** Every required property of the field package is proved;
none is supplied as an additional assumption. -/
theorem rational_orderedField :
    IsOrderedFieldOn (RationalLT (V := V)) rationalSet rationalZero rationalOne
      rationalAdd rationalMul rationalNeg rationalInv := by
  refine {
    toIsLinearOrderOn := rational_linearOrder
    zero_mem := rationalCode_mem 0
    one_mem := rationalCode_mem 1
    add_closed := fun _ _ => rationalCode_mem _
    mul_closed := fun _ _ => rationalCode_mem _
    neg_closed := fun _ => rationalCode_mem _
    inv_closed := fun _ => rationalCode_mem _
    add_assoc := ?_
    add_comm := ?_
    add_zero := ?_
    neg_add_cancel := ?_
    mul_assoc := ?_
    mul_comm := ?_
    mul_one := ?_
    mul_add := ?_
    inv_zero := ?_
    mul_inv_cancel := ?_
    zero_lt_one := (rationalCode_lt_iff 0 1).mpr (by decide)
    add_lt_add_left := ?_
    mul_pos := ?_ }
  · intro x y z hx hy hz
    obtain ⟨a, rfl⟩ := mem_rationalSet.mp hx
    obtain ⟨b, rfl⟩ := mem_rationalSet.mp hy
    obtain ⟨c, rfl⟩ := mem_rationalSet.mp hz
    simp only [rationalAdd_code, Rat.add_assoc]
  · intro x y hx hy
    obtain ⟨a, rfl⟩ := mem_rationalSet.mp hx
    obtain ⟨b, rfl⟩ := mem_rationalSet.mp hy
    simp only [rationalAdd_code, Rat.add_comm a b]
  · intro x hx
    obtain ⟨a, rfl⟩ := mem_rationalSet.mp hx
    simp only [rationalZero, rationalAdd_code, Rat.add_zero]
  · intro x hx
    obtain ⟨a, rfl⟩ := mem_rationalSet.mp hx
    simp only [rationalNeg_code, rationalAdd_code, Rat.neg_add_cancel, rationalZero]
  · intro x y z hx hy hz
    obtain ⟨a, rfl⟩ := mem_rationalSet.mp hx
    obtain ⟨b, rfl⟩ := mem_rationalSet.mp hy
    obtain ⟨c, rfl⟩ := mem_rationalSet.mp hz
    simp only [rationalMul_code, Rat.mul_assoc]
  · intro x y hx hy
    obtain ⟨a, rfl⟩ := mem_rationalSet.mp hx
    obtain ⟨b, rfl⟩ := mem_rationalSet.mp hy
    simp only [rationalMul_code, Rat.mul_comm a b]
  · intro x hx
    obtain ⟨a, rfl⟩ := mem_rationalSet.mp hx
    simp only [rationalOne, rationalMul_code, Rat.mul_one]
  · intro x y z hx hy hz
    obtain ⟨a, rfl⟩ := mem_rationalSet.mp hx
    obtain ⟨b, rfl⟩ := mem_rationalSet.mp hy
    obtain ⟨c, rfl⟩ := mem_rationalSet.mp hz
    simp only [rationalMul_code, rationalAdd_code, Rat.mul_add]
  · simp only [rationalZero, rationalInv_code, Rat.inv_zero]
  · intro x hx hne
    obtain ⟨a, rfl⟩ := mem_rationalSet.mp hx
    have ha : a ≠ 0 := fun h => hne (congrArg rationalCode h)
    simp only [rationalInv_code, rationalMul_code, Rat.mul_inv_cancel a ha, rationalOne]
  · intro x y z hx hy hz hxy
    obtain ⟨a, rfl⟩ := mem_rationalSet.mp hx
    obtain ⟨b, rfl⟩ := mem_rationalSet.mp hy
    obtain ⟨c, rfl⟩ := mem_rationalSet.mp hz
    rw [rationalAdd_code, rationalAdd_code, rationalCode_lt_iff]
    exact Rat.add_lt_add_left.mpr ((rationalCode_lt_iff a b).mp hxy)
  · intro x y hx hy hxpos hypos
    obtain ⟨a, rfl⟩ := mem_rationalSet.mp hx
    obtain ⟨b, rfl⟩ := mem_rationalSet.mp hy
    rw [rationalMul_code]
    exact (rationalCode_lt_iff 0 (a * b)).mpr
      (Rat.mul_pos ((rationalCode_lt_iff 0 a).mp hxpos)
        ((rationalCode_lt_iff 0 b).mp hypos))

/-- **Source:** Jech, Chapter 4, internal rational operations, pp. 37–39.
**Statement:** Any transported binary rational operation has an internal
function graph on the rational square.
**Proof:** Every output is a rational code.
**Formalization:** Addition, multiplication, subtraction, and division are
instances; Replacement is used only over the given internal domain. -/
theorem rational_binary_graph (F : Rat → Rat → Rat) :
    IsFunctionFrom
      (graph (prod (rationalSet : V) rationalSet)
        (fun p => rationalCode (F (rationalValue (pairFirst p)) (rationalValue (pairSecond p)))))
      (prod rationalSet rationalSet) rationalSet :=
  graph_isFunctionFrom (fun _ _ => rationalCode_mem _)

/-- **Source:** Jech, Chapter 4, internal rational operations, pp. 37–39.
**Statement:** Any transported unary rational operation has an internal
function graph on the rational carrier.
**Proof:** Every output is a rational code.
**Formalization:** In particular negation and reciprocal are internal functions. -/
theorem rational_unary_graph (F : Rat → Rat) :
    IsFunctionFrom (graph (rationalSet : V) (fun x => rationalCode (F (rationalValue x))))
      rationalSet rationalSet := graph_isFunctionFrom (fun _ _ => rationalCode_mem _)

/-- **Source:** Jech, Chapter 4, rational arithmetic prerequisite, pp. 37–39.
**Statement:** Internal subtraction is addition of the negative, and
internal division is multiplication by the reciprocal.
**Proof:** Name the two inputs and transfer the normalized rational identities.
**Formalization:** Connects the convenient derived operations to the field package. -/
theorem rational_sub_div_def {x y : V} (hx : x ∈ˢ (rationalSet : V))
    (hy : y ∈ˢ (rationalSet : V)) :
    rationalSub x y = rationalAdd x (rationalNeg y) ∧
      rationalDiv x y = rationalMul x (rationalInv y) := by
  obtain ⟨a, rfl⟩ := mem_rationalSet.mp hx
  obtain ⟨b, rfl⟩ := mem_rationalSet.mp hy
  constructor
  · simp only [rationalSub_code, rationalNeg_code, rationalAdd_code, Rat.sub_eq_add_neg]
  · simp only [rationalDiv_code, rationalInv_code, rationalMul_code, Rat.div_def]

/-- **Source:** Jech, Chapter 4, inclusion of integers among rationals,
pp. 37–39, 44. **Definition:** Regard an internal integer as a rational
with denominator one. **Rationale:** This is the usual integer embedding.
**Formalization:** The input and output carriers remain distinct internal sets. -/
noncomputable def rationalInt (z : V) : V := rationalCode (Rat.ofInt (integerValue z))

/-- **Source:** Jech, Chapter 4, inclusion of natural numbers among rationals,
pp. 37–39. **Definition:** Regard a natural ordinal as its nonnegative
integer value divided by one. **Rationale:** This gives the natural-number
scale used by Archimedean bounds. **Formalization:** The natural input is an element of omega. -/
noncomputable def rationalNat (n : V) : V := rationalCode (Rat.ofInt (Int.ofNat (naturalValue n)))

/-- **Source:** Jech, Chapter 4, integer-rational bridge, pp. 37–39.
**Statement:** The internal integer embedding agrees with core integer casting.
**Proof:** Decode the integer name.
**Formalization:** Identifies the numerator-one-denominator representation exactly. -/
theorem rationalInt_code (z : Int) :
    rationalInt (integerCode z : V) = rationalCode (z : Rat) := by
  unfold rationalInt
  rw [integerValue_code]
  rfl

/-- **Source:** Jech, Chapter 4, natural-rational bridge, pp. 37–39.
**Statement:** The internal natural embedding agrees with the ordinary
natural rational value. **Proof:** Decode the numeral.
**Formalization:** Connects ordinal numerals to the rational arithmetic scale. -/
theorem rationalNat_vnat (n : Nat) :
    rationalNat (vnat n : V) = rationalCode (n : Rat) := by
  unfold rationalNat
  rw [naturalValue_vnat]
  rfl

/-- **Source:** Jech, Chapter 4, integer inclusion in Q, pp. 37–39.
**Statement:** The integer embedding has an internal injection graph.
**Proof:** Every output is rational; equality of rational values recovers
equal integer values and then equal original codes.
**Formalization:** This supplies the exact set-coded inclusion map. -/
theorem rationalInt_isInjectionFrom :
    IsInjectionFrom (graph (integerSet : V) rationalInt) integerSet rationalSet := by
  refine graph_isInjectionFrom (fun _ _ => rationalCode_mem _) ?_
  intro x y hx hy he
  have hq := rationalCode_injective he
  exact integerValue_injective hx hy (Rat.intCast_inj.mp hq)

/-- **Source:** Jech, Chapter 4, natural inclusion in Q, pp. 37–39.
**Statement:** The natural embedding has an internal injection graph.
**Proof:** Equality of natural rational values identifies their unique
natural indices. **Formalization:** Domain is the canonical internal omega. -/
theorem rationalNat_isInjectionFrom :
    IsInjectionFrom (graph (omega : V) rationalNat) omega rationalSet := by
  refine graph_isInjectionFrom (fun _ _ => rationalCode_mem _) ?_
  intro x y hx hy he
  have hq := rationalCode_injective he
  exact naturalValue_injective hx hy (Rat.natCast_inj.mp hq)

/-- **Source:** Jech, Chapter 4, integer inclusion in Q, pp. 37–39.
**Statement:** The integer embedding preserves and reflects strict order.
**Proof:** Denominator-one rational comparison is integer comparison.
**Formalization:** A relation equivalence on the named inclusion map. -/
theorem rationalInt_order_iff (x y : V) :
    RationalLT (rationalInt x) (rationalInt y) ↔ IntegerLT x y := by
  unfold RationalLT rationalInt IntegerLT
  rw [rationalValue_code, rationalValue_code]
  exact Rat.intCast_lt_intCast

/-- **Source:** Jech, Chapter 4, natural inclusion in Q, pp. 37–39.
**Statement:** Rational order of natural embeddings is exactly membership
order of their natural ordinals. **Proof:** Name both natural ordinals and
use the finite-ordinal and rational-cast order correspondences.
**Formalization:** Connects the arithmetic scale to the earlier set-theoretic order. -/
theorem rationalNat_order_iff {n m : V} (hn : n ∈ˢ (omega : V))
    (hm : m ∈ˢ (omega : V)) : RationalLT (rationalNat n) (rationalNat m) ↔ n ∈ˢ m := by
  obtain ⟨i, rfl⟩ := mem_omega_iff.mp hn
  obtain ⟨j, rfl⟩ := mem_omega_iff.mp hm
  rw [rationalNat_vnat, rationalNat_vnat, rationalCode_lt_iff,
    Rat.natCast_lt_natCast, finiteOrdinal_mem_iff]

/-- **Source:** Jech, Chapter 4, integer field inclusion, pp. 37–39.
**Statement:** The integer embedding preserves zero and one.
**Proof:** Their denominator-one casts are rational zero and one.
**Formalization:** Both equalities are internal set equalities. -/
theorem rationalInt_zero_one :
    rationalInt (integerZero : V) = rationalZero ∧ rationalInt (integerOne : V) = rationalOne :=
  ⟨rationalInt_code 0, rationalInt_code 1⟩

/-- **Source:** Jech, Chapter 4, integer field inclusion, pp. 37–39, 44.
**Statement:** The integer embedding preserves addition, multiplication,
and additive inverses. **Proof:** Use exact operation bridges and the
proved core integer-cast identities.
**Formalization:** Supplies the algebra needed for integer-coefficient expressions. -/
theorem rationalInt_arithmetic {x y : V} (hx : x ∈ˢ (integerSet : V))
    (hy : y ∈ˢ (integerSet : V)) :
    rationalInt (integerAdd x y) = rationalAdd (rationalInt x) (rationalInt y) ∧
      rationalInt (integerMul x y) = rationalMul (rationalInt x) (rationalInt y) ∧
      rationalInt (integerNeg x) = rationalNeg (rationalInt x) := by
  obtain ⟨a, rfl⟩ := mem_integerSet.mp hx
  obtain ⟨b, rfl⟩ := mem_integerSet.mp hy
  refine ⟨?_, ?_, ?_⟩
  · simp only [integerAdd_code, rationalInt_code, rationalAdd_code, Rat.intCast_add]
  · simp only [integerMul_code, rationalInt_code, rationalMul_code, Rat.intCast_mul]
  · simp only [integerNeg_code, rationalInt_code, rationalNeg_code, Rat.intCast_neg]

/-!
## The natural-number scale is unbounded

**Proposition.** Every rational lies below some natural-number rational.
Moreover, for every positive rational $\varepsilon$, some positive
integer reciprocal $1/n$ is positive and smaller than $\varepsilon$.

These are the basic Archimedean estimates used to control approximations.
They ensure that the rational scale contains both arbitrarily large
positive values and arbitrarily small positive values.

<details class="proof" markdown="1">
<summary>Proof of the Archimedean estimates</summary>

For a rational $q$, its integer floor satisfies
$\lfloor q\rfloor\le q<\lfloor q\rfloor+1$.
The natural number $|\lfloor q\rfloor|+1$ is at least that upper
integer bound, and so is strictly above $q$.

Apply this to $\varepsilon^{-1}$ when $\varepsilon>0$.
Obtain a natural $n>\varepsilon^{-1}>0$. Multiply by the positive
$\varepsilon$ to get $1<\varepsilon n$, then multiply by the
positive reciprocal of $n$. This yields $0<n^{-1}<\varepsilon$.
All values are transported through the established internal embeddings.

</details>
-/

private theorem rat_lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c := by
  apply Rat.lt_iff_le_and_not_ge.mpr
  exact ⟨Rat.le_trans (Rat.le_of_lt hab) hbc,
    fun hca => (Rat.not_le.mpr hab) (Rat.le_trans hbc hca)⟩

private theorem rat_nat_upper (q : Rat) : ∃ n : Nat, q < (n : Rat) := by
  let n := q.floor.natAbs + 1
  have hi : q.floor + 1 ≤ (n : Int) := Int.add_le_add_right Int.le_natAbs 1
  have hr : ((q.floor + 1 : Int) : Rat) ≤ (n : Rat) := Rat.intCast_le_intCast.mpr hi
  exact ⟨n, rat_lt_of_lt_of_le (Rat.lt_floor_add_one q) hr⟩

/-- **Source:** Jech, Chapter 4, rational arithmetic prerequisite for
completion and real approximation, pp. 37–40.
**Statement:** The natural rational embeddings are unbounded above.
**Proof:** The absolute value of a rational's integer floor, plus one,
is a natural upper bound strictly above it.
**Formalization:** The bound is returned as a member of internal omega. -/
theorem rational_archimedean {q : V} (hq : q ∈ˢ (rationalSet : V)) :
    ∃ n, n ∈ˢ (omega : V) ∧ RationalLT q (rationalNat n) := by
  obtain ⟨p, rfl⟩ := mem_rationalSet.mp hq
  obtain ⟨n, hn⟩ := rat_nat_upper p
  refine ⟨vnat n, vnat_mem_omega n, ?_⟩
  rw [rationalNat_vnat, rationalCode_lt_iff]
  exact hn

/-- **Source:** Jech, Chapter 4, rational approximation prerequisite,
pp. 37–40. **Statement:** Below every positive rational is a positive
reciprocal of a positive natural rational.
**Proof:** Bound the original rational's reciprocal by a natural, then
multiply the inequality by the two positive factors.
**Formalization:** Both the natural index and the small rational are internal values. -/
theorem rational_small_reciprocal {e : V} (he : e ∈ˢ (rationalSet : V))
    (hpos : RationalLT rationalZero e) :
    ∃ n, n ∈ˢ (omega : V) ∧ RationalLT rationalZero (rationalNat n) ∧
      RationalLT rationalZero (rationalInv (rationalNat n)) ∧
      RationalLT (rationalInv (rationalNat n)) e := by
  obtain ⟨p, rfl⟩ := mem_rationalSet.mp he
  have hp : (0 : Rat) < p := (rationalCode_lt_iff 0 p).mp hpos
  obtain ⟨n, hn⟩ := rat_nat_upper p⁻¹
  have hnpos : (0 : Rat) < (n : Rat) := rat_lt_trans (Rat.inv_pos.mpr hp) hn
  have hninverse : (0 : Rat) < (n : Rat)⁻¹ := Rat.inv_pos.mpr hnpos
  have hmul := Rat.mul_lt_mul_of_pos_left hn hp
  rw [Rat.mul_inv_cancel p (Rat.ne_of_gt hp)] at hmul
  have hsmall := Rat.mul_lt_mul_of_pos_right hmul hninverse
  rw [Rat.one_mul, Rat.mul_assoc, Rat.mul_inv_cancel (n : Rat) (Rat.ne_of_gt hnpos),
    Rat.mul_one] at hsmall
  refine ⟨vnat n, vnat_mem_omega n, ?_, ?_, ?_⟩
  · rw [rationalNat_vnat]
    exact (rationalCode_lt_iff 0 (n : Rat)).mpr hnpos
  · rw [rationalNat_vnat, rationalInv_code]
    exact (rationalCode_lt_iff 0 (n : Rat)⁻¹).mpr hninverse
  · rw [rationalNat_vnat, rationalInv_code, rationalCode_lt_iff]
    exact hsmall

end Jech.Chapter04
