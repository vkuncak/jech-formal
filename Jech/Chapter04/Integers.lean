import Jech.Chapter03.Countability
import Init.Data.Int.Lemmas
import Init.Data.Int.Order

/-!
# Integers as internal sets

The real-number chapter takes integer and rational arithmetic as familiar
background. To use that arithmetic inside our set universe, we first
make their carriers explicit. This is a representation construction:
the mathematical integer $z$ will be represented by a particular set,
and the collection of all its representations will itself be a set.

## Two copies of the natural numbers

Use one copy of $\omega$ for $0,1,2,\ldots$ and a second for
$-1,-2,-3,\ldots$. A tag distinguishes the copies. More precisely,
the nonnegative integer $n$ has code $\langle0,n\rangle$, while
$-(n+1)$ has code $\langle1,n\rangle$. There is just one code for
zero. The set of integer codes is the tagged disjoint sum of two copies
of $\omega$, a construction already available in Chapter 3.

Core Lean has a proved implementation of ordinary integer arithmetic.
We use it as an auxiliary representation, proving that its values
correspond exactly to the internal codes. The carrier used in textbook
statements is still a set in the original universe $V$. An external
integer is never substituted for the set universe itself.

<details class="proof" markdown="1">
<summary>Why the coding is exact and the integer set is countable</summary>

Equal ordered-pair codes have equal tags. Distinct tags cannot be equal,
and within one tag equality of the natural ordinal codes determines the
same natural index. Hence distinct integers have distinct codes. Every
member of the tagged sum has one of the two indicated forms, so every
member is an integer code.

The tagged sum of two countable sets is at most countable. Its first
copy contains an injective image of $\omega$. Cantor–Bernstein therefore
makes the full integer carrier countable.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, natural/integer arithmetic prerequisites
for the rational carrier, pp. 37–39.
**Definition:** Recover the external natural index of an internal natural
ordinal, using zero as an irrelevant default elsewhere.
**Rationale:** Natural numeral names are unique.
**Formalization:** This is an auxiliary exact-representation map; it does
not construct a choice function on a family of arbitrary sets. -/
noncomputable def naturalValue (x : V) : Nat := by
  classical
  exact if h : ∃ n : Nat, x = vnat n then Classical.choose h else 0

/-- **Source:** Jech, Chapter 4, arithmetic representation prerequisite,
pp. 37–39. **Statement:** Decoding an internal numeral returns its natural
index. **Proof:** Numeral injectivity identifies the unique chosen witness.
**Formalization:** Uses the Chapter 2 finite-ordinal bridge. -/
theorem naturalValue_vnat (n : Nat) : naturalValue (vnat n : V) = n := by
  classical
  have he : ∃ m : Nat, (vnat n : V) = vnat m := ⟨n, rfl⟩
  rw [naturalValue, dite_eq_left he]
  exact (finiteOrdinal_eq_iff.mp (Classical.choose_spec he)).symm

/-- **Source:** Jech, Chapter 4, arithmetic representation prerequisite,
pp. 37–39. **Statement:** Encoding the decoded value of a natural ordinal
returns that exact set. **Proof:** Every natural ordinal has a numeral name.
**Formalization:** This is the reverse bridge identity on the intended carrier. -/
theorem vnat_naturalValue {n : V} (hn : n ∈ˢ (omega : V)) :
    (vnat (naturalValue n) : V) = n := by
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
  rw [naturalValue_vnat]

/-- **Source:** Jech, Chapter 4, arithmetic representation prerequisite,
pp. 37–39. **Statement:** Natural ordinals with equal decoded indices are
equal. **Proof:** Re-encode both sides.
**Formalization:** The hypotheses keep the default branch irrelevant. -/
theorem naturalValue_injective {n m : V} (hn : n ∈ˢ (omega : V))
    (hm : m ∈ˢ (omega : V)) (he : naturalValue n = naturalValue m) : n = m := by
  rw [← vnat_naturalValue hn, ← vnat_naturalValue hm, he]

/-- **Source:** Jech, Chapter 4, integer prerequisite for Q and integer
polynomials, pp. 37–39, 44.
**Definition:** Encode nonnegative integers with tag zero and negative
successors with tag one.
**Rationale:** Two natural copies represent every integer exactly once.
**Formalization:** Every code is a Kuratowski pair in the canonical universe. -/
noncomputable def integerCode : Int → V
  | .ofNat n => sumLeft (vnat n)
  | .negSucc n => sumRight (vnat n)

/-- **Source:** Jech, Chapter 4, integer prerequisite, pp. 37–39, 44.
**Definition:** The integer carrier is the tagged sum of two copies of omega.
**Rationale:** The tags distinguish the nonnegative and negative integers.
**Formalization:** The carrier is an actual bounded internal set. -/
noncomputable def integerSet : V := cardinalSumCarrier omega omega

/-- **Source:** Jech, Chapter 4, integer prerequisite, pp. 37–39, 44.
**Statement:** Every encoded integer belongs to the integer carrier.
**Proof:** Its natural coordinate belongs to the appropriate tagged summand.
**Formalization:** Covers zero and both signs without an extra convention. -/
theorem integerCode_mem (z : Int) : integerCode z ∈ˢ (integerSet : V) := by
  cases z with
  | ofNat n => exact mem_cardinalSumCarrier.mpr (Or.inl ⟨vnat n, vnat_mem_omega n, rfl⟩)
  | negSucc n => exact mem_cardinalSumCarrier.mpr (Or.inr ⟨vnat n, vnat_mem_omega n, rfl⟩)

/-- **Source:** Jech, Chapter 4, integer prerequisite, pp. 37–39, 44.
**Statement:** Internal integer codes are injective.
**Proof:** Pair injectivity distinguishes the two tags and identifies the
natural coordinate within a tag.
**Formalization:** Relies on proved numeral injectivity, not an assumed encoding. -/
theorem integerCode_injective {z w : Int} (he : (integerCode z : V) = integerCode w) :
    z = w := by
  cases z with
  | ofNat n =>
    cases w with
    | ofNat m => exact congrArg Int.ofNat (finiteOrdinal_eq_iff.mp (kpair_inj he).2)
    | negSucc m => exact (vsucc_ne_empty empty (kpair_inj he).1.symm).elim
  | negSucc n =>
    cases w with
    | ofNat m => exact (vsucc_ne_empty empty (kpair_inj he).1).elim
    | negSucc m => exact congrArg Int.negSucc (finiteOrdinal_eq_iff.mp (kpair_inj he).2)

/-- **Source:** Jech, Chapter 4, integer prerequisite, pp. 37–39, 44.
**Statement:** Members of the integer carrier are exactly the integer codes.
**Proof:** Decode the tag and name its natural coordinate.
**Formalization:** Proves surjectivity of the auxiliary representation. -/
theorem mem_integerSet {x : V} : x ∈ˢ (integerSet : V) ↔ ∃ z : Int, x = integerCode z := by
  constructor
  · intro hx
    rcases mem_cardinalSumCarrier.mp hx with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
    · obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
      exact ⟨Int.ofNat k, rfl⟩
    · obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
      exact ⟨Int.negSucc k, rfl⟩
  · rintro ⟨z, rfl⟩
    exact integerCode_mem z

/-- **Source:** Jech, Chapter 4, integer prerequisite, pp. 37–39, 44.
**Definition:** Decode an internal integer code, returning zero outside
the carrier. **Rationale:** Injectivity makes the intended value unique.
**Formalization:** A total auxiliary map with an irrelevant off-carrier default. -/
noncomputable def integerValue (x : V) : Int := by
  classical
  exact if h : ∃ z : Int, x = integerCode z then Classical.choose h else 0

/-- **Source:** Jech, Chapter 4, integer representation bridge, pp. 37–39.
**Statement:** Decoding an integer code returns the original integer.
**Proof:** Injectivity identifies the chosen representation witness.
**Formalization:** Exact preservation, including the negative-successor convention. -/
theorem integerValue_code (z : Int) : integerValue (integerCode z : V) = z := by
  classical
  have he : ∃ w : Int, (integerCode z : V) = integerCode w := ⟨z, rfl⟩
  rw [integerValue, dite_eq_left he]
  exact (integerCode_injective (Classical.choose_spec he)).symm

/-- **Source:** Jech, Chapter 4, integer representation bridge, pp. 37–39.
**Statement:** Re-encoding the value of an integer-carrier member recovers
the same internal set. **Proof:** Use its integer name and the forward identity.
**Formalization:** Proves the bridge in both directions. -/
theorem integerCode_value {x : V} (hx : x ∈ˢ (integerSet : V)) :
    integerCode (integerValue x) = x := by
  obtain ⟨z, rfl⟩ := mem_integerSet.mp hx
  rw [integerValue_code]

/-- **Source:** Jech, Chapter 4, integer representation bridge, pp. 37–39.
**Statement:** Equal decoded values identify integer-carrier members.
**Proof:** Re-encode both values.
**Formalization:** A reusable injectivity law on the actual carrier. -/
theorem integerValue_injective {x y : V} (hx : x ∈ˢ (integerSet : V))
    (hy : y ∈ˢ (integerSet : V)) (he : integerValue x = integerValue y) : x = y := by
  rw [← integerCode_value hx, ← integerCode_value hy, he]

/-- **Source:** Jech, Chapter 4, countability of the arithmetic carriers,
pp. 37–38. **Statement:** The set of integers is countable.
**Proof:** Its two tagged natural copies give an upper bound by omega;
the first summand gives the reverse injection. Apply Cantor–Bernstein.
**Formalization:** Both comparison witnesses are internal graphs. -/
theorem integer_countable : CountableSet (integerSet : V) := by
  apply cantor_bernstein
    (cardinalSum_le_infinite_cardinal omega_isCardinal (Subset.refl _)
      (CardinalLE.refl omega) (CardinalLE.refl omega))
  refine ⟨graph omega sumLeft, graph_isInjectionFrom ?_ ?_⟩
  · intro x hx
    exact mem_cardinalSumCarrier.mpr (Or.inl ⟨x, hx, rfl⟩)
  · intro x y _ _ he
    exact (kpair_inj he).2

/-!
## Arithmetic and order on the codes

Define addition, multiplication, and negation by decoding the inputs,
performing the corresponding integer operation, and encoding the result.
The exact bridge identities make these operations independent of any
representation choices. Their graphs on the integer carrier are internal
functions. In particular, addition and multiplication have the Cartesian
square as their domain, with ordered pairs recording their two arguments.

**Proposition.** The integer codes form a commutative ring: addition and
multiplication are associative and commutative, zero and one are their
identities, every element has an additive inverse, and multiplication
distributes over addition. Their strict order is linear and is preserved
by adding the same integer; a product of positive integers is positive.

<details class="proof" markdown="1">
<summary>Proof by the exact arithmetic bridge</summary>

Every input has a unique integer name. Evaluating any of the defined
operations gives the code of the corresponding ordinary integer result.
The proved integer arithmetic laws therefore give equal codes on both
sides of each ring identity. Likewise, compare decoded integers for
the order laws. In the equality case of trichotomy, the reverse coding
identity recovers equality of the original internal sets.

</details>
-/

/-- **Source:** Jech, Chapter 4, integer arithmetic prerequisite,
pp. 37–39, 44. **Definition:** Internal integer zero is the code of zero.
**Rationale:** It is the additive identity.
**Formalization:** Distinguished from the empty-set ordinal used as a tag. -/
noncomputable def integerZero : V := integerCode 0

/-- **Source:** Jech, Chapter 4, integer arithmetic prerequisite,
pp. 37–39, 44. **Definition:** Internal integer one is the code of one.
**Rationale:** It is the multiplicative identity.
**Formalization:** The bridge identifies it with the ordinary integer unit. -/
noncomputable def integerOne : V := integerCode 1

/-- **Source:** Jech, Chapter 4, integer arithmetic prerequisite,
pp. 37–39, 44. **Definition:** Add integer codes by encoding the sum of their
decoded values. **Rationale:** Exact decoding transports ordinary addition.
**Formalization:** Off-carrier values are immaterial to the restricted graph. -/
noncomputable def integerAdd (x y : V) : V := integerCode (integerValue x + integerValue y)

/-- **Source:** Jech, Chapter 4, integer arithmetic prerequisite,
pp. 37–39, 44. **Definition:** Multiply integer codes by encoding their
decoded product. **Rationale:** Exact decoding transports multiplication.
**Formalization:** The output always belongs to the internal integer set. -/
noncomputable def integerMul (x y : V) : V := integerCode (integerValue x * integerValue y)

/-- **Source:** Jech, Chapter 4, integer arithmetic prerequisite,
pp. 37–39, 44. **Definition:** Negate an integer code by negating its decoded
integer. **Rationale:** This supplies its additive inverse.
**Formalization:** The result is another internal integer code. -/
noncomputable def integerNeg (x : V) : V := integerCode (-integerValue x)

/-- **Source:** Jech, Chapter 4, integer arithmetic prerequisite,
pp. 37–39, 44. **Statement:** Integer addition, multiplication, and negation
preserve the integer carrier, and zero and one belong to it.
**Proof:** Every output is an encoded integer.
**Formalization:** Closure is proved before constructing operation graphs. -/
theorem integer_arithmetic_closed (x y : V) :
    integerZero ∈ˢ (integerSet : V) ∧ integerOne ∈ˢ (integerSet : V) ∧
      integerAdd x y ∈ˢ (integerSet : V) ∧ integerMul x y ∈ˢ (integerSet : V) ∧
        integerNeg x ∈ˢ (integerSet : V) :=
  ⟨integerCode_mem _, integerCode_mem _, integerCode_mem _, integerCode_mem _, integerCode_mem _⟩

/-- **Source:** Jech, Chapter 4, integer arithmetic representation bridge,
pp. 37–39. **Statement:** Addition of integer names preserves their sum.
**Proof:** Decode the two inputs and re-encode the result.
**Formalization:** An exact operation-preservation identity. -/
theorem integerAdd_code (a b : Int) :
    integerAdd (integerCode a : V) (integerCode b) = integerCode (a + b) := by
  unfold integerAdd
  rw [integerValue_code, integerValue_code]

/-- **Source:** Jech, Chapter 4, integer arithmetic representation bridge,
pp. 37–39. **Statement:** Multiplication of names preserves their product.
**Proof:** Decode the two inputs.
**Formalization:** Identifies the full internal result. -/
theorem integerMul_code (a b : Int) :
    integerMul (integerCode a : V) (integerCode b) = integerCode (a * b) := by
  unfold integerMul
  rw [integerValue_code, integerValue_code]

/-- **Source:** Jech, Chapter 4, integer arithmetic representation bridge,
pp. 37–39. **Statement:** Negation of a name preserves the additive inverse.
**Proof:** Decode its unique integer value.
**Formalization:** Handles zero and both signs uniformly. -/
theorem integerNeg_code (a : Int) :
    integerNeg (integerCode a : V) = integerCode (-a) := by
  unfold integerNeg
  rw [integerValue_code]

/-- **Source:** Jech, Chapter 4, integer arithmetic prerequisite,
pp. 37–39. **Statement:** Each transported binary integer operation has
an internal function graph on the integer square.
**Proof:** Every assigned value is an integer code.
**Formalization:** Replacement constructs the graph only on its internal domain. -/
theorem integer_binary_graph (F : Int → Int → Int) :
    IsFunctionFrom
      (graph (prod (integerSet : V) integerSet)
        (fun p => integerCode (F (integerValue (pairFirst p)) (integerValue (pairSecond p)))))
      (prod integerSet integerSet) integerSet :=
  graph_isFunctionFrom (fun _ _ => integerCode_mem _)

/-- **Source:** Jech, Chapter 4, integer arithmetic prerequisite,
pp. 37–39. **Statement:** Each transported unary integer operation has
an internal function graph on the integer carrier.
**Proof:** Every assigned value is an integer code.
**Formalization:** In particular this supplies the negation graph. -/
theorem integer_unary_graph (F : Int → Int) :
    IsFunctionFrom (graph (integerSet : V) (fun x => integerCode (F (integerValue x))))
      integerSet integerSet := graph_isFunctionFrom (fun _ _ => integerCode_mem _)

/-- **Source:** Jech, Chapter 4, integer arithmetic prerequisite,
pp. 37–39, 44. **Statement:** Addition of internal integers is commutative
and associative. **Proof:** Name each input and transport the core integer
addition laws. **Formalization:** All equality conclusions concern sets in V. -/
theorem integer_add_laws {x y z : V} (hx : x ∈ˢ (integerSet : V))
    (hy : y ∈ˢ (integerSet : V)) (hz : z ∈ˢ (integerSet : V)) :
    integerAdd x y = integerAdd y x ∧
      integerAdd (integerAdd x y) z = integerAdd x (integerAdd y z) := by
  obtain ⟨a, rfl⟩ := mem_integerSet.mp hx
  obtain ⟨b, rfl⟩ := mem_integerSet.mp hy
  obtain ⟨c, rfl⟩ := mem_integerSet.mp hz
  constructor
  · simp only [integerAdd_code, Int.add_comm a b]
  · simp only [integerAdd_code, Int.add_assoc]

/-- **Source:** Jech, Chapter 4, integer arithmetic prerequisite,
pp. 37–39, 44. **Statement:** Zero is an additive identity and negation
provides an additive inverse. **Proof:** Transport the core integer identities.
**Formalization:** The identities are valid for every carrier member. -/
theorem integer_add_identity_inverse {x : V} (hx : x ∈ˢ (integerSet : V)) :
    integerAdd x integerZero = x ∧ integerAdd (integerNeg x) x = integerZero := by
  obtain ⟨a, rfl⟩ := mem_integerSet.mp hx
  constructor
  · simp only [integerZero, integerAdd_code, Int.add_zero]
  · simp only [integerNeg_code, integerAdd_code, Int.add_left_neg, integerZero]

/-- **Source:** Jech, Chapter 4, integer arithmetic prerequisite,
pp. 37–39, 44. **Statement:** Multiplication of internal integers is
commutative, associative, and distributes over addition.
**Proof:** Transport the corresponding core integer identities.
**Formalization:** Records the ring laws needed for integer coefficients. -/
theorem integer_mul_laws {x y z : V} (hx : x ∈ˢ (integerSet : V))
    (hy : y ∈ˢ (integerSet : V)) (hz : z ∈ˢ (integerSet : V)) :
    integerMul x y = integerMul y x ∧
      integerMul (integerMul x y) z = integerMul x (integerMul y z) ∧
      integerMul x (integerAdd y z) = integerAdd (integerMul x y) (integerMul x z) := by
  obtain ⟨a, rfl⟩ := mem_integerSet.mp hx
  obtain ⟨b, rfl⟩ := mem_integerSet.mp hy
  obtain ⟨c, rfl⟩ := mem_integerSet.mp hz
  refine ⟨?_, ?_, ?_⟩
  · simp only [integerMul_code, Int.mul_comm a b]
  · simp only [integerMul_code, Int.mul_assoc]
  · simp only [integerMul_code, integerAdd_code, Int.mul_add]

/-- **Source:** Jech, Chapter 4, integer arithmetic prerequisite,
pp. 37–39, 44. **Statement:** One is a multiplicative identity, and the
integer zero and one are distinct.
**Proof:** Transport multiplication by one and use injectivity of codes.
**Formalization:** Verifies nontriviality of the internal ring. -/
theorem integer_mul_identity_nontrivial {x : V} (hx : x ∈ˢ (integerSet : V)) :
    integerMul x integerOne = x ∧ (integerZero : V) ≠ integerOne := by
  obtain ⟨a, rfl⟩ := mem_integerSet.mp hx
  constructor
  · simp only [integerOne, integerMul_code, Int.mul_one]
  · intro he
    have h : (0 : Int) = 1 := integerCode_injective he
    exact Int.zero_ne_one h

/-- **Source:** Jech, Chapter 4, integer-order prerequisite,
pp. 37–39, 44. **Definition:** Compare integer codes by their decoded
integer values. **Rationale:** This is the usual order on signed integers.
**Formalization:** Its textbook uses are restricted to the integer carrier. -/
def IntegerLT (x y : V) : Prop := integerValue x < integerValue y

/-- **Source:** Jech, Chapter 4, integer-order representation bridge,
pp. 37–39. **Statement:** The coding preserves and reflects strict order.
**Proof:** Decode both names.
**Formalization:** Gives an exact equivalence, rather than one-way monotonicity. -/
theorem integerCode_lt_iff (a b : Int) :
    IntegerLT (integerCode a : V) (integerCode b) ↔ a < b := by
  unfold IntegerLT
  rw [integerValue_code, integerValue_code]

/-- **Source:** Jech, Chapter 4, integer-order prerequisite,
pp. 37–39, 44. **Statement:** The integer code order is a strict linear order.
**Proof:** Transport irreflexivity, transitivity, and trichotomy; recover
internal equality from equality of decoded values.
**Formalization:** Uses the same carrier-relative order API as Chapter 2. -/
theorem integer_linearOrder : IsLinearOrderOn (IntegerLT (V := V)) integerSet := by
  refine { irrefl := ?_, trans := ?_, trichotomy := ?_ }
  · intro x _
    exact Int.lt_irrefl (integerValue x)
  · intro x y z _ _ _ hxy hyz
    exact Int.lt_trans hxy hyz
  · intro x y hx hy
    rcases Int.lt_trichotomy (integerValue x) (integerValue y) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (integerValue_injective hx hy h))
    · exact Or.inr (Or.inr h)

/-- **Source:** Jech, Chapter 4, integer ordered-ring prerequisite,
pp. 37–39, 44. **Statement:** Adding the same integer preserves a strict
inequality, and a product of positive integers is positive.
**Proof:** Decode and apply the core ordered-integer laws.
**Formalization:** The arithmetic output is transported back through exact codes. -/
theorem integer_order_arithmetic (x y z : V) :
    (IntegerLT x y → IntegerLT (integerAdd z x) (integerAdd z y)) ∧
      (IntegerLT integerZero x → IntegerLT integerZero y →
        IntegerLT integerZero (integerMul x y)) := by
  constructor
  · intro h
    change integerValue (integerCode (integerValue z + integerValue x)) <
      integerValue (integerCode (integerValue z + integerValue y))
    rw [integerValue_code, integerValue_code]
    exact Int.add_lt_add_left h _
  · intro hx hy
    change integerValue (integerCode 0 : V) < integerValue x at hx
    change integerValue (integerCode 0 : V) < integerValue y at hy
    rw [integerValue_code] at hx hy
    change integerValue (integerCode 0 : V) <
      integerValue (integerCode (integerValue x * integerValue y) : V)
    rw [integerValue_code, integerValue_code]
    exact Int.mul_pos hx hy

end Jech.Chapter04
