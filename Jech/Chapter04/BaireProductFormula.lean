import Jech.Chapter04.BaireProbability

/-!
# The product formula, with every factor accounted for

## From unary length to the book's finite product

The measure has already been constructed. It remains to identify its
cylinder values with the precise expression printed in (4.10).
For a finite natural sequence $s$ of length $n$, form the actual
real-valued factor sequence

$$a_k=2^{-(s(k)+1)}\quad(k<n).$$

Multiply its entries in increasing index order, starting with one.
The exponent rule for powers of two says that this product is
$2^{-L}$, where $L$ is the sum of all $s(k)+1$. That is exactly the
length of the unary code, whose binary cylinder was used to compute
the measure. Thus the constructed measure satisfies

$$m(O(s))=\prod_{k<n}2^{-(s(k)+1)}.$$

The same statement includes length zero: the empty product is one
and the empty-prefix cylinder is all Baire space. This extension of
the displayed formula makes the probability boundary explicit.

<details class="proof" markdown="1">
<summary>Proof of the finite-product identification</summary>

Use finite recursion for the partial product. The length-zero value
is one. At the next length, multiply by the principal rational cut
of $1/2^{s(k)+1}$. Real multiplication agrees with multiplication of
these rational cuts. The rational identity
$2^{a+b}=2^a2^b$, together with the reciprocal rule, identifies the
new product with the reciprocal power at the next unary offset.

Every internal natural is represented by its unique numeral. The
proved zero and successor laws therefore specify the partial product
on the internal natural domain, while the auxiliary Lean recursion
only supplies its finite computation. Replacement forms the actual
sequence of these internal real values.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def partialProductAux (f : V) : Nat → V
  | 0 => realOne
  | n + 1 => realMul (partialProductAux f n) (value f (vnat n))

/-- **Source:** Jech, Chapter 4, finite product in equation (4.10),
p.44. **Definition:** The partial product of length n multiplies
the graph's values at all internal natural indices below n.
**Rationale:** The source formula is a finite product of real values.
**Formalization:** The faithful numeral bridge connects the auxiliary
finite recursion to every internal natural length. -/
noncomputable def realPartialProduct (f n : V) : V := partialProductAux f (naturalValue n)

/-- **Source:** Jech, Chapter 4, empty product boundary of (4.10),
p.44. **Statement:** The zero-length partial product equals one.
**Proof:** Evaluate the initial recursion clause through the numeral
decoder. **Formalization:** Zero is the internal empty ordinal. -/
theorem realPartialProduct_zero (f : V) : realPartialProduct f empty = realOne := by
  change partialProductAux f (naturalValue (vnat 0 : V)) = realOne
  rw [naturalValue_vnat]
  rfl

/-- **Source:** Jech, Chapter 4, factors in the finite product (4.10),
p.44. **Statement:** Extending the product length multiplies by the
value at the previous length. **Proof:** Decode the internal natural
and apply the successor recursion clause.
**Formalization:** This is the exact internal zero-successor specification. -/
theorem realPartialProduct_succ (f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    realPartialProduct f (vsucc n) = realMul (realPartialProduct f n) (value f n) := by
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
  change partialProductAux f (naturalValue (vnat (k + 1) : V)) =
    realMul (partialProductAux f (naturalValue (vnat k : V))) (value f (vnat k))
  rw [naturalValue_vnat, naturalValue_vnat]
  rfl

/-- **Source:** Jech, Chapter 4, internal real-valued finite products,
p.44. **Statement:** Natural-length partial products of a real
sequence are real values. **Proof:** Induct using one membership and
closure under real multiplication.
**Formalization:** Each factor is read from the supplied internal graph. -/
theorem realPartialProduct_mem {f n : V} (hf : IsFunctionFrom f omega realSet)
    (hn : n ∈ˢ (omega : V)) : realPartialProduct f n ∈ˢ (realSet : V) := by
  apply natural_induction (fun n => realPartialProduct f n ∈ˢ (realSet : V)) ?_ ?_ hn
  · rw [realPartialProduct_zero]
    exact real_zero_one_mem.2
  · intro k hk ih
    rw [realPartialProduct_succ f hk]
    exact realMul_mem_realSet ih (function_value_mem hf hk)

/-- **Source:** Jech, Chapter 4, internally represented product
sequence, p.44. **Statement:** The graph of all finite partial products
is an internal omega-sequence of reals.
**Proof:** Apply Replacement and the proved value membership theorem.
**Formalization:** The partial-product recursion has an actual graph
in the same set universe as the original sequence. -/
theorem realPartialProducts_function {f : V} (hf : IsFunctionFrom f omega realSet) :
    IsFunctionFrom (graph omega (realPartialProduct f)) omega realSet :=
  graph_isFunctionFrom (fun _ hn => realPartialProduct_mem hf hn)

/-- **Source:** Jech, Chapter 4, the individual factors in (4.10),
p.44. **Definition:** The factor graph sends k to the dyadic real
whose exponent is the decoded value s(k) plus one.
**Rationale:** This is precisely the one-coordinate probability.
**Formalization:** Only indices below the finite prefix domain enter
the final product; the remaining totalized values are irrelevant. -/
noncomputable def baireProbabilityFactors (s : V) : V :=
  graph omega (fun k => dyadicRadius (value s k))

/-- **Source:** Jech, Chapter 4, real-valued probability factors,
p.44. **Statement:** The factor graph is an internal real sequence.
**Proof:** Every dyadic radius is a real cut.
**Formalization:** Proves the exact omega domain and real range. -/
theorem baireProbabilityFactors_function (s : V) :
    IsFunctionFrom (baireProbabilityFactors s) omega realSet :=
  graph_isFunctionFrom (fun _ _ => dyadicRadius_mem _)

/-- **Source:** Jech, Chapter 4, digit-plus-one in equation (4.10),
p.44. **Statement:** The factor at an internal natural k is exactly
the real cut of one divided by two to s(k)+1.
**Proof:** Evaluate the graph and unfold the dyadic rational definition.
**Formalization:** The plus one is part of the checked exponent. -/
theorem baireProbabilityFactors_value (s : V) {k : V} (hk : k ∈ˢ (omega : V)) :
    value (baireProbabilityFactors s) k =
      realOfRat (1 / (2 ^ (naturalValue (value s k) + 1))) := by
  rw [baireProbabilityFactors, value_graph_on _ _ hk]
  rfl

private theorem rational_pow_add (a : Rat) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp only [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ n ih => simp only [Nat.add_succ, Rat.pow_succ, ih, Rat.mul_assoc]

private theorem partialProduct_unaryOffset (s : V) (n : Nat) :
    partialProductAux (baireProbabilityFactors s) n =
      realOfRat (1 / (2 ^ unaryOffset (unaryDigits s) n)) := by
  induction n with
  | zero =>
    change (realOfRat 1 : V) = realOfRat (1 / ((2 : Rat) ^ 0))
    congr 1
    rw [Rat.pow_zero]
    grind
  | succ n ih =>
    rw [partialProductAux, ih, baireProbabilityFactors_value s (vnat_mem_omega n),
      realMul_realOfRat, (unaryOffset_equations (unaryDigits s) n).2]
    apply congrArg (realOfRat (V := V))
    change 1 / 2 ^ unaryOffset (unaryDigits s) n *
      (1 / 2 ^ (unaryDigits s n + 1)) =
        1 / 2 ^ (unaryOffset (unaryDigits s) n + unaryDigits s n + 1)
    rw [Nat.add_assoc, rational_pow_add (2 : Rat)
      (unaryOffset (unaryDigits s) n) (unaryDigits s n + 1)]
    simp only [Rat.div_def, Rat.one_mul, Rat.inv_mul_rev]
    exact Rat.mul_comm _ _

/-- **Source:** Jech, Chapter 4, finite-product and code-length bridge
for (4.10), p.44. **Statement:** The internal product of a finite
prefix's factors equals two to minus its unary code length.
**Proof:** Inductively add each digit-plus-one contribution to the
exponent using exact rational multiplication.
**Formalization:** Connects the actual factor graph and internal
product length to the previously proved finite encoding. -/
theorem baireProbabilityFactors_product (s : V) :
    realPartialProduct (baireProbabilityFactors s) (dom s) =
      realOfRat (1 / (2 ^ unaryLength s)) :=
  partialProduct_unaryOffset s (naturalValue (dom s))

/-- **Source:** Jech, Chapter 4, equation (4.10), p.44.
**Statement:** The constructed Baire probability measure of the
cylinder O(s) is the product of all factors 1/2^(s(k)+1) for k below
the actual finite domain of s.
**Proof:** Combine the exact unary-cylinder measure with the checked
internal finite-product identity.
**Formalization:** Both the measure and factor sequence are actual
internal graphs. The empty prefix gives the empty product one.
**Axiom note:** CountableChoice is used only through the preceding
outer-measure construction and is an explicit premise. -/
theorem equation_4_10 (hCC : CountableChoice V) {s : V}
    (hs : s ∈ˢ finiteSequences (omega : V)) :
    value (baireMeasure : V) (baireCylinder s) =
      realPartialProduct (baireProbabilityFactors s) (dom s) := by
  rw [baireProbabilityFactors_product]
  exact baire_cylinder_measure_unary hCC hs

end Jech.Chapter04
