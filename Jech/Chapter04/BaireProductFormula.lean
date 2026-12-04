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

At each successor of the internal natural domain, the partial-product
rule reads its previous state from the graph of preceding states.
The same index selects the next factor. Replacement puts all the
partial products into one sequence of internal real values.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def realProductRule (f h : V) : V := by
  classical
  exact if dom h = empty then realOne else
    realMul (value h (sUnion (dom h))) (value f (sUnion (dom h)))

/-- **Source:** Jech, Chapter 4, finite product in equation (4.10), p.44.
**Definition:** The partial product at an internal finite ordinal multiplies the graph's factors at its preceding positions, with the unit as fallback outside omega.
**Rationale:** The empty product is one and each successor includes one additional factor.
**Formalization:** Ordinal recursion uses the actual graph of preceding states. -/
noncomputable def realPartialProduct (f n : V) : V := by
  classical
  exact if n ∈ˢ (omega : V) then ordinalRecursion (realProductRule f) n else realOne

/-- **Source:** Jech, Chapter 4, empty product boundary of equation (4.10), p.44.
**Statement:** The zero-length partial product equals one.
**Proof:** The initial recursion graph has empty domain.
**Formalization:** The recursion starts at the internal empty ordinal. -/
theorem realPartialProduct_zero (f : V) : realPartialProduct f empty = realOne := by
  classical
  rw [realPartialProduct, ite_eq_left empty_mem_omega, ordinalRecursion_equation _ ordinal_empty,
    realProductRule, dom_graph, ite_eq_left rfl]

/-- **Source:** Jech, Chapter 4, factors in the finite product of equation (4.10), p.44.
**Statement:** Extending the product length multiplies by the value at the previous length.
**Proof:** The successor recursion reads the preceding state at the predecessor of its domain.
**Formalization:** Both the stage and the factor position are internal natural ordinals. -/
theorem realPartialProduct_succ (f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    realPartialProduct f (vsucc n) = realMul (realPartialProduct f n) (value f n) := by
  classical
  have hO := ordinal_natural hn
  rw [realPartialProduct, ite_eq_left (vsucc_mem_omega hn)]
  rw [realPartialProduct, ite_eq_left hn]
  rw [ordinalRecursion_equation (realProductRule f) hO.succ, realProductRule, dom_graph,
    ite_eq_right (vsucc_ne_empty n), hO.union_succ, value_graph_on _ _ (self_mem_vsucc n)]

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

/-- **Source:** Jech, Chapter 4, individual factors in equation (4.10), p.44.
**Definition:** The factor at a coordinate is the dyadic cut at the successor of its natural digit.
**Rationale:** This is the one-coordinate probability.
**Formalization:** The digit and its successor are internal natural ordinals. -/
noncomputable def baireProbabilityFactors (s : V) : V :=
  graph omega (fun k => dyadicCylinderCut (vsucc (unaryOrdinalDigit s k)))

/-- **Source:** Jech, Chapter 4, real-valued probability factors in equation (4.10), p.44.
**Statement:** The factor graph is an internal real sequence.
**Proof:** The dyadic cylinder cut at each successor digit belongs to the real carrier.
**Formalization:** The graph has exact domain omega. -/
theorem baireProbabilityFactors_function (s : V) :
    IsFunctionFrom (baireProbabilityFactors s) omega realSet :=
  graph_isFunctionFrom (fun k _ => dyadicCylinderCut_mem (vsucc_mem_omega (unaryOrdinalDigit_mem s k)))

/-- **Source:** Jech, Chapter 4, digit-plus-one in equation (4.10), p.44.
**Statement:** A factor at a natural position is the dyadic cut at the successor of its digit.
**Proof:** Evaluate the actual factor graph on omega.
**Formalization:** The graph is evaluated at its internal index. -/
theorem baireProbabilityFactors_value_ordinal (s : V) {k : V} (hk : k ∈ˢ (omega : V)) :
    value (baireProbabilityFactors s) k = dyadicCylinderCut (vsucc (unaryOrdinalDigit s k)) :=
  value_graph_on _ _ hk

/-- **Source:** Jech, Chapter 4, digit-plus-one in equation (4.10), p.44.
**Statement:** The factor at an internal natural k is the principal cut of one divided by two to s(k)+1.
**Proof:** Compare the successor dyadic cut to the numerical radius, preserving the totalized digit value.
**Formalization:** The numerical expression is a comparison with the actual factor graph. -/
theorem baireProbabilityFactors_value (s : V) {k : V} (hk : k ∈ˢ (omega : V)) :
    value (baireProbabilityFactors s) k =
      realOfRat (1 / (2 ^ (naturalValue (value s k) + 1))) := by
  classical
  rw [baireProbabilityFactors_value_ordinal s hk, dyadicCylinderCut_succ,
    dyadicOrdinalRadius_eq (unaryOrdinalDigit_mem s k)]
  change realOfRat (1 / (2 ^ (naturalValue (unaryOrdinalDigit s k) + 1))) = _
  have h : naturalValue (unaryOrdinalDigit s k) = naturalValue (value s k) := by
    by_cases hmem : value s k ∈ˢ (omega : V)
    · rw [unaryOrdinalDigit_eq hmem]
    · rw [unaryOrdinalDigit, ite_eq_right hmem]
      change naturalValue (vnat 0 : V) = naturalValue (value s k)
      rw [naturalValue_vnat, naturalValue,
        dite_eq_right (fun ⟨j, hj⟩ => hmem (hj.symm ▸ vnat_mem_omega j))]
  rw [h]

private theorem partialProduct_unaryOffset (s : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    realPartialProduct (baireProbabilityFactors s) n =
      dyadicCylinderCut (ordinalUnaryOffset (unaryOrdinalDigit s) n) := by
  have hd (i : V) (_ : i ∈ˢ (omega : V)) := unaryOrdinalDigit_mem s i
  refine natural_induction (fun n => realPartialProduct (baireProbabilityFactors s) n =
    dyadicCylinderCut (ordinalUnaryOffset (unaryOrdinalDigit s) n)) ?_ ?_ hn
  · rw [realPartialProduct_zero, ordinalUnaryOffset_zero, dyadicCylinderCut_zero]
  · intro i hi ih
    rw [realPartialProduct_succ _ hi, ih, baireProbabilityFactors_value_ordinal s hi,
      dyadicCylinderCut_mul (ordinalUnaryOffset_mem hd hi) (vsucc_mem_omega (hd i hi)),
      ordinalUnaryOffset_succ hd hi, ordinalAdd_succ _ (ordinal_natural (hd i hi))]

/-- **Source:** Jech, Chapter 4, finite-product form of equation (4.10), p.44.
**Statement:** The product of the factors on the internal finite domain gives the dyadic cut at its unary length.
**Proof:** At each finite ordinal stage, the next factor adds the next digit plus one to the dyadic exponent.
**Formalization:** Both the real product and the unary offset follow their internal successor equations. -/
theorem baireProbabilityFactors_product_ordinal (s : V) :
    realPartialProduct (baireProbabilityFactors s) (dom s) = dyadicCylinderCut (unaryOrdinalLength s) := by
  classical
  by_cases hn : dom s ∈ˢ (omega : V)
  · rw [unaryOrdinalLength_eq hn rfl]
    exact partialProduct_unaryOffset s hn
  · rw [realPartialProduct, ite_eq_right hn, unaryOrdinalLength, ite_eq_right hn, dyadicCylinderCut_zero]

/-- **Source:** Jech, Chapter 4, numerical finite-product bridge for equation (4.10), p.44.
**Statement:** The real product of the factors equals two to minus the numerical unary length.
**Proof:** Compare the internal cutoff and dyadic cut to their numerical forms.
**Formalization:** Both forms refer to the same internal product of the same graph. -/
theorem baireProbabilityFactors_product (s : V) :
    realPartialProduct (baireProbabilityFactors s) (dom s) =
      realOfRat (1 / (2 ^ unaryLength s)) := by
  rw [baireProbabilityFactors_product_ordinal, dyadicCylinderCut_numeral (unaryOrdinalLength_mem s),
    unaryOrdinalLength_numeral, naturalValue_vnat]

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
  rw [baireProbabilityFactors_product_ordinal]
  exact baire_cylinder_measure_unary_ordinal hCC hs

end Jech.Chapter04
