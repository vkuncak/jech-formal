import Jech.Chapter02.FiniteOrdinalArithmetic
import Jech.Chapter02.FiniteOrdinalReversal
import Jech.Chapter05.FieldGraphFiniteSums
import Jech.Chapter05.PolynomialGraphArithmetic

/-!
# Convolution of finite coefficient graphs

The coefficient at a natural index is the sum of the products of pairs of
coefficients whose indices add to that index. Reversal of the successor
ordinal pairs each first index with its complement. An ordinal sum of the
two input domains bounds the nonzero indices of the result.
-/

namespace Jech.Chapter05.FieldGraph

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u

variable {V : Type u} [SetTheory V]

variable {F p q r : V}

local notation "K" => carrier F
local notation "z" => zero F
local notation "coef" => polynomialGraphCoefficient (zero F)
local notation "Code" => IsPolynomialCode (carrier F) (zero F)

private noncomputable def convolutionTerms (F p q k : V) : V :=
  boundedGraph (vsucc k) (carrier F) (fun i =>
    mul F (polynomialGraphCoefficient (zero F) p i)
      (polynomialGraphCoefficient (zero F) q (value (finiteOrdinalReversal (vsucc k)) i)))

private theorem convolutionTerms_isFunctionFrom (hF : IsFieldGraph F) (hp : Code p)
    (hq : Code q) (k : V) :
    IsFunctionFrom (convolutionTerms F p q k) (vsucc k) K :=
  boundedGraph_isFunctionFrom (fun i _ => hF.mul_closed
    (polynomialGraphCoefficient_mem hF.zero_mem hp i)
    (polynomialGraphCoefficient_mem hF.zero_mem hq _))

private theorem value_convolutionTerms (hF : IsFieldGraph F) (hp : Code p)
    (hq : Code q) {k i : V} (hi : i ∈ˢ vsucc k) :
    value (convolutionTerms F p q k) i =
      mul F (coef p i) (coef q (value (finiteOrdinalReversal (vsucc k)) i)) :=
  value_boundedGraph hi (hF.mul_closed
    (polynomialGraphCoefficient_mem hF.zero_mem hp i)
    (polynomialGraphCoefficient_mem hF.zero_mem hq _))

/-- **Source:** Jech, Chapter 5, polynomial multiplication for root adjunction, p. 50.
**Definition:** The convolution value at an index is the finite sum of
products of coefficients at complementary indices.
**Rationale:** Every pair of indices adding to the target contributes once.
**Formalization:** Reversal and the term sequence are actual set graphs,
and the finite sum is indexed by an internal successor ordinal. -/
noncomputable def polynomialConvolution (F p q k : V) : V :=
  fieldGraphFiniteSum F (convolutionTerms F p q k) (vsucc k)

/-- **Source:** Jech, Chapter 5, polynomial multiplication for root adjunction, p. 50.
**Statement:** A convolution value at a natural index belongs to the coefficient field.
**Proof:** Each term is a product in the carrier and the finite sum remains in it.
**Formalization:** The result is obtained by an internal finite sum. -/
theorem polynomialConvolution_mem (hF : IsFieldGraph F) (hp : Code p)
    (hq : Code q) {k : V} (hk : k ∈ˢ (omega : V)) :
    polynomialConvolution F p q k ∈ˢ K :=
  fieldGraphFiniteSum_mem hF (vsucc_mem_omega hk)
    (fun _ hi => function_value_mem (convolutionTerms_isFunctionFrom hF hp hq k) hi)

private theorem sumIndex_mem_sumDomains (hp : Code p) (hq : Code q)
    {i j : V} (hi : i ∈ˢ dom p) (hj : j ∈ˢ dom q) :
    ordinalAdd i j ∈ˢ ordinalAdd (dom p) (dom q) := by
  have hpO := ordinal_natural hp.domain.1
  have hqO := ordinal_natural hq.domain.1
  have hiO := hpO.mem hi
  exact ordinalAdd_mono_left hiO hpO hqO (hpO.subset_of_mem hi) _
    (ordinalAdd_strictMono hiO hqO hj)

/-- **Source:** Jech, Chapter 5, polynomial multiplication for root adjunction, p. 50.
**Statement:** The convolution value is zero at every natural index
outside the ordinal sum of the two input domains.
**Proof:** If both complementary indices were present in the input domains,
their sum would be in the domain bound. Thus each product has a padded zero.
**Formalization:** The support estimate uses internal ordinal addition. -/
theorem polynomialConvolution_zero_outside (hF : IsFieldGraph F) (hp : Code p)
    (hq : Code q) {k : V} (hk : k ∈ˢ (omega : V))
    (hkout : ¬ k ∈ˢ ordinalAdd (dom p) (dom q)) :
    polynomialConvolution F p q k = z := by
  classical
  apply fieldGraphFiniteSum_zero_of_values hF (vsucc_mem_omega hk)
  intro i hi
  rw [value_convolutionTerms hF hp hq hi]
  let j := value (finiteOrdinalReversal (vsucc k)) i
  change mul F (coef p i) (coef q j) = z
  have hsum : ordinalAdd i j = k :=
    (finiteOrdinalReversal_value (vsucc_mem_omega hk) hi).2.trans (ordinal_natural hk).union_succ
  by_cases hip : i ∈ˢ dom p
  · have hjq : ¬ j ∈ˢ dom q :=
      fun h => hkout (hsum ▸ sumIndex_mem_sumDomains hp hq hip h)
    rw [show coef q j = z from by rw [polynomialGraphCoefficient, ite_eq_right hjq]]
    exact hF.mul_zero (polynomialGraphCoefficient_mem hF.zero_mem hp i)
  · rw [show coef p i = z from by rw [polynomialGraphCoefficient, ite_eq_right hip]]
    exact hF.zero_mul (polynomialGraphCoefficient_mem hF.zero_mem hq j)

/-- **Source:** Jech, Chapter 5, polynomial multiplication for root adjunction, p. 50.
**Definition:** Multiply two polynomial graphs by normalizing the finite
graph of convolution values.
**Rationale:** The ordinal sum of input domains bounds the nonzero support.
**Formalization:** The raw graph is obtained by bounded Separation and
normalization restricts it to its necessary finite domain. -/
noncomputable def polynomialMul (F p q : V) : V :=
  polynomialGraphNormalize (zero F)
    (boundedGraph (ordinalAdd (dom p) (dom q)) (carrier F) (polynomialConvolution F p q))

private theorem convolutionGraph_isFunctionFrom (hF : IsFieldGraph F) (hp : Code p)
    (hq : Code q) : IsFunctionFrom
      (boundedGraph (ordinalAdd (dom p) (dom q)) K (polynomialConvolution F p q))
      (ordinalAdd (dom p) (dom q)) K := by
  apply boundedGraph_isFunctionFrom
  intro k hk
  exact polynomialConvolution_mem hF hp hq
    (omega_transitive _ _ (ordinalAdd_mem_omega hp.domain.1 hq.domain.1) hk)

private theorem convolutionGraph_finite (hF : IsFieldGraph F) (hp : Code p)
    (hq : Code q) :
    boundedGraph (ordinalAdd (dom p) (dom q)) K (polynomialConvolution F p q) ∈ˢ finiteSequences K :=
  mem_finiteSequences.mpr ⟨_, ordinalAdd_mem_omega hp.domain.1 hq.domain.1,
    convolutionGraph_isFunctionFrom hF hp hq⟩

/-- **Source:** Jech, Chapter 5, polynomial multiplication for root adjunction, p. 50.
**Statement:** The product of two polynomial codes is a polynomial code.
**Proof:** Convolution gives field values over a natural ordinal domain;
normalization gives a code in the polynomial carrier.
**Formalization:** The output is an internal finite graph. -/
theorem polynomialMul_isPolynomialCode (hF : IsFieldGraph F) (hp : Code p)
    (hq : Code q) : Code (polynomialMul F p q) :=
  polynomialGraphNormalize_isPolynomialCode (convolutionGraph_finite hF hp hq)

/-- **Source:** Jech, Chapter 5, polynomial multiplication for root adjunction, p. 50.
**Statement:** The coefficient of the product at every natural index is
the convolution value of the factors at that index.
**Proof:** Within the graph bound, read the prescribed value. Outside
the bound, both padded lookup and convolution are zero.
**Formalization:** The formula is uniform over the internal set omega. -/
theorem coefficient_polynomialMul (hF : IsFieldGraph F) (hp : Code p)
    (hq : Code q) {k : V} (hk : k ∈ˢ (omega : V)) :
    coef (polynomialMul F p q) k = polynomialConvolution F p q k := by
  classical
  rw [polynomialMul, polynomialGraphCoefficient_normalize (convolutionGraph_finite hF hp hq),
    polynomialGraphCoefficient, (convolutionGraph_isFunctionFrom hF hp hq).2.1]
  by_cases h : k ∈ˢ ordinalAdd (dom p) (dom q)
  · rw [ite_eq_left h]
    exact value_boundedGraph h (polynomialConvolution_mem hF hp hq hk)
  · rw [ite_eq_right h, polynomialConvolution_zero_outside hF hp hq hk h]

/-- **Source:** Jech, Chapter 5, polynomial multiplication for root adjunction, p. 50.
**Statement:** Multiplication with an empty left input gives the empty polynomial.
**Proof:** Every term in each convolution contains a left coefficient zero.
**Formalization:** Extensionality tests all natural indices. -/
theorem polynomialMul_zero_left (hF : IsFieldGraph F) (hp : Code p) :
    polynomialMul F empty p = empty := by
  have hz : Code (empty : V) := polynomialGraphZero_isPolynomialCode K z
  apply polynomialGraph_ext (polynomialMul_isPolynomialCode hF hz hp) hz
  intro k hk
  rw [coefficient_polynomialMul hF hz hp hk, polynomialGraphCoefficient_zero]
  apply fieldGraphFiniteSum_zero_of_values hF (vsucc_mem_omega hk)
  intro i hi
  rw [value_convolutionTerms hF hz hp hi, polynomialGraphCoefficient_zero]
  exact hF.zero_mul (polynomialGraphCoefficient_mem hF.zero_mem hp _)

/-- **Source:** Jech, Chapter 5, polynomial multiplication for root adjunction, p. 50.
**Statement:** Multiplication with an empty right input gives the empty polynomial.
**Proof:** Every term in each convolution contains a right coefficient zero.
**Formalization:** Extensionality tests all natural indices. -/
theorem polynomialMul_zero_right (hF : IsFieldGraph F) (hp : Code p) :
    polynomialMul F p empty = empty := by
  have hz : Code (empty : V) := polynomialGraphZero_isPolynomialCode K z
  apply polynomialGraph_ext (polynomialMul_isPolynomialCode hF hp hz) hz
  intro k hk
  rw [coefficient_polynomialMul hF hp hz hk, polynomialGraphCoefficient_zero]
  apply fieldGraphFiniteSum_zero_of_values hF (vsucc_mem_omega hk)
  intro i hi
  rw [value_convolutionTerms hF hp hz hi, polynomialGraphCoefficient_zero]
  exact hF.mul_zero (polynomialGraphCoefficient_mem hF.zero_mem hp _)


private theorem convolution_add_right (hF : IsFieldGraph F) (hp : Code p)
    (hq : Code q) (hr : Code r) {k : V} (hk : k ∈ˢ (omega : V)) :
    polynomialConvolution F p (polynomialAdd F q r) k =
      add F (polynomialConvolution F p q k) (polynomialConvolution F p r k) := by
  unfold polynomialConvolution
  apply fieldGraphFiniteSum_add hF (vsucc_mem_omega hk)
  · intro i hi
    exact function_value_mem (convolutionTerms_isFunctionFrom hF hp hq k) hi
  · intro i hi
    exact function_value_mem (convolutionTerms_isFunctionFrom hF hp hr k) hi
  · intro i hi
    rw [value_convolutionTerms hF hp (polynomialAdd_isPolynomialCode hF hq hr) hi,
      value_convolutionTerms hF hp hq hi, value_convolutionTerms hF hp hr hi,
      coefficient_polynomialAdd hF hq hr]
    exact hF.mul_add (polynomialGraphCoefficient_mem hF.zero_mem hp i)
      (polynomialGraphCoefficient_mem hF.zero_mem hq _)
      (polynomialGraphCoefficient_mem hF.zero_mem hr _)

private theorem convolution_add_left (hF : IsFieldGraph F) (hp : Code p)
    (hq : Code q) (hr : Code r) {k : V} (hk : k ∈ˢ (omega : V)) :
    polynomialConvolution F (polynomialAdd F p q) r k =
      add F (polynomialConvolution F p r k) (polynomialConvolution F q r k) := by
  unfold polynomialConvolution
  apply fieldGraphFiniteSum_add hF (vsucc_mem_omega hk)
  · intro i hi
    exact function_value_mem (convolutionTerms_isFunctionFrom hF hp hr k) hi
  · intro i hi
    exact function_value_mem (convolutionTerms_isFunctionFrom hF hq hr k) hi
  · intro i hi
    rw [value_convolutionTerms hF (polynomialAdd_isPolynomialCode hF hp hq) hr hi,
      value_convolutionTerms hF hp hr hi, value_convolutionTerms hF hq hr hi,
      coefficient_polynomialAdd hF hp hq]
    exact hF.add_mul (polynomialGraphCoefficient_mem hF.zero_mem hp i)
      (polynomialGraphCoefficient_mem hF.zero_mem hq i)
      (polynomialGraphCoefficient_mem hF.zero_mem hr _)

/-- **Source:** Jech, Chapter 5, polynomial multiplication for root adjunction, p. 50.
**Statement:** Polynomial multiplication distributes over addition in the right argument.
**Proof:** Products distribute coefficientwise in the field; the finite
sum combines the terms of the two resulting convolutions.
**Formalization:** Extensionality applies on the actual polynomial carrier. -/
theorem polynomialMul_add_right (hF : IsFieldGraph F) (hp : Code p)
    (hq : Code q) (hr : Code r) :
    polynomialMul F p (polynomialAdd F q r) =
      polynomialAdd F (polynomialMul F p q) (polynomialMul F p r) := by
  have hqr := polynomialAdd_isPolynomialCode hF hq hr
  have hpq := polynomialMul_isPolynomialCode hF hp hq
  have hpr := polynomialMul_isPolynomialCode hF hp hr
  apply polynomialGraph_ext (polynomialMul_isPolynomialCode hF hp hqr)
    (polynomialAdd_isPolynomialCode hF hpq hpr)
  intro k hk
  rw [coefficient_polynomialMul hF hp hqr hk, coefficient_polynomialAdd hF hpq hpr,
    coefficient_polynomialMul hF hp hq hk, coefficient_polynomialMul hF hp hr hk]
  exact convolution_add_right hF hp hq hr hk

/-- **Source:** Jech, Chapter 5, polynomial multiplication for root adjunction, p. 50.
**Statement:** Polynomial multiplication distributes over addition in the left argument.
**Proof:** Apply distributivity to each term indexed by complementary
indices and then add the two finite sums.
**Formalization:** Normalization does not affect the coefficient formula. -/
theorem polynomialMul_add_left (hF : IsFieldGraph F) (hp : Code p)
    (hq : Code q) (hr : Code r) :
    polynomialMul F (polynomialAdd F p q) r =
      polynomialAdd F (polynomialMul F p r) (polynomialMul F q r) := by
  have hpq := polynomialAdd_isPolynomialCode hF hp hq
  have hpr := polynomialMul_isPolynomialCode hF hp hr
  have hqr := polynomialMul_isPolynomialCode hF hq hr
  apply polynomialGraph_ext (polynomialMul_isPolynomialCode hF hpq hr)
    (polynomialAdd_isPolynomialCode hF hpr hqr)
  intro k hk
  rw [coefficient_polynomialMul hF hpq hr hk, coefficient_polynomialAdd hF hpr hqr,
    coefficient_polynomialMul hF hp hr hk, coefficient_polynomialMul hF hq hr hk]
  exact convolution_add_left hF hp hq hr hk

/-- **Source:** Jech, Chapter 5, polynomial multiplication for root adjunction, p. 50.
**Statement:** The unit polynomial is a right multiplicative identity.
**Proof:** All but the final convolution term have a nonzero complementary
index and hence a zero unit-polynomial coefficient. The final term
multiplies the desired coefficient by the field unit.
**Formalization:** The two kinds of indices are distinguished by the internal
reversal graph. -/
theorem polynomialMul_one_right (hF : IsFieldGraph F) (hp : Code p) :
    polynomialMul F p (polynomialOne F) = p := by
  classical
  have h1 := polynomialOne_isPolynomialCode hF
  apply polynomialGraph_ext (polynomialMul_isPolynomialCode hF hp h1) hp
  intro k hk
  rw [coefficient_polynomialMul hF hp h1 hk]
  unfold polynomialConvolution
  have hv (i : V) (hi : i ∈ˢ vsucc k) :
      value (convolutionTerms F p (polynomialOne F) k) i ∈ˢ K :=
    function_value_mem (convolutionTerms_isFunctionFrom hF hp h1 k) hi
  rw [fieldGraphFiniteSum_succ hF hk hv]
  have hzero : fieldGraphFiniteSum F (convolutionTerms F p (polynomialOne F) k) k = z := by
    apply fieldGraphFiniteSum_zero_of_values hF hk
    intro i hi
    have hi' : i ∈ˢ vsucc k := mem_vsucc.mpr (Or.inl hi)
    rw [value_convolutionTerms hF hp h1 hi', coefficient_polynomialOne hF]
    have hj : value (finiteOrdinalReversal (vsucc k)) i ≠ empty := by
      intro hje
      have hs := (finiteOrdinalReversal_value (vsucc_mem_omega hk) hi').2
      rw [hje, ordinalAdd_zero, (ordinal_natural hk).union_succ] at hs
      exact not_mem_self k (hs ▸ hi)
    rw [ite_eq_right hj]
    exact hF.mul_zero (polynomialGraphCoefficient_mem hF.zero_mem hp i)
  rw [hzero, value_convolutionTerms hF hp h1 (self_mem_vsucc k),
    finiteOrdinalReversal_last hk, coefficient_polynomialOne hF, ite_eq_left rfl,
    hF.mul_one (polynomialGraphCoefficient_mem hF.zero_mem hp k),
    hF.zero_add (polynomialGraphCoefficient_mem hF.zero_mem hp k)]


private theorem mem_succ_of_ordinal_subset {a b : V} (ha : IsOrdinal a)
    (hb : IsOrdinal b) (hs : a ⊆ˢ b) : a ∈ˢ vsucc b := by
  rcases (ha.subset_iff hb).mp hs with h | h
  · exact mem_vsucc.mpr (Or.inr h)
  · exact mem_vsucc.mpr (Or.inl h)

/-- **Source:** Jech, Chapter 5, polynomial multiplication for root adjunction, p. 50.
**Statement:** Multiplication by a graph with a single possible nonzero coefficient
at index $j$ multiplies the old coefficient at $i$ by that coefficient
and places it at $j+i$.
**Proof:** Only the term indexed by $j$ can contribute in the convolution,
and reversal pairs it with $i$.
**Formalization:** The index sum and the term graph use internal ordinals. -/
theorem coefficient_polynomialMul_single_left (hF : IsFieldGraph F) (hp : Code p)
    (hq : Code q) {j i a : V} (hj : j ∈ˢ (omega : V)) (hi : i ∈ˢ (omega : V))
    (hja : coef p j = a) (hzero : ∀ t, t ∈ˢ (omega : V) → t ≠ j → coef p t = z) :
    coef (polynomialMul F p q) (ordinalAdd j i) = mul F a (coef q i) := by
  let k := ordinalAdd j i
  have hk : k ∈ˢ (omega : V) := ordinalAdd_mem_omega hj hi
  have hjO := ordinal_natural hj
  have hiO := ordinal_natural hi
  have hkO := ordinal_natural hk
  have hjk : j ∈ˢ vsucc k :=
    mem_succ_of_ordinal_subset hjO hkO (ordinalAdd_left_subset hjO hiO)
  have hik : i ∈ˢ vsucc k :=
    mem_succ_of_ordinal_subset hiO hkO (ordinalAdd_right_subset hjO hiO)
  have hrev : value (finiteOrdinalReversal (vsucc k)) j = i :=
    value_eq_of_pair (finiteOrdinalReversal_isFunctionFrom (vsucc_mem_omega hk)).1
      (kpair_mem_finiteOrdinalReversal.mpr ⟨hjk, hik, hkO.union_succ.symm⟩)
  change coef (polynomialMul F p q) k = _
  rw [coefficient_polynomialMul hF hp hq hk]
  unfold polynomialConvolution
  rw [fieldGraphFiniteSum_eq_single hF (vsucc_mem_omega hk) hjk
    (fun _ ht => function_value_mem (convolutionTerms_isFunctionFrom hF hp hq k) ht)]
  · rw [value_convolutionTerms hF hp hq hjk, hrev, hja]
  · intro t ht hne
    rw [value_convolutionTerms hF hp hq ht,
      hzero t (omega_transitive (vsucc k) t (vsucc_mem_omega hk) ht) hne]
    exact hF.zero_mul (polynomialGraphCoefficient_mem hF.zero_mem hq _)

/-- **Source:** Jech, Chapter 5, polynomial multiplication for root adjunction, p. 50.
**Statement:** The product of a graph supported at $j$ with another
polynomial has zero coefficients below $j$.
**Proof:** All first indices contributing below $j$ differ from $j$.
**Formalization:** Both support and degree comparison are expressed
using membership of internal ordinals. -/
theorem coefficient_polynomialMul_zero_below_single_left (hF : IsFieldGraph F)
    (hp : Code p) (hq : Code q) {j k : V} (hj : j ∈ˢ (omega : V)) (hkj : k ∈ˢ j)
    (hzero : ∀ t, t ∈ˢ (omega : V) → t ≠ j → coef p t = z) :
    coef (polynomialMul F p q) k = z := by
  have hk := omega_transitive j k hj hkj
  rw [coefficient_polynomialMul hF hp hq hk]
  apply fieldGraphFiniteSum_zero_of_values hF (vsucc_mem_omega hk)
  intro t ht
  have hsub : vsucc k ⊆ˢ j := (ordinal_natural hj).succ_subset_iff.mpr hkj
  have htj := hsub t ht
  rw [value_convolutionTerms hF hp hq ht,
    hzero t (omega_transitive j t hj htj)
      (fun he => (ordinal_natural hj).not_mem_self (he ▸ htj))]
  exact hF.zero_mul (polynomialGraphCoefficient_mem hF.zero_mem hq _)


private theorem ordinal_le_of_mem_succ {a b : V} (hb : IsOrdinal b) (h : a ∈ˢ vsucc b) :
    a ⊆ˢ b := by
  rcases mem_vsucc.mp h with h | rfl
  · exact hb.subset_of_mem h
  · exact Subset.refl _

private theorem coefficient_zero_outside_domain {zeroCoeff p i : V} (hout : ¬ i ∈ˢ dom p) :
    polynomialGraphCoefficient zeroCoeff p i = zeroCoeff := by
  classical
  rw [polynomialGraphCoefficient, ite_eq_right hout]

/-- **Source:** Jech, Chapter 5, polynomial multiplication for root adjunction, p. 50.
**Statement:** At the sum of the two leading indices, the product
coefficient is the product of the leading coefficients.
**Proof:** A pair of contributing indices lies at most at the two
leading indices. Strict monotonicity of finite addition forces both
to attain their respective leading indices when their sum is maximal.
**Formalization:** Lengths and complementary indices are internal ordinals. -/
theorem coefficient_polynomialMul_at_leading_sum (hF : IsFieldGraph F)
    (hp : Code p) (hq : Code q) {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V))
    (hpa : dom p = vsucc a) (hqb : dom q = vsucc b) :
    coef (polynomialMul F p q) (ordinalAdd a b) = mul F (coef p a) (coef q b) := by
  classical
  let k := ordinalAdd a b
  have hk : k ∈ˢ (omega : V) := ordinalAdd_mem_omega ha hb
  have haO := ordinal_natural ha
  have hbO := ordinal_natural hb
  have hkO := ordinal_natural hk
  have hak : a ∈ˢ vsucc k :=
    mem_succ_of_ordinal_subset haO hkO (ordinalAdd_left_subset haO hbO)
  have hbk : b ∈ˢ vsucc k :=
    mem_succ_of_ordinal_subset hbO hkO (ordinalAdd_right_subset haO hbO)
  have hrev : value (finiteOrdinalReversal (vsucc k)) a = b :=
    value_eq_of_pair (finiteOrdinalReversal_isFunctionFrom (vsucc_mem_omega hk)).1
      (kpair_mem_finiteOrdinalReversal.mpr ⟨hak, hbk, hkO.union_succ.symm⟩)
  change coef (polynomialMul F p q) k = _
  rw [coefficient_polynomialMul hF hp hq hk]
  unfold polynomialConvolution
  rw [fieldGraphFiniteSum_eq_single hF (vsucc_mem_omega hk) hak
    (fun _ ht => function_value_mem (convolutionTerms_isFunctionFrom hF hp hq k) ht)]
  · rw [value_convolutionTerms hF hp hq hak, hrev]
  · intro i hi hne
    rw [value_convolutionTerms hF hp hq hi]
    let j := value (finiteOrdinalReversal (vsucc k)) i
    change mul F (coef p i) (coef q j) = z
    by_cases hip : i ∈ˢ dom p
    · by_cases hjq : j ∈ˢ dom q
      · have hia : i ∈ˢ a := (mem_vsucc.mp (hpa ▸ hip)).resolve_right hne
        have hjb : j ⊆ˢ b := ordinal_le_of_mem_succ hbO (hqb ▸ hjq)
        have hjω := omega_transitive (dom q) j hq.domain.1 hjq
        have hstrict := ordinalAdd_strictMono_left_finite (hp.domain.1 |> fun hn => omega_transitive _ _ hn hip) ha hjω hia
        have hle := ordinalAdd_mono_right haO (ordinal_natural hjω) hbO hjb
        have hlt : ordinalAdd i j ∈ˢ k := hle _ hstrict
        have he : ordinalAdd i j = k :=
          (finiteOrdinalReversal_value (vsucc_mem_omega hk) hi).2.trans hkO.union_succ
        exact (hkO.not_mem_self (he ▸ hlt)).elim
      · rw [coefficient_zero_outside_domain hjq]
        exact hF.mul_zero (polynomialGraphCoefficient_mem hF.zero_mem hp i)
    · rw [coefficient_zero_outside_domain hip]
      exact hF.zero_mul (polynomialGraphCoefficient_mem hF.zero_mem hq j)

/-- **Source:** Jech, Chapter 5, polynomial multiplication for root adjunction, p. 50.
**Statement:** Every product coefficient above the sum of the leading indices vanishes.
**Proof:** If both factors of a convolution term are within their respective
domains, their indices are at most the leading indices and so their sum
cannot exceed the leading sum.
**Formalization:** The proof uses monotonicity of internal ordinal addition
and padded coefficient lookup. -/
theorem coefficient_polynomialMul_above_leading_sum (hF : IsFieldGraph F)
    (hp : Code p) (hq : Code q) {a b k : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V))
    (hpa : dom p = vsucc a) (hqb : dom q = vsucc b)
    (hk : k ∈ˢ (omega : V)) (hout : ¬ k ∈ˢ vsucc (ordinalAdd a b)) :
    coef (polynomialMul F p q) k = z := by
  classical
  rw [coefficient_polynomialMul hF hp hq hk]
  apply fieldGraphFiniteSum_zero_of_values hF (vsucc_mem_omega hk)
  intro i hi
  rw [value_convolutionTerms hF hp hq hi]
  let j := value (finiteOrdinalReversal (vsucc k)) i
  change mul F (coef p i) (coef q j) = z
  by_cases hip : i ∈ˢ dom p
  · by_cases hjq : j ∈ˢ dom q
    · have haO := ordinal_natural ha
      have hbO := ordinal_natural hb
      have hiO := (ordinal_natural hp.domain.1).mem hip
      have hjO := (ordinal_natural hq.domain.1).mem hjq
      have hia : i ⊆ˢ a := ordinal_le_of_mem_succ haO (hpa ▸ hip)
      have hjb : j ⊆ˢ b := ordinal_le_of_mem_succ hbO (hqb ▸ hjq)
      have hle : ordinalAdd i j ⊆ˢ ordinalAdd a b := fun t ht =>
        ordinalAdd_mono_right haO hjO hbO hjb t (ordinalAdd_mono_left hiO haO hjO hia t ht)
      have he : ordinalAdd i j = k :=
        (finiteOrdinalReversal_value (vsucc_mem_omega hk) hi).2.trans (ordinal_natural hk).union_succ
      exact (hout (he ▸ mem_succ_of_ordinal_subset
        (ordinal_add hiO hjO) (ordinal_add haO hbO) hle)).elim
    · rw [coefficient_zero_outside_domain hjq]
      exact hF.mul_zero (polynomialGraphCoefficient_mem hF.zero_mem hp i)
  · rw [coefficient_zero_outside_domain hip]
    exact hF.zero_mul (polynomialGraphCoefficient_mem hF.zero_mem hq j)

private theorem mul_ne_zero (hF : IsFieldGraph F) {a b : V}
    (ha : a ∈ˢ K) (hb : b ∈ˢ K) (hane : a ≠ z) (hbne : b ≠ z) :
    mul F a b ≠ z := by
  intro h
  have hi := hF.inv_closed hb
  have he := hF.mul_assoc ha hb hi
  rw [h, hF.zero_mul hi, hF.mul_inv_cancel hb hbne, hF.mul_one ha] at he
  exact hane he.symm

/-- **Source:** Jech, Chapter 5, polynomial multiplication for root adjunction, p. 50.
**Statement:** If the input domains are successors, the product domain is
the successor of the sum of their last indices.
**Proof:** The leading coefficient is nonzero because the factors'
leading coefficients are nonzero. Coefficients beyond that index vanish,
and a normalized graph cannot have a final zero.
**Formalization:** The conclusion gives equality of the internal graph domains. -/
theorem dom_polynomialMul_of_successor (hF : IsFieldGraph F)
    (hp : Code p) (hq : Code q) {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V))
    (hpa : dom p = vsucc a) (hqb : dom q = vsucc b) :
    dom (polynomialMul F p q) = vsucc (ordinalAdd a b) := by
  classical
  let k := ordinalAdd a b
  have hk : k ∈ˢ (omega : V) := ordinalAdd_mem_omega ha hb
  have hpa' : a ∈ˢ dom p := hpa.symm ▸ self_mem_vsucc a
  have hqb' : b ∈ˢ dom q := hqb.symm ▸ self_mem_vsucc b
  have hane : coef p a ≠ z := by
    rw [polynomialGraphCoefficient, ite_eq_left hpa']
    exact hp.2 a ha hpa
  have hbne : coef q b ≠ z := by
    rw [polynomialGraphCoefficient, ite_eq_left hqb']
    exact hq.2 b hb hqb
  have hled : coef (polynomialMul F p q) k ≠ z := by
    rw [coefficient_polynomialMul_at_leading_sum hF hp hq ha hb hpa hqb]
    exact mul_ne_zero hF (polynomialGraphCoefficient_mem hF.zero_mem hp a)
      (polynomialGraphCoefficient_mem hF.zero_mem hq b) hane hbne
  have hpq := polynomialMul_isPolynomialCode hF hp hq
  have hdom := hpq.domain.1
  have hdomO := ordinal_natural hdom
  have hki : k ∈ˢ dom (polynomialMul F p q) :=
    Classical.byContradiction (fun h => hled (coefficient_zero_outside_domain h))
  have hsub := hdomO.succ_subset_iff.mpr hki
  rcases (((ordinal_natural hk).succ.subset_iff hdomO).mp hsub) with h | h
  · exact h.symm
  · obtain ⟨m, hm, he⟩ := natural_is_successor hdom (ne_empty_of_mem h)
    have hmOut : ¬ m ∈ˢ vsucc k := fun hmem =>
      (ordinal_natural hm).not_mem_self (ordinal_le_of_mem_succ (ordinal_natural hm) (he ▸ h) m hmem)
    have hmc : coef (polynomialMul F p q) m = z :=
      coefficient_polynomialMul_above_leading_sum hF hp hq ha hb hpa hqb hm hmOut
    rw [polynomialGraphCoefficient, ite_eq_left (he.symm ▸ self_mem_vsucc m)] at hmc
    exact (hpq.2 m hm he hmc).elim


/-- **Source:** Jech, Chapter 5, polynomial multiplication for root adjunction, p. 50.
**Statement:** Polynomial multiplication is commutative.
**Proof:** Reverse the convolution terms and commute each pair of field factors.
**Formalization:** Reversal is the actual graph of complementary indices;
the finite sum is unchanged by reversing that graph. -/
theorem polynomialMul_comm (hF : IsFieldGraph F) (hp : Code p) (hq : Code q) :
    polynomialMul F p q = polynomialMul F q p := by
  apply polynomialGraph_ext (polynomialMul_isPolynomialCode hF hp hq)
    (polynomialMul_isPolynomialCode hF hq hp)
  intro k hk
  rw [coefficient_polynomialMul hF hp hq hk, coefficient_polynomialMul hF hq hp hk]
  unfold polynomialConvolution
  have hn := vsucc_mem_omega hk
  apply fieldGraphFiniteSum_reverse hF hn
    (fun _ hi => function_value_mem (convolutionTerms_isFunctionFrom hF hq hp k) hi)
  intro i hi
  let j := value (finiteOrdinalReversal (vsucc k)) i
  have ⟨hj, he⟩ := finiteOrdinalReversal_value hn hi
  have hiω := omega_transitive (vsucc k) i hn hi
  have hjω := omega_transitive (vsucc k) j hn hj
  have hrev : value (finiteOrdinalReversal (vsucc k)) j = i :=
    value_eq_of_pair (finiteOrdinalReversal_isFunctionFrom hn).1
      (kpair_mem_finiteOrdinalReversal.mpr ⟨hj, hi, (ordinalAdd_comm_finite hjω hiω).trans he⟩)
  rw [value_convolutionTerms hF hp hq hi, value_convolutionTerms hF hq hp hj, hrev]
  exact hF.mul_comm (polynomialGraphCoefficient_mem hF.zero_mem hp i)
    (polynomialGraphCoefficient_mem hF.zero_mem hq j)

/-- **Source:** Jech, Chapter 5, polynomial multiplication for root adjunction, p. 50.
**Statement:** The unit polynomial is a left multiplicative identity.
**Proof:** Commute the product and apply the right identity.
**Formalization:** The unit and the input are normalized graphs. -/
theorem polynomialMul_one_left (hF : IsFieldGraph F) (hp : Code p) :
    polynomialMul F (polynomialOne F) p = p := by
  rw [polynomialMul_comm hF (polynomialOne_isPolynomialCode hF) hp, polynomialMul_one_right hF hp]

/-- **Source:** Jech, Chapter 5, polynomial multiplication for root adjunction, p. 50.
**Statement:** Multiplying by a constant on the right scales every coefficient
by that constant.
**Proof:** Commute the two factors and use the single contribution at
the zero index of a constant polynomial.
**Formalization:** The claim includes the constant zero and all natural indices. -/
theorem coefficient_polynomialMul_constant_right (hF : IsFieldGraph F) (hp : Code p)
    {a i : V} (ha : a ∈ˢ K) (hi : i ∈ˢ (omega : V)) :
    coef (polynomialMul F p (polynomialGraphConstant K z a)) i = mul F (coef p i) a := by
  classical
  have hc : Code (polynomialGraphConstant K z a) := polynomialGraphConstant_isPolynomialCode ha
  have hconst := coefficient_polynomialMul_single_left hF hc hp empty_mem_omega hi
    (by rw [polynomialGraphCoefficient_constant ha, ite_eq_left rfl])
    (fun j _ hj => by rw [polynomialGraphCoefficient_constant ha, ite_eq_right hj])
  rw [ordinalAdd_zero_left (ordinal_natural hi)] at hconst
  rw [polynomialMul_comm hF hp hc, hconst]
  exact hF.mul_comm ha (polynomialGraphCoefficient_mem hF.zero_mem hp i)

private theorem convolution_shift_right_zero (hF : IsFieldGraph F) (hp : Code p)
    (hq : Code q) : polynomialConvolution F p (polynomialGraphMulVariable K z q) empty = z := by
  have hn : (vsucc (empty : V)) ∈ˢ (omega : V) := vsucc_mem_omega empty_mem_omega
  apply fieldGraphFiniteSum_zero_of_values hF hn
  intro i hi
  rcases mem_vsucc.mp hi with h | rfl
  · exact (not_mem_empty _ h).elim
  · rw [value_convolutionTerms hF hp (polynomialGraphMulVariable_isPolynomialCode hF.zero_mem hq) hi,
      finiteOrdinalReversal_last empty_mem_omega,
      polynomialGraphMulVariable_coefficient_zero hF.zero_mem hq]
    exact hF.mul_zero (polynomialGraphCoefficient_mem hF.zero_mem hp _)

private theorem convolution_shift_right_succ (hF : IsFieldGraph F) (hp : Code p)
    (hq : Code q) {k : V} (hk : k ∈ˢ (omega : V)) :
    polynomialConvolution F p (polynomialGraphMulVariable K z q) (vsucc k) =
      polynomialConvolution F p q k := by
  let qX := polynomialGraphMulVariable K z q
  have hqX : Code qX := polynomialGraphMulVariable_isPolynomialCode hF.zero_mem hq
  let n := vsucc k
  have hn : n ∈ˢ (omega : V) := vsucc_mem_omega hk
  have hf := convolutionTerms_isFunctionFrom hF hp hqX (vsucc k)
  unfold polynomialConvolution
  rw [fieldGraphFiniteSum_succ hF hn (fun _ hi => function_value_mem hf hi)]
  have hlast : value (convolutionTerms F p qX (vsucc k)) n = z := by
    rw [value_convolutionTerms hF hp hqX (self_mem_vsucc n), finiteOrdinalReversal_last hn]
    change mul F (coef p n) (coef (polynomialGraphMulVariable K z q) empty) = z
    rw [polynomialGraphMulVariable_coefficient_zero hF.zero_mem hq]
    exact hF.mul_zero (polynomialGraphCoefficient_mem hF.zero_mem hp n)
  change add F (fieldGraphFiniteSum F (convolutionTerms F p qX (vsucc k)) n)
    (value (convolutionTerms F p qX (vsucc k)) n) = _
  rw [hlast, hF.add_zero
    (fieldGraphFiniteSum_mem hF hn (fun _ hi => function_value_mem hf (mem_vsucc.mpr (Or.inl hi))))]
  apply fieldGraphFiniteSum_congr hF hn (fun _ hi => function_value_mem hf (mem_vsucc.mpr (Or.inl hi)))
  intro i hi
  rw [value_convolutionTerms hF hp hqX (mem_vsucc.mpr (Or.inl hi)),
    value_convolutionTerms hF hp hq hi, finiteOrdinalReversal_extend hn hi]
  have hrev := (finiteOrdinalReversal_value hn hi).1
  have hrevω := omega_transitive n _ hn hrev
  change mul F (coef p i)
    (coef (polynomialGraphMulVariable K z q) (vsucc (value (finiteOrdinalReversal n) i))) = _
  rw [polynomialGraphMulVariable_coefficient_succ hF.zero_mem hq hrevω]

/-- **Source:** Jech, Chapter 5, polynomial multiplication for root adjunction, p. 50.
**Statement:** Shifting the right factor by one shifts its product by one.
**Proof:** The reversal at the successor extends the old complementary
indices by successor. The extra term pairs with the constant term of
the shifted factor, which is zero.
**Formalization:** The zero coefficient and successor coefficients are
checked separately over the internal natural ordinals. -/
theorem polynomialMul_shift_right (hF : IsFieldGraph F) (hp : Code p) (hq : Code q) :
    polynomialMul F p (polynomialGraphMulVariable K z q) =
      polynomialGraphMulVariable K z (polynomialMul F p q) := by
  classical
  have hqX := polynomialGraphMulVariable_isPolynomialCode hF.zero_mem hq
  have hpq := polynomialMul_isPolynomialCode hF hp hq
  apply polynomialGraph_ext (polynomialMul_isPolynomialCode hF hp hqX)
    (polynomialGraphMulVariable_isPolynomialCode hF.zero_mem hpq)
  intro k hk
  by_cases hzero : k = empty
  · subst k
    rw [coefficient_polynomialMul hF hp hqX empty_mem_omega,
      convolution_shift_right_zero hF hp hq,
      polynomialGraphMulVariable_coefficient_zero hF.zero_mem hpq]
  · obtain ⟨i, hi, rfl⟩ := natural_is_successor hk hzero
    rw [coefficient_polynomialMul hF hp hqX (vsucc_mem_omega hi),
      convolution_shift_right_succ hF hp hq hi,
      polynomialGraphMulVariable_coefficient_succ hF.zero_mem hpq hi,
      coefficient_polynomialMul hF hp hq hi]


/-- **Source:** Jech, Chapter 5, polynomial arithmetic for root adjunction, p. 50.
**Definition:** The tail over a bound $n$ stores the old successor
coefficients at the indices below $n$.
**Rationale:** When the original length is $n+1$, dropping its constant
term gives the tail used in Horner's decomposition.
**Formalization:** The coefficient graph is selected by bounded Separation. -/
noncomputable def polynomialTail (F n p : V) : V :=
  boundedGraph n (carrier F) (fun i => polynomialGraphCoefficient (zero F) p (vsucc i))

private theorem polynomialTail_isFunctionFrom (hF : IsFieldGraph F) (hp : Code p) (n : V) :
    IsFunctionFrom (polynomialTail F n p) n K :=
  boundedGraph_isFunctionFrom (fun i _ => polynomialGraphCoefficient_mem hF.zero_mem hp (vsucc i))

/-- **Source:** Jech, Chapter 5, polynomial arithmetic for root adjunction, p. 50.
**Statement:** The polynomial tail has the specified length.
**Proof:** Every successor coefficient lies in the field, so the bounded
graph is defined on the full bound.
**Formalization:** This states equality of internal domains. -/
theorem dom_polynomialTail (hF : IsFieldGraph F) (hp : Code p) (n : V) :
    dom (polynomialTail F n p) = n :=
  (polynomialTail_isFunctionFrom hF hp n).2.1

/-- **Source:** Jech, Chapter 5, polynomial arithmetic for root adjunction, p. 50.
**Statement:** Dropping the constant term from a polynomial of successor
length gives a normalized polynomial code.
**Proof:** If the tail is nonempty its last coefficient is the original
last coefficient, which is nonzero.
**Formalization:** The case of a constant leaves an empty graph. -/
theorem polynomialTail_isPolynomialCode (hF : IsFieldGraph F) (hp : Code p)
    {n : V} (hn : n ∈ˢ (omega : V)) (hdom : dom p = vsucc n) :
    Code (polynomialTail F n p) := by
  classical
  refine ⟨mem_finiteSequences.mpr ⟨n, hn, polynomialTail_isFunctionFrom hF hp n⟩, ?_⟩
  intro m hm hd
  rw [dom_polynomialTail hF hp n] at hd
  have him : m ∈ˢ n := hd.symm ▸ self_mem_vsucc m
  have hvalue : value (polynomialTail F n p) m = coef p (vsucc m) :=
    value_boundedGraph him (polynomialGraphCoefficient_mem hF.zero_mem hp (vsucc m))
  have hip : vsucc m ∈ˢ dom p :=
    hdom.symm ▸ (mem_vsucc.mpr (Or.inr hd.symm) : vsucc m ∈ˢ vsucc n)
  rw [hvalue, polynomialGraphCoefficient, ite_eq_left hip]
  exact hp.2 (vsucc m) (vsucc_mem_omega hm) (hdom.trans (congrArg vsucc hd))

private theorem coefficient_polynomialTail (hF : IsFieldGraph F) (hp : Code p)
    {n i : V} (hn : n ∈ˢ (omega : V)) (hi : i ∈ˢ (omega : V))
    (hd : dom p = vsucc n) : coef (polynomialTail F n p) i = coef p (vsucc i) := by
  classical
  have hmem : vsucc i ∈ˢ dom p ↔ i ∈ˢ n := by
    rw [hd, mem_vsucc, or_comm,
      ← (ordinal_natural hi).succ.subset_iff (ordinal_natural hn),
      (ordinal_natural hn).succ_subset_iff]
  by_cases h : i ∈ˢ n
  · rw [polynomialGraphCoefficient, dom_polynomialTail hF hp n, ite_eq_left h]
    exact value_boundedGraph h (polynomialGraphCoefficient_mem hF.zero_mem hp (vsucc i))
  · simp only [polynomialGraphCoefficient, dom_polynomialTail hF hp n, hmem, h, ite_false]

/-- **Source:** Jech, Chapter 5, polynomial arithmetic for root adjunction, p. 50.
**Statement:** A polynomial of successor length is the sum of its
constant polynomial and the shift of its tail.
**Proof:** Compare the index zero, then compare each successor index
with the corresponding tail coefficient.
**Formalization:** The tail has strictly smaller internal domain when
the original graph has successor length. -/
theorem polynomial_eq_constant_add_shift_tail (hF : IsFieldGraph F) (hp : Code p)
    {n : V} (hn : n ∈ˢ (omega : V)) (hd : dom p = vsucc n) :
    p = polynomialAdd F (polynomialGraphConstant K z (coef p empty))
      (polynomialGraphMulVariable K z (polynomialTail F n p)) := by
  classical
  have h0 := polynomialGraphCoefficient_mem hF.zero_mem hp empty
  have hc : Code (polynomialGraphConstant K z (coef p empty)) :=
    polynomialGraphConstant_isPolynomialCode h0
  have ht := polynomialTail_isPolynomialCode hF hp hn hd
  have htX := polynomialGraphMulVariable_isPolynomialCode hF.zero_mem ht
  apply polynomialGraph_ext hp (polynomialAdd_isPolynomialCode hF hc htX)
  intro i hi
  rw [coefficient_polynomialAdd hF hc htX, polynomialGraphCoefficient_constant h0]
  by_cases he : i = empty
  · subst i
    rw [ite_eq_left rfl, polynomialGraphMulVariable_coefficient_zero hF.zero_mem ht,
      hF.add_zero h0]
  · obtain ⟨j, hj, rfl⟩ := natural_is_successor hi he
    rw [ite_eq_right (vsucc_ne_empty j),
      polynomialGraphMulVariable_coefficient_succ hF.zero_mem ht hj,
      coefficient_polynomialTail hF hp hn hj hd,
      hF.zero_add (polynomialGraphCoefficient_mem hF.zero_mem hp _)]


private theorem polynomialMul_assoc_constant_right (hF : IsFieldGraph F) (hp : Code p)
    (hq : Code q) {a : V} (ha : a ∈ˢ K) :
    polynomialMul F (polynomialMul F p q) (polynomialGraphConstant K z a) =
      polynomialMul F p (polynomialMul F q (polynomialGraphConstant K z a)) := by
  let c := polynomialGraphConstant K z a
  have hc : Code c := polynomialGraphConstant_isPolynomialCode ha
  have hpq := polynomialMul_isPolynomialCode hF hp hq
  have hqc := polynomialMul_isPolynomialCode hF hq hc
  apply polynomialGraph_ext (polynomialMul_isPolynomialCode hF hpq hc)
    (polynomialMul_isPolynomialCode hF hp hqc)
  intro k hk
  rw [coefficient_polynomialMul_constant_right hF hpq ha hk,
    coefficient_polynomialMul hF hp hq hk, coefficient_polynomialMul hF hp hqc hk,
    hF.mul_comm (polynomialConvolution_mem hF hp hq hk) ha]
  symm
  unfold polynomialConvolution
  have hn := vsucc_mem_omega hk
  apply fieldGraphFiniteSum_mul_left hF hn ha
    (fun _ hi => function_value_mem (convolutionTerms_isFunctionFrom hF hp hq k) hi)
  intro i hi
  let j := value (finiteOrdinalReversal (vsucc k)) i
  have hj := (finiteOrdinalReversal_value hn hi).1
  have hjω := omega_transitive (vsucc k) j hn hj
  rw [value_convolutionTerms hF hp hqc hi, value_convolutionTerms hF hp hq hi]
  change mul F (coef p i) (coef (polynomialMul F q (polynomialGraphConstant K z a)) j) =
    mul F a (mul F (coef p i) (coef q j))
  rw [coefficient_polynomialMul_constant_right hF hq ha hjω]
  have hp' := polynomialGraphCoefficient_mem hF.zero_mem hp i
  have hq' := polynomialGraphCoefficient_mem hF.zero_mem hq j
  rw [← hF.mul_assoc hp' hq' ha, hF.mul_comm (hF.mul_closed hp' hq') ha]

/-- **Source:** Jech, Chapter 5, polynomial multiplication for root adjunction, p. 50.
**Statement:** Polynomial multiplication is associative.
**Proof:** Multiplication by a constant scales the convolution. Induct
on the length of the rightmost factor, splitting off its constant
term and shifting its tail at each successor step.
**Formalization:** Induction is on the internal natural ordinal domain,
and every intermediate operation stays within the graph carrier. -/
theorem polynomialMul_assoc (hF : IsFieldGraph F) (hp : Code p)
    (hq : Code q) (hr : Code r) :
    polynomialMul F (polynomialMul F p q) r = polynomialMul F p (polynomialMul F q r) := by
  have hpq := polynomialMul_isPolynomialCode hF hp hq
  have go (n : V) (hn : n ∈ˢ (omega : V)) :
      ∀ s, Code s → dom s = n →
        polynomialMul F (polynomialMul F p q) s = polynomialMul F p (polynomialMul F q s) := by
    apply natural_induction (fun n => ∀ s, Code s → dom s = n →
      polynomialMul F (polynomialMul F p q) s = polynomialMul F p (polynomialMul F q s)) _ _ hn
    · intro s hs hd
      have h0 : s = empty := by
        apply polynomialGraph_ext hs (polynomialGraphZero_isPolynomialCode K z)
        intro i _
        rw [coefficient_zero_outside_domain (show ¬ i ∈ˢ dom s from by rw [hd]; exact not_mem_empty i),
          polynomialGraphCoefficient_zero]
      rw [h0, polynomialMul_zero_right hF hpq, polynomialMul_zero_right hF hq,
        polynomialMul_zero_right hF hp]
    · intro m hm ih s hs hd
      let a := coef s empty
      let c := polynomialGraphConstant K z a
      let t := polynomialTail F m s
      let shift : V → V := polynomialGraphMulVariable K z
      have ha : a ∈ˢ K := polynomialGraphCoefficient_mem hF.zero_mem hs empty
      have hc : Code c := polynomialGraphConstant_isPolynomialCode ha
      have ht : Code t := polynomialTail_isPolynomialCode hF hs hm hd
      have htX : Code (shift t) := polynomialGraphMulVariable_isPolynomialCode hF.zero_mem ht
      have hqt := polynomialMul_isPolynomialCode hF hq ht
      have hqc := polynomialMul_isPolynomialCode hF hq hc
      have hqtX : Code (shift (polynomialMul F q t)) :=
        polynomialGraphMulVariable_isPolynomialCode hF.zero_mem hqt
      have hs' : s = polynomialAdd F c (shift t) :=
        polynomial_eq_constant_add_shift_tail hF hs hm hd
      have hmul : polynomialMul F (polynomialMul F p q) t = polynomialMul F p (polynomialMul F q t) :=
        ih t ht (dom_polynomialTail hF hs m)
      calc
        _ = polynomialMul F (polynomialMul F p q) (polynomialAdd F c (shift t)) :=
          congrArg (polynomialMul F (polynomialMul F p q)) hs'
        _ = polynomialAdd F (polynomialMul F (polynomialMul F p q) c)
              (shift (polynomialMul F (polynomialMul F p q) t)) := by
          rw [polynomialMul_add_right hF hpq hc htX]
          exact congrArg (polynomialAdd F (polynomialMul F (polynomialMul F p q) c))
            (polynomialMul_shift_right hF hpq ht)
        _ = polynomialAdd F (polynomialMul F p (polynomialMul F q c))
              (shift (polynomialMul F p (polynomialMul F q t))) := by
          rw [polynomialMul_assoc_constant_right hF hp hq ha, hmul]
        _ = polynomialMul F p (polynomialAdd F (polynomialMul F q c) (shift (polynomialMul F q t))) := by
          rw [polynomialMul_add_right hF hp hqc hqtX]
          exact congrArg (polynomialAdd F (polynomialMul F p (polynomialMul F q c)))
            (polynomialMul_shift_right hF hp hqt).symm
        _ = polynomialMul F p (polynomialMul F q (polynomialAdd F c (shift t))) := by
          rw [polynomialMul_add_right hF hq hc htX]
          exact congrArg (polynomialMul F p)
            (congrArg (polynomialAdd F (polynomialMul F q c)) (polynomialMul_shift_right hF hq ht).symm)
        _ = polynomialMul F p (polynomialMul F q s) :=
          congrArg (fun u => polynomialMul F p (polynomialMul F q u)) hs'.symm
  exact go (dom r) hr.domain.1 r hr rfl


/-- **Source:** Jech, Chapter 5, polynomial arithmetic for root adjunction, p. 50.
**Statement:** The actual set of normalized polynomial graphs is a
nontrivial commutative ring under the graph operations.
**Proof:** Apply the polynomial operations' closure and coefficient laws.
Zero and one differ already at the constant coefficient.
**Formalization:** The ring carrier and all polynomial operations have
been constructed on sets over the given field code. -/
theorem polynomialRing_laws (hF : IsFieldGraph F) :
    Jech.Chapter07.IsCommutativeRingOn (polynomialGraphSet K z) empty (polynomialOne F)
      (polynomialAdd F) (polynomialMul F) (polynomialNeg F) where
  zero_mem := mem_polynomialGraphSet.mpr (polynomialGraphZero_isPolynomialCode K z)
  one_mem := mem_polynomialGraphSet.mpr (polynomialOne_isPolynomialCode hF)
  zero_ne_one := by
    classical
    intro he
    have hc := congrArg (fun s : V => coef s empty) he
    rw [polynomialGraphCoefficient_zero, coefficient_polynomialOne hF, ite_eq_left rfl] at hc
    exact hF.zero_ne_one hc
  add_closed hp hq := mem_polynomialGraphSet.mpr
    (polynomialAdd_isPolynomialCode hF (mem_polynomialGraphSet.mp hp) (mem_polynomialGraphSet.mp hq))
  mul_closed hp hq := mem_polynomialGraphSet.mpr
    (polynomialMul_isPolynomialCode hF (mem_polynomialGraphSet.mp hp) (mem_polynomialGraphSet.mp hq))
  neg_closed hp := mem_polynomialGraphSet.mpr
    (polynomialNeg_isPolynomialCode hF (mem_polynomialGraphSet.mp hp))
  add_comm hp hq := polynomialAdd_comm hF (mem_polynomialGraphSet.mp hp) (mem_polynomialGraphSet.mp hq)
  add_assoc hp hq hr := polynomialAdd_assoc hF
    (mem_polynomialGraphSet.mp hp) (mem_polynomialGraphSet.mp hq) (mem_polynomialGraphSet.mp hr)
  add_zero hp := polynomialAdd_zero hF (mem_polynomialGraphSet.mp hp)
  zero_add hp := by
    rw [polynomialAdd_comm hF (polynomialGraphZero_isPolynomialCode K z)
      (mem_polynomialGraphSet.mp hp), polynomialAdd_zero hF (mem_polynomialGraphSet.mp hp)]
  add_neg hp := polynomialAdd_neg hF (mem_polynomialGraphSet.mp hp)
  mul_comm hp hq := polynomialMul_comm hF (mem_polynomialGraphSet.mp hp) (mem_polynomialGraphSet.mp hq)
  mul_assoc hp hq hr := polynomialMul_assoc hF
    (mem_polynomialGraphSet.mp hp) (mem_polynomialGraphSet.mp hq) (mem_polynomialGraphSet.mp hr)
  mul_one hp := polynomialMul_one_right hF (mem_polynomialGraphSet.mp hp)
  one_mul hp := polynomialMul_one_left hF (mem_polynomialGraphSet.mp hp)
  mul_zero hp := polynomialMul_zero_right hF (mem_polynomialGraphSet.mp hp)
  zero_mul hp := polynomialMul_zero_left hF (mem_polynomialGraphSet.mp hp)
  mul_add hp hq hr := polynomialMul_add_right hF
    (mem_polynomialGraphSet.mp hp) (mem_polynomialGraphSet.mp hq) (mem_polynomialGraphSet.mp hr)
  add_mul hp hq hr := polynomialMul_add_left hF
    (mem_polynomialGraphSet.mp hp) (mem_polynomialGraphSet.mp hq) (mem_polynomialGraphSet.mp hr)


/-- **Source:** Jech, Chapter 5, polynomial arithmetic for root adjunction, p. 50.
**Statement:** A property of the empty polynomial that is preserved by
shifting and then adding a constant holds for every normalized code.
**Proof:** Induct on the exact domain length and apply the constant-tail
decomposition at each successor.
**Formalization:** The induction ranges over internal natural ordinals
rather than a host coefficient-list type. -/
theorem polynomial_induction (hF : IsFieldGraph F) (P : V → Prop)
    (hzero : P empty)
    (hstep : ∀ a t, a ∈ˢ K → Code t → P t → P
      (polynomialAdd F (polynomialGraphConstant K z a) (polynomialGraphMulVariable K z t)))
    (hp : Code p) : P p := by
  have go (n : V) (hn : n ∈ˢ (omega : V)) : ∀ s, Code s → dom s = n → P s := by
    apply natural_induction (fun n => ∀ s, Code s → dom s = n → P s) _ _ hn
    · intro s hs hd
      have he : s = empty := by
        apply polynomialGraph_ext hs (polynomialGraphZero_isPolynomialCode K z)
        intro i _
        rw [coefficient_zero_outside_domain (show ¬ i ∈ˢ dom s from by rw [hd]; exact not_mem_empty i),
          polynomialGraphCoefficient_zero]
      exact he.symm ▸ hzero
    · intro m hm ih s hs hd
      let a := coef s empty
      let t := polynomialTail F m s
      have ha : a ∈ˢ K := polynomialGraphCoefficient_mem hF.zero_mem hs empty
      have ht : Code t := polynomialTail_isPolynomialCode hF hs hm hd
      have hs' : s = polynomialAdd F (polynomialGraphConstant K z a)
          (polynomialGraphMulVariable K z t) := polynomial_eq_constant_add_shift_tail hF hs hm hd
      exact Eq.mpr (congrArg P hs') (hstep a t ha ht (ih t ht (dom_polynomialTail hF hs m)))
  exact go (dom p) hp.domain.1 p hp rfl

/-- **Source:** Jech, Chapter 5, polynomial arithmetic for root adjunction, p. 50.
**Statement:** Shifting the left factor by one shifts its product by one.
**Proof:** Commute the factors and apply the right shift law.
**Formalization:** Shifting is the separate graph operation that adds one
to each nonzero coefficient's index. -/
theorem polynomialMul_shift_left (hF : IsFieldGraph F) (hp : Code p) (hq : Code q) :
    polynomialMul F (polynomialGraphMulVariable K z p) q =
      polynomialGraphMulVariable K z (polynomialMul F p q) := by
  rw [polynomialMul_comm hF (polynomialGraphMulVariable_isPolynomialCode hF.zero_mem hp) hq,
    polynomialMul_shift_right hF hq hp, polynomialMul_comm hF hq hp]

/-- **Source:** Jech, Chapter 5, polynomial arithmetic for root adjunction, p. 50.
**Statement:** The product of two constant polynomial graphs is the
constant of the field product.
**Proof:** Constant scaling gives the field product at zero and zero
at all other indices.
**Formalization:** The equality is of normalized graph sets. -/
theorem polynomialMul_constants (hF : IsFieldGraph F) {a b : V} (ha : a ∈ˢ K) (hb : b ∈ˢ K) :
    polynomialMul F (polynomialGraphConstant K z a) (polynomialGraphConstant K z b) =
      polynomialGraphConstant K z (mul F a b) := by
  classical
  have hca : Code (polynomialGraphConstant K z a) := polynomialGraphConstant_isPolynomialCode ha
  have hcb : Code (polynomialGraphConstant K z b) := polynomialGraphConstant_isPolynomialCode hb
  apply polynomialGraph_ext (polynomialMul_isPolynomialCode hF hca hcb)
    (polynomialGraphConstant_isPolynomialCode (hF.mul_closed ha hb))
  intro i hi
  rw [coefficient_polynomialMul_constant_right hF hca hb hi,
    polynomialGraphCoefficient_constant ha, polynomialGraphCoefficient_constant (hF.mul_closed ha hb)]
  by_cases h : i = empty
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, hF.zero_mul hb]

end Jech.Chapter05.FieldGraph
