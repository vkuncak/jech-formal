import Jech.Chapter02.FiniteOrdinalMultiplication
import Jech.Chapter04.RationalOrdinalOrder
import Jech.Chapter04.RationalOrdinalRing
import Jech.Chapter04.DyadicOrdinalRadii
import Jech.Chapter04.DedekindCompletion

/-!
# Internal continued-fraction matrices

A continuant matrix is a pair of rows, with all four entries in
omega. Each successor step appends one positive digit by updating
the four finite ordinals. The two rational tail endpoints use the
top and bottom entries at zero, and the corresponding row sums at
one. Ordinal rational normalization and comparison produce their
ordered principal cuts.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, digits of the continued-fraction correspondence, p.42.
**Definition:** Read the natural digit at a graph position, with zero as fallback for a value outside omega.
**Rationale:** The matrix update adds one to this digit to obtain the continued-fraction entry.
**Formalization:** The value is read unchanged on the intended Baire carrier. -/
noncomputable def continuedFractionOrdinalDigit (f i : V) : V := by
  classical
  exact if value f i ∈ˢ (omega : V) then value f i else empty

/-- **Source:** Jech, Chapter 4, digits of the continued-fraction correspondence, p.42.
**Statement:** Every totalized digit belongs to the internal naturals.
**Proof:** The accepted graph value and the fallback zero both lie in omega.
**Formalization:** Supplies the range hypothesis for the matrix updates. -/
theorem continuedFractionOrdinalDigit_mem (f i : V) :
    continuedFractionOrdinalDigit f i ∈ˢ (omega : V) := by
  classical
  unfold continuedFractionOrdinalDigit
  split
  · assumption
  · exact empty_mem_omega

/-- **Source:** Jech, Chapter 4, finite continued-fraction prefixes, p.42.
**Definition:** Encode a matrix by its two ordered rows.
**Rationale:** The four entries specify the numerator and denominator of the fractional-linear prefix.
**Formalization:** The matrix is a set of nested internal ordered pairs. -/
noncomputable def continuedFractionOrdinalMatrixCode (p q r s : V) : V := kpair (kpair p q) (kpair r s)

private noncomputable def cfOrdinalP (M : V) : V := pairFirst (pairFirst M)
private noncomputable def cfOrdinalQ (M : V) : V := pairSecond (pairFirst M)
private noncomputable def cfOrdinalR (M : V) : V := pairFirst (pairSecond M)
private noncomputable def cfOrdinalS (M : V) : V := pairSecond (pairSecond M)

/-- **Source:** Jech, Chapter 4, continued-fraction prefix substitution, p.42.
**Definition:** The state update appends positive digit b+1 by substituting its reciprocal tail expression.
**Rationale:** The new numerator and denominator rows follow the two linear coefficient updates.
**Formalization:** All additions and multiplications of entries are internal ordinal operations. -/
noncomputable def continuedFractionOrdinalStep (M b : V) : V :=
  continuedFractionOrdinalMatrixCode (cfOrdinalQ M)
    (ordinalAdd (ordinalAdd (cfOrdinalP M) (cfOrdinalQ M)) (ordinalMul b (cfOrdinalQ M)))
    (cfOrdinalS M)
    (ordinalAdd (ordinalAdd (cfOrdinalR M) (cfOrdinalS M)) (ordinalMul b (cfOrdinalS M)))

/-- **Source:** Jech, Chapter 4, finite continuant substitution, p.42.
**Statement:** On the four given matrix entries, the ordinal step is the explicit two-row update.
**Proof:** Read the projections of each ordered pair.
**Formalization:** The output is the actual nested pair with the four resulting ordinals. -/
theorem continuedFractionOrdinalStep_code (p q r s b : V) :
    continuedFractionOrdinalStep (continuedFractionOrdinalMatrixCode p q r s) b =
      continuedFractionOrdinalMatrixCode q (ordinalAdd (ordinalAdd p q) (ordinalMul b q))
        s (ordinalAdd (ordinalAdd r s) (ordinalMul b s)) := by
  simp only [continuedFractionOrdinalStep, cfOrdinalP, cfOrdinalQ, cfOrdinalR, cfOrdinalS,
    continuedFractionOrdinalMatrixCode, pairFirst_kpair, pairSecond_kpair]

private noncomputable def cfOrdinalIdentity : V :=
  continuedFractionOrdinalMatrixCode (vsucc empty) empty empty (vsucc empty)

private noncomputable def cfOrdinalRule (a : V → V) (h : V) : V := by
  classical
  exact if dom h = empty then cfOrdinalIdentity else
    continuedFractionOrdinalStep (value h (sUnion (dom h))) (a (sUnion (dom h)))

/-- **Source:** Jech, Chapter 4, finite continued-fraction prefixes, p.42.
**Definition:** The ordinal matrix starts with the identity and applies the digit update at every preceding stage.
**Rationale:** The state encodes the fractional-linear transformation determined by the prefix.
**Formalization:** Ordinal recursion reads previous states from the actual finite history graph. -/
noncomputable def continuedFractionOrdinalMatrix (a : V → V) (n : V) : V :=
  ordinalRecursion (cfOrdinalRule a) n

/-- **Source:** Jech, Chapter 4, empty continued-fraction prefix, p.42.
**Statement:** The empty prefix has the identity matrix.
**Proof:** The history at zero has empty domain.
**Formalization:** The identity entries are the internal ordinals zero and one. -/
theorem continuedFractionOrdinalMatrix_zero (a : V → V) :
    continuedFractionOrdinalMatrix a empty =
      continuedFractionOrdinalMatrixCode (vsucc empty) empty empty (vsucc empty) := by
  classical
  rw [continuedFractionOrdinalMatrix, ordinalRecursion_equation _ ordinal_empty,
    cfOrdinalRule, dom_graph, ite_eq_left rfl]
  rfl

/-- **Source:** Jech, Chapter 4, continued-fraction prefix substitution, p.42.
**Statement:** A successor prefix uses the update at the previous matrix and next digit.
**Proof:** The last index of the preceding history is the prescribed predecessor.
**Formalization:** The index and graph values belong to the internal set universe. -/
theorem continuedFractionOrdinalMatrix_succ (a : V → V) {n : V} (hn : n ∈ˢ (omega : V)) :
    continuedFractionOrdinalMatrix a (vsucc n) =
      continuedFractionOrdinalStep (continuedFractionOrdinalMatrix a n) (a n) := by
  classical
  have h := ordinal_natural hn
  unfold continuedFractionOrdinalMatrix
  rw [ordinalRecursion_equation (cfOrdinalRule a) h.succ, cfOrdinalRule, dom_graph,
    ite_eq_right (vsucc_ne_empty n), h.union_succ, value_graph_on _ _ (self_mem_vsucc n)]

/-- **Source:** Jech, Chapter 4, dependence on a finite continued-fraction prefix, p.42.
**Statement:** Digit assignments that agree at each position below a finite length have the same matrix at that length.
**Proof:** Use the common initial matrix and compare the successor updates by finite induction.
**Formalization:** Prefix agreement quantifies over the actual internal domain. -/
theorem continuedFractionOrdinalMatrix_congr {a b : V → V} {n : V} (hn : n ∈ˢ (omega : V))
    (h : ∀ i, i ∈ˢ n → a i = b i) :
    continuedFractionOrdinalMatrix a n = continuedFractionOrdinalMatrix b n := by
  refine natural_induction (fun n => (∀ i, i ∈ˢ n → a i = b i) →
    continuedFractionOrdinalMatrix a n = continuedFractionOrdinalMatrix b n) ?_ ?_ hn h
  · intro _
    rw [continuedFractionOrdinalMatrix_zero, continuedFractionOrdinalMatrix_zero]
  · intro i hi ih he
    rw [continuedFractionOrdinalMatrix_succ a hi, continuedFractionOrdinalMatrix_succ b hi,
      ih (fun j hj => he j (mem_vsucc.mpr (Or.inl hj))), he i (self_mem_vsucc i)]

/-- **Source:** Jech, Chapter 4, natural entries of continued-fraction prefix matrices, p.42.
**Statement:** A finite matrix formed from natural digits has four natural entries and a positive constant denominator.
**Proof:** Induct over the natural length. The update uses sums and products of natural entries and retains the positive denominator as a summand.
**Formalization:** The statement exhibits the four finite entries of the actual set code. -/
theorem continuedFractionOrdinalMatrix_valid {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {n : V} (hn : n ∈ˢ omega) :
    ∃ p q r s, p ∈ˢ (omega : V) ∧ q ∈ˢ omega ∧ r ∈ˢ omega ∧ s ∈ˢ omega ∧ s ≠ empty ∧
      continuedFractionOrdinalMatrix a n = continuedFractionOrdinalMatrixCode p q r s := by
  refine natural_induction (fun n => ∃ p q r s, p ∈ˢ (omega : V) ∧ q ∈ˢ omega ∧ r ∈ˢ omega ∧
    s ∈ˢ omega ∧ s ≠ empty ∧
    continuedFractionOrdinalMatrix a n = continuedFractionOrdinalMatrixCode p q r s) ?_ ?_ hn
  · exact ⟨vsucc empty, empty, empty, vsucc empty, vsucc_mem_omega empty_mem_omega,
      empty_mem_omega, empty_mem_omega, vsucc_mem_omega empty_mem_omega,
      vsucc_ne_empty empty, continuedFractionOrdinalMatrix_zero a⟩
  · rintro i hi ⟨p, q, r, s, hp, hq, hr, hs, hs0, he⟩
    let q' := ordinalAdd (ordinalAdd p q) (ordinalMul (a i) q)
    let s' := ordinalAdd (ordinalAdd r s) (ordinalMul (a i) s)
    have hq' := ordinalAdd_mem_omega (ordinalAdd_mem_omega hp hq) (ordinalMul_mem_omega (ha i hi) hq)
    have hs' := ordinalAdd_mem_omega (ordinalAdd_mem_omega hr hs) (ordinalMul_mem_omega (ha i hi) hs)
    have hss : s ⊆ˢ s' := (ordinalAdd_right_subset (ordinal_natural hr) (ordinal_natural hs)).trans
      (ordinalAdd_left_subset (ordinal_natural (ordinalAdd_mem_omega hr hs))
        (ordinal_natural (ordinalMul_mem_omega (ha i hi) hs)))
    have hs'0 := ne_empty_of_mem (hss empty ((ordinal_natural hs).zero_mem_iff.mpr hs0))
    refine ⟨q, q', s, s', hq, hq', hs, hs', hs'0, ?_⟩
    rw [continuedFractionOrdinalMatrix_succ a hi, he, continuedFractionOrdinalStep_code]

private theorem cfOrdinalDenominator_step {r s b : V} (hr : r ∈ˢ (omega : V))
    (hs : s ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) (hs0 : s ≠ empty) :
    ordinalAdd r s ∈ˢ ordinalAdd s (ordinalAdd (ordinalAdd r s) (ordinalMul b s)) := by
  have hd := ordinalAdd_mem_omega hr hs
  have hbs := ordinalMul_mem_omega hb hs
  have hlt := ordinalAdd_lt_of_ne_zero (ordinal_natural hd) (ordinal_natural hs) hs0
  rw [ordinalAdd_comm_finite hd hs] at hlt
  exact ordinalAdd_mono_right (ordinal_natural hs) (ordinal_natural hd)
    (ordinal_natural (ordinalAdd_mem_omega hd hbs))
    (ordinalAdd_left_subset (ordinal_natural hd) (ordinal_natural hbs)) _ hlt

/-- **Source:** Jech, Chapter 4, denominator growth for finite continued fractions, p.42.
**Statement:** At any natural length the sum of the bottom matrix entries is at least the successor of that length.
**Proof:** The empty matrix has bottom row zero and one. At each successor step its row sum strictly increases, because it retains the previous sum and adds the positive constant coefficient.
**Formalization:** The growth proof is induction on internal omega, with comparisons by ordinal inclusion. -/
private theorem cfOrdinalMatrix_den_growth {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {n : V} (hn : n ∈ˢ omega) :
    vsucc n ⊆ˢ ordinalAdd (cfOrdinalR (continuedFractionOrdinalMatrix a n))
      (cfOrdinalS (continuedFractionOrdinalMatrix a n)) := by
  refine natural_induction (fun n => vsucc n ⊆ˢ
    ordinalAdd (cfOrdinalR (continuedFractionOrdinalMatrix a n))
      (cfOrdinalS (continuedFractionOrdinalMatrix a n))) ?_ ?_ hn
  · rw [continuedFractionOrdinalMatrix_zero]
    simp only [cfOrdinalR, cfOrdinalS, continuedFractionOrdinalMatrixCode, pairFirst_kpair, pairSecond_kpair,
      ordinalAdd_zero_left ordinal_empty.succ]
    exact Subset.refl _
  · intro i hi ih
    obtain ⟨p, q, r, s, _, _, hr, hs, hs0, he⟩ := continuedFractionOrdinalMatrix_valid ha hi
    rw [he] at ih
    simp only [cfOrdinalR, cfOrdinalS, continuedFractionOrdinalMatrixCode, pairFirst_kpair, pairSecond_kpair] at ih
    rw [continuedFractionOrdinalMatrix_succ a hi, he, continuedFractionOrdinalStep_code]
    simp only [cfOrdinalR, cfOrdinalS, continuedFractionOrdinalMatrixCode, pairFirst_kpair, pairSecond_kpair]
    have hlt := cfOrdinalDenominator_step hr hs (ha i hi) hs0
    have hO := ordinal_natural (ordinalAdd_mem_omega hs
      (ordinalAdd_mem_omega (ordinalAdd_mem_omega hr hs) (ordinalMul_mem_omega (ha i hi) hs)))
    apply hO.succ_subset_iff.mpr
    rcases ((ordinal_natural hi).succ.subset_iff (ordinal_natural (ordinalAdd_mem_omega hr hs))).mp ih with heq | him
    · exact heq.symm ▸ hlt
    · exact hO.1 _ _ hlt him

/-- **Source:** Jech, Chapter 4, interval denominator for finite continued fractions, p.42.
**Statement:** The product of the two endpoint denominators is at least the successor of the prefix length.
**Proof:** The constant denominator is positive, so multiplying the sum of the bottom row by it preserves the lower bound.
**Formalization:** The statement bounds the product of the actual internal finite ordinal denominators. -/
theorem continuedFractionOrdinalMatrix_den_product_bound {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {n p q r s : V} (hn : n ∈ˢ omega)
    (h : continuedFractionOrdinalMatrix a n = continuedFractionOrdinalMatrixCode p q r s) :
    vsucc n ⊆ˢ ordinalMul s (ordinalAdd r s) := by
  obtain ⟨p', q', r', s', _, _, hr', hs', hs'0, h'⟩ := continuedFractionOrdinalMatrix_valid ha hn
  have hcode := h'.symm.trans h
  have hr : r' = r := by
    have he := congrArg cfOrdinalR hcode
    simpa only [cfOrdinalR, continuedFractionOrdinalMatrixCode, pairFirst_kpair, pairSecond_kpair] using he
  have hs : s' = s := by
    have he := congrArg cfOrdinalS hcode
    simpa only [cfOrdinalS, continuedFractionOrdinalMatrixCode, pairFirst_kpair, pairSecond_kpair] using he
  subst r'
  subst s'
  have hsum := cfOrdinalMatrix_den_growth ha hn
  rw [h] at hsum
  simp only [cfOrdinalR, cfOrdinalS, continuedFractionOrdinalMatrixCode, pairFirst_kpair, pairSecond_kpair] at hsum
  exact hsum.trans (ordinalMul_right_subset (ordinal_natural hs') hs'0 (ordinal_natural (ordinalAdd_mem_omega hr' hs')))

/-- **Source:** Jech, Chapter 4, continuant determinant identity, p.42.
**Statement:** At every finite stage, one of the two continuant cross products is the successor of the other.
**Proof:** The successor update exchanges their order and adds the same summands to both products.
**Formalization:** The signed determinant alternatives are equalities of internal finite ordinals. -/
private theorem cfOrdinalMatrix_determinant {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {n : V} (hn : n ∈ˢ omega) :
    let M := continuedFractionOrdinalMatrix a n
    vsucc (ordinalMul (cfOrdinalP M) (cfOrdinalS M)) = ordinalMul (cfOrdinalQ M) (cfOrdinalR M) ∨
      vsucc (ordinalMul (cfOrdinalQ M) (cfOrdinalR M)) = ordinalMul (cfOrdinalP M) (cfOrdinalS M) := by
  refine natural_induction (fun n => let M := continuedFractionOrdinalMatrix a n
    vsucc (ordinalMul (cfOrdinalP M) (cfOrdinalS M)) = ordinalMul (cfOrdinalQ M) (cfOrdinalR M) ∨
      vsucc (ordinalMul (cfOrdinalQ M) (cfOrdinalR M)) = ordinalMul (cfOrdinalP M) (cfOrdinalS M)) ?_ ?_ hn
  · dsimp only
    rw [continuedFractionOrdinalMatrix_zero]
    simp only [cfOrdinalP, cfOrdinalQ, cfOrdinalR, cfOrdinalS, continuedFractionOrdinalMatrixCode,
      pairFirst_kpair, pairSecond_kpair]
    right
    rw [ordinalMul_zero, ordinalMul_one ordinal_empty.succ]
  · intro i hi ih
    obtain ⟨p, q, r, s, hp, hq, hr, hs, _, he⟩ := continuedFractionOrdinalMatrix_valid ha hi
    let b := a i
    have hb : b ∈ˢ (omega : V) := ha i hi
    dsimp only at ih ⊢
    rw [he] at ih
    rw [continuedFractionOrdinalMatrix_succ a hi, he, continuedFractionOrdinalStep_code]
    simp only [cfOrdinalP, cfOrdinalQ, cfOrdinalR, cfOrdinalS, continuedFractionOrdinalMatrixCode,
      pairFirst_kpair, pairSecond_kpair] at ih ⊢
    change vsucc (ordinalMul q (ordinalAdd (ordinalAdd r s) (ordinalMul b s))) =
        ordinalMul (ordinalAdd (ordinalAdd p q) (ordinalMul b q)) s ∨
      vsucc (ordinalMul (ordinalAdd (ordinalAdd p q) (ordinalMul b q)) s) =
        ordinalMul q (ordinalAdd (ordinalAdd r s) (ordinalMul b s))
    have hA : ordinalMul q (ordinalAdd (ordinalAdd r s) (ordinalMul b s)) =
        ordinalAdd (ordinalAdd (ordinalMul q r) (ordinalMul q s)) (ordinalMul b (ordinalMul q s)) := by
      rw [ordinalMul_add (ordinal_natural hq) (ordinal_natural (ordinalAdd_mem_omega hr hs))
        (ordinal_natural (ordinalMul_mem_omega hb hs)),
        ordinalMul_add (ordinal_natural hq) (ordinal_natural hr) (ordinal_natural hs),
        ordinalMul_left_comm_finite hq hb hs]
    have hB : ordinalMul (ordinalAdd (ordinalAdd p q) (ordinalMul b q)) s =
        ordinalAdd (ordinalAdd (ordinalMul p s) (ordinalMul q s)) (ordinalMul b (ordinalMul q s)) := by
      rw [ordinalMul_add_left_finite (ordinalAdd_mem_omega hp hq) (ordinalMul_mem_omega hb hq) hs,
        ordinalMul_add_left_finite hp hq hs,
        ← ordinalMul_assoc (ordinal_natural hb) (ordinal_natural hq) (ordinal_natural hs)]
    rw [hA, hB]
    have hqs := ordinalMul_mem_omega hq hs
    have hbqs := ordinalMul_mem_omega hb hqs
    rcases ih with ih | ih
    · right
      rw [← ordinalAdd_succ_left_finite _ hbqs, ← ordinalAdd_succ_left_finite _ hqs, ih]
    · left
      rw [← ordinalAdd_succ_left_finite _ hbqs, ← ordinalAdd_succ_left_finite _ hqs, ih]

/-- **Source:** Jech, Chapter 4, continuant determinant identity, p.42.
**Statement:** The cross products of the ordinal matrix rows differ by one.
**Proof:** Finite induction uses the exact row update, which exchanges the products and adds the same terms to both.
**Formalization:** A matrix code exposes the four internal ordinals in the determinant equation. -/
theorem continuedFractionOrdinalMatrix_determinant {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {n p q r s : V} (hn : n ∈ˢ omega)
    (h : continuedFractionOrdinalMatrix a n = continuedFractionOrdinalMatrixCode p q r s) :
    vsucc (ordinalMul p s) = ordinalMul q r ∨ vsucc (ordinalMul q r) = ordinalMul p s := by
  have hd := cfOrdinalMatrix_determinant ha hn
  dsimp only at hd
  rw [h] at hd
  simpa only [cfOrdinalP, cfOrdinalQ, cfOrdinalR, cfOrdinalS,
    continuedFractionOrdinalMatrixCode, pairFirst_kpair, pairSecond_kpair] using hd

/-- **Source:** Jech, Chapter 4, tail-zero continued-fraction endpoint, p.42.
**Definition:** A matrix's zero-tail endpoint is the constant numerator divided by its constant denominator.
**Rationale:** Setting the tail to zero leaves the finite convergent.
**Formalization:** The ratio is normalized using the internal ordinal rational operation. -/
noncomputable def continuedFractionOrdinalTailZero (M : V) : V :=
  rationalOrdinalNormalize (sumLeft (cfOrdinalQ M)) (cfOrdinalS M)

/-- **Source:** Jech, Chapter 4, tail-one continued-fraction endpoint, p.42.
**Definition:** The one-tail endpoint divides the sum of the numerator row by the sum of the denominator row.
**Rationale:** This is the other endpoint of the tail interval.
**Formalization:** Row sums and rational normalization use the internal finite ordinals. -/
noncomputable def continuedFractionOrdinalTailOne (M : V) : V :=
  rationalOrdinalNormalize (sumLeft (ordinalAdd (cfOrdinalP M) (cfOrdinalQ M)))
    (ordinalAdd (cfOrdinalR M) (cfOrdinalS M))

/-- **Source:** Jech, Chapter 4, continued-fraction tail endpoints, p.42.
**Statement:** Evaluation of the two endpoints on explicit rows gives their reduced ordinal fractions.
**Proof:** Evaluate the matrix coordinate projections.
**Formalization:** Both endpoint coordinates are actual rational set codes. -/
theorem continuedFractionOrdinalTails_code (p q r s : V) :
    continuedFractionOrdinalTailZero (continuedFractionOrdinalMatrixCode p q r s) =
      rationalOrdinalNormalize (sumLeft q) s ∧
    continuedFractionOrdinalTailOne (continuedFractionOrdinalMatrixCode p q r s) =
      rationalOrdinalNormalize (sumLeft (ordinalAdd p q)) (ordinalAdd r s) := by
  simp only [continuedFractionOrdinalTailZero, continuedFractionOrdinalTailOne, cfOrdinalP, cfOrdinalQ,
    cfOrdinalR, cfOrdinalS, continuedFractionOrdinalMatrixCode, pairFirst_kpair, pairSecond_kpair, and_self]

/-- **Source:** Jech, Chapter 4, finite continued-fraction endpoint cuts, p.42.
**Statement:** Both tail endpoints of a finite matrix with natural digits are reduced ordinal rationals.
**Proof:** Both denominator ordinals are positive and both numerator ordinals are natural, so normalization lands in the reduced carrier.
**Formalization:** The carrier bound holds for the actual endpoint values. -/
theorem continuedFractionOrdinalTails_mem {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {n : V} (hn : n ∈ˢ omega) :
    continuedFractionOrdinalTailZero (continuedFractionOrdinalMatrix a n) ∈ˢ (rationalOrdinalSet : V) ∧
      continuedFractionOrdinalTailOne (continuedFractionOrdinalMatrix a n) ∈ˢ rationalOrdinalSet := by
  obtain ⟨p, q, r, s, hp, hq, hr, hs, hs0, he⟩ := continuedFractionOrdinalMatrix_valid ha hn
  rw [he, (continuedFractionOrdinalTails_code p q r s).1,
    (continuedFractionOrdinalTails_code p q r s).2]
  have hsum0 := ne_empty_of_mem
    (ordinalAdd_right_subset (ordinal_natural hr) (ordinal_natural hs) empty
      ((ordinal_natural hs).zero_mem_iff.mpr hs0))
  exact ⟨(rationalOrdinalNormalize_spec (sumLeft_mem hq) hs hs0).1,
    (rationalOrdinalNormalize_spec (sumLeft_mem (ordinalAdd_mem_omega hp hq))
      (ordinalAdd_mem_omega hr hs) hsum0).1⟩

/-- **Source:** Jech, Chapter 4, continued-fraction prefix intervals, p.42.
**Definition:** Put the principal cuts of the two rational tail endpoints in increasing order.
**Rationale:** The orientation of the tail map can change with the prefix.
**Formalization:** Compare the endpoints in the internal ordinal rational order. -/
noncomputable def continuedFractionOrdinalEndpoints (M : V) : V := by
  classical
  let p := continuedFractionOrdinalTailZero M
  let q := continuedFractionOrdinalTailOne M
  let cut : V → V := principalCut RationalOrdinalLT rationalOrdinalSet
  exact if RationalOrdinalLT q p then kpair (cut q) (cut p) else kpair (cut p) (cut q)

private theorem cfInt_add_tagged {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    integerOrdinalAdd (sumLeft a) (sumLeft b) = sumLeft (ordinalAdd a b) := by
  simp only [integerOrdinalAdd, (integerOrdinalParts_left a).1, (integerOrdinalParts_left a).2,
    (integerOrdinalParts_left b).1, (integerOrdinalParts_left b).2, ordinalAdd_zero]
  exact integerOfOrdinalDifference_zero_right (ordinalAdd_mem_omega ha hb)

private theorem cfInt_mul_tagged {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    integerOrdinalMul (sumLeft a) (sumLeft b) = sumLeft (ordinalMul a b) := by
  simp only [integerOrdinalMul, (integerOrdinalParts_left a).1, (integerOrdinalParts_left a).2,
    (integerOrdinalParts_left b).1, (integerOrdinalParts_left b).2, ordinalMul_zero,
    ordinalMul_zero_left (ordinal_natural hb), ordinalAdd_zero]
  exact integerOfOrdinalDifference_zero_right (ordinalMul_mem_omega ha hb)

private theorem cfInt_lt_tagged (a b : V) : IntegerOrdinalLT (sumLeft a) (sumLeft b) ↔ a ∈ˢ b := by
  simp only [IntegerOrdinalLT, (integerOrdinalParts_left a).1, (integerOrdinalParts_left a).2,
    (integerOrdinalParts_left b).1, (integerOrdinalParts_left b).2, ordinalAdd_zero]

private theorem cfInt_succ_sub (a : V) (ha : a ∈ˢ (omega : V)) :
    integerOrdinalAdd (sumLeft (vsucc a)) (integerOrdinalNeg (sumLeft a)) =
      sumLeft (vsucc empty) := by
  have h1 : (vsucc empty : V) ∈ˢ omega := vsucc_mem_omega empty_mem_omega
  have ha' : sumLeft a ∈ˢ (integerSet : V) := sumLeft_mem ha
  have h1' : sumLeft (vsucc empty) ∈ˢ (integerSet : V) := sumLeft_mem h1
  have haN := integerOrdinalNeg_mem ha'
  rw [← ordinalAdd_one a, ← cfInt_add_tagged ha h1, integerOrdinalAdd_comm ha' h1',
    integerOrdinalAdd_assoc h1' ha' haN, integerOrdinalAdd_neg ha', integerOrdinalAdd_zero h1']

private theorem cfFraction_sub_cross_succ {u l d e b : V} (hu : u ∈ˢ (omega : V))
    (hl : l ∈ˢ (omega : V)) (hd : d ∈ˢ (omega : V)) (he : e ∈ˢ (omega : V))
    (hd0 : d ≠ empty) (he0 : e ≠ empty) (hb : b ∈ˢ (omega : V))
    (hU : ordinalMul u e = vsucc b) (hL : ordinalMul l d = b) :
    rationalOrdinalAdd (rationalOrdinalNormalize (sumLeft u) d)
      (rationalOrdinalNeg (rationalOrdinalNormalize (sumLeft l) e)) =
        rationalOrdinalNormalize (sumLeft (vsucc empty)) (ordinalMul d e) := by
  rw [rationalOrdinalNeg_normalize (sumLeft_mem hl) he he0,
    rationalOrdinalAdd_normalize (sumLeft_mem hu) (integerOrdinalNeg_mem (sumLeft_mem hl))
      hd hd0 he he0,
    integerOrdinalNeg_mul (sumLeft_mem hl) (sumLeft_mem hd), cfInt_mul_tagged hu he,
    cfInt_mul_tagged hl hd, hU, hL, cfInt_succ_sub b hb]

private theorem cfFraction_lt_cross {p q r s : V} (hp : p ∈ˢ (omega : V))
    (hq : q ∈ˢ (omega : V)) (hr : r ∈ˢ (omega : V)) (hs : s ∈ˢ (omega : V))
    (hq0 : q ≠ empty) (hs0 : s ≠ empty) :
    RationalOrdinalLT (rationalOrdinalNormalize (sumLeft p) q) (rationalOrdinalNormalize (sumLeft r) s) ↔
      ordinalMul p s ∈ˢ ordinalMul r q := by
  rw [rationalOrdinalNormalize_lt_iff (sumLeft_mem hp) (sumLeft_mem hr) hq hq0 hs hs0,
    cfInt_mul_tagged hp hs, cfInt_mul_tagged hr hq, cfInt_lt_tagged]

/-- **Source:** Jech, Chapter 4, widths of continued-fraction prefix intervals, p.42.
**Definition:** Subtract the smaller ordinal rational endpoint from the larger one.
**Rationale:** The width is independent of the orientation of the continuant matrix.
**Formalization:** Both endpoint comparison and subtraction use the internal ordinal rational field. -/
noncomputable def continuedFractionOrdinalWidth (M : V) : V := by
  classical
  let p := continuedFractionOrdinalTailZero M
  let q := continuedFractionOrdinalTailOne M
  exact if RationalOrdinalLT q p then rationalOrdinalAdd p (rationalOrdinalNeg q)
    else rationalOrdinalAdd q (rationalOrdinalNeg p)

/-- **Source:** Jech, Chapter 4, exact width of a continued-fraction prefix interval, p.42.
**Statement:** The interval width is the unit fraction whose denominator is the product of the endpoint denominators.
**Proof:** Use the determinant-one relation to orient the endpoints. Cross multiplication shows that subtracting the lower endpoint gives raw numerator one.
**Formalization:** The determinant, endpoint comparison, and normalized difference use ordinal arithmetic. -/
theorem continuedFractionOrdinalWidth_eq {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {n p q r s : V} (hn : n ∈ˢ omega)
    (h : continuedFractionOrdinalMatrix a n = continuedFractionOrdinalMatrixCode p q r s)
    (hp : p ∈ˢ omega) (hq : q ∈ˢ omega) (hr : r ∈ˢ omega) (hs : s ∈ˢ omega) (hs0 : s ≠ empty) :
    continuedFractionOrdinalWidth (continuedFractionOrdinalMatrix a n) =
      rationalOrdinalNormalize (sumLeft (vsucc empty)) (ordinalMul s (ordinalAdd r s)) := by
  classical
  let u := ordinalAdd p q
  let d := ordinalAdd r s
  let A := ordinalMul u s
  let B := ordinalMul q d
  have hu : u ∈ˢ (omega : V) := ordinalAdd_mem_omega hp hq
  have hd : d ∈ˢ (omega : V) := ordinalAdd_mem_omega hr hs
  have hd0 : d ≠ empty := ne_empty_of_mem (ordinalAdd_right_subset (ordinal_natural hr)
    (ordinal_natural hs) empty ((ordinal_natural hs).zero_mem_iff.mpr hs0))
  have hA : A = ordinalAdd (ordinalMul p s) (ordinalMul q s) := ordinalMul_add_left_finite hp hq hs
  have hB : B = ordinalAdd (ordinalMul q r) (ordinalMul q s) :=
    ordinalMul_add (ordinal_natural hq) (ordinal_natural hr) (ordinal_natural hs)
  have hdet := continuedFractionOrdinalMatrix_determinant ha hn h
  have hc := continuedFractionOrdinalTails_code p q r s
  unfold continuedFractionOrdinalWidth
  dsimp only
  rw [h, hc.1, hc.2]
  change (if RationalOrdinalLT (rationalOrdinalNormalize (sumLeft u) d)
      (rationalOrdinalNormalize (sumLeft q) s)
    then rationalOrdinalAdd (rationalOrdinalNormalize (sumLeft q) s)
      (rationalOrdinalNeg (rationalOrdinalNormalize (sumLeft u) d))
    else rationalOrdinalAdd (rationalOrdinalNormalize (sumLeft u) d)
      (rationalOrdinalNeg (rationalOrdinalNormalize (sumLeft q) s))) = _
  have hcmp := cfFraction_lt_cross hu hd hq hs hd0 hs0
  have hAω : A ∈ˢ (omega : V) := ordinalMul_mem_omega hu hs
  have hBω : B ∈ˢ (omega : V) := ordinalMul_mem_omega hq hd
  rcases hdet with hlt | hlt
  · have he : vsucc A = B := by
      rw [hA, hB, ← ordinalAdd_succ_left_finite _ (ordinalMul_mem_omega hq hs), hlt]
    have horder : A ∈ˢ B := he ▸ self_mem_vsucc A
    rw [ite_eq_left (hcmp.mpr horder)]
    exact cfFraction_sub_cross_succ hq hu hs hd hs0 hd0 hAω he.symm rfl
  · have he : vsucc B = A := by
      rw [hA, hB, ← ordinalAdd_succ_left_finite _ (ordinalMul_mem_omega hq hs), hlt]
    have horder : ¬ A ∈ˢ B := fun hlt =>
      (ordinal_natural hAω).not_mem_self
        ((ordinal_natural hAω).transitive _ _ (he ▸ self_mem_vsucc B) hlt)
    rw [ite_eq_right (fun h => horder (hcmp.mp h))]
    rw [cfFraction_sub_cross_succ hu hq hd hs hd0 hs0 hBω he.symm rfl,
      ordinalMul_comm_finite hd hs]

/-- **Source:** Jech, Chapter 4, shrinking continued-fraction approximations, p.42.
**Statement:** After an internal natural threshold the ordinal widths of all prefixes are smaller than any given positive ordinal rational.
**Proof:** Use a small dyadic unit fraction. The bottom product is at least the successor of each later length, and a larger denominator decreases a unit fraction.
**Formalization:** The common cutoff, denominator growth, and width comparison are all internal. -/
theorem continuedFractionOrdinalWidth_small {e : V} (he : e ∈ˢ (rationalOrdinalSet : V))
    (he0 : RationalOrdinalLT rationalOrdinalZero e) :
    ∃ N, N ∈ˢ (omega : V) ∧ ∀ a : V → V, (∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) →
      ∀ n, n ∈ˢ (omega : V) → N ⊆ˢ n →
      RationalOrdinalLT (continuedFractionOrdinalWidth (continuedFractionOrdinalMatrix a n)) e := by
  obtain ⟨k, hk, hsmall⟩ := dyadicOrdinalWeight_small he he0
  let N := dyadicOrdinalDenominator k
  have hN := dyadicOrdinalDenominator_mem hk
  have hN0 : N ≠ empty := ne_empty_of_mem (one_mem_dyadicOrdinalDenominator hk)
  have h1 : (vsucc empty : V) ∈ˢ omega := vsucc_mem_omega empty_mem_omega
  have h1' : sumLeft (vsucc empty) ∈ˢ (integerSet : V) := sumLeft_mem h1
  have hweight : rationalOrdinalNormalize (sumLeft (vsucc empty)) N = dyadicOrdinalWeight k := by
    apply rationalOrdinalNormalize_eq_of_reduced h1' hN hN0 (dyadicOrdinalWeight_mem hk)
    rw [dyadicOrdinalWeight, pairFirst_kpair, pairSecond_kpair]
  refine ⟨N, hN, fun a ha n hn hNn => ?_⟩
  obtain ⟨p, q, r, s, hp, hq, hr, hs, hs0, hmatrix⟩ := continuedFractionOrdinalMatrix_valid ha hn
  let d := ordinalAdd r s
  let D := ordinalMul s d
  have hd : d ∈ˢ (omega : V) := ordinalAdd_mem_omega hr hs
  have hD : D ∈ˢ (omega : V) := ordinalMul_mem_omega hs hd
  have hD₁ : vsucc n ⊆ˢ D := continuedFractionOrdinalMatrix_den_product_bound ha hn hmatrix
  have hND : N ∈ˢ D := hD₁ _ (by
    rcases ((ordinal_natural hN).subset_iff (ordinal_natural hn)).mp hNn with heq | hlt
    · exact mem_vsucc.mpr (Or.inr heq)
    · exact mem_vsucc.mpr (Or.inl hlt))
  have hD0 : D ≠ empty := ne_empty_of_mem hND
  have hlt := (cfFraction_lt_cross h1 hD h1 hN hD0 hN0).mpr (by
    rw [ordinalMul_one_left (ordinal_natural hN), ordinalMul_one_left (ordinal_natural hD)]
    exact hND)
  rw [hweight] at hlt
  rw [continuedFractionOrdinalWidth_eq ha hn hmatrix hp hq hr hs hs0]
  exact rationalOrdinalLT_linearOrder.trans (rationalOrdinalNormalize_spec h1' hD hD0).1
    (dyadicOrdinalWeight_mem hk) he hlt hsmall

/-- **Source:** Jech, Chapter 4, width of continued-fraction prefix intervals, p.42.
**Statement:** Every finite prefix width belongs to the reduced ordinal rational carrier.
**Proof:** Its width is normalized over the positive product of its endpoint denominators.
**Formalization:** Membership holds for the actual internal fraction. -/
theorem continuedFractionOrdinalWidth_mem {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {n : V} (hn : n ∈ˢ omega) :
    continuedFractionOrdinalWidth (continuedFractionOrdinalMatrix a n) ∈ˢ (rationalOrdinalSet : V) := by
  obtain ⟨p, q, r, s, hp, hq, hr, hs, hs0, hmatrix⟩ := continuedFractionOrdinalMatrix_valid ha hn
  rw [continuedFractionOrdinalWidth_eq ha hn hmatrix hp hq hr hs hs0]
  have hd := ordinalAdd_mem_omega hr hs
  have hprod := ordinalMul_mem_omega hs hd
  have hprod0 := ne_empty_of_mem (continuedFractionOrdinalMatrix_den_product_bound ha hn hmatrix _
    ((ordinal_natural hn).succ.zero_mem_iff.mpr (vsucc_ne_empty n)))
  exact (rationalOrdinalNormalize_spec (sumLeft_mem (vsucc_mem_omega empty_mem_omega)) hprod hprod0).1

private theorem cfOrdinal_gap {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V))
    (hab : a ∈ˢ b) : ∃ d, d ∈ˢ (omega : V) ∧ d ≠ empty ∧ ordinalAdd a d = b := by
  have hA := ordinal_natural ha
  have hB := ordinal_natural hb
  obtain ⟨d, hd, he, _⟩ := ordinalAdd_remainder hA hB (hB.subset_of_mem hab)
  have hsub := ordinalAdd_right_subset hA hd
  rw [he] at hsub
  have hdω : d ∈ˢ (omega : V) := by
    rcases (hd.subset_iff hB).mp hsub with rfl | hlt
    · exact hb
    · exact omega_transitive b d hb hlt
  refine ⟨d, hdω, ?_, he⟩
  intro hz
  rw [hz, ordinalAdd_zero] at he
  exact hB.not_mem_self (he ▸ hab)

private theorem cfOrdinalMul_swap_right {a b c : V}
    (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) (hc : c ∈ˢ (omega : V)) :
    ordinalMul (ordinalMul a b) c = ordinalMul (ordinalMul a c) b := by
  rw [← ordinalMul_assoc (ordinal_natural ha) (ordinal_natural hb) (ordinal_natural hc),
    ordinalMul_comm_finite hb hc, ordinalMul_assoc (ordinal_natural ha) (ordinal_natural hc) (ordinal_natural hb)]

private theorem cfOrdinalFarey_tagged {p q r s m d : V}
    (hp : p ∈ˢ (omega : V)) (hq : q ∈ˢ (omega : V))
    (hr : r ∈ˢ (omega : V)) (hs : s ∈ˢ (omega : V))
    (hm : m ∈ˢ (omega : V)) (hd : d ∈ˢ (omega : V))
    (hdet : vsucc (ordinalMul p s) = ordinalMul r q)
    (hl : ordinalMul p d ∈ˢ ordinalMul m q) (hu : ordinalMul m s ∈ˢ ordinalMul r d) :
    ordinalAdd q s ⊆ˢ d := by
  have hpd := ordinalMul_mem_omega hp hd
  have hmq := ordinalMul_mem_omega hm hq
  have hms := ordinalMul_mem_omega hm hs
  have hrd := ordinalMul_mem_omega hr hd
  obtain ⟨u, huω, hu0, hleft⟩ := cfOrdinal_gap hpd hmq hl
  obtain ⟨v, hvω, hv0, hright⟩ := cfOrdinal_gap hms hrd hu
  have hL : ordinalAdd (ordinalMul (ordinalMul p s) d) (ordinalMul u s) =
      ordinalMul (ordinalMul m s) q := by
    rw [cfOrdinalMul_swap_right hp hs hd, ← ordinalMul_add_left_finite hpd huω hs, hleft,
      cfOrdinalMul_swap_right hm hq hs]
  have hR : ordinalAdd (ordinalMul (ordinalMul m s) q) (ordinalMul v q) =
      ordinalMul (ordinalMul r q) d := by
    rw [← ordinalMul_add_left_finite hms hvω hq, hright, cfOrdinalMul_swap_right hr hd hq]
  have hD : ordinalMul (ordinalMul r q) d = ordinalAdd (ordinalMul (ordinalMul p s) d) d := by
    rw [← hdet, ordinalMul_succ_left_finite (ordinalMul_mem_omega hp hs) hd]
  have hCommon := ordinal_mul (ordinal_mul (ordinal_natural hp) (ordinal_natural hs)) (ordinal_natural hd)
  have hU := ordinal_mul (ordinal_natural huω) (ordinal_natural hs)
  have hV := ordinal_mul (ordinal_natural hvω) (ordinal_natural hq)
  have hsum : ordinalAdd (ordinalMul u s) (ordinalMul v q) = d := by
    apply ordinalAdd_left_cancel hCommon (ordinal_add hU hV) (ordinal_natural hd)
    rw [ordinalAdd_assoc hCommon hU hV, hL, hR, hD]
  rw [← hsum, ordinalAdd_comm_finite hq hs]
  have huSub := ordinalMul_right_subset (ordinal_natural huω) hu0 (ordinal_natural hs)
  have hvSub := ordinalMul_right_subset (ordinal_natural hvω) hv0 (ordinal_natural hq)
  exact (ordinalAdd_mono_left (ordinal_natural hs) hU (ordinal_natural hq) huSub).trans
    (ordinalAdd_mono_right hU (ordinal_natural hq) hV hvSub)

/-- **Source:** Jech, Chapter 4, Farey neighbors and continued-fraction irrationality, p.42.
**Statement:** A reduced ordinal rational strictly between two determinant-one fractions has denominator at least the sum of their positive denominators.
**Proof:** The two strictly positive cross-product gaps exist as finite ordinals. The weighted sum of those gaps equals the intermediate denominator by the determinant identity.
**Formalization:** The entire comparison uses normalized cuts' internal rational codes, finite ordinal products, and exact ordinal remainder. -/
theorem ordinalRational_between_farey_denominator {p q r s z : V}
    (hp : p ∈ˢ (omega : V)) (hq : q ∈ˢ (omega : V))
    (hr : r ∈ˢ (omega : V)) (hs : s ∈ˢ (omega : V))
    (hq0 : q ≠ empty) (hs0 : s ≠ empty)
    (hdet : vsucc (ordinalMul p s) = ordinalMul r q)
    (hz : z ∈ˢ (rationalOrdinalSet : V))
    (hl : RationalOrdinalLT (rationalOrdinalNormalize (sumLeft p) q) z)
    (hu : RationalOrdinalLT z (rationalOrdinalNormalize (sumLeft r) s)) :
    ordinalAdd q s ⊆ˢ pairSecond z := by
  obtain ⟨a, _, d, _, rfl⟩ := mem_prod.mp (mem_sep.mp hz).1
  obtain ⟨ha, hd, hd0, _⟩ := kpair_mem_rationalOrdinalSet.mp hz
  have hz' := rationalOrdinalNormalize_parts hz
  rw [pairFirst_kpair, pairSecond_kpair] at hz'
  rw [← hz'] at hl hu
  rw [pairSecond_kpair]
  rcases mem_cardinalSumCarrier.mp ha with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · exact cfOrdinalFarey_tagged hp hq hr hs hm hd hdet
      ((cfFraction_lt_cross hp hq hm hd hq0 hd0).mp hl)
      ((cfFraction_lt_cross hm hd hr hs hd0 hs0).mp hu)
  · have hlt := (rationalOrdinalNormalize_lt_iff (sumLeft_mem hp) ha hq hq0 hd hd0).mp hl
    have hpos := (integerOrdinalParts_mul_nat ha hq).1
    rw [(integerOrdinalParts_right m).1, ordinalMul_zero] at hpos
    rw [cfInt_mul_tagged hp hd, IntegerOrdinalLT, hpos,
      (integerOrdinalParts_left (ordinalMul p d)).2, ordinalAdd_zero] at hlt
    exact (not_mem_empty _ hlt).elim

/-- **Source:** Jech, Chapter 4, rational denominator bound inside a continued-fraction interval, p.42.
**Statement:** A reduced ordinal rational strictly between a finite prefix's endpoints has denominator at least two successors of the prefix length.
**Proof:** Orient the two endpoint fractions by the continuant determinant. The Farey bound and growth of the bottom row imply the stated lower bound.
**Formalization:** The comparisons and denominator use the actual internal ordinal codes. -/
theorem continuedFractionOrdinalInterval_denominator {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {n z : V} (hn : n ∈ˢ omega)
    (hz : z ∈ˢ (rationalOrdinalSet : V))
    (h : let M := continuedFractionOrdinalMatrix a n
      let p := continuedFractionOrdinalTailZero M
      let q := continuedFractionOrdinalTailOne M
      (RationalOrdinalLT p z ∧ RationalOrdinalLT z q) ∨
        (RationalOrdinalLT q z ∧ RationalOrdinalLT z p)) :
    vsucc (vsucc n) ⊆ˢ pairSecond z := by
  obtain ⟨p, q, r, s, hp, hq, hr, hs, hs0, he⟩ := continuedFractionOrdinalMatrix_valid ha hn
  let u := ordinalAdd p q
  let d := ordinalAdd r s
  have hu : u ∈ˢ (omega : V) := ordinalAdd_mem_omega hp hq
  have hd : d ∈ˢ (omega : V) := ordinalAdd_mem_omega hr hs
  have hd0 : d ≠ empty := ne_empty_of_mem (ordinalAdd_right_subset (ordinal_natural hr)
    (ordinal_natural hs) empty ((ordinal_natural hs).zero_mem_iff.mpr hs0))
  have hA : ordinalMul u s = ordinalAdd (ordinalMul p s) (ordinalMul q s) :=
    ordinalMul_add_left_finite hp hq hs
  have hB : ordinalMul q d = ordinalAdd (ordinalMul q r) (ordinalMul q s) :=
    ordinalMul_add (ordinal_natural hq) (ordinal_natural hr) (ordinal_natural hs)
  have hdet := continuedFractionOrdinalMatrix_determinant ha hn he
  dsimp only at h
  rw [he, (continuedFractionOrdinalTails_code p q r s).1,
    (continuedFractionOrdinalTails_code p q r s).2] at h
  have hg := cfOrdinalMatrix_den_growth ha hn
  rw [he] at hg
  simp only [cfOrdinalR, cfOrdinalS, continuedFractionOrdinalMatrixCode, pairFirst_kpair, pairSecond_kpair] at hg
  have hdlt : d ∈ˢ ordinalAdd d s := ordinalAdd_lt_of_ne_zero (ordinal_natural hd) (ordinal_natural hs) hs0
  have hcut : vsucc (vsucc n) ⊆ˢ ordinalAdd d s := (ordinal_natural (ordinalAdd_mem_omega hd hs)).succ_subset_iff.mpr
    (by
      rcases ((ordinal_natural hn).succ.subset_iff (ordinal_natural hd)).mp hg with heq | hlt
      · rw [heq]
        exact hdlt
      · exact (ordinal_natural (ordinalAdd_mem_omega hd hs)).1 _ _ hdlt hlt)
  have hz₀ := rationalOrdinalNormalize_spec (sumLeft_mem hq) hs hs0
  have hz₁ := rationalOrdinalNormalize_spec (sumLeft_mem hu) hd hd0
  rcases hdet with h01 | h10
  · have hCross : vsucc (ordinalMul u s) = ordinalMul q d := by
      rw [hA, hB, ← ordinalAdd_succ_left_finite _ (ordinalMul_mem_omega hq hs), h01]
    have hlt := (cfFraction_lt_cross hu hd hq hs hd0 hs0).mpr (hCross ▸ self_mem_vsucc _)
    rcases h with h | h
    · exact (rationalOrdinalLT_linearOrder.irrefl hz₀.1
        (rationalOrdinalLT_linearOrder.trans hz₀.1 hz₁.1 hz₀.1
          (rationalOrdinalLT_linearOrder.trans hz₀.1 hz hz₁.1 h.1 h.2) hlt)).elim
    · exact hcut.trans (ordinalRational_between_farey_denominator hu hd hq hs hd0 hs0 hCross hz h.1 h.2)
  · have hCross : vsucc (ordinalMul q d) = ordinalMul u s := by
      rw [hA, hB, ← ordinalAdd_succ_left_finite _ (ordinalMul_mem_omega hq hs), h10]
    have hlt := (cfFraction_lt_cross hq hs hu hd hs0 hd0).mpr (hCross ▸ self_mem_vsucc _)
    rcases h with h | h
    · have hb := ordinalRational_between_farey_denominator hq hs hu hd hs0 hd0 hCross hz h.1 h.2
      rw [ordinalAdd_comm_finite hs hd] at hb
      exact hcut.trans hb
    · exact (rationalOrdinalLT_linearOrder.irrefl hz₁.1
        (rationalOrdinalLT_linearOrder.trans hz₁.1 hz₀.1 hz₁.1
          (rationalOrdinalLT_linearOrder.trans hz₁.1 hz hz₀.1 h.1 h.2) hlt)).elim

end Jech.Chapter04
