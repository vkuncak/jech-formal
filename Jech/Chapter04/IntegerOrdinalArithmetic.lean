import Jech.Chapter04.Integers
import Jech.Chapter02.BoundedGraphs
import Jech.Chapter02.FiniteOrdinalArithmetic

/-!
# Integer arithmetic on tagged finite ordinals

The first tag stores a nonnegative magnitude. The second tag stores the
predecessor of a positive negative magnitude. A pair of finite ordinals
represents a difference. Cancelling the smaller ordinal from the larger
one gives the canonical tagged code. The remainder is recovered by
bounded Separation and union.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Definition:** Read the nonnegative part of a tagged integer.
**Rationale:** Only a code with the first tag contributes a positive magnitude.
**Formalization:** The result uses the tag and value coordinates of the internal pair. -/
noncomputable def integerPositiveOrdinal (x : V) : V := by
  classical
  exact if pairFirst x = empty then pairSecond x else empty

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Definition:** Read the magnitude of the negative part of a tagged integer.
**Rationale:** The second tag stores the predecessor of the magnitude, so this part is positive there.
**Formalization:** Use the internal successor of the pair's second coordinate. -/
noncomputable def integerNegativeOrdinal (x : V) : V := by
  classical
  exact if pairFirst x = empty then empty else vsucc (pairSecond x)

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Statement:** A first-tag code contributes its given magnitude and has zero negative part.
**Proof:** Read the two coordinates of the tagged pair.
**Formalization:** The equations hold directly for sets. -/
theorem integerOrdinalParts_left (n : V) :
    integerPositiveOrdinal (sumLeft n) = n ∧ integerNegativeOrdinal (sumLeft n) = empty := by
  simp [integerPositiveOrdinal, integerNegativeOrdinal, sumLeft, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Statement:** A second-tag code has zero positive part and negative magnitude the successor of its index.
**Proof:** Read the coordinates and distinguish the two tags.
**Formalization:** No integer decoding enters the equations. -/
theorem integerOrdinalParts_right (n : V) :
    integerPositiveOrdinal (sumRight n) = empty ∧ integerNegativeOrdinal (sumRight n) = vsucc n := by
  simp [integerPositiveOrdinal, integerNegativeOrdinal, sumRight, pairFirst_kpair, pairSecond_kpair, vsucc_ne_empty]

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Statement:** Both magnitudes of an integer carrier member are finite ordinals.
**Proof:** Read the coordinates in the two summands and use successor closure.
**Formalization:** Both claims are membership in the internal omega. -/
theorem integerOrdinalParts_mem {x : V} (hx : x ∈ˢ (integerSet : V)) :
    integerPositiveOrdinal x ∈ˢ (omega : V) ∧ integerNegativeOrdinal x ∈ˢ (omega : V) := by
  rcases mem_cardinalSumCarrier.mp hx with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
  · rw [(integerOrdinalParts_left n).1, (integerOrdinalParts_left n).2]
    exact ⟨hn, empty_mem_omega⟩
  · rw [(integerOrdinalParts_right n).1, (integerOrdinalParts_right n).2]
    exact ⟨empty_mem_omega, vsucc_mem_omega hn⟩

/-- **Source:** Jech, Chapter 2, Lemma 2.25(ii), p. 24, applied to finite ordinals.
**Definition:** Take the union of all ordinals at most `p` whose sum on the right of `n` is `p`.
**Rationale:** When `n` is at most `p`, the sole candidate is the unique additive remainder.
**Formalization:** The candidate set is separated from the successor of `p`. -/
noncomputable def finiteOrdinalDifference (p n : V) : V :=
  sUnion (sep (vsucc p) (fun d => ordinalAdd n d = p))

/-- **Source:** Jech, Chapter 2, Lemma 2.25(ii), p. 24, applied to finite ordinals.
**Statement:** Subtracting the smaller finite ordinal gives a finite ordinal and the expected sum equation.
**Proof:** The unique ordinal remainder is at most the minuend, so the separated set is its singleton.
**Formalization:** Taking the union recovers the remainder without choosing a witness in the definition. -/
theorem finiteOrdinalDifference_spec {p n : V} (hp : p ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V))
    (h : n ⊆ˢ p) : finiteOrdinalDifference p n ∈ˢ (omega : V) ∧
      ordinalAdd n (finiteOrdinalDifference p n) = p := by
  obtain ⟨d, hd, he, hu⟩ := ordinalAdd_remainder (ordinal_natural hn) (ordinal_natural hp) h
  have hdsub : d ⊆ˢ p := he ▸ ordinalAdd_right_subset (ordinal_natural hn) hd
  have hdvs : d ∈ˢ vsucc p := by
    rcases (hd.subset_iff (ordinal_natural hp)).mp hdsub with heq | hlt
    · exact mem_vsucc.mpr (Or.inr heq)
    · exact mem_vsucc.mpr (Or.inl hlt)
  have hdω := omega_transitive (vsucc p) d (vsucc_mem_omega hp) hdvs
  have hsep : sep (vsucc p) (fun d => ordinalAdd n d = p) = sing d := by
    apply ext
    intro e
    constructor
    · intro hz
      obtain ⟨hbound, hz'⟩ := mem_sep.mp hz
      have heω := omega_transitive (vsucc p) e (vsucc_mem_omega hp) hbound
      exact mem_sing.mpr (hu e (ordinal_natural heω) hz')
    · intro hz
      obtain rfl := mem_sing.mp hz
      exact mem_sep.mpr ⟨hdvs, he⟩
  rw [finiteOrdinalDifference, hsep, sUnion_sing]
  exact ⟨hdω, he⟩

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Definition:** Normalize the difference of two finite ordinals as a tagged integer.
**Rationale:** The larger of the two inputs determines the sign and the remainder gives its magnitude.
**Formalization:** A negative remainder is a nonzero successor, whose union gives its predecessor. -/
noncomputable def integerOfOrdinalDifference (p n : V) : V := by
  classical
  exact if n ⊆ˢ p then sumLeft (finiteOrdinalDifference p n)
    else sumRight (sUnion (finiteOrdinalDifference n p))

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Statement:** Normalization with a nonnegative difference gives the first-tag remainder.
**Proof:** Evaluate the sign test by inclusion of the finite ordinals.
**Formalization:** The remainder is itself an internal ordinal. -/
theorem integerOfOrdinalDifference_nonnegative {p n : V} (h : n ⊆ˢ p) :
    integerOfOrdinalDifference p n = sumLeft (finiteOrdinalDifference p n) := by
  simp [integerOfOrdinalDifference, h]

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Statement:** Normalization with a negative difference gives the second-tag predecessor of the remainder.
**Proof:** Evaluate the sign test using the failed inclusion.
**Formalization:** The predecessor is the union of the internal nonzero finite remainder. -/
theorem integerOfOrdinalDifference_negative {p n : V} (h : ¬ n ⊆ˢ p) :
    integerOfOrdinalDifference p n = sumRight (sUnion (finiteOrdinalDifference n p)) := by
  simp [integerOfOrdinalDifference, h]

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Statement:** Every normalized finite-ordinal difference is an element of the existing integer carrier.
**Proof:** The remainder is finite, and in the negative case its predecessor is finite as well.
**Formalization:** The original two tags and integer carrier are retained. -/
theorem integerOfOrdinalDifference_mem {p n : V} (hp : p ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) :
    integerOfOrdinalDifference p n ∈ˢ (integerSet : V) := by
  classical
  by_cases h : n ⊆ˢ p
  · rw [integerOfOrdinalDifference_nonnegative h]
    exact mem_cardinalSumCarrier.mpr (Or.inl ⟨_, (finiteOrdinalDifference_spec hp hn h).1, rfl⟩)
  · have hlt : p ∈ˢ n := by
      rcases (ordinal_natural hn).trichotomy (ordinal_natural hp) with h' | he | h'
      · exact (h ((ordinal_natural hp).subset_of_mem h')).elim
      · exact (h (he.symm ▸ Subset.refl p)).elim
      · exact h'
    have ⟨hd, he⟩ := finiteOrdinalDifference_spec hn hp ((ordinal_natural hn).subset_of_mem hlt)
    have hne : finiteOrdinalDifference n p ≠ empty := by
      intro hb
      rw [hb, ordinalAdd_zero] at he
      exact not_mem_self n (he ▸ hlt)
    obtain ⟨k, hk, heq⟩ := natural_is_successor hd hne
    rw [integerOfOrdinalDifference_negative h, heq, (ordinal_natural hk).union_succ]
    exact mem_cardinalSumCarrier.mpr (Or.inr ⟨k, hk, rfl⟩)

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Definition:** Add two tagged integers by adding their positive and negative parts separately and normalizing.
**Rationale:** This adds the differences represented by the two pairs of parts.
**Formalization:** The sums are ordinal sums of finite ordinals. -/
noncomputable def integerOrdinalAdd (x y : V) : V :=
  integerOfOrdinalDifference (ordinalAdd (integerPositiveOrdinal x) (integerPositiveOrdinal y))
    (ordinalAdd (integerNegativeOrdinal x) (integerNegativeOrdinal y))

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Definition:** Multiply two tagged integers by normalizing the difference of the like-sign and opposite-sign products.
**Rationale:** This is the distributive expansion of the product of two differences.
**Formalization:** All four products are finite ordinal products. -/
noncomputable def integerOrdinalMul (x y : V) : V :=
  integerOfOrdinalDifference
    (ordinalAdd (ordinalMul (integerPositiveOrdinal x) (integerPositiveOrdinal y))
      (ordinalMul (integerNegativeOrdinal x) (integerNegativeOrdinal y)))
    (ordinalAdd (ordinalMul (integerPositiveOrdinal x) (integerNegativeOrdinal y))
      (ordinalMul (integerNegativeOrdinal x) (integerPositiveOrdinal y)))

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Definition:** Negate a tagged integer by exchanging its positive and negative magnitudes and normalizing.
**Rationale:** This reverses the associated difference.
**Formalization:** The same normalization handles the zero code. -/
noncomputable def integerOrdinalNeg (x : V) : V :=
  integerOfOrdinalDifference (integerNegativeOrdinal x) (integerPositiveOrdinal x)

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Definition:** Compare two tagged integers by moving their negative parts to the opposite sides.
**Rationale:** Comparison of the differences reduces to strict comparison of two finite sums.
**Formalization:** The strict comparison is membership between internal ordinals. -/
def IntegerOrdinalLT (x y : V) : Prop :=
  ordinalAdd (integerPositiveOrdinal x) (integerNegativeOrdinal y) ∈ˢ
    ordinalAdd (integerPositiveOrdinal y) (integerNegativeOrdinal x)

private theorem ordinalAdd_swap_middle {a b c d : V}
    (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V))
    (hc : c ∈ˢ (omega : V)) (hd : d ∈ˢ (omega : V)) :
    ordinalAdd (ordinalAdd a b) (ordinalAdd c d) = ordinalAdd (ordinalAdd a c) (ordinalAdd b d) := by
  have hao := ordinal_natural ha
  have hbo := ordinal_natural hb
  have hco := ordinal_natural hc
  have hdo := ordinal_natural hd
  rw [← ordinalAdd_assoc hao hbo (ordinal_add hco hdo), ordinalAdd_assoc hbo hco hdo,
    ordinalAdd_comm_finite hb hc, ← ordinalAdd_assoc hco hbo hdo, ordinalAdd_assoc hao hco (ordinal_add hbo hdo)]

private theorem crossed_sums_trans {a b c d e f : V}
    (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) (hc : c ∈ˢ (omega : V))
    (hd : d ∈ˢ (omega : V)) (he : e ∈ˢ (omega : V)) (hf : f ∈ˢ (omega : V))
    (hab : ordinalAdd a d ∈ˢ ordinalAdd c b) (hbc : ordinalAdd c f ∈ˢ ordinalAdd e d) :
    ordinalAdd a f ∈ˢ ordinalAdd e b := by
  have hleft := ordinalAdd_strictMono_left_finite (ordinalAdd_mem_omega ha hd)
    (ordinalAdd_mem_omega hc hb) (ordinalAdd_mem_omega hc hf) hab
  have hright := ordinalAdd_strictMono (ordinal_natural (ordinalAdd_mem_omega hc hb))
    (ordinal_natural (ordinalAdd_mem_omega he hd)) hbc
  have hrightOrd := ordinal_natural (ordinalAdd_mem_omega (ordinalAdd_mem_omega hc hb)
    (ordinalAdd_mem_omega he hd))
  have hsum := hrightOrd.transitive _ _ hright hleft
  have h1 : ordinalAdd (ordinalAdd a d) (ordinalAdd c f) = ordinalAdd (ordinalAdd a f) (ordinalAdd c d) := by
    rw [ordinalAdd_comm_finite hc hf, ordinalAdd_swap_middle ha hd hf hc, ordinalAdd_comm_finite hd hc]
  have h2 : ordinalAdd (ordinalAdd c b) (ordinalAdd e d) = ordinalAdd (ordinalAdd e b) (ordinalAdd c d) := by
    rw [ordinalAdd_comm_finite hc hb, ordinalAdd_swap_middle hb hc he hd, ordinalAdd_comm_finite hb he]
  rw [h1, h2] at hsum
  have hafo := ordinal_natural (ordinalAdd_mem_omega ha hf)
  have hebo := ordinal_natural (ordinalAdd_mem_omega he hb)
  have hcdo := ordinal_natural (ordinalAdd_mem_omega hc hd)
  rcases hafo.trichotomy hebo with h | h | h
  · exact h
  · rw [h] at hsum
    exact (not_mem_self _ hsum).elim
  · have hsub := ordinalAdd_mono_left hebo hafo hcdo (hafo.subset_of_mem h)
    exact (not_mem_self _ (hsub _ hsum)).elim

private theorem ordinalAdd_succ_ne_empty {m n : V} (hn : n ∈ˢ (omega : V)) :
    ordinalAdd m (vsucc n) ≠ empty := by
  rw [ordinalAdd_succ m (ordinal_natural hn)]
  exact vsucc_ne_empty _

private theorem crossed_sums_eq {x y : V} (hx : x ∈ˢ (integerSet : V)) (hy : y ∈ˢ (integerSet : V))
    (he : ordinalAdd (integerPositiveOrdinal x) (integerNegativeOrdinal y) =
      ordinalAdd (integerPositiveOrdinal y) (integerNegativeOrdinal x)) : x = y := by
  rcases mem_cardinalSumCarrier.mp hx with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · rcases mem_cardinalSumCarrier.mp hy with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
    · rw [(integerOrdinalParts_left m).1, (integerOrdinalParts_left n).1,
        (integerOrdinalParts_left m).2, (integerOrdinalParts_left n).2, ordinalAdd_zero, ordinalAdd_zero] at he
      exact congrArg sumLeft he
    · rw [(integerOrdinalParts_left m).1, (integerOrdinalParts_left m).2,
        (integerOrdinalParts_right n).1, (integerOrdinalParts_right n).2, ordinalAdd_zero] at he
      exact (ordinalAdd_succ_ne_empty hn he).elim
  · rcases mem_cardinalSumCarrier.mp hy with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
    · rw [(integerOrdinalParts_right m).1, (integerOrdinalParts_right m).2,
        (integerOrdinalParts_left n).1, (integerOrdinalParts_left n).2, ordinalAdd_zero] at he
      exact (ordinalAdd_succ_ne_empty hm he.symm).elim
    · rw [(integerOrdinalParts_right m).1, (integerOrdinalParts_right m).2,
        (integerOrdinalParts_right n).1, (integerOrdinalParts_right n).2,
        ordinalAdd_zero_left (ordinal_natural (vsucc_mem_omega hm)),
        ordinalAdd_zero_left (ordinal_natural (vsucc_mem_omega hn))] at he
      have h := congrArg sUnion he
      rw [(ordinal_natural hm).union_succ, (ordinal_natural hn).union_succ] at h
      exact congrArg sumRight h.symm

/-- **Source:** Jech, Chapter 4, the integer order used in the rational field, pp. 37–39.
**Statement:** Crossed sums give a strict linear order on the tagged integer carrier.
**Proof:** Transitivity adds the two comparisons and cancels the common finite tail.
Ordinal trichotomy supplies comparability, while equal sums identify the tagged inputs.
**Formalization:** The proof uses comparisons and arithmetic of finite ordinals. -/
theorem integerOrdinalLT_linearOrder : IsLinearOrderOn (IntegerOrdinalLT (V := V)) integerSet where
  irrefl _ := not_mem_self _
  trans hx hy hz hxy hyz := by
    obtain ⟨ha, hb⟩ := integerOrdinalParts_mem hx
    obtain ⟨hc, hd⟩ := integerOrdinalParts_mem hy
    obtain ⟨he, hf⟩ := integerOrdinalParts_mem hz
    exact crossed_sums_trans ha hb hc hd he hf hxy hyz
  trichotomy hx hy := by
    obtain ⟨ha, hb⟩ := integerOrdinalParts_mem hx
    obtain ⟨hc, hd⟩ := integerOrdinalParts_mem hy
    exact ((ordinal_natural (ordinalAdd_mem_omega ha hd)).trichotomy
      (ordinal_natural (ordinalAdd_mem_omega hc hb))).imp id (Or.imp (crossed_sums_eq hx hy) id)

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Statement:** The ordinal sum of integer codes is an integer code.
**Proof:** Add the finite magnitudes and apply closure of normalization.
**Formalization:** This proves closure on the existing integer carrier. -/
theorem integerOrdinalAdd_mem {x y : V} (hx : x ∈ˢ (integerSet : V)) (hy : y ∈ˢ (integerSet : V)) :
    integerOrdinalAdd x y ∈ˢ (integerSet : V) := by
  obtain ⟨hp, hn⟩ := integerOrdinalParts_mem hx
  obtain ⟨hq, hm⟩ := integerOrdinalParts_mem hy
  exact integerOfOrdinalDifference_mem (ordinalAdd_mem_omega hp hq) (ordinalAdd_mem_omega hn hm)

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Statement:** The ordinal product of integer codes is an integer code.
**Proof:** The four finite products and their sums are finite, so normalization gives an integer.
**Formalization:** All intermediates belong to the internal omega. -/
theorem integerOrdinalMul_mem {x y : V} (hx : x ∈ˢ (integerSet : V)) (hy : y ∈ˢ (integerSet : V)) :
    integerOrdinalMul x y ∈ˢ (integerSet : V) := by
  obtain ⟨hp, hn⟩ := integerOrdinalParts_mem hx
  obtain ⟨hq, hm⟩ := integerOrdinalParts_mem hy
  exact integerOfOrdinalDifference_mem
    (ordinalAdd_mem_omega (ordinalMul_mem_omega hp hq) (ordinalMul_mem_omega hn hm))
    (ordinalAdd_mem_omega (ordinalMul_mem_omega hp hm) (ordinalMul_mem_omega hn hq))

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Statement:** The ordinal negation of an integer code is an integer code.
**Proof:** Exchange the two finite magnitudes and apply closure of normalization.
**Formalization:** The same integer carrier is used for input and output. -/
theorem integerOrdinalNeg_mem {x : V} (hx : x ∈ˢ (integerSet : V)) :
    integerOrdinalNeg x ∈ˢ (integerSet : V) :=
  integerOfOrdinalDifference_mem (integerOrdinalParts_mem hx).2 (integerOrdinalParts_mem hx).1

private noncomputable def integerOrdinalBinaryGraph (f : V → V → V) : V :=
  boundedGraph (prod integerSet integerSet) integerSet (fun p => f (pairFirst p) (pairSecond p))

private theorem integerOrdinalBinaryGraph_isFunction {f : V → V → V}
    (hf : ∀ {x y}, x ∈ˢ (integerSet : V) → y ∈ˢ (integerSet : V) → f x y ∈ˢ (integerSet : V)) :
    IsFunctionFrom (integerOrdinalBinaryGraph f) (prod integerSet integerSet) integerSet := by
  apply boundedGraph_isFunctionFrom
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
  rw [pairFirst_kpair, pairSecond_kpair]
  exact hf hx hy

private theorem integerOrdinalBinaryGraph_value {f : V → V → V} {x y : V}
    (hx : x ∈ˢ (integerSet : V)) (hy : y ∈ˢ (integerSet : V)) (hf : f x y ∈ˢ (integerSet : V)) :
    value (integerOrdinalBinaryGraph f) (kpair x y) = f x y := by
  have hf' : f (pairFirst (kpair x y)) (pairSecond (kpair x y)) ∈ˢ (integerSet : V) := by
    simpa only [pairFirst_kpair, pairSecond_kpair] using hf
  exact (value_boundedGraph (kpair_mem_prod.mpr ⟨hx, hy⟩) hf').trans
    (by rw [pairFirst_kpair, pairSecond_kpair])

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Definition:** The integer addition graph on the square of the integer carrier.
**Rationale:** Each pair has the normalized ordinal sum as its value.
**Formalization:** Separation takes place over the product of the input and output bounds. -/
noncomputable def integerOrdinalAddGraph : V := integerOrdinalBinaryGraph integerOrdinalAdd

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Statement:** The addition graph is total on the integer square with integer values.
**Proof:** Apply closure of tagged addition.
**Formalization:** The domain is the internal Cartesian square. -/
theorem integerOrdinalAddGraph_isFunction :
    IsFunctionFrom (integerOrdinalAddGraph : V) (prod integerSet integerSet) integerSet :=
  integerOrdinalBinaryGraph_isFunction integerOrdinalAdd_mem

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Statement:** The value of the addition graph on an integer pair is its normalized ordinal sum.
**Proof:** Read the input coordinates in the bounded graph.
**Formalization:** This is equality of the actual output sets. -/
theorem integerOrdinalAddGraph_value {x y : V} (hx : x ∈ˢ (integerSet : V)) (hy : y ∈ˢ (integerSet : V)) :
    value integerOrdinalAddGraph (kpair x y) = integerOrdinalAdd x y :=
  integerOrdinalBinaryGraph_value hx hy (integerOrdinalAdd_mem hx hy)

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Definition:** The integer multiplication graph on the square of the integer carrier.
**Rationale:** Each pair has the normalized ordinal product as its value.
**Formalization:** Separation takes place over the product of the input and output bounds. -/
noncomputable def integerOrdinalMulGraph : V := integerOrdinalBinaryGraph integerOrdinalMul

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Statement:** The multiplication graph is total on the integer square with integer values.
**Proof:** Apply closure of tagged multiplication.
**Formalization:** The domain is the internal Cartesian square. -/
theorem integerOrdinalMulGraph_isFunction :
    IsFunctionFrom (integerOrdinalMulGraph : V) (prod integerSet integerSet) integerSet :=
  integerOrdinalBinaryGraph_isFunction integerOrdinalMul_mem

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Statement:** The value of the multiplication graph on an integer pair is its normalized ordinal product.
**Proof:** Read the input coordinates in the bounded graph.
**Formalization:** This is equality of the actual output sets. -/
theorem integerOrdinalMulGraph_value {x y : V} (hx : x ∈ˢ (integerSet : V)) (hy : y ∈ˢ (integerSet : V)) :
    value integerOrdinalMulGraph (kpair x y) = integerOrdinalMul x y :=
  integerOrdinalBinaryGraph_value hx hy (integerOrdinalMul_mem hx hy)

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Definition:** The negation graph on the integer carrier.
**Rationale:** Each input has the result of reversing and normalizing its difference as its value.
**Formalization:** The graph is separated from the integer square. -/
noncomputable def integerOrdinalNegGraph : V := boundedGraph integerSet integerSet integerOrdinalNeg

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Statement:** The negation graph is a total function from integers to integers.
**Proof:** Apply closure of tagged negation.
**Formalization:** Domain and codomain use the actual integer carrier. -/
theorem integerOrdinalNegGraph_isFunction : IsFunctionFrom (integerOrdinalNegGraph : V) integerSet integerSet :=
  boundedGraph_isFunctionFrom (fun _ => integerOrdinalNeg_mem)

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Statement:** The negation graph evaluates to the tagged negative at each integer.
**Proof:** Evaluate the graph at the given internal point.
**Formalization:** The output remains in the original integer carrier. -/
theorem integerOrdinalNegGraph_value {x : V} (hx : x ∈ˢ (integerSet : V)) :
    value integerOrdinalNegGraph x = integerOrdinalNeg x := value_boundedGraph hx (integerOrdinalNeg_mem hx)

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Definition:** The strict integer order relation, defined by the two ordinal sums.
**Rationale:** Pair membership compares the normalized differences.
**Formalization:** The relation is separated from the square of the integer carrier. -/
noncomputable def integerOrdinalOrderGraph : V := relationGraph IntegerOrdinalLT integerSet

/-- **Source:** Jech, Chapter 4, integers underlying the rational field, pp. 37–39.
**Statement:** A pair belongs to the integer order relation exactly when its members are integers in strict order.
**Proof:** Expand membership in the bounded relation graph.
**Formalization:** The order graph and both carrier restrictions are internal sets. -/
theorem kpair_mem_integerOrdinalOrderGraph {x y : V} :
    kpair x y ∈ˢ (integerOrdinalOrderGraph : V) ↔
      x ∈ˢ (integerSet : V) ∧ y ∈ˢ (integerSet : V) ∧ IntegerOrdinalLT x y := relationHolds_graph

end Jech.Chapter04
