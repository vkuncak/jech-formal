import Jech.Chapter04.ContinuedFractionIntervals
import Jech.Chapter04.ContinuedFractionOrdinalAction
import Jech.Chapter04.DyadicOrdinalRadiiBridge
import Jech.Chapter04.RealOrdinalMultiplicationBridge
import Jech.Chapter04.BaireMetric
import Jech.Chapter04.TernaryGeometry
import Jech.Chapter04.ContinuumCardinals

/-!
# Infinite continued fractions as actual real limits

## Nested intervals determine the value

For each Baire point $f$, read its natural entry $f(i)$ as the
positive continued-fraction digit $f(i)+1$. Every finite prefix
determines the rational endpoint interval proved in the preceding
section. We now embed those endpoints into the constructed real
line and collect them in an actual omega-domain graph.

The intervals are nonempty, closed, and nested. Their left endpoints
have a supremum: concretely, the union of those lower rational cuts.
This specified real belongs to every interval. The quantitative
width bound shows that no other real can belong to all of them.
Thus the infinite expression has a uniquely determined value.

The finite fractions obtained by setting the remaining tail to zero
converge to that same value. Each such convergent is one endpoint of
its prefix interval, so its distance from the limit is bounded by
the interval width. This identifies the nested-interval construction
with the ordinary limit of finite continued fractions.

<details class="proof" markdown="1">
<summary>Existence, uniqueness, and convergence</summary>

Use Replacement to form the internal graph of endpoint pairs and
apply the proved nested closed interval theorem. The union of the
left endpoint cuts gives a canonical common point, with no choice
of an arbitrary point in an intersection.

Two points of one closed real interval are at distance at most its
length. If two common points differed, their positive distance would
contain a positive rational. A sufficiently long prefix interval has
length below that rational, contradicting the distance bound. The
same estimate, with an arbitrary positive target radius, proves
convergence of the actual omega sequence of finite convergents.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, positive digits in the continued-fraction correspondence, p.42.
**Definition:** Decode the natural values of an internal sequence into
the numerical input for the continuant recursion.
**Rationale:** The arithmetic recursion itself adds one to each decoded entry.
**Formalization:** This auxiliary assignment reads the actual graph at actual natural numerals. -/
noncomputable def continuedFractionDigits (f : V) (n : Nat) : Nat :=
  naturalValue (value f (vnat n))

/-- **Source:** Jech, Chapter 4, continued-fraction digits at numeral indices, p.42.
**Statement:** The ordinal digit at a numeral index is the numeral of its numerical digit.
**Proof:** Both decoders read the given graph coordinate or use zero when the coordinate is outside omega.
**Formalization:** Gives a comparison for numerical consumers. -/
theorem continuedFractionOrdinalDigit_vnat (f : V) (i : Nat) :
    continuedFractionOrdinalDigit f (vnat i) = vnat (continuedFractionDigits f i) := by
  classical
  by_cases h : value f (vnat i) ∈ˢ (omega : V)
  · rw [continuedFractionOrdinalDigit, ite_eq_left h, continuedFractionDigits, vnat_naturalValue h]
  · rw [continuedFractionOrdinalDigit, ite_eq_right h, continuedFractionDigits, naturalValue,
      dite_eq_right (fun ⟨j, hj⟩ => h (hj.symm ▸ vnat_mem_omega j))]
    rfl

/-- **Source:** Jech, Chapter 4, continuant matrix comparison, p.42.
**Statement:** On a numeral length the ordinal matrix encodes the four original continuant entries.
**Proof:** Both start with the identity. Internal finite sums and products give the same successor update at every numeral digit.
**Formalization:** The comparison identifies the actual nested ordered-pair code. -/
theorem continuedFractionOrdinalMatrix_vnat (f : V) (n : Nat) :
    let M := continuedFractionMatrix (continuedFractionDigits f) n
    continuedFractionOrdinalMatrix (continuedFractionOrdinalDigit f) (vnat n) =
      continuedFractionOrdinalMatrixCode (vnat M.p) (vnat M.q) (vnat M.r) (vnat M.s) := by
  induction n with
  | zero => exact continuedFractionOrdinalMatrix_zero _
  | succ n ih =>
    dsimp only
    change continuedFractionOrdinalMatrix (continuedFractionOrdinalDigit f) (vsucc (vnat n)) = _
    rw [continuedFractionOrdinalMatrix_succ _ (vnat_mem_omega n), ih, continuedFractionOrdinalDigit_vnat,
      continuedFractionOrdinalStep_code]
    simp only [ordinalAdd_vnat, ordinalMul_vnat, continuedFractionMatrix, continuedFractionStep]

private theorem cfOrdinalNormalize_vnat (p q : Nat) (hq : q ≠ 0) :
    rationalOrdinalNormalize (sumLeft (vnat p : V)) (vnat q) = rationalCode ((p : Rat) / q) := by
  change rationalOrdinalNormalize (integerCode (Int.ofNat p) : V) (vnat q) = _
  rw [rationalOrdinalNormalize_code _ _ hq]
  apply congrArg (rationalCode (V := V))
  have h : Rat.divInt (Int.ofNat p) (Int.ofNat q) = Rat.normalize (Int.ofNat p) q hq := by
    unfold Rat.divInt mkRat
    rw [dite_eq_right hq]
    rfl
  rw [← h, Rat.divInt_eq_div]
  change ((p : Int) : Rat) / ((q : Int) : Rat) = _
  rw [Rat.intCast_natCast, Rat.intCast_natCast]

private theorem cfOrdinalTails_vnat (f : V) (n : Nat) :
    let M := continuedFractionMatrix (continuedFractionDigits f) n
    let N := continuedFractionOrdinalMatrix (continuedFractionOrdinalDigit f) (vnat n)
    continuedFractionOrdinalTailZero N = (rationalCode (continuedFractionAction M 0) : V) ∧
      continuedFractionOrdinalTailOne N = rationalCode (continuedFractionAction M 1) := by
  let M := continuedFractionMatrix (continuedFractionDigits f) n
  let N := continuedFractionOrdinalMatrix (continuedFractionOrdinalDigit f) (vnat n)
  change continuedFractionOrdinalTailZero N = rationalCode (continuedFractionAction M 0) ∧
    continuedFractionOrdinalTailOne N = rationalCode (continuedFractionAction M 1)
  have hs : 0 < M.s := continuedFractionMatrix_den_pos (continuedFractionDigits f) n
  have hd : M.r + M.s ≠ 0 := by omega
  have he : N = continuedFractionOrdinalMatrixCode (vnat M.p) (vnat M.q) (vnat M.r) (vnat M.s) :=
    continuedFractionOrdinalMatrix_vnat f n
  have ht := continuedFractionOrdinalTails_code (vnat M.p : V) (vnat M.q) (vnat M.r) (vnat M.s)
  rw [he, ht.1, ht.2, ordinalAdd_vnat, ordinalAdd_vnat,
    cfOrdinalNormalize_vnat _ _ (Nat.ne_of_gt hs), cfOrdinalNormalize_vnat _ _ hd,
    (continuedFractionAction_endpoints M).1, (continuedFractionAction_endpoints M).2]
  simp only [Rat.natCast_add, and_self]

private theorem cfOrdinalPrincipal_mem {p : V} (hp : p ∈ˢ (rationalOrdinalSet : V)) :
    principalCut RationalOrdinalLT rationalOrdinalSet p ∈ˢ (realSet : V) := by
  rw [ordinalRationalPrincipalCut_eq hp]
  exact rationalReal_mem ((rationalOrdinalSet_eq_rationalSet (V := V)) ▸ hp)

private theorem cfOrdinalPrincipal_code (p : Rat) :
    principalCut RationalOrdinalLT rationalOrdinalSet (rationalCode p : V) = realOfRat p :=
  ordinalRationalPrincipalCut_eq ((rationalOrdinalSet_eq_rationalSet (V := V)).symm ▸ rationalCode_mem p)

private theorem cfOrdinalEndpoints_vnat (f : V) (n : Nat) :
    let M := continuedFractionMatrix (continuedFractionDigits f) n
    continuedFractionOrdinalEndpoints (continuedFractionOrdinalMatrix (continuedFractionOrdinalDigit f) (vnat n)) =
      kpair (realOfRat (continuedFractionLeft M)) (realOfRat (continuedFractionRight M)) := by
  classical
  let M := continuedFractionMatrix (continuedFractionDigits f) n
  let p := continuedFractionAction M 0
  let q := continuedFractionAction M 1
  have h := cfOrdinalTails_vnat f n
  unfold continuedFractionOrdinalEndpoints
  dsimp only
  rw [h.1, h.2, cfOrdinalPrincipal_code, cfOrdinalPrincipal_code]
  rw [propext ((rationalOrdinalLT_iff (rationalCode_mem q) (rationalCode_mem p)).trans
    (rationalCode_lt_iff q p))]
  change (@ite V (q < p) (Classical.propDecidable (q < p))
    (kpair (realOfRat q) (realOfRat p)) (kpair (realOfRat p) (realOfRat q))) =
    kpair (realOfRat (min p q)) (realOfRat (max p q))
  rw [Rat.min_def, Rat.max_def]
  by_cases h : q < p
  · simp only [ite_eq_left h, ite_eq_right (fun hpq => (Rat.not_lt.mpr hpq) h)]
  · simp only [ite_eq_right h, ite_eq_left (Rat.not_lt.mp h)]

/-- **Source:** Jech, Chapter 4, continued-fraction prefix intervals, p.42.
**Definition:** Embed the two ordered rational endpoints of a finite
prefix as a closed interval in the internal real line.
**Rationale:** The closed intervals support the canonical completeness construction.
**Formalization:** The interval is an actual Separation subset of the real carrier. -/
noncomputable def continuedFractionInterval (f : V) (n : Nat) : V :=
  closedOrderInterval RealLT realSet
    (realOfRat (continuedFractionLeft (continuedFractionMatrix (continuedFractionDigits f) n)))
    (realOfRat (continuedFractionRight (continuedFractionMatrix (continuedFractionDigits f) n)))

/-- **Source:** Jech, Chapter 4, internal sequence of continued-fraction approximations, p.42.
**Definition:** Assign the two ordered principal cuts from the ordinal prefix matrix to each internal natural length.
**Rationale:** This collects all finite intervals in one function graph.
**Formalization:** The index, matrix, and rational endpoint codes are computed on internal sets. -/
noncomputable def continuedFractionEndpoints (f : V) : V :=
  graph omega (fun n => continuedFractionOrdinalEndpoints (continuedFractionOrdinalMatrix (continuedFractionOrdinalDigit f) n))

/-- **Source:** Jech, Chapter 4, endpoint sequence for the continued-fraction limit, p.42.
**Statement:** The endpoint graph is a function from omega into the real square.
**Proof:** Both ordinal rational endpoints give principal cuts in the real carrier, in either orientation.
**Formalization:** Proves the exact domain and codomain before using nested completeness. -/
theorem continuedFractionEndpoints_function (f : V) :
    IsFunctionFrom (continuedFractionEndpoints f) omega (prod (realSet : V) realSet) := by
  classical
  apply graph_isFunctionFrom
  intro n hn
  have h := continuedFractionOrdinalTails_mem (fun i _ => continuedFractionOrdinalDigit_mem f i) hn
  unfold continuedFractionOrdinalEndpoints
  dsimp only
  split
  · exact kpair_mem_prod.mpr ⟨cfOrdinalPrincipal_mem h.2, cfOrdinalPrincipal_mem h.1⟩
  · exact kpair_mem_prod.mpr ⟨cfOrdinalPrincipal_mem h.1, cfOrdinalPrincipal_mem h.2⟩

/-- **Source:** Jech, Chapter 4, endpoint evaluation for continued fractions, p.42.
**Statement:** At a numeral length, the endpoint graph gives the two ordered real endpoints of the numerical continuant matrix.
**Proof:** Evaluate the graph and apply the exact comparisons for the ordinal matrix and its ordered rational cuts.
**Formalization:** Equality identifies the complete pair of internal real cuts. -/
theorem continuedFractionEndpoints_value (f : V) (n : Nat) :
    value (continuedFractionEndpoints f) (vnat n) =
      kpair (realOfRat (continuedFractionLeft
        (continuedFractionMatrix (continuedFractionDigits f) n)))
        (realOfRat (continuedFractionRight
          (continuedFractionMatrix (continuedFractionDigits f) n))) := by
  rw [continuedFractionEndpoints, value_graph_on _ _ (vnat_mem_omega n)]
  exact cfOrdinalEndpoints_vnat f n

/-- **Source:** Jech, Chapter 4, finite continued-fraction intervals, p.42.
**Definition:** The interval at an internal length is the closed interval between the two cuts read from its endpoint graph.
**Rationale:** These are the finite approximations used for the infinite continued fraction.
**Formalization:** The length and both endpoints are actual internal sets. -/
noncomputable def continuedFractionOrdinalInterval (f n : V) : V :=
  closedOrderInterval RealLT realSet
    (pairFirst (value (continuedFractionEndpoints f) n))
    (pairSecond (value (continuedFractionEndpoints f) n))

/-- **Source:** Jech, Chapter 4, continued-fraction prefix intervals, p.42.
**Statement:** If two graphs agree below an internal length, their prefix intervals at that length agree.
**Proof:** Reading each identical input value gives identical matrix updates and endpoints.
**Formalization:** The prefix domain and the interval are both internal sets. -/
theorem continuedFractionOrdinalInterval_congr {f g n : V} (hn : n ∈ˢ (omega : V))
    (h : ∀ i, i ∈ˢ n → value f i = value g i) :
    continuedFractionOrdinalInterval f n = continuedFractionOrdinalInterval g n := by
  have hm := continuedFractionOrdinalMatrix_congr hn (a := continuedFractionOrdinalDigit f)
    (b := continuedFractionOrdinalDigit g) (by
      intro i hi
      unfold continuedFractionOrdinalDigit
      rw [h i hi])
  unfold continuedFractionOrdinalInterval continuedFractionEndpoints
  simp only [value_graph_on _ _ hn, hm]

/-- **Source:** Jech, Chapter 4, numerical comparison of finite continued-fraction intervals, p.42.
**Statement:** At a numeral length, the internal interval coincides with the earlier numerical interval.
**Proof:** The two endpoint graphs evaluate to the same pair of cuts.
**Formalization:** The equality compares the entire closed sets of real points. -/
theorem continuedFractionOrdinalInterval_vnat (f : V) (n : Nat) :
    continuedFractionOrdinalInterval f (vnat n) = continuedFractionInterval f n := by
  rw [continuedFractionOrdinalInterval, continuedFractionEndpoints_value, pairFirst_kpair,
    pairSecond_kpair, continuedFractionInterval]

private theorem cfOrdinalPrincipal_sub {p q : V} (hp : p ∈ˢ (rationalOrdinalSet : V))
    (hq : q ∈ˢ (rationalOrdinalSet : V)) :
    realSub (rationalOrdinalReal p) (rationalOrdinalReal q) =
      rationalOrdinalReal (rationalOrdinalAdd p (rationalOrdinalNeg q)) := by
  have hQ := rationalOrdinalSet_eq_rationalSet (V := V)
  have hp' : p ∈ˢ (rationalSet : V) := hQ ▸ hp
  have hq' : q ∈ˢ (rationalSet : V) := hQ ▸ hq
  have hneg := rationalOrdinalNeg_mem hq
  have hneg' : rationalOrdinalNeg q ∈ˢ (rationalSet : V) := hQ ▸ hneg
  have hNeg : realNeg (rationalOrdinalReal q) = rationalOrdinalReal (rationalOrdinalNeg q) := by
    unfold rationalOrdinalReal
    rw [ordinalRationalPrincipalCut_eq hq, (rationalReal_add_neg hq' hq').2,
      ← rationalOrdinalNeg_eq hq', ordinalRationalPrincipalCut_eq hneg]
  rw [realSub, hNeg]
  unfold rationalOrdinalReal
  rw [ordinalRationalPrincipalCut_eq hp, ordinalRationalPrincipalCut_eq hneg,
    (rationalReal_add_neg hp' hneg').1, ← rationalOrdinalAdd_eq hp' hneg',
    ordinalRationalPrincipalCut_eq (rationalOrdinalAdd_mem hp hneg)]

/-- **Source:** Jech, Chapter 4, widths of finite continued-fraction intervals, p.42.
**Statement:** Subtracting the lower real endpoint from the upper one gives the principal cut of the ordinal rational width.
**Proof:** The endpoint orientation agrees in the two constructions and taking principal cuts preserves subtraction.
**Formalization:** The interval is read at its actual internal ordinal index. -/
theorem continuedFractionOrdinalWidth_cut (f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    realSub (pairSecond (value (continuedFractionEndpoints f) n))
      (pairFirst (value (continuedFractionEndpoints f) n)) =
        rationalOrdinalReal (continuedFractionOrdinalWidth
          (continuedFractionOrdinalMatrix (continuedFractionOrdinalDigit f) n)) := by
  classical
  let M := continuedFractionOrdinalMatrix (continuedFractionOrdinalDigit f) n
  let p := continuedFractionOrdinalTailZero M
  let q := continuedFractionOrdinalTailOne M
  have h := continuedFractionOrdinalTails_mem (fun i _ => continuedFractionOrdinalDigit_mem f i) hn
  rw [continuedFractionEndpoints, value_graph_on _ _ hn]
  change realSub (pairSecond (continuedFractionOrdinalEndpoints M))
    (pairFirst (continuedFractionOrdinalEndpoints M)) = rationalOrdinalReal (continuedFractionOrdinalWidth M)
  have hpq : continuedFractionOrdinalEndpoints M =
      (if RationalOrdinalLT q p then kpair (rationalOrdinalReal q) (rationalOrdinalReal p)
        else kpair (rationalOrdinalReal p) (rationalOrdinalReal q)) := rfl
  have hw : continuedFractionOrdinalWidth M =
      (if RationalOrdinalLT q p then rationalOrdinalAdd p (rationalOrdinalNeg q)
        else rationalOrdinalAdd q (rationalOrdinalNeg p)) := rfl
  by_cases hq : RationalOrdinalLT q p
  · simp only [hpq, hw, ite_eq_left hq, pairFirst_kpair, pairSecond_kpair]
    exact cfOrdinalPrincipal_sub h.1 h.2
  · simp only [hpq, hw, ite_eq_right hq, pairFirst_kpair, pairSecond_kpair]
    exact cfOrdinalPrincipal_sub h.2 h.1

/-- **Source:** Jech, Chapter 4, vanishing widths of continued-fraction intervals, p.42.
**Statement:** Beyond a common internal natural cutoff, the real width of every prefix interval is below any prescribed positive real radius.
**Proof:** Find a positive ordinal rational inside the radius, then apply the uniform ordinal rational width bound.
**Formalization:** The same internal cutoff applies to all inputs and all larger internal lengths. -/
theorem continuedFractionOrdinalWidth_small_real {e : V} (he : e ∈ˢ (realSet : V))
    (he0 : RealLT realZero e) :
    ∃ N, N ∈ˢ (omega : V) ∧ ∀ f n, n ∈ˢ (omega : V) → N ⊆ˢ n →
      RealLT (realSub (pairSecond (value (continuedFractionEndpoints f) n))
        (pairFirst (value (continuedFractionEndpoints f) n))) e := by
  have he' : e ∈ˢ (realOrdinalSet : V) := (realOrdinalSet_eq_realSet (V := V)).symm ▸ he
  have he0' : CutLT realOrdinalZero e := by
    rwa [realOrdinalZero_eq]
  obtain ⟨q, hq, hq0, hqe⟩ := realOrdinal_positive_member he' he0'
  have hqcut : RealLT (rationalOrdinalReal q) e := by
    have hc := mem_dedekindCuts.mp he'
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨hp, hpq⟩ := mem_principalCut.mp hp
      exact hc.downward p hp q hqe hpq
    · intro heq
      exact rationalOrdinalLT_linearOrder.irrefl hq (mem_principalCut.mp (heq.symm ▸ hqe)).2
  obtain ⟨N, hN, hsmall⟩ := continuedFractionOrdinalWidth_small hq hq0
  refine ⟨N, hN, fun f n hn hNn => ?_⟩
  have ha (i : V) (_ : i ∈ˢ (omega : V)) := continuedFractionOrdinalDigit_mem f i
  rw [continuedFractionOrdinalWidth_cut f hn]
  have hw : RealLT (rationalOrdinalReal (continuedFractionOrdinalWidth
      (continuedFractionOrdinalMatrix (continuedFractionOrdinalDigit f) n))) (rationalOrdinalReal q) :=
    (principalCut_order_iff rationalOrdinalLT_linearOrder
      (continuedFractionOrdinalWidth_mem ha hn) hq).mp (hsmall _ ha n hn hNn)
  exact hw.trans hqcut

private theorem cf_real_of_rat_le {p q : Rat} (h : p ≤ q) :
    OrderLE RealLT (realOfRat p : V) (realOfRat q) := by
  rcases Rat.le_iff_lt_or_eq.mp h with h | rfl
  · exact Or.inl ((realOfRat_lt_iff _ _).mpr h)
  · exact Or.inr rfl

/-- **Source:** Jech, Chapter 4, nesting of actual continued-fraction intervals, p.42.
**Statement:** Every successor prefix interval is contained in its predecessor.
**Proof:** Transfer the rational endpoint nesting and apply interval monotonicity.
**Formalization:** This is inclusion of actual closed subsets of the real carrier. -/
theorem continuedFractionInterval_nested (f : V) (n : Nat) :
    continuedFractionInterval f (n + 1) ⊆ˢ continuedFractionInterval f n := by
  have h := continuedFractionMatrix_nested (continuedFractionDigits f) n
  exact closedOrderInterval_mono real_dense.toIsStrictOrderOn
    (realOfRat_mem _) (realOfRat_mem _) (realOfRat_mem _) (realOfRat_mem _)
    (cf_real_of_rat_le h.1) (cf_real_of_rat_le h.2)

/-- **Source:** Jech, Chapter 4, value of an infinite continued fraction, p.42.
**Definition:** The continued-fraction value is the union of the left
endpoint cuts in the internal endpoint sequence.
**Rationale:** It is the canonical supremum of the increasing left endpoints.
**Formalization:** Union and Replacement specify an actual set, rather
than choosing an unspecified point from an interval intersection. -/
noncomputable def continuedFractionReal (f : V) : V :=
  sUnion (image (fun n => pairFirst (value (continuedFractionEndpoints f) n)) omega)

private theorem cfOrderLE_of_subset {a b : V} (h : a ⊆ˢ b) : OrderLE CutLT a b := by
  classical
  by_cases he : a = b
  · exact Or.inr he
  · exact Or.inl ⟨h, he⟩

/-- **Source:** Jech, Chapter 4, existence of the continued-fraction limit, p.42.
**Statement:** The canonical cut is real and belongs to all its internal finite prefix intervals.
**Proof:** Apply the canonical nested-cut supremum theorem to the ordinal endpoint graph and the native nesting comparison.
**Formalization:** Every length quantified in the construction belongs to the actual ordinal omega. -/
theorem continuedFractionReal_spec_ordinal (f : V) :
    continuedFractionReal f ∈ˢ (realSet : V) ∧
      ∀ n, n ∈ˢ (omega : V) → continuedFractionReal f ∈ˢ continuedFractionOrdinalInterval f n := by
  have ha (i : V) (_ : i ∈ˢ (omega : V)) := continuedFractionOrdinalDigit_mem f i
  have hF := continuedFractionEndpoints_function f
  have hQ : IsFunctionFrom (continuedFractionEndpoints f) omega (prod (realOrdinalSet : V) realOrdinalSet) := by
    rwa [realOrdinalSet_eq_realSet]
  have hord : ∀ n, n ∈ˢ (omega : V) →
      OrderLE CutLT (pairFirst (value (continuedFractionEndpoints f) n))
        (pairSecond (value (continuedFractionEndpoints f) n)) := by
    intro n hn
    rw [continuedFractionEndpoints, value_graph_on _ _ hn]
    exact Or.inl (continuedFractionOrdinalEndpoints_lt ha hn)
  have hstep : ∀ n, n ∈ˢ (omega : V) →
      closedOrderInterval CutLT realOrdinalSet
        (pairFirst (value (continuedFractionEndpoints f) (vsucc n)))
        (pairSecond (value (continuedFractionEndpoints f) (vsucc n))) ⊆ˢ
      closedOrderInterval CutLT realOrdinalSet
        (pairFirst (value (continuedFractionEndpoints f) n))
        (pairSecond (value (continuedFractionEndpoints f) n)) := by
    intro n hn
    have hn' := vsucc_mem_omega hn
    have hpair (m : V) (hm : m ∈ˢ (omega : V)) :
        pairFirst (value (continuedFractionEndpoints f) m) ∈ˢ (realOrdinalSet : V) ∧
        pairSecond (value (continuedFractionEndpoints f) m) ∈ˢ (realOrdinalSet : V) := by
      obtain ⟨a, ha, b, hb, he⟩ := mem_prod.mp (function_value_mem hQ hm)
      rw [he, pairFirst_kpair, pairSecond_kpair]
      exact ⟨ha, hb⟩
    have h := continuedFractionOrdinalEndpoints_nested ha hn
    have hL := hpair n hn
    have hR := hpair (vsucc n) hn'
    apply closedOrderInterval_mono (dedekindCuts_linearOrder rationalOrdinalLT_linearOrder).toIsStrictOrderOn
      hL.1 hL.2 hR.1 hR.2
    · rw [continuedFractionEndpoints, value_graph_on _ _ hn, value_graph_on _ _ hn']
      exact cfOrderLE_of_subset h.1
    · rw [continuedFractionEndpoints, value_graph_on _ _ hn, value_graph_on _ _ hn']
      exact cfOrderLE_of_subset h.2
  have h := dedekindCuts_nested_interval_supremum rationalOrdinalLT_linearOrder hQ hord hstep
  have hreal := h.1.1.1
  change continuedFractionReal f ∈ˢ (realOrdinalSet : V) at hreal
  refine ⟨(realOrdinalSet_eq_realSet (V := V)) ▸ hreal, ?_⟩
  intro n hn
  have hn' := h.2 n hn
  change continuedFractionReal f ∈ˢ closedOrderInterval RealLT realOrdinalSet _ _ at hn'
  rwa [realOrdinalSet_eq_realSet] at hn'

/-- **Source:** Jech, Chapter 4, existence of the continued-fraction limit, p.42.
**Statement:** The specified continued-fraction value is real and belongs to every numeral prefix interval.
**Proof:** Compare the numeral interval with its internal counterpart.
**Formalization:** Preserves the numeral indexing interface. -/
theorem continuedFractionReal_spec (f : V) :
    continuedFractionReal f ∈ˢ (realSet : V) ∧
      ∀ n : Nat, continuedFractionReal f ∈ˢ continuedFractionInterval f n := by
  have h := continuedFractionReal_spec_ordinal f
  refine ⟨h.1, fun n => ?_⟩
  rw [← continuedFractionOrdinalInterval_vnat]
  exact h.2 (vnat n) (vnat_mem_omega n)

/-- **Source:** Jech, Chapter 4, finite approximations to a continued fraction, p.42.
**Statement:** The constructed continued-fraction value lies in its interval at every internal natural length.
**Proof:** Specialize the nested-cut limit theorem to the given index.
**Formalization:** The length in the conclusion is the actual internal index. -/
theorem continuedFractionReal_mem_ordinalInterval (f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    continuedFractionReal f ∈ˢ continuedFractionOrdinalInterval f n :=
  (continuedFractionReal_spec_ordinal f).2 n hn

/-- **Source:** Jech, Chapter 4, distance bound for continued-fraction approximations, p.42.
**Statement:** Two points in one prefix interval are at distance at
most its rational endpoint width.
**Proof:** Apply the general closed-interval diameter bound and rational arithmetic preservation.
**Formalization:** The bound uses the same actual real distance as the completeness interface. -/
theorem continuedFractionInterval_distance_bound (f : V) (n : Nat) {x y : V}
    (hx : x ∈ˢ continuedFractionInterval f n)
    (hy : y ∈ˢ continuedFractionInterval f n) :
    realDistance x y ⊆ˢ realOfRat
      (continuedFractionRight (continuedFractionMatrix (continuedFractionDigits f) n) -
        continuedFractionLeft (continuedFractionMatrix (continuedFractionDigits f) n)) := by
  have h := closedRealInterval_distance_bound hx hy
  rw [realSub, realNeg_realOfRat, realAdd_realOfRat] at h
  simpa only [Rat.sub_eq_add_neg] using h

/-- **Source:** Jech, Chapter 4, uniqueness of an infinite continued-fraction value, p.42.
**Statement:** A real in all internal finite prefix intervals equals the constructed value.
**Proof:** A positive distance to that value would exceed the width of a sufficiently long common interval.
**Formalization:** The common length is a member of omega, found by the uniform ordinal width bound. -/
theorem continuedFractionReal_unique_ordinal {f x : V} (hx : x ∈ˢ (realSet : V))
    (hall : ∀ n, n ∈ˢ (omega : V) → x ∈ˢ continuedFractionOrdinalInterval f n) :
    x = continuedFractionReal f := by
  classical
  apply Classical.byContradiction
  intro hne
  have hlim := (continuedFractionReal_spec_ordinal f).1
  have hpos := real_metric.distance_pos hx hlim hne
  rw [metricDistance_realMetric hx hlim] at hpos
  obtain ⟨N, hN, hsmall⟩ := continuedFractionOrdinalWidth_small_real (realDistance_mem hx hlim) hpos
  have hbound := closedRealInterval_distance_bound (hall N hN) (continuedFractionReal_mem_ordinalInterval f hN)
  exact (RealLT.of_subset_of_lt hbound (hsmall f N hN (Subset.refl _))).2 rfl

/-- **Source:** Jech, Chapter 4, uniqueness of the infinite continued-fraction value, p.42.
**Statement:** Any real lying in every prefix interval equals the constructed limit.
**Proof:** A positive distance between two common points would exceed
some positive rational, while a sufficiently long common interval has smaller width.
**Formalization:** Uniqueness follows from the proved quantitative width bound. -/
theorem continuedFractionReal_unique {f x : V} (hx : x ∈ˢ (realSet : V))
    (hall : ∀ n : Nat, x ∈ˢ continuedFractionInterval f n) :
    x = continuedFractionReal f := by
  apply continuedFractionReal_unique_ordinal hx
  intro n hn
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
  rw [continuedFractionOrdinalInterval_vnat]
  exact hall k

/-- **Source:** Jech, Chapter 4, finite convergents of a continued fraction, p.42.
**Definition:** A finite convergent is the prefix tail map evaluated at zero and embedded as a real.
**Rationale:** The exact substitution law identifies it with the usual finite nested fraction.
**Formalization:** The empty approximation is zero and later values are actual rational real cuts. -/
noncomputable def continuedFractionConvergent (f : V) (n : Nat) : V :=
  realOfRat (continuedFractionAction (continuedFractionMatrix (continuedFractionDigits f) n) 0)

/-- **Source:** Jech, Chapter 4, finite convergent bounds, p.42.
**Statement:** Each finite convergent belongs to its own prefix interval.
**Proof:** Its tail-zero value is one of the interval's two endpoints.
**Formalization:** Endpoint orientation is handled by the rational minimum and maximum. -/
theorem continuedFractionConvergent_mem (f : V) (n : Nat) :
    continuedFractionConvergent f n ∈ˢ continuedFractionInterval f n := by
  refine mem_closedOrderInterval.mpr ⟨realOfRat_mem _, ?_, ?_⟩
  · apply cf_real_of_rat_le
    unfold continuedFractionLeft
    grind
  · apply cf_real_of_rat_le
    unfold continuedFractionRight
    grind

/-- **Source:** Jech, Chapter 4, sequence of finite continued fractions, p.42.
**Definition:** Collect the finite convergents as an internal omega sequence.
**Rationale:** Infinite continued fractions are limits of these finite expressions.
**Formalization:** Replacement constructs the graph on the actual natural ordinal. -/
noncomputable def continuedFractionConvergents (f : V) : V :=
  graph omega (fun n => principalCut RationalOrdinalLT rationalOrdinalSet
    (continuedFractionOrdinalTailZero (continuedFractionOrdinalMatrix (continuedFractionOrdinalDigit f) n)))

/-- **Source:** Jech, Chapter 4, sequence of finite continued fractions, p.42.
**Statement:** A numeral position of the internal convergent graph agrees with its numerical finite convergent.
**Proof:** Compare the zero-tail fraction and its principal cut.
**Formalization:** Identifies the coordinate as an actual real set. -/
theorem continuedFractionConvergents_value (f : V) (n : Nat) :
    value (continuedFractionConvergents f) (vnat n) = continuedFractionConvergent f n := by
  rw [continuedFractionConvergents, value_graph_on _ _ (vnat_mem_omega n),
    (cfOrdinalTails_vnat f n).1, cfOrdinalPrincipal_code, continuedFractionConvergent]

/-- **Source:** Jech, Chapter 4, convergence of finite continued fractions, p.42.
**Statement:** The internal sequence of finite convergents converges
in the real metric to the constructed continued-fraction value.
**Proof:** Its distance from the limit is at most the prefix width,
which is eventually below any prescribed positive real radius.
**Formalization:** Proves the complete omega-sequence and real-radius convergence statement. -/
theorem continuedFractionConvergents_converges (f : V) :
    MetricConverges realMetric realSet (continuedFractionConvergents f) (continuedFractionReal f) := by
  have hf : IsFunctionFrom (continuedFractionConvergents f) omega realSet :=
    graph_isFunctionFrom (fun _ hn => cfOrdinalPrincipal_mem
      (continuedFractionOrdinalTails_mem (fun i _ => continuedFractionOrdinalDigit_mem f i) hn).1)
  refine ⟨hf, (continuedFractionReal_spec_ordinal f).1, ?_⟩
  intro e he hep
  obtain ⟨N, hN, hsmall⟩ := continuedFractionOrdinalWidth_small_real he hep
  refine ⟨N, hN, ?_⟩
  intro n hn hNn
  have hmem : value (continuedFractionConvergents f) n ∈ˢ continuedFractionOrdinalInterval f n := by
    classical
    have ha (i : V) (_ : i ∈ˢ (omega : V)) := continuedFractionOrdinalDigit_mem f i
    have hQ := continuedFractionOrdinalTails_mem ha hn
    have hlt := continuedFractionOrdinalEndpoints_lt ha hn
    simp only [continuedFractionOrdinalInterval, continuedFractionConvergents,
      continuedFractionEndpoints, value_graph_on _ _ hn, mem_closedOrderInterval]
    refine ⟨cfOrdinalPrincipal_mem hQ.1, ?_⟩
    unfold continuedFractionOrdinalEndpoints at hlt ⊢
    dsimp only at hlt ⊢
    by_cases h : RationalOrdinalLT (continuedFractionOrdinalTailOne
        (continuedFractionOrdinalMatrix (continuedFractionOrdinalDigit f) n))
        (continuedFractionOrdinalTailZero (continuedFractionOrdinalMatrix (continuedFractionOrdinalDigit f) n))
    · simp only [ite_eq_left h, pairFirst_kpair, pairSecond_kpair] at hlt ⊢
      exact ⟨Or.inl hlt, Or.inr rfl⟩
    · simp only [ite_eq_right h, pairFirst_kpair, pairSecond_kpair] at hlt ⊢
      exact ⟨Or.inr rfl, Or.inl hlt⟩
  have hbound := closedRealInterval_distance_bound hmem (continuedFractionReal_mem_ordinalInterval f hn)
  rw [metricDistance_realMetric (function_value_mem hf hn) (continuedFractionReal_spec_ordinal f).1]
  exact RealLT.of_subset_of_lt hbound (hsmall f n hn hNn)

/-!
## The limit is irrational and lies strictly between zero and one

Every infinite expansion lies strictly inside each of its finite
prefix intervals. Indeed, two more positive digits place a later
closed interval strictly inside the earlier interval, and the limit
belongs to that later interval. At the empty prefix, this proves
that the limit lies in $(0,1)$.

If the limit were rational with reduced denominator $v$, it would
lie strictly inside the prefix interval of length $v$. The proved
Farey-neighbor bound would then require its denominator to be at
least $v+2$, an impossibility. Thus every Baire point determines an
irrational real in the unit interval. This establishes the forward
map before any inverse or homeomorphism assertion is made.

<details class="proof" markdown="1">
<summary>Proof of strict interior membership and irrationality</summary>

Compose the strict endpoint comparisons after two additional digits
with the non-strict bounds on the common limit. The empty-prefix
endpoints are zero and one. For irrationality, replace a hypothetical
rational-image witness by its unique rational code and apply the
denominator lower bound to the strict rational endpoint comparisons.
The resulting natural inequality contradicts itself at length equal
to that rational's denominator.

</details>
-/

/-- **Source:** Jech, Chapter 4, exclusion of finite continued-fraction endpoints, p.42.
**Statement:** The infinite value is strictly inside every finite prefix interval.
**Proof:** Use its membership in the two-step-later interval and strict ordinal nesting.
**Formalization:** Both comparisons and the index concern actual cuts and ordinals. -/
theorem continuedFractionReal_interior_ordinal (f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    let I := value (continuedFractionEndpoints f) n
    RealLT (pairFirst I) (continuedFractionReal f) ∧ RealLT (continuedFractionReal f) (pairSecond I) := by
  have ha (i : V) (_ : i ∈ˢ (omega : V)) := continuedFractionOrdinalDigit_mem f i
  have h := continuedFractionOrdinalEndpoints_strict_nested ha hn
  have hn'' := vsucc_mem_omega (vsucc_mem_omega hn)
  have hx := mem_closedOrderInterval.mp (continuedFractionReal_mem_ordinalInterval f hn'')
  rw [continuedFractionEndpoints, value_graph_on _ _ hn''] at hx
  dsimp only
  rw [continuedFractionEndpoints, value_graph_on _ _ hn]
  exact ⟨CutLT.of_lt_of_subset h.1 (real_orderLE_subset hx.2.1),
    CutLT.of_subset_of_lt (real_orderLE_subset hx.2.2) h.2⟩

/-- **Source:** Jech, Chapter 4, exclusion of finite continued-fraction endpoints, p.42.
**Statement:** The infinite value is strictly inside every numeral prefix interval.
**Proof:** Apply internal strict interior membership at the corresponding ordinal length.
**Formalization:** Both strict comparisons concern the actual embedded rational real endpoints. -/
theorem continuedFractionReal_interior (f : V) (n : Nat) :
    RealLT (realOfRat (continuedFractionLeft
      (continuedFractionMatrix (continuedFractionDigits f) n))) (continuedFractionReal f) ∧
    RealLT (continuedFractionReal f) (realOfRat (continuedFractionRight
      (continuedFractionMatrix (continuedFractionDigits f) n))) := by
  have h := continuedFractionReal_interior_ordinal f (vnat_mem_omega n)
  dsimp only at h
  rwa [continuedFractionEndpoints_value, pairFirst_kpair, pairSecond_kpair] at h

/-- **Source:** Jech, Chapter 4, range of positive continued fractions, p.42.
**Statement:** Every infinite continued-fraction value is strictly between zero and one.
**Proof:** Apply strict interior membership to the empty-prefix interval.
**Formalization:** Uses the constructed real zero and one. -/
theorem continuedFractionReal_between_zero_one (f : V) :
    RealLT realZero (continuedFractionReal f) ∧ RealLT (continuedFractionReal f) realOne := by
  have ha (i : V) (_ : i ∈ˢ (omega : V)) := continuedFractionOrdinalDigit_mem f i
  have h := continuedFractionReal_interior_ordinal f empty_mem_omega
  dsimp only at h
  rwa [continuedFractionEndpoints, value_graph_on _ _ empty_mem_omega,
    continuedFractionOrdinalEndpoints_zero ha, pairFirst_kpair, pairSecond_kpair,
    realOrdinalZero_eq, realOrdinalOne_eq] at h

/-- **Source:** Jech, Chapter 4, irrationality of an infinite positive continued fraction, p.42.
**Statement:** Every constructed infinite value belongs to the irrational real carrier.
**Proof:** At prefix length equal to a hypothetical rational's denominator, the native Farey bound increases the denominator by at least two.
**Formalization:** The denominator is the actual second coordinate of a reduced ordinal rational pair. -/
theorem continuedFractionReal_irrational (f : V) :
    continuedFractionReal f ∈ˢ (irrationalSet : V) := by
  classical
  refine mem_diff.mpr ⟨(continuedFractionReal_spec_ordinal f).1, ?_⟩
  intro hr
  obtain ⟨z, hz, he⟩ := mem_image.mp hr
  have hz' : z ∈ˢ (rationalOrdinalSet : V) := (rationalOrdinalSet_eq_rationalSet (V := V)).symm ▸ hz
  have hreal : continuedFractionReal f = rationalOrdinalReal z := he.trans (ordinalRationalPrincipalCut_eq hz').symm
  have hn : pairSecond z ∈ˢ (omega : V) := by
    obtain ⟨a, _, d, hd, rfl⟩ := mem_prod.mp (mem_sep.mp hz').1
    rwa [pairSecond_kpair]
  have ha (i : V) (_ : i ∈ˢ (omega : V)) := continuedFractionOrdinalDigit_mem f i
  have h := continuedFractionReal_interior_ordinal f hn
  have hQ := continuedFractionOrdinalTails_mem ha hn
  let M := continuedFractionOrdinalMatrix (continuedFractionOrdinalDigit f) (pairSecond z)
  let p := continuedFractionOrdinalTailZero M
  let q := continuedFractionOrdinalTailOne M
  dsimp only at h
  rw [continuedFractionEndpoints, value_graph_on _ _ hn, hreal] at h
  change RealLT (pairFirst (continuedFractionOrdinalEndpoints M)) (rationalOrdinalReal z) ∧
    RealLT (rationalOrdinalReal z) (pairSecond (continuedFractionOrdinalEndpoints M)) at h
  have hrange : (RationalOrdinalLT p z ∧ RationalOrdinalLT z q) ∨
      (RationalOrdinalLT q z ∧ RationalOrdinalLT z p) := by
    unfold continuedFractionOrdinalEndpoints at h
    dsimp only at h
    split at h
    · rw [pairFirst_kpair, pairSecond_kpair] at h
      exact Or.inr ⟨(principalCut_order_iff rationalOrdinalLT_linearOrder hQ.2 hz').mpr h.1,
        (principalCut_order_iff rationalOrdinalLT_linearOrder hz' hQ.1).mpr h.2⟩
    · rw [pairFirst_kpair, pairSecond_kpair] at h
      exact Or.inl ⟨(principalCut_order_iff rationalOrdinalLT_linearOrder hQ.1 hz').mpr h.1,
        (principalCut_order_iff rationalOrdinalLT_linearOrder hz' hQ.2).mpr h.2⟩
  have hd := continuedFractionOrdinalInterval_denominator ha hn hz' hrange
  exact (ordinal_natural hn).not_mem_self (hd _ (mem_vsucc.mpr (Or.inl (self_mem_vsucc _))))

/-- **Source:** Jech, Chapter 4, target of the continued-fraction correspondence, p.42.
**Definition:** The irrational unit interval consists of irrational
real points strictly between zero and one.
**Rationale:** This is the first target carrier named by the source correspondence.
**Formalization:** Intersection produces an actual internal subset of the real line. -/
noncomputable def irrationalUnitInterval : V :=
  inter irrationalSet (orderInterval RealLT realSet realZero realOne)

/-- **Source:** Jech, Chapter 4, forward continued-fraction range, p.42.
**Statement:** The constructed value lies in the irrational unit interval.
**Proof:** Combine irrationality, real membership, and the strict zero-one bounds.
**Formalization:** Gives exact target membership for the graph construction. -/
theorem continuedFractionReal_mem_unit (f : V) :
    continuedFractionReal f ∈ˢ (irrationalUnitInterval : V) :=
  mem_inter.mpr ⟨continuedFractionReal_irrational f,
    mem_orderInterval.mpr ⟨(continuedFractionReal_spec_ordinal f).1,
      (continuedFractionReal_between_zero_one f).1, (continuedFractionReal_between_zero_one f).2⟩⟩

/-- **Source:** Jech, Chapter 4, actual continued-fraction map, p.42.
**Definition:** The continued-fraction graph assigns its canonical
irrational limit to each Baire point.
**Rationale:** This is the forward map whose inverse and topology are analyzed next.
**Formalization:** Replacement on the actual Baire carrier yields a set-coded function. -/
noncomputable def continuedFractionMap : V := graph baireSpace continuedFractionReal

/-- **Source:** Jech, Chapter 4, continued-fraction function between internal carriers, p.42.
**Statement:** The continued-fraction graph is a function from Baire
space to the irrational unit interval.
**Proof:** Every constructed value has the proved target membership.
**Formalization:** Establishes exact domain and range containment independently of later bijectivity. -/
theorem continuedFractionMap_function :
    IsFunctionFrom (continuedFractionMap : V) baireSpace irrationalUnitInterval :=
  graph_isFunctionFrom (fun _ _ => continuedFractionReal_mem_unit _)

end Jech.Chapter04
