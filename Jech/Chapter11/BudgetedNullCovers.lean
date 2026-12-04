import Jech.Chapter11.OpenCoverApproximation
import Jech.Chapter07.NullIdeals

/-!
# Exercise 11.4 — Finite open covers with prescribed budgets

**Statement.** Suppose $A$ is a null set and $(a_n)_{n<\omega}$ is
a nonincreasing sequence of positive real numbers tending to zero. Find a
sequence $(G_n)_{n<\omega}$ of finite unions of open intervals with rational
endpoints that covers $A$ and satisfies $\mu(G_n)<a_n$ for every $n$.

<details class="proof" markdown="1">
<summary>Solution</summary>

Start with a countable interval cover whose total cost is strictly below
$a_0$. Enlarge the half-open intervals to rational-endpoint open intervals
using a summable family of positive errors. Choose the original cost and
the error total small enough that their sum is still below $a_0$.

The tail of this nonnegative summable sequence is eventually smaller
than any prescribed positive budget. Choose an increasing sequence of
finite cutoffs, starting at zero, such that the tail at the $n$th cutoff
has cost below $a_n$. Take the union of the intervals whose indices lie
between the $n$th and $(n+1)$st cutoffs. This finite union has measure
at most the cost of the whole tail. The cutoffs are unbounded, so the
finite unions cover the original sequence of intervals, hence $A$.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
  Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

private theorem rational_interval_enlargement (hCC : CountableChoice V)
    {p e : V} (hp : p ∈ˢ (lebesgueIntervalCodes : V))
    (he : e ∈ˢ (realSet : V)) (hep : RealLT realZero e) :
    ∃ I, I ∈ˢ intervalBasis RealLT realSet rationalRealImage ∧ value lebesgueCoverSets p ⊆ˢ I ∧
      value lebesgueOuterMeasure I ⊆ˢ ennAdd (value lebesgueCoverCosts p) e := by
  obtain ⟨ha, hb, hab, hpc⟩ := lebesgueIntervalCode_spec hp
  let a := pairFirst p
  let b := pairSecond p
  obtain ⟨n, hn, hne⟩ := dyadicOrdinalRadius_small he hep
  let d := dyadicOrdinalRadius (vsucc n)
  have hd := dyadicOrdinalRadius_mem (vsucc_mem_omega hn)
  have hdpos := dyadicOrdinalRadius_pos (vsucc_mem_omega hn)
  let l := realSub a d
  let u := realAdd b d
  have hl := realSub_mem_realSet ha hd
  have hu := realAdd_mem_realSet hb hd
  obtain ⟨hla, hlen⟩ := lowering_endpoint ha hb hd hdpos
  have hbu : RealLT b u := by
    have hh := realAdd_lt_add_left real_zero_one_mem.1 hd hb hdpos
    rwa [realAdd_zero hb] at hh
  obtain ⟨r, hr, hlr, hra⟩ := rationalRealImage_dense.2 l hl a ha hla
  obtain ⟨s, hs, hbs, hsu⟩ := rationalRealImage_dense.2 b hb u hu hbu
  let I := orderInterval RealLT (realSet : V) r s
  refine ⟨I, mem_intervalBasis.mpr ⟨r, hr, s, hs, rfl⟩, ?_, ?_⟩
  · rw [hpc, lebesgueCoverSets_value ha hb hab]
    intro x hx
    obtain ⟨hxR, hax, hxb⟩ := mem_halfOpenRealInterval.mp hx
    exact mem_orderInterval.mpr ⟨hxR, RealLT.of_lt_of_subset hra hax, hxb.trans hbs⟩
  · have hsub : I ⊆ˢ halfOpenRealInterval l u := by
      intro x hx
      obtain ⟨hxR, hrx, hxs⟩ := mem_orderInterval.mp hx
      exact mem_halfOpenRealInterval.mpr ⟨hxR, (hlr.trans hrx).1, hxs.trans hsu⟩
    have hm := lebesgueOuter_isOuterMeasure (V := V) hCC
    have hlen' : realSub u b = d := by
      unfold u realSub
      rw [realAdd_comm b d, realAdd_assoc, realAdd_neg_cancel hb, realAdd_zero hd]
    have hdoub := dyadicOrdinalRadius_double hn
    have hbnd := (hm.monotone I (halfOpenRealInterval l u) sep_subset sep_subset hsub).trans
      (lebesgueOuter_interval_le hl hu (hla.1.trans (hab.trans hbu.1)))
    rw [← realSub_chain hu hb hl, hlen', hlen, realAdd_comm (realSub b a) d,
      ← realAdd_assoc, hdoub] at hbnd
    rw [hpc, lebesgueCoverCosts_value ha hb hab]
    change value lebesgueOuterMeasure I ⊆ˢ realAdd (realSub b a) e
    rw [realAdd_comm (realSub b a) e]
    exact hbnd.trans (realAdd_mono_right hne.1)

private theorem null_rational_cover (hCC : CountableChoice V) {A a : V}
    (hA : A ∈ˢ (lebesgueNullIdeal : V)) (ha : a ∈ˢ (realSet : V)) (hap : RealLT realZero a) :
    ∃ F, IsFunctionFrom F omega (intervalBasis RealLT realSet rationalRealImage) ∧
      A ⊆ˢ sUnion (ran F) ∧
      RealLT (ennSum (graph omega (fun n => value lebesgueOuterMeasure (value F n)))) a := by
  obtain ⟨n, hn, hna⟩ := dyadicOrdinalRadius_small ha hap
  let q := dyadicOrdinalRadius (vsucc n)
  have hq := dyadicOrdinalRadius_mem (vsucc_mem_omega hn)
  have hqp := dyadicOrdinalRadius_pos (vsucc_mem_omega hn)
  have hqE : q ∈ˢ (ennrealSet : V) := mem_ennrealSet.mpr (Or.inl ⟨hq, hqp.1⟩)
  obtain ⟨hAR, hz⟩ := mem_outerNullFamily.mp hA
  let m : V := lebesgueOuterMeasure
  have hv : value m A = coverOuterValue lebesgueCoverSets lebesgueCoverCosts lebesgueIntervalCodes A :=
    value_graph_on _ _ (mem_power.mpr hAR)
  have hx : CutLT (value m A) q := by rw [hz]; exact hqp
  rw [hv] at hx
  obtain ⟨cost, hcost, hcostq⟩ := (ennInf_lt_iff (coverCosts_subset lebesgueCoverCosts_function) hqE).mp hx
  obtain ⟨f, hf, hcosteq⟩ := mem_image.mp hcost
  obtain ⟨hfC, hfA⟩ := mem_outerCovers.mp hf
  let err := ennErrorSequence q
  obtain ⟨F, hF, hspec⟩ := hCC.select (intervalBasis RealLT realSet rationalRealImage)
    (fun i I => value lebesgueCoverSets (value f i) ⊆ˢ I ∧
      value m I ⊆ˢ ennAdd (value lebesgueCoverCosts (value f i)) (value err i)) (by
      intro i hi
      obtain ⟨he, hep⟩ := ennErrorSequence_term hq hqp hi
      exact rational_interval_enlargement hCC (function_value_mem hfC hi) he hep)
  refine ⟨F, hF, ?_, ?_⟩
  · intro x hx'
    obtain ⟨i, hi, hxi⟩ := mem_coverUnion.mp (hfA x hx')
    exact (mem_sequenceSup hF.1).mpr ⟨i, hF.2.1.symm ▸ hi, (hspec i hi).1 x hxi⟩
  · let C := graph (omega : V) (fun i => value lebesgueCoverCosts (value f i))
    have hC : IsFunctionFrom C omega ennrealSet :=
      graph_isFunctionFrom (fun _ hi => function_value_mem lebesgueCoverCosts_function
        (function_value_mem hfC hi))
    have herr := ennErrorSequence_function hq hqp
    have hsum : ennSum (graph omega (fun i => value m (value F i))) ⊆ˢ
        ennSum (ennSequenceAdd C err) := by
      apply ennSum_mono (ennSequenceAdd_function hC herr)
      intro i hi
      rw [value_graph_on _ _ hi]
      change value m (value F i) ⊆ˢ value
        (graph (omega : V) (fun j => ennAdd (value C j) (value err j))) i
      rw [value_graph_on _ _ hi, value_graph_on _ _ hi]
      exact (hspec i hi).2
    rw [ennSum_add hC herr] at hsum
    have hCq : ennSum C ⊆ˢ q := by
      change coverCost lebesgueCoverCosts f ⊆ˢ q
      exact hcosteq ▸ hcostq.1
    have ht := hsum.trans (ennAdd_mono hCq (ennErrorSequence_sum_le hq hqp))
    rw [show ennAdd q q = dyadicOrdinalRadius n from dyadicOrdinalRadius_double hn] at ht
    exact RealLT.of_subset_of_lt ht hna

private noncomputable def coverPrefixValues (f N : V) : V := by
  classical
  exact graph omega (fun i => if i ∈ˢ N then value f i else realZero)

private noncomputable def coverTailValues (f N : V) : V := by
  classical
  exact graph omega (fun i => if i ∈ˢ N then realZero else value f i)

private theorem coverTail_function {f N : V} (hf : IsFunctionFrom f omega ennrealSet) :
    IsFunctionFrom (coverTailValues f N) omega ennrealSet := by
  classical
  apply graph_isFunctionFrom
  intro i hi
  by_cases h : i ∈ˢ N
  · rw [ite_eq_left h]
    exact realZero_mem_ennrealSet
  · rw [ite_eq_right h]
    exact function_value_mem hf hi

private theorem coverTail_bound {f N : V} (hf : IsFunctionFrom f omega ennrealSet) :
    ennSum (coverTailValues f N) ⊆ˢ ennSum f := by
  classical
  apply ennSum_mono hf
  intro i hi
  rw [coverTailValues, value_graph_on _ _ hi]
  by_cases h : i ∈ˢ N
  · rw [ite_eq_left h]
    exact enn_nonnegative (function_value_mem hf hi)
  · rw [ite_eq_right h]
    exact Subset.refl _

private theorem coverTail_sum_split {f N : V} (hf : IsFunctionFrom f omega ennrealSet)
    (hN : N ∈ˢ (omega : V)) :
    ennAdd (ennSum (coverTailValues f N)) (ennPartialSum f N) = ennSum f := by
  classical
  let p := coverPrefixValues f N
  let t := coverTailValues f N
  have hp : IsFunctionFrom p omega ennrealSet := by
    apply graph_isFunctionFrom
    intro i hi
    by_cases h : i ∈ˢ N
    · rw [ite_eq_left h]
      exact function_value_mem hf hi
    · rw [ite_eq_right h]
      exact realZero_mem_ennrealSet
  have ht : IsFunctionFrom t omega ennrealSet := coverTail_function hf
  have hprefix : ennSum p = ennPartialSum f N := by
    rw [ennSum_eq_partial_of_zero_tail hp hN (by
      intro i hi hNi
      have hno : ¬ i ∈ˢ N := fun h => (ordinal_natural hi).not_mem_self (hNi i h)
      change value (coverPrefixValues f N) i = realZero
      rw [coverPrefixValues, value_graph_on _ _ hi, ite_eq_right hno])]
    apply natural_induction (fun i => i ⊆ˢ N → ennPartialSum p i = ennPartialSum f i) ?_ ?_ hN
      (Subset.refl _)
    · intro _
      rw [ennPartialSum_zero, ennPartialSum_zero]
    · intro i hi ih hsub
      rw [ennPartialSum_succ p hi, ennPartialSum_succ f hi, ih ((ordinal_natural (vsucc_mem_omega hi)).subset_of_mem
        (self_mem_vsucc i) |>.trans hsub)]
      change ennAdd (ennPartialSum f i) (value (coverPrefixValues f N) i) = _
      rw [coverPrefixValues, value_graph_on _ _ hi, ite_eq_left (hsub i (self_mem_vsucc i))]
  have he : ennSum (ennSequenceAdd t p) = ennSum f := by
    apply ennSum_congr (ennSequenceAdd_function ht hp) hf
    intro i hi
    change value (graph (omega : V) (fun j => ennAdd (value (coverTailValues f N) j)
      (value (coverPrefixValues f N) j))) i = _
    rw [value_graph_on _ _ hi, coverTailValues, coverPrefixValues, value_graph_on _ _ hi,
      value_graph_on _ _ hi]
    by_cases h : i ∈ˢ N
    · rw [ite_eq_left h, ite_eq_left h, ennZero_add (function_value_mem hf hi)]
    · rw [ite_eq_right h, ite_eq_right h, ennAdd_zero (function_value_mem hf hi)]
  rw [ennSum_add ht hp, hprefix] at he
  exact he

private theorem coverTail_cutoff {f a n : V} (hf : IsFunctionFrom f omega ennrealSet)
    (hs : ennSum f ∈ˢ (realSet : V)) (ha : a ∈ˢ (realSet : V)) (hap : RealLT realZero a)
    (hn : n ∈ˢ (omega : V)) :
    ∃ N, N ∈ˢ omega ∧ n ⊆ˢ N ∧ RealLT (ennSum (coverTailValues f N)) a := by
  classical
  let s := ennSum f
  by_cases hsa : RealLT s a
  · exact ⟨n, hn, Subset.refl n, RealLT.of_subset_of_lt (coverTail_bound hf) hsa⟩
  · let r := realSub s a
    have hR := realSub_mem_realSet hs ha
    have has : a ⊆ˢ s := (real_not_lt_iff_subset hs ha).mp hsa
    have hr : r ∈ˢ (ennrealSet : V) :=
      mem_ennrealSet.mpr (Or.inl ⟨hR, (realSub_nonneg_iff hs ha).mpr has⟩)
    have hrs : RealLT r s := (lowering_endpoint hs hs ha hap).1
    have hex : ∃ i, i ∈ˢ (omega : V) ∧ RealLT r (ennPartialSum f i) := by
      apply Classical.byContradiction
      intro hno
      have hle : s ⊆ˢ r := (ennSum_subset_iff hr).mpr (by
        intro i hi
        rcases enn_subset_total (ennPartialSum_mem hf hi) hr with hl | hl
        · exact hl
        · by_cases he : r = ennPartialSum f i
          · exact he.symm ▸ Subset.refl r
          · exact (hno ⟨i, hi, hl, he⟩).elim)
      exact hrs.2 (Subset.antisymm hrs.1 hle)
    obtain ⟨i, hi, hir⟩ := hex
    have he : ∃ N, N ∈ˢ (omega : V) ∧ n ⊆ˢ N ∧ RealLT r (ennPartialSum f N) := by
      rcases (ordinal_natural hn).subset_total (ordinal_natural hi) with h | h
      · exact ⟨i, hi, h, hir⟩
      · exact ⟨n, hn, Subset.refl n, RealLT.of_lt_of_subset hir (ennPartialSum_mono hf hi hn h)⟩
    obtain ⟨N, hN, hnN, hrN⟩ := he
    have hpartial : ennPartialSum f N ∈ˢ (realSet : V) :=
      enn_finite_of_subset_real (ennPartialSum_mem hf hN) hs (ennPartialSum_subset_sum hN)
    have htail : ennSum (coverTailValues f N) ∈ˢ (realSet : V) :=
      enn_finite_of_subset_real (ennSum_mem (coverTail_function hf)) hs (coverTail_bound hf)
    have hlt := realAdd_lt_add_left hR hpartial ha hrN
    rw [realAdd_comm a r, realSub_add_cancel hs ha, ← coverTail_sum_split hf hN] at hlt
    exact ⟨N, hN, hnN, (realAdd_lt_iff htail ha hpartial).mp hlt⟩

/-- **Source:** Jech, Chapter 11, Exercise 11.4, p.152.
**Statement:** Given a null set and a nonincreasing sequence of positive
real budgets tending to zero, there is a cover by a sequence of finite
unions of rational-endpoint open intervals. Each union has measure strictly
below its associated budget.
**Proof:** Take a rational interval cover with a finite total below the
first budget. Cut the interval sequence into finite blocks starting
at the least indices where its remaining cost is within the corresponding
budget.
**Formalization:** Both cover sequences are actual function graphs.
The interval families are finite sets and the cutoffs belong to omega. -/
theorem exercise_11_4 (hCC : CountableChoice V) {A a : V}
    (hA : A ∈ˢ (lebesgueNullIdeal : V))
    (hlimit : MetricConverges realMetric realSet a realZero)
    (hpositive : ∀ n, n ∈ˢ (omega : V) → RealLT realZero (value a n))
    (hdecreasing : ∀ i, i ∈ˢ (omega : V) → ∀ j, j ∈ˢ (omega : V) → i ⊆ˢ j →
      value a j ⊆ˢ value a i) :
    ∃ G, IsFunctionFrom G omega realTopology ∧ A ⊆ˢ sUnion (ran G) ∧
      ∀ n, n ∈ˢ (omega : V) →
        (∃ F, FiniteSet F ∧ F ⊆ˢ intervalBasis RealLT realSet rationalRealImage ∧
          value G n = sUnion F) ∧ RealLT (value lebesgueMeasure (value G n)) (value a n) := by
  classical
  let X := (realSet : V)
  let B := intervalBasis RealLT X rationalRealImage
  let m := (lebesgueOuterMeasure : V)
  have hm := lebesgueOuter_isOuterMeasure (V := V) hCC
  have ha : ∀ n, n ∈ˢ (omega : V) → value a n ∈ˢ X := fun _ hn =>
    function_value_mem hlimit.1 hn
  obtain ⟨f, hf, hcover, htotal⟩ := null_rational_cover hCC hA (ha empty empty_mem_omega)
    (hpositive empty empty_mem_omega)
  let c := graph (omega : V) (fun i => value m (value f i))
  have htype : ∀ i, i ∈ˢ (omega : V) → value f i ∈ˢ (realTopology : V) :=
    fun _ hi => rational_intervals_basis.1 _ (function_value_mem hf hi)
  have hc : IsFunctionFrom c omega ennrealSet := graph_isFunctionFrom (fun i hi =>
    hm.value_mem (real_topology.open_subset (htype i hi)))
  have hfinite : ennSum c ∈ˢ X :=
    enn_finite_of_subset_real (ennSum_mem hc) (ha empty empty_mem_omega) htotal.1
  let P := fun n N => n ⊆ˢ N ∧ RealLT (ennSum (coverTailValues c N)) (value a n)
  let b := fun n => ordinalLeast (omega : V) (P n)
  have hb : ∀ n, n ∈ˢ (omega : V) → b n ∈ˢ omega ∧ P n (b n) ∧
      ∀ N, N ∈ˢ omega → P n N → N = b n ∨ b n ∈ˢ N := by
    intro n hn
    exact ordinalLeast_spec ordinal_omega (P n) (coverTail_cutoff hc hfinite (ha _ hn) (hpositive _ hn) hn)
  have hbase : b empty = empty := by
    have he := coverTail_sum_split hc empty_mem_omega
    rw [ennPartialSum_zero, ennAdd_zero (ennSum_mem (coverTail_function hc))] at he
    have hP : P empty empty := ⟨Subset.refl empty, he.symm ▸ htotal⟩
    rcases (hb empty empty_mem_omega).2.2 empty empty_mem_omega hP with h | h
    · exact h.symm
    · exact (not_mem_empty _ h).elim
  have hmono : ∀ i, i ∈ˢ (omega : V) → ∀ j, j ∈ˢ (omega : V) → i ⊆ˢ j → b i ⊆ˢ b j := by
    intro i hi j hj hij
    have hbJ := hb j hj
    have hP : P i (b j) := ⟨hij.trans hbJ.2.1.1,
      RealLT.of_lt_of_subset hbJ.2.1.2 (hdecreasing i hi j hj hij)⟩
    rcases (hb i hi).2.2 (b j) hbJ.1 hP with he | hlt
    · exact he ▸ Subset.refl _
    · exact (ordinal_natural hbJ.1).subset_of_mem hlt
  let I := fun n => diff (b (vsucc n)) (b n)
  let U := fun n => image (value f) (I n)
  let G := graph (omega : V) (fun n => sUnion (U n))
  have hblocks : ∀ n, n ∈ˢ (omega : V) → binUnion (I n) (b n) = b (vsucc n) := by
    intro n hn
    have hle := hmono n hn (vsucc n) (vsucc_mem_omega hn)
      ((ordinal_natural (vsucc_mem_omega hn)).subset_of_mem (self_mem_vsucc n))
    apply ext
    intro i
    constructor
    · intro hi
      exact (mem_binUnion.mp hi).elim (fun h => (mem_diff.mp h).1) (hle i)
    · intro hi
      by_cases h : i ∈ˢ b n
      · exact mem_binUnion.mpr (Or.inr h)
      · exact mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hi, h⟩))
  have hIX : ∀ n, n ∈ˢ (omega : V) → I n ⊆ˢ omega :=
    fun n hn => Subset.trans sep_subset (ordinal_omega.subset_of_mem (hb _ (vsucc_mem_omega hn)).1)
  have hU : ∀ n, n ∈ˢ (omega : V) → U n ⊆ˢ B := by
    intro n hn O hO
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hO
    exact function_value_mem hf (hIX n hn i hi)
  have hGt : ∀ n, n ∈ˢ (omega : V) → sUnion (U n) ∈ˢ (realTopology : V) :=
    fun n hn => real_topology.union_mem _ (fun O hO => rational_intervals_basis.1 O (hU n hn O hO))
  have hG : IsFunctionFrom G omega realTopology := graph_isFunctionFrom hGt
  refine ⟨G, hG, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi', hxi⟩ := (mem_sequenceSup hf.1).mp (hcover x hx)
    have hi : i ∈ˢ (omega : V) := hf.2.1 ▸ hi'
    let Q := fun j => i ∈ˢ b j
    have hex : ∃ j, j ∈ˢ (omega : V) ∧ Q j :=
      ⟨vsucc i, vsucc_mem_omega hi, (hb (vsucc i) (vsucc_mem_omega hi)).2.1.1 i (self_mem_vsucc i)⟩
    obtain ⟨j, hj, hij, hleast⟩ := show ∃ j, j ∈ˢ (omega : V) ∧ Q j ∧
        ∀ k, k ∈ˢ omega → Q k → k = j ∨ j ∈ˢ k from
      ⟨ordinalLeast omega Q, ordinalLeast_spec ordinal_omega Q hex⟩
    have hj0 : j ≠ empty := by
      intro he
      exact not_mem_empty i (hbase ▸ (he ▸ hij : Q empty))
    obtain ⟨n, hn, rfl⟩ := natural_is_successor hj hj0
    have hnb : ¬ i ∈ˢ b n := by
      intro h
      have hnQ : Q n := h
      rcases hleast n hn hnQ with he | hl
      · exact natural_ne_vsucc hn he
      · exact (ordinal_natural hn).not_mem_self
          ((ordinal_natural hn).transitive _ _ hl (self_mem_vsucc n))
    have hiI : i ∈ˢ I n := (mem_binUnion.mp (hblocks n hn |>.symm ▸ hij)).resolve_right hnb
    have hxU : x ∈ˢ sUnion (U n) := mem_sUnion.mpr ⟨value f i, mem_image.mpr ⟨i, hiI, rfl⟩, hxi⟩
    exact (mem_sequenceSup hG.1).mpr ⟨n, hG.2.1.symm ▸ hn, (value_graph_on _ _ hn).symm ▸ hxU⟩
  · intro n hn
    rw [value_graph_on _ _ hn]
    have hIf : FiniteSet (I n) := finiteSet_subset
      (natural_finiteSet (hb _ (vsucc_mem_omega hn)).1) sep_subset
    refine ⟨⟨U n, finiteSet_image hIf _, hU n hn, rfl⟩, ?_⟩
    let Z := graph (omega : V) (fun i => if i ∈ˢ I n then value f i else empty)
    have hZ : IsFunctionFrom Z omega (power X) := by
      apply graph_isFunctionFrom
      intro i hi
      by_cases he : i ∈ˢ I n
      · rw [ite_eq_left he]
        exact mem_power.mpr (real_topology.open_subset (htype i hi))
      · rw [ite_eq_right he]
        exact mem_power.mpr (empty_subset X)
    have heU : sUnion (ran Z) = sUnion (U n) := by
      apply ext
      intro x
      constructor
      · intro hx
        obtain ⟨i, hi, hxi⟩ := (mem_sequenceSup hZ.1).mp hx
        rw [value_graph_on _ _ (hZ.2.1 ▸ hi)] at hxi
        by_cases he : i ∈ˢ I n
        · rw [ite_eq_left he] at hxi
          exact mem_sUnion.mpr ⟨value f i, mem_image.mpr ⟨i, he, rfl⟩, hxi⟩
        · rw [ite_eq_right he] at hxi
          exact (not_mem_empty x hxi).elim
      · intro hx
        obtain ⟨O, hO, hxO⟩ := mem_sUnion.mp hx
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hO
        have hi' := hIX n hn i hi
        apply (mem_sequenceSup hZ.1).mpr
        refine ⟨i, hZ.2.1.symm ▸ hi', ?_⟩
        rwa [value_graph_on _ _ hi', ite_eq_left hi]
    have ht := coverTail_function (N := b n) hc
    have hsum : ennSum (graph omega (fun i => value m (value Z i))) ⊆ˢ
        ennSum (coverTailValues c (b n)) := by
      apply ennSum_mono ht
      intro i hi
      rw [value_graph_on _ _ hi, coverTailValues, value_graph_on _ _ hi, value_graph_on _ _ hi]
      by_cases he : i ∈ˢ I n
      · rw [ite_eq_left he, ite_eq_right (mem_diff.mp he).2, value_graph_on _ _ hi]
        exact Subset.refl _
      · rw [ite_eq_right he, hm.empty_eq]
        have hterm := function_value_mem ht hi
        rw [coverTailValues, value_graph_on _ _ hi] at hterm
        exact enn_nonnegative hterm
    have houter := hm.countable_subadd Z hZ
    rw [heU] at houter
    rw [lebesgueMeasure_value hCC (mem_caratheodorySets.mpr (lebesgue_open_measurable hCC (hGt n hn)))]
    exact RealLT.of_subset_of_lt (houter.trans hsum) (hb n hn).2.1.2

end Jech.Chapter11
