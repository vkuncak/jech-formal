import Jech.Chapter04.OrdinalNonnegativeSeries
import Jech.Chapter04.RealOrdinalMetric
import Jech.Chapter04.RationalOrdinalPrincipalCuts
import Jech.Chapter04.DyadicOrdinalRadii

/-!
# Summable error budgets on ordinal real cuts

Scaling the ordinal dyadic cuts by a positive budget gives positive
rows. The amount remaining after a finite prefix is twice the first
unused row. An exact finite identity bounds the series by the budget.
The density of the cut order also allows a positive error to tend to
zero in an inequality, including an initially extended value.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

local notation "R" => (realOrdinalSet : V)
local notation "zR" => (realOrdinalZero : V)

private theorem radius_mem {n : V} (hn : n ∈ˢ (omega : V)) : dyadicOrdinalRadius n ∈ˢ R :=
  rationalOrdinalReal_mem (dyadicOrdinalWeight_mem hn)

private theorem radius_pos {n : V} (hn : n ∈ˢ (omega : V)) : CutLT zR (dyadicOrdinalRadius n) :=
  (principalCut_order_iff rationalOrdinalLT_linearOrder (rationalOrdinalNat_mem empty_mem_omega)
    (dyadicOrdinalWeight_mem hn)).mp (dyadicOrdinalWeight_pos hn)

private theorem radius_double {n : V} (hn : n ∈ˢ (omega : V)) :
    realOrdinalAdd (dyadicOrdinalRadius (vsucc n)) (dyadicOrdinalRadius (vsucc n)) = dyadicOrdinalRadius n := by
  let h := dyadicOrdinalWeight_mem (vsucc_mem_omega hn)
  change realOrdinalAdd (rationalOrdinalReal _) (rationalOrdinalReal _) = rationalOrdinalReal _
  rw [← rationalOrdinalReal_add h h, dyadicOrdinalWeight_double hn]

private theorem radius_first_double :
    realOrdinalAdd (dyadicOrdinalRadius (empty : V)) (dyadicOrdinalRadius empty) = realOrdinalOne := by
  let h := dyadicOrdinalWeight_mem (empty_mem_omega (V := V))
  change realOrdinalAdd (rationalOrdinalReal _) (rationalOrdinalReal _) = rationalOrdinalReal _
  rw [← rationalOrdinalReal_add h h, dyadicOrdinalWeight_first_double]
  rfl

/-- **Source:** Jech, Chapter 4, summable cover-approximation errors, pp. 42, 44.
**Definition:** The error graph at each natural index is the budget multiplied by its ordinal dyadic radius.
**Rationale:** Each entry is positive for a positive budget and the sum is bounded by that budget.
**Formalization:** The graph acts on ordinal rational cuts at actual positions in omega. -/
noncomputable def ennOrdinalErrorSequence (e : V) : V :=
  graph omega (fun n => realOrdinalMul e (dyadicOrdinalRadius n))

/-- **Source:** Jech, Chapter 4, summable cover-approximation errors, pp. 42, 44.
**Statement:** Each entry of a positive error budget is a positive real cut.
**Proof:** Evaluate the graph and multiply two positive ordinal real cuts.
**Formalization:** Both positivity and the carrier are native to the ordinal rational construction. -/
theorem ennOrdinalErrorSequence_term {e n : V} (he : e ∈ˢ R) (hep : CutLT zR e)
    (hn : n ∈ˢ (omega : V)) : value (ennOrdinalErrorSequence e) n ∈ˢ R ∧
      CutLT zR (value (ennOrdinalErrorSequence e) n) := by
  rw [show value (ennOrdinalErrorSequence e) n = realOrdinalMul e (dyadicOrdinalRadius n) from value_graph_on _ _ hn]
  exact ⟨realOrdinalMul_mem_realOrdinalSet he (radius_mem hn), realOrdinalMul_pos he (radius_mem hn) hep (radius_pos hn)⟩

/-- **Source:** Jech, Chapter 4, summable cover-approximation errors, pp. 42, 44.
**Statement:** A positive real error budget defines a sequence of extended nonnegative cuts.
**Proof:** Evaluate the graph and use positivity of real multiplication.
**Formalization:** The domain and target are internal sets. -/
theorem ennOrdinalErrorSequence_function {e : V} (he : e ∈ˢ R) (hep : CutLT zR e) :
    IsFunctionFrom (ennOrdinalErrorSequence e) omega ennOrdinalSet := by
  apply graph_isFunctionFrom
  intro n hn
  exact mem_ennOrdinalSet.mpr (Or.inl ⟨realOrdinalMul_mem_realOrdinalSet he (radius_mem hn),
    (realOrdinalMul_pos he (radius_mem hn) hep (radius_pos hn)).1⟩)

/-- **Source:** Jech, Chapter 4, finite geometric error budget, pp. 42, 44.
**Statement:** The finite error sum plus twice the first unused error equals the total budget.
**Proof:** The first doubled radius is one, and each successor doubles to the preceding radius.
**Formalization:** Induction is on the natural length in omega with native cut arithmetic. -/
theorem ennOrdinalErrorSequence_partial {e n : V} (he : e ∈ˢ R) (hn : n ∈ˢ (omega : V)) :
    realOrdinalAdd (ennOrdinalPartialSum (ennOrdinalErrorSequence e) n)
      (realOrdinalMul e (realOrdinalAdd (dyadicOrdinalRadius n) (dyadicOrdinalRadius n))) = e := by
  refine natural_induction (fun n => realOrdinalAdd (ennOrdinalPartialSum (ennOrdinalErrorSequence e) n)
    (realOrdinalMul e (realOrdinalAdd (dyadicOrdinalRadius n) (dyadicOrdinalRadius n))) = e) ?_ ?_ hn
  · rw [ennOrdinalPartialSum_zero, radius_first_double, realOrdinalMul_one he, realOrdinalZero_add he]
  · intro n hn ih
    rw [ennOrdinalPartialSum_succ _ hn, radius_double hn]
    have hv : value (ennOrdinalErrorSequence e) n = realOrdinalMul e (dyadicOrdinalRadius n) := value_graph_on _ _ hn
    rw [hv]
    change realOrdinalAdd (realOrdinalAdd (ennOrdinalPartialSum (ennOrdinalErrorSequence e) n)
      (realOrdinalMul e (dyadicOrdinalRadius n))) (realOrdinalMul e (dyadicOrdinalRadius n)) = e
    rw [realOrdinalAdd_assoc, ← realOrdinalMul_add he (radius_mem hn) (radius_mem hn)]
    exact ih

/-- **Source:** Jech, Chapter 4, summable cover-approximation errors, pp. 42, 44.
**Statement:** The ordinal dyadic error sum is bounded by its positive budget.
**Proof:** The finite geometric identity bounds every partial sum by the budget because the remaining term is nonnegative.
**Formalization:** Take the supremum of the actual partial sums. -/
theorem ennOrdinalErrorSequence_sum_le {e : V} (he : e ∈ˢ R) (hep : CutLT zR e) :
    ennOrdinalSum (ennOrdinalErrorSequence e) ⊆ˢ e := by
  have heE := mem_ennOrdinalSet.mpr (Or.inl ⟨he, hep.1⟩)
  have hf := ennOrdinalErrorSequence_function he hep
  apply (ennOrdinalSum_subset_iff heE).mpr
  intro n hn
  have hterm := function_value_mem hf hn
  have hrest : realOrdinalMul e (realOrdinalAdd (dyadicOrdinalRadius n) (dyadicOrdinalRadius n)) ∈ˢ
      (ennOrdinalSet : V) := by
    rw [realOrdinalMul_add he (radius_mem hn) (radius_mem hn)]
    have hv : value (ennOrdinalErrorSequence e) n = realOrdinalMul e (dyadicOrdinalRadius n) := value_graph_on _ _ hn
    rw [← hv]
    exact ennOrdinalAdd_mem hterm hterm
  have h := subset_ennOrdinalAdd_left (ennOrdinalPartialSum_mem hf hn) hrest
  change ennOrdinalPartialSum _ n ⊆ˢ realOrdinalAdd _ _ at h
  rw [ennOrdinalErrorSequence_partial he hn] at h
  exact h

/-- **Source:** Jech, Chapter 4, removing arbitrary approximation errors, pp. 42, 44.
**Statement:** An extended value below a finite real plus every positive error is below that finite real.
**Proof:** The unit-error bound rules out infinity. If the bound fails, density supplies a positive cut below the gap.
**Formalization:** The gap, error, and strict comparisons use the ordinal rational cut order. -/
theorem ennOrdinal_subset_of_forall_pos_add {a b : V} (ha : a ∈ˢ (ennOrdinalSet : V)) (hb : b ∈ˢ R)
    (hbound : ∀ e, e ∈ˢ R → CutLT zR e → a ⊆ˢ ennOrdinalAdd b e) : a ⊆ˢ b := by
  classical
  have haR := ennOrdinal_finite_of_subset_real ha (realOrdinalAdd_mem hb realOrdinalOne_mem)
    (hbound realOrdinalOne realOrdinalOne_mem realOrdinalZero_lt_one)
  apply Classical.byContradiction
  intro hnot
  have hba := (realOrdinal_subset_total hb haR).resolve_right hnot
  have hne : b ≠ a := fun he => hnot (he ▸ Subset.refl b)
  have hd := realOrdinalSub_mem haR hb
  have hdp : CutLT zR (realOrdinalSub a b) := ⟨(realOrdinalSub_nonneg_iff haR hb).mpr hba,
    fun he => hne ((realOrdinalSub_eq_zero_iff haR hb).mp he.symm).symm⟩
  obtain ⟨e, he, hep, hed⟩ := (dedekindCuts_dense rationalOrdinalDenseOrder rationalOrdinalNoEndpoints).between
    realOrdinalZero_mem hd hdp
  have hsmall := realOrdinalAdd_lt_add_left he hd hb hed
  rw [realOrdinalAdd_comm b (realOrdinalSub a b), realOrdinalSub_add_cancel haR hb] at hsmall
  exact hsmall.2 (Subset.antisymm hsmall.1 (hbound e he hep))

end Jech.Chapter04
