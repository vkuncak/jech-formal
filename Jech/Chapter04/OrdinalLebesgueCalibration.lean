import Jech.Chapter04.OrdinalLebesgueCover

/-!
# Calibration of ordinal real interval costs

The outer value is the infimum of the length series of actual countable
covers by ordered half-open intervals. The lower bound for a closed
interval follows from the countable-cover theorem. For the upper bound,
pad one slightly enlarged half-open interval by empty intervals and let
the enlargement tend to zero.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

local notation "R" => (realOrdinalSet : V)
local notation "zR" => (realOrdinalZero : V)

/-- **Source:** Jech, Chapter 4, Lebesgue interval covers, p. 42.
**Definition:** The cover family contains all omega graphs of ordered pairs of real cuts whose half-open intervals cover the target set.
**Rationale:** Its associated length series are the candidates for the outer infimum.
**Formalization:** Separate a bounded set of internal functions into the covers of the target. -/
noncomputable def ordinalLebesgueCovers (A : V) : V :=
  sep (functionSet omega (prod R R)) (fun F =>
    (∀ i, i ∈ˢ (omega : V) → pairFirst (value F i) ⊆ˢ pairSecond (value F i)) ∧
    A ⊆ˢ sUnion (image (fun i =>
      halfOpenOrdinalRealInterval (pairFirst (value F i)) (pairSecond (value F i))) omega))

/-- **Source:** Jech, Chapter 4, Lebesgue interval covers, p. 42.
**Statement:** The graphs in the cover family are exactly the valid endpoint sequences satisfying ordering and coverage.
**Proof:** Decode Separation and function-space membership.
**Formalization:** All graph values, index bounds, and coverage witnesses are internal. -/
theorem mem_ordinalLebesgueCovers {A F : V} : F ∈ˢ ordinalLebesgueCovers A ↔
    IsFunctionFrom F omega (prod R R) ∧
    (∀ i, i ∈ˢ (omega : V) → pairFirst (value F i) ⊆ˢ pairSecond (value F i)) ∧
    A ⊆ˢ sUnion (image (fun i =>
      halfOpenOrdinalRealInterval (pairFirst (value F i)) (pairSecond (value F i))) omega) := by
  simp only [ordinalLebesgueCovers, mem_sep, mem_functionSet]

/-- **Source:** Jech, Chapter 4, Lebesgue outer values, p. 42.
**Definition:** The ordinal outer value is the infimum of the length series of the half-open interval covers.
**Rationale:** The definition sums repeated entries at each occurrence in a cover and makes the infimum meaningful even for an empty cover family.
**Formalization:** The family is an actual Replacement image, and the infimum lies in the extended ordinal cut carrier. -/
noncomputable def ordinalLebesgueOuterValue (A : V) : V :=
  ennOrdinalInf (image (fun F => ennOrdinalSum (intervalOrdinalLengthGraph F)) (ordinalLebesgueCovers A))

private theorem ordinalLebesgueCosts_subset (A : V) :
    image (fun F => ennOrdinalSum (intervalOrdinalLengthGraph F)) (ordinalLebesgueCovers A) ⊆ˢ
      (ennOrdinalSet : V) := by
  intro x hx
  obtain ⟨F, hF, rfl⟩ := mem_image.mp hx
  obtain ⟨hfun, hord, _⟩ := mem_ordinalLebesgueCovers.mp hF
  exact ennOrdinalSum_mem (intervalOrdinalLengthGraph_function hfun hord)

/-- **Source:** Jech, Chapter 4, single-generator estimates for Lebesgue covers, p. 42.
**Statement:** A set contained in an ordered half-open interval has outer value at most the length of that interval.
**Proof:** Place the interval at zero and pad by pairs of zero endpoints. The cost graph is supported only at zero.
**Formalization:** The padded cover and the graph of its nonnegative costs are internal omega sequences. -/
theorem ordinalLebesgueOuterValue_le_halfOpen {A a b : V} (ha : a ∈ˢ R) (hb : b ∈ˢ R) (hab : a ⊆ˢ b)
    (hA : A ⊆ˢ halfOpenOrdinalRealInterval a b) : ordinalLebesgueOuterValue A ⊆ˢ realOrdinalSub b a := by
  classical
  let F : V := graph omega (fun i => if i = empty then kpair a b else kpair zR zR)
  have hv (i : V) (hi : i ∈ˢ (omega : V)) :
      value F i = (if i = empty then kpair a b else kpair zR zR) := value_graph_on _ _ hi
  have hF : IsFunctionFrom F omega (prod R R) := by
    apply graph_isFunctionFrom
    intro i _
    split
    · exact kpair_mem_prod.mpr ⟨ha, hb⟩
    · exact kpair_mem_prod.mpr ⟨realOrdinalZero_mem, realOrdinalZero_mem⟩
  have hord (i : V) (hi : i ∈ˢ (omega : V)) : pairFirst (value F i) ⊆ˢ pairSecond (value F i) := by
    rw [hv i hi]
    split
    · rw [pairFirst_kpair, pairSecond_kpair]
      exact hab
    · rw [pairFirst_kpair, pairSecond_kpair]
      exact Subset.refl _
  have hcover : F ∈ˢ ordinalLebesgueCovers A := by
    refine mem_ordinalLebesgueCovers.mpr ⟨hF, hord, fun x hx => ?_⟩
    refine mem_sUnion.mpr ⟨halfOpenOrdinalRealInterval (pairFirst (value F empty)) (pairSecond (value F empty)),
      mem_image.mpr ⟨empty, empty_mem_omega, rfl⟩, ?_⟩
    rw [hv empty empty_mem_omega, ite_eq_left rfl, pairFirst_kpair, pairSecond_kpair]
    exact hA x hx
  have hlength : realOrdinalSub b a ∈ˢ (ennOrdinalSet : V) := mem_ennOrdinalSet.mpr
    (Or.inl ⟨realOrdinalSub_mem hb ha, (realOrdinalSub_nonneg_iff hb ha).mpr hab⟩)
  have hcost : ennOrdinalSum (intervalOrdinalLengthGraph F) = realOrdinalSub b a := by
    rw [← ennOrdinalSum_spike hlength empty_mem_omega]
    apply ennOrdinalSum_congr (intervalOrdinalLengthGraph_function hF hord) (ennOrdinalSpike_function hlength empty)
    intro i hi
    have hs : value (ennOrdinalSpike empty (realOrdinalSub b a)) i =
        (if i = empty then realOrdinalSub b a else zR) := value_graph_on _ _ hi
    rw [intervalOrdinalLengthGraph_value F hi, hv i hi, hs]
    by_cases h : i = empty
    · rw [ite_eq_left h, ite_eq_left h, pairFirst_kpair, pairSecond_kpair]
    · rw [ite_eq_right h, ite_eq_right h, pairFirst_kpair, pairSecond_kpair,
        (realOrdinalSub_eq_zero_iff realOrdinalZero_mem realOrdinalZero_mem).mpr rfl]
  have hbound := ennOrdinalInf_subset (ordinalLebesgueCosts_subset A)
    (mem_image.mpr ⟨F, hcover, rfl⟩)
  rw [hcost] at hbound
  exact hbound

/-- **Source:** Jech, Chapter 4, lower bound for Lebesgue interval lengths, p. 42.
**Statement:** The ordinal outer value of an ordered closed interval is at least its length.
**Proof:** The countable-cover inequality makes the length a lower bound of the entire infimum family.
**Formalization:** The proof allows the cover family to be empty. -/
theorem ordinalLebesgueOuterValue_closedInterval_ge {a b : V} (ha : a ∈ˢ R) (hb : b ∈ˢ R) (hab : a ⊆ˢ b) :
    realOrdinalSub b a ⊆ˢ ordinalLebesgueOuterValue (closedOrderInterval CutLT R a b) := by
  apply subset_ennOrdinalInf (mem_ennOrdinalSet.mpr
    (Or.inl ⟨realOrdinalSub_mem hb ha, (realOrdinalSub_nonneg_iff hb ha).mpr hab⟩))
  intro c hc
  obtain ⟨F, hF, rfl⟩ := mem_image.mp hc
  obtain ⟨hfun, hord, hcover⟩ := mem_ordinalLebesgueCovers.mp hF
  exact ordinal_closedInterval_le_cover hfun hord ha hb hab hcover

private theorem orderLE_CutLT_subset {a b : V} (h : OrderLE CutLT a b) : a ⊆ˢ b :=
  h.elim (fun h => h.1) (fun h => h ▸ Subset.refl a)

/-- **Source:** Jech, Chapter 4, exact Lebesgue interval lengths, p. 42.
**Statement:** An ordered closed interval has ordinal outer value equal to its endpoint difference.
**Proof:** Combine the lower bound for countable covers with upper bounds by single half-open intervals extending arbitrarily slightly to the right.
**Formalization:** This calibration uses the actual cover infimum and ordinal rational cuts without a countable-choice premise. -/
theorem ordinalLebesgueOuterValue_closedInterval {a b : V} (ha : a ∈ˢ R) (hb : b ∈ˢ R) (hab : a ⊆ˢ b) :
    ordinalLebesgueOuterValue (closedOrderInterval CutLT R a b) = realOrdinalSub b a := by
  apply Subset.antisymm _ (ordinalLebesgueOuterValue_closedInterval_ge ha hb hab)
  apply ennOrdinal_subset_of_forall_pos_add (ennOrdinalInf_mem _) (realOrdinalSub_mem hb ha)
  intro e he hep
  have hb' := realOrdinalAdd_mem hb he
  have hlt := realOrdinalAdd_lt_add_left realOrdinalZero_mem he hb hep
  rw [realOrdinalAdd_zero hb] at hlt
  have hcover : closedOrderInterval CutLT R a b ⊆ˢ halfOpenOrdinalRealInterval a (realOrdinalAdd b e) := by
    intro x hx
    obtain ⟨hxR, hax, hxb⟩ := mem_closedOrderInterval.mp hx
    exact mem_halfOpenOrdinalRealInterval.mpr ⟨hxR, orderLE_CutLT_subset hax,
      hlt.of_subset_of_lt (orderLE_CutLT_subset hxb)⟩
  have h := ordinalLebesgueOuterValue_le_halfOpen ha hb' (hab.trans hlt.1) hcover
  have heq : realOrdinalSub (realOrdinalAdd b e) a = realOrdinalAdd (realOrdinalSub b a) e := by
    unfold realOrdinalSub
    rw [realOrdinalAdd_assoc, realOrdinalAdd_comm e (realOrdinalNeg a), ← realOrdinalAdd_assoc]
  change ordinalLebesgueOuterValue (closedOrderInterval CutLT R a b) ⊆ˢ realOrdinalAdd (realOrdinalSub b a) e
  rw [← heq]
  exact h

end Jech.Chapter04
