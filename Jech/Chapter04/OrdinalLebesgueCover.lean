import Jech.Chapter04.OrdinalIntervalCoverLength
import Jech.Chapter04.OrdinalSeriesApproximation
import Jech.Chapter04.IntervalCompactness
import Jech.Chapter04.CompactCovers

/-!
# Lengths of countable covers of an interval

To compare a closed interval with a countable half-open cover, shift each
left endpoint by a positive dyadic row error. The resulting open cover
has a finite subcover, whose total length already bounds the length of
the target. Its countable cost is the original cost plus at most the
chosen error budget. An arbitrarily small budget gives the exact bound.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

local notation "R" => (realOrdinalSet : V)
local notation "zR" => (realOrdinalZero : V)

/-- **Source:** Jech, Chapter 4, half-open intervals for Lebesgue covers, p. 42.
**Definition:** The interval consists of the ordinal real cuts from the left endpoint up to the right endpoint, excluding the right endpoint.
**Rationale:** These intervals are the generators assigned their endpoint differences as costs.
**Formalization:** Membership uses inclusion and proper inclusion of cuts. -/
noncomputable def halfOpenOrdinalRealInterval (a b : V) : V :=
  sep R (fun x => a ⊆ˢ x ∧ CutLT x b)

/-- **Source:** Jech, Chapter 4, half-open intervals for Lebesgue covers, p. 42.
**Statement:** A point of a half-open interval is a real above or equal to its left endpoint and strictly below its right endpoint.
**Proof:** Unpack Separation membership.
**Formalization:** Both endpoint comparisons are on the ordinal real cut carrier. -/
theorem mem_halfOpenOrdinalRealInterval {a b x : V} :
    x ∈ˢ halfOpenOrdinalRealInterval a b ↔ x ∈ˢ R ∧ a ⊆ˢ x ∧ CutLT x b := mem_sep

private theorem ordinal_subtract_positive_lt {a e : V} (ha : a ∈ˢ R) (he : e ∈ˢ R)
    (hep : CutLT zR e) : CutLT (realOrdinalSub a e) a := by
  apply (realOrdinalSub_lt_iff_add ha he ha).mpr
  have h := realOrdinalAdd_lt_add_left realOrdinalZero_mem he ha hep
  rwa [realOrdinalAdd_zero ha] at h

private theorem ordinal_length_enlarge_left {a b e : V} (ha : a ∈ˢ R) (he : e ∈ˢ R) :
    realOrdinalSub b (realOrdinalSub a e) = realOrdinalAdd (realOrdinalSub b a) e := by
  unfold realOrdinalSub
  rw [realOrdinalNeg_add ha (realOrdinalNeg_mem he), realOrdinalNeg_neg he, realOrdinalAdd_assoc]

/-- **Source:** Jech, Chapter 4, calculation of Lebesgue interval lengths, p. 42.
**Statement:** Every countable half-open interval cover of an ordered closed interval has total length at least the length of the closed interval.
**Proof:** Expand each interval by a dyadic error, apply compactness and the finite length inequality, and remove the arbitrary total error.
**Formalization:** The pairs, cover, expansions, costs, and approximating series are actual internal sets or graphs over ordinal rational cuts. -/
theorem ordinal_closedInterval_le_cover {F a b : V}
    (hF : IsFunctionFrom F omega (prod R R))
    (hord : ∀ i, i ∈ˢ (omega : V) → pairFirst (value F i) ⊆ˢ pairSecond (value F i))
    (ha : a ∈ˢ R) (hb : b ∈ˢ R) (hab : a ⊆ˢ b)
    (hcover : closedOrderInterval CutLT R a b ⊆ˢ sUnion (image (fun i =>
      halfOpenOrdinalRealInterval (pairFirst (value F i)) (pairSecond (value F i))) omega)) :
    realOrdinalSub b a ⊆ˢ ennOrdinalSum (intervalOrdinalLengthGraph F) := by
  classical
  let costs := intervalOrdinalLengthGraph F
  have hcosts := intervalOrdinalLengthGraph_function hF hord
  have hlen : realOrdinalSub b a ∈ˢ (ennOrdinalSet : V) := mem_ennOrdinalSet.mpr
    (Or.inl ⟨realOrdinalSub_mem hb ha, (realOrdinalSub_nonneg_iff hb ha).mpr hab⟩)
  by_cases htop : ennOrdinalSum costs = (ennOrdinalTop : V)
  · change _ ⊆ˢ ennOrdinalSum costs
    rw [htop]
    exact ennOrdinal_subset_top hlen
  have hcostR := (ennOrdinal_finite_of_ne_top (ennOrdinalSum_mem hcosts) htop).1
  apply ennOrdinal_subset_of_forall_pos_add hlen hcostR
  intro e he hep
  let errors := ennOrdinalErrorSequence e
  have herr := ennOrdinalErrorSequence_function he hep
  have hterm : ∀ n, n ∈ˢ (omega : V) → value errors n ∈ˢ R ∧ CutLT zR (value errors n) :=
    fun _ hn => ennOrdinalErrorSequence_term he hep hn
  have hp (n : V) (hn : n ∈ˢ (omega : V)) := interval_pair_coordinates (function_value_mem hF hn)
  let G : V := graph omega (fun n =>
    kpair (realOrdinalSub (pairFirst (value F n)) (value errors n)) (pairSecond (value F n)))
  have hvG (n : V) (hn : n ∈ˢ (omega : V)) : value G n =
      kpair (realOrdinalSub (pairFirst (value F n)) (value errors n)) (pairSecond (value F n)) :=
    value_graph_on _ _ hn
  have hG : IsFunctionFrom G omega (prod R R) := graph_isFunctionFrom (fun n hn =>
    kpair_mem_prod.mpr ⟨realOrdinalSub_mem (hp n hn).1 (hterm n hn).1, (hp n hn).2⟩)
  have hleft (n : V) (hn : n ∈ˢ (omega : V)) :
      CutLT (realOrdinalSub (pairFirst (value F n)) (value errors n)) (pairFirst (value F n)) :=
    ordinal_subtract_positive_lt (hp n hn).1 (hterm n hn).1 (hterm n hn).2
  have hordG (n : V) (hn : n ∈ˢ (omega : V)) : pairFirst (value G n) ⊆ˢ pairSecond (value G n) := by
    rw [hvG n hn, pairFirst_kpair, pairSecond_kpair]
    exact (hleft n hn).1.trans (hord n hn)
  let H : V := graph omega (fun n => orderInterval CutLT R (pairFirst (value G n)) (pairSecond (value G n)))
  have hvH (n : V) (hn : n ∈ˢ (omega : V)) : value H n =
      orderInterval CutLT R (pairFirst (value G n)) (pairSecond (value G n)) := value_graph_on _ _ hn
  have hd : IsDenseOrderOn CutLT R := dedekindCuts_dense rationalOrdinalDenseOrder rationalOrdinalNoEndpoints
  have hno : HasNoEndpoints CutLT R := dedekindCuts_noEndpoints rationalOrdinalDenseOrder rationalOrdinalNoEndpoints
  have hH : IsFunctionFrom H omega (orderTopology CutLT R) := by
    apply graph_isFunctionFrom
    intro n hn
    have hpair := interval_pair_coordinates (function_value_mem hG hn)
    exact (intervals_basis_orderTopology hd hno).1 _ (mem_intervalBasis.mpr ⟨_, hpair.1, _, hpair.2, rfl⟩)
  have hcoverH : closedOrderInterval CutLT R a b ⊆ˢ sUnion (ran H) := by
    intro x hx
    obtain ⟨I, hI, hxI⟩ := mem_sUnion.mp (hcover x hx)
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hI
    have hx' := mem_halfOpenOrdinalRealInterval.mp hxI
    refine mem_sUnion.mpr ⟨value H n, value_mem_ran hH.1 (hH.2.1.symm ▸ hn), ?_⟩
    rw [hvH n hn, hvG n hn, pairFirst_kpair, pairSecond_kpair]
    exact mem_orderInterval.mpr ⟨hx'.1, (hleft n hn).of_lt_of_subset hx'.2.1, hx'.2.2⟩
  have hcompact := closedOrderInterval_compact realOrdinalSet_complete hd hno ha hb
  obtain ⟨N, hN, hcoverN⟩ := compact_countable_cover_prefix hcompact hH hcoverH
  have hcoverN' : closedOrderInterval CutLT R a b ⊆ˢ sUnion (image (fun i =>
      orderInterval CutLT R (pairFirst (value G i)) (pairSecond (value G i))) N) := by
    intro x hx
    obtain ⟨i, hi, hxI⟩ := mem_setPrefixUnion.mp (hcoverN x hx)
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨i, hi, rfl⟩, hvH i (omega_transitive N i hN hi) ▸ hxI⟩
  have htotal := (ordinal_finite_open_interval_cover_length hG hordG hN ha hb hab hcoverN').trans
    (ennOrdinalPartialSum_subset_sum hN)
  have hvalues : ennOrdinalSum (intervalOrdinalLengthGraph G) = ennOrdinalSum (ennOrdinalSequenceAdd costs errors) := by
    apply ennOrdinalSum_congr (intervalOrdinalLengthGraph_function hG hordG) (ennOrdinalSequenceAdd_function hcosts herr)
    intro n hn
    rw [intervalOrdinalLengthGraph_value _ hn, hvG n hn, pairFirst_kpair, pairSecond_kpair,
      ordinal_length_enlarge_left (hp n hn).1 (hterm n hn).1]
    have hv : value (ennOrdinalSequenceAdd costs errors) n = ennOrdinalAdd (value costs n) (value errors n) :=
      value_graph_on _ _ hn
    rw [hv, intervalOrdinalLengthGraph_value F hn]
    rfl
  rw [hvalues, ennOrdinalSum_add hcosts herr] at htotal
  exact htotal.trans (ennOrdinalAdd_mono (Subset.refl _) (ennOrdinalErrorSequence_sum_le he hep))

end Jech.Chapter04
