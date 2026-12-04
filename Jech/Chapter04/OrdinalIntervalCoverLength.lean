import Jech.Chapter04.ClosedIntervals
import Jech.Chapter04.OrdinalNonnegativeSeries
import Jech.Chapter04.RealOrdinalMetric

/-!
# Finite open interval covers on ordinal rational cuts

The endpoint pairs and all their lengths are graphs on internal omega.
For a subset of the first $n$ indices, the associated cost graph is
zero off that subset. Removing an interval therefore splits its length
off the partial sum. The proof descends through strict subsets of the
same finite ordinal, keeping the positions of the remaining intervals.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

local notation "R" => (realOrdinalSet : V)
local notation "zR" => (realOrdinalZero : V)

/-- **Source:** Jech, Chapter 4, costs of interval covers, p. 42.
**Definition:** The graph of the right endpoint minus the left endpoint at each natural index.
**Rationale:** Its partial sums give the lengths of the finite initial covers.
**Formalization:** Subtraction acts directly on ordinal rational cuts. -/
noncomputable def intervalOrdinalLengthGraph (F : V) : V :=
  graph omega (fun i => realOrdinalSub (pairSecond (value F i)) (pairFirst (value F i)))

/-- **Source:** Jech, Chapter 4, costs of interval covers, p. 42.
**Statement:** The length at an index is the difference of its two endpoints.
**Proof:** Evaluate the graph on its natural domain.
**Formalization:** Both endpoints are obtained from the same internal pair. -/
theorem intervalOrdinalLengthGraph_value (F : V) {i : V} (hi : i ∈ˢ (omega : V)) :
    value (intervalOrdinalLengthGraph F) i =
      realOrdinalSub (pairSecond (value F i)) (pairFirst (value F i)) := value_graph_on _ _ hi

/-- **Source:** Jech, Chapter 4, nonnegative interval-cover costs, p. 42.
**Statement:** The lengths of ordered endpoint pairs form a sequence of extended nonnegative cuts.
**Proof:** Real subtraction stays in the cut carrier, and its sign follows from endpoint inclusion.
**Formalization:** The sequence uses internal omega and the ordinal rational extended carrier. -/
theorem intervalOrdinalLengthGraph_function {F : V}
    (hF : IsFunctionFrom F omega (prod R R))
    (hord : ∀ i, i ∈ˢ (omega : V) → pairFirst (value F i) ⊆ˢ pairSecond (value F i)) :
    IsFunctionFrom (intervalOrdinalLengthGraph F) omega ennOrdinalSet := by
  apply graph_isFunctionFrom
  intro i hi
  have hp := interval_pair_coordinates (function_value_mem hF hi)
  exact mem_ennOrdinalSet.mpr (Or.inl ⟨realOrdinalSub_mem hp.2 hp.1,
    (realOrdinalSub_nonneg_iff hp.2 hp.1).mpr (hord i hi)⟩)

private def ProperSubset (A B : V) : Prop := A ⊆ˢ B ∧ A ≠ B

private theorem properSubsetAcc_adjoin {A : V} (hA : Acc (ProperSubset (V := V)) A) (a : V) :
    Acc (ProperSubset (V := V)) (binUnion A (sing a)) := by
  classical
  induction hA with
  | intro A previous ih =>
    constructor
    intro B hB
    have member_of_ne : ∀ x, x ∈ˢ B → x ≠ a → x ∈ˢ A := by
      intro x hx hne
      exact (mem_binUnion.mp (hB.1 x hx)).resolve_right (fun hs => hne (mem_sing.mp hs))
    by_cases ha : a ∈ˢ B
    · let C := diff B (sing a)
      have hCA : C ⊆ˢ A := by
        intro x hx
        obtain ⟨hxB, hxs⟩ := mem_diff.mp hx
        exact member_of_ne x hxB (fun he => hxs (mem_sing.mpr he))
      have hCB : binUnion C (sing a) = B := by
        apply ext
        intro x
        constructor
        · intro hx
          rcases mem_binUnion.mp hx with hx | hx
          · exact (mem_diff.mp hx).1
          · exact (mem_sing.mp hx).symm ▸ ha
        · intro hx
          by_cases h : x = a
          · exact mem_binUnion.mpr (Or.inr (mem_sing.mpr h))
          · exact mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hx, fun hs => h (mem_sing.mp hs)⟩))
      have hCne : C ≠ A := by
        intro he
        exact hB.2 (he ▸ hCB).symm
      rw [← hCB]
      exact ih C ⟨hCA, hCne⟩
    · have hBA : B ⊆ˢ A := fun x hx => member_of_ne x hx (fun he => ha (he ▸ hx))
      by_cases h : B = A
      · exact h.symm ▸ Acc.intro A previous
      · exact previous B ⟨hBA, h⟩

private theorem properSubsetAcc_natural {n : V} (hn : n ∈ˢ (omega : V)) :
    Acc (ProperSubset (V := V)) n := by
  refine natural_induction (fun m => Acc (ProperSubset (V := V)) m) ?_ ?_ hn
  · constructor
    intro A hA
    exact False.elim (hA.2 (eq_empty (fun x hx => not_mem_empty x (hA.1 x hx))))
  · intro m _ ih
    exact properSubsetAcc_adjoin ih m

private noncomputable def supportedLengths (f S : V) : V := by
  classical
  exact graph omega (fun i => if i ∈ˢ S then value f i else zR)

private theorem supportedLengths_function {f : V} (hf : IsFunctionFrom f omega ennOrdinalSet) (S : V) :
    IsFunctionFrom (supportedLengths f S) omega ennOrdinalSet := by
  classical
  apply graph_isFunctionFrom
  intro i hi
  by_cases h : i ∈ˢ S
  · rw [ite_eq_left h]
    exact function_value_mem hf hi
  · rw [ite_eq_right h]
    exact realOrdinalZero_mem_ennOrdinalSet

private theorem supportedLengths_value (f S : V) {i : V} (hi : i ∈ˢ (omega : V)) :
    value (supportedLengths f S) i = @ite V (i ∈ˢ S) (Classical.propDecidable _) (value f i) zR :=
  value_graph_on _ _ hi

private theorem supportedLengths_remove {f S j n : V} (hf : IsFunctionFrom f omega ennOrdinalSet)
    (hn : n ∈ˢ (omega : V)) (hjS : j ∈ˢ S) (hjn : j ∈ˢ n) :
    ennOrdinalPartialSum (supportedLengths f S) n =
      ennOrdinalAdd (ennOrdinalPartialSum (supportedLengths f (diff S (sing j))) n) (value f j) := by
  classical
  let g := supportedLengths f (diff S (sing j))
  let s := ennOrdinalSpike j (value f j)
  have hvj := function_value_mem hf (omega_transitive n j hn hjn)
  have hL := supportedLengths_function hf S
  have hR := ennOrdinalSequenceAdd_function (supportedLengths_function hf (diff S (sing j)))
    (ennOrdinalSpike_function hvj j)
  have he : supportedLengths f S = ennOrdinalSequenceAdd g s := by
    apply function_ext hL.1 hR.1 (hL.2.1.trans hR.2.1.symm)
    intro i hid
    have hi : i ∈ˢ (omega : V) := hL.2.1 ▸ hid
    have hv : value (ennOrdinalSequenceAdd g s) i = ennOrdinalAdd (value g i) (value s i) :=
      value_graph_on _ _ hi
    have hs : value s i = (if i = j then value f j else zR) := value_graph_on _ _ hi
    rw [hv, hs, supportedLengths_value f S hi, supportedLengths_value f (diff S (sing j)) hi]
    by_cases hij : i = j
    · subst i
      have hj : ¬ j ∈ˢ diff S (sing j) := fun h => (mem_diff.mp h).2 (mem_sing.mpr rfl)
      rw [ite_eq_left hjS, ite_eq_right hj, ite_eq_left rfl, ennOrdinalZero_add hvj]
    · rw [ite_eq_right hij]
      by_cases hiS : i ∈ˢ S
      · have hidiff : i ∈ˢ diff S (sing j) := mem_diff.mpr ⟨hiS, fun h => hij (mem_sing.mp h)⟩
        rw [ite_eq_left hiS, ite_eq_left hidiff, ennOrdinalAdd_zero (function_value_mem hf hi)]
      · have hidiff : ¬ i ∈ˢ diff S (sing j) := fun h => hiS (mem_diff.mp h).1
        rw [ite_eq_right hiS, ite_eq_right hidiff, ennOrdinalAdd_zero realOrdinalZero_mem_ennOrdinalSet]
  rw [he, ennOrdinalPartialSum_add hn, ennOrdinalPartialSum_spike hvj hn, ite_eq_left hjn]

private theorem ordinalIntervalCover_bound {F n : V}
    (hF : IsFunctionFrom F omega (prod R R))
    (hord : ∀ i, i ∈ˢ (omega : V) → pairFirst (value F i) ⊆ˢ pairSecond (value F i))
    (hn : n ∈ˢ (omega : V)) {S : V} (hS : Acc (ProperSubset (V := V)) S) :
    S ⊆ˢ n → ∀ {a b : V}, a ∈ˢ R → b ∈ˢ R → a ⊆ˢ b →
      (∀ x, x ∈ˢ R → a ⊆ˢ x → x ⊆ˢ b → ∃ i, i ∈ˢ S ∧
        CutLT (pairFirst (value F i)) x ∧ CutLT x (pairSecond (value F i))) →
      realOrdinalSub b a ⊆ˢ ennOrdinalPartialSum (supportedLengths (intervalOrdinalLengthGraph F) S) n := by
  let f := intervalOrdinalLengthGraph F
  have hf := intervalOrdinalLengthGraph_function hF hord
  induction hS with
  | intro S _ ih =>
    intro hSn a b ha hb hab hcover
    obtain ⟨j, hjS, hla, har⟩ := hcover a ha (Subset.refl a) hab
    let l := pairFirst (value F j)
    let r := pairSecond (value F j)
    have hjn := hSn j hjS
    have hj := omega_transitive n j hn hjn
    have hp := interval_pair_coordinates (function_value_mem hF hj)
    have hcost := intervalOrdinalLengthGraph_value F hj
    have hsep := supportedLengths_remove hf hn hjS hjn
    change _ ⊆ˢ ennOrdinalPartialSum (supportedLengths f S) n
    rw [hsep]
    by_cases hbr : b ⊆ˢ r
    · have hw : realOrdinalSub b a ⊆ˢ realOrdinalSub r l :=
        realOrdinalAdd_mono hbr (realOrdinalNeg_mono hla.1)
      rw [← hcost] at hw
      exact hw.trans (subset_ennOrdinalAdd_right
        (ennOrdinalPartialSum_mem (supportedLengths_function hf _) hn) (function_value_mem hf hj))
    · have hrb := (realOrdinal_subset_total hb hp.2).resolve_left hbr
      let T := diff S (sing j)
      have hTS : T ⊆ˢ S := fun _ hx => (mem_diff.mp hx).1
      have hTne : T ≠ S := fun he => (mem_diff.mp (he.symm ▸ hjS)).2 (mem_sing.mpr rfl)
      have htail := ih T ⟨hTS, hTne⟩ (hTS.trans hSn) hp.2 hb hrb (by
        intro x hx hrx hxb
        obtain ⟨i, hi, hlx, hxr⟩ := hcover x hx (har.1.trans hrx) hxb
        have hne : i ≠ j := by
          intro he
          subst i
          exact hxr.2 (Subset.antisymm hxr.1 hrx)
        exact ⟨i, mem_diff.mpr ⟨hi, fun hs => hne (mem_sing.mp hs)⟩, hlx, hxr⟩)
      have hwidth : realOrdinalSub r a ⊆ˢ value f j := by
        rw [hcost]
        exact realOrdinalAdd_mono (Subset.refl r) (realOrdinalNeg_mono hla.1)
      rw [← realOrdinalSub_chain b hp.2 ha]
      exact ennOrdinalAdd_mono htail hwidth

/-- **Source:** Jech, Chapter 4, finite interval-cover lower bound, p. 42.
**Statement:** The first n ordered open intervals cannot cover a closed interval longer than their summed lengths.
**Proof:** Isolate an interval containing the left endpoint, then use the bound for the remaining intervals on the uncovered segment, if it is nonempty.
**Formalization:** The descent removes indices from a finite internal ordinal. Costs are partial sums of ordinal real cut lengths, and no choice is needed. -/
theorem ordinal_finite_open_interval_cover_length {F n a b : V}
    (hF : IsFunctionFrom F omega (prod R R))
    (hord : ∀ i, i ∈ˢ (omega : V) → pairFirst (value F i) ⊆ˢ pairSecond (value F i))
    (hn : n ∈ˢ (omega : V)) (ha : a ∈ˢ R) (hb : b ∈ˢ R) (hab : a ⊆ˢ b)
    (hcover : closedOrderInterval CutLT R a b ⊆ˢ sUnion (image (fun i =>
      orderInterval CutLT R (pairFirst (value F i)) (pairSecond (value F i))) n)) :
    realOrdinalSub b a ⊆ˢ ennOrdinalPartialSum (intervalOrdinalLengthGraph F) n := by
  classical
  have h := ordinalIntervalCover_bound hF hord hn (properSubsetAcc_natural hn) (Subset.refl n) ha hb hab (by
    intro x hx hax hxb
    obtain ⟨I, hI, hxI⟩ := mem_sUnion.mp (hcover x (mem_closedOrderInterval.mpr ⟨hx,
      ((cut_le_iff.mpr hax).elim Or.inr Or.inl), ((cut_le_iff.mpr hxb).elim Or.inr Or.inl)⟩))
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hI
    exact ⟨i, hi, (mem_orderInterval.mp hxI).2.1, (mem_orderInterval.mp hxI).2.2⟩)
  refine h.trans (ennOrdinalPartialSum_mono_values (fun i hi => ?_) hn)
  rw [supportedLengths_value _ _ hi]
  by_cases h : i ∈ˢ n
  · rw [ite_eq_left h]
    exact Subset.refl _
  · rw [ite_eq_right h]
    exact ennOrdinal_nonnegative (function_value_mem (intervalOrdinalLengthGraph_function hF hord) hi)

end Jech.Chapter04
