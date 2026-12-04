import Jech.Chapter02.Arithmetic
import Jech.Chapter02.FiniteSequenceFolds
import Jech.Chapter02.GeometricOrders

/-!
# Unary block arithmetic on finite ordinals

Successive block boundaries are the states of an internal finite history.
An encoder update adds the next natural entry and takes its successor.
A decoder update takes the successor of the least eligible separator.
The exact remainder under ordinal addition is the length of the zero run.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def unaryStepGraph (step : V → V → V) (n : V) : V :=
  boundedGraph (prod n omega) omega (fun p => step (pairFirst p) (pairSecond p))

private theorem unaryStepGraph_function {step : V → V → V} {n : V}
    (hn : n ∈ˢ (omega : V))
    (hstep : ∀ i, i ∈ˢ (omega : V) → ∀ z, z ∈ˢ (omega : V) → step i z ∈ˢ (omega : V)) :
    IsFunctionFrom (unaryStepGraph step n) (prod n omega) omega := by
  apply boundedGraph_isFunctionFrom
  intro p hp
  obtain ⟨i, hi, z, hz, rfl⟩ := mem_prod.mp hp
  rw [pairFirst_kpair, pairSecond_kpair]
  exact hstep i (omega_transitive n i hn hi) z hz

private theorem unaryStepGraph_value {step : V → V → V} {n i z : V}
    (hn : n ∈ˢ (omega : V))
    (hstep : ∀ i, i ∈ˢ (omega : V) → ∀ z, z ∈ˢ (omega : V) → step i z ∈ˢ (omega : V))
    (hi : i ∈ˢ n) (hz : z ∈ˢ (omega : V)) :
    value (unaryStepGraph step n) (kpair i z) = step i z := by
  unfold unaryStepGraph
  rw [value_boundedGraph (kpair_mem_prod.mpr ⟨hi, hz⟩) (by
    rw [pairFirst_kpair, pairSecond_kpair]
    exact hstep i (omega_transitive n i hn hi) z hz), pairFirst_kpair, pairSecond_kpair]

private noncomputable def unaryIndexFold (step : V → V → V) (n : V) : V :=
  finiteFold omega (unaryStepGraph step n) empty n

private theorem unaryIndexFold_mem {step : V → V → V} {n : V}
    (hn : n ∈ˢ (omega : V))
    (hstep : ∀ i, i ∈ˢ (omega : V) → ∀ z, z ∈ˢ (omega : V) → step i z ∈ˢ (omega : V)) :
    unaryIndexFold step n ∈ˢ (omega : V) :=
  finiteFold_mem hn empty_mem_omega (unaryStepGraph_function hn hstep)

private theorem unaryIndexFold_zero (step : V → V → V) : unaryIndexFold step empty = empty := by
  apply finiteFold_zero empty_mem_omega
  apply boundedGraph_isFunctionFrom
  intro p hp
  obtain ⟨i, hi, _, _, _⟩ := mem_prod.mp hp
  exact (not_mem_empty i hi).elim

private theorem unaryIndexFold_succ {step : V → V → V} {n : V} (hn : n ∈ˢ (omega : V))
    (hstep : ∀ i, i ∈ˢ (omega : V) → ∀ z, z ∈ˢ (omega : V) → step i z ∈ˢ (omega : V)) :
    unaryIndexFold step (vsucc n) = step n (unaryIndexFold step n) := by
  unfold unaryIndexFold
  rw [finiteFold_succ hn empty_mem_omega (unaryStepGraph_function hn hstep)
    (unaryStepGraph_function (vsucc_mem_omega hn) hstep) (by
      intro i hi z hz
      rw [unaryStepGraph_value hn hstep hi hz, unaryStepGraph_value (vsucc_mem_omega hn) hstep
        (mem_vsucc.mpr (Or.inl hi)) hz])]
  exact unaryStepGraph_value (vsucc_mem_omega hn) hstep (self_mem_vsucc n)
    (unaryIndexFold_mem hn hstep)

private theorem increasingNatural_mono (L : V → V)
    (hL : ∀ i, i ∈ˢ (omega : V) → L i ∈ˢ (omega : V))
    (hstep : ∀ i, i ∈ˢ (omega : V) → L i ∈ˢ L (vsucc i))
    {m n : V} (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V))
    (hmn : m ⊆ˢ n) : L m ⊆ˢ L n := by
  refine natural_induction (fun n => m ⊆ˢ n → L m ⊆ˢ L n) ?_ ?_ hn hmn
  · intro h
    have he : m = empty := eq_empty (fun x hx => not_mem_empty x (h x hx))
    rw [he]
    exact Subset.refl _
  · intro n hn ih h
    rcases ((ordinal_natural hm).subset_iff (ordinal_natural hn).succ).mp h with he | hmem
    · rw [he]
      exact Subset.refl _
    · have hmn : m ⊆ˢ n := by
        rcases mem_vsucc.mp hmem with hlt | rfl
        · exact (ordinal_natural hn).subset_of_mem hlt
        · exact Subset.refl _
      exact (ih hmn).trans ((ordinal_natural (hL _ (vsucc_mem_omega hn))).subset_of_mem (hstep n hn))

private theorem increasingNatural_lower (L : V → V)
    (hL : ∀ i, i ∈ˢ (omega : V) → L i ∈ˢ (omega : V))
    (hstep : ∀ i, i ∈ˢ (omega : V) → L i ∈ˢ L (vsucc i))
    {n : V} (hn : n ∈ˢ (omega : V)) : n ⊆ˢ L n := by
  refine natural_induction (fun n => n ⊆ˢ L n) (empty_subset _) ?_ hn
  intro n hn ih
  have hO := ordinal_natural (hL _ (vsucc_mem_omega hn))
  have hsub := hO.succ_subset_iff.mpr (hstep n hn)
  have hsucc : vsucc n ⊆ˢ vsucc (L n) := by
    intro i hi
    rcases mem_vsucc.mp hi with hi | he
    · exact mem_vsucc.mpr (Or.inl (ih i hi))
    · rw [he]
      rcases ((ordinal_natural hn).subset_iff (ordinal_natural (hL n hn))).mp ih with he | he
      · exact mem_vsucc.mpr (Or.inr he)
      · exact mem_vsucc.mpr (Or.inl he)
  exact hsucc.trans hsub

private theorem increasingNatural_interval (L : V → V) (hz : L empty = empty)
    (hL : ∀ i, i ∈ˢ (omega : V) → L i ∈ˢ (omega : V))
    (hstep : ∀ i, i ∈ˢ (omega : V) → L i ∈ˢ L (vsucc i))
    {m : V} (hm : m ∈ˢ (omega : V)) :
    ∃ n, n ∈ˢ (omega : V) ∧ L n ⊆ˢ m ∧ m ∈ˢ L (vsucc n) := by
  refine natural_induction (fun m => ∃ n, n ∈ˢ (omega : V) ∧
    L n ⊆ˢ m ∧ m ∈ˢ L (vsucc n)) ?_ ?_ hm
  · refine ⟨empty, empty_mem_omega, ?_, ?_⟩
    · rw [hz]
      exact Subset.refl _
    · have h := hstep empty empty_mem_omega
      rw [hz] at h
      exact h
  · rintro m hm ⟨n, hn, hlo, hhi⟩
    have hO := ordinal_natural (hL _ (vsucc_mem_omega hn))
    rcases ((ordinal_natural hm).succ.subset_iff hO).mp (hO.succ_subset_iff.mpr hhi) with he | hlt
    · exact ⟨vsucc n, vsucc_mem_omega hn, he.symm ▸ Subset.refl _,
        he.symm ▸ hstep _ (vsucc_mem_omega hn)⟩
    · exact ⟨n, hn, hlo.trans (fun i hi => mem_vsucc.mpr (Or.inl hi)), hlt⟩

/-- **Source:** Jech, Chapter 4, equation (4.10), p.44.
**Definition:** The offset is the final state after adding each preceding entry and taking its successor.
**Rationale:** Each block consists of the entry's number of zeros and a separator.
**Formalization:** The history has state space omega and indexes the actual finite ordinal. -/
noncomputable def ordinalUnaryOffset (a : V → V) (n : V) : V :=
  unaryIndexFold (fun i z => vsucc (ordinalAdd z (a i))) n

private theorem unaryOffset_step_mem {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) :
    ∀ i, i ∈ˢ (omega : V) → ∀ z, z ∈ˢ (omega : V) →
      vsucc (ordinalAdd z (a i)) ∈ˢ (omega : V) :=
  fun i hi _ hz => vsucc_mem_omega (ordinalAdd_mem_omega hz (ha i hi))

/-- **Source:** Jech, Chapter 4, equation (4.10), p.44.
**Statement:** Each finite unary offset is a natural ordinal.
**Proof:** The state and input entry are natural, so their sum and its successor are natural.
**Formalization:** Uses the bounded history's range membership. -/
theorem ordinalUnaryOffset_mem {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {n : V} (hn : n ∈ˢ omega) :
    ordinalUnaryOffset a n ∈ˢ (omega : V) :=
  unaryIndexFold_mem hn (unaryOffset_step_mem ha)

/-- **Source:** Jech, Chapter 4, equation (4.10), p.44.
**Statement:** The offset of the empty prefix is zero.
**Proof:** The empty finite history ends at its initial state.
**Formalization:** Both the index and the offset are the empty set. -/
theorem ordinalUnaryOffset_zero (a : V → V) : ordinalUnaryOffset a empty = empty :=
  unaryIndexFold_zero _

/-- **Source:** Jech, Chapter 4, equation (4.10), p.44.
**Statement:** The successor offset adds the next digit and one separator.
**Proof:** Apply the final update of the finite history.
**Formalization:** Addition and successor are operations on internal ordinals. -/
theorem ordinalUnaryOffset_succ {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {n : V} (hn : n ∈ˢ omega) :
    ordinalUnaryOffset a (vsucc n) = vsucc (ordinalAdd (ordinalUnaryOffset a n) (a n)) :=
  unaryIndexFold_succ hn (unaryOffset_step_mem ha)

private theorem ordinalUnaryOffset_step {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {n : V} (hn : n ∈ˢ omega) :
    ordinalUnaryOffset a n ∈ˢ ordinalUnaryOffset a (vsucc n) := by
  rw [ordinalUnaryOffset_succ ha hn]
  have ho := ordinal_natural (ordinalUnaryOffset_mem ha hn)
  have hd := ordinal_natural (ha n hn)
  exact (ordinal_add ho hd).succ.succ_subset_iff.mp (by
    intro x hx
    rcases mem_vsucc.mp hx with hx | rfl
    · exact mem_vsucc.mpr (Or.inl (ordinalAdd_left_subset ho hd x hx))
    · rcases (ho.subset_iff (ordinal_add ho hd)).mp (ordinalAdd_left_subset ho hd) with h | h
      · exact mem_vsucc.mpr (Or.inr h)
      · exact mem_vsucc.mpr (Or.inl h))

/-- **Source:** Jech, Chapter 4, unary block boundaries for equation (4.10), p.44.
**Statement:** A longer input prefix has an offset at least as large.
**Proof:** Each finite history update strictly increases the state.
**Formalization:** Both non-strict comparisons are inclusion of natural ordinals. -/
theorem ordinalUnaryOffset_mono {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {m n : V}
    (hm : m ∈ˢ omega) (hn : n ∈ˢ omega) (h : m ⊆ˢ n) :
    ordinalUnaryOffset a m ⊆ˢ ordinalUnaryOffset a n :=
  increasingNatural_mono _ (fun _ hi => ordinalUnaryOffset_mem ha hi)
    (fun _ hi => ordinalUnaryOffset_step ha hi) hm hn h

/-- **Source:** Jech, Chapter 4, unary block boundaries for equation (4.10), p.44.
**Statement:** The cumulative length is at least the number of input entries.
**Proof:** Each internal successor stage increases the offset strictly.
**Formalization:** The lower bound is inclusion of natural ordinals. -/
theorem ordinalUnaryOffset_lower {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {n : V}
    (hn : n ∈ˢ omega) : n ⊆ˢ ordinalUnaryOffset a n :=
  increasingNatural_lower _ (fun _ hi => ordinalUnaryOffset_mem ha hi)
    (fun _ hi => ordinalUnaryOffset_step ha hi) hn

private theorem ordinalUnaryOffset_interval {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {m : V} (hm : m ∈ˢ omega) :
    ∃ n, n ∈ˢ (omega : V) ∧ ordinalUnaryOffset a n ⊆ˢ m ∧
      m ∈ˢ ordinalUnaryOffset a (vsucc n) :=
  increasingNatural_interval _ (ordinalUnaryOffset_zero a)
    (fun _ hi => ordinalUnaryOffset_mem ha hi) (fun _ hi => ordinalUnaryOffset_step ha hi) hm

/-- **Source:** Jech, Chapter 4, unary separator positions for equation (4.10), p.44.
**Definition:** A separator is the offset at a natural stage plus its digit.
**Rationale:** This is the position immediately following the block's zeros.
**Formalization:** The existential stage belongs to omega. -/
def OrdinalUnaryPosition (a : V → V) (m : V) : Prop :=
  ∃ n, n ∈ˢ (omega : V) ∧ m = ordinalAdd (ordinalUnaryOffset a n) (a n)

/-- **Source:** Jech, Chapter 4, unary separator positions for equation (4.10), p.44.
**Statement:** A separator position belongs to omega.
**Proof:** It is a sum of a natural offset and a natural digit.
**Formalization:** This bounds all marked positions by the actual index set. -/
theorem ordinalUnaryPosition_mem {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {m : V} :
    OrdinalUnaryPosition a m → m ∈ˢ (omega : V) := by
  rintro ⟨n, hn, rfl⟩
  exact ordinalAdd_mem_omega (ordinalUnaryOffset_mem ha hn) (ha n hn)

private theorem ordinalUnaryPosition_in_block {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {n m : V}
    (hn : n ∈ˢ (omega : V)) (hlo : ordinalUnaryOffset a n ⊆ˢ m)
    (hhi : m ∈ˢ ordinalUnaryOffset a (vsucc n)) :
    OrdinalUnaryPosition a m ↔ m = ordinalAdd (ordinalUnaryOffset a n) (a n) := by
  constructor
  · rintro ⟨k, hk, he⟩
    rcases (ordinal_natural hk).trichotomy (ordinal_natural hn) with hkn | hkn | hnk
    · have hm : m ∈ˢ ordinalUnaryOffset a (vsucc k) := by
        rw [ordinalUnaryOffset_succ ha hk, he]
        exact self_mem_vsucc _
      have hb := ordinalUnaryOffset_mono ha (vsucc_mem_omega hk) hn
        ((ordinal_natural hn).succ_subset_iff.mpr hkn)
      exact ((ordinal_natural (ordinalUnaryPosition_mem ha ⟨k, hk, he⟩)).not_mem_self
        (hlo m (hb m hm))).elim
    · exact hkn ▸ he
    · have hb := ordinalUnaryOffset_mono ha (vsucc_mem_omega hn) hk
        ((ordinal_natural hk).succ_subset_iff.mpr hnk)
      have hm := ordinalAdd_left_subset (ordinal_natural (ordinalUnaryOffset_mem ha hk))
        (ordinal_natural (ha k hk))
      exact ((ordinal_natural (ordinalUnaryPosition_mem ha ⟨k, hk, he⟩)).not_mem_self
        (he.symm ▸ hm m (hb m hhi))).elim
  · exact fun he => ⟨n, hn, he⟩

/-- **Source:** Jech, Chapter 4, infinitely many unary separators for equation (4.10), p.44.
**Statement:** Every natural bound has a separator at or above it.
**Proof:** Use the given natural bound as a block index and take that block's separator.
**Formalization:** The lower bound and its witness are internal natural ordinals. -/
theorem ordinalUnaryPosition_unbounded {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {m : V} (hm : m ∈ˢ omega) :
    ∃ k, k ∈ˢ (omega : V) ∧ m ⊆ˢ k ∧ OrdinalUnaryPosition a k := by
  let k := ordinalAdd (ordinalUnaryOffset a m) (a m)
  have hsep : OrdinalUnaryPosition a k := ⟨m, hm, rfl⟩
  exact ⟨k, ordinalUnaryPosition_mem ha hsep, (ordinalUnaryOffset_lower ha hm).trans
    (ordinalAdd_left_subset (ordinal_natural (ordinalUnaryOffset_mem ha hm))
      (ordinal_natural (ha m hm))), hsep⟩

/-- **Source:** Jech, Chapter 4, prefix lengths for equation (4.10), p.44.
**Statement:** Agreement on the input prefix gives equal offsets at its boundary.
**Proof:** Induct through the common input values in the two histories.
**Formalization:** The agreement domain is the internal finite ordinal. -/
theorem ordinalUnaryOffset_congr {a b : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V))
    (hb : ∀ i, i ∈ˢ (omega : V) → b i ∈ˢ (omega : V)) {n : V}
    (hn : n ∈ˢ omega) (h : ∀ i, i ∈ˢ n → a i = b i) :
    ordinalUnaryOffset a n = ordinalUnaryOffset b n := by
  refine natural_induction (fun n => (∀ i, i ∈ˢ n → a i = b i) →
    ordinalUnaryOffset a n = ordinalUnaryOffset b n) ?_ ?_ hn h
  · intro _
    rw [ordinalUnaryOffset_zero, ordinalUnaryOffset_zero]
  · intro n hn ih he
    rw [ordinalUnaryOffset_succ ha hn, ordinalUnaryOffset_succ hb hn,
      ih (fun i hi => he i (mem_vsucc.mpr (Or.inl hi))), he n (self_mem_vsucc n)]

private theorem mem_succ_of_natural_subset {a b : V} (ha : a ∈ˢ (omega : V))
    (hb : b ∈ˢ (omega : V)) (h : a ⊆ˢ b) : a ∈ˢ vsucc b := by
  rcases ((ordinal_natural ha).subset_iff (ordinal_natural hb)).mp h with he | hlt
  · exact mem_vsucc.mpr (Or.inr he)
  · exact mem_vsucc.mpr (Or.inl hlt)

private theorem natural_subset_of_mem_succ {a b : V} (hb : b ∈ˢ (omega : V))
    (h : a ∈ˢ vsucc b) : a ⊆ˢ b := by
  rcases mem_vsucc.mp h with hlt | rfl
  · exact (ordinal_natural hb).subset_of_mem hlt
  · exact Subset.refl _

private theorem ordinalUnaryNext_exists {P : V → Prop} {k : V}
    (h : ∃ m, m ∈ˢ (omega : V) ∧ k ⊆ˢ m ∧ P m) :
    ∃ r, r ∈ˢ (omega : V) ∧ k ⊆ˢ r ∧ P r ∧
      ∀ m, m ∈ˢ (omega : V) → k ⊆ˢ m → P m → r ⊆ˢ m := by
  obtain ⟨r, ⟨hr, hlo, hp⟩, hmin⟩ := ordinal_class_least
    (fun m => m ∈ˢ (omega : V) ∧ k ⊆ˢ m ∧ P m)
    (fun m hm => ordinal_natural hm.1) h
  refine ⟨r, hr, hlo, hp, fun m hm hkm hP => ?_⟩
  rcases hmin m ⟨hm, hkm, hP⟩ with rfl | hlt
  · exact Subset.refl _
  · exact (ordinal_natural hm).subset_of_mem hlt

/-- **Source:** Jech, Chapter 4, least eligible unary separator for equation (4.10), p.44.
**Definition:** Choose the least marked internal natural at or after the given position, with the starting position as fallback.
**Rationale:** The least mark ends the next zero run.
**Formalization:** Eligibility and leastness use only the internal natural order. -/
noncomputable def ordinalUnaryNext (P : V → Prop) (k : V) : V := by
  classical
  exact if h : ∃ m, m ∈ˢ (omega : V) ∧ k ⊆ˢ m ∧ P m then
    Classical.choose (ordinalUnaryNext_exists h) else k

/-- **Source:** Jech, Chapter 4, least eligible unary separator for equation (4.10), p.44.
**Statement:** If an eligible mark exists, the selected natural is marked, is eligible, and is at most every eligible mark.
**Proof:** Apply leastness of the nonempty class of eligible natural ordinals.
**Formalization:** All marks considered in the bound belong to omega. -/
theorem ordinalUnaryNext_spec {P : V → Prop} {k : V}
    (h : ∃ m, m ∈ˢ (omega : V) ∧ k ⊆ˢ m ∧ P m) :
    ordinalUnaryNext P k ∈ˢ (omega : V) ∧ k ⊆ˢ ordinalUnaryNext P k ∧
      P (ordinalUnaryNext P k) ∧
      ∀ m, m ∈ˢ (omega : V) → k ⊆ˢ m → P m → ordinalUnaryNext P k ⊆ˢ m := by
  classical
  rw [ordinalUnaryNext, dite_eq_left h]
  exact Classical.choose_spec (ordinalUnaryNext_exists h)

/-- **Source:** Jech, Chapter 4, least eligible unary separator for equation (4.10), p.44.
**Statement:** With no eligible natural mark, the decoder keeps its current index.
**Proof:** Evaluate the fallback branch of the definition.
**Formalization:** This totalizes the decoder on all binary inputs. -/
theorem ordinalUnaryNext_of_no_mark {P : V → Prop} {k : V}
    (h : ¬ ∃ m, m ∈ˢ (omega : V) ∧ k ⊆ˢ m ∧ P m) : ordinalUnaryNext P k = k := by
  classical
  rw [ordinalUnaryNext, dite_eq_right h]

private theorem ordinalUnaryNext_bounds (P : V → Prop) {k : V} (hk : k ∈ˢ (omega : V)) :
    ordinalUnaryNext P k ∈ˢ (omega : V) ∧ k ⊆ˢ ordinalUnaryNext P k := by
  by_cases h : ∃ m, m ∈ˢ (omega : V) ∧ k ⊆ˢ m ∧ P m
  · exact ⟨(ordinalUnaryNext_spec h).1, (ordinalUnaryNext_spec h).2.1⟩
  · rw [ordinalUnaryNext_of_no_mark h]
    exact ⟨hk, Subset.refl _⟩

private theorem ordinalUnaryNext_encoded {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {n : V} (hn : n ∈ˢ omega) :
    ordinalUnaryNext (OrdinalUnaryPosition a) (ordinalUnaryOffset a n) =
      ordinalAdd (ordinalUnaryOffset a n) (a n) := by
  let m := ordinalAdd (ordinalUnaryOffset a n) (a n)
  have hsep : OrdinalUnaryPosition a m := ⟨n, hn, rfl⟩
  have hm := ordinalUnaryPosition_mem ha hsep
  have hlo := ordinalAdd_left_subset (ordinal_natural (ordinalUnaryOffset_mem ha hn))
    (ordinal_natural (ha n hn))
  have hs := ordinalUnaryNext_spec ⟨m, hm, hlo, hsep⟩
  have hhi : ordinalUnaryNext (OrdinalUnaryPosition a) (ordinalUnaryOffset a n) ∈ˢ vsucc m :=
    mem_succ_of_natural_subset hs.1 hm (hs.2.2.2 m hm hlo hsep)
  rw [← ordinalUnaryOffset_succ ha hn] at hhi
  exact (ordinalUnaryPosition_in_block ha hn hs.2.1 hhi).mp hs.2.2.1

/-- **Source:** Jech, Chapter 4, successive unary decoding starts for equation (4.10), p.44.
**Definition:** Begin decoding at zero and advance to the successor of each selected separator.
**Rationale:** Every restart follows the last completed unary block.
**Formalization:** The starting position is the last state of a finite internal history. -/
noncomputable def ordinalUnaryStart (P : V → Prop) (n : V) : V :=
  unaryIndexFold (fun _ z => vsucc (ordinalUnaryNext P z)) n

/-- **Source:** Jech, Chapter 4, successive unary decoding starts for equation (4.10), p.44.
**Statement:** Every finite decoding stage begins at a natural position.
**Proof:** Each separator and its successor belong to omega.
**Formalization:** The output is a state of the bounded history. -/
theorem ordinalUnaryStart_mem (P : V → Prop) {n : V} (hn : n ∈ˢ (omega : V)) :
    ordinalUnaryStart P n ∈ˢ (omega : V) :=
  unaryIndexFold_mem hn (fun _ _ _ hz => vsucc_mem_omega (ordinalUnaryNext_bounds P hz).1)

/-- **Source:** Jech, Chapter 4, successive unary decoding starts for equation (4.10), p.44.
**Statement:** The first decoding stage begins at zero.
**Proof:** The empty history returns its initial state.
**Formalization:** The initial state is the internal zero ordinal. -/
theorem ordinalUnaryStart_zero (P : V → Prop) : ordinalUnaryStart P empty = empty :=
  unaryIndexFold_zero _

/-- **Source:** Jech, Chapter 4, successive unary decoding starts for equation (4.10), p.44.
**Statement:** The next decoding stage starts immediately after the chosen separator.
**Proof:** Evaluate the successor step of the finite history.
**Formalization:** The stage and separator are finite ordinals. -/
theorem ordinalUnaryStart_succ (P : V → Prop) {n : V} (hn : n ∈ˢ (omega : V)) :
    ordinalUnaryStart P (vsucc n) = vsucc (ordinalUnaryNext P (ordinalUnaryStart P n)) :=
  unaryIndexFold_succ hn (fun _ _ _ hz => vsucc_mem_omega (ordinalUnaryNext_bounds P hz).1)

private theorem ordinalUnaryStart_step (P : V → Prop) {n : V} (hn : n ∈ˢ (omega : V)) :
    ordinalUnaryStart P n ∈ˢ ordinalUnaryStart P (vsucc n) := by
  rw [ordinalUnaryStart_succ P hn]
  have h := ordinalUnaryNext_bounds P (ordinalUnaryStart_mem P hn)
  exact mem_succ_of_natural_subset (ordinalUnaryStart_mem P hn) h.1 h.2

private theorem ordinalUnaryRemainder_exists {a b : V} (ha : a ∈ˢ (omega : V))
    (hb : b ∈ˢ (omega : V)) (hab : a ⊆ˢ b) :
    ∃ d, d ∈ˢ (omega : V) ∧ ordinalAdd a d = b := by
  obtain ⟨d, hd, he, _⟩ := ordinalAdd_remainder (ordinal_natural ha) (ordinal_natural hb) hab
  have hs : d ⊆ˢ b := he ▸ ordinalAdd_right_subset (ordinal_natural ha) hd
  rcases (hd.subset_iff (ordinal_natural hb)).mp hs with heq | hlt
  · exact ⟨d, heq.symm ▸ hb, he⟩
  · exact ⟨d, omega_transitive b d hb hlt, he⟩

private theorem ordinalUnaryRun_exists (P : V → Prop) {n : V} (hn : n ∈ˢ (omega : V)) :
    ∃ d, d ∈ˢ (omega : V) ∧
      ordinalAdd (ordinalUnaryStart P n) d = ordinalUnaryNext P (ordinalUnaryStart P n) := by
  have hs := ordinalUnaryStart_mem P hn
  have h := ordinalUnaryNext_bounds P hs
  exact ordinalUnaryRemainder_exists hs h.1 h.2

/-- **Source:** Jech, Chapter 4, decoded unary run lengths for equation (4.10), p.44.
**Definition:** The run is the natural remainder from its starting position to its separator.
**Rationale:** Adding the number of zeros to the starting position reaches that separator.
**Formalization:** The remainder is the unique internal natural satisfying the addition equation. -/
noncomputable def ordinalUnaryRun (P : V → Prop) (n : V) : V := by
  classical
  exact if hn : n ∈ˢ (omega : V) then Classical.choose (ordinalUnaryRun_exists P hn) else empty

/-- **Source:** Jech, Chapter 4, decoded unary run lengths for equation (4.10), p.44.
**Statement:** A decoded run is a natural and its length added to its start gives its separator.
**Proof:** Use the exact remainder chosen from the ordinal addition theorem.
**Formalization:** Both the range bound and the addition use internal natural ordinals. -/
theorem ordinalUnaryRun_spec (P : V → Prop) {n : V} (hn : n ∈ˢ (omega : V)) :
    ordinalUnaryRun P n ∈ˢ (omega : V) ∧
      ordinalAdd (ordinalUnaryStart P n) (ordinalUnaryRun P n) =
        ordinalUnaryNext P (ordinalUnaryStart P n) := by
  classical
  rw [ordinalUnaryRun, dite_eq_left hn]
  exact Classical.choose_spec (ordinalUnaryRun_exists P hn)

private theorem ordinalUnaryOffset_decode (P : V → Prop) {n : V} (hn : n ∈ˢ (omega : V)) :
    ordinalUnaryOffset (ordinalUnaryRun P) n = ordinalUnaryStart P n := by
  refine natural_induction (fun i => ordinalUnaryOffset (ordinalUnaryRun P) i =
    ordinalUnaryStart P i) ?_ ?_ hn
  · rw [ordinalUnaryOffset_zero, ordinalUnaryStart_zero]
  · intro i hi ih
    rw [ordinalUnaryOffset_succ (fun _ hi => (ordinalUnaryRun_spec P hi).1) hi,
      ih, (ordinalUnaryRun_spec P hi).2, ordinalUnaryStart_succ P hi]

/-- **Source:** Jech, Chapter 4, decoding an encoded input for equation (4.10), p.44.
**Statement:** The decoder recovers each original digit from the encoding's separator predicate.
**Proof:** The starts are the original offsets, and the exact remainders are the original digits.
**Formalization:** Induction and left cancellation take place at internal natural ordinals. -/
theorem ordinalUnaryRun_encode {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) {n : V} (hn : n ∈ˢ omega) :
    ordinalUnaryRun (OrdinalUnaryPosition a) n = a n := by
  have hstart (i : V) (hi : i ∈ˢ (omega : V)) :
      ordinalUnaryStart (OrdinalUnaryPosition a) i = ordinalUnaryOffset a i := by
    refine natural_induction (fun i => ordinalUnaryStart (OrdinalUnaryPosition a) i =
      ordinalUnaryOffset a i) ?_ ?_ hi
    · rw [ordinalUnaryStart_zero, ordinalUnaryOffset_zero]
    · intro j hj ih
      rw [ordinalUnaryStart_succ _ hj, ih, ordinalUnaryNext_encoded ha hj, ordinalUnaryOffset_succ ha hj]
  have h := ordinalUnaryRun_spec (OrdinalUnaryPosition a) hn
  rw [hstart n hn, ordinalUnaryNext_encoded ha hn] at h
  exact ordinalAdd_left_cancel (ordinal_natural (ordinalUnaryOffset_mem ha hn))
    (ordinal_natural h.1) (ordinal_natural (ha n hn)) h.2

/-- **Source:** Jech, Chapter 4, encoding a decoded binary point for equation (4.10), p.44.
**Statement:** If marked positions are unbounded, encoding the decoded runs recovers those positions.
**Proof:** Each separator was an original mark, and any original mark in a given block must equal its least eligible separator.
**Formalization:** The block location and the least mark are internal natural ordinals. -/
theorem ordinalUnaryPosition_decode {P : V → Prop}
    (hP : ∀ k, k ∈ˢ (omega : V) → ∃ m, m ∈ˢ (omega : V) ∧ k ⊆ˢ m ∧ P m)
    {m : V} (hm : m ∈ˢ omega) : OrdinalUnaryPosition (ordinalUnaryRun P) m ↔ P m := by
  constructor
  · rintro ⟨n, hn, he⟩
    rw [ordinalUnaryOffset_decode P hn, (ordinalUnaryRun_spec P hn).2] at he
    exact he.symm ▸ (ordinalUnaryNext_spec (hP _ (ordinalUnaryStart_mem P hn))).2.2.1
  · intro hp
    obtain ⟨n, hn, hlo, hhi⟩ := increasingNatural_interval (ordinalUnaryStart P)
      (ordinalUnaryStart_zero P) (fun _ hn => ordinalUnaryStart_mem P hn)
      (fun _ hn => ordinalUnaryStart_step P hn) hm
    have hs := ordinalUnaryNext_spec (hP _ (ordinalUnaryStart_mem P hn))
    rw [ordinalUnaryStart_succ P hn] at hhi
    have he := Subset.antisymm (natural_subset_of_mem_succ hs.1 hhi)
      (hs.2.2.2 m hm hlo hp)
    exact ⟨n, hn, he.trans (by
      rw [ordinalUnaryOffset_decode P hn, (ordinalUnaryRun_spec P hn).2])⟩

private theorem ordinalUnaryNext_congr {P Q : V → Prop} {k : V}
    (hP : ∃ m, m ∈ˢ (omega : V) ∧ k ⊆ˢ m ∧ P m)
    (h : ∀ m, m ∈ˢ (omega : V) → m ⊆ˢ ordinalUnaryNext P k → (P m ↔ Q m)) :
    ordinalUnaryNext P k = ordinalUnaryNext Q k := by
  have hp := ordinalUnaryNext_spec hP
  have hpq : Q (ordinalUnaryNext P k) := (h _ hp.1 (Subset.refl _)).mp hp.2.2.1
  have hq := ordinalUnaryNext_spec ⟨ordinalUnaryNext P k, hp.1, hp.2.1, hpq⟩
  have hqp := hq.2.2.2 _ hp.1 hp.2.1 hpq
  exact Subset.antisymm (hp.2.2.2 _ hq.1 hq.2.1 ((h _ hq.1 hqp).mpr hq.2.2.1)) hqp

/-- **Source:** Jech, Chapter 4, cylinder correspondence for equation (4.10), p.44.
**Statement:** Two input graphs agree on a finite prefix exactly when their separator predicates agree through its complete encoded blocks.
**Proof:** Agreement of digits aligns the block boundaries. Conversely, agreement through the next full block identifies the least next separator and its exact run length.
**Formalization:** Prefixes are bounded by their actual internal domains. -/
theorem ordinalUnaryPrefix_iff {a b : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V))
    (hb : ∀ i, i ∈ˢ (omega : V) → b i ∈ˢ (omega : V)) {N : V} (hN : N ∈ˢ omega) :
    (∀ i, i ∈ˢ N → a i = b i) ↔
      ∀ m, m ∈ˢ ordinalUnaryOffset a N → (OrdinalUnaryPosition a m ↔ OrdinalUnaryPosition b m) := by
  constructor
  · intro h m hm
    have hmω := omega_transitive _ m (ordinalUnaryOffset_mem ha hN) hm
    obtain ⟨n, hn, hlo, hhi⟩ := ordinalUnaryOffset_interval ha hmω
    have hnN : n ∈ˢ N := by
      rcases (ordinal_natural hn).trichotomy (ordinal_natural hN) with hlt | he | hlt
      · exact hlt
      · exact ((ordinal_natural hmω).not_mem_self (hlo m (he.symm ▸ hm))).elim
      · have hmono := ordinalUnaryOffset_mono ha hN hn ((ordinal_natural hn).subset_of_mem hlt)
        exact ((ordinal_natural hmω).not_mem_self (hlo m (hmono m hm))).elim
    have hNn := (ordinal_natural hN).succ_subset_iff.mpr hnN
    have hstart := ordinalUnaryOffset_congr ha hb hn
      (fun i hi => h i ((ordinal_natural hN).1 n i hnN hi))
    have hend := ordinalUnaryOffset_congr ha hb (vsucc_mem_omega hn) (fun i hi => h i (hNn i hi))
    rw [ordinalUnaryPosition_in_block ha hn hlo hhi,
      ordinalUnaryPosition_in_block hb hn (hstart ▸ hlo) (hend ▸ hhi), hstart, h n hnN]
  · refine natural_induction (fun N => (∀ m, m ∈ˢ ordinalUnaryOffset a N →
      (OrdinalUnaryPosition a m ↔ OrdinalUnaryPosition b m)) → ∀ i, i ∈ˢ N → a i = b i) ?_ ?_ hN
    · intro _ i hi
      exact (not_mem_empty i hi).elim
    · intro N hN ih h
      have hN' := vsucc_mem_omega hN
      have hle := ordinalUnaryOffset_mono ha hN hN' (fun i hi => mem_vsucc.mpr (Or.inl hi))
      have hold := ih (fun m hm => h m (hle m hm))
      have hstart := ordinalUnaryOffset_congr ha hb hN hold
      have he := ordinalUnaryNext_congr
        (ordinalUnaryPosition_unbounded ha (ordinalUnaryOffset_mem ha hN)) (Q := OrdinalUnaryPosition b)
        (by
          intro m hm hbound
          rw [ordinalUnaryNext_encoded ha hN] at hbound
          apply h m
          rw [ordinalUnaryOffset_succ ha hN]
          exact mem_succ_of_natural_subset hm
            (ordinalAdd_mem_omega (ordinalUnaryOffset_mem ha hN) (ha N hN)) hbound)
      rw [ordinalUnaryNext_encoded ha hN, hstart, ordinalUnaryNext_encoded hb hN] at he
      have hlast := ordinalAdd_left_cancel (ordinal_natural (ordinalUnaryOffset_mem hb hN))
        (ordinal_natural (ha N hN)) (ordinal_natural (hb N hN)) he
      intro i hi
      rcases mem_vsucc.mp hi with hi | rfl
      · exact hold i hi
      · exact hlast

end Jech.Chapter04
