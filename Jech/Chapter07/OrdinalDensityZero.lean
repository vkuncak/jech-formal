import Jech.Chapter07.OrdinalDensityCounts
import Jech.Chapter04.RealOrdinalNaturalGraphs
import Jech.Chapter04.RationalOrdinalOrderOperations
import Jech.Chapter04.RealOrdinalAdditiveLaws

/-!
# Density zero in the ordinal rational field

Each proportion is the quotient of two internal ordinal numerals in the
rational field. The limit test quantifies over positive fractions and
ordinal tails. The defining predicates and closure proofs keep both
sorts of witnesses inside their actual set carriers.
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

local notation "Q" => (rationalOrdinalSet : V)
local notation "z" => rationalOrdinalZero
local notation "o" => rationalOrdinalOne
local notation "add" => rationalOrdinalAdd
local notation "mul" => rationalOrdinalMul
local notation "inv" => rationalOrdinalInv
local notation "lt" => RationalOrdinalLT

/-- **Source:** Jech, Chapter 7, density-zero example, p. 74.
**Definition:** The internal proportion is the fraction of the initial segment occupied by the set.
**Rationale:** Its numerator is the ordinal cardinality of the intersection.
**Formalization:** Both operands embed into the reduced ordinal rational field. -/
noncomputable def ordinalDensityRatio (A n : V) : V :=
  mul (rationalOrdinalNat (ordinalInitialCount A n)) (inv (rationalOrdinalNat n))

/-- **Source:** Jech, Chapter 7, density-zero example, p. 74.
**Statement:** Every ordinal-indexed density proportion lies in the ordinal rational carrier.
**Proof:** The finite count and the index are ordinal naturals; the rational operations are closed.
**Formalization:** The convention for reciprocal at zero totalizes the sequence. -/
theorem ordinalDensityRatio_mem (A : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    ordinalDensityRatio A n ∈ˢ Q :=
  rationalOrdinalMul_mem (rationalOrdinalNat_mem (ordinalInitialCount_spec A hn).1)
    (rationalOrdinalInv_mem (rationalOrdinalNat_mem hn))

/-- **Source:** Jech, Chapter 7, density-zero sequence, p. 74.
**Definition:** The density sequence sends a finite ordinal to the principal cut
of its ordinal density ratio.
**Rationale:** The ratio sequence has its values in the constructed real line.
**Formalization:** The graph is separated from the product of omega and the ordinal real carrier. -/
noncomputable def ordinalDensitySequence (A : V) : V :=
  boundedGraph omega realOrdinalSet (fun n => rationalOrdinalReal (ordinalDensityRatio A n))

/-- **Source:** Jech, Chapter 7, density-zero sequence, p. 74.
**Statement:** The ordinal density sequence is a real-valued function with domain omega.
**Proof:** Each ratio is a reduced rational and each principal cut is a real.
**Formalization:** The domain and range bounds concern the graph in `V`. -/
theorem ordinalDensitySequence_function (A : V) :
    IsFunctionFrom (ordinalDensitySequence A) omega realOrdinalSet :=
  boundedGraph_isFunctionFrom (fun _ hn => rationalOrdinalReal_mem (ordinalDensityRatio_mem A hn))

/-- **Source:** Jech, Chapter 7, density-zero sequence, p. 74.
**Statement:** Evaluating the density sequence gives the principal cut of the ratio at that index.
**Proof:** Evaluate the bounded graph at a member of its domain.
**Formalization:** The index, ratio, and cut are all internal sets. -/
theorem ordinalDensitySequence_value (A : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    value (ordinalDensitySequence A) n = rationalOrdinalReal (ordinalDensityRatio A n) :=
  value_boundedGraph hn (rationalOrdinalReal_mem (ordinalDensityRatio_mem A hn))

private theorem ratNat_add {a : V} (ha : a ∈ˢ (omega : V)) {b : V} (hb : b ∈ˢ (omega : V)) :
    rationalOrdinalNat (ordinalAdd a b) = add (rationalOrdinalNat a) (rationalOrdinalNat b) := by
  refine natural_induction (fun b => rationalOrdinalNat (ordinalAdd a b) =
    add (rationalOrdinalNat a) (rationalOrdinalNat b)) ?_ ?_ hb
  · rw [ordinalAdd_zero]
    exact (rationalOrdinalAdd_zero (rationalOrdinalNat_mem ha)).symm
  · intro m hm ih
    rw [ordinalAdd_succ a (ordinal_natural hm), rationalOrdinalNat_succ (ordinalAdd_mem_omega ha hm), ih,
      rationalOrdinalNat_succ hm]
    exact rationalOrdinalAdd_assoc (rationalOrdinalNat_mem ha)
      (rationalOrdinalNat_mem hm) rationalOrdinalOne_mem

private theorem ordinalNat_pos {n : V} (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) :
    lt z (rationalOrdinalNat n) :=
  (rationalOrdinalNat_order_iff empty_mem_omega hn).mpr ((ordinal_natural hn).zero_mem_iff.mpr hn0)

private theorem ordinalNat_le {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V))
    (h : a ⊆ˢ b) : rationalOrdinalNat a = rationalOrdinalNat b ∨ lt (rationalOrdinalNat a) (rationalOrdinalNat b) :=
  (((ordinal_natural ha).subset_iff (ordinal_natural hb)).mp h).imp
    (congrArg rationalOrdinalNat) (rationalOrdinalNat_order_iff ha hb).mpr

private theorem sum_lt_sum {a b c d : V} (ha : a ∈ˢ Q) (hb : b ∈ˢ Q)
    (hc : c ∈ˢ Q) (hd : d ∈ˢ Q) (hab : lt a b) (hcd : lt c d) : lt (add a c) (add b d) := by
  let hQ := rationalOrdinalNativeOrderedField (V := V)
  have h := hQ.add_lt_add_left ha hb hc hab
  rw [hQ.add_comm hc ha, hQ.add_comm hc hb] at h
  exact hQ.trans (hQ.add_closed ha hc) (hQ.add_closed hb hc) (hQ.add_closed hb hd) h
    (hQ.add_lt_add_left hc hd hb hcd)

private theorem ratio_le_of_count_le {A B n : V} (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty)
    (h : ordinalInitialCount A n ⊆ˢ ordinalInitialCount B n) :
    ordinalDensityRatio A n = ordinalDensityRatio B n ∨ lt (ordinalDensityRatio A n) (ordinalDensityRatio B n) := by
  let d := inv (rationalOrdinalNat n)
  have hd := rationalOrdinalInv_mem (rationalOrdinalNat_mem hn)
  have hd0 := rationalOrdinalInv_pos (rationalOrdinalNat_mem hn) (ordinalNat_pos hn hn0)
  have ha := (ordinalInitialCount_spec A hn).1
  have hb := (ordinalInitialCount_spec B hn).1
  exact (ordinalNat_le ha hb h).imp (congrArg (fun x => mul x d))
    (rationalOrdinalMul_lt_mul_right_iff (rationalOrdinalNat_mem ha) (rationalOrdinalNat_mem hb) hd hd0).mpr

/-- **Source:** Jech, Chapter 7, density-zero example, p. 74.
**Definition:** A set has ordinal density zero when every positive ordinal
rational tolerance bounds all proportions beyond some positive ordinal index.
**Rationale:** This expresses the limit using the internal natural and rational orders.
**Formalization:** All tolerance and threshold witnesses are members of sets in `V`. -/
def HasOrdinalDensityZero (A : V) : Prop :=
  A ⊆ˢ omega ∧ ∀ e : V, e ∈ˢ Q → lt z e → ∃ N : V, N ∈ˢ omega ∧ N ≠ empty ∧
    ∀ n : V, n ∈ˢ omega → N ⊆ˢ n → lt (ordinalDensityRatio A n) e

/-- **Source:** Jech, Chapter 7, empty member of the density-zero ideal, p. 74.
**Statement:** The empty set satisfies the ordinal density-zero condition.
**Proof:** Its ordinal numerator is zero at every finite index.
**Formalization:** The first successor of zero can serve as the threshold. -/
theorem empty_hasOrdinalDensityZero : HasOrdinalDensityZero (empty : V) := by
  refine ⟨empty_subset _, fun e he he0 => ⟨vsucc empty, vsucc_mem_omega empty_mem_omega,
    vsucc_ne_empty empty, ?_⟩⟩
  intro n hn _
  have hd := rationalOrdinalInv_mem (rationalOrdinalNat_mem hn)
  rw [ordinalDensityRatio, ordinalInitialCount_empty hn]
  change lt (mul z (inv (rationalOrdinalNat n))) e
  rw [rationalOrdinalMul_comm rationalOrdinalZero_mem hd, rationalOrdinalMul_zero hd]
  exact he0

/-- **Source:** Jech, Chapter 7, downward closure of the density-zero ideal, p. 74.
**Statement:** Every subset of a set with ordinal density zero has ordinal density zero.
**Proof:** Its count is no larger at any index, so the same tail suffices.
**Formalization:** The quotient comparison uses the positive ordinal rational denominator. -/
theorem HasOrdinalDensityZero.subset {A B : V} (hA : HasOrdinalDensityZero A) (hBA : B ⊆ˢ A) :
    HasOrdinalDensityZero B := by
  refine ⟨hBA.trans hA.1, ?_⟩
  intro e he he0
  obtain ⟨N, hN, hN0, htail⟩ := hA.2 e he he0
  refine ⟨N, hN, hN0, ?_⟩
  intro n hn hNn
  have hn0 : n ≠ empty := by
    intro h
    exact hN0 (Subset.antisymm (h ▸ hNn) (empty_subset _))
  rcases ratio_le_of_count_le hn hn0 (ordinalInitialCount_mono hBA hn) with h | h
  · rw [h]
    exact htail n hn hNn
  · exact rationalOrdinalLT_linearOrder.trans (ordinalDensityRatio_mem _ hn)
      (ordinalDensityRatio_mem _ hn) he h (htail n hn hNn)

private theorem ratio_union_le (A B : V) {n : V} (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) :
    ordinalDensityRatio (binUnion A B) n = add (ordinalDensityRatio A n) (ordinalDensityRatio B n) ∨
      lt (ordinalDensityRatio (binUnion A B) n) (add (ordinalDensityRatio A n) (ordinalDensityRatio B n)) := by
  let hQ := rationalOrdinalNativeOrderedField (V := V)
  let d := inv (rationalOrdinalNat n)
  have hd := hQ.inv_closed (rationalOrdinalNat_mem hn)
  have hd0 := rationalOrdinalInv_pos (rationalOrdinalNat_mem hn) (ordinalNat_pos hn hn0)
  have ha := (ordinalInitialCount_spec A hn).1
  have hb := (ordinalInitialCount_spec B hn).1
  have hu := (ordinalInitialCount_spec (binUnion A B) hn).1
  let a := rationalOrdinalNat (ordinalInitialCount A n)
  let b := rationalOrdinalNat (ordinalInitialCount B n)
  let c := rationalOrdinalNat (ordinalInitialCount (binUnion A B) n)
  have ha' : a ∈ˢ Q := rationalOrdinalNat_mem ha
  have hb' : b ∈ˢ Q := rationalOrdinalNat_mem hb
  have hc : c ∈ˢ Q := rationalOrdinalNat_mem hu
  have h := ordinalNat_le hu (ordinalAdd_mem_omega ha hb) (ordinalInitialCount_union_le A B hn)
  rw [ratNat_add ha hb] at h
  change c = add a b ∨ lt c (add a b) at h
  change mul c d = add (mul a d) (mul b d) ∨ lt (mul c d) (add (mul a d) (mul b d))
  have hsum : mul (add a b) d = add (mul a d) (mul b d) := by
    rw [hQ.mul_comm (hQ.add_closed ha' hb') hd, hQ.mul_add hd ha' hb',
      hQ.mul_comm hd ha', hQ.mul_comm hd hb']
  rw [← hsum]
  exact h.imp (congrArg (fun x => mul x d))
    (rationalOrdinalMul_lt_mul_right_iff hc (hQ.add_closed ha' hb') hd hd0).mpr

/-- **Source:** Jech, Chapter 7, finite-union closure of density zero, p. 74.
**Statement:** The union of two sets with ordinal density zero has ordinal density zero.
**Proof:** Use half the tolerance on each set, then add the bounds past the larger threshold.
**Formalization:** Halving and addition use the ordinal rational field. -/
theorem HasOrdinalDensityZero.binUnion {A B : V} (hA : HasOrdinalDensityZero A) (hB : HasOrdinalDensityZero B) :
    HasOrdinalDensityZero (binUnion A B) := by
  let hQ := rationalOrdinalNativeOrderedField (V := V)
  refine ⟨fun x hx => (mem_binUnion.mp hx).elim (hA.1 x) (hB.1 x), ?_⟩
  intro e he he0
  let two := add (o : V) o
  have ht := hQ.add_closed hQ.one_mem hQ.one_mem
  have ht0 := sum_lt_sum hQ.zero_mem hQ.one_mem hQ.zero_mem hQ.one_mem hQ.zero_lt_one hQ.zero_lt_one
  rw [hQ.add_zero hQ.zero_mem] at ht0
  have hti := hQ.inv_closed ht
  have htne : two ≠ z := fun h => hQ.irrefl hQ.zero_mem (h ▸ ht0)
  have hti0 := rationalOrdinalInv_pos ht ht0
  let half := mul e (inv two)
  have hh := hQ.mul_closed he hti
  have hh0 := hQ.mul_pos he hti he0 hti0
  have htwo : add half half = e := by
    have hquant := hQ.mul_add hh hQ.one_mem hQ.one_mem
    rw [hQ.mul_one hh] at hquant
    change mul half two = add half half at hquant
    rw [← hquant]
    change mul (mul e (inv two)) two = e
    rw [hQ.mul_assoc he hti ht, hQ.mul_comm hti ht, hQ.mul_inv_cancel ht htne, hQ.mul_one he]
  obtain ⟨N, hN, hN0, hNA⟩ := hA.2 half hh hh0
  obtain ⟨M, hM, hM0, hMB⟩ := hB.2 half hh hh0
  have hcompare : ∃ K : V, K ∈ˢ omega ∧ K ≠ empty ∧ N ⊆ˢ K ∧ M ⊆ˢ K := by
    rcases (ordinal_natural hN).trichotomy (ordinal_natural hM) with h | rfl | h
    · exact ⟨M, hM, hM0, fun x hx => (ordinal_natural hM).1 N x h hx, Subset.refl _⟩
    · exact ⟨N, hN, hN0, Subset.refl _, Subset.refl _⟩
    · exact ⟨N, hN, hN0, Subset.refl _, fun x hx => (ordinal_natural hN).1 M x h hx⟩
  obtain ⟨K, hK, hK0, hNK, hMK⟩ := hcompare
  refine ⟨K, hK, hK0, ?_⟩
  intro n hn hKn
  have hn0 : n ≠ empty := by
    intro h
    exact hK0 (Subset.antisymm (h ▸ hKn) (empty_subset _))
  have hs := sum_lt_sum (ordinalDensityRatio_mem A hn) hh (ordinalDensityRatio_mem B hn) hh
    (hNA n hn (hNK.trans hKn)) (hMB n hn (hMK.trans hKn))
  rw [htwo] at hs
  rcases ratio_union_le A B hn hn0 with h | h
  · rwa [h]
  · exact hQ.trans (ordinalDensityRatio_mem _ hn)
      (hQ.add_closed (ordinalDensityRatio_mem A hn) (ordinalDensityRatio_mem B hn)) he h hs

/-- **Source:** Jech, Chapter 7, properness of the density-zero ideal, p. 74.
**Statement:** The ordinal density of the whole natural carrier does not tend to zero.
**Proof:** At every positive index the count equals the index and its proportion is one.
**Formalization:** Strict comparison with the internal unit fails at the threshold itself. -/
theorem omega_not_hasOrdinalDensityZero : ¬ HasOrdinalDensityZero (omega : V) := by
  intro h
  let hQ := rationalOrdinalNativeOrderedField (V := V)
  obtain ⟨N, hN, hN0, htail⟩ := h.2 o hQ.one_mem hQ.zero_lt_one
  have hb := htail N hN (Subset.refl _)
  have hnat := rationalOrdinalNat_mem hN
  have hne : rationalOrdinalNat N ≠ z := by
    intro he
    have hpos := ordinalNat_pos hN hN0
    rw [he] at hpos
    exact rationalOrdinalLT_linearOrder.irrefl rationalOrdinalZero_mem hpos
  have hr : ordinalDensityRatio (omega : V) N = o := by
    unfold ordinalDensityRatio
    rw [ordinalInitialCount_omega hN]
    exact rationalOrdinalMul_inv_cancel hnat hne
  rw [hr] at hb
  exact rationalOrdinalLT_linearOrder.irrefl rationalOrdinalOne_mem hb

/-- **Source:** Jech, Chapter 7, density-zero ideal, p. 74.
**Definition:** Form the internal family of natural subsets with ordinal density zero.
**Rationale:** The limit test determines membership in the ideal.
**Formalization:** The family is separated from the power set of omega. -/
noncomputable def ordinalDensityZeroIdeal : V := sep (power omega) HasOrdinalDensityZero

/-- **Source:** Jech, Chapter 7, density-zero ideal, p. 74.
**Statement:** Membership in the ordinal density ideal is exactly the ordinal density-zero test.
**Proof:** The predicate itself bounds all its members by omega.
**Formalization:** This is the membership law of bounded Separation. -/
theorem mem_ordinalDensityZeroIdeal {A : V} : A ∈ˢ (ordinalDensityZeroIdeal : V) ↔ HasOrdinalDensityZero A :=
  ⟨fun h => (mem_sep.mp h).2, fun h => mem_sep.mpr ⟨mem_power.mpr h.1, h⟩⟩

/-- **Source:** Jech, Chapter 7, density-zero ideal, p. 74.
**Statement:** The family of ordinal density-zero sets is a proper ideal on omega.
**Proof:** The ordinal limit test is downward closed, closed under union, and separates the empty set from omega.
**Formalization:** Every counting and limit witness belongs to an internal set. -/
theorem ordinalDensityZeroIdeal_isIdeal : IsIdealOn (ordinalDensityZeroIdeal : V) omega := by
  refine ⟨sep_subset, mem_ordinalDensityZeroIdeal.mpr empty_hasOrdinalDensityZero,
    fun h => omega_not_hasOrdinalDensityZero (mem_ordinalDensityZeroIdeal.mp h), ?_, ?_⟩
  · intro A B hA hB
    exact mem_ordinalDensityZeroIdeal.mpr ((mem_ordinalDensityZeroIdeal.mp hA).binUnion
      (mem_ordinalDensityZeroIdeal.mp hB))
  · intro A B hA hBA
    exact mem_ordinalDensityZeroIdeal.mpr ((mem_ordinalDensityZeroIdeal.mp hA).subset hBA)

end Jech.Chapter07
