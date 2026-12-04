import Jech.Chapter05.FieldGraphFiniteSpans
import Jech.Chapter05.PolynomialGraphArithmetic

/-!
# Dependence of powers in a finite span

A finite spanning sequence gives a bound on how many rows can be
independent. To exhibit a nonzero relation without selecting a basis,
split the rows into two index blocks and eliminate one generator at a
time. A relation in each block cancels all the remaining generators.
Their signed combination also cancels the contribution of the first
generator. The disjoint blocks ensure the relation is nonzero.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def boundedValues (F n : V) (a : V → V) : V :=
  boundedGraph n (FieldGraph.carrier F) a

private abbrev InField (F n : V) (a : V → V) : Prop :=
  ∀ i, i ∈ˢ n → a i ∈ˢ FieldGraph.carrier F

private noncomputable def valueSum (F n : V) (a : V → V) : V :=
  fieldGraphFiniteSum F (boundedValues F n a) n

private theorem valueBound {F n : V} {a : V → V} (ha : InField F n a) {i : V} (hi : i ∈ˢ n) :
    value (boundedValues F n a) i = a i :=
  value_boundedGraph hi (ha i hi)

private theorem valueSum_mem {F n : V} {a : V → V} (hF : IsFieldGraph F)
    (hn : n ∈ˢ (omega : V)) (ha : InField F n a) :
    valueSum F n a ∈ˢ FieldGraph.carrier F := by
  apply fieldGraphFiniteSum_mem hF hn
  intro i hi
  rw [valueBound ha hi]
  exact ha i hi

private theorem valueSum_congr {F n : V} {a b : V → V} (hF : IsFieldGraph F)
    (hn : n ∈ˢ (omega : V)) (ha : InField F n a) (he : ∀ i, i ∈ˢ n → a i = b i) :
    valueSum F n a = valueSum F n b := by
  have hb : InField F n b := fun i hi => he i hi ▸ ha i hi
  apply fieldGraphFiniteSum_congr hF hn (fun i hi => (valueBound ha hi).symm ▸ ha i hi)
  intro i hi
  rw [valueBound ha hi, valueBound hb hi, he i hi]

private theorem valueSum_zero {F n : V} {a : V → V} (hF : IsFieldGraph F)
    (hn : n ∈ˢ (omega : V)) (ha : ∀ i, i ∈ˢ n → a i = FieldGraph.zero F) :
    valueSum F n a = FieldGraph.zero F := by
  have h : InField F n a := fun i hi => (ha i hi).symm ▸ hF.zero_mem
  apply fieldGraphFiniteSum_zero_of_values hF hn
  intro i hi
  rw [valueBound h hi, ha i hi]

private theorem valueSum_add {F n : V} {a b : V → V} (hF : IsFieldGraph F)
    (hn : n ∈ˢ (omega : V)) (ha : InField F n a) (hb : InField F n b) :
    valueSum F n (fun i => FieldGraph.add F (a i) (b i)) =
      FieldGraph.add F (valueSum F n a) (valueSum F n b) := by
  have hc : InField F n (fun i => FieldGraph.add F (a i) (b i)) :=
    fun i hi => hF.add_closed (ha i hi) (hb i hi)
  apply fieldGraphFiniteSum_add hF hn (fun i hi => (valueBound ha hi).symm ▸ ha i hi)
    (fun i hi => (valueBound hb hi).symm ▸ hb i hi)
  intro i hi
  rw [valueBound hc hi, valueBound ha hi, valueBound hb hi]

private theorem valueSum_mul_left {F n x : V} {a : V → V} (hF : IsFieldGraph F)
    (hn : n ∈ˢ (omega : V)) (hx : x ∈ˢ FieldGraph.carrier F) (ha : InField F n a) :
    valueSum F n (fun i => FieldGraph.mul F x (a i)) =
      FieldGraph.mul F x (valueSum F n a) := by
  have hb : InField F n (fun i => FieldGraph.mul F x (a i)) :=
    fun i hi => hF.mul_closed hx (ha i hi)
  apply fieldGraphFiniteSum_mul_left hF hn hx (fun i hi => (valueBound ha hi).symm ▸ ha i hi)
  intro i hi
  rw [valueBound hb hi, valueBound ha hi]

private theorem valueSum_mul_right {F n x : V} {a : V → V} (hF : IsFieldGraph F)
    (hn : n ∈ˢ (omega : V)) (hx : x ∈ˢ FieldGraph.carrier F) (ha : InField F n a) :
    valueSum F n (fun i => FieldGraph.mul F (a i) x) =
      FieldGraph.mul F (valueSum F n a) x := by
  have h := valueSum_congr hF hn (a := fun i => FieldGraph.mul F (a i) x)
    (fun i hi => hF.mul_closed (ha i hi) hx) (fun i hi => hF.mul_comm (ha i hi) hx)
  rw [h, valueSum_mul_left hF hn hx ha, hF.mul_comm hx (valueSum_mem hF hn ha)]

private theorem valueSum_map {K F e n : V} {a : V → V}
    (hK : IsFieldGraph K) (hF : IsFieldGraph F) (he : IsFieldGraphEmbedding K F e)
    (hn : n ∈ˢ (omega : V)) (ha : InField K n a) :
    valueSum F n (fun i => value e (a i)) = value e (valueSum K n a) := by
  revert ha
  refine natural_induction (fun n => InField K n a → valueSum F n (fun i => value e (a i)) =
    value e (valueSum K n a)) ?_ ?_ hn
  · intro _
    simp only [valueSum, fieldGraphFiniteSum_zero hF, fieldGraphFiniteSum_zero hK, he.map_zero]
  · intro m hm ih ha
    have hsub : m ⊆ˢ vsucc m := fun _ hi => mem_vsucc.mpr (Or.inl hi)
    let e₀ (i : V) := value e (a i)
    have he₀ : InField F (vsucc m) e₀ := fun i hi => he.value_mem (ha i hi)
    have hcutK := fieldGraphFiniteSum_congr hK hm
      (p := boundedValues K (vsucc m) a) (q := boundedValues K m a)
      (fun i hi => (valueBound ha (hsub _ hi)).symm ▸ ha i (hsub _ hi))
      (fun i hi => (valueBound ha (hsub _ hi)).trans
        (valueBound (fun _ hj => ha _ (hsub _ hj)) hi).symm)
    have hcutF := fieldGraphFiniteSum_congr hF hm
      (p := boundedValues F (vsucc m) e₀) (q := boundedValues F m e₀)
      (fun i hi => (valueBound he₀ (hsub _ hi)).symm ▸ he₀ i (hsub _ hi))
      (fun i hi => (valueBound he₀ (hsub _ hi)).trans
        (valueBound (fun _ hj => he₀ _ (hsub _ hj)) hi).symm)
    change fieldGraphFiniteSum F (boundedValues F (vsucc m) e₀) (vsucc m) =
      value e (fieldGraphFiniteSum K (boundedValues K (vsucc m) a) (vsucc m))
    rw [fieldGraphFiniteSum_succ hF hm (fun i hi => (valueBound he₀ hi).symm ▸ he₀ i hi),
      fieldGraphFiniteSum_succ hK hm (fun i hi => (valueBound ha hi).symm ▸ ha i hi),
      hcutK, hcutF, valueBound he₀ (self_mem_vsucc m), valueBound ha (self_mem_vsucc m)]
    change FieldGraph.add F (valueSum F m e₀) (e₀ m) =
      value e (FieldGraph.add K (valueSum K m a) (a m))
    rw [he.map_add (valueSum_mem hK hm (fun _ hi => ha _ (hsub _ hi))) (ha _ (self_mem_vsucc m))]
    exact congrArg (fun t => FieldGraph.add F t (value e (a m))) (ih (fun _ hi => ha _ (hsub _ hi)))

private theorem shift_mem {i n : V} (hn : n ∈ˢ (omega : V)) (hi : i ∈ˢ n) :
    vsucc i ∈ˢ vsucc n := by
  have hN := ordinal_natural hn
  rcases ((hN.mem hi).succ.subset_iff hN).mp (hN.succ_subset_iff.mpr hi) with h | h
  · exact mem_vsucc.mpr (Or.inr h)
  · exact mem_vsucc.mpr (Or.inl h)

private theorem zero_mem_succ {n : V} (hn : n ∈ˢ (omega : V)) : (empty : V) ∈ˢ vsucc n := by
  rcases ordinal_empty.trichotomy (ordinal_natural hn) with h | h | h
  · exact mem_vsucc.mpr (Or.inl h)
  · exact mem_vsucc.mpr (Or.inr h)
  · exact (not_mem_empty _ h).elim

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** A combination of a nonempty generator graph splits into the
contribution of its head and a combination of the remaining generators.
**Proof:** Shift both graphs down one index and split the finite sum.
**Formalization:** The coefficient and generator tails are internal bounded graphs. -/
theorem fieldGraphSplitSpan {K F e s n x : V} (hF : IsFieldGraph F)
    (he : IsFieldGraphEmbedding K F e) (hn : n ∈ˢ (omega : V))
    (hd : dom s = vsucc n) (hs : IsFunctionFrom s (vsucc n) (FieldGraph.carrier F))
    (hx : InFieldGraphSpan K F e s x) :
    let tail := boundedGraph n (FieldGraph.carrier F) (fun i => value s (vsucc i))
    ∃ a y, a ∈ˢ FieldGraph.carrier K ∧ y ∈ˢ FieldGraph.carrier F ∧
      InFieldGraphSpan K F e tail y ∧
        x = FieldGraph.add F (FieldGraph.mul F (value e a) (value s empty)) y := by
  obtain ⟨c, hc, hval⟩ := hx
  rw [hd] at hc hval
  let t := boundedValues F n (fun i => value s (vsucc i))
  let d := boundedValues K n (fun i => value c (vsucc i))
  have hs' : InField F n (fun i => value s (vsucc i)) :=
    fun _ hi => function_value_mem hs (shift_mem hn hi)
  have hc' : InField K n (fun i => value c (vsucc i)) :=
    fun _ hi => function_value_mem hc (shift_mem hn hi)
  have ht : IsFunctionFrom t n (FieldGraph.carrier F) := boundedGraph_isFunctionFrom hs'
  have hdfun : IsFunctionFrom d n (FieldGraph.carrier K) := boundedGraph_isFunctionFrom hc'
  let y := fieldGraphLinearCombination F e t d n
  have hy := fieldGraphLinearCombination_mem hF he hn (fun _ hi => function_value_mem ht hi)
    (fun _ hi => function_value_mem hdfun hi)
  have hspan : InFieldGraphSpan K F e t y := ⟨d, ht.2.1.symm ▸ hdfun, by rw [ht.2.1]⟩
  have hzero := zero_mem_succ hn
  refine ⟨value c empty, y, function_value_mem hc hzero, hy, hspan, ?_⟩
  let big := fieldGraphCombinationTerms F e s c (vsucc n)
  let small := fieldGraphCombinationTerms F e t d n
  have hbig (i : V) (hi : i ∈ˢ vsucc n) :
      value big i ∈ˢ FieldGraph.carrier F := by
    rw [fieldGraphCombinationTerms_value hF he hi (function_value_mem hc hi)
      (function_value_mem hs hi)]
    exact hF.mul_closed (he.value_mem (function_value_mem hc hi)) (function_value_mem hs hi)
  have hagree (i : V) (hi : i ∈ˢ n) : value small i = value big (vsucc i) := by
    have h := shift_mem hn hi
    rw [fieldGraphCombinationTerms_value hF he hi (function_value_mem hdfun hi) (function_value_mem ht hi),
      fieldGraphCombinationTerms_value hF he h (function_value_mem hc h) (function_value_mem hs h),
      valueBound hc' hi, valueBound hs' hi]
  calc
    x = fieldGraphFiniteSum F big (vsucc n) := hval.symm
    _ = _ := by
      rw [fieldGraphFiniteSum_head hF hn hbig hagree,
        fieldGraphCombinationTerms_value hF he hzero (function_value_mem hc hzero) (function_value_mem hs hzero)]
      rfl

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** If each generator is zero, every combination is zero.
**Proof:** Each summand is zero and the finite sum keeps its initial zero.
**Formalization:** Both graphs are read only below their common bound. -/
theorem fieldGraphLinearCombination_zero_of_generators {K F e n s c : V} (hF : IsFieldGraph F)
    (he : IsFieldGraphEmbedding K F e) (hn : n ∈ˢ (omega : V))
    (hc : IsFunctionFrom c n (FieldGraph.carrier K))
    (hzero : ∀ i, i ∈ˢ n → value s i = FieldGraph.zero F) :
    fieldGraphLinearCombination F e s c n = FieldGraph.zero F := by
  apply valueSum_zero hF hn
  intro i hi
  rw [hzero i hi, hF.mul_zero (he.value_mem (function_value_mem hc hi))]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** For a sequence of rows decomposed into a multiple of one
generator and a remainder, any linear combination splits into the
corresponding combination of scalars and of remainders.
**Proof:** Distribute each term, factor out the common generator, and
use preservation of internal finite sums under the embedding.
**Formalization:** All rows, scalars, remainders, and coefficients are
graphs on the same internal natural. -/
theorem fieldGraphLinearCombination_head_decomposition {K F e n b a s t c : V}
    (hK : IsFieldGraph K) (hF : IsFieldGraph F) (he : IsFieldGraphEmbedding K F e)
    (hn : n ∈ˢ (omega : V)) (hb : b ∈ˢ FieldGraph.carrier F)
    (hc : IsFunctionFrom c n (FieldGraph.carrier K))
    (ha : IsFunctionFrom a n (FieldGraph.carrier K))
    (hs : IsFunctionFrom s n (FieldGraph.carrier F))
    (ht : IsFunctionFrom t n (FieldGraph.carrier F))
    (hdecomp : ∀ i, i ∈ˢ n → value s i =
      FieldGraph.add F (FieldGraph.mul F (value e (value a i)) b) (value t i)) :
    fieldGraphLinearCombination F e s c n =
      FieldGraph.add F
        (FieldGraph.mul F (value e (fieldGraphLinearCombination K (fieldGraphIdentity K) a c n)) b)
        (fieldGraphLinearCombination F e t c n) := by
  let A (i : V) := FieldGraph.mul K (value c i) (value a i)
  let Y (i : V) := FieldGraph.mul F (value e (value c i)) (value t i)
  let X (i : V) := FieldGraph.mul F (value e (value c i)) (value s i)
  have hA : InField K n A :=
    fun i hi => hK.mul_closed (function_value_mem hc hi) (function_value_mem ha hi)
  have hY : InField F n Y :=
    fun i hi => hF.mul_closed (he.value_mem (function_value_mem hc hi)) (function_value_mem ht hi)
  have hX : InField F n X :=
    fun i hi => hF.mul_closed (he.value_mem (function_value_mem hc hi)) (function_value_mem hs hi)
  have hEA : InField F n (fun i => value e (A i)) := fun i hi => he.value_mem (hA i hi)
  have step (i : V) (hi : i ∈ˢ n) :
      X i = FieldGraph.add F (FieldGraph.mul F (value e (A i)) b) (Y i) := by
    have hci := function_value_mem hc hi
    have hai := function_value_mem ha hi
    have hti := function_value_mem ht hi
    have hei := he.value_mem hci
    have hej := he.value_mem hai
    change FieldGraph.mul F (value e (value c i)) (value s i) = _
    rw [hdecomp i hi, hF.mul_add hei (hF.mul_closed hej hb) hti, ← hF.mul_assoc hei hej hb]
    change _ = FieldGraph.add F
      (FieldGraph.mul F (value e (FieldGraph.mul K (value c i) (value a i))) b) _
    rw [he.map_mul hci hai]
  have Aid : fieldGraphLinearCombination K (fieldGraphIdentity K) a c n = valueSum K n A := by
    apply valueSum_congr hK hn
    · intro i hi
      change FieldGraph.mul K (value (fieldGraphIdentity K) (value c i)) (value a i) ∈ˢ FieldGraph.carrier K
      rw [fieldGraphIdentity_value (function_value_mem hc hi)]
      exact hA i hi
    · intro i hi
      change FieldGraph.mul K (value (fieldGraphIdentity K) (value c i)) (value a i) = A i
      rw [fieldGraphIdentity_value (function_value_mem hc hi)]
  change valueSum F n X = FieldGraph.add F
    (FieldGraph.mul F (value e (fieldGraphLinearCombination K (fieldGraphIdentity K) a c n)) b)
    (valueSum F n Y)
  rw [valueSum_congr hF hn hX step,
    valueSum_add hF hn (fun i hi => hF.mul_closed (hEA i hi) hb) hY,
    valueSum_mul_right hF hn hb hEA, valueSum_map hK hF he hn hA, Aid]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Combining two coefficient graphs with scalar weights
combines their sums with the corresponding mapped weights.
**Proof:** Distribute multiplication over the coefficient-wise sum
and pull both scalar weights outside the internal sums.
**Formalization:** All three coefficient graphs have the same domain. -/
theorem fieldGraphLinearCombination_mix {K F e n s c d c' a b : V}
    (hK : IsFieldGraph K) (hF : IsFieldGraph F) (he : IsFieldGraphEmbedding K F e)
    (hn : n ∈ˢ (omega : V)) (hs : IsFunctionFrom s n (FieldGraph.carrier F))
    (hc : IsFunctionFrom c n (FieldGraph.carrier K))
    (hd : IsFunctionFrom d n (FieldGraph.carrier K))
    (hcp : IsFunctionFrom c' n (FieldGraph.carrier K))
    (ha : a ∈ˢ FieldGraph.carrier K) (hb : b ∈ˢ FieldGraph.carrier K)
    (heq : ∀ i, i ∈ˢ n → value c' i =
      FieldGraph.add K (FieldGraph.mul K a (value d i)) (FieldGraph.mul K b (value c i))) :
    fieldGraphLinearCombination F e s c' n =
      FieldGraph.add F
        (FieldGraph.mul F (value e a) (fieldGraphLinearCombination F e s d n))
        (FieldGraph.mul F (value e b) (fieldGraphLinearCombination F e s c n)) := by
  let X (i : V) := FieldGraph.mul F (value e (value c' i)) (value s i)
  let C (i : V) := FieldGraph.mul F (value e (value c i)) (value s i)
  let D (i : V) := FieldGraph.mul F (value e (value d i)) (value s i)
  have hX : InField F n X :=
    fun i hi => hF.mul_closed (he.value_mem (function_value_mem hcp hi)) (function_value_mem hs hi)
  have hC : InField F n C :=
    fun i hi => hF.mul_closed (he.value_mem (function_value_mem hc hi)) (function_value_mem hs hi)
  have hD : InField F n D :=
    fun i hi => hF.mul_closed (he.value_mem (function_value_mem hd hi)) (function_value_mem hs hi)
  have hEA := he.value_mem ha
  have hEB := he.value_mem hb
  have step (i : V) (hi : i ∈ˢ n) :
      X i = FieldGraph.add F (FieldGraph.mul F (value e a) (D i)) (FieldGraph.mul F (value e b) (C i)) := by
    have hci := function_value_mem hc hi
    have hdi := function_value_mem hd hi
    have hsi := function_value_mem hs hi
    have hec := he.value_mem hci
    have hed := he.value_mem hdi
    change FieldGraph.mul F (value e (value c' i)) (value s i) = _
    rw [heq i hi, he.map_add (hK.mul_closed ha hdi) (hK.mul_closed hb hci),
      he.map_mul ha hdi, he.map_mul hb hci,
      hF.add_mul (hF.mul_closed hEA hed) (hF.mul_closed hEB hec) hsi,
      hF.mul_assoc hEA hed hsi, hF.mul_assoc hEB hec hsi]
  change valueSum F n X =
    FieldGraph.add F (FieldGraph.mul F (value e a) (valueSum F n D))
      (FieldGraph.mul F (value e b) (valueSum F n C))
  rw [valueSum_congr hF hn hX step, valueSum_add hF hn
    (fun i hi => hF.mul_closed hEA (hD i hi)) (fun i hi => hF.mul_closed hEB (hC i hi)),
    valueSum_mul_left hF hn hEA hD, valueSum_mul_left hF hn hEB hC]

end Jech.Chapter05
