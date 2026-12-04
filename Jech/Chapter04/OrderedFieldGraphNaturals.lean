import Jech.Chapter02.Arithmetic
import Jech.Chapter02.BoundedGraphs
import Jech.Chapter04.DenseOrders
import Jech.Chapter04.OrderedFieldGraphs

/-!
# The natural numbers in a coded ordered field

Starting at the given zero, iterate the bounded graph of adding one.
The resulting function on the internal ordinal omega gives the field's
natural numerals. The successor equation identifies finite ordinal
addition and multiplication with the field operations.

Completeness forces the numeral range to be unbounded. If it had a
supremum, subtracting one would still bound every numeral, because the
successor of each numeral was bounded by the supremum. This contradicts
leastness. A finite induction then brackets each nonnegative scalar
between two successive numerals.
-/

namespace Jech.Chapter04.OrderedFieldGraph

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def natStep (F : V) : V :=
  boundedGraph (carrier F) (carrier F) (fun x => add F x (one F))

private theorem natStep_value {F x : V} (hF : IsOrderedFieldGraph F) (hx : x ∈ˢ carrier F) :
    value (natStep F) x = add F x (one F) :=
  value_boundedGraph hx (hF.add_closed hx hF.one_mem)

/-- **Source:** Jech, Chapter 4, natural numerals in an ordered field, pp. 37–38.
**Definition:** The natural numeral graph iterates addition of one from zero.
**Rationale:** Each successor ordinal has the value of the preceding ordinal plus one.
**Formalization:** Both the step rule and the omega iteration are internal function graphs. -/
noncomputable def natGraph (F : V) : V :=
  omegaIteration (value (natStep F)) (zero F)

/-- **Source:** Jech, Chapter 4, natural numerals in an ordered field, pp. 37–38.
**Definition:** The field numeral at an internal natural ordinal is the value of the numeral graph there.
**Rationale:** Arithmetic in the field then compares to arithmetic of finite ordinals.
**Formalization:** The index and its image are sets. -/
noncomputable def natValue (F n : V) : V := value (natGraph F) n

/-- **Source:** Jech, Chapter 4, natural numerals in an ordered field, pp. 37–38.
**Statement:** The numeral of the empty ordinal is the field zero.
**Proof:** Evaluate the initial state of the recursion.
**Formalization:** The equation concerns the actual omega graph. -/
theorem natValue_zero (F : V) : natValue F empty = zero F := omegaIteration_zero _ _

/-- **Source:** Jech, Chapter 4, natural numerals in an ordered field, pp. 37–38.
**Statement:** Every internal natural numeral has a value in the ordered field carrier.
**Proof:** Start at zero and apply the carrier-closed increment at each successor.
**Formalization:** Induction is on internal omega. -/
theorem natValue_mem {F n : V} (hF : IsOrderedFieldGraph F) (hn : n ∈ˢ (omega : V)) :
    natValue F n ∈ˢ carrier F := by
  refine natural_induction (fun i => natValue F i ∈ˢ carrier F) ?_ ?_ hn
  · rw [natValue_zero]
    exact hF.zero_mem
  · intro i hi ih
    change value (omegaIteration (value (natStep F)) (zero F)) (vsucc i) ∈ˢ carrier F
    rw [omegaIteration_succ _ _ hi]
    change value (natStep F) (natValue F i) ∈ˢ carrier F
    rw [natStep_value hF ih]
    exact hF.add_closed ih hF.one_mem

/-- **Source:** Jech, Chapter 4, natural numerals in an ordered field, pp. 37–38.
**Statement:** The numeral of a successor ordinal is obtained by adding field one.
**Proof:** Apply the recursion's successor equation and evaluate the step graph.
**Formalization:** The predecessor lies in omega. -/
theorem natValue_succ {F n : V} (hF : IsOrderedFieldGraph F) (hn : n ∈ˢ (omega : V)) :
    natValue F (vsucc n) = add F (natValue F n) (one F) :=
  (omegaIteration_succ _ _ hn).trans (natStep_value hF (natValue_mem hF hn))

/-- **Source:** Jech, Chapter 4, natural numerals in an ordered field, pp. 37–38.
**Statement:** The numeral of the first successor ordinal is the field unit.
**Proof:** The increment sends zero to one.
**Formalization:** Both constants are coordinates of the coded field. -/
theorem natValue_one {F : V} (hF : IsOrderedFieldGraph F) : natValue F (vsucc empty) = one F := by
  rw [natValue_succ hF empty_mem_omega, natValue_zero,
    hF.add_comm hF.zero_mem hF.one_mem, hF.add_zero hF.one_mem]

/-- **Source:** Jech, Chapter 4, natural numerals in an ordered field, pp. 37–38.
**Statement:** The numeral graph is a function from omega into the field carrier.
**Proof:** The iteration has exact domain omega and its values are all field members.
**Formalization:** The function witness is the recursion graph itself. -/
theorem natGraph_isFunctionFrom {F : V} (hF : IsOrderedFieldGraph F) :
    IsFunctionFrom (natGraph F) omega (carrier F) := by
  have hseq := omegaIteration_sequence (value (natStep F)) (zero F)
  refine ⟨hseq.2.1, hseq.2.2, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_ran.mp hx
  have hiω : i ∈ˢ (omega : V) := hseq.2.2 ▸ mem_dom.mpr ⟨x, hi⟩
  exact (value_eq_of_pair hseq.2.1 hi) ▸ natValue_mem hF hiω

/-- **Source:** Jech, Chapter 4, arithmetic of natural field numerals, pp. 37–38.
**Statement:** The numeral graph preserves addition of finite ordinals.
**Proof:** Induct on the right summand, using the successor equation and field associativity.
**Formalization:** Both arguments are members of omega. -/
theorem natValue_add {F m n : V} (hF : IsOrderedFieldGraph F) (hm : m ∈ˢ (omega : V))
    (hn : n ∈ˢ (omega : V)) : natValue F (ordinalAdd m n) = add F (natValue F m) (natValue F n) := by
  refine natural_induction (fun n => natValue F (ordinalAdd m n) = add F (natValue F m) (natValue F n))
    ?_ ?_ hn
  · rw [ordinalAdd_zero, natValue_zero, hF.add_zero (natValue_mem hF hm)]
  · intro i hi ih
    rw [ordinalAdd_succ _ (ordinal_natural hi), natValue_succ hF (ordinalAdd_mem_omega hm hi), ih,
      natValue_succ hF hi, hF.add_assoc (natValue_mem hF hm) (natValue_mem hF hi) hF.one_mem]

/-- **Source:** Jech, Chapter 4, multiplication of natural field numerals, pp. 37–38.
**Statement:** The product of any carrier member and the field zero is zero.
**Proof:** Distribute over zero plus zero and cancel one copy of the resulting product.
**Formalization:** The cancellation uses the evaluated ordered-field operations. -/
theorem mul_zero {F a : V} (hF : IsOrderedFieldGraph F) (ha : a ∈ˢ carrier F) :
    mul F a (zero F) = zero F := by
  have hm := hF.mul_closed ha hF.zero_mem
  have hn := hF.neg_closed hm
  have h := hF.mul_add ha hF.zero_mem hF.zero_mem
  rw [hF.add_zero hF.zero_mem] at h
  have hh := congrArg (add F (neg F (mul F a (zero F)))) h
  rw [← hF.add_assoc hn hm hm, hF.neg_add_cancel hm, hF.add_comm hF.zero_mem hm, hF.add_zero hm] at hh
  exact hh.symm

/-- **Source:** Jech, Chapter 4, arithmetic of natural field numerals, pp. 37–38.
**Statement:** The numeral graph preserves multiplication of finite ordinals.
**Proof:** Use the successor law for ordinal multiplication, then distribute over the corresponding field sum.
**Formalization:** Both arguments are members of omega. -/
theorem natValue_mul {F m n : V} (hF : IsOrderedFieldGraph F) (hm : m ∈ˢ (omega : V))
    (hn : n ∈ˢ (omega : V)) : natValue F (ordinalMul m n) = mul F (natValue F m) (natValue F n) := by
  refine natural_induction (fun n => natValue F (ordinalMul m n) = mul F (natValue F m) (natValue F n))
    ?_ ?_ hn
  · rw [ordinalMul_zero, natValue_zero, mul_zero hF (natValue_mem hF hm)]
  · intro i hi ih
    have hm' := natValue_mem hF hm
    have hi' := natValue_mem hF hi
    rw [ordinalMul_succ _ (ordinal_natural hi), natValue_add hF (ordinalMul_mem_omega hm hi) hm,
      ih, natValue_succ hF hi, hF.mul_add hm' hi' hF.one_mem, hF.mul_one hm']

private theorem natValue_lt_succ {F n : V} (hF : IsOrderedFieldGraph F) (hn : n ∈ˢ (omega : V)) :
    lt F (natValue F n) (natValue F (vsucc n)) := by
  have hx := natValue_mem hF hn
  have hh := hF.add_lt_add_left hF.zero_mem hF.one_mem hx hF.zero_lt_one
  rw [hF.add_zero hx, ← natValue_succ hF hn] at hh
  exact hh

/-- **Source:** Jech, Chapter 4, order of natural field numerals, pp. 37–38.
**Statement:** A smaller internal natural ordinal has a strictly smaller field numeral.
**Proof:** The successor increment is positive. Induction extends the comparison to any earlier index.
**Formalization:** The index comparison is ordinal membership. -/
theorem natValue_strictMono {F m n : V} (hF : IsOrderedFieldGraph F)
    (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) (hmn : m ∈ˢ n) :
    lt F (natValue F m) (natValue F n) := by
  revert hmn
  refine natural_induction (fun i => m ∈ˢ i → lt F (natValue F m) (natValue F i)) ?_ ?_ hn
  · intro h
    exact (not_mem_empty m h).elim
  · intro i hi ih h
    rcases mem_vsucc.mp h with h | rfl
    · exact hF.trans (natValue_mem hF hm) (natValue_mem hF hi) (natValue_mem hF (vsucc_mem_omega hi))
        (ih h) (natValue_lt_succ hF hi)
    · exact natValue_lt_succ hF hi

/-- **Source:** Jech, Chapter 4, order of natural field numerals, pp. 37–38.
**Statement:** Equal field numerals of internal naturals have equal indices.
**Proof:** Any strict comparison of the indices would be preserved and contradict equality.
**Formalization:** The finite ordinal order is compared directly. -/
theorem natValue_injective {F m n : V} (hF : IsOrderedFieldGraph F)
    (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V))
    (he : natValue F m = natValue F n) : m = n := by
  rcases (ordinal_natural hm).trichotomy (ordinal_natural hn) with h | h | h
  · have hh := natValue_strictMono hF hm hn h
    rw [he] at hh
    exact (hF.irrefl (natValue_mem hF hn) hh).elim
  · exact h
  · have hh := natValue_strictMono hF hn hm h
    rw [he] at hh
    exact (hF.irrefl (natValue_mem hF hn) hh).elim

/-- **Source:** Jech, Chapter 4, order of natural field numerals, pp. 37–38.
**Statement:** The comparison between two natural field numerals is precisely the membership comparison between their indices.
**Proof:** The numeral map preserves strict comparison. A comparison in the other direction would contradict field trichotomy.
**Formalization:** Both indices belong to internal omega. -/
theorem natValue_lt_iff {F m n : V} (hF : IsOrderedFieldGraph F)
    (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) :
    lt F (natValue F m) (natValue F n) ↔ m ∈ˢ n := by
  refine ⟨?_, natValue_strictMono hF hm hn⟩
  intro hlt
  rcases (ordinal_natural hm).trichotomy (ordinal_natural hn) with h | rfl | h
  · exact h
  · exact (hF.irrefl (natValue_mem hF hm) hlt).elim
  · exact (hF.asymm (natValue_mem hF hm) (natValue_mem hF hn) hlt (natValue_strictMono hF hn hm h)).elim

/-- **Source:** Jech, Chapter 4, order of natural field numerals, pp. 37–38.
**Statement:** The numeral graph is an injection from the internal natural ordinals into the field carrier.
**Proof:** Equal outputs give equal numerals and therefore equal input indices.
**Formalization:** Injectivity is verified for actual pairs of the omega graph. -/
theorem natGraph_isInjectionFrom {F : V} (hF : IsOrderedFieldGraph F) :
    IsInjectionFrom (natGraph F) omega (carrier F) := by
  have hf := natGraph_isFunctionFrom hF
  refine ⟨hf, ?_⟩
  intro m n x hm hn
  exact natValue_injective hF (hf.2.1 ▸ mem_dom.mpr ⟨x, hm⟩) (hf.2.1 ▸ mem_dom.mpr ⟨x, hn⟩)
    ((value_eq_of_pair hf.1 hm).trans (value_eq_of_pair hf.1 hn).symm)

/-- **Source:** Jech, Chapter 4, Archimedean property of complete ordered fields, p. 37.
**Statement:** Every carrier member of a complete ordered field lies strictly below a field numeral.
**Proof:** If the numeral range were bounded, subtract one from its supremum.
Successor numerals show that the resulting smaller element still bounds the entire range.
**Formalization:** The range is the range of the actual omega numeral graph. -/
theorem archimedean {F x : V} (hF : IsOrderedFieldGraph F) (hC : IsCompleteOrderOn (lt F) (carrier F))
    (hx : x ∈ˢ carrier F) : ∃ n, n ∈ˢ (omega : V) ∧ lt F x (natValue F n) := by
  apply Classical.byContradiction
  intro h
  let X := ran (natGraph F)
  have hf := natGraph_isFunctionFrom hF
  have hmem (n : V) (hn : n ∈ˢ (omega : V)) : natValue F n ∈ˢ X :=
    value_mem_ran hf.1 (hf.2.1.symm ▸ hn)
  have hxub : IsUpperBoundOf (lt F) (carrier F) X x := by
    refine ⟨hx, ?_⟩
    intro y hy
    obtain ⟨n, hn⟩ := mem_ran.mp hy
    have hnω : n ∈ˢ (omega : V) := hf.2.1 ▸ mem_dom.mpr ⟨y, hn⟩
    rw [← value_eq_of_pair hf.1 hn]
    rcases hF.trichotomy (natValue_mem hF hnω) hx with hlt | he | hgt
    · exact Or.inr hlt
    · exact Or.inl he
    · exact (h ⟨n, hnω, hgt⟩).elim
  obtain ⟨s, hs⟩ := hC.supremum X hf.2.2 ⟨natValue F empty, hmem _ empty_mem_omega⟩ ⟨x, hxub⟩
  have hsK := hs.1.1
  have hneg := hF.neg_closed hF.one_mem
  let t := add F (neg F (one F)) s
  have ht : t ∈ˢ carrier F := hF.add_closed hneg hsK
  have htub : IsUpperBoundOf (lt F) (carrier F) X t := by
    refine ⟨ht, ?_⟩
    intro y hy
    obtain ⟨n, hn⟩ := mem_ran.mp hy
    have hnω : n ∈ˢ (omega : V) := hf.2.1 ▸ mem_dom.mpr ⟨y, hn⟩
    have hnK := natValue_mem hF hnω
    have hcancel : add F (neg F (one F)) (natValue F (vsucc n)) = natValue F n := by
      rw [natValue_succ hF hnω, hF.add_comm hnK hF.one_mem, ← hF.add_assoc hneg hF.one_mem hnK,
        hF.neg_add_cancel hF.one_mem, hF.add_comm hF.zero_mem hnK, hF.add_zero hnK]
    rw [← value_eq_of_pair hf.1 hn]
    change natValue F n = t ∨ lt F (natValue F n) t
    rw [← hcancel]
    rcases hs.1.2 _ (hmem _ (vsucc_mem_omega hnω)) with he | hlt
    · exact Or.inl (congrArg (add F (neg F (one F))) he)
    · exact Or.inr (hF.add_lt_add_left (natValue_mem hF (vsucc_mem_omega hnω)) hsK hneg hlt)
  have hts : lt F t s := by
    have hzero : lt F (neg F (one F)) (zero F) := by
      have hh := hF.add_lt_add_left hF.zero_mem hF.one_mem hneg hF.zero_lt_one
      rwa [hF.add_zero hneg, hF.neg_add_cancel hF.one_mem] at hh
    have hh := hF.add_lt_add_left hneg hF.zero_mem hsK hzero
    rw [hF.add_comm hsK hneg, hF.add_zero hsK] at hh
    exact hh
  rcases hs.2 t htub with he | hlt
  · exact hF.irrefl ht (he ▸ hts)
  · exact hF.asymm ht hsK hts hlt

/-- **Source:** Jech, Chapter 4, natural approximations in a complete ordered field, p. 37.
**Statement:** Every nonnegative field element is at least some natural numeral and strictly below its successor.
**Proof:** Find a numeral strictly above the element. Induct on that ordinal, stopping at the first interval containing it.
**Formalization:** Both endpoints of the interval are values of the internal numeral graph. -/
theorem nonnegative_between_naturals {F x : V} (hF : IsOrderedFieldGraph F)
    (hC : IsCompleteOrderOn (lt F) (carrier F)) (hx : x ∈ˢ carrier F) (hx0 : OrderLE (lt F) (zero F) x) :
    ∃ n, n ∈ˢ (omega : V) ∧ OrderLE (lt F) (natValue F n) x ∧ lt F x (natValue F (vsucc n)) := by
  obtain ⟨m, hm, hxm⟩ := archimedean hF hC hx
  refine natural_induction (fun m => lt F x (natValue F m) →
    ∃ n, n ∈ˢ (omega : V) ∧ OrderLE (lt F) (natValue F n) x ∧ lt F x (natValue F (vsucc n)))
    ?_ ?_ hm hxm
  · intro h
    rw [natValue_zero] at h
    rcases hx0 with hlt | rfl
    · exact (hF.asymm hF.zero_mem hx hlt h).elim
    · exact (hF.irrefl hF.zero_mem h).elim
  · intro i hi ih h
    rcases hF.trichotomy hx (natValue_mem hF hi) with hlt | he | hgt
    · exact ih hlt
    · exact ⟨i, hi, Or.inr he.symm, h⟩
    · exact ⟨i, hi, Or.inl hgt, h⟩

end Jech.Chapter04.OrderedFieldGraph
