import Jech.Chapter09.Ramsey
import Jech.Chapter09.RamseyDiagonal

/-!
# Infinite chains, antichains, and monotone sequences

## Two kinds of ordered subsets

A **chain** in a partial order is a subset on which the inherited order
is linear. An **antichain** is a subset whose distinct members are
incomparable. These definitions permit the empty subset; the existence
results below explicitly require their witnesses to be infinite.
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

open scoped Classical

/-- **Source:** Jech, Chapter 9, Exercise 9.1(i) and tree terminology, pp.114,121.
**Definition:** A chain is a subset carrying the inherited linear order.
**Rationale:** Every pair of its members is comparable or equal.
**Formalization:** Empty chains are allowed here; nonemptiness or infinitude is stated separately when required. -/
def IsChainOn (r : V → V → Prop) (P C : V) : Prop :=
  C ⊆ˢ P ∧ IsLinearOrderOn r C

/-- **Source:** Jech, Chapter 9, Exercise 9.1(i) and tree terminology, pp.114,121.
**Definition:** An antichain is a subset whose distinct members do not compare in the specified direction.
**Rationale:** Quantifying over both ordered pairs excludes comparison in either direction.
**Formalization:** The internal subset and its ambient carrier are explicit. -/
def IsAntichainOn (r : V → V → Prop) (P C : V) : Prop :=
  C ⊆ˢ P ∧ ∀ x, x ∈ˢ C → ∀ y, y ∈ˢ C → x ≠ y → ¬ r x y

/-!
## Exercise 9.1(i)

**Statement.** Every infinite partially ordered set has an infinite chain
or an infinite antichain.

<details class="proof" markdown="1">
<summary>Solution</summary>

Under the explicit Choice hypothesis, choose an injection of $\omega$
into the infinite carrier, writing its distinct values as $p_0,p_1,\ldots$.
For $i<j$, color $\{i,j\}$ according to the comparison between $p_i$ and
$p_j$: increasing, decreasing, or incomparable. Ramsey's theorem gives
an infinite homogeneous subset of indices.

Increasing and decreasing colors both give a chain of carrier points.
The incomparable color gives an antichain. The increasing enumeration
of the index subset and the original injection have an internal
composite graph, so its range is an actual countably infinite subset of
the carrier. No external sequence is used as a substitute for that set.

</details>

## Exercise 9.1(ii)

**Statement.** Every infinite linearly ordered set has an infinite strictly
increasing sequence or an infinite strictly decreasing sequence.

<details class="proof" markdown="1">
<summary>Solution</summary>

Use the same three-color construction. Linearity excludes the
incomparable alternative for two distinct sequence values. Enumerating
the remaining homogeneous index set in its natural order gives the
required increasing or decreasing internal omega-sequence.

The distinction between a subset and a sequence matters here. An
infinite chain need not have order type $\omega$ in the forward order;
the second exercise records the direction of the sequence explicitly.

</details>
-/

private noncomputable def comparisonColoring (r : V → V → Prop) (e : V) : V :=
  graph (subsetsOfSize omega (vsucc (vsucc empty))) (fun X =>
    if ∃ x, x ∈ˢ X ∧ ∃ y, y ∈ˢ X ∧ x ∈ˢ y ∧ r (value e x) (value e y) then empty
    else if ∃ x, x ∈ˢ X ∧ ∃ y, y ∈ˢ X ∧ x ∈ˢ y ∧ r (value e y) (value e x)
      then vsucc empty else (vsucc (vsucc empty)))

private theorem comparisonColoring_function (r : V → V → Prop) (e : V) :
    IsColoring (comparisonColoring r e) omega (vsucc (vsucc empty)) (vsucc (vsucc (vsucc empty))) := by
  apply graph_isFunctionFrom
  intro X _
  change (if _ then empty else if _ then vsucc empty else (vsucc (vsucc empty))) ∈ˢ (vsucc (vsucc (vsucc empty)) : V)
  split
  · exact mem_vsucc.mpr (Or.inl (mem_vsucc.mpr (Or.inl (self_mem_vsucc empty))))
  · split
    · exact mem_vsucc.mpr (Or.inl (self_mem_vsucc (vsucc empty)))
    · exact self_mem_vsucc (vsucc (vsucc empty))

private theorem pair_orientation {x y : V} (hx : x ∈ˢ (omega : V))
    (hy : y ∈ˢ (omega : V)) (hxy : x ∈ˢ y) (R : V → V → Prop) :
    (∃ p, p ∈ˢ upair x y ∧ ∃ q, q ∈ˢ upair x y ∧ p ∈ˢ q ∧ R p q) ↔ R x y := by
  constructor
  · rintro ⟨p, hp, q, hq, hpq, hR⟩
    rcases mem_upair.mp hp with rfl | rfl <;> rcases mem_upair.mp hq with rfl | rfl
    · exact ((ordinal_natural hx).not_mem_self hpq).elim
    · exact hR
    · exact ((ordinal_natural hy).mem_asymm hxy hpq).elim
    · exact ((ordinal_natural hy).not_mem_self hpq).elim
  · exact fun h => ⟨x, mem_upair.mpr (Or.inl rfl), y, mem_upair.mpr (Or.inr rfl), hxy, h⟩

private theorem comparisonColoring_value (r : V → V → Prop) (e : V) {x y : V}
    (hx : x ∈ˢ (omega : V)) (hy : y ∈ˢ (omega : V)) (hxy : x ∈ˢ y) :
    value (comparisonColoring r e) (upair x y) =
      (if r (value e x) (value e y) then empty
        else if r (value e y) (value e x) then vsucc empty else (vsucc (vsucc empty))) := by
  have hne : x ≠ y := fun he => (ordinal_natural hy).not_mem_self (he ▸ hxy)
  unfold comparisonColoring
  rw [value_graph_on _ _ (mem_subsetsOfSize_two.mpr ⟨x, hx, y, hy, hne, rfl⟩),
    propext (pair_orientation hx hy hxy (fun p q => r (value e p) (value e q))),
    propext (pair_orientation hx hy hxy (fun p q => r (value e q) (value e p)))]

private theorem zero_ne_two : (empty : V) ≠ (vsucc (vsucc empty)) :=
  (vsucc_ne_empty (vsucc empty)).symm

private theorem one_ne_two : vsucc (empty : V) ≠ (vsucc (vsucc empty)) :=
  natural_ne_vsucc (vsucc_mem_omega empty_mem_omega)

private theorem three_comparison_alternatives (hAC : AxiomOfChoice V)
    (r : V → V → Prop) {P e : V} (he : IsInjectionFrom e omega P) :
    ∃ a, IsInjectionFrom a omega P ∧
      ((∀ i, i ∈ˢ (omega : V) → ∀ j, j ∈ˢ (omega : V) → i ∈ˢ j → r (value a i) (value a j)) ∨
       (∀ i, i ∈ˢ (omega : V) → ∀ j, j ∈ˢ (omega : V) → i ∈ˢ j → r (value a j) (value a i)) ∨
       (∀ i, i ∈ˢ (omega : V) → ∀ j, j ∈ˢ (omega : V) → i ∈ˢ j →
         ¬ r (value a i) (value a j) ∧ ¬ r (value a j) (value a i))) := by
  let f := comparisonColoring r e
  have hf := comparisonColoring_function r e
  obtain ⟨H, hH, hHinf, hhom⟩ := ramsey_subset hAC (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega)) (vsucc_mem_omega (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega)))
    (Subset.refl omega) omega_infiniteSet hf
  have hu := increasingEnumeration_infinite hH hHinf
  have huω : IsFunctionFrom (increasingEnumeration H) omega omega :=
    ⟨hu.1.1.1, hu.1.1.2.1, Subset.trans hu.1.1.2.2 hH⟩
  let a := compose e (increasingEnumeration H)
  have ha : IsInjectionFrom a omega P := he.comp ⟨huω, hu.1.2.1⟩
  have hv (i : V) (hi : i ∈ˢ (omega : V)) :
      value a i = value e (value (increasingEnumeration H) i) := value_compose_from he.1 huω hi
  obtain ⟨c, hc, hmono⟩ := (homogeneous_iff_monochromatic hf hH
    (subsetsOfSize_nonempty_of_infinite hHinf (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega)))).mp hhom
  have hcolor (i : V) (hi : i ∈ˢ (omega : V)) (j : V) (hj : j ∈ˢ (omega : V)) (hij : i ∈ˢ j) :
      (if r (value a i) (value a j) then empty
        else if r (value a j) (value a i) then vsucc empty else (vsucc (vsucc empty))) = c := by
    have hip := function_value_mem hu.1.1 hi
    have hjp := function_value_mem hu.1.1 hj
    have hlt := hu.orderPreserving.2 i hi j hj hij
    have hne : value (increasingEnumeration H) i ≠ value (increasingEnumeration H) j :=
      fun heq => (ordinal_natural (hH _ hjp)).not_mem_self (heq ▸ hlt)
    have h := hmono _ (mem_subsetsOfSize_two.mpr ⟨_, hip, _, hjp, hne, rfl⟩)
    rw [comparisonColoring_value r e (hH _ hip) (hH _ hjp) hlt] at h
    simpa only [hv i hi, hv j hj] using h
  have hcases : c = empty ∨ c = vsucc empty ∨ c = (vsucc (vsucc empty) : V) := by
    change c ∈ˢ vsucc (vsucc (vsucc empty)) at hc
    rcases mem_vsucc.mp hc with hc | heq
    · rcases mem_two_iff.mp hc with heq | heq
      · exact Or.inl heq
      · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr heq)
  refine ⟨a, ha, ?_⟩
  rcases hcases with hc0 | hc1 | hc2
  · refine Or.inl ?_
    intro i hi j hj hij
    apply Classical.byContradiction
    intro hnot
    have h := hcolor i hi j hj hij
    rw [ite_eq_right hnot, hc0] at h
    by_cases hr : r (value a j) (value a i)
    · rw [ite_eq_left hr] at h
      exact natural_ne_vsucc empty_mem_omega h.symm
    · rw [ite_eq_right hr] at h
      exact zero_ne_two h.symm
  · refine Or.inr (Or.inl ?_)
    intro i hi j hj hij
    have h := hcolor i hi j hj hij
    by_cases hr : r (value a i) (value a j)
    · rw [ite_eq_left hr, hc1] at h
      exact (natural_ne_vsucc empty_mem_omega h).elim
    · rw [ite_eq_right hr, hc1] at h
      apply Classical.byContradiction
      intro hn
      rw [ite_eq_right hn] at h
      exact one_ne_two h.symm
  · refine Or.inr (Or.inr ?_)
    intro i hi j hj hij
    have h := hcolor i hi j hj hij
    have hn : ¬ r (value a i) (value a j) := by
      intro hr
      rw [ite_eq_left hr, hc2] at h
      exact zero_ne_two h
    refine ⟨hn, ?_⟩
    intro hr
    rw [ite_eq_right hn, ite_eq_left hr, hc2] at h
    exact one_ne_two h

private theorem infinite_injection (hAC : AxiomOfChoice V) {P : V} (hP : InfiniteSet P) :
    CardinalLE (omega : V) P :=
  (cardinalLE_of_subset (omega_subset_cardinality hAC hP)).trans
    (cardinality_equinumerous hAC P).symm.cardinalLE

private theorem range_value {a P x : V} (ha : IsFunctionFrom a omega P) (hx : x ∈ˢ ran a) :
    ∃ i, i ∈ˢ (omega : V) ∧ value a i = x := by
  obtain ⟨i, hi⟩ := mem_ran.mp hx
  exact ⟨i, ha.2.1 ▸ mem_dom.mpr ⟨x, hi⟩, value_eq_of_pair ha.1 hi⟩

/-- **Source:** Jech, Chapter 9, Exercise 9.1(i), p.121.
**Statement:** Every infinite strict partial order has an infinite internal chain or an infinite internal antichain.
**Proof:** Three-color Ramsey thinning of a countable injection gives an increasing, decreasing, or pairwise-incomparable sequence; its actual range is the desired set.
**Formalization:** Chain and antichain use the inherited carrier-restricted order; the range has an actual bijection with omega.
**Axiom note:** AC supplies the initial countable injection and is passed explicitly to the proved Ramsey theorem. -/
theorem exercise_9_1_i (hAC : AxiomOfChoice V) {r : V → V → Prop} {P : V}
    (horder : IsStrictOrderOn r P) (hP : InfiniteSet P) :
    ∃ C, InfiniteSet C ∧ (IsChainOn r P C ∨ IsAntichainOn r P C) := by
  obtain ⟨e, he⟩ := infinite_injection hAC hP
  obtain ⟨a, ha, hcases⟩ := three_comparison_alternatives hAC r he
  have hcount : CountableSet (ran a) := EquinumerousSets.symm ⟨a, ha.toRange⟩
  refine ⟨ran a, hcount.infinite, ?_⟩
  have hchain (hinc : ∀ i, i ∈ˢ (omega : V) → ∀ j, j ∈ˢ (omega : V) → i ∈ˢ j →
      r (value a i) (value a j) ∨ r (value a j) (value a i)) : IsChainOn r P (ran a) := by
    refine ⟨ha.1.2.2, ⟨horder.mono ha.1.2.2, ?_⟩⟩
    intro x y hx hy
    obtain ⟨i, hi, rfl⟩ := range_value ha.1 hx
    obtain ⟨j, hj, rfl⟩ := range_value ha.1 hy
    rcases (ordinal_natural hi).trichotomy (ordinal_natural hj) with hij | heq | hji
    · rcases hinc i hi j hj hij with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl (congrArg (value a) heq))
    · rcases hinc j hj i hi hji with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
  rcases hcases with hinc | hdec | hanti
  · exact Or.inl (hchain (fun i hi j hj hij => Or.inl (hinc i hi j hj hij)))
  · exact Or.inl (hchain (fun i hi j hj hij => Or.inr (hdec i hi j hj hij)))
  · refine Or.inr ⟨ha.1.2.2, ?_⟩
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := range_value ha.1 hx
    obtain ⟨j, hj, rfl⟩ := range_value ha.1 hy
    rcases (ordinal_natural hi).trichotomy (ordinal_natural hj) with hij | heq | hji
    · exact (hanti i hi j hj hij).1
    · exact (hxy (congrArg (value a) heq)).elim
    · exact (hanti j hj i hi hji).2

/-- **Source:** Jech, Chapter 9, Exercise 9.1(ii), p.121.
**Statement:** Every infinite linear order admits an actual injective omega-sequence which is strictly increasing or strictly decreasing.
**Proof:** Apply the same three-color thinning; linearity and injectivity exclude the incomparable alternative at the first two positions.
**Formalization:** Both alternatives quantify over every strictly increasing pair of natural indices, and the witness is an internal graph. -/
theorem exercise_9_1_ii (hAC : AxiomOfChoice V) {r : V → V → Prop} {P : V}
    (horder : IsLinearOrderOn r P) (hP : InfiniteSet P) :
    ∃ a, IsInjectionFrom a omega P ∧
      ((∀ i, i ∈ˢ (omega : V) → ∀ j, j ∈ˢ (omega : V) → i ∈ˢ j → r (value a i) (value a j)) ∨
       (∀ i, i ∈ˢ (omega : V) → ∀ j, j ∈ˢ (omega : V) → i ∈ˢ j → r (value a j) (value a i))) := by
  obtain ⟨e, he⟩ := infinite_injection hAC hP
  obtain ⟨a, ha, hcases⟩ := three_comparison_alternatives hAC r he
  refine ⟨a, ha, ?_⟩
  rcases hcases with hinc | hdec | hanti
  · exact Or.inl hinc
  · exact Or.inr hdec
  · have h0 : (empty : V) ∈ˢ omega := empty_mem_omega
    have h1 := vsucc_mem_omega h0
    have hn := hanti empty h0 (vsucc empty) h1 (self_mem_vsucc empty)
    rcases horder.trichotomy (function_value_mem ha.1 h0) (function_value_mem ha.1 h1)
      with h | h | h
    · exact (hn.1 h).elim
    · exact (natural_ne_vsucc h0 (ha.value_injective h0 h1 h)).elim
    · exact (hn.2 h).elim

end Jech.Chapter09
