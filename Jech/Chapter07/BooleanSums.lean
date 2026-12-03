import Jech.Chapter07.BooleanCompleteness
import Jech.Chapter07.BooleanIdeals

/-!
# Values of sums, products, and finite requirements

## A unique bound gives a definite operation

The universal properties of a sum and a product specify at most
one element. We may therefore use their uniquely determined
values whenever they exist. The assignments below are total:
outside the existence domain they return zero and one respectively.
Every theorem using them as an actual sum or product supplies the
existence premise. This totalization lets Replacement form
function graphs without presuming that an arbitrary Boolean
algebra is complete.

No new set-theoretic choice principle enters this notation. The
bound is unique, and its graph is formed from that unique value.
In a complete algebra all carrier families satisfy the existence
premise. In any Boolean algebra all finite carrier families do.

### Combining two families

If $a=\sum F$ and $b=\sum G$, then $a+b$ is the sum of
$F\cup G$. Dually, the product of $F\cup G$ is the meet of
the two products. Beginning with the empty family and adjoining
one member proves existence for every internally finite family.
This is finiteness in the original sense of a bijection with a
natural ordinal; the induction principle was proved in Chapter 3.

Consequently an ideal contains the sum of any finite family of
its members, and a filter contains the product of any finite
family of its members. These facts justify the finite consistency
tests used to generate filters on an abstract Boolean algebra.

<details class="proof" markdown="1">
<summary>Proof of finite existence and finite closure</summary>

The join of two suprema bounds every member of either family.
Any common upper bound bounds both suprema and therefore their
join. Reverse these comparisons for products. A singleton has
its only member as both bounds, and the empty bounds are zero
and one. Induction by adjoining a singleton now proves finite
existence.

For ideal closure, use the same finite induction. The empty sum
is zero in the ideal. At an adjoining step, the new sum is the
join of the old sum and the new member, so ideal join closure
applies. The filter proof uses the empty product one and closure
under meets. Uniqueness identifies every stipulated supremum or
infimum with the bound produced by this induction.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, infinitary sum notation (7.22), p.82.
**Definition:** The unique Boolean supremum when it exists, with zero elsewhere.
**Rationale:** Provides a total assignment for forming actual internal graphs.
**Formalization:** Subsequent sum laws require existence; uniqueness prevents
this selector from adding a mathematical Choice premise. -/
noncomputable def booleanSum (hB : IsBooleanAlgebraOn B zero one join meet neg) (F : V) : V := by
  classical
  exact if h : ∃ a, IsBooleanSupremum hB F a then Classical.choose h else zero

/-- **Source:** Jech, Chapter 7, infinitary product notation (7.22), p.82.
**Definition:** The unique Boolean infimum when it exists, with one elsewhere.
**Rationale:** Totalizes product notation without asserting completeness.
**Formalization:** The value is used as a product only under its existence premise. -/
noncomputable def booleanProduct (hB : IsBooleanAlgebraOn B zero one join meet neg) (F : V) : V := by
  classical
  exact if h : ∃ a, IsBooleanInfimum hB F a then Classical.choose h else one

/-- **Source:** Jech, Chapter 7, sum value (7.22), p.82.
**Statement:** Whenever a supremum exists, the sum assignment satisfies its universal property.
**Proof:** Evaluate the existence branch and use its witnessing property.
**Formalization:** Existence is retained explicitly. -/
theorem booleanSum_spec {F : V} (h : ∃ a, IsBooleanSupremum hB F a) :
    IsBooleanSupremum hB F (booleanSum hB F) := by
  rw [booleanSum, dite_eq_left h]
  exact Classical.choose_spec h

/-- **Source:** Jech, Chapter 7, product value (7.22), p.82.
**Statement:** Whenever an infimum exists, the product assignment satisfies its universal property.
**Proof:** Evaluate the existence branch and use its witnessing property.
**Formalization:** Does not presume an arbitrary family has an infimum. -/
theorem booleanProduct_spec {F : V} (h : ∃ a, IsBooleanInfimum hB F a) :
    IsBooleanInfimum hB F (booleanProduct hB F) := by
  rw [booleanProduct, dite_eq_left h]
  exact Classical.choose_spec h

/-- **Source:** Jech, Chapter 7, uniquely specified sums, p.82.
**Statement:** A proved supremum equals the specified sum value.
**Proof:** Apply uniqueness to the specified and supplied supremum witnesses.
**Formalization:** Supports equations without additional choice of values. -/
theorem IsBooleanSupremum.sum_eq {F a : V} (ha : IsBooleanSupremum hB F a) :
    booleanSum hB F = a := (booleanSum_spec ⟨a, ha⟩).unique ha

/-- **Source:** Jech, Chapter 7, uniquely specified products, p.82.
**Statement:** A proved infimum equals the specified product value.
**Proof:** Apply uniqueness to the two infimum witnesses.
**Formalization:** The equality also covers finite and empty families. -/
theorem IsBooleanInfimum.product_eq {F a : V} (ha : IsBooleanInfimum hB F a) :
    booleanProduct hB F = a := (booleanProduct_spec ⟨a, ha⟩).unique ha

/-- **Source:** Jech, Chapter 7, empty values in (7.22), p.82.
**Statement:** The actual sum of the empty family is zero and its product is one.
**Proof:** Use the previously proved empty-family universal properties.
**Formalization:** Verifies both totalized assignments at the source boundary. -/
theorem boolean_empty_values (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    booleanSum hB empty = zero ∧ booleanProduct hB empty = one :=
  ⟨hB.empty_supremum.sum_eq, hB.empty_infimum.product_eq⟩

/-- **Source:** Jech, Chapter 7, singleton sums in (7.22), p.82.
**Statement:** An element is the supremum of its singleton family.
**Proof:** Reflexivity supplies the bound; any upper bound already bounds that element.
**Formalization:** The singleton is an actual internal set. -/
theorem IsBooleanAlgebraOn.singleton_supremum
    (hB : IsBooleanAlgebraOn B zero one join meet neg) {a : V} (ha : a ∈ˢ B) :
    IsBooleanSupremum hB (sing a) a := by
  refine ⟨fun x hx => (mem_sing.mp hx).symm ▸ ha, ha, ?_, ?_⟩
  · intro x hx
    rw [mem_sing.mp hx]
    exact hB.le_refl ha
  · intro b _ hu
    exact hu a (mem_sing.mpr rfl)

/-- **Source:** Jech, Chapter 7, singleton products in (7.22), p.82.
**Statement:** An element is the infimum of its singleton family.
**Proof:** Reflexivity and evaluation at the sole member give the universal property.
**Formalization:** Supplies the adjoining step for finite products. -/
theorem IsBooleanAlgebraOn.singleton_infimum
    (hB : IsBooleanAlgebraOn B zero one join meet neg) {a : V} (ha : a ∈ˢ B) :
    IsBooleanInfimum hB (sing a) a := by
  refine ⟨fun x hx => (mem_sing.mp hx).symm ▸ ha, ha, ?_, ?_⟩
  · intro x hx
    rw [mem_sing.mp hx]
    exact hB.le_refl ha
  · intro b _ hl
    exact hl a (mem_sing.mpr rfl)

/-- **Source:** Jech, Chapter 7, finite combination of sums, p.82.
**Statement:** The supremum of the union of two families is the join
of their existing suprema.
**Proof:** A common upper bound bounds both old suprema and their join.
**Formalization:** Makes no completeness assumption on either family beyond its supplied bound. -/
theorem IsBooleanSupremum.union {F G a b : V}
    (ha : IsBooleanSupremum hB F a) (hb : IsBooleanSupremum hB G b) :
    IsBooleanSupremum hB (binUnion F G) (join a b) := by
  refine ⟨?_, hB.join_closed ha.2.1 hb.2.1, ?_, ?_⟩
  · intro x hx
    exact (mem_binUnion.mp hx).elim (ha.1 x) (hb.1 x)
  · intro x hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact hB.le_trans (ha.1 x hx) ha.2.1 (hB.join_closed ha.2.1 hb.2.1)
        (ha.2.2.1 x hx) (hB.le_join_left ha.2.1 hb.2.1)
    · exact hB.le_trans (hb.1 x hx) hb.2.1 (hB.join_closed ha.2.1 hb.2.1)
        (hb.2.2.1 x hx) (hB.le_join_right ha.2.1 hb.2.1)
  · intro z hz hu
    exact hB.join_le ha.2.1 hb.2.1 hz
      (ha.2.2.2 z hz (fun x hx => hu x (mem_binUnion.mpr (Or.inl hx))))
      (hb.2.2.2 z hz (fun x hx => hu x (mem_binUnion.mpr (Or.inr hx))))

/-- **Source:** Jech, Chapter 7, finite combination of products, p.82.
**Statement:** The infimum of the union of two families is the meet
of their existing infima.
**Proof:** A common lower bound lies below both old infima and their meet.
**Formalization:** Includes overlaps and empty families. -/
theorem IsBooleanInfimum.union {F G a b : V}
    (ha : IsBooleanInfimum hB F a) (hb : IsBooleanInfimum hB G b) :
    IsBooleanInfimum hB (binUnion F G) (meet a b) := by
  refine ⟨?_, hB.meet_closed ha.2.1 hb.2.1, ?_, ?_⟩
  · intro x hx
    exact (mem_binUnion.mp hx).elim (ha.1 x) (hb.1 x)
  · intro x hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact hB.le_trans (hB.meet_closed ha.2.1 hb.2.1) ha.2.1 (ha.1 x hx)
        (hB.meet_le_left ha.2.1 hb.2.1) (ha.2.2.1 x hx)
    · exact hB.le_trans (hB.meet_closed ha.2.1 hb.2.1) hb.2.1 (hb.1 x hx)
        (hB.meet_le_right ha.2.1 hb.2.1) (hb.2.2.1 x hx)
  · intro z hz hl
    exact hB.le_meet hz ha.2.1 hb.2.1
      (ha.2.2.2 z hz (fun x hx => hl x (mem_binUnion.mpr (Or.inl hx))))
      (hb.2.2.2 z hz (fun x hx => hl x (mem_binUnion.mpr (Or.inr hx))))

/-- **Source:** Jech, Chapter 7, finite sum and product existence, pp.80,82.
**Statement:** Every internally finite carrier family has both a supremum and infimum.
**Proof:** Induct by adjoining one member, using the empty bounds and
the proved union rules.
**Formalization:** FiniteSet retains its internal finite-bijection meaning. -/
theorem finite_boolean_bounds (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {F : V} (hf : FiniteSet F) (hF : F ⊆ˢ B) :
    (∃ a, IsBooleanSupremum hB F a) ∧ (∃ a, IsBooleanInfimum hB F a) := by
  apply finiteSet_induction (fun F => F ⊆ˢ B →
    (∃ a, IsBooleanSupremum hB F a) ∧ (∃ a, IsBooleanInfimum hB F a)) ?_ ?_ hf hF
  · intro _
    exact ⟨⟨zero, hB.empty_supremum⟩, ⟨one, hB.empty_infimum⟩⟩
  · intro G x _ ih hGx
    have hG : G ⊆ˢ B := fun y hy => hGx y (mem_binUnion.mpr (Or.inl hy))
    have hx := hGx x (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)))
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ih hG
    exact ⟨⟨join a x, ha.union (hB.singleton_supremum hx)⟩,
      ⟨meet b x, hb.union (hB.singleton_infimum hx)⟩⟩

/-- **Source:** Jech, Chapter 7, actual finite sums and products, pp.80,82.
**Statement:** The specified sum and product assignments are genuine bounds
on every finite carrier family.
**Proof:** Apply their specification theorems to the proved finite existence.
**Formalization:** Connects the total notation to internally finite families. -/
theorem finite_boolean_values (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {F : V} (hf : FiniteSet F) (hF : F ⊆ˢ B) :
    IsBooleanSupremum hB F (booleanSum hB F) ∧
      IsBooleanInfimum hB F (booleanProduct hB F) :=
  ⟨booleanSum_spec (finite_boolean_bounds hB hf hF).1,
    booleanProduct_spec (finite_boolean_bounds hB hf hF).2⟩

/-- **Source:** Jech, Chapter 7, finite closure of Boolean ideals, p.80.
**Statement:** Any supremum of a finite family of ideal members belongs to the ideal.
**Proof:** Induct using zero and binary join closure; uniqueness identifies the given bound.
**Formalization:** Uses the actual internal family rather than a presumed enumeration. -/
theorem IsBooleanIdeal.finite_sup_mem {I F a : V} (hI : IsBooleanIdeal hB I)
    (hf : FiniteSet F) (hF : F ⊆ˢ I) (ha : IsBooleanSupremum hB F a) : a ∈ˢ I := by
  have h : ∀ {F : V}, FiniteSet F → F ⊆ˢ I →
      ∃ b, IsBooleanSupremum hB F b ∧ b ∈ˢ I := by
    intro F hf
    apply finiteSet_induction (fun F => F ⊆ˢ I →
      ∃ b, IsBooleanSupremum hB F b ∧ b ∈ˢ I) ?_ ?_ hf
    · intro _
      exact ⟨zero, hB.empty_supremum, hI.zero_mem⟩
    · intro G x _ ih hGx
      have hx := hGx x (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)))
      obtain ⟨b, hb, hbi⟩ := ih (fun y hy => hGx y (mem_binUnion.mpr (Or.inl hy)))
      exact ⟨join b x, hb.union (hB.singleton_supremum (hI.subset x hx)), hI.join_mem hbi hx⟩
  obtain ⟨b, hb, hbi⟩ := h hf hF
  exact ha.unique hb ▸ hbi

/-- **Source:** Jech, Chapter 7, finite closure of Boolean filters, p.80.
**Statement:** Any infimum of a finite family of filter members belongs to the filter.
**Proof:** Induct using one and binary meet closure, then use uniqueness.
**Formalization:** Includes the empty product and overlapping finite requirements. -/
theorem IsBooleanFilter.finite_inf_mem {U F a : V} (hU : IsBooleanFilter hB U)
    (hf : FiniteSet F) (hF : F ⊆ˢ U) (ha : IsBooleanInfimum hB F a) : a ∈ˢ U := by
  have h : ∀ {F : V}, FiniteSet F → F ⊆ˢ U →
      ∃ b, IsBooleanInfimum hB F b ∧ b ∈ˢ U := by
    intro F hf
    apply finiteSet_induction (fun F => F ⊆ˢ U →
      ∃ b, IsBooleanInfimum hB F b ∧ b ∈ˢ U) ?_ ?_ hf
    · intro _
      exact ⟨one, hB.empty_infimum, hU.one_mem⟩
    · intro G x _ ih hGx
      have hx := hGx x (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)))
      obtain ⟨b, hb, hbu⟩ := ih (fun y hy => hGx y (mem_binUnion.mpr (Or.inl hy)))
      exact ⟨meet b x, hb.union (hB.singleton_infimum (hU.subset x hx)), hU.meet_mem hbu hx⟩
  obtain ⟨b, hb, hbu⟩ := h hf hF
  exact ha.unique hb ▸ hbu

end Jech.Chapter07
