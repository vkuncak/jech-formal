import Jech.Chapter07.BooleanInfinitaryLaws
import Jech.Chapter05.IndexedCardinals

/-!
# The two sides of indexed distributivity

## Rows and genuine choice graphs

To formulate an infinite distributive law, let an internal
function $F$ assign to each index $i\in I$ a set of Boolean
elements. Form the sum of each row $F(i)$ and then the product
of those sums. For the other side, take all actual functions
$f$ with domain $I$ satisfying $f(i)\in F(i)$. For each
such choice graph form the product of its range, and finally
sum all these branch products.

Thus the two values are

$$L(F)=\prod_{i\in I}\sum F(i),\qquad
  R(F)=\sum_{f\in\prod_{i\in I}F(i)}\prod_{i\in I}f(i).$$

The notation refers throughout to actual set families, image
sets, and function graphs. Completeness of the Boolean algebra
supplies their sums and products. The product of choice sets
is the internal indexed product already constructed in
Chapter 5; its nonemptiness is not silently assumed.

Always $R(F)\le L(F)$. A branch product lies below each of
its selected entries, hence below the sum of that row. It
therefore lies below the product of the row sums; so does the
sum of all branch products. Distributivity asserts the reverse
inequality as well. Empty index sets and empty rows remain
within these definitions and their usual empty-bound conventions.

<details class="proof" markdown="1">
<summary>Proof of the unconditional inequality</summary>

The range of a choice graph is contained in the Boolean carrier,
because each value belongs to its corresponding carrier row.
Its product lies below each selected value. That value is a
summand of the corresponding row sum. Hence the product is a
lower bound of every row sum and lies below their greatest
lower bound. Applying this to every branch makes the left
side an upper bound of all branch products, and their least
upper bound lies below it. No choice of a branch is used.

</details>

## Positive row decisions

For one row $S$, a positive element may be refined either below
a member of $S$ or below the complement of $\sum S$. These
possibilities form an open dense family. Indeed, if its meet
with the row sum is nonzero, distribution of that finite meet
through the sum produces a nonzero meet with an individual
row member. If the meet is zero, it already lies below the
complement of the row sum.

With the explicit Axiom of Choice, take a partition inside
this dense family. Every piece then has one of the two stated
forms. This supplies genuine positive partitions even when a
row contains zero or is empty, and will make the converse
direction of Lemma 7.16 cover all boundary cases.
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, row sums in equation (7.28), p.85.
**Definition:** The actual image of the index set under the assignment of each row's sum.
**Rationale:** This is the family whose product forms the left side of distributivity.
**Formalization:** An internal image set, retaining empty index families. -/
noncomputable def booleanRowSums
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (I F : V) : V :=
  image (fun i => booleanSum hB (value F i)) I

/-- **Source:** Jech, Chapter 7, branch products in equation (7.28), p.85.
**Definition:** The image of all actual indexed choice graphs under the product of their ranges.
**Rationale:** Each branch chooses one entry per row and contributes their Boolean product.
**Formalization:** Uses the established internal indexedProduct, without assuming it nonempty. -/
noncomputable def booleanBranchProducts
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (I F : V) : V :=
  image (fun f => booleanProduct hB (ran f)) (indexedProduct I F)

/-- **Source:** Jech, Chapter 7, left side of (7.28), p.85.
**Definition:** The product of the actual family of row sums.
**Rationale:** Requires all row-sum conditions simultaneously.
**Formalization:** Its bound specification is verified under completeness. -/
noncomputable def booleanProductOfSums
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (I F : V) : V :=
  booleanProduct hB (booleanRowSums hB I F)

/-- **Source:** Jech, Chapter 7, right side of (7.28), p.85.
**Definition:** The sum of the actual family of choice-branch products.
**Rationale:** Allows one complete selection of row entries at a time.
**Formalization:** The value is defined even if there are no choice graphs; the corresponding sum is then zero. -/
noncomputable def booleanSumOfProducts
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (I F : V) : V :=
  booleanSum hB (booleanBranchProducts hB I F)

/-- **Source:** Jech, Chapter 7, carrier conditions for (7.28), p.85.
**Statement:** Each row of the internal family is a subset of the Boolean carrier.
**Proof:** Evaluate its function-into-power-set certificate.
**Formalization:** Converts the exact graph typing into the row bounds. -/
theorem booleanRow_subset {I F i : V} (hF : IsFunctionFrom F I (power B)) (hi : i ∈ˢ I) :
    value F i ⊆ˢ B := mem_power.mp (function_value_mem hF hi)

/-- **Source:** Jech, Chapter 7, choice graphs in (7.28), p.85.
**Statement:** A choice graph through carrier rows is a function from the index set into the Boolean carrier.
**Proof:** Each range value is evaluated at a domain index and lies in its carrier row.
**Formalization:** Proves the actual range bound used by the branch product. -/
theorem booleanSelection_function {I F f : V} (hF : IsFunctionFrom F I (power B))
    (hf : f ∈ˢ indexedProduct I F) : IsFunctionFrom f I B := by
  have hh := mem_indexedProduct.mp hf
  refine ⟨hh.1, hh.2.1, ?_⟩
  intro x hx
  obtain ⟨i, hix⟩ := mem_ran.mp hx
  have hi : i ∈ˢ I := hh.2.1 ▸ mem_dom.mpr ⟨x, hix⟩
  have he := value_eq_of_pair hh.1 hix
  exact he ▸ booleanRow_subset hF hi _ (hh.2.2 i hi)

/-- **Source:** Jech, Chapter 7, row-sum family carrier bound, p.85.
**Statement:** Under completeness, all the row sums belong to the Boolean carrier.
**Proof:** Each row is a carrier family, so its specified supremum is a carrier member.
**Formalization:** Supplies the actual family bound needed for the outer product. -/
theorem booleanRowSums_subset (hc : IsCompleteBooleanAlgebra hB) {I F : V}
    (hF : IsFunctionFrom F I (power B)) : booleanRowSums hB I F ⊆ˢ B := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  exact (booleanSum_spec (hc _ (booleanRow_subset hF hi)).1).2.1

/-- **Source:** Jech, Chapter 7, branch-product family carrier bound, p.85.
**Statement:** Every branch product belongs to the Boolean carrier under completeness.
**Proof:** Its choice graph has carrier-bounded range, whose product exists.
**Formalization:** Supplies the actual family bound needed for the outer sum. -/
theorem booleanBranchProducts_subset (hc : IsCompleteBooleanAlgebra hB) {I F : V}
    (hF : IsFunctionFrom F I (power B)) : booleanBranchProducts hB I F ⊆ˢ B := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hx
  exact (booleanProduct_spec (hc _ (booleanSelection_function hF hf).2.2).2).2.1

/-- **Source:** Jech, Chapter 7, genuine product on the left of (7.28), p.85.
**Statement:** The product-of-sums value has the actual infimum universal property.
**Proof:** Apply completeness to the verified row-sum carrier family.
**Formalization:** Includes all empty-index and empty-row cases. -/
theorem booleanProductOfSums_spec (hc : IsCompleteBooleanAlgebra hB) {I F : V}
    (hF : IsFunctionFrom F I (power B)) :
    IsBooleanInfimum hB (booleanRowSums hB I F) (booleanProductOfSums hB I F) :=
  booleanProduct_spec (hc _ (booleanRowSums_subset hc hF)).2

/-- **Source:** Jech, Chapter 7, genuine sum on the right of (7.28), p.85.
**Statement:** The sum-of-products value has the actual supremum universal property.
**Proof:** Apply completeness to the verified branch-product carrier family.
**Formalization:** Does not assume the indexed product contains any function. -/
theorem booleanSumOfProducts_spec (hc : IsCompleteBooleanAlgebra hB) {I F : V}
    (hF : IsFunctionFrom F I (power B)) :
    IsBooleanSupremum hB (booleanBranchProducts hB I F) (booleanSumOfProducts hB I F) :=
  booleanSum_spec (hc _ (booleanBranchProducts_subset hc hF)).1

/-- **Source:** Jech, Chapter 7, the always valid inequality in Lemma 7.16, pp.85–86.
**Statement:** The sum of branch products is always below the product of row sums.
**Proof:** Each branch product is below its selected entry in every row and hence below every row sum; use both outer bound properties.
**Formalization:** No distributivity assumption or Choice premise is used. -/
theorem boolean_distributivity_le (hc : IsCompleteBooleanAlgebra hB) {I F : V}
    (hF : IsFunctionFrom F I (power B)) :
    BooleanLE zero meet neg (booleanSumOfProducts hB I F) (booleanProductOfSums hB I F) := by
  have hL := booleanProductOfSums_spec hc hF
  have hR := booleanSumOfProducts_spec hc hF
  apply hR.2.2.2 _ hL.2.1
  intro z hz
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hz
  have hfun := booleanSelection_function hF hf
  have hp := booleanProduct_spec (hc _ hfun.2.2).2
  apply hL.2.2.2 _ hp.2.1
  intro s hs
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
  have hrow := booleanSum_spec (hc _ (booleanRow_subset hF hi)).1
  have hval := (mem_indexedProduct.mp hf).2.2 i hi
  exact hB.le_trans hp.2.1 (booleanRow_subset hF hi _ hval) hrow.2.1
    (hp.2.2.1 _ (value_mem_ran hfun.1 (hfun.2.1.symm ▸ hi)))
    (hrow.2.2.1 _ hval)

/-- **Source:** Jech, Chapter 7, extracting a nonzero summand, Lemma 7.16, p.85.
**Statement:** A nonzero supremum has a nonzero family member.
**Proof:** If all members were zero, zero would be an upper bound and the supremum would be zero.
**Formalization:** Gives one existential witness without simultaneous Choice. -/
theorem IsBooleanSupremum.exists_ne_zero {F a : V} (ha : IsBooleanSupremum hB F a)
    (hne : a ≠ zero) : ∃ x, x ∈ˢ F ∧ x ≠ zero := by
  apply Classical.byContradiction
  intro hn
  apply hne
  apply (hB.le_zero_iff ha.2.1).mp
  apply ha.2.2.2 zero hB.zero_mem
  intro x hx
  have he : x = zero := Classical.byContradiction (fun h => hn ⟨x, hx, h⟩)
  exact he.symm ▸ hB.le_refl hB.zero_mem

/-- **Source:** Jech, Chapter 7, sums of dense families in Lemma 7.16, p.85.
**Statement:** Every dense Boolean subset has supremum one.
**Proof:** Every competing upper bound passes the dense comparison test against one.
**Formalization:** Proves this particular supremum without ambient completeness. -/
theorem IsDenseBooleanSubset.supremum_one {D : V} (hD : IsDenseBooleanSubset hB D) :
    IsBooleanSupremum hB D one := by
  refine ⟨hD.1, hB.one_mem, fun x hx => hB.le_one (hD.1 x hx), ?_⟩
  intro b hb hu
  exact hD.order_detect hB.one_mem hb (fun x hx _ => hu x hx)

/-- **Source:** Jech, Chapter 7, local dense row sums in Lemma 7.16, p.85.
**Statement:** Meeting a dense family with u gives a family with supremum u.
**Proof:** Distribute the finite meet with u over the dense family's supremum one.
**Formalization:** Zero and empty-family boundaries follow from the verified universal properties. -/
theorem IsDenseBooleanSubset.meet_supremum {D u : V} (hD : IsDenseBooleanSubset hB D)
    (hu : u ∈ˢ B) : IsBooleanSupremum hB (image (fun x => meet u x) D) u := by
  have hh := hD.supremum_one.meet_left hu
  simpa only [hB.meet_one hu] using hh

/-- **Source:** Jech, Chapter 7, positive row refinements in Lemma 7.16, pp.85–86.
**Definition:** Positive elements below a row member or below the complement of the row sum.
**Rationale:** Adds the outside-row alternative so that a genuine partition of one can be used even when the row sum is not one.
**Formalization:** Zero is excluded from the separated carrier. -/
noncomputable def booleanRowDecisionFamily
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (S : V) : V :=
  sep (booleanPositive B zero) (fun b =>
    (∃ x, x ∈ˢ S ∧ BooleanLE zero meet neg b x) ∨
      BooleanLE zero meet neg b (neg (booleanSum hB S)))

/-- **Source:** Jech, Chapter 7, dense refinement before a common partition, Lemma 7.16, pp.85–86.
**Statement:** The positive row-decision family is open dense for every carrier row.
**Proof:** Downward closure is transitivity. A positive meet with the row sum has a nonzero individual meet summand; a zero meet gives the complementary alternative.
**Formalization:** Handles rows containing zero and empty rows without placing zero in an antichain. -/
theorem booleanRowDecisionFamily_openDense (hc : IsCompleteBooleanAlgebra hB) {S : V}
    (hS : S ⊆ˢ B) : IsOpenDenseBooleanSubset hB (booleanRowDecisionFamily hB S) := by
  classical
  have hs := booleanSum_spec (hc S hS).1
  refine ⟨⟨sep_subset, ?_⟩, ?_, ?_⟩
  · intro p hp q hq hpq
    have hq' := mem_sep.mp hq
    have hpB := (mem_booleanPositive.mp hp).1
    have hqB := (mem_booleanPositive.mp hq'.1).1
    refine mem_sep.mpr ⟨hp, ?_⟩
    rcases hq'.2 with h | h
    · obtain ⟨x, hx, hqx⟩ := h
      exact Or.inl ⟨x, hx, hB.le_trans hpB hqB (hS x hx) hpq hqx⟩
    · exact Or.inr (hB.le_trans hpB hqB (hB.neg_closed hs.2.1) hpq h)
  · intro x hx
    exact (mem_booleanPositive.mp (mem_sep.mp hx).1).1
  · intro b hb hbne
    by_cases hz : meet b (booleanSum hB S) = zero
    · exact ⟨b, mem_sep.mpr ⟨mem_booleanPositive.mpr ⟨hb, hbne⟩,
        Or.inr ((hB.disjoint_iff_le_neg hb hs.2.1).mp hz)⟩, hbne, hB.le_refl hb⟩
    · obtain ⟨z, hzmem, hzne⟩ := (hs.meet_left hb).exists_ne_zero hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hzmem
      exact ⟨meet b x, mem_sep.mpr ⟨mem_booleanPositive.mpr
        ⟨hB.meet_closed hb (hS x hx), hzne⟩,
        Or.inl ⟨x, hx, hB.meet_le_right hb (hS x hx)⟩⟩,
        hzne, hB.meet_le_left hb (hS x hx)⟩

/-- **Source:** Jech, Chapter 7, positive partitions deciding a row, Lemma 7.16, pp.85–86.
**Statement:** Every carrier row admits a partition whose pieces are below a row member or below the complement of its sum.
**Proof:** Take a partition inside the verified open dense row-decision family.
**Formalization:** Provides genuine positive pieces for the source's refinement argument, including empty rows.
**Axiom note:** AC is explicit and used only for the maximal-antichain construction. -/
theorem boolean_row_partition (hAC : AxiomOfChoice V) (hc : IsCompleteBooleanAlgebra hB)
    {S : V} (hS : S ⊆ˢ B) :
    ∃ W, IsBooleanPartition hB W one ∧ ∀ w, w ∈ˢ W →
      (∃ x, x ∈ˢ S ∧ BooleanLE zero meet neg w x) ∨
        BooleanLE zero meet neg w (neg (booleanSum hB S)) := by
  obtain ⟨W, hW, hWD⟩ := denseBooleanSubset_contains_partition hAC
    (booleanRowDecisionFamily_openDense hc hS).2
  exact ⟨W, hW, fun w hw => (mem_sep.mp (hWD w hw)).2⟩

end Jech.Chapter07
