import Jech.Chapter04.RealOrdinalAdditiveLaws

/-!
# Extended nonnegative ordinal rational cuts

The nonnegative cuts form the finite part of the carrier. The whole
ordinal rational set is the infinite cut. Addition retains the same
bounded rational-sum formula at infinity. Suprema are unions with zero
adjoined, and infima are suprema of the bounded sets of lower bounds.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, measure-value prerequisite for pp. 42, 44.
**Definition:** Positive infinity is the whole internal rational carrier,
viewed as an unbounded lower cut.
**Rationale:** Finite real lower cuts are proper subsets of this set.
**Formalization:** This is an existing internal set, not a new primitive value type. -/
noncomputable def ennOrdinalTop : V := rationalOrdinalSet

/-- **Source:** Jech, Chapter 4, nonnegative extended measure values,
pp. 42, 44. **Definition:** The value carrier consists of the nonnegative
real cuts together with the infinite cut.
**Rationale:** Countable measures and sums may be infinite.
**Formalization:** Separation and binary union give an actual bounded carrier. -/
noncomputable def ennOrdinalSet : V :=
  binUnion (sep realOrdinalSet (fun x : V => realOrdinalZero ⊆ˢ x)) (sing ennOrdinalTop)

/-- **Source:** Jech, Chapter 4, finite and infinite measure values,
pp. 42, 44. **Statement:** An extended nonnegative value is either a
nonnegative real cut or infinity.
**Proof:** Unpack the carrier's Separation and union construction.
**Formalization:** The finite case retains the original real set itself. -/
theorem mem_ennOrdinalSet {x : V} :
    x ∈ˢ (ennOrdinalSet : V) ↔ (x ∈ˢ (realOrdinalSet : V) ∧ realOrdinalZero ⊆ˢ x) ∨ x = ennOrdinalTop := by
  rw [ennOrdinalSet, mem_binUnion, mem_sep, mem_sing]

/-- **Source:** Jech, Chapter 4, finite values remain distinct from
infinity, pp. 42, 44. **Statement:** A genuine real cut is not the whole
rational carrier.
**Proof:** Its excluded rational witnesses properness.
**Formalization:** Establishes that adjoining infinity does not identify finite values. -/
theorem real_ne_ennOrdinalTop {x : V} (hx : x ∈ˢ (realOrdinalSet : V)) : x ≠ ennOrdinalTop := by
  intro he
  obtain ⟨q, hq, hqx⟩ := (mem_dedekindCuts.mp hx).excluded
  exact hqx (he.symm ▸ hq)

/-- **Source:** Jech, Chapter 4, the zero measure value, pp. 42, 44.
**Statement:** The existing real zero is an extended nonnegative value.
**Proof:** It is a real and contains itself as a cut.
**Formalization:** No separate zero representation is introduced. -/
theorem realOrdinalZero_mem_ennOrdinalSet : (realOrdinalZero : V) ∈ˢ ennOrdinalSet :=
  mem_ennOrdinalSet.mpr (Or.inl ⟨realOrdinalZero_mem, Subset.refl _⟩)

/-- **Source:** Jech, Chapter 4, probability measure values, p. 44.
**Statement:** The existing real one is an extended nonnegative value.
**Proof:** Its positivity supplies nonnegativity.
**Formalization:** The probability normalization uses the same real one. -/
theorem realOrdinalOne_mem_ennOrdinalSet : (realOrdinalOne : V) ∈ˢ ennOrdinalSet :=
  mem_ennOrdinalSet.mpr (Or.inl ⟨realOrdinalOne_mem, realOrdinalZero_lt_one.1⟩)

/-- **Source:** Jech, Chapter 4, infinite measure values, pp. 42, 44.
**Statement:** Infinity belongs to the extended nonnegative carrier.
**Proof:** It is the adjoined singleton member.
**Formalization:** This also supplies a largest possible measure value. -/
theorem ennOrdinalTop_mem_ennOrdinalSet : (ennOrdinalTop : V) ∈ˢ ennOrdinalSet :=
  mem_ennOrdinalSet.mpr (Or.inr rfl)

/-- **Source:** Jech, Chapter 4, order bounds on measure values,
pp. 42, 44. **Statement:** Every extended nonnegative value lies below
infinity, meaning that its lower set is a subset of the rational carrier.
**Proof:** Finite cuts have that bound; infinity has it reflexively.
**Formalization:** Extended comparison remains actual set inclusion. -/
theorem ennOrdinal_subset_top {x : V} (hx : x ∈ˢ (ennOrdinalSet : V)) : x ⊆ˢ ennOrdinalTop := by
  rcases mem_ennOrdinalSet.mp hx with h | rfl
  · exact (mem_dedekindCuts.mp h.1).subset
  · exact Subset.refl _

/-- **Source:** Jech, Chapter 4, nonnegativity of measure values,
pp. 42, 44. **Statement:** Every extended nonnegative value contains
the zero cut.
**Proof:** This is part of the finite case; zero is also contained in
the whole rational carrier.
**Formalization:** Supplies the least-element inequality uniformly at infinity. -/
theorem ennOrdinal_nonnegative {x : V} (hx : x ∈ˢ (ennOrdinalSet : V)) : (realOrdinalZero : V) ⊆ˢ x := by
  rcases mem_ennOrdinalSet.mp hx with h | rfl
  · exact h.2
  · exact (mem_dedekindCuts.mp realOrdinalZero_mem).subset

/-- **Source:** Jech, Chapter 4, finite extended measure values,
pp. 42, 44. **Statement:** An extended value unequal to infinity is a
nonnegative real.
**Proof:** Eliminate the infinite alternative of the membership criterion.
**Formalization:** This is the bridge to existing real arithmetic. -/
theorem ennOrdinal_finite_of_ne_top {x : V} (hx : x ∈ˢ (ennOrdinalSet : V)) (hne : x ≠ ennOrdinalTop) :
    x ∈ˢ (realOrdinalSet : V) ∧ realOrdinalZero ⊆ˢ x := by
  rcases mem_ennOrdinalSet.mp hx with h | h
  · exact h
  · exact (hne h).elim

/-- **Source:** Jech, Chapter 4, linear comparison of extended values,
pp. 42, 44. **Statement:** Any two extended nonnegative values are
comparable by inclusion.
**Proof:** Finite values use real linearity, and infinity is largest.
**Formalization:** Retains the same order representation in both cases. -/
theorem ennOrdinal_subset_total {x y : V} (hx : x ∈ˢ (ennOrdinalSet : V))
    (hy : y ∈ˢ (ennOrdinalSet : V)) : x ⊆ˢ y ∨ y ⊆ˢ x := by
  rcases mem_ennOrdinalSet.mp hx with hx' | rfl
  · rcases mem_ennOrdinalSet.mp hy with hy' | rfl
    · exact (mem_dedekindCuts.mp hx'.1).subset_total rationalOrdinalLT_linearOrder
        (mem_dedekindCuts.mp hy'.1)
    · exact Or.inl (ennOrdinal_subset_top hx)
  · exact Or.inr (ennOrdinal_subset_top hy)

/-- **Source:** Jech, Chapter 4, lower-set representation of extended
measure values, pp. 42, 44. **Statement:** Extended values are downward
closed in the rational order.
**Proof:** Use the finite cut law or membership in the whole rational carrier.
**Formalization:** This property survives arbitrary unions. -/
theorem ennOrdinal_downward {A x y : V} (hA : A ∈ˢ (ennOrdinalSet : V))
    (hx : x ∈ˢ (rationalOrdinalSet : V)) (hy : y ∈ˢ A) (hxy : RationalOrdinalLT x y) : x ∈ˢ A := by
  rcases mem_ennOrdinalSet.mp hA with h | rfl
  · exact (mem_dedekindCuts.mp h.1).downward x hx y hy hxy
  · exact hx

/-- **Source:** Jech, Chapter 4, rounded extended lower cuts,
pp. 42, 44. **Statement:** Every member of an extended lower cut has
a larger member of that cut.
**Proof:** Finite cuts are rounded; the rational carrier has no upper endpoint.
**Formalization:** Infinity therefore obeys the same lower-cut rounding law. -/
theorem ennOrdinal_rounded {A x : V} (hA : A ∈ˢ (ennOrdinalSet : V)) (hx : x ∈ˢ A) :
    ∃ y, y ∈ˢ A ∧ RationalOrdinalLT x y := by
  rcases mem_ennOrdinalSet.mp hA with h | rfl
  · exact (mem_dedekindCuts.mp h.1).rounded x hx
  · exact rationalOrdinalNoEndpoints.above x hx

/-- **Source:** Jech, Chapter 4, suprema of measure values,
pp. 42, 44. **Definition:** The extended supremum is the union of the
family with the zero cut included.
**Rationale:** Allows unbounded and empty families; the empty supremum is zero.
**Formalization:** The construction is entirely within the rational power set. -/
noncomputable def ennOrdinalSup (S : V) : V := binUnion realOrdinalZero (sUnion S)

/-- **Source:** Jech, Chapter 4, construction of arbitrary extended
suprema, pp. 42, 44. **Statement:** The supremum of any internal family
of extended nonnegative values is again such a value.
**Proof:** Its union is inhabited, downward closed, and rounded; it is
either the whole rational carrier or a genuine nonnegative real cut.
**Formalization:** Does not assume a finite real upper bound. -/
theorem ennOrdinalSup_mem {S : V} (hS : S ⊆ˢ (ennOrdinalSet : V)) : ennOrdinalSup S ∈ˢ (ennOrdinalSet : V) := by
  classical
  have hzero : (realOrdinalZero : V) ⊆ˢ ennOrdinalSup S := fun _ hx => mem_binUnion.mpr (Or.inl hx)
  have hsub : ennOrdinalSup S ⊆ˢ (rationalOrdinalSet : V) := by
    intro x hx
    rcases mem_binUnion.mp hx with h | h
    · exact (mem_dedekindCuts.mp realOrdinalZero_mem).subset x h
    · obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp h
      exact ennOrdinal_subset_top (hS A hA) x hxA
  by_cases he : ennOrdinalSup S = (ennOrdinalTop : V)
  · exact mem_ennOrdinalSet.mpr (Or.inr he)
  apply mem_ennOrdinalSet.mpr
  refine Or.inl ⟨mem_dedekindCuts.mpr ⟨hsub, ?_, ?_, ?_, ?_⟩, hzero⟩
  · obtain ⟨x, hx⟩ := (mem_dedekindCuts.mp (realOrdinalZero_mem (V := V))).inhabited
    exact ⟨x, hzero x hx⟩
  · apply Classical.byContradiction
    intro hnone
    apply he
    apply Subset.antisymm hsub
    intro x hx
    apply Classical.byContradiction
    intro hnx
    exact hnone ⟨x, hx, hnx⟩
  · intro x hx y hy hxy
    rcases mem_binUnion.mp hy with h | h
    · exact mem_binUnion.mpr (Or.inl ((mem_dedekindCuts.mp realOrdinalZero_mem).downward x hx y h hxy))
    · obtain ⟨A, hA, hyA⟩ := mem_sUnion.mp h
      exact mem_binUnion.mpr (Or.inr (mem_sUnion.mpr ⟨A, hA, ennOrdinal_downward (hS A hA) hx hyA hxy⟩))
  · intro x hx
    rcases mem_binUnion.mp hx with h | h
    · obtain ⟨y, hy, hxy⟩ := (mem_dedekindCuts.mp realOrdinalZero_mem).rounded x h
      exact ⟨y, mem_binUnion.mpr (Or.inl hy), hxy⟩
    · obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp h
      obtain ⟨y, hy, hxy⟩ := ennOrdinal_rounded (hS A hA) hxA
      exact ⟨y, mem_binUnion.mpr (Or.inr (mem_sUnion.mpr ⟨A, hA, hy⟩)), hxy⟩

/-- **Source:** Jech, Chapter 4, upper-bound property of extended
suprema, pp. 42, 44. **Statement:** Each constituent is below the
constructed supremum.
**Proof:** Include it in the family union and then in the supremum.
**Formalization:** This inclusion holds directly from the construction. -/
theorem subset_ennOrdinalSup {S A : V} (hA : A ∈ˢ S) : A ⊆ˢ ennOrdinalSup S :=
  fun _ hx => mem_binUnion.mpr (Or.inr (mem_sUnion.mpr ⟨A, hA, hx⟩))

/-- **Source:** Jech, Chapter 4, leastness of extended suprema,
pp. 42, 44. **Statement:** An extended value bounds the supremum exactly
when it bounds every family member.
**Proof:** A common upper bound contains the zero cut and the family union;
the converse uses constituent inclusion.
**Formalization:** This is the full universal property, including empty families. -/
theorem ennOrdinalSup_subset_iff {S b : V} (hb : b ∈ˢ (ennOrdinalSet : V)) :
    ennOrdinalSup S ⊆ˢ b ↔ ∀ A, A ∈ˢ S → A ⊆ˢ b := by
  constructor
  · exact fun h _ hA => Subset.trans (subset_ennOrdinalSup hA) h
  · intro h x hx
    rcases mem_binUnion.mp hx with hz | hs
    · exact ennOrdinal_nonnegative hb x hz
    · obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hs
      exact h A hA x hxA

/-- **Source:** Jech, Chapter 4, empty sums and suprema,
pp. 42, 44. **Statement:** The empty extended supremum is zero.
**Proof:** Zero is included by definition and bounds the empty family.
**Formalization:** Fixes the convention later used by empty sums. -/
theorem ennOrdinalSup_empty : ennOrdinalSup (empty : V) = realOrdinalZero := by
  apply Subset.antisymm
  · exact (ennOrdinalSup_subset_iff realOrdinalZero_mem_ennOrdinalSet).mpr
      (fun A hA => (not_mem_empty A hA).elim)
  · exact fun _ hx => mem_binUnion.mpr (Or.inl hx)

/-- **Source:** Jech, Chapter 4, singleton extended suprema,
pp. 42, 44. **Statement:** The supremum of a singleton is its member.
**Proof:** The member both belongs to and bounds the family.
**Formalization:** Includes the infinite value. -/
theorem ennOrdinalSup_singleton {a : V} (ha : a ∈ˢ (ennOrdinalSet : V)) : ennOrdinalSup (sing a) = a := by
  apply Subset.antisymm
  · apply (ennOrdinalSup_subset_iff ha).mpr
    intro b hb
    rw [mem_sing.mp hb]
    exact Subset.refl _
  · exact subset_ennOrdinalSup (mem_sing.mpr rfl)

/-- **Source:** Jech, Chapter 4, nonempty supremum as the union of cuts,
pp. 42, 44. **Statement:** For a nonempty family of extended values,
the added zero cut is redundant.
**Proof:** Any constituent already contains zero.
**Formalization:** Relates the extended construction to literal set union. -/
theorem ennOrdinalSup_eq_union {S : V} (hS : S ⊆ˢ (ennOrdinalSet : V)) (hne : ∃ a, a ∈ˢ S) :
    ennOrdinalSup S = sUnion S := by
  obtain ⟨a, ha⟩ := hne
  apply ext
  intro x
  constructor
  · intro hx
    rcases mem_binUnion.mp hx with h | h
    · exact mem_sUnion.mpr ⟨a, ha, ennOrdinal_nonnegative (hS a ha) x h⟩
    · exact h
  · exact fun h => mem_binUnion.mpr (Or.inr h)

/-- **Source:** Jech, Chapter 4, monotonicity of extended suprema,
pp. 42, 44. **Statement:** Enlarging the indexing family enlarges its
extended supremum.
**Proof:** Each union constituent remains present in the larger family.
**Formalization:** No enumeration or choice of family members is used. -/
theorem ennOrdinalSup_mono {S T : V} (hST : S ⊆ˢ T) : ennOrdinalSup S ⊆ˢ ennOrdinalSup T := by
  intro x hx
  rcases mem_binUnion.mp hx with h | h
  · exact mem_binUnion.mpr (Or.inl h)
  · obtain ⟨a, ha, hxa⟩ := mem_sUnion.mp h
    exact mem_binUnion.mpr (Or.inr (mem_sUnion.mpr ⟨a, hST a ha, hxa⟩))

/-- **Source:** Jech, Chapter 4, infima used in outer measures,
pp. 42, 44. **Definition:** The extended infimum is the supremum of all
extended values below every family member.
**Rationale:** The candidate lower bounds form a bounded internal set.
**Formalization:** In particular the empty infimum will be infinity. -/
noncomputable def ennOrdinalInf (S : V) : V :=
  ennOrdinalSup (sep ennOrdinalSet (fun a => ∀ b, b ∈ˢ S → a ⊆ˢ b))

/-- **Source:** Jech, Chapter 4, existence of extended infima,
pp. 42, 44. **Statement:** Every internally indexed infimum is an
extended nonnegative value.
**Proof:** Its lower-bound family is a subset of the value carrier.
**Formalization:** The result exists even if the original family is empty. -/
theorem ennOrdinalInf_mem (S : V) : ennOrdinalInf S ∈ˢ (ennOrdinalSet : V) := ennOrdinalSup_mem sep_subset

/-- **Source:** Jech, Chapter 4, infimum lower-bound property,
pp. 42, 44. **Statement:** The infimum of a family of extended values
is below each member.
**Proof:** Every member bounds the family of common lower bounds.
**Formalization:** Uses the supremum universal property of that bounded family. -/
theorem ennOrdinalInf_subset {S a : V} (hS : S ⊆ˢ (ennOrdinalSet : V)) (ha : a ∈ˢ S) :
    ennOrdinalInf S ⊆ˢ a := by
  apply (ennOrdinalSup_subset_iff (hS a ha)).mpr
  intro b hb
  exact (mem_sep.mp hb).2 a ha

/-- **Source:** Jech, Chapter 4, greatestness of the extended infimum,
pp. 42, 44. **Statement:** Every extended common lower bound lies below
the infimum.
**Proof:** It belongs to the family whose supremum defines the infimum.
**Formalization:** Includes vacuous lower-bound conditions for an empty family. -/
theorem subset_ennOrdinalInf {S a : V} (ha : a ∈ˢ (ennOrdinalSet : V))
    (hbound : ∀ b, b ∈ˢ S → a ⊆ˢ b) : a ⊆ˢ ennOrdinalInf S :=
  subset_ennOrdinalSup (mem_sep.mpr ⟨ha, hbound⟩)

/-- **Source:** Jech, Chapter 4, empty outer-cover infimum,
pp. 42, 44. **Statement:** The infimum of the empty family is infinity.
**Proof:** Infinity is a vacuous common lower bound and bounds every
extended value.
**Formalization:** An uncovered set receives the infinite outer-cover cost. -/
theorem ennOrdinalInf_empty : ennOrdinalInf (empty : V) = ennOrdinalTop := by
  apply Subset.antisymm (ennOrdinal_subset_top (ennOrdinalInf_mem empty))
  exact subset_ennOrdinalInf ennOrdinalTop_mem_ennOrdinalSet (fun b hb => (not_mem_empty b hb).elim)

/-- **Source:** Jech, Chapter 4, monotonicity of cover-cost infima,
pp. 42, 44. **Statement:** Enlarging a family of extended costs can
only decrease its infimum.
**Proof:** The larger family's infimum bounds every member of the smaller family.
**Formalization:** This direction is used in outer-measure monotonicity. -/
theorem ennOrdinalInf_antitone {S T : V} (hT : T ⊆ˢ (ennOrdinalSet : V)) (hST : S ⊆ˢ T) :
    ennOrdinalInf T ⊆ˢ ennOrdinalInf S :=
  subset_ennOrdinalInf (ennOrdinalInf_mem T) (fun _ ha => ennOrdinalInf_subset hT (hST _ ha))

/-- **Source:** Jech, Chapter 4, approximation to an infimum of cover
costs, pp. 42, 44. **Statement:** An extended infimum is strictly below
a bound exactly when some family member is strictly below that bound.
**Proof:** If every member were at least the bound, the bound would be
a common lower bound; the other direction uses infimum inclusion.
**Formalization:** The statement is valid at infinite values as well. -/
theorem ennOrdinalInf_lt_iff {S b : V} (hS : S ⊆ˢ (ennOrdinalSet : V))
    (hb : b ∈ˢ (ennOrdinalSet : V)) :
    CutLT (ennOrdinalInf S) b ↔ ∃ a, a ∈ˢ S ∧ CutLT a b := by
  classical
  constructor
  · intro hlt
    apply Classical.byContradiction
    intro hnone
    have hbound : ∀ a, a ∈ˢ S → b ⊆ˢ a := by
      intro a ha
      rcases ennOrdinal_subset_total (hS a ha) hb with hab | hba
      · by_cases he : a = b
        · rw [he]
          exact Subset.refl _
        · exact (hnone ⟨a, ha, hab, he⟩).elim
      · exact hba
    exact hlt.2 (Subset.antisymm hlt.1 (subset_ennOrdinalInf hb hbound))
  · rintro ⟨a, ha, hab⟩
    have hs := ennOrdinalInf_subset hS ha
    exact ⟨hs.trans hab.1, fun he => hab.2 (Subset.antisymm hab.1 (he ▸ hs))⟩

/-!
## Addition and unions of lower cuts

The existing addition of real cuts already has the correct formula at
infinity. It collects rational sums of one lower member from each
input. If one input is the whole rational carrier and the other is
nonempty, every rational is such a sum. Thus infinity plus any
nonnegative extended value is infinity. We use this same operation,
with a name making its extended domain explicit.

Commutativity, associativity, and monotonicity are inherited from the
proved cut operation. Addition also commutes with unions in either
argument: a rational witness in a union belongs to one constituent.
Consequently, adding a fixed extended value preserves nonempty
suprema. This is the order-continuity fact behind nonnegative series;
unbounded sums are handled by the infinite value rather than by a
separate convergence assumption.

<details class="proof" markdown="1">
<summary>Proof of extended addition and preservation of suprema</summary>

For infinity absorption, fix a rational member of the other cut. Any
desired rational is its sum with a second rational in the whole
carrier. The finite-finite case is ordinary nonnegative real addition,
so the operation is closed on the extended carrier. Its zero,
associative, commutative, and monotone laws follow from these cases and
the existing cut laws.

For a family union, unpack the first rational summand's membership in
that union, retaining the constituent it came from. This proves that
adding after taking the union gives exactly the union of the sums.
For a nonempty family of nonnegative values, the supremum is its plain
union, so the same equality is the asserted supremum law. The
nonempty condition matters: adding a fixed positive value to the empty
supremum does not give the empty supremum.

</details>
-/

/-- **Source:** Jech, Chapter 4, addition of measure values,
pp. 42, 44. **Definition:** Extended nonnegative addition is the existing
rational-cut addition on the larger value carrier.
**Rationale:** Its same lower-sum formula handles infinity correctly.
**Formalization:** Finite-value arithmetic is unchanged by definition. -/
noncomputable def ennOrdinalAdd (a b : V) : V := realOrdinalAdd a b

/-- **Source:** Jech, Chapter 4, symmetry of nonnegative measure sums,
pp. 42, 44. **Statement:** Extended addition is commutative.
**Proof:** Reuse commutativity of the actual rational-cut operation.
**Formalization:** The identity holds before restricting to valid values. -/
theorem ennOrdinalAdd_comm (a b : V) : ennOrdinalAdd a b = ennOrdinalAdd b a := realOrdinalAdd_comm a b

/-- **Source:** Jech, Chapter 4, regrouping nonnegative measure sums,
pp. 42, 44. **Statement:** Extended addition is associative.
**Proof:** Reuse associativity of rational-cut addition.
**Formalization:** Infinite values are covered by the same identity. -/
theorem ennOrdinalAdd_assoc (a b c : V) : ennOrdinalAdd (ennOrdinalAdd a b) c = ennOrdinalAdd a (ennOrdinalAdd b c) :=
  realOrdinalAdd_assoc a b c

/-- **Source:** Jech, Chapter 4, infinite measure sums,
pp. 42, 44. **Statement:** An extended nonnegative value plus infinity
is infinity.
**Proof:** Fix a rational member of the other cut and express every
rational as its sum with a rational in the infinite cut.
**Formalization:** Uses nonemptiness inherited from the zero cut. -/
theorem ennOrdinalAdd_top {a : V} (ha : a ∈ˢ (ennOrdinalSet : V)) : ennOrdinalAdd a ennOrdinalTop = ennOrdinalTop := by
  apply Subset.antisymm (show ennOrdinalAdd a ennOrdinalTop ⊆ˢ (ennOrdinalTop : V) from sep_subset)
  intro x hx
  have hxQ : x ∈ˢ (rationalOrdinalSet : V) := hx
  have hz := mem_dedekindCuts.mp (realOrdinalZero_mem (V := V))
  obtain ⟨r, hr⟩ := hz.inhabited
  have hrQ := hz.subset _ hr
  have hn := rationalOrdinalNeg_mem hrQ
  let t := rationalOrdinalAdd x (rationalOrdinalNeg r)
  have ht := rationalOrdinalAdd_mem hxQ hn
  have he : rationalOrdinalAdd r t = x := by
    rw [show t = rationalOrdinalAdd x (rationalOrdinalNeg r) from rfl,
      rationalOrdinalAdd_comm hrQ ht, rationalOrdinalAdd_assoc hxQ hn hrQ,
      rationalOrdinalNeg_add hrQ, rationalOrdinalAdd_zero hxQ]
  exact mem_realOrdinalAdd.mpr ⟨r, hrQ, ennOrdinal_nonnegative ha _ hr, t, ht, ht, he.symm⟩

/-- **Source:** Jech, Chapter 4, infinite measure sums,
pp. 42, 44. **Statement:** Infinity plus an extended nonnegative value
is infinity. **Proof:** Commute the sum and use infinity absorption.
**Formalization:** Includes infinity plus infinity. -/
theorem ennOrdinalTop_add {a : V} (ha : a ∈ˢ (ennOrdinalSet : V)) : ennOrdinalAdd ennOrdinalTop a = ennOrdinalTop := by
  rw [ennOrdinalAdd_comm]
  exact ennOrdinalAdd_top ha

/-- **Source:** Jech, Chapter 4, closure of extended measure addition,
pp. 42, 44. **Statement:** Adding two extended nonnegative values gives
another such value.
**Proof:** Finite inputs use nonnegative real closure; an infinite input
absorbs the sum. **Formalization:** Proves closure of the actual operation. -/
theorem ennOrdinalAdd_mem {a b : V} (ha : a ∈ˢ (ennOrdinalSet : V))
    (hb : b ∈ˢ (ennOrdinalSet : V)) : ennOrdinalAdd a b ∈ˢ (ennOrdinalSet : V) := by
  rcases mem_ennOrdinalSet.mp ha with ha' | rfl
  · rcases mem_ennOrdinalSet.mp hb with hb' | rfl
    · exact mem_ennOrdinalSet.mpr (Or.inl
        ⟨realOrdinalAdd_mem ha'.1 hb'.1, realOrdinalAdd_nonneg ha'.1 hb'.1 ha'.2 hb'.2⟩)
    · rw [ennOrdinalAdd_top ha]
      exact ennOrdinalTop_mem_ennOrdinalSet
  · rw [ennOrdinalTop_add hb]
    exact ennOrdinalTop_mem_ennOrdinalSet

/-- **Source:** Jech, Chapter 4, zero in extended sums,
pp. 42, 44. **Statement:** Adding zero leaves an extended nonnegative
value unchanged.
**Proof:** Use the real identity in the finite case and infinity absorption
in the infinite case. **Formalization:** The zero is the existing real cut. -/
theorem ennOrdinalAdd_zero {a : V} (ha : a ∈ˢ (ennOrdinalSet : V)) : ennOrdinalAdd a realOrdinalZero = a := by
  rcases mem_ennOrdinalSet.mp ha with h | rfl
  · exact realOrdinalAdd_zero h.1
  · exact ennOrdinalTop_add realOrdinalZero_mem_ennOrdinalSet

/-- **Source:** Jech, Chapter 4, zero in extended sums,
pp. 42, 44. **Statement:** Zero plus an extended nonnegative value is
that value. **Proof:** Commute the zero-addition identity.
**Formalization:** Supplies the initial-step identity for series recursion. -/
theorem ennOrdinalZero_add {a : V} (ha : a ∈ˢ (ennOrdinalSet : V)) : ennOrdinalAdd realOrdinalZero a = a := by
  rw [ennOrdinalAdd_comm]
  exact ennOrdinalAdd_zero ha

/-- **Source:** Jech, Chapter 4, monotonicity of measure sums,
pp. 42, 44. **Statement:** Enlarging both lower-cut inputs enlarges
their extended sum.
**Proof:** Retain the same rational summands in the larger inputs.
**Formalization:** Directly reuses the already proved cut monotonicity. -/
theorem ennOrdinalAdd_mono {a b c d : V} (hab : a ⊆ˢ b) (hcd : c ⊆ˢ d) :
    ennOrdinalAdd a c ⊆ˢ ennOrdinalAdd b d := by
  intro q hq
  obtain ⟨x, hx, hxa, y, hy, hyc, rfl⟩ := mem_realOrdinalAdd.mp hq
  exact mem_realOrdinalAdd.mpr ⟨x, hx, hab _ hxa, y, hy, hcd _ hyc, rfl⟩

/-- **Source:** Jech, Chapter 4, a summand is below a nonnegative sum,
pp. 42, 44. **Statement:** The first extended summand is at most the sum.
**Proof:** Compare the second summand with zero and use the zero identity.
**Formalization:** Valid also for infinite summands. -/
theorem subset_ennOrdinalAdd_left {a b : V} (ha : a ∈ˢ (ennOrdinalSet : V))
    (hb : b ∈ˢ (ennOrdinalSet : V)) : a ⊆ˢ ennOrdinalAdd a b := by
  have h := ennOrdinalAdd_mono (Subset.refl a) (ennOrdinal_nonnegative hb)
  rw [ennOrdinalAdd_zero ha] at h
  exact h

/-- **Source:** Jech, Chapter 4, a summand is below a nonnegative sum,
pp. 42, 44. **Statement:** The second extended summand is at most the sum.
**Proof:** Commute and apply the first-summand bound.
**Formalization:** Used to bound each part of a disjoint union. -/
theorem subset_ennOrdinalAdd_right {a b : V} (ha : a ∈ˢ (ennOrdinalSet : V))
    (hb : b ∈ˢ (ennOrdinalSet : V)) : b ⊆ˢ ennOrdinalAdd a b := by
  rw [ennOrdinalAdd_comm]
  exact subset_ennOrdinalAdd_left hb ha

/-- **Source:** Jech, Chapter 4, zero nonnegative sums,
pp. 42, 44. **Statement:** An extended sum is zero exactly when both
summands are zero.
**Proof:** Each summand lies between zero and the sum; the reverse
direction is the zero identity.
**Formalization:** Includes all extended values without finite assumptions. -/
theorem ennOrdinalAdd_eq_zero_iff {a b : V} (ha : a ∈ˢ (ennOrdinalSet : V))
    (hb : b ∈ˢ (ennOrdinalSet : V)) :
    ennOrdinalAdd a b = realOrdinalZero ↔ a = realOrdinalZero ∧ b = realOrdinalZero := by
  constructor
  · intro he
    have hleft := subset_ennOrdinalAdd_left ha hb
    have hright := subset_ennOrdinalAdd_right ha hb
    rw [he] at hleft hright
    exact ⟨Subset.antisymm hleft (ennOrdinal_nonnegative ha), Subset.antisymm hright (ennOrdinal_nonnegative hb)⟩
  · rintro ⟨rfl, rfl⟩
    exact ennOrdinalAdd_zero realOrdinalZero_mem_ennOrdinalSet

/-- **Source:** Jech, Chapter 4, addition through lower-cut unions,
pp. 42, 44. **Statement:** Adding a fixed cut to a family union gives
the union of the corresponding sums.
**Proof:** A rational summand in the union belongs to some constituent,
and the same rational witnesses work in that constituent's sum.
**Formalization:** An exact set equality preceding the valid-value restriction. -/
theorem realOrdinalAdd_union_family (S b : V) :
    realOrdinalAdd (sUnion S) b = sUnion (image (fun a => realOrdinalAdd a b) S) := by
  apply ext
  intro q
  constructor
  · intro hq
    obtain ⟨x, hx, hxu, y, hy, hyb, he⟩ := mem_realOrdinalAdd.mp hq
    obtain ⟨a, ha, hxa⟩ := mem_sUnion.mp hxu
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨a, ha, rfl⟩,
      mem_realOrdinalAdd.mpr ⟨x, hx, hxa, y, hy, hyb, he⟩⟩
  · intro hq
    obtain ⟨c, hc, hqc⟩ := mem_sUnion.mp hq
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
    obtain ⟨x, hx, hxa, y, hy, hyb, he⟩ := mem_realOrdinalAdd.mp hqc
    exact mem_realOrdinalAdd.mpr ⟨x, hx, mem_sUnion.mpr ⟨a, ha, hxa⟩, y, hy, hyb, he⟩

/-- **Source:** Jech, Chapter 4, order continuity of nonnegative addition,
pp. 42, 44. **Statement:** Adding a fixed extended value preserves every
nonempty extended supremum.
**Proof:** Such suprema are literal unions, and cut addition commutes
with those unions.
**Formalization:** The nonempty-family condition is explicit and necessary. -/
theorem ennOrdinalAdd_sup {S b : V} (hS : S ⊆ˢ (ennOrdinalSet : V))
    (hne : ∃ a, a ∈ˢ S) (hb : b ∈ˢ (ennOrdinalSet : V)) :
    ennOrdinalAdd (ennOrdinalSup S) b = ennOrdinalSup (image (fun a => ennOrdinalAdd a b) S) := by
  have hsum : image (fun a => ennOrdinalAdd a b) S ⊆ˢ (ennOrdinalSet : V) := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    exact ennOrdinalAdd_mem (hS a ha) hb
  have hsumne : ∃ y, y ∈ˢ image (fun a => ennOrdinalAdd a b) S := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨ennOrdinalAdd a b, mem_image.mpr ⟨a, ha, rfl⟩⟩
  rw [ennOrdinalSup_eq_union hS hne, ennOrdinalSup_eq_union hsum hsumne]
  exact realOrdinalAdd_union_family S b

/-- **Source:** Jech, Chapter 4, finite bounds on measure values,
pp. 42, 44. **Statement:** An extended nonnegative value bounded by a
real is finite.
**Proof:** If it were infinity, the finite real would contain the whole
rational carrier, contradicting its proper-cut condition.
**Formalization:** This justifies ordinary real estimates when a finite
total cost bounds an individual cost. -/
theorem ennOrdinal_finite_of_subset_real {a b : V} (ha : a ∈ˢ (ennOrdinalSet : V))
    (hb : b ∈ˢ (realOrdinalSet : V)) (hab : a ⊆ˢ b) : a ∈ˢ (realOrdinalSet : V) := by
  apply (ennOrdinal_finite_of_ne_top ha ?_).1
  intro he
  rw [he] at hab
  exact real_ne_ennOrdinalTop hb (Subset.antisymm (mem_dedekindCuts.mp hb).subset hab)

/-- **Source:** Jech, Chapter 4, suprema of indexed measure values,
pp. 42, 44. **Statement:** An internal image family of valid extended
values has a valid extended supremum.
**Proof:** Image membership identifies its value assignment and carrier input.
**Formalization:** A convenience form for actual sequence and array images. -/
theorem ennOrdinalSup_image_mem {A : V} {F : V → V}
    (hF : ∀ x, x ∈ˢ A → F x ∈ˢ (ennOrdinalSet : V)) :
    ennOrdinalSup (image F A) ∈ˢ (ennOrdinalSet : V) := by
  apply ennOrdinalSup_mem
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact hF x hx

/-- **Source:** Jech, Chapter 4, indexed supremum bounds,
pp. 42, 44. **Statement:** A value at an index is below the supremum
of all indexed values.
**Proof:** Include that value in the actual image family.
**Formalization:** Keeps the index set and assignment explicit. -/
theorem subset_ennOrdinalSup_image {A x : V} (F : V → V) (hx : x ∈ˢ A) :
    F x ⊆ˢ ennOrdinalSup (image F A) := subset_ennOrdinalSup (mem_image.mpr ⟨x, hx, rfl⟩)

/-- **Source:** Jech, Chapter 4, universal bounds for indexed sums,
pp. 42, 44. **Statement:** An extended value bounds an indexed supremum
exactly when it bounds the assignment at every carrier input.
**Proof:** Expand image membership in the supremum universal property.
**Formalization:** Includes empty index carriers. -/
theorem ennOrdinalSup_image_subset_iff {A b : V} (F : V → V)
    (hb : b ∈ˢ (ennOrdinalSet : V)) :
    ennOrdinalSup (image F A) ⊆ˢ b ↔ ∀ x, x ∈ˢ A → F x ⊆ˢ b := by
  constructor
  · intro h x hx
    exact Subset.trans (subset_ennOrdinalSup_image F hx) h
  · intro h
    apply (ennOrdinalSup_subset_iff hb).mpr
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact h x hx

/-- **Source:** Jech, Chapter 4, arbitrarily close covers above a finite
outer-measure value, p. 42.
**Statement:** If an infimum of extended costs is finite, some cost is
strictly below that infimum plus any prescribed positive real error.
**Proof:** The positive error makes the proposed bound strictly larger
than the infimum; apply the infimum approximation property.
**Formalization:** This proves existence of one approximation. Simultaneous
countably many approximations will require the explicit choice hypothesis. -/
theorem ennOrdinalInf_approx {S e : V} (hS : S ⊆ˢ (ennOrdinalSet : V))
    (hfinite : ennOrdinalInf S ∈ˢ (realOrdinalSet : V)) (he : e ∈ˢ (realOrdinalSet : V))
    (hep : CutLT realOrdinalZero e) :
    ∃ a, a ∈ˢ S ∧ CutLT a (ennOrdinalAdd (ennOrdinalInf S) e) := by
  have heE : e ∈ˢ (ennOrdinalSet : V) := mem_ennOrdinalSet.mpr (Or.inl ⟨he, hep.1⟩)
  have hlt := realOrdinalAdd_lt_add_left realOrdinalZero_mem he hfinite hep
  rw [realOrdinalAdd_zero hfinite] at hlt
  exact (ennOrdinalInf_lt_iff hS (ennOrdinalAdd_mem (ennOrdinalInf_mem S) heE)).mp hlt

end Jech.Chapter04
