import Jech.Chapter04.RealMetric

/-!
# Extended nonnegative values for measures

The measure discussion on pages 42 and 44 assumes basic measure theory.
To construct the measures themselves, we first need a value carrier that
includes nonnegative real numbers and positive infinity. The value
$+\infty$ is necessary even for ordinary Lebesgue measure: the whole
real line has infinite measure, and a countable sum of finite lengths
need not converge to a finite real.

No new real universe is introduced. A finite nonnegative value is
literally the real lower cut already constructed in this chapter.
Positive infinity is the entire internal rational carrier. Every finite
real cut is a proper subset of this carrier, so infinity is a new value
and lies above every finite one. Inclusion of lower sets continues to
represent the non-strict order.

The supremum of a family is the union of its lower cuts, with the zero
cut included so that the empty supremum is zero. If the resulting lower
set is proper, it is a nonnegative real cut; otherwise it is infinity.
Infima are suprema of the bounded family of common lower bounds. These
constructions supply actual internal values for arbitrary bounded
families of measure values, including empty families.

<details class="proof" markdown="1">
<summary>Proof of the extended-value and supremum construction</summary>

A union of lower sets is lower, and a union of rounded lower sets is
rounded. Including the zero cut makes the union inhabited and
nonnegative. If a rational is excluded, these facts are exactly the
Dedekind-cut conditions; if none is excluded, the union is the whole
rational carrier. Each constituent lies in the union, and every common
upper bound contains both the zero cut and all constituents. Thus the
constructed value is the least upper bound. The family of lower bounds
is a subset of the already constructed extended-value carrier, so its
supremum exists as a set and gives the infimum.

</details>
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
noncomputable def ennTop : V := rationalSet

/-- **Source:** Jech, Chapter 4, nonnegative extended measure values,
pp. 42, 44. **Definition:** The value carrier consists of the nonnegative
real cuts together with the infinite cut.
**Rationale:** Countable measures and sums may be infinite.
**Formalization:** Separation and binary union give an actual bounded carrier. -/
noncomputable def ennrealSet : V :=
  binUnion (sep realSet (fun x : V => realZero ⊆ˢ x)) (sing ennTop)

/-- **Source:** Jech, Chapter 4, finite and infinite measure values,
pp. 42, 44. **Statement:** An extended nonnegative value is either a
nonnegative real cut or infinity.
**Proof:** Unpack the carrier's Separation and union construction.
**Formalization:** The finite case retains the original real set itself. -/
theorem mem_ennrealSet {x : V} :
    x ∈ˢ (ennrealSet : V) ↔ (x ∈ˢ (realSet : V) ∧ realZero ⊆ˢ x) ∨ x = ennTop := by
  rw [ennrealSet, mem_binUnion, mem_sep, mem_sing]

/-- **Source:** Jech, Chapter 4, finite values remain distinct from
infinity, pp. 42, 44. **Statement:** A genuine real cut is not the whole
rational carrier.
**Proof:** Its excluded rational witnesses properness.
**Formalization:** Establishes that adjoining infinity does not identify finite values. -/
theorem real_ne_ennTop {x : V} (hx : x ∈ˢ (realSet : V)) : x ≠ ennTop := by
  intro he
  obtain ⟨q, hq, hqx⟩ := (mem_realSet.mp hx).excluded
  exact hqx (he.symm ▸ hq)

/-- **Source:** Jech, Chapter 4, the zero measure value, pp. 42, 44.
**Statement:** The existing real zero is an extended nonnegative value.
**Proof:** It is a real and contains itself as a cut.
**Formalization:** No separate zero representation is introduced. -/
theorem realZero_mem_ennrealSet : (realZero : V) ∈ˢ ennrealSet :=
  mem_ennrealSet.mpr (Or.inl ⟨real_zero_one_mem.1, Subset.refl _⟩)

/-- **Source:** Jech, Chapter 4, probability measure values, p. 44.
**Statement:** The existing real one is an extended nonnegative value.
**Proof:** Its positivity supplies nonnegativity.
**Formalization:** The probability normalization uses the same real one. -/
theorem realOne_mem_ennrealSet : (realOne : V) ∈ˢ ennrealSet :=
  mem_ennrealSet.mpr (Or.inl ⟨real_zero_one_mem.2, realZero_lt_one.1⟩)

/-- **Source:** Jech, Chapter 4, infinite measure values, pp. 42, 44.
**Statement:** Infinity belongs to the extended nonnegative carrier.
**Proof:** It is the adjoined singleton member.
**Formalization:** This also supplies a largest possible measure value. -/
theorem ennTop_mem_ennrealSet : (ennTop : V) ∈ˢ ennrealSet :=
  mem_ennrealSet.mpr (Or.inr rfl)

/-- **Source:** Jech, Chapter 4, order bounds on measure values,
pp. 42, 44. **Statement:** Every extended nonnegative value lies below
infinity, meaning that its lower set is a subset of the rational carrier.
**Proof:** Finite cuts have that bound; infinity has it reflexively.
**Formalization:** Extended comparison remains actual set inclusion. -/
theorem enn_subset_top {x : V} (hx : x ∈ˢ (ennrealSet : V)) : x ⊆ˢ ennTop := by
  rcases mem_ennrealSet.mp hx with h | rfl
  · exact (mem_realSet.mp h.1).subset
  · exact Subset.refl _

/-- **Source:** Jech, Chapter 4, nonnegativity of measure values,
pp. 42, 44. **Statement:** Every extended nonnegative value contains
the zero cut.
**Proof:** This is part of the finite case; zero is also contained in
the whole rational carrier.
**Formalization:** Supplies the least-element inequality uniformly at infinity. -/
theorem enn_nonnegative {x : V} (hx : x ∈ˢ (ennrealSet : V)) : (realZero : V) ⊆ˢ x := by
  rcases mem_ennrealSet.mp hx with h | rfl
  · exact h.2
  · exact (mem_realSet.mp real_zero_one_mem.1).subset

/-- **Source:** Jech, Chapter 4, finite extended measure values,
pp. 42, 44. **Statement:** An extended value unequal to infinity is a
nonnegative real.
**Proof:** Eliminate the infinite alternative of the membership criterion.
**Formalization:** This is the bridge to existing real arithmetic. -/
theorem enn_finite_of_ne_top {x : V} (hx : x ∈ˢ (ennrealSet : V)) (hne : x ≠ ennTop) :
    x ∈ˢ (realSet : V) ∧ realZero ⊆ˢ x := by
  rcases mem_ennrealSet.mp hx with h | h
  · exact h
  · exact (hne h).elim

/-- **Source:** Jech, Chapter 4, linear comparison of extended values,
pp. 42, 44. **Statement:** Any two extended nonnegative values are
comparable by inclusion.
**Proof:** Finite values use real linearity, and infinity is largest.
**Formalization:** Retains the same order representation in both cases. -/
theorem enn_subset_total {x y : V} (hx : x ∈ˢ (ennrealSet : V))
    (hy : y ∈ˢ (ennrealSet : V)) : x ⊆ˢ y ∨ y ⊆ˢ x := by
  rcases mem_ennrealSet.mp hx with hx' | rfl
  · rcases mem_ennrealSet.mp hy with hy' | rfl
    · exact real_subset_total hx'.1 hy'.1
    · exact Or.inl (enn_subset_top hx)
  · exact Or.inr (enn_subset_top hy)

/-- **Source:** Jech, Chapter 4, lower-set representation of extended
measure values, pp. 42, 44. **Statement:** Extended values are downward
closed in the rational order.
**Proof:** Use the finite cut law or membership in the whole rational carrier.
**Formalization:** This property survives arbitrary unions. -/
theorem enn_downward {A x y : V} (hA : A ∈ˢ (ennrealSet : V))
    (hx : x ∈ˢ (rationalSet : V)) (hy : y ∈ˢ A) (hxy : RationalLT x y) : x ∈ˢ A := by
  rcases mem_ennrealSet.mp hA with h | rfl
  · exact (mem_realSet.mp h.1).downward x hx y hy hxy
  · exact hx

/-- **Source:** Jech, Chapter 4, rounded extended lower cuts,
pp. 42, 44. **Statement:** Every member of an extended lower cut has
a larger member of that cut.
**Proof:** Finite cuts are rounded; the rational carrier has no upper endpoint.
**Formalization:** Infinity therefore obeys the same lower-cut rounding law. -/
theorem enn_rounded {A x : V} (hA : A ∈ˢ (ennrealSet : V)) (hx : x ∈ˢ A) :
    ∃ y, y ∈ˢ A ∧ RationalLT x y := by
  rcases mem_ennrealSet.mp hA with h | rfl
  · exact (mem_realSet.mp h.1).rounded x hx
  · exact rational_noEndpoints.above x hx

/-- **Source:** Jech, Chapter 4, suprema of measure values,
pp. 42, 44. **Definition:** The extended supremum is the union of the
family with the zero cut included.
**Rationale:** Allows unbounded and empty families; the empty supremum is zero.
**Formalization:** The construction is entirely within the rational power set. -/
noncomputable def ennSup (S : V) : V := binUnion realZero (sUnion S)

/-- **Source:** Jech, Chapter 4, construction of arbitrary extended
suprema, pp. 42, 44. **Statement:** The supremum of any internal family
of extended nonnegative values is again such a value.
**Proof:** Its union is inhabited, downward closed, and rounded; it is
either the whole rational carrier or a genuine nonnegative real cut.
**Formalization:** Does not assume a finite real upper bound. -/
theorem ennSup_mem {S : V} (hS : S ⊆ˢ (ennrealSet : V)) : ennSup S ∈ˢ (ennrealSet : V) := by
  classical
  have hzero : (realZero : V) ⊆ˢ ennSup S := fun _ hx => mem_binUnion.mpr (Or.inl hx)
  have hsub : ennSup S ⊆ˢ (rationalSet : V) := by
    intro x hx
    rcases mem_binUnion.mp hx with h | h
    · exact (mem_realSet.mp real_zero_one_mem.1).subset x h
    · obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp h
      exact enn_subset_top (hS A hA) x hxA
  by_cases he : ennSup S = (ennTop : V)
  · exact mem_ennrealSet.mpr (Or.inr he)
  apply mem_ennrealSet.mpr
  refine Or.inl ⟨mem_realSet.mpr ⟨hsub, ?_, ?_, ?_, ?_⟩, hzero⟩
  · obtain ⟨x, hx⟩ := (mem_realSet.mp (real_zero_one_mem (V := V)).1).inhabited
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
    · exact mem_binUnion.mpr (Or.inl ((mem_realSet.mp real_zero_one_mem.1).downward x hx y h hxy))
    · obtain ⟨A, hA, hyA⟩ := mem_sUnion.mp h
      exact mem_binUnion.mpr (Or.inr (mem_sUnion.mpr ⟨A, hA, enn_downward (hS A hA) hx hyA hxy⟩))
  · intro x hx
    rcases mem_binUnion.mp hx with h | h
    · obtain ⟨y, hy, hxy⟩ := (mem_realSet.mp real_zero_one_mem.1).rounded x h
      exact ⟨y, mem_binUnion.mpr (Or.inl hy), hxy⟩
    · obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp h
      obtain ⟨y, hy, hxy⟩ := enn_rounded (hS A hA) hxA
      exact ⟨y, mem_binUnion.mpr (Or.inr (mem_sUnion.mpr ⟨A, hA, hy⟩)), hxy⟩

/-- **Source:** Jech, Chapter 4, upper-bound property of extended
suprema, pp. 42, 44. **Statement:** Each constituent is below the
constructed supremum.
**Proof:** Include it in the family union and then in the supremum.
**Formalization:** This inclusion holds directly from the construction. -/
theorem subset_ennSup {S A : V} (hA : A ∈ˢ S) : A ⊆ˢ ennSup S :=
  fun _ hx => mem_binUnion.mpr (Or.inr (mem_sUnion.mpr ⟨A, hA, hx⟩))

/-- **Source:** Jech, Chapter 4, leastness of extended suprema,
pp. 42, 44. **Statement:** An extended value bounds the supremum exactly
when it bounds every family member.
**Proof:** A common upper bound contains the zero cut and the family union;
the converse uses constituent inclusion.
**Formalization:** This is the full universal property, including empty families. -/
theorem ennSup_subset_iff {S b : V} (hb : b ∈ˢ (ennrealSet : V)) :
    ennSup S ⊆ˢ b ↔ ∀ A, A ∈ˢ S → A ⊆ˢ b := by
  constructor
  · exact fun h _ hA => Subset.trans (subset_ennSup hA) h
  · intro h x hx
    rcases mem_binUnion.mp hx with hz | hs
    · exact enn_nonnegative hb x hz
    · obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hs
      exact h A hA x hxA

/-- **Source:** Jech, Chapter 4, empty sums and suprema,
pp. 42, 44. **Statement:** The empty extended supremum is zero.
**Proof:** Zero is included by definition and bounds the empty family.
**Formalization:** Fixes the convention later used by empty sums. -/
theorem ennSup_empty : ennSup (empty : V) = realZero := by
  apply Subset.antisymm
  · exact (ennSup_subset_iff realZero_mem_ennrealSet).mpr
      (fun A hA => (not_mem_empty A hA).elim)
  · exact fun _ hx => mem_binUnion.mpr (Or.inl hx)

/-- **Source:** Jech, Chapter 4, singleton extended suprema,
pp. 42, 44. **Statement:** The supremum of a singleton is its member.
**Proof:** The member both belongs to and bounds the family.
**Formalization:** Includes the infinite value. -/
theorem ennSup_singleton {a : V} (ha : a ∈ˢ (ennrealSet : V)) : ennSup (sing a) = a := by
  apply Subset.antisymm
  · apply (ennSup_subset_iff ha).mpr
    intro b hb
    rw [mem_sing.mp hb]
    exact Subset.refl _
  · exact subset_ennSup (mem_sing.mpr rfl)

/-- **Source:** Jech, Chapter 4, nonempty supremum as the union of cuts,
pp. 42, 44. **Statement:** For a nonempty family of extended values,
the added zero cut is redundant.
**Proof:** Any constituent already contains zero.
**Formalization:** Relates the extended construction to literal set union. -/
theorem ennSup_eq_union {S : V} (hS : S ⊆ˢ (ennrealSet : V)) (hne : ∃ a, a ∈ˢ S) :
    ennSup S = sUnion S := by
  obtain ⟨a, ha⟩ := hne
  apply ext
  intro x
  constructor
  · intro hx
    rcases mem_binUnion.mp hx with h | h
    · exact mem_sUnion.mpr ⟨a, ha, enn_nonnegative (hS a ha) x h⟩
    · exact h
  · exact fun h => mem_binUnion.mpr (Or.inr h)

/-- **Source:** Jech, Chapter 4, monotonicity of extended suprema,
pp. 42, 44. **Statement:** Enlarging the indexing family enlarges its
extended supremum.
**Proof:** Each union constituent remains present in the larger family.
**Formalization:** No enumeration or choice of family members is used. -/
theorem ennSup_mono {S T : V} (hST : S ⊆ˢ T) : ennSup S ⊆ˢ ennSup T := by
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
noncomputable def ennInf (S : V) : V :=
  ennSup (sep ennrealSet (fun a => ∀ b, b ∈ˢ S → a ⊆ˢ b))

/-- **Source:** Jech, Chapter 4, existence of extended infima,
pp. 42, 44. **Statement:** Every internally indexed infimum is an
extended nonnegative value.
**Proof:** Its lower-bound family is a subset of the value carrier.
**Formalization:** The result exists even if the original family is empty. -/
theorem ennInf_mem (S : V) : ennInf S ∈ˢ (ennrealSet : V) := ennSup_mem sep_subset

/-- **Source:** Jech, Chapter 4, infimum lower-bound property,
pp. 42, 44. **Statement:** The infimum of a family of extended values
is below each member.
**Proof:** Every member bounds the family of common lower bounds.
**Formalization:** Uses the supremum universal property of that bounded family. -/
theorem ennInf_subset {S a : V} (hS : S ⊆ˢ (ennrealSet : V)) (ha : a ∈ˢ S) :
    ennInf S ⊆ˢ a := by
  apply (ennSup_subset_iff (hS a ha)).mpr
  intro b hb
  exact (mem_sep.mp hb).2 a ha

/-- **Source:** Jech, Chapter 4, greatestness of the extended infimum,
pp. 42, 44. **Statement:** Every extended common lower bound lies below
the infimum.
**Proof:** It belongs to the family whose supremum defines the infimum.
**Formalization:** Includes vacuous lower-bound conditions for an empty family. -/
theorem subset_ennInf {S a : V} (ha : a ∈ˢ (ennrealSet : V))
    (hbound : ∀ b, b ∈ˢ S → a ⊆ˢ b) : a ⊆ˢ ennInf S :=
  subset_ennSup (mem_sep.mpr ⟨ha, hbound⟩)

/-- **Source:** Jech, Chapter 4, empty outer-cover infimum,
pp. 42, 44. **Statement:** The infimum of the empty family is infinity.
**Proof:** Infinity is a vacuous common lower bound and bounds every
extended value.
**Formalization:** An uncovered set receives the infinite outer-cover cost. -/
theorem ennInf_empty : ennInf (empty : V) = ennTop := by
  apply Subset.antisymm (enn_subset_top (ennInf_mem empty))
  exact subset_ennInf ennTop_mem_ennrealSet (fun b hb => (not_mem_empty b hb).elim)

/-- **Source:** Jech, Chapter 4, monotonicity of cover-cost infima,
pp. 42, 44. **Statement:** Enlarging a family of extended costs can
only decrease its infimum.
**Proof:** The larger family's infimum bounds every member of the smaller family.
**Formalization:** This direction is used in outer-measure monotonicity. -/
theorem ennInf_antitone {S T : V} (hT : T ⊆ˢ (ennrealSet : V)) (hST : S ⊆ˢ T) :
    ennInf T ⊆ˢ ennInf S :=
  subset_ennInf (ennInf_mem T) (fun _ ha => ennInf_subset hT (hST _ ha))

/-- **Source:** Jech, Chapter 4, approximation to an infimum of cover
costs, pp. 42, 44. **Statement:** An extended infimum is strictly below
a bound exactly when some family member is strictly below that bound.
**Proof:** If every member were at least the bound, the bound would be
a common lower bound; the other direction uses infimum inclusion.
**Formalization:** The statement is valid at infinite values as well. -/
theorem ennInf_lt_iff {S b : V} (hS : S ⊆ˢ (ennrealSet : V))
    (hb : b ∈ˢ (ennrealSet : V)) :
    CutLT (ennInf S) b ↔ ∃ a, a ∈ˢ S ∧ CutLT a b := by
  classical
  constructor
  · intro hlt
    apply Classical.byContradiction
    intro hnone
    have hbound : ∀ a, a ∈ˢ S → b ⊆ˢ a := by
      intro a ha
      rcases enn_subset_total (hS a ha) hb with hab | hba
      · by_cases he : a = b
        · rw [he]
          exact Subset.refl _
        · exact (hnone ⟨a, ha, hab, he⟩).elim
      · exact hba
    exact hlt.2 (Subset.antisymm hlt.1 (subset_ennInf hb hbound))
  · rintro ⟨a, ha, hab⟩
    exact RealLT.of_subset_of_lt (ennInf_subset hS ha) hab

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
noncomputable def ennAdd (a b : V) : V := realAdd a b

/-- **Source:** Jech, Chapter 4, symmetry of nonnegative measure sums,
pp. 42, 44. **Statement:** Extended addition is commutative.
**Proof:** Reuse commutativity of the actual rational-cut operation.
**Formalization:** The identity holds before restricting to valid values. -/
theorem ennAdd_comm (a b : V) : ennAdd a b = ennAdd b a := realAdd_comm a b

/-- **Source:** Jech, Chapter 4, regrouping nonnegative measure sums,
pp. 42, 44. **Statement:** Extended addition is associative.
**Proof:** Reuse associativity of rational-cut addition.
**Formalization:** Infinite values are covered by the same identity. -/
theorem ennAdd_assoc (a b c : V) : ennAdd (ennAdd a b) c = ennAdd a (ennAdd b c) :=
  realAdd_assoc a b c

/-- **Source:** Jech, Chapter 4, infinite measure sums,
pp. 42, 44. **Statement:** An extended nonnegative value plus infinity
is infinity.
**Proof:** Fix a rational member of the other cut and express every
rational as its sum with a rational in the infinite cut.
**Formalization:** Uses nonemptiness inherited from the zero cut. -/
theorem ennAdd_top {a : V} (ha : a ∈ˢ (ennrealSet : V)) : ennAdd a ennTop = ennTop := by
  apply Subset.antisymm (show ennAdd a ennTop ⊆ˢ (ennTop : V) from sep_subset)
  intro x hx
  obtain ⟨q, rfl⟩ := mem_rationalSet.mp hx
  obtain ⟨r, hr⟩ := real_rat_inhabited (real_zero_one_mem (V := V)).1
  apply mem_realAdd.mpr
  exact ⟨r, q - r, enn_nonnegative ha _ hr, rationalCode_mem _, by grind⟩

/-- **Source:** Jech, Chapter 4, infinite measure sums,
pp. 42, 44. **Statement:** Infinity plus an extended nonnegative value
is infinity. **Proof:** Commute the sum and use infinity absorption.
**Formalization:** Includes infinity plus infinity. -/
theorem ennTop_add {a : V} (ha : a ∈ˢ (ennrealSet : V)) : ennAdd ennTop a = ennTop := by
  rw [ennAdd_comm]
  exact ennAdd_top ha

/-- **Source:** Jech, Chapter 4, closure of extended measure addition,
pp. 42, 44. **Statement:** Adding two extended nonnegative values gives
another such value.
**Proof:** Finite inputs use nonnegative real closure; an infinite input
absorbs the sum. **Formalization:** Proves closure of the actual operation. -/
theorem ennAdd_mem {a b : V} (ha : a ∈ˢ (ennrealSet : V))
    (hb : b ∈ˢ (ennrealSet : V)) : ennAdd a b ∈ˢ (ennrealSet : V) := by
  rcases mem_ennrealSet.mp ha with ha' | rfl
  · rcases mem_ennrealSet.mp hb with hb' | rfl
    · exact mem_ennrealSet.mpr (Or.inl
        ⟨realAdd_mem_realSet ha'.1 hb'.1, realAdd_nonneg ha'.1 hb'.1 ha'.2 hb'.2⟩)
    · rw [ennAdd_top ha]
      exact ennTop_mem_ennrealSet
  · rw [ennTop_add hb]
    exact ennTop_mem_ennrealSet

/-- **Source:** Jech, Chapter 4, zero in extended sums,
pp. 42, 44. **Statement:** Adding zero leaves an extended nonnegative
value unchanged.
**Proof:** Use the real identity in the finite case and infinity absorption
in the infinite case. **Formalization:** The zero is the existing real cut. -/
theorem ennAdd_zero {a : V} (ha : a ∈ˢ (ennrealSet : V)) : ennAdd a realZero = a := by
  rcases mem_ennrealSet.mp ha with h | rfl
  · exact realAdd_zero h.1
  · exact ennTop_add realZero_mem_ennrealSet

/-- **Source:** Jech, Chapter 4, zero in extended sums,
pp. 42, 44. **Statement:** Zero plus an extended nonnegative value is
that value. **Proof:** Commute the zero-addition identity.
**Formalization:** Supplies the initial-step identity for series recursion. -/
theorem ennZero_add {a : V} (ha : a ∈ˢ (ennrealSet : V)) : ennAdd realZero a = a := by
  rw [ennAdd_comm]
  exact ennAdd_zero ha

/-- **Source:** Jech, Chapter 4, monotonicity of measure sums,
pp. 42, 44. **Statement:** Enlarging both lower-cut inputs enlarges
their extended sum.
**Proof:** Retain the same rational summands in the larger inputs.
**Formalization:** Directly reuses the already proved cut monotonicity. -/
theorem ennAdd_mono {a b c d : V} (hab : a ⊆ˢ b) (hcd : c ⊆ˢ d) :
    ennAdd a c ⊆ˢ ennAdd b d := realAdd_mono hab hcd

/-- **Source:** Jech, Chapter 4, a summand is below a nonnegative sum,
pp. 42, 44. **Statement:** The first extended summand is at most the sum.
**Proof:** Compare the second summand with zero and use the zero identity.
**Formalization:** Valid also for infinite summands. -/
theorem subset_ennAdd_left {a b : V} (ha : a ∈ˢ (ennrealSet : V))
    (hb : b ∈ˢ (ennrealSet : V)) : a ⊆ˢ ennAdd a b := by
  have h := ennAdd_mono (Subset.refl a) (enn_nonnegative hb)
  rw [ennAdd_zero ha] at h
  exact h

/-- **Source:** Jech, Chapter 4, a summand is below a nonnegative sum,
pp. 42, 44. **Statement:** The second extended summand is at most the sum.
**Proof:** Commute and apply the first-summand bound.
**Formalization:** Used to bound each part of a disjoint union. -/
theorem subset_ennAdd_right {a b : V} (ha : a ∈ˢ (ennrealSet : V))
    (hb : b ∈ˢ (ennrealSet : V)) : b ⊆ˢ ennAdd a b := by
  rw [ennAdd_comm]
  exact subset_ennAdd_left hb ha

/-- **Source:** Jech, Chapter 4, zero nonnegative sums,
pp. 42, 44. **Statement:** An extended sum is zero exactly when both
summands are zero.
**Proof:** Each summand lies between zero and the sum; the reverse
direction is the zero identity.
**Formalization:** Includes all extended values without finite assumptions. -/
theorem ennAdd_eq_zero_iff {a b : V} (ha : a ∈ˢ (ennrealSet : V))
    (hb : b ∈ˢ (ennrealSet : V)) :
    ennAdd a b = realZero ↔ a = realZero ∧ b = realZero := by
  constructor
  · intro he
    have hleft := subset_ennAdd_left ha hb
    have hright := subset_ennAdd_right ha hb
    rw [he] at hleft hright
    exact ⟨Subset.antisymm hleft (enn_nonnegative ha), Subset.antisymm hright (enn_nonnegative hb)⟩
  · rintro ⟨rfl, rfl⟩
    exact ennAdd_zero realZero_mem_ennrealSet

/-- **Source:** Jech, Chapter 4, addition through lower-cut unions,
pp. 42, 44. **Statement:** Adding a fixed cut to a family union gives
the union of the corresponding sums.
**Proof:** A rational summand in the union belongs to some constituent,
and the same rational witnesses work in that constituent's sum.
**Formalization:** An exact set equality preceding the valid-value restriction. -/
theorem realAdd_union_family (S b : V) :
    realAdd (sUnion S) b = sUnion (image (fun a => realAdd a b) S) := by
  apply ext
  intro x
  constructor
  · intro hx
    have hxQ : x ∈ˢ (rationalSet : V) :=
      (show realAdd (sUnion S) b ⊆ˢ (rationalSet : V) from sep_subset) x hx
    obtain ⟨q, rfl⟩ := mem_rationalSet.mp hxQ
    obtain ⟨r, t, hr, ht, hqt⟩ := mem_realAdd.mp hx
    obtain ⟨A, hA, hrA⟩ := mem_sUnion.mp hr
    exact mem_sUnion.mpr ⟨realAdd A b, mem_image.mpr ⟨A, hA, rfl⟩,
      mem_realAdd.mpr ⟨r, t, hrA, ht, hqt⟩⟩
  · intro hx
    obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    have hxQ : x ∈ˢ (rationalSet : V) :=
      (show realAdd A b ⊆ˢ (rationalSet : V) from sep_subset) x hxB
    obtain ⟨q, rfl⟩ := mem_rationalSet.mp hxQ
    obtain ⟨r, t, hr, ht, hqt⟩ := mem_realAdd.mp hxB
    exact mem_realAdd.mpr ⟨r, t, mem_sUnion.mpr ⟨A, hA, hr⟩, ht, hqt⟩

/-- **Source:** Jech, Chapter 4, order continuity of nonnegative addition,
pp. 42, 44. **Statement:** Adding a fixed extended value preserves every
nonempty extended supremum.
**Proof:** Such suprema are literal unions, and cut addition commutes
with those unions.
**Formalization:** The nonempty-family condition is explicit and necessary. -/
theorem ennAdd_sup {S b : V} (hS : S ⊆ˢ (ennrealSet : V))
    (hne : ∃ a, a ∈ˢ S) (hb : b ∈ˢ (ennrealSet : V)) :
    ennAdd (ennSup S) b = ennSup (image (fun a => ennAdd a b) S) := by
  have hsum : image (fun a => ennAdd a b) S ⊆ˢ (ennrealSet : V) := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    exact ennAdd_mem (hS a ha) hb
  have hsumne : ∃ y, y ∈ˢ image (fun a => ennAdd a b) S := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨ennAdd a b, mem_image.mpr ⟨a, ha, rfl⟩⟩
  rw [ennSup_eq_union hS hne, ennSup_eq_union hsum hsumne]
  exact realAdd_union_family S b

/-- **Source:** Jech, Chapter 4, finite bounds on measure values,
pp. 42, 44. **Statement:** An extended nonnegative value bounded by a
real is finite.
**Proof:** If it were infinity, the finite real would contain the whole
rational carrier, contradicting its proper-cut condition.
**Formalization:** This justifies ordinary real estimates when a finite
total cost bounds an individual cost. -/
theorem enn_finite_of_subset_real {a b : V} (ha : a ∈ˢ (ennrealSet : V))
    (hb : b ∈ˢ (realSet : V)) (hab : a ⊆ˢ b) : a ∈ˢ (realSet : V) := by
  apply (enn_finite_of_ne_top ha ?_).1
  intro he
  rw [he] at hab
  exact real_ne_ennTop hb (Subset.antisymm (mem_realSet.mp hb).subset hab)

/-- **Source:** Jech, Chapter 4, suprema of indexed measure values,
pp. 42, 44. **Statement:** An internal image family of valid extended
values has a valid extended supremum.
**Proof:** Image membership identifies its value assignment and carrier input.
**Formalization:** A convenience form for actual sequence and array images. -/
theorem ennSup_image_mem {A : V} {F : V → V}
    (hF : ∀ x, x ∈ˢ A → F x ∈ˢ (ennrealSet : V)) :
    ennSup (image F A) ∈ˢ (ennrealSet : V) := by
  apply ennSup_mem
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact hF x hx

/-- **Source:** Jech, Chapter 4, indexed supremum bounds,
pp. 42, 44. **Statement:** A value at an index is below the supremum
of all indexed values.
**Proof:** Include that value in the actual image family.
**Formalization:** Keeps the index set and assignment explicit. -/
theorem subset_ennSup_image {A x : V} (F : V → V) (hx : x ∈ˢ A) :
    F x ⊆ˢ ennSup (image F A) := subset_ennSup (mem_image.mpr ⟨x, hx, rfl⟩)

/-- **Source:** Jech, Chapter 4, universal bounds for indexed sums,
pp. 42, 44. **Statement:** An extended value bounds an indexed supremum
exactly when it bounds the assignment at every carrier input.
**Proof:** Expand image membership in the supremum universal property.
**Formalization:** Includes empty index carriers. -/
theorem ennSup_image_subset_iff {A b : V} (F : V → V)
    (hb : b ∈ˢ (ennrealSet : V)) :
    ennSup (image F A) ⊆ˢ b ↔ ∀ x, x ∈ˢ A → F x ⊆ˢ b := by
  constructor
  · intro h x hx
    exact Subset.trans (subset_ennSup_image F hx) h
  · intro h
    apply (ennSup_subset_iff hb).mpr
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
theorem ennInf_approx {S e : V} (hS : S ⊆ˢ (ennrealSet : V))
    (hfinite : ennInf S ∈ˢ (realSet : V)) (he : e ∈ˢ (realSet : V))
    (hep : RealLT realZero e) :
    ∃ a, a ∈ˢ S ∧ CutLT a (ennAdd (ennInf S) e) := by
  have heE : e ∈ˢ (ennrealSet : V) := mem_ennrealSet.mpr (Or.inl ⟨he, hep.1⟩)
  have hlt := realAdd_lt_add_left real_zero_one_mem.1 he hfinite hep
  rw [realAdd_zero hfinite] at hlt
  exact (ennInf_lt_iff hS (ennAdd_mem (ennInf_mem S) heE)).mp hlt

end Jech.Chapter04
