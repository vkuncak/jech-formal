import Jech.Chapter05.HahnBanachNormBounds

/-!
# The least bound and norm-preserving extension

## Constructing the operator norm

To say that an extension preserves a norm, we must first
construct that norm. For a bounded linear functional on a
normed subspace, form the actual set

$$\{0\}\ \cup\
  \left\{\frac{|f(x)|}{N(x)}:x\in W,\ N(x)>0\right\}.$$

A nonnegative real $C$ bounds this set exactly when
$|f(x)|\leq C N(x)$ throughout $W$. At a positive norm value,
this equivalence is multiplication or division by that
positive real. At norm zero, definiteness gives $x=0$ and
linearity gives $f(x)=0$.

The set is nonempty, and any given functional bound bounds it.
Its real supremum is therefore an actual least functional
bound, the **operator norm**. Including zero makes this
construction work without a special choice of nonzero vector;
in particular it covers the zero-dimensional domain.

<details class="proof" markdown="1">
<summary>Proof of existence and uniqueness of the operator norm</summary>

Replacement forms the ratio image of the positive-norm part
of the domain. Every ratio is a constructed real. An upper
bound of this set is nonnegative because zero is a member.
Multiply its ratio inequalities by positive norm values to
recover all functional estimates; the zero-norm case follows
from linearity and definiteness.

Real completeness now supplies the supremum. The equivalence
just proved shows that it is itself a functional bound.
Its leastness among upper bounds is precisely leastness among
nonnegative functional bounds. Two such least bounds contain
one another as cuts and hence are equal.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {E v0 : V} {addE smul : V → V → V} {negE : V → V}
variable {hE : IsRealVectorSpaceOn E v0 addE negE smul}

/-- **Source:** Jech, Chapter 5, operator norm in the norm-preserving Hahn–Banach formulation, p.50.
**Definition:** The ratio set contains zero and every magnitude-to-norm quotient at a domain vector of positive norm.
**Rationale:** Its supremum will be the least bound, including an empty positive-norm domain.
**Formalization:** Uses an internal separated domain and Replacement image, with actual real division. -/
noncomputable def functionalNormRatios (f N W : V) : V :=
  binUnion (sing realZero)
    (image (fun x => realDiv (realAbs (value f x)) (value N x))
      (sep W (fun x => RealLT realZero (value N x))))

/-- **Source:** Jech, Chapter 5, real carrier of norm ratios, p.50.
**Statement:** Every member of the actual ratio set is a constructed real.
**Proof:** Zero is real, and each ratio is a quotient of two actual graph values with real absolute value.
**Formalization:** All domain inclusions and function-range hypotheses are explicit. -/
theorem functionalNormRatios_subset {W f N : V}
    (hf : IsRealLinearFunctional hE W f) (hN : IsRealNormOn hE N) :
    functionalNormRatios f N W ⊆ˢ realSet := by
  intro a ha
  rcases mem_binUnion.mp ha with ha | ha
  · exact (mem_sing.mp ha).symm ▸ real_zero_one_mem.1
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact realDiv_mem_realSet
      (realAbs_mem_realSet (function_value_mem hf.function (mem_sep.mp hx).1))
      (function_value_mem hN.function (hf.subspace.subset x (mem_sep.mp hx).1))

/-- **Source:** Jech, Chapter 5, equivalence of ratio and functional bounds, p.50.
**Statement:** A real upper bound of the ratio set is exactly a nonnegative functional norm bound.
**Proof:** Divide the functional estimate by a positive norm for one direction; multiply a ratio estimate back for the other, treating norm zero by definiteness and linearity.
**Formalization:** The two sides concern the same internal ratio set and actual graph values. -/
theorem functionalNormRatios_upper_iff {W f N C : V}
    (hf : IsRealLinearFunctional hE W f) (hN : IsRealNormOn hE N) (hC : C ∈ˢ realSet) :
    IsUpperBoundOf RealLT realSet (functionalNormRatios f N W) C ↔
      realZero ⊆ˢ C ∧ FunctionalNormBound f N W C := by
  classical
  constructor
  · intro hu
    have hC0 : realZero ⊆ˢ C := cut_le_iff.mp
      (hu.2 _ (mem_binUnion.mpr (Or.inl (mem_sing.mpr rfl))))
    refine ⟨hC0, ?_⟩
    intro x hx
    have hxE := hf.subspace.subset x hx
    have hnx := function_value_mem hN.function hxE
    have hfx := function_value_mem hf.function hx
    by_cases hn0 : value N x = realZero
    · have hx0 := (hN.zero_iff hxE).mp hn0
      rw [hx0, hf.value_zero, realAbs_zero, ← hx0, hn0, realMul_zero hC]
      exact Subset.refl _
    · have hnp : RealLT realZero (value N x) :=
        ⟨hN.nonnegative hxE, Ne.symm hn0⟩
      have hr : realDiv (realAbs (value f x)) (value N x) ∈ˢ functionalNormRatios f N W :=
        mem_binUnion.mpr (Or.inr (mem_image.mpr
          ⟨x, mem_sep.mpr ⟨hx, hnp⟩, rfl⟩))
      let a : RealFieldPoint V := ⟨realAbs (value f x), realAbs_mem_realSet hfx⟩
      let n : RealFieldPoint V := ⟨value N x, hnx⟩
      let c : RealFieldPoint V := ⟨C, hC⟩
      have hratio : a * n⁻¹ ≤ c :=
        (realFieldPoint_le_iff _ _).mpr (cut_le_iff.mp (hu.2 _ hr))
      have hn : 0 < n := hnp
      have hmul := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hratio
        (Lean.Grind.Preorder.le_of_lt hn)
      rw [Lean.Grind.Semiring.mul_assoc, Lean.Grind.Field.inv_mul_cancel
        (Lean.Grind.Preorder.ne_of_gt hn), Lean.Grind.Semiring.mul_one] at hmul
      exact (realFieldPoint_le_iff _ _).mp hmul
  · rintro ⟨hC0, hbound⟩
    refine ⟨hC, ?_⟩
    intro r hr
    rcases mem_binUnion.mp hr with hr | hr
    · rw [mem_sing.mp hr]
      exact cut_le_iff.mpr hC0
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
      have hxW := (mem_sep.mp hx).1
      have hxE := hf.subspace.subset x hxW
      let a : RealFieldPoint V := ⟨realAbs (value f x),
        realAbs_mem_realSet (function_value_mem hf.function hxW)⟩
      let n : RealFieldPoint V := ⟨value N x, function_value_mem hN.function hxE⟩
      let c : RealFieldPoint V := ⟨C, hC⟩
      have h : a ≤ c * n := (realFieldPoint_le_iff _ _).mpr (hbound x hxW)
      have hn : 0 < n := (mem_sep.mp hx).2
      have hi : 0 ≤ n⁻¹ :=
        Lean.Grind.Preorder.le_of_lt (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr hn)
      have hmul := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right h hi
      rw [Lean.Grind.Semiring.mul_assoc, Lean.Grind.Field.mul_inv_cancel
        (Lean.Grind.Preorder.ne_of_gt hn), Lean.Grind.Semiring.mul_one] at hmul
      exact (OrderedFieldPoint.le_iff_val real_orderedField _ _).mp hmul

/-- **Source:** Jech, Chapter 5, exact operator-norm predicate for Hahn–Banach, p.50.
**Definition:** The operator norm is a nonnegative real functional bound below every other such bound.
**Rationale:** States the characteristic property proved by the ratio-supremum construction.
**Formalization:** Existence is proved next; this predicate does not assume an extension or a norm value. -/
def IsFunctionalNorm (f N W C : V) : Prop :=
  C ∈ˢ realSet ∧ realZero ⊆ˢ C ∧ FunctionalNormBound f N W C ∧
    ∀ D, D ∈ˢ realSet → realZero ⊆ˢ D → FunctionalNormBound f N W D → C ⊆ˢ D

/-- **Source:** Jech, Chapter 5, existence of the norm of a bounded functional, p.50.
**Statement:** Every real linear functional with one finite nonnegative norm bound has an actual least such bound.
**Proof:** Take the real supremum of the nonempty bounded internal ratio set and use the proved bound equivalence.
**Formalization:** Both the constructed ratio carrier and its supremum are sets in V.
**Axiom note:** No internal Choice is used to construct the operator norm. -/
theorem functionalNorm_exists {W f N D : V}
    (hf : IsRealLinearFunctional hE W f) (hN : IsRealNormOn hE N)
    (hD : D ∈ˢ realSet) (hD0 : realZero ⊆ˢ D) (hd : FunctionalNormBound f N W D) :
    ∃ C, IsFunctionalNorm f N W C := by
  obtain ⟨C, hC⟩ := real_complete.supremum (functionalNormRatios f N W)
    (functionalNormRatios_subset hf hN)
    ⟨realZero, mem_binUnion.mpr (Or.inl (mem_sing.mpr rfl))⟩
    ⟨D, (functionalNormRatios_upper_iff hf hN hD).mpr ⟨hD0, hd⟩⟩
  have hbound := (functionalNormRatios_upper_iff hf hN hC.1.1).mp hC.1
  exact ⟨C, hC.1.1, hbound.1, hbound.2, fun A hA hA0 ha =>
    cut_le_iff.mp (hC.2 A ((functionalNormRatios_upper_iff hf hN hA).mpr ⟨hA0, ha⟩))⟩

/-- **Source:** Jech, Chapter 5, uniqueness of the operator norm, p.50.
**Statement:** A functional has at most one least nonnegative norm bound.
**Proof:** Apply each leastness condition to the other bound and use cut antisymmetry.
**Formalization:** Uniqueness is equality of actual real sets. -/
theorem IsFunctionalNorm.unique {f N W C D : V}
    (hC : IsFunctionalNorm f N W C) (hD : IsFunctionalNorm f N W D) : C = D :=
  Subset.antisymm (hC.2.2.2 D hD.1 hD.2.1 hD.2.2.1)
    (hD.2.2.2 C hC.1 hC.2.1 hC.2.2.1)

/-!
## The norm is unchanged by the extension

Apply the proved norm-bound extension theorem at the least
bound of $f$. The extension has that same bound. Conversely,
every bound for the extension bounds its restriction, because
the two graphs agree on the original domain. The least old
bound is therefore at most every bound for the extension.
It is exactly the extension's operator norm.

**Norm-preserving Hahn–Banach theorem, real form.** A bounded
real linear functional on a subspace of a normed real vector
space extends to the whole space with the same operator norm,
assuming AC. No completeness of the normed vector space is
required.

<details class="proof" markdown="1">
<summary>Proof of norm preservation</summary>

Construct the old operator norm by the preceding supremum
theorem. Extend at that particular bound. The old leastness
condition gives leastness for the extension: any bound for
the extension restricts to a bound for the original graph.
Thus a single actual real satisfies the operator-norm
predicate for both functionals.

</details>
-/

/-- **Source:** Jech, Chapter 5, norm-preserving real Hahn–Banach Extension Theorem, p.50.
**Statement:** Under AC, a bounded real functional extends to the entire normed vector space, and a single actual real is the operator norm of both graphs.
**Proof:** Construct the old least bound, extend at it, and restrict every possible new bound back to the old domain.
**Formalization:** Includes actual existence of the operator norm and of the extending graph, with no completeness hypothesis on the normed carrier.
**Axiom note:** AC is explicit only for functional extension. -/
theorem hahnBanach_norm_preserving {W f N : V} (hAC : AxiomOfChoice V)
    (hf : IsRealLinearFunctional hE W f) (hN : IsRealNormOn hE N)
    (hbounded : ∃ D, D ∈ˢ realSet ∧ realZero ⊆ˢ D ∧ FunctionalNormBound f N W D) :
    ∃ g C, IsRealLinearFunctional hE E g ∧ f ⊆ˢ g ∧
      IsFunctionalNorm f N W C ∧ IsFunctionalNorm g N E C := by
  obtain ⟨D, hD, hD0, hd⟩ := hbounded
  obtain ⟨C, hC⟩ := functionalNorm_exists hf hN hD hD0 hd
  obtain ⟨g, hg, hfg, hgb⟩ :=
    hahnBanach_norm_bound hAC hf hN hC.1 hC.2.1 hC.2.2.1
  refine ⟨g, C, hg, hfg, hC, hC.1, hC.2.1, hgb, ?_⟩
  intro A hA hA0 hga
  apply hC.2.2.2 A hA hA0
  intro x hx
  have he := ((function_subset_iff hf.function.1 hg.function.1).mp hfg).2
    x (hf.function.2.1.symm ▸ hx)
  rw [he]
  exact hga x (hf.subspace.subset x hx)

end Jech.Chapter05
