import Jech.Chapter05.OneVectorExtensions
import Jech.Chapter04.OrderedFieldUniqueness

/-!
# Real vector spaces and exact algebraic views

## The real scalars are the constructed cuts

For the Hahn–Banach application we use the real field already
constructed in Chapter 4. Its elements are the same rational
Dedekind cuts, and its operations are the proved cut operations.
The general field and vector-space definitions used in the
basis theorem therefore apply without introducing a new real
line.

It is useful to perform a calculation with a vector together
with its proof of membership in the vector carrier. Such a
typed point has exactly one underlying internal set. Equality
of the underlying sets is equality of the points, and every
carrier member has a point. Addition and scalar multiplication
on points project to the given operations. This faithful view
lets elementary abelian-group calculations be checked without
repeating membership proofs in every line.

No extension of a functional, scalar representation, or
Hahn–Banach conclusion is included in these algebraic data.
The one-vector representation remains the actual Replacement
image of a subspace times the scalar carrier.

<details class="proof" markdown="1">
<summary>Proof of the real-field and vector-view laws</summary>

The real-field record is assembled from the previously proved
arithmetic laws of the constructed cuts. The vector-view
operations pair each given operation value with its closure
proof. The additive group laws and the scalar distributive,
associative, unit, and zero laws follow by projecting and
applying the vector-space laws already proved. Projection is
injective because its only extra data are membership proofs.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-- **Source:** Jech, Chapter 5, real scalars for the named Hahn–Banach application, p.50.
**Statement:** The constructed real carrier with its constructed operations is a field in the general internal sense.
**Proof:** Assemble the Chapter 4 arithmetic and nontriviality theorems.
**Formalization:** This theorem identifies the scalar carrier; it does not postulate another real field. -/
theorem real_isField :
    IsFieldOn (realSet : V) realZero realOne realAdd realMul realNeg realInv := by
  exact {
    zero_mem := real_zero_one_mem.1
    one_mem := real_zero_one_mem.2
    zero_ne_one := fun he => real_complete.irrefl real_zero_one_mem.2 (he ▸ realZero_lt_one)
    add_closed := realAdd_mem_realSet
    mul_closed := realMul_mem_realSet
    neg_closed := realNeg_mem_realSet
    add_comm := fun {_ _} _ _ => realAdd_comm _ _
    add_assoc := fun {_ _ _} _ _ _ => realAdd_assoc _ _ _
    add_zero := realAdd_zero
    zero_add := realZero_add
    add_neg := realAdd_neg_cancel
    mul_comm := realMul_comm
    mul_assoc := realMul_assoc
    mul_one := realMul_one
    one_mul := fun {x} hx => (realMul_comm real_zero_one_mem.2 hx).trans (realMul_one hx)
    mul_zero := realMul_zero
    zero_mul := realZero_mul
    mul_add := realMul_add
    add_mul := realMul_add_left
    inv_closed := realInv_mem_realSet
    inv_zero := realInv_zero
    mul_inv_cancel := realMul_inv_cancel }

/-- **Source:** Jech, Chapter 5, real vector-space terminology for Hahn–Banach, p.50.
**Definition:** A real vector space is a vector space over the actual constructed real field.
**Rationale:** Fixes the scalar carrier and all scalar operations explicitly.
**Formalization:** This abbreviation retains the original internal vector carrier and operations. -/
abbrev IsRealVectorSpaceOn (E zero : V) (add : V → V → V) (neg : V → V)
    (smul : V → V → V) : Prop :=
  IsVectorSpaceOn real_isField E zero add neg smul

variable {E v0 : V} {addE smul : V → V → V} {negE : V → V}

/-- **Source:** Jech, Chapter 5, algebraic support for the Hahn–Banach application, p.50.
**Definition:** A typed real-vector point is an actual member of the given internal vector carrier.
**Rationale:** Allows exact group calculations with membership recorded once.
**Formalization:** Projection is proved bijective onto the original carrier; no alternate vector universe is assumed. -/
structure RealVectorPoint (hE : IsRealVectorSpaceOn E v0 addE negE smul) where
  /-- The internal vector. -/
  val : V
  /-- Its membership in the fixed carrier. -/
  mem : val ∈ˢ E

namespace RealVectorPoint

variable (hE : IsRealVectorSpaceOn E v0 addE negE smul)

/-- **Source:** Jech, Chapter 5, faithful vector view, p.50.
**Statement:** Equality of underlying vectors implies equality of typed points.
**Proof:** The remaining fields are proofs of the same membership.
**Formalization:** Establishes injectivity of projection. -/
theorem ext {x y : RealVectorPoint hE} (he : x.val = y.val) : x = y := by
  cases x
  cases y
  cases he
  rfl

/-- **Source:** Jech, Chapter 5, faithful vector carrier, p.50.
**Statement:** Every carrier member occurs as the value of a typed vector.
**Proof:** Attach the given membership proof.
**Formalization:** Supplies surjectivity onto the exact original carrier. -/
theorem value_surjective {x : V} (hx : x ∈ˢ E) :
    ∃ y : RealVectorPoint hE, y.val = x := ⟨⟨x, hx⟩, rfl⟩

/-- **Source:** Jech, Chapter 5, additive algebra in the Hahn–Banach proof, p.50.
**Definition:** Typed vectors inherit the actual internal additive group operations.
**Rationale:** Kernel-checked abelian-group reasoning can then be used in vector identities.
**Formalization:** All group laws are proved by projection from the vector-space record. -/
@[instance_reducible] noncomputable def instAddCommGroup :
    Lean.Grind.AddCommGroup (RealVectorPoint hE) where
  zero := ⟨v0, hE.zero_mem⟩
  add x y := ⟨addE x.val y.val, hE.add_closed x.mem y.mem⟩
  neg x := ⟨negE x.val, hE.neg_closed x.mem⟩
  sub x y := ⟨addE x.val (negE y.val), hE.add_closed x.mem (hE.neg_closed y.mem)⟩
  add_zero x := ext hE (hE.add_zero x.mem)
  add_comm x y := ext hE (hE.add_comm x.mem y.mem)
  add_assoc x y z := ext hE (hE.add_assoc x.mem y.mem z.mem)
  neg_add_cancel x := ext hE (hE.neg_add x.mem)
  sub_eq_add_neg _ _ := rfl

attribute [instance] instAddCommGroup

/-- **Source:** Jech, Chapter 5, scalar multiplication in the exact vector view, p.50.
**Definition:** Scale a typed vector by a typed point of the constructed real field.
**Rationale:** Both arguments retain their carrier certificates.
**Formalization:** Projection is literally the original scalar-action assignment. -/
noncomputable def scale (a : RealFieldPoint V) (x : RealVectorPoint hE) :
    RealVectorPoint hE :=
  ⟨smul a.val x.val, hE.smul_closed a.mem x.mem⟩

/-- **Source:** Jech, Chapter 5, distribution over vector addition, p.50.
**Statement:** Scaling distributes over the sum of two typed vectors.
**Proof:** Project and apply the vector-space distributive law.
**Formalization:** The identity concerns the given internal operations. -/
theorem scale_add (a : RealFieldPoint V) (x y : RealVectorPoint hE) :
    scale hE a (x + y) = scale hE a x + scale hE a y :=
  ext hE (hE.smul_add a.mem x.mem y.mem)

/-- **Source:** Jech, Chapter 5, distribution over scalar addition, p.50.
**Statement:** Adding scalars adds their multiples of a fixed vector.
**Proof:** Project and apply scalar distributivity.
**Formalization:** Scalar addition is the Chapter 4 real addition. -/
theorem add_scale (a b : RealFieldPoint V) (x : RealVectorPoint hE) :
    scale hE (a + b) x = scale hE a x + scale hE b x :=
  ext hE (hE.add_smul a.mem b.mem x.mem)

/-- **Source:** Jech, Chapter 5, composition of scalar multiplications, p.50.
**Statement:** The product of two scalars acts by successive multiplication.
**Proof:** Project and use the scalar associativity law.
**Formalization:** Real multiplication and vector multiplication retain their exact carriers. -/
theorem mul_scale (a b : RealFieldPoint V) (x : RealVectorPoint hE) :
    scale hE (a * b) x = scale hE a (scale hE b x) :=
  ext hE (hE.mul_smul a.mem b.mem x.mem)

/-- **Source:** Jech, Chapter 5, identity scalar, p.50.
**Statement:** The scalar one leaves a typed vector unchanged.
**Proof:** Project and apply the unit scalar law.
**Formalization:** One is the constructed real unit. -/
theorem one_scale (x : RealVectorPoint hE) : scale hE 1 x = x := by
  apply ext hE
  change smul (1 : RealFieldPoint V).val x.val = x.val
  rw [OrderedFieldPoint.val_one, hE.one_smul x.mem]

/-- **Source:** Jech, Chapter 5, zero scalar, p.50.
**Statement:** The scalar zero sends every vector to zero.
**Proof:** Use the zero-scalar theorem derived from vector-space distributivity.
**Formalization:** No extra vector-space axiom is added. -/
theorem zero_scale (x : RealVectorPoint hE) : scale hE 0 x = 0 :=
  ext hE (hE.zero_smul x.mem)

/-- **Source:** Jech, Chapter 5, scaling the zero vector, p.50.
**Statement:** Every scalar multiple of the zero vector is zero.
**Proof:** Use the derived scalar-times-zero identity.
**Formalization:** Both zero values are those of the fixed structures. -/
theorem scale_zero (a : RealFieldPoint V) : scale hE a 0 = 0 :=
  ext hE (hE.smul_zero a.mem)

/-- **Source:** Jech, Chapter 5, negative scalar multiples, p.50.
**Statement:** Negating a scalar negates its multiple of a vector.
**Proof:** Project and apply the derived negative-scalar identity.
**Formalization:** Gives the subtraction rule needed for uniqueness of one-vector coordinates. -/
theorem neg_scale (a : RealFieldPoint V) (x : RealVectorPoint hE) :
    scale hE (-a) x = -(scale hE a x) :=
  ext hE (hE.neg_smul a.mem x.mem)

/-- **Source:** Jech, Chapter 5, scaling vector negatives, p.50.
**Statement:** Scaling commutes with vector negation.
**Proof:** The two scaled vectors sum to zero, so additive inverse uniqueness identifies them.
**Formalization:** Derived from distribution over vector addition. -/
theorem scale_neg (a : RealFieldPoint V) (x : RealVectorPoint hE) :
    scale hE a (-x) = -(scale hE a x) := by
  have hh := scale_add hE a (-x) x
  rw [Lean.Grind.AddCommGroup.neg_add_cancel, scale_zero] at hh
  apply (Lean.Grind.AddCommGroup.add_left_inj (scale hE a x)).mp
  rw [Lean.Grind.AddCommGroup.neg_add_cancel]
  exact hh.symm

/-- **Source:** Jech, Chapter 5, scalar subtraction in the one-vector argument, p.50.
**Statement:** A difference of scalar multiples is the multiple by the difference.
**Proof:** Expand subtraction, use scalar distributivity, and negate the second term.
**Formalization:** The additive-group bridge only normalizes this exact internal identity. -/
theorem sub_scale (a b : RealFieldPoint V) (x : RealVectorPoint hE) :
    scale hE (a - b) x = scale hE a x - scale hE b x := by
  change scale hE (a + (-b)) x = _
  rw [add_scale, neg_scale]
  rfl

/-- **Source:** Jech, Chapter 5, inversion of a nonzero scalar in Hahn–Banach, p.50.
**Statement:** Scaling by a nonzero scalar and then its inverse recovers the vector.
**Proof:** Combine scalar associativity, the field inverse law, and the unit action.
**Formalization:** The nonzero premise is explicit. -/
theorem inv_scale_scale {a : RealFieldPoint V} (ha : a ≠ 0) (x : RealVectorPoint hE) :
    scale hE a⁻¹ (scale hE a x) = x := by
  rw [← mul_scale, Lean.Grind.Field.inv_mul_cancel ha, one_scale]

/-- **Source:** Jech, Chapter 5, integral linear identities in the Hahn–Banach proof, p.50.
**Definition:** Integer multiples of typed vectors are scalar multiples by the corresponding constructed real integers.
**Rationale:** Provides the checked module laws used to normalize finite additive expressions.
**Formalization:** The laws follow from real numeral arithmetic and the proved scalar identities. -/
@[instance_reducible] noncomputable def instIntModule :
    Lean.Grind.IntModule (RealVectorPoint hE) where
  toAddCommGroup := instAddCommGroup hE
  nsmul := ⟨fun n x => scale hE (n : RealFieldPoint V) x⟩
  zsmul := ⟨fun n x => scale hE (n : RealFieldPoint V) x⟩
  zero_zsmul x := by
    change scale hE ((0 : Int) : RealFieldPoint V) x = 0
    rw [Lean.Grind.Ring.intCast_zero, zero_scale]
  one_zsmul x := by
    change scale hE ((1 : Int) : RealFieldPoint V) x = x
    rw [Lean.Grind.Ring.intCast_one, one_scale]
  add_zsmul n m x := by
    change scale hE ((n + m : Int) : RealFieldPoint V) x = _
    rw [Lean.Grind.Ring.intCast_add, add_scale]
    rfl
  zsmul_natCast_eq_nsmul n x := by
    change scale hE ((n : Int) : RealFieldPoint V) x = _
    rw [Lean.Grind.Ring.intCast_natCast]
    rfl

attribute [instance] instIntModule

end RealVectorPoint

end Jech.Chapter05
