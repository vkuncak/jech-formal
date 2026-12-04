import Jech.Chapter07.BooleanRing

/-!
# Fields and vector spaces on internal carriers

## The algebraic data in the basis theorem

The assertion that every vector space has a basis concerns a set
of scalars, a set of vectors, and the algebraic operations on
those sets. We keep both carriers inside the same set universe.
A field has the usual nontrivial commutative-ring laws together
with reciprocals for its nonzero elements. A vector space has
an abelian addition law and a scalar action satisfying the two
distributive laws, compatibility with scalar multiplication, and
the unit law.

The commutative-ring interface already checked in the supporting
Boolean-ring development is reused here. Its axioms describe
general rings, even though its first application was a Boolean
ring. This supporting import does not assume a basis theorem or
any of the conclusions being proved. Reciprocal at zero is
totalized to zero; its cancellation law is restricted to nonzero
scalars.

We will define subspaces and spans as actual subsets of the
vector carrier. The operations below are carrier-closed
assignments, and their restricted graphs are separately proved
to be internal functions. Thus neither the scalar field nor the
vector space is replaced by an unrelated ambient type.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, field and vector-space data for the named Zorn applications, p.50.
**Definition:** A field on an internal carrier is a nontrivial commutative ring
with a carrier-closed reciprocal, reciprocal zero equal to zero, and multiplicative
cancellation of each nonzero element with its reciprocal.
**Rationale:** Includes fields of every characteristic and does not assume an order.
**Formalization:** Reuses the checked general ring interface and retains all data on V. -/
structure IsFieldOn (K zero one : V) (add mul : V → V → V) (neg inv : V → V) : Prop
    extends IsCommutativeRingOn K zero one add mul neg where
  inv_closed : ∀ {a}, a ∈ˢ K → inv a ∈ˢ K
  inv_zero : inv zero = zero
  mul_inv_cancel : ∀ {a}, a ∈ˢ K → a ≠ zero → mul a (inv a) = one

variable {K k0 k1 E v0 : V}
variable {addK mulK addE : V → V → V} {negK invK negE : V → V}
variable {smul : V → V → V}
variable {hK : IsFieldOn K k0 k1 addK mulK negK invK}

/-- **Source:** Jech, Chapter 5, internal field operations in the basis application, p.50.
**Statement:** Addition, multiplication, negation, and reciprocal have actual internal function graphs.
**Proof:** Apply Replacement to their carrier-closure laws.
**Formalization:** The two binary graphs have domain K times K, and the unary graphs have domain K. -/
theorem IsFieldOn.operationGraphs (hK : IsFieldOn K k0 k1 addK mulK negK invK) :
    IsFunctionFrom (booleanBinaryGraph K addK) (prod K K) K ∧
      IsFunctionFrom (booleanBinaryGraph K mulK) (prod K K) K ∧
      IsFunctionFrom (graph K negK) K K ∧ IsFunctionFrom (graph K invK) K K :=
  ⟨booleanBinaryGraph_function hK.add_closed, booleanBinaryGraph_function hK.mul_closed,
    graph_isFunctionFrom (fun _ hx => hK.neg_closed hx),
    graph_isFunctionFrom (fun _ hx => hK.inv_closed hx)⟩

/-- **Source:** Jech, Chapter 5, division in the basis extension argument, p.50.
**Statement:** A nonzero field element also cancels with its reciprocal on the left.
**Proof:** Commute the two factors and apply the field inverse law.
**Formalization:** Both factors remain in the declared internal scalar carrier. -/
theorem IsFieldOn.inv_mul_cancel (hK : IsFieldOn K k0 k1 addK mulK negK invK)
    {a : V} (ha : a ∈ˢ K) (hne : a ≠ k0) : mulK (invK a) a = k1 := by
  rw [hK.mul_comm (hK.inv_closed ha) ha]
  exact hK.mul_inv_cancel ha hne

/-- **Source:** Jech, Chapter 5, vector-space basis application of Zorn, p.50.
**Definition:** A vector space on E over an internal field has closed vector
addition, negation and scalar action, the abelian-group laws, and the four
usual scalar-action laws.
**Rationale:** States the complete algebraic hypotheses of the basis theorem.
**Formalization:** The field and vector carriers are actual sets; no
independence, spanning, or extension axiom is built into this structure. -/
structure IsVectorSpaceOn
    (hK : IsFieldOn K k0 k1 addK mulK negK invK)
    (E zero : V) (add : V → V → V) (neg : V → V) (smul : V → V → V) : Prop where
  zero_mem : zero ∈ˢ E
  add_closed : ∀ {x y}, x ∈ˢ E → y ∈ˢ E → add x y ∈ˢ E
  neg_closed : ∀ {x}, x ∈ˢ E → neg x ∈ˢ E
  smul_closed : ∀ {a x}, a ∈ˢ K → x ∈ˢ E → smul a x ∈ˢ E
  add_assoc : ∀ {x y z}, x ∈ˢ E → y ∈ˢ E → z ∈ˢ E → add (add x y) z = add x (add y z)
  add_comm : ∀ {x y}, x ∈ˢ E → y ∈ˢ E → add x y = add y x
  add_zero : ∀ {x}, x ∈ˢ E → add x zero = x
  add_neg : ∀ {x}, x ∈ˢ E → add x (neg x) = zero
  one_smul : ∀ {x}, x ∈ˢ E → smul k1 x = x
  mul_smul : ∀ {a b x}, a ∈ˢ K → b ∈ˢ K → x ∈ˢ E →
    smul (mulK a b) x = smul a (smul b x)
  smul_add : ∀ {a x y}, a ∈ˢ K → x ∈ˢ E → y ∈ˢ E →
    smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ {a b x}, a ∈ˢ K → b ∈ˢ K → x ∈ˢ E →
    smul (addK a b) x = add (smul a x) (smul b x)

variable {hE : IsVectorSpaceOn hK E v0 addE negE smul}

/-- **Source:** Jech, Chapter 5, internal scalar multiplication in the basis application, p.50.
**Definition:** The graph of the scalar action on K times E.
**Rationale:** Scalar multiplication has different scalar and vector input carriers.
**Formalization:** Replacement forms its actual internal ordered-pair graph. -/
noncomputable def scalarActionGraph (K E : V) (smul : V → V → V) : V :=
  graph (prod K E) (fun p => smul (pairFirst p) (pairSecond p))

/-- **Source:** Jech, Chapter 5, actual vector-space operation graphs, p.50.
**Statement:** Vector addition, negation, and scalar multiplication are actual internal functions.
**Proof:** Their closure laws type each value of the restricted graph.
**Formalization:** Records the exact product domain of scalar multiplication. -/
theorem IsVectorSpaceOn.operationGraphs (hE : IsVectorSpaceOn hK E v0 addE negE smul) :
    IsFunctionFrom (booleanBinaryGraph E addE) (prod E E) E ∧
      IsFunctionFrom (graph E negE) E E ∧
      IsFunctionFrom (scalarActionGraph K E smul) (prod K E) E := by
  refine ⟨booleanBinaryGraph_function hE.add_closed,
    graph_isFunctionFrom (fun _ hx => hE.neg_closed hx), graph_isFunctionFrom ?_⟩
  intro p hp
  obtain ⟨a, ha, x, hx, rfl⟩ := mem_prod.mp hp
  simpa only [pairFirst_kpair, pairSecond_kpair] using hE.smul_closed ha hx

/-!
## Cancellation and zero coefficients

The following elementary consequences explain how a linear
dependence can be solved for a vector with nonzero coefficient.
Vector addition admits cancellation. Scalar multiplication by
zero gives the zero vector, and every scalar sends the zero
vector to zero. These facts are derived from the group and
distributive laws, not inserted as special assumptions for the
basis proof.

<details class="proof" markdown="1">
<summary>Proof of cancellation and the zero laws</summary>

Add the negative of the common summand to an equality of two
sums, reassociate, and cancel the opposite pair. For a scalar
multiple of zero, distribute over zero plus zero; cancellation
then forces that multiple to be zero. Applying the other
distributive law to zero plus zero in the scalar field gives
the zero-scalar law. Finally, applying a reciprocal coefficient
to a scalar multiple reduces the scalar product to one.

</details>
-/

/-- **Source:** Jech, Chapter 5, group identities used in basis extension, p.50.
**Statement:** Zero is also a left identity for vector addition.
**Proof:** Commute the two summands and use the right identity.
**Formalization:** Retains the vector-carrier hypothesis. -/
theorem IsVectorSpaceOn.zero_add (hE : IsVectorSpaceOn hK E v0 addE negE smul)
    {x : V} (hx : x ∈ˢ E) : addE v0 x = x := by
  rw [hE.add_comm hE.zero_mem hx, hE.add_zero hx]

/-- **Source:** Jech, Chapter 5, group identities used in basis extension, p.50.
**Statement:** The negative vector also cancels on the left.
**Proof:** Commute the opposite pair.
**Formalization:** The negative is a vector by the declared closure law. -/
theorem IsVectorSpaceOn.neg_add (hE : IsVectorSpaceOn hK E v0 addE negE smul)
    {x : V} (hx : x ∈ˢ E) : addE (negE x) x = v0 := by
  rw [hE.add_comm (hE.neg_closed hx) hx, hE.add_neg hx]

/-- **Source:** Jech, Chapter 5, cancellation in the basis extension argument, p.50.
**Statement:** A common left vector summand cancels.
**Proof:** Add its negative, reassociate, and use the two zero identities.
**Formalization:** This is equality cancellation on the actual vector carrier. -/
theorem IsVectorSpaceOn.add_left_cancel (hE : IsVectorSpaceOn hK E v0 addE negE smul)
    {x y z : V} (hx : x ∈ˢ E) (hy : y ∈ˢ E) (hz : z ∈ˢ E)
    (he : addE x y = addE x z) : y = z := by
  have hh := congrArg (addE (negE x)) he
  rw [← hE.add_assoc (hE.neg_closed hx) hx hy,
    ← hE.add_assoc (hE.neg_closed hx) hx hz, hE.neg_add hx,
    hE.zero_add hy, hE.zero_add hz] at hh
  exact hh

/-- **Source:** Jech, Chapter 5, zero coefficients in the basis argument, p.50.
**Statement:** Every scalar sends the zero vector to zero.
**Proof:** Distribute over zero plus zero and cancel one copy of the resulting vector.
**Formalization:** Derived from the vector-space laws for every scalar in K. -/
theorem IsVectorSpaceOn.smul_zero (hE : IsVectorSpaceOn hK E v0 addE negE smul)
    {a : V} (ha : a ∈ˢ K) : smul a v0 = v0 := by
  have hx := hE.smul_closed ha hE.zero_mem
  apply hE.add_left_cancel hx hx hE.zero_mem
  rw [hE.add_zero hx, ← hE.smul_add ha hE.zero_mem hE.zero_mem, hE.add_zero hE.zero_mem]

/-- **Source:** Jech, Chapter 5, zero coefficients in the basis argument, p.50.
**Statement:** The zero scalar sends every vector to the zero vector.
**Proof:** Distribute the sum of two zero scalars and cancel one resulting summand.
**Formalization:** Zero-scalar multiplication is derived rather than assumed. -/
theorem IsVectorSpaceOn.zero_smul (hE : IsVectorSpaceOn hK E v0 addE negE smul)
    {x : V} (hx : x ∈ˢ E) : smul k0 x = v0 := by
  have hz := hE.smul_closed hK.zero_mem hx
  apply hE.add_left_cancel hz hz hE.zero_mem
  rw [hE.add_zero hz, ← hE.add_smul hK.zero_mem hK.zero_mem hx, hK.add_zero hK.zero_mem]

/-- **Source:** Jech, Chapter 5, division by a nonzero coefficient in basis extension, p.50.
**Statement:** Acting by a nonzero scalar and then by its reciprocal recovers the vector.
**Proof:** Combine scalar-action associativity, the field inverse law, and the unit action.
**Formalization:** Both coefficient membership and nonzeroness are explicit. -/
theorem IsVectorSpaceOn.inv_smul_smul (hE : IsVectorSpaceOn hK E v0 addE negE smul)
    {a x : V} (ha : a ∈ˢ K) (hne : a ≠ k0) (hx : x ∈ˢ E) :
    smul (invK a) (smul a x) = x := by
  rw [← hE.mul_smul (hK.inv_closed ha) ha hx, hK.inv_mul_cancel ha hne, hE.one_smul hx]

/-- **Source:** Jech, Chapter 5, grouping finite linear expressions in the basis argument, p.50.
**Statement:** Four vector summands can be regrouped by interchanging the middle two.
**Proof:** Reassociate, commute the middle pair, and reassociate back.
**Formalization:** All uses of the group laws retain their carrier hypotheses. -/
theorem IsVectorSpaceOn.add_interchange (hE : IsVectorSpaceOn hK E v0 addE negE smul)
    {x y z w : V} (hx : x ∈ˢ E) (hy : y ∈ˢ E) (hz : z ∈ˢ E) (hw : w ∈ˢ E) :
    addE (addE x y) (addE z w) = addE (addE x z) (addE y w) := by
  rw [hE.add_assoc hx hy (hE.add_closed hz hw), ← hE.add_assoc hy hz hw,
    hE.add_comm hy hz, hE.add_assoc hz hy hw, ← hE.add_assoc hx hz (hE.add_closed hy hw)]

/-- **Source:** Jech, Chapter 5, negatives of linear expressions in the basis argument, p.50.
**Statement:** Negating a scalar negates its scalar multiple of a vector.
**Proof:** The two multiples sum to zero by scalar distributivity; additive cancellation identifies the inverse.
**Formalization:** Derived from the field and vector-space axioms, including the zero-scalar law. -/
theorem IsVectorSpaceOn.neg_smul (hE : IsVectorSpaceOn hK E v0 addE negE smul)
    {a x : V} (ha : a ∈ˢ K) (hx : x ∈ˢ E) :
    smul (negK a) x = negE (smul a x) := by
  apply hE.add_left_cancel (hE.smul_closed ha hx)
    (hE.smul_closed (hK.neg_closed ha) hx) (hE.neg_closed (hE.smul_closed ha hx))
  rw [← hE.add_smul ha (hK.neg_closed ha) hx, hK.add_neg ha,
    hE.zero_smul hx, hE.add_neg (hE.smul_closed ha hx)]

end Jech.Chapter05
