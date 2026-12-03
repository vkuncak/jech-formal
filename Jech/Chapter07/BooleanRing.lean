import Jech.Chapter07.BooleanAdjoining

/-!
# A Boolean algebra as a ring

## Exercise 7.17

**Statement.** For elements of a Boolean algebra define

$$x\oplus y=(x-y)+(y-x).$$

Prove that the same carrier, with addition $\oplus$ and
multiplication $\cdot$, is a ring with zero $0$ and unit $1$.

The new addition is symmetric difference. An element added to
itself gives zero, so its additive inverse is itself. In particular
this ring has characteristic two. Multiplication is the old
Boolean meet, so it is commutative and every element satisfies
$x\cdot x=x$. The original Boolean join is not the ring addition;
changing the additive operation is essential to obtaining inverses.

The complementary-piece identities make the ring verification
short and concrete. With the notation from Exercise 7.19,

$$x\oplus y=[-y,y]_x.$$

Inside $x$, symmetric difference keeps the complement of $y$;
outside $x$, it keeps $y$. Applying a Boolean operation to two
such presentations acts on each coordinate. These facts give
associativity and distributivity directly from the finite Boolean
laws. No representation theorem or Axiom of Choice is needed.

<details class="proof" markdown="1">
<summary>Solution</summary>

Symmetry of the displayed definition proves commutativity.
Subtracting zero does nothing, subtracting an element from zero
gives zero, and an element minus itself is zero. Hence
$x\oplus0=x$ and $x\oplus x=0$.

Complementing the first input complements the symmetric
difference. Indeed, exchanging the inside and outside pieces
of $[-y,y]_x$ gives its complement. Therefore

$$ (x\oplus y)\oplus z
   =[(-y)\oplus z,\ y\oplus z]_x
   =[-(y\oplus z),\ y\oplus z]_x
   =x\oplus(y\oplus z).$$

For distributivity, write $x\cdot y=[y,0]_x$ and
$x\cdot z=[z,0]_x$. Their symmetric difference is
$[y\oplus z,0\oplus0]_x=x\cdot(y\oplus z)$.
Commutativity of meet gives the other distributive law.
The remaining multiplicative laws are the already proved meet
laws. Finally, Replacement gives actual internal addition,
multiplication, and additive-inverse graphs on the same carrier.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}

/-- **Source:** Jech, Chapter 7, ring conclusion of Exercise 7.17, p.87.
**Definition:** A nontrivial commutative ring on an internal carrier, with closed addition, multiplication and additive inverse and all group, unit and distributive laws.
**Rationale:** States the complete algebraic conclusion rather than selected symmetric-difference identities.
**Formalization:** Operations are carrier-closed assignments with their actual graphs supplied for the Boolean instance below. -/
structure IsCommutativeRingOn (R zero one : V) (add mul : V → V → V)
    (additiveNeg : V → V) : Prop where
  zero_mem : zero ∈ˢ R
  one_mem : one ∈ˢ R
  zero_ne_one : zero ≠ one
  add_closed : ∀ {x y}, x ∈ˢ R → y ∈ˢ R → add x y ∈ˢ R
  mul_closed : ∀ {x y}, x ∈ˢ R → y ∈ˢ R → mul x y ∈ˢ R
  neg_closed : ∀ {x}, x ∈ˢ R → additiveNeg x ∈ˢ R
  add_comm : ∀ {x y}, x ∈ˢ R → y ∈ˢ R → add x y = add y x
  add_assoc : ∀ {x y z}, x ∈ˢ R → y ∈ˢ R → z ∈ˢ R → add (add x y) z = add x (add y z)
  add_zero : ∀ {x}, x ∈ˢ R → add x zero = x
  zero_add : ∀ {x}, x ∈ˢ R → add zero x = x
  add_neg : ∀ {x}, x ∈ˢ R → add x (additiveNeg x) = zero
  mul_comm : ∀ {x y}, x ∈ˢ R → y ∈ˢ R → mul x y = mul y x
  mul_assoc : ∀ {x y z}, x ∈ˢ R → y ∈ˢ R → z ∈ˢ R → mul (mul x y) z = mul x (mul y z)
  mul_one : ∀ {x}, x ∈ˢ R → mul x one = x
  one_mul : ∀ {x}, x ∈ˢ R → mul one x = x
  mul_zero : ∀ {x}, x ∈ˢ R → mul x zero = zero
  zero_mul : ∀ {x}, x ∈ˢ R → mul zero x = zero
  mul_add : ∀ {x y z}, x ∈ˢ R → y ∈ˢ R → z ∈ˢ R → mul x (add y z) = add (mul x y) (mul x z)
  add_mul : ∀ {x y z}, x ∈ˢ R → y ∈ˢ R → z ∈ˢ R → mul (add x y) z = add (mul x z) (mul y z)

/-- **Source:** Jech, Chapter 7, additive zero in Exercise 7.17, p.87.
**Statement:** Symmetric difference with zero leaves an element unchanged.
**Proof:** Evaluate both directed differences and the zero join.
**Formalization:** Uses the exact operation from equation (7.16). -/
theorem IsBooleanAlgebraOn.symmetricDifference_zero
    (hB : IsBooleanAlgebraOn B zero one join meet neg) {x : V} (hx : x ∈ˢ B) :
    booleanSymmetricDifference join meet neg x zero = x := by
  rw [booleanSymmetricDifference, hB.difference_zero hx, hB.zero_difference hx, hB.join_zero hx]

/-- **Source:** Jech, Chapter 7, additive inverses in Exercise 7.17, p.87.
**Statement:** Every element's symmetric difference with itself is zero.
**Proof:** Both directed differences vanish.
**Formalization:** Supplies the additive inverse as the identity assignment. -/
theorem IsBooleanAlgebraOn.symmetricDifference_self
    (hB : IsBooleanAlgebraOn B zero one join meet neg) {x : V} (hx : x ∈ˢ B) :
    booleanSymmetricDifference join meet neg x x = zero := by
  rw [booleanSymmetricDifference, hB.difference_self hx, hB.join_zero hB.zero_mem]

/-- **Source:** Jech, Chapter 7, complementary-piece calculation for Exercise 7.17, p.87.
**Statement:** Symmetric difference is the two-piece expression with complement inside the first input and the second input outside it.
**Proof:** Commute the second meet in the defining expression.
**Formalization:** An equality in the original Boolean algebra, without a set representation. -/
theorem IsBooleanAlgebraOn.symmetricDifference_as_blend
    (hB : IsBooleanAlgebraOn B zero one join meet neg) {x y : V}
    (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    booleanSymmetricDifference join meet neg x y = booleanBlend join meet neg x (neg y) y := by
  unfold booleanSymmetricDifference booleanDifference booleanBlend
  rw [hB.meet_comm hy (hB.neg_closed hx)]

/-- **Source:** Jech, Chapter 7, complementation and symmetric difference in Exercise 7.17, p.87.
**Statement:** Complementing the first input complements its symmetric difference with the second input.
**Proof:** Exchange the complementary pieces and use the complement formula for two-piece expressions.
**Formalization:** Proves the exact identity needed for additive associativity. -/
theorem IsBooleanAlgebraOn.symmetricDifference_neg_left
    (hB : IsBooleanAlgebraOn B zero one join meet neg) {x y : V}
    (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    booleanSymmetricDifference join meet neg (neg x) y =
      neg (booleanSymmetricDifference join meet neg x y) := by
  rw [hB.symmetricDifference_as_blend (hB.neg_closed hx) hy,
    hB.symmetricDifference_as_blend hx hy,
    hB.blend_neg hx (hB.neg_closed hy) hy, hB.neg_neg hy]
  unfold booleanBlend
  rw [hB.neg_neg hx]
  exact hB.join_comm (hB.meet_closed (hB.neg_closed hx) (hB.neg_closed hy)) (hB.meet_closed hx hy)

/-- **Source:** Jech, Chapter 7, coordinate calculation for Exercise 7.17, p.87.
**Statement:** Symmetric difference of two expressions split at the same element is the split expression of their coordinatewise symmetric differences.
**Proof:** Apply the already proved complement, meet, and join formulas for two-piece expressions.
**Formalization:** Derives this compatibility from the definition, without assuming ring laws. -/
theorem IsBooleanAlgebraOn.blend_symmetricDifference
    (hB : IsBooleanAlgebraOn B zero one join meet neg) {u a b c d : V}
    (hu : u ∈ˢ B) (ha : a ∈ˢ B) (hb : b ∈ˢ B) (hc : c ∈ˢ B) (hd : d ∈ˢ B) :
    booleanSymmetricDifference join meet neg (booleanBlend join meet neg u a b)
        (booleanBlend join meet neg u c d) =
      booleanBlend join meet neg u (booleanSymmetricDifference join meet neg a c)
        (booleanSymmetricDifference join meet neg b d) := by
  unfold booleanSymmetricDifference booleanDifference
  rw [hB.blend_neg hu hc hd, hB.blend_neg hu ha hb,
    hB.blend_meet hu ha hb (hB.neg_closed hc) (hB.neg_closed hd),
    hB.blend_meet hu hc hd (hB.neg_closed ha) (hB.neg_closed hb),
    hB.blend_join hu (hB.meet_closed ha (hB.neg_closed hc)) (hB.meet_closed hb (hB.neg_closed hd))
      (hB.meet_closed hc (hB.neg_closed ha)) (hB.meet_closed hd (hB.neg_closed hb))]

/-- **Source:** Jech, Chapter 7, associativity calculation in Exercise 7.17, p.87.
**Statement:** Taking symmetric difference with one element acts separately on both complementary coordinates.
**Proof:** Present that element with equal coordinates and use the two-expression formula.
**Formalization:** Keeps all operands in the original carrier. -/
theorem IsBooleanAlgebraOn.symmetricDifference_blend_left
    (hB : IsBooleanAlgebraOn B zero one join meet neg) {u a b z : V}
    (hu : u ∈ˢ B) (ha : a ∈ˢ B) (hb : b ∈ˢ B) (hz : z ∈ˢ B) :
    booleanSymmetricDifference join meet neg (booleanBlend join meet neg u a b) z =
      booleanBlend join meet neg u (booleanSymmetricDifference join meet neg a z)
        (booleanSymmetricDifference join meet neg b z) := by
  have hh := hB.blend_symmetricDifference hu ha hb hz hz
  simpa only [hB.blend_self hu hz] using hh

/-- **Source:** Jech, Chapter 7, additive associativity in Exercise 7.17, p.87.
**Statement:** Symmetric difference is associative.
**Proof:** Split at the first input; the two resulting coordinates are the complement of the remaining symmetric difference and that difference itself.
**Formalization:** A direct consequence of finite Boolean identities, with no representation theorem or internal Choice. -/
theorem IsBooleanAlgebraOn.symmetricDifference_assoc
    (hB : IsBooleanAlgebraOn B zero one join meet neg) {x y z : V}
    (hx : x ∈ˢ B) (hy : y ∈ˢ B) (hz : z ∈ˢ B) :
    booleanSymmetricDifference join meet neg (booleanSymmetricDifference join meet neg x y) z =
      booleanSymmetricDifference join meet neg x (booleanSymmetricDifference join meet neg y z) := by
  rw [hB.symmetricDifference_as_blend hx hy,
    hB.symmetricDifference_blend_left hx (hB.neg_closed hy) hy hz,
    hB.symmetricDifference_neg_left hy hz]
  exact (hB.symmetricDifference_as_blend hx (hB.symmetricDifference_closed hy hz)).symm

/-- **Source:** Jech, Chapter 7, two-piece form of multiplication in Exercise 7.17, p.87.
**Statement:** A two-piece expression whose outside coefficient is zero is the inside meet.
**Proof:** The complementary zero term vanishes.
**Formalization:** Gives the restriction formula used in distributivity. -/
theorem IsBooleanAlgebraOn.blend_zero_right
    (hB : IsBooleanAlgebraOn B zero one join meet neg) {u a : V}
    (hu : u ∈ˢ B) (ha : a ∈ˢ B) :
    booleanBlend join meet neg u a zero = meet u a := by
  rw [booleanBlend, hB.meet_zero (hB.neg_closed hu), hB.join_zero (hB.meet_closed hu ha)]

/-- **Source:** Jech, Chapter 7, distributivity of ring multiplication in Exercise 7.17, p.87.
**Statement:** Meet distributes over symmetric difference.
**Proof:** Present both restricted factors with outside coefficient zero, apply coordinatewise symmetric difference, and cancel zero symmetric difference.
**Formalization:** Establishes the actual ring distributive identity rather than reusing Boolean join distributivity as if it were the same operation. -/
theorem IsBooleanAlgebraOn.meet_symmetricDifference
    (hB : IsBooleanAlgebraOn B zero one join meet neg) {x y z : V}
    (hx : x ∈ˢ B) (hy : y ∈ˢ B) (hz : z ∈ˢ B) :
    meet x (booleanSymmetricDifference join meet neg y z) =
      booleanSymmetricDifference join meet neg (meet x y) (meet x z) := by
  have hh := hB.blend_symmetricDifference hx hy hB.zero_mem hz hB.zero_mem
  rw [hB.blend_zero_right hx hy, hB.blend_zero_right hx hz,
    hB.symmetricDifference_self hB.zero_mem,
    hB.blend_zero_right hx (hB.symmetricDifference_closed hy hz)] at hh
  exact hh.symm

/-- **Source:** Jech, Chapter 7, Exercise 7.17, p.87.
**Statement:** Symmetric difference and meet make every Boolean algebra a nontrivial commutative ring with the same zero and unit and with each element its own additive inverse.
**Proof:** Assemble the proved additive identities and distributivity with the original meet laws.
**Formalization:** Verifies every field of the complete ring predicate on the actual Boolean carrier. -/
theorem exercise_7_17 (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    IsCommutativeRingOn B zero one (booleanSymmetricDifference join meet neg) meet id := by
  refine {
    zero_mem := hB.zero_mem
    one_mem := hB.one_mem
    zero_ne_one := hB.zero_ne_one
    add_closed := hB.symmetricDifference_closed
    mul_closed := hB.meet_closed
    neg_closed := fun hx => hx
    add_comm := hB.symmetricDifference_comm
    add_assoc := hB.symmetricDifference_assoc
    add_zero := hB.symmetricDifference_zero
    zero_add := ?_
    add_neg := hB.symmetricDifference_self
    mul_comm := hB.meet_comm
    mul_assoc := hB.meet_assoc
    mul_one := hB.meet_one
    one_mul := hB.one_meet
    mul_zero := hB.meet_zero
    zero_mul := hB.zero_meet
    mul_add := hB.meet_symmetricDifference
    add_mul := ?_ }
  · intro x hx
    rw [hB.symmetricDifference_comm hB.zero_mem hx, hB.symmetricDifference_zero hx]
  · intro x y z hx hy hz
    rw [hB.meet_comm (hB.symmetricDifference_closed hx hy) hz,
      hB.meet_symmetricDifference hz hx hy, hB.meet_comm hz hx, hB.meet_comm hz hy]

/-- **Source:** Jech, Chapter 7, internal operation realization for Exercise 7.17, p.87.
**Statement:** The Boolean ring's addition, multiplication, and additive inverse have actual function graphs on the carrier and its square.
**Proof:** Apply Replacement to the proved closure properties.
**Formalization:** The additive inverse is the actual identity graph; no ambient replacement carrier is introduced. -/
theorem booleanRing_operationGraphs (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    IsFunctionFrom (booleanBinaryGraph B (booleanSymmetricDifference join meet neg)) (prod B B) B ∧
      IsFunctionFrom (booleanBinaryGraph B meet) (prod B B) B ∧
      IsFunctionFrom (Jech.Chapter01.graph B id) B B :=
  ⟨booleanBinaryGraph_function hB.symmetricDifference_closed,
    booleanBinaryGraph_function hB.meet_closed, graph_isFunctionFrom (fun _ hx => hx)⟩

end Jech.Chapter07
