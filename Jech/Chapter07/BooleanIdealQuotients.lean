import Jech.Chapter07.BooleanQuotientOperations
import Jech.Chapter07.BooleanDifferences

/-!
# The quotient by a Boolean ideal

## Equality modulo small discrepancies

Let $I$ be a proper ideal on a Boolean algebra $B$. Equation (7.16)
defines $x\sim y$ when $x\mathbin{\triangle}y\in I$. Since an
ideal contains a join exactly when it contains both operands, this
means precisely that both $x-y$ and $y-x$ belong to $I$.

This is an equivalence relation. The only substantial check is
transitivity: the difference triangle bound puts $x-z$ below the
join of $x-y$ and $y-z$. Both belong to $I$, so downward closure
puts $x-z$ in $I$. Apply the same argument in the reverse direction.

The difference estimates also verify operation compatibility. A
join or meet of equivalent inputs has each directed difference
below the join of the corresponding input differences. Complement
reverses the two directed differences. Thus the actual relation is
a Boolean congruence. Properness of $I$ ensures that zero and one
are not identified.

Consequently the preceding class construction gives the actual
Boolean algebra $B/I$, with the operations of (7.17), and the
surjective homomorphism $x\mapsto[x]$ in (7.18). Its zero class
consists exactly of the original ideal. Moreover,

$$[x]\le[y]\quad\Longleftrightarrow\quad x-y\in I.$$

This order criterion will specialize to inclusion modulo an ideal
of subsets in Chapter 8.

<details class="proof" markdown="1">
<summary>Congruence, zero classes, and quotient comparison</summary>

Reflexivity uses $x-x=0\in I$, and symmetry exchanges the two
differences. Transitivity and operation compatibility follow from
the proved bounds and ideal closure. If zero and one were related,
the difference $1-0=1$ would belong to the ideal, contradicting
properness.

Class equality is exactly relatedness by the earlier equivalence-class
theorem. Comparing with zero reduces the two directed differences
to $x$ and zero, so $[x]=[0]$ precisely when $x\in I$. In the
quotient, the difference of $[x]$ and $[y]$ is the class of $x-y$,
by the proved class operation equations. It is the quotient zero
exactly when $x-y\in I$, proving the order criterion.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one I : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, equation (7.16), p.80.
**Definition:** The ideal relation consists of carrier pairs whose
symmetric difference belongs to the ideal.
**Rationale:** It identifies elements differing only by ideal-small parts.
**Formalization:** Bounded relationGraph forms an actual set of ordered pairs. -/
noncomputable def booleanIdealRelation (B I : V) (join meet : V → V → V) (neg : V → V) : V :=
  relationGraph (fun x y => booleanSymmetricDifference join meet neg x y ∈ˢ I) B

/-- **Source:** Jech, Chapter 7, membership in (7.16), p.80.
**Statement:** For carrier members, relatedness is exactly ideal
membership of the symmetric difference.
**Proof:** Unpack the bounded relation graph.
**Formalization:** The internal pair-membership formulation is explicit. -/
theorem booleanIdealRelation_iff {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    kpair x y ∈ˢ booleanIdealRelation B I join meet neg ↔
      booleanSymmetricDifference join meet neg x y ∈ˢ I := by
  change RelationHolds (relationGraph _ B) x y ↔ _
  rw [relationHolds_graph, and_iff_right hx, and_iff_right hy]

/-- **Source:** Jech, Chapter 7, directed differences in (7.16), p.80.
**Statement:** Relatedness modulo an ideal is equivalent to both
directed differences belonging to the ideal.
**Proof:** An ideal contains a join exactly when it contains both operands.
**Formalization:** Provides the explicit criterion used to verify every relation law. -/
theorem IsBooleanIdeal.related_iff (hI : IsBooleanIdeal hB I)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    kpair x y ∈ˢ booleanIdealRelation B I join meet neg ↔
      booleanDifference meet neg x y ∈ˢ I ∧ booleanDifference meet neg y x ∈ˢ I := by
  rw [booleanIdealRelation_iff hx hy]
  exact hI.join_mem_iff (hB.difference_closed hx hy) (hB.difference_closed hy hx)

/-- **Source:** Jech, Chapter 7, equivalence and compatibility of
(7.16) before (7.17), p.80. **Statement:** The relation constructed
from any proper Boolean ideal is a proper Boolean congruence.
**Proof:** Use zero differences, symmetry, the triangle bound, the
join/meet difference bounds, and reversed differences of complements.
**Formalization:** Proves the required congruence properties for the
actual ideal relation; none is imposed as an extra ideal axiom. -/
theorem IsBooleanIdeal.congruence (hI : IsBooleanIdeal hB I) :
    IsBooleanCongruence hB (booleanIdealRelation B I join meet neg) := by
  refine ⟨⟨relationGraph_isRelationOn _ B, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply (hI.related_iff hx hx).mpr
    rw [hB.difference_self hx]
    exact ⟨hI.zero_mem, hI.zero_mem⟩
  · intro x y hx hy hxy
    exact (hI.related_iff hy hx).mpr ((hI.related_iff hx hy).mp hxy).symm
  · intro x y z hx hy hz hxy hyz
    have hxy' := (hI.related_iff hx hy).mp hxy
    have hyz' := (hI.related_iff hy hz).mp hyz
    apply (hI.related_iff hx hz).mpr
    exact ⟨hI.downwards (hI.join_mem hxy'.1 hyz'.1) (hB.difference_closed hx hz)
      (hB.difference_triangle hx hy hz),
      hI.downwards (hI.join_mem hyz'.2 hxy'.2) (hB.difference_closed hz hx)
      (hB.difference_triangle hz hy hx)⟩
  · intro h01
    have h := ((hI.related_iff hB.zero_mem hB.one_mem).mp h01).2
    rw [hB.difference_zero hB.one_mem] at h
    exact hI.one_not_mem h
  · intro x x' y y' hx hx' hy hy' hxx' hyy'
    have hxx := (hI.related_iff hx hx').mp hxx'
    have hyy := (hI.related_iff hy hy').mp hyy'
    apply (hI.related_iff (hB.join_closed hx hy) (hB.join_closed hx' hy')).mpr
    exact ⟨hI.downwards (hI.join_mem hxx.1 hyy.1)
      (hB.difference_closed (hB.join_closed hx hy) (hB.join_closed hx' hy'))
      (hB.difference_join_bound hx hx' hy hy'),
      hI.downwards (hI.join_mem hxx.2 hyy.2)
      (hB.difference_closed (hB.join_closed hx' hy') (hB.join_closed hx hy))
      (hB.difference_join_bound hx' hx hy' hy)⟩
  · intro x x' y y' hx hx' hy hy' hxx' hyy'
    have hxx := (hI.related_iff hx hx').mp hxx'
    have hyy := (hI.related_iff hy hy').mp hyy'
    apply (hI.related_iff (hB.meet_closed hx hy) (hB.meet_closed hx' hy')).mpr
    exact ⟨hI.downwards (hI.join_mem hxx.1 hyy.1)
      (hB.difference_closed (hB.meet_closed hx hy) (hB.meet_closed hx' hy'))
      (hB.difference_meet_bound hx hx' hy hy'),
      hI.downwards (hI.join_mem hxx.2 hyy.2)
      (hB.difference_closed (hB.meet_closed hx' hy') (hB.meet_closed hx hy))
      (hB.difference_meet_bound hx' hx hy' hy)⟩
  · intro x y hx hy hxy
    apply (hI.related_iff (hB.neg_closed hx) (hB.neg_closed hy)).mpr
    rw [hB.difference_neg_neg hx hy, hB.difference_neg_neg hy hx]
    exact ((hI.related_iff hx hy).mp hxy).symm

/-- **Source:** Jech, Chapter 7, actual quotient carrier B/I, p.80.
**Definition:** Take the set of equivalence classes of the
ideal-generated relation on B.
**Rationale:** This is the carrier of the source quotient algebra.
**Formalization:** Uses the actual Chapter 1 quotient-set construction. -/
noncomputable def booleanIdealQuotient (B I : V) (join meet : V → V → V) (neg : V → V) : V :=
  quotient (booleanIdealRelation B I join meet neg) B

/-- **Source:** Jech, Chapter 7, quotient classes in (7.17), p.80.
**Definition:** The ideal class of x consists of carrier members
equivalent to it modulo the ideal relation.
**Rationale:** Makes the source notation [x] an actual set.
**Formalization:** Uses the established equivalence-class Separation. -/
noncomputable def booleanIdealClass (B I : V) (join meet : V → V → V) (neg : V → V) (x : V) : V :=
  equivClass (booleanIdealRelation B I join meet neg) B x

/-- **Source:** Jech, Chapter 7, quotient join (7.17), p.80.
**Definition:** The join is the established binary lift of the
original join to the ideal classes.
**Rationale:** It is independent of representatives by the proved congruence.
**Formalization:** Its definition is a union of an internal Replacement image. -/
noncomputable def booleanIdealJoin (B I : V) (join meet : V → V → V) (neg : V → V) : V → V → V :=
  booleanQuotientBinary (booleanIdealRelation B I join meet neg) B join

/-- **Source:** Jech, Chapter 7, quotient meet (7.17), p.80.
**Definition:** Lift the original meet to the actual ideal classes.
**Rationale:** Congruence proves representative independence.
**Formalization:** Uses the same bounded binary construction as join. -/
noncomputable def booleanIdealMeet (B I : V) (join meet : V → V → V) (neg : V → V) : V → V → V :=
  booleanQuotientBinary (booleanIdealRelation B I join meet neg) B meet

/-- **Source:** Jech, Chapter 7, quotient complement (7.17), p.80.
**Definition:** Lift complement to the actual ideal classes.
**Rationale:** Equivalent inputs have equivalent complements.
**Formalization:** No representative-selection function enters this operation. -/
noncomputable def booleanIdealNeg (B I : V) (join meet : V → V → V) (neg : V → V) : V → V :=
  booleanQuotientUnary (booleanIdealRelation B I join meet neg) B neg

/-- **Source:** Jech, Chapter 7, quotient algebra (7.17), p.80.
**Statement:** The defined ideal quotient, constants and operations
form a nontrivial Boolean algebra.
**Proof:** Instantiate the proved congruence quotient with the
verified ideal relation.
**Formalization:** The actual class carrier and all operation laws are constructed. -/
theorem IsBooleanIdeal.quotientAlgebra (hI : IsBooleanIdeal hB I) :
    IsBooleanAlgebraOn (booleanIdealQuotient B I join meet neg)
      (booleanIdealClass B I join meet neg zero) (booleanIdealClass B I join meet neg one)
      (booleanIdealJoin B I join meet neg) (booleanIdealMeet B I join meet neg)
      (booleanIdealNeg B I join meet neg) := hI.congruence.quotientAlgebra

/-- **Source:** Jech, Chapter 7, quotient class equality in (7.16), p.80.
**Statement:** Two carrier members have the same ideal class exactly
when their symmetric difference belongs to the ideal.
**Proof:** Apply the equivalence-class equality theorem to the proved relation.
**Formalization:** This identifies equality in the actual quotient carrier. -/
theorem IsBooleanIdeal.class_eq_iff (hI : IsBooleanIdeal hB I)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    booleanIdealClass B I join meet neg x = booleanIdealClass B I join meet neg y ↔
      booleanSymmetricDifference join meet neg x y ∈ˢ I := by
  change equivClass _ B x = equivClass _ B y ↔ _
  rw [equivClass_eq_iff hI.congruence.equivalence hx hy, booleanIdealRelation_iff hx hy]

/-- **Source:** Jech, Chapter 7, the zero fiber of (7.18), p.80.
**Statement:** A carrier element has the quotient zero class exactly
when it belongs to the original ideal.
**Proof:** Its two directed differences from zero are itself and zero.
**Formalization:** Identifies the kernel of the actual canonical projection. -/
theorem IsBooleanIdeal.class_zero_iff (hI : IsBooleanIdeal hB I)
    {x : V} (hx : x ∈ˢ B) :
    booleanIdealClass B I join meet neg x = booleanIdealClass B I join meet neg zero ↔ x ∈ˢ I := by
  change equivClass _ B x = equivClass _ B zero ↔ _
  rw [equivClass_eq_iff hI.congruence.equivalence hx hB.zero_mem,
    hI.related_iff hx hB.zero_mem, hB.difference_zero hx, hB.zero_difference hx,
    and_iff_left hI.zero_mem]

/-- **Source:** Jech, Chapter 7, quotient order from (7.10) and
(7.17), p.80. **Statement:** The class of x is below the class of y
exactly when x minus y belongs to the ideal.
**Proof:** The quotient difference is the class of the original
difference, whose equality with the zero class is already characterized.
**Formalization:** Gives the actual quotient-order criterion needed
for inclusion modulo ideals in later chapters. -/
theorem IsBooleanIdeal.quotient_le_iff (hI : IsBooleanIdeal hB I)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    BooleanLE (booleanIdealClass B I join meet neg zero)
      (booleanIdealMeet B I join meet neg) (booleanIdealNeg B I join meet neg)
      (booleanIdealClass B I join meet neg x) (booleanIdealClass B I join meet neg y) ↔
      booleanDifference meet neg x y ∈ˢ I := by
  change booleanQuotientBinary _ B meet (equivClass _ B x)
    (booleanQuotientUnary _ B neg (equivClass _ B y)) = equivClass _ B zero ↔ _
  rw [hI.congruence.neg_class hy, hI.congruence.meet_class hx (hB.neg_closed hy)]
  exact hI.class_zero_iff (hB.difference_closed hx hy)

/-- **Source:** Jech, Chapter 7, canonical quotient map (7.18), p.80.
**Definition:** The projection graph sends each original element
to its ideal class. **Rationale:** It realizes the quotient as a
homomorphic image. **Formalization:** This is an actual internal function graph. -/
noncomputable def booleanIdealProjection (B I : V) (join meet : V → V → V) (neg : V → V) : V :=
  booleanQuotientMap (booleanIdealRelation B I join meet neg) B

/-- **Source:** Jech, Chapter 7, evaluation of (7.18), p.80.
**Statement:** The canonical ideal projection evaluates to its
specified class. **Proof:** Evaluate the defining graph.
**Formalization:** Requires exactly the original carrier membership. -/
theorem booleanIdealProjection_value {x : V} (hx : x ∈ˢ B) :
    value (booleanIdealProjection B I join meet neg) x = booleanIdealClass B I join meet neg x :=
  booleanQuotientMap_value hx

/-- **Source:** Jech, Chapter 7, surjective homomorphism (7.18), p.80.
**Statement:** The defined ideal projection is a homomorphism onto
the constructed ideal quotient.
**Proof:** Use the established congruence projection and its exact range.
**Formalization:** Supplies both operation preservation and the actual
onto function graph. -/
theorem IsBooleanIdeal.projection_homomorphism (hI : IsBooleanIdeal hB I) :
    IsBooleanHomomorphism hB hI.quotientAlgebra (booleanIdealProjection B I join meet neg) ∧
      IsFunctionOnto (booleanIdealProjection B I join meet neg) B (booleanIdealQuotient B I join meet neg) :=
  ⟨hI.congruence.quotientMap_homomorphism, booleanQuotientMap_onto _ B⟩

/-- **Source:** Jech, Chapter 7, inverse relationship between ideals
and kernels, p.80. **Statement:** The kernel of the canonical quotient
projection is exactly the original ideal.
**Proof:** Evaluate the projection and apply the zero-class criterion.
**Formalization:** An exact equality of the actual internal subsets. -/
theorem IsBooleanIdeal.projection_kernel (hI : IsBooleanIdeal hB I) :
    booleanKernel B (booleanIdealClass B I join meet neg zero)
      (booleanIdealProjection B I join meet neg) = I := by
  apply ext
  intro x
  constructor
  · intro hx
    have h := mem_sep.mp hx
    rw [booleanIdealProjection_value h.1] at h
    exact (hI.class_zero_iff h.1).mp h.2
  · intro hx
    apply mem_sep.mpr
    refine ⟨hI.subset x hx, ?_⟩
    rw [booleanIdealProjection_value (hI.subset x hx)]
    exact (hI.class_zero_iff (hI.subset x hx)).mpr hx

end Jech.Chapter07
