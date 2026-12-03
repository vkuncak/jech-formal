import Jech.Chapter07.BooleanOrder

/-!
# Controlling Boolean differences

## Small changes in inputs give small changes in outputs

To identify elements modulo an ideal, we need to know how their
differences behave. The basic decomposition is

$$x=(x\cdot y)+(x-y).$$

It separates the part inside $y$ from the part outside $y$. This
gives the triangle bound

$$x-z\le (x-y)+(y-z).$$

Indeed, first split $x$ by $y$. The part of $x\cdot y$ outside $z$
is below $y-z$, while any remaining part of $x-y$ is still below
$x-y$. Thus if an ideal regards both displayed differences as
small, it also regards $x-z$ as small.

Join and meet satisfy corresponding bounds:

$$ (x+u)-(y+v)\le (x-y)+(u-v),$$

$$ (x\cdot u)-(y\cdot v)\le (x-y)+(u-v).$$

Complementation simply reverses the directed difference:
$(-x)-(-y)=y-x$. These facts prove that equality modulo an ideal
respects all three Boolean operations. They also explain why the
symmetric difference

$$x\mathbin{\triangle}y=(x-y)+(y-x)$$

is the right expression for equation (7.16): it records both
directions of the possible discrepancy.

<details class="proof" markdown="1">
<summary>Difference estimates</summary>

Distribute the meet of $x$ with $y+(-y)$ to obtain the decomposition.
Differences increase with their first argument and decrease with
their second, because meet is monotone and complement reverses
order. Distributing a difference of a join gives the join of the
two differences. Distributing a difference from a meet gives the
join of the two differences, by De Morgan's law.

For the join estimate, replace the subtracted join successively by
each of its smaller operands. For the meet estimate, replace the
first argument successively by each of its larger operands. Join
monotonicity combines the resulting bounds.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}

/-- **Source:** Jech, Chapter 7, symmetric difference in (7.16), p.80.
**Definition:** The symmetric difference is the join of the two
directed differences.
**Rationale:** It records exactly where two Boolean elements disagree.
**Formalization:** Uses the original carrier's join, meet and complement. -/
def booleanSymmetricDifference (join meet : V → V → V) (neg : V → V) (x y : V) : V :=
  join (booleanDifference meet neg x y) (booleanDifference meet neg y x)

/-- **Source:** Jech, Chapter 7, symmetric difference for (7.16), p.80.
**Statement:** Symmetric difference lies in the carrier.
**Proof:** Apply difference closure and join closure.
**Formalization:** Validates the ideal-membership expression. -/
theorem IsBooleanAlgebraOn.symmetricDifference_closed
    (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    booleanSymmetricDifference join meet neg x y ∈ˢ B :=
  hB.join_closed (hB.difference_closed hx hy) (hB.difference_closed hy hx)

/-- **Source:** Jech, Chapter 7, symmetry in (7.16), p.80.
**Statement:** Symmetric difference is unchanged when its inputs are exchanged.
**Proof:** Commute the join of the directed differences.
**Formalization:** The equality is derived from the Boolean axioms. -/
theorem IsBooleanAlgebraOn.symmetricDifference_comm
    (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    booleanSymmetricDifference join meet neg x y = booleanSymmetricDifference join meet neg y x :=
  hB.join_comm (hB.difference_closed hx hy) (hB.difference_closed hy hx)

/-- **Source:** Jech, Chapter 7, reflexivity behind (7.16), p.80.
**Statement:** An element's difference from itself is zero.
**Proof:** This is the complement meet law.
**Formalization:** Supplies the diagonal case for the quotient relation. -/
theorem IsBooleanAlgebraOn.difference_self
    (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x : V} (hx : x ∈ˢ B) : booleanDifference meet neg x x = zero := hB.meet_neg hx

/-- **Source:** Jech, Chapter 7, difference and the zero class, p.80.
**Statement:** Subtracting zero leaves an element unchanged.
**Proof:** The complement of zero is one, the meet identity.
**Formalization:** Uses the original distinguished zero. -/
theorem IsBooleanAlgebraOn.difference_zero
    (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x : V} (hx : x ∈ˢ B) : booleanDifference meet neg x zero = x := by
  rw [booleanDifference, hB.neg_zero, hB.meet_one hx]

/-- **Source:** Jech, Chapter 7, difference and the zero class, p.80.
**Statement:** Subtracting an element from zero gives zero.
**Proof:** Zero absorbs meet.
**Formalization:** The complement is known to belong to the carrier. -/
theorem IsBooleanAlgebraOn.zero_difference
    (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x : V} (hx : x ∈ˢ B) : booleanDifference meet neg zero x = zero :=
  hB.zero_meet (hB.neg_closed hx)

/-- **Source:** Jech, Chapter 7, difference bound used in (7.16), p.80.
**Statement:** A difference lies below its first argument.
**Proof:** It is a meet with that argument.
**Formalization:** Uses the established order characterization. -/
theorem IsBooleanAlgebraOn.difference_le
    (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    BooleanLE zero meet neg (booleanDifference meet neg x y) x :=
  hB.meet_le_left hx (hB.neg_closed hy)

/-- **Source:** Jech, Chapter 7, monotonicity of directed differences,
p.80. **Statement:** Increasing the first argument increases its difference.
**Proof:** Apply meet monotonicity with the same complemented second argument.
**Formalization:** All three source elements belong to the carrier. -/
theorem IsBooleanAlgebraOn.difference_mono_left
    (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y z : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) (hz : z ∈ˢ B)
    (hxy : BooleanLE zero meet neg x y) :
    BooleanLE zero meet neg (booleanDifference meet neg x z) (booleanDifference meet neg y z) :=
  hB.meet_mono hx (hB.neg_closed hz) hy (hB.neg_closed hz) hxy (hB.le_refl (hB.neg_closed hz))

/-- **Source:** Jech, Chapter 7, antitonicity of directed differences,
p.80. **Statement:** Increasing the subtracted element decreases the difference.
**Proof:** Complement reverses order and meet preserves it.
**Formalization:** This is the exact reversed comparison needed below. -/
theorem IsBooleanAlgebraOn.difference_antitone_right
    (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y z : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) (hz : z ∈ˢ B)
    (hyz : BooleanLE zero meet neg y z) :
    BooleanLE zero meet neg (booleanDifference meet neg x z) (booleanDifference meet neg x y) :=
  hB.meet_mono hx (hB.neg_closed hz) hx (hB.neg_closed hy)
    (hB.le_refl hx) (hB.neg_antitone hy hz hyz)

/-- **Source:** Jech, Chapter 7, Boolean decomposition used in quotient
verification, p.80. **Statement:** The join of the part of x inside y
and the part outside y equals x.
**Proof:** Distribute the meet with y joined to its complement.
**Formalization:** This is an identity in every algebra, before representation. -/
theorem IsBooleanAlgebraOn.split_by
    (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    join (meet x y) (booleanDifference meet neg x y) = x := by
  rw [booleanDifference, ← hB.meet_join_distrib hx hy (hB.neg_closed hy),
    hB.join_neg hy, hB.meet_one hx]

/-- **Source:** Jech, Chapter 7, difference of joins in (7.16), p.80.
**Statement:** Subtracting from a join distributes over its two operands.
**Proof:** Commute the outer meet, distribute, and commute each result back.
**Formalization:** The difference operation is the specified meet with complement. -/
theorem IsBooleanAlgebraOn.difference_join_left
    (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y z : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) (hz : z ∈ˢ B) :
    booleanDifference meet neg (join x y) z =
      join (booleanDifference meet neg x z) (booleanDifference meet neg y z) := by
  unfold booleanDifference
  rw [hB.meet_comm (hB.join_closed hx hy) (hB.neg_closed hz),
    hB.meet_join_distrib (hB.neg_closed hz) hx hy,
    hB.meet_comm (hB.neg_closed hz) hx, hB.meet_comm (hB.neg_closed hz) hy]

/-- **Source:** Jech, Chapter 7, difference from a meet in (7.16), p.80.
**Statement:** Subtracting a meet gives the join of the two differences.
**Proof:** Apply De Morgan and distributivity.
**Formalization:** Gives an exact equality before later order estimates. -/
theorem IsBooleanAlgebraOn.difference_meet_right
    (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y z : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) (hz : z ∈ˢ B) :
    booleanDifference meet neg x (meet y z) =
      join (booleanDifference meet neg x y) (booleanDifference meet neg x z) := by
  unfold booleanDifference
  rw [hB.neg_meet hy hz, hB.meet_join_distrib hx (hB.neg_closed hy) (hB.neg_closed hz)]

/-- **Source:** Jech, Chapter 7, transitivity estimate for (7.16), p.80.
**Statement:** The difference x minus z is below the join of x minus y
and y minus z. **Proof:** Split x by y, distribute the difference,
and bound its two parts by the stated discrepancies.
**Formalization:** This proves the required ideal-closure estimate
without assuming that the quotient relation is transitive. -/
theorem IsBooleanAlgebraOn.difference_triangle
    (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y z : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) (hz : z ∈ˢ B) :
    BooleanLE zero meet neg (booleanDifference meet neg x z)
      (join (booleanDifference meet neg x y) (booleanDifference meet neg y z)) := by
  have hxy := hB.difference_closed hx hy
  have hyz := hB.difference_closed hy hz
  have hmeet := hB.meet_closed hx hy
  have he : booleanDifference meet neg x z =
      join (booleanDifference meet neg (meet x y) z)
        (booleanDifference meet neg (booleanDifference meet neg x y) z) := by
    rw [← hB.difference_join_left hmeet hxy hz, hB.split_by hx hy]
  rw [he]
  apply hB.join_le (hB.difference_closed hmeet hz) (hB.difference_closed hxy hz)
    (hB.join_closed hxy hyz)
  · exact hB.le_trans (hB.difference_closed hmeet hz) hyz (hB.join_closed hxy hyz)
      (hB.difference_mono_left hmeet hy hz (hB.meet_le_right hx hy))
      (hB.le_join_right hxy hyz)
  · exact hB.le_trans (hB.difference_closed hxy hz) hxy (hB.join_closed hxy hyz)
      (hB.difference_le hxy hz) (hB.le_join_left hxy hyz)

/-- **Source:** Jech, Chapter 7, join compatibility of (7.16), p.80.
**Statement:** The difference of two joins is bounded by the join of
the corresponding directed differences.
**Proof:** Distribute in the first argument and decrease each
subtracted join to the relevant operand.
**Formalization:** This bound supplies both directions of congruence. -/
theorem IsBooleanAlgebraOn.difference_join_bound
    (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y u v : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) (hu : u ∈ˢ B) (hv : v ∈ˢ B) :
    BooleanLE zero meet neg (booleanDifference meet neg (join x u) (join y v))
      (join (booleanDifference meet neg x y) (booleanDifference meet neg u v)) := by
  rw [hB.difference_join_left hx hu (hB.join_closed hy hv)]
  apply hB.join_mono (hB.difference_closed hx (hB.join_closed hy hv))
    (hB.difference_closed hu (hB.join_closed hy hv))
    (hB.difference_closed hx hy) (hB.difference_closed hu hv)
  · exact hB.difference_antitone_right hx hy (hB.join_closed hy hv) (hB.le_join_left hy hv)
  · exact hB.difference_antitone_right hu hv (hB.join_closed hy hv) (hB.le_join_right hy hv)

/-- **Source:** Jech, Chapter 7, meet compatibility of (7.16), p.80.
**Statement:** The difference of two meets is bounded by the join of
the corresponding directed differences.
**Proof:** Distribute in the subtracted meet and enlarge each first
argument to the relevant operand.
**Formalization:** Gives the explicit ideal-closure bound for meet congruence. -/
theorem IsBooleanAlgebraOn.difference_meet_bound
    (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y u v : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) (hu : u ∈ˢ B) (hv : v ∈ˢ B) :
    BooleanLE zero meet neg (booleanDifference meet neg (meet x u) (meet y v))
      (join (booleanDifference meet neg x y) (booleanDifference meet neg u v)) := by
  rw [hB.difference_meet_right (hB.meet_closed hx hu) hy hv]
  apply hB.join_mono (hB.difference_closed (hB.meet_closed hx hu) hy)
    (hB.difference_closed (hB.meet_closed hx hu) hv)
    (hB.difference_closed hx hy) (hB.difference_closed hu hv)
  · exact hB.difference_mono_left (hB.meet_closed hx hu) hx hy (hB.meet_le_left hx hu)
  · exact hB.difference_mono_left (hB.meet_closed hx hu) hu hv (hB.meet_le_right hx hu)

/-- **Source:** Jech, Chapter 7, complement compatibility of (7.16), p.80.
**Statement:** The directed difference of complements is the reversed
original difference. **Proof:** Complement twice and commute the meet.
**Formalization:** This is an exact algebra identity, not only an ideal relation. -/
theorem IsBooleanAlgebraOn.difference_neg_neg
    (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    booleanDifference meet neg (neg x) (neg y) = booleanDifference meet neg y x := by
  unfold booleanDifference
  rw [hB.neg_neg hy, hB.meet_comm (hB.neg_closed hx) hy]

end Jech.Chapter07
