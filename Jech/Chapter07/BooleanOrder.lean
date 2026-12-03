import Jech.Chapter07.BooleanAlgebras

/-!
# The order carried by a Boolean algebra

## Difference and comparison

In an algebra of subsets, $X\subseteq Y$ exactly when the part of
$X$ outside $Y$ is empty. Equation (7.10) makes the same definition
abstractly. Put $x-y=x\cdot(-y)$ and define

$$x\le y\quad\Longleftrightarrow\quad x-y=0.$$

The algebra laws give two equally useful tests:

$$x\le y\quad\Longleftrightarrow\quad x\cdot y=x
 \quad\Longleftrightarrow\quad x+y=y.$$

These are equivalent definitions on the carrier, not additional
axioms. They show that the comparison is reflexive, antisymmetric,
and transitive. Thus a Boolean algebra is a partially ordered set.
The associated strict comparison means $x\le y$ and $x\ne y$.

Zero is its least member and one its greatest. More substantially,
$x+y$ is the least upper bound of $x$ and $y$, while $x\cdot y$
is their greatest lower bound. These universal properties will
allow order isomorphisms to preserve the operations and will later
define the infinite joins and meets of complete Boolean algebras.

<details class="proof" markdown="1">
<summary>Equivalent comparisons and the partial-order laws</summary>

If $x\cdot(-y)=0$, expand $x\cdot(y+(-y))$. The left side is $x$
and the right side is $x\cdot y+0$, giving $x\cdot y=x$.
Conversely, substitute $x\cdot y=x$ into $x\cdot(-y)$ and associate;
the factor $y\cdot(-y)$ makes the result zero. Absorption then
equates the meet test with $x+y=y$.

Reflexivity is the complement equation. Opposite meet tests and
commutativity give antisymmetry. If $x\cdot y=x$ and $y\cdot z=y$,
associating $(x\cdot y)\cdot z$ proves $x\cdot z=x$, hence
transitivity. The strict comparison therefore has the strict
partial-order properties used in the preceding chapters.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, Boolean difference before (7.10),
p.78. **Definition:** Difference meets the first argument with the
complement of the second.
**Rationale:** Generalizes relative set difference.
**Formalization:** The same carrier operations define the assignment. -/
def booleanDifference (meet : V → V → V) (neg : V → V) (x y : V) : V := meet x (neg y)

/-- **Source:** Jech, Chapter 7, equation (7.10), p.78.
**Definition:** Boolean comparison holds when the difference is zero.
**Rationale:** Abstracts the empty-difference criterion for inclusion.
**Formalization:** Later laws explicitly restrict both arguments to
the algebra's actual carrier. -/
def BooleanLE (zero : V) (meet : V → V → V) (neg : V → V) (x y : V) : Prop :=
  booleanDifference meet neg x y = zero

/-- **Source:** Jech, Chapter 7, partial order and atoms, pp.78–79.
**Definition:** Strict Boolean comparison is non-strict comparison
between distinct elements.
**Rationale:** Connects the source order with the existing strict
partial-order interface. **Formalization:** Uses the defined
difference comparison, without a new order axiom. -/
def BooleanLT (zero : V) (meet : V → V → V) (neg : V → V) (x y : V) : Prop :=
  BooleanLE zero meet neg x y ∧ x ≠ y

variable {B zero one : V} {join meet : V → V → V} {neg : V → V}

/-- **Source:** Jech, Chapter 7, closure of Boolean difference, p.78.
**Statement:** The difference of two carrier elements lies in the
carrier. **Proof:** Use complement and meet closure.
**Formalization:** Validates difference as an internal algebra operation. -/
theorem IsBooleanAlgebraOn.difference_closed (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) : booleanDifference meet neg x y ∈ˢ B :=
  hB.meet_closed hx (hB.neg_closed hy)

/-- **Source:** Jech, Chapter 7, comparison criteria following (7.10),
p.78. **Statement:** x is below y exactly when their meet is x.
**Proof:** Expand x against y and its complement in one direction;
associate the meet with y and its complement in the other.
**Formalization:** Derives the order criterion from the difference definition. -/
theorem IsBooleanAlgebraOn.le_iff_meet_eq (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    BooleanLE zero meet neg x y ↔ meet x y = x := by
  constructor
  · intro h
    change meet x (neg y) = zero at h
    have he : x = meet x y := by
      calc
        x = meet x one := (hB.meet_one hx).symm
        _ = meet x (join y (neg y)) := by rw [hB.join_neg hy]
        _ = join (meet x y) (meet x (neg y)) := hB.meet_join_distrib hx hy (hB.neg_closed hy)
        _ = meet x y := by rw [h, hB.join_zero (hB.meet_closed hx hy)]
    exact he.symm
  · intro h
    change meet x (neg y) = zero
    calc
      meet x (neg y) = meet (meet x y) (neg y) := by rw [h]
      _ = meet x (meet y (neg y)) := hB.meet_assoc hx hy (hB.neg_closed hy)
      _ = zero := by rw [hB.meet_neg hy, hB.meet_zero hx]

/-- **Source:** Jech, Chapter 7, comparison criteria following (7.10),
p.78. **Statement:** x is below y exactly when their join is y.
**Proof:** The meet criterion and both absorption laws give the two
implications. **Formalization:** All three source comparison tests
are now connected to the same internal operations. -/
theorem IsBooleanAlgebraOn.le_iff_join_eq (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    BooleanLE zero meet neg x y ↔ join x y = y := by
  rw [hB.le_iff_meet_eq hx hy]
  constructor
  · intro h
    calc
      join x y = join y (meet x y) := by rw [hB.join_comm hx hy, h]
      _ = join y (meet y x) := by rw [hB.meet_comm hx hy]
      _ = y := hB.join_meet_absorb hy hx
  · intro h
    calc
      meet x y = meet x (join x y) := by rw [h]
      _ = x := hB.meet_join_absorb hx hy

/-- **Source:** Jech, Chapter 7, reflexivity of (7.10), p.78.
**Statement:** Every carrier element is below itself.
**Proof:** Its difference from itself is zero by complementation.
**Formalization:** The order law is proved, not stipulated. -/
theorem IsBooleanAlgebraOn.le_refl (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x : V} (hx : x ∈ˢ B) : BooleanLE zero meet neg x x := hB.meet_neg hx

/-- **Source:** Jech, Chapter 7, antisymmetry of (7.10), p.78.
**Statement:** Opposite Boolean comparisons force equality.
**Proof:** Use both meet criteria and commutativity.
**Formalization:** Restricts both elements to the actual algebra carrier. -/
theorem IsBooleanAlgebraOn.le_antisymm (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B)
    (hxy : BooleanLE zero meet neg x y) (hyx : BooleanLE zero meet neg y x) : x = y :=
  ((hB.le_iff_meet_eq hx hy).mp hxy).symm.trans
    ((hB.meet_comm hx hy).trans ((hB.le_iff_meet_eq hy hx).mp hyx))

/-- **Source:** Jech, Chapter 7, transitivity of (7.10), p.78.
**Statement:** Two Boolean comparisons compose.
**Proof:** Translate to meet equations and associate the triple meet.
**Formalization:** The intermediate carrier membership is explicit. -/
theorem IsBooleanAlgebraOn.le_trans (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y z : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) (hz : z ∈ˢ B)
    (hxy : BooleanLE zero meet neg x y) (hyz : BooleanLE zero meet neg y z) :
    BooleanLE zero meet neg x z := by
  have hxy' := (hB.le_iff_meet_eq hx hy).mp hxy
  have hyz' := (hB.le_iff_meet_eq hy hz).mp hyz
  apply (hB.le_iff_meet_eq hx hz).mpr
  calc
    meet x z = meet (meet x y) z := by rw [hxy']
    _ = meet x (meet y z) := hB.meet_assoc hx hy hz
    _ = x := by rw [hyz', hxy']

/-- **Source:** Jech, Chapter 7, the induced partial order, p.78.
**Statement:** Strict Boolean comparison is a strict partial order.
**Proof:** Irreflexivity is inequality; transitivity uses non-strict
transitivity and antisymmetry to rule out equal endpoints.
**Formalization:** Connects the algebra to the existing order interface. -/
theorem IsBooleanAlgebraOn.strictOrder (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    IsStrictOrderOn (BooleanLT zero meet neg) B := by
  refine ⟨fun {_} _ h => h.2 rfl, ?_⟩
  intro x y z hx hy hz hxy hyz
  refine ⟨hB.le_trans hx hy hz hxy.1 hyz.1, ?_⟩
  intro he
  subst z
  exact hxy.2 (hB.le_antisymm hx hy hxy.1 hyz.1)

/-- **Source:** Jech, Chapter 7, strict and non-strict order notation,
pp.78–79. **Statement:** Boolean comparison is equality or strict
Boolean comparison. **Proof:** Separate equal and unequal endpoints.
**Formalization:** This is the bridge to the earlier bound predicates. -/
theorem IsBooleanAlgebraOn.le_iff_eq_or_lt (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y : V} (_hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    BooleanLE zero meet neg x y ↔ x = y ∨ BooleanLT zero meet neg x y := by
  classical
  constructor
  · intro h
    by_cases he : x = y
    · exact Or.inl he
    · exact Or.inr ⟨h, he⟩
  · rintro (rfl | h)
    · exact hB.le_refl hy
    · exact h.1

/-- **Source:** Jech, Chapter 7, least Boolean element, p.78.
**Statement:** Zero lies below every carrier member.
**Proof:** Use the zero-meet identity in the meet criterion.
**Formalization:** This includes zero itself. -/
theorem IsBooleanAlgebraOn.zero_le (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x : V} (hx : x ∈ˢ B) : BooleanLE zero meet neg zero x :=
  (hB.le_iff_meet_eq hB.zero_mem hx).mpr (hB.zero_meet hx)

/-- **Source:** Jech, Chapter 7, greatest Boolean element, p.78.
**Statement:** Every carrier member lies below one.
**Proof:** Use the meet-unit identity in the meet criterion.
**Formalization:** This includes one itself. -/
theorem IsBooleanAlgebraOn.le_one (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x : V} (hx : x ∈ˢ B) : BooleanLE zero meet neg x one :=
  (hB.le_iff_meet_eq hx hB.one_mem).mpr (hB.meet_one hx)

/-- **Source:** Jech, Chapter 7, characterization of zero by order,
pp.78–79. **Statement:** A carrier element lies below zero exactly
when it equals zero. **Proof:** Use antisymmetry and zero's leastness.
**Formalization:** Supplies the strict-positivity boundary used for atoms. -/
theorem IsBooleanAlgebraOn.le_zero_iff (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x : V} (hx : x ∈ˢ B) : BooleanLE zero meet neg x zero ↔ x = zero :=
  ⟨fun h => hB.le_antisymm hx hB.zero_mem h (hB.zero_le hx),
    fun h => h.symm ▸ hB.le_refl hB.zero_mem⟩

/-- **Source:** Jech, Chapter 7, characterization of the unit by order,
pp.78–79. **Statement:** One lies below a carrier element exactly
when that element is one. **Proof:** Apply antisymmetry and unit maximality.
**Formalization:** The result uses equality in the carrier. -/
theorem IsBooleanAlgebraOn.one_le_iff (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x : V} (hx : x ∈ˢ B) : BooleanLE zero meet neg one x ↔ x = one :=
  ⟨fun h => hB.le_antisymm hx hB.one_mem (hB.le_one hx) h,
    fun h => h.symm ▸ hB.le_refl hB.one_mem⟩

/-!
## Join and meet are characterized by their bounds

An upper bound of both $x$ and $y$ also bounds $x+y$. To see this
from the difference definition, distribute the difference of the
join from the proposed upper bound. Both summands vanish. The
dual conclusion for a common lower bound follows directly by
associating its meets with $x$ and $y$.

Consequently the algebra operations are monotone in both variables.
Complementation reverses the order: $x\le y$ if and only if
$-y\le -x$. The same difference equation proves this after applying
double complementation and commutativity.
-/

/-- **Source:** Jech, Chapter 7, join as an upper bound, pp.78–79.
**Statement:** Each left operand lies below its join with another member.
**Proof:** The meet criterion is exactly absorption.
**Formalization:** Supplies one half of the join universal property. -/
theorem IsBooleanAlgebraOn.le_join_left (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) : BooleanLE zero meet neg x (join x y) :=
  (hB.le_iff_meet_eq hx (hB.join_closed hx hy)).mpr (hB.meet_join_absorb hx hy)

/-- **Source:** Jech, Chapter 7, join as an upper bound, pp.78–79.
**Statement:** The right operand also lies below the join.
**Proof:** Commute the join and use the left-operand bound.
**Formalization:** Both operands retain their carrier conditions. -/
theorem IsBooleanAlgebraOn.le_join_right (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) : BooleanLE zero meet neg y (join x y) := by
  rw [hB.join_comm hx hy]
  exact hB.le_join_left hy hx

/-- **Source:** Jech, Chapter 7, leastness of the binary join, pp.78–79.
**Statement:** A common upper bound of two elements bounds their join.
**Proof:** Distribute the join's difference from that bound; both
differences are zero. **Formalization:** Completes the join universal property. -/
theorem IsBooleanAlgebraOn.join_le (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y z : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) (hz : z ∈ˢ B)
    (hxz : BooleanLE zero meet neg x z) (hyz : BooleanLE zero meet neg y z) :
    BooleanLE zero meet neg (join x y) z := by
  change meet (join x y) (neg z) = zero
  change meet x (neg z) = zero at hxz
  change meet y (neg z) = zero at hyz
  rw [hB.meet_comm (hB.join_closed hx hy) (hB.neg_closed hz),
    hB.meet_join_distrib (hB.neg_closed hz) hx hy,
    hB.meet_comm (hB.neg_closed hz) hx, hB.meet_comm (hB.neg_closed hz) hy,
    hxz, hyz, hB.join_self hB.zero_mem]

/-- **Source:** Jech, Chapter 7, meet as a lower bound, pp.78–79.
**Statement:** A meet lies below its left operand.
**Proof:** Commute the join criterion and apply absorption.
**Formalization:** Supplies one half of the meet universal property. -/
theorem IsBooleanAlgebraOn.meet_le_left (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) : BooleanLE zero meet neg (meet x y) x := by
  apply (hB.le_iff_join_eq (hB.meet_closed hx hy) hx).mpr
  rw [hB.join_comm (hB.meet_closed hx hy) hx, hB.join_meet_absorb hx hy]

/-- **Source:** Jech, Chapter 7, meet as a lower bound, pp.78–79.
**Statement:** A meet lies below its right operand.
**Proof:** Commute the meet and use the left-operand bound.
**Formalization:** Carrier membership is retained for both elements. -/
theorem IsBooleanAlgebraOn.meet_le_right (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) : BooleanLE zero meet neg (meet x y) y := by
  rw [hB.meet_comm hx hy]
  exact hB.meet_le_left hy hx

/-- **Source:** Jech, Chapter 7, greatestness of the binary meet,
pp.78–79. **Statement:** A common lower bound lies below the meet.
**Proof:** Associate the meet tests and substitute both equalities.
**Formalization:** Completes the meet universal property. -/
theorem IsBooleanAlgebraOn.le_meet (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y z : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) (hz : z ∈ˢ B)
    (hxy : BooleanLE zero meet neg x y) (hxz : BooleanLE zero meet neg x z) :
    BooleanLE zero meet neg x (meet y z) := by
  apply (hB.le_iff_meet_eq hx (hB.meet_closed hy hz)).mpr
  rw [← hB.meet_assoc hx hy hz, (hB.le_iff_meet_eq hx hy).mp hxy,
    (hB.le_iff_meet_eq hx hz).mp hxz]

/-- **Source:** Jech, Chapter 7, monotonicity of Boolean join, p.79.
**Statement:** Increasing both operands increases their join.
**Proof:** Bound each old operand by the new join and use leastness.
**Formalization:** All four elements belong to the same actual carrier. -/
theorem IsBooleanAlgebraOn.join_mono (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y z w : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) (hz : z ∈ˢ B) (hw : w ∈ˢ B)
    (hxz : BooleanLE zero meet neg x z) (hyw : BooleanLE zero meet neg y w) :
    BooleanLE zero meet neg (join x y) (join z w) :=
  hB.join_le hx hy (hB.join_closed hz hw)
    (hB.le_trans hx hz (hB.join_closed hz hw) hxz (hB.le_join_left hz hw))
    (hB.le_trans hy hw (hB.join_closed hz hw) hyw (hB.le_join_right hz hw))

/-- **Source:** Jech, Chapter 7, monotonicity of Boolean meet, p.79.
**Statement:** Increasing both operands increases their meet.
**Proof:** The old meet lies below each new operand, hence below their meet.
**Formalization:** Uses the proved universal properties, without order axioms. -/
theorem IsBooleanAlgebraOn.meet_mono (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y z w : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) (hz : z ∈ˢ B) (hw : w ∈ˢ B)
    (hxz : BooleanLE zero meet neg x z) (hyw : BooleanLE zero meet neg y w) :
    BooleanLE zero meet neg (meet x y) (meet z w) :=
  hB.le_meet (hB.meet_closed hx hy) hz hw
    (hB.le_trans (hB.meet_closed hx hy) hx hz (hB.meet_le_left hx hy) hxz)
    (hB.le_trans (hB.meet_closed hx hy) hy hw (hB.meet_le_right hx hy) hyw)

/-- **Source:** Jech, Chapter 7, complementation reverses order,
pp.78–79. **Statement:** If x is below y, the complement of y lies
below the complement of x.
**Proof:** Expand the difference, complement twice, and commute the meet.
**Formalization:** The proof uses the original difference comparison. -/
theorem IsBooleanAlgebraOn.neg_antitone (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) (hxy : BooleanLE zero meet neg x y) :
    BooleanLE zero meet neg (neg y) (neg x) := by
  change meet (neg y) (neg (neg x)) = zero
  rw [hB.neg_neg hx, hB.meet_comm (hB.neg_closed hy) hx]
  exact hxy

/-- **Source:** Jech, Chapter 7, disjointness and complementation,
pp.78–80. **Statement:** Two elements have zero meet exactly when
the first lies below the complement of the second.
**Proof:** Expand the comparison and use double complementation.
**Formalization:** This is the algebraic disjointness criterion used
by filters, ideals and regular cuts. -/
theorem IsBooleanAlgebraOn.disjoint_iff_le_neg
    (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y : V} (_hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    meet x y = zero ↔ BooleanLE zero meet neg x (neg y) := by
  change meet x y = zero ↔ meet x (neg (neg y)) = zero
  rw [hB.neg_neg hy]

/-- **Source:** Jech, Chapter 7, join is the least upper bound of a
pair, pp.78–79. **Statement:** The binary join is the supremum of
the actual unordered pair in the induced order.
**Proof:** Package the two upper bounds and the leastness theorem.
**Formalization:** Uses the earlier internal set/order supremum predicate. -/
theorem IsBooleanAlgebraOn.join_isSupremum
    (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    IsSupremumOf (BooleanLT zero meet neg) B (upair x y) (join x y) := by
  have hJ := hB.join_closed hx hy
  refine ⟨⟨hJ, ?_⟩, ?_⟩
  · intro z hz
    rcases mem_upair.mp hz with rfl | rfl
    · exact (hB.le_iff_eq_or_lt hx hJ).mp (hB.le_join_left hx hy)
    · exact (hB.le_iff_eq_or_lt hy hJ).mp (hB.le_join_right hx hy)
  · intro z hz
    apply (hB.le_iff_eq_or_lt hJ hz.1).mp
    exact hB.join_le hx hy hz.1
      ((hB.le_iff_eq_or_lt hx hz.1).mpr (hz.2 x (mem_upair.mpr (Or.inl rfl))))
      ((hB.le_iff_eq_or_lt hy hz.1).mpr (hz.2 y (mem_upair.mpr (Or.inr rfl))))

/-- **Source:** Jech, Chapter 7, meet is the greatest lower bound of
a pair, pp.78–79. **Statement:** The binary meet is the infimum of
the actual unordered pair in the induced order.
**Proof:** Package the operand bounds and the greatestness theorem.
**Formalization:** Uses the earlier internal set/order infimum predicate. -/
theorem IsBooleanAlgebraOn.meet_isInfimum
    (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    IsInfimumOf (BooleanLT zero meet neg) B (upair x y) (meet x y) := by
  have hM := hB.meet_closed hx hy
  refine ⟨⟨hM, ?_⟩, ?_⟩
  · intro z hz
    rcases mem_upair.mp hz with rfl | rfl
    · exact ((hB.le_iff_eq_or_lt hM hx).mp (hB.meet_le_left hx hy)).imp Eq.symm id
    · exact ((hB.le_iff_eq_or_lt hM hy).mp (hB.meet_le_right hx hy)).imp Eq.symm id
  · intro z hz
    apply (hB.le_iff_eq_or_lt hz.1 hM).mp
    exact hB.le_meet hz.1 hx hy
      ((hB.le_iff_eq_or_lt hz.1 hx).mpr ((hz.2 x (mem_upair.mpr (Or.inl rfl))).imp Eq.symm id))
      ((hB.le_iff_eq_or_lt hz.1 hy).mpr ((hz.2 y (mem_upair.mpr (Or.inr rfl))).imp Eq.symm id))

/-- **Source:** Jech, Chapter 7, compatibility with algebras of sets,
pp.78–80. **Statement:** Boolean comparison in a subset algebra is
exactly ordinary inclusion.
**Proof:** An element of the first set outside the second belongs
to the Boolean difference; conversely inclusion makes that difference empty.
**Formalization:** The first subset's ambient-carrier bound is explicit. -/
theorem booleanLE_set_iff_subset {S x y : V} (hx : x ⊆ˢ S) :
    BooleanLE empty inter (diff S) x y ↔ x ⊆ˢ y := by
  classical
  change inter x (diff S y) = empty ↔ x ⊆ˢ y
  constructor
  · intro he p hp
    apply Classical.byContradiction
    intro hnot
    have h : p ∈ˢ inter x (diff S y) := mem_inter.mpr ⟨hp, mem_diff.mpr ⟨hx p hp, hnot⟩⟩
    rw [he] at h
    exact not_mem_empty p h
  · intro hxy
    apply eq_empty_iff.mpr
    intro p hp
    have h := mem_inter.mp hp
    exact (mem_diff.mp h.2).2 (hxy p h.1)

end Jech.Chapter07
