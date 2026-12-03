import Jech.Chapter04.Borel

/-!
# Boolean algebras

## Abstracting the operations on sets

Union, intersection, and relative complement obey identities that
do not mention the elements of the underlying set. A **Boolean
algebra** retains those identities and treats its members as abstract
objects. We write the operations as join $x+y$, meet $x\cdot y$,
and complement $-x$. There are distinguished elements $0$ and $1$,
and they are distinct.

**Definition 7.9.** A Boolean algebra has a set carrier closed under
these operations. For all its members, equation (7.9) requires:

| Kind of law | Join and meet identities |
| --- | --- |
| Commutativity | $x+y=y+x$ and $x\cdot y=y\cdot x$ |
| Associativity | $(x+y)+z=x+(y+z)$ and $(x\cdot y)\cdot z=x\cdot(y\cdot z)$ |
| Distributivity | $x\cdot(y+z)=x\cdot y+x\cdot z$ and $x+(y\cdot z)=(x+y)\cdot(x+z)$ |
| Absorption | $x\cdot(x+y)=x$ and $x+(x\cdot y)=x$ |
| Complementation | $x+(-x)=1$ and $x\cdot(-x)=0$ |

The carrier here is an actual set in the same universe as the earlier
development. To keep formulas readable, the laws use total operation
assignments, with closure required on that carrier. Their restrictions
are explicitly formed as internal function graphs on the carrier and
its Cartesian square. Values outside the carrier play no role.

### The familiar example: an algebra of subsets

An algebra of subsets of a nonempty set is a Boolean algebra. Its
zero is the empty set, its unit is the whole underlying set, and its
operations are union, intersection, and relative complement. Closure
was already included in the set-algebra definition. Each identity
above follows by considering membership of an arbitrary point.

The nonempty qualification matters: on an empty underlying set, the
only subset is empty, so zero and unit coincide. The source's Boolean
algebras are nontrivial throughout.
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, Definition 7.9 and equation (7.9), p.78.
**Definition:** A nontrivial Boolean algebra on an internal carrier has
closed join, meet and complement operations satisfying all displayed laws.
**Rationale:** This abstracts exactly the identities of set union,
intersection and relative complement.
**Formalization:** The fields state the source axioms without adding
the later derived zero, unit, idempotence or De Morgan identities;
the operation graphs are constructed explicitly below. -/
structure IsBooleanAlgebraOn (B zero one : V) (join meet : V → V → V)
    (neg : V → V) : Prop where
  zero_mem : zero ∈ˢ B
  one_mem : one ∈ˢ B
  zero_ne_one : zero ≠ one
  join_closed : ∀ {x y}, x ∈ˢ B → y ∈ˢ B → join x y ∈ˢ B
  meet_closed : ∀ {x y}, x ∈ˢ B → y ∈ˢ B → meet x y ∈ˢ B
  neg_closed : ∀ {x}, x ∈ˢ B → neg x ∈ˢ B
  join_comm : ∀ {x y}, x ∈ˢ B → y ∈ˢ B → join x y = join y x
  meet_comm : ∀ {x y}, x ∈ˢ B → y ∈ˢ B → meet x y = meet y x
  join_assoc : ∀ {x y z}, x ∈ˢ B → y ∈ˢ B → z ∈ˢ B →
    join (join x y) z = join x (join y z)
  meet_assoc : ∀ {x y z}, x ∈ˢ B → y ∈ˢ B → z ∈ˢ B →
    meet (meet x y) z = meet x (meet y z)
  meet_join_distrib : ∀ {x y z}, x ∈ˢ B → y ∈ˢ B → z ∈ˢ B →
    meet x (join y z) = join (meet x y) (meet x z)
  join_meet_distrib : ∀ {x y z}, x ∈ˢ B → y ∈ˢ B → z ∈ˢ B →
    join x (meet y z) = meet (join x y) (join x z)
  meet_join_absorb : ∀ {x y}, x ∈ˢ B → y ∈ˢ B → meet x (join x y) = x
  join_meet_absorb : ∀ {x y}, x ∈ˢ B → y ∈ˢ B → join x (meet x y) = x
  join_neg : ∀ {x}, x ∈ˢ B → join x (neg x) = one
  meet_neg : ∀ {x}, x ∈ˢ B → meet x (neg x) = zero

/-- **Source:** Jech, Chapter 7, internal operations in Definition 7.9,
p.78. **Definition:** The graph of a binary operation restricted to
the square of its carrier.
**Rationale:** Binary algebra operations must be actual functions of
internal ordered pairs. **Formalization:** Replacement uses the proved
ordered-pair projections and exact Cartesian-product domain. -/
noncomputable def booleanBinaryGraph (B : V) (op : V → V → V) : V :=
  graph (prod B B) (fun p => op (pairFirst p) (pairSecond p))

/-- **Source:** Jech, Chapter 7, internal-operation bridge for (7.9),
p.78. **Statement:** Every carrier-closed binary operation gives a
function graph from the actual carrier square to the carrier.
**Proof:** Decode each ordered pair and apply closure.
**Formalization:** Proves the graph's exact domain and range bound. -/
theorem booleanBinaryGraph_function {B : V} {op : V → V → V}
    (hclosed : ∀ {x y}, x ∈ˢ B → y ∈ˢ B → op x y ∈ˢ B) :
    IsFunctionFrom (booleanBinaryGraph B op) (prod B B) B := by
  apply graph_isFunctionFrom
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
  rw [pairFirst_kpair, pairSecond_kpair]
  exact hclosed hx hy

/-- **Source:** Jech, Chapter 7, exact operation evaluation, p.78.
**Statement:** The binary graph evaluated at an ordered pair of
carrier members is the stated algebra operation.
**Proof:** Evaluate the graph and the two ordered-pair projections.
**Formalization:** Connects every displayed binary law to internal
function evaluation. -/
theorem booleanBinaryGraph_value {B x y : V} (op : V → V → V)
    (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    value (booleanBinaryGraph B op) (kpair x y) = op x y := by
  rw [booleanBinaryGraph, value_graph_on _ _ (kpair_mem_prod.mpr ⟨hx, hy⟩),
    pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 7, all actual operation graphs in
Definition 7.9, p.78. **Statement:** Join and meet have graphs on
the carrier square, and complement has a graph on the carrier.
**Proof:** Apply binary graph closure and unary Replacement closure.
**Formalization:** Provides all three internally represented functions
for every algebra satisfying the source laws. -/
theorem IsBooleanAlgebraOn.operationGraphs {B zero one : V}
    {join meet : V → V → V} {neg : V → V}
    (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    IsFunctionFrom (booleanBinaryGraph B join) (prod B B) B ∧
      IsFunctionFrom (booleanBinaryGraph B meet) (prod B B) B ∧
      IsFunctionFrom (graph B neg) B B :=
  ⟨booleanBinaryGraph_function hB.join_closed,
    booleanBinaryGraph_function hB.meet_closed, graph_isFunctionFrom (fun _ hx => hB.neg_closed hx)⟩

/-- **Source:** Jech, Chapter 7, algebra-of-sets example following
(7.9), p.78. **Statement:** An algebra of subsets of a nonempty set
is a Boolean algebra under union, intersection and relative complement.
**Proof:** Closure comes from the set-algebra laws; extensionality
reduces every equation to elementary propositional logic.
**Formalization:** Retains the exact original subset-family carrier,
with empty and whole as its distinct constants. -/
theorem setAlgebra_isBoolean {A S : V} (hA : IsSetAlgebra A S) (hS : S ≠ empty) :
    IsBooleanAlgebraOn A empty S binUnion inter (diff S) := by
  refine ⟨hA.empty_mem, hA.whole_mem, Ne.symm hS,
    hA.union_mem, hA.inter_mem, hA.complement_mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y _ _
    apply ext
    intro p
    simp only [mem_binUnion, or_comm]
  · intro x y _ _
    apply ext
    intro p
    simp only [mem_inter, and_comm]
  · intro x y z _ _ _
    apply ext
    intro p
    simp only [mem_binUnion, or_assoc]
  · intro x y z _ _ _
    apply ext
    intro p
    simp only [mem_inter, and_assoc]
  · intro x y z _ _ _
    apply ext
    intro p
    simp only [mem_binUnion, mem_inter]
    grind
  · intro x y z _ _ _
    apply ext
    intro p
    simp only [mem_binUnion, mem_inter]
    grind
  · intro x y _ _
    apply ext
    intro p
    simp only [mem_binUnion, mem_inter]
    grind
  · intro x y _ _
    apply ext
    intro p
    simp only [mem_binUnion, mem_inter]
    grind
  · intro x hx
    have hXS := hA.member_subset hx
    apply ext
    intro p
    have hpx : p ∈ˢ x → p ∈ˢ S := hXS p
    simp only [mem_binUnion, mem_diff]
    grind
  · intro x _
    apply eq_empty_iff.mpr
    intro p hp
    have h := mem_inter.mp hp
    exact (mem_diff.mp h.2).2 h.1

/-!
## Laws that follow from the definition

Some rules familiar from sets were deliberately absent from the
axiom list. They must be derived. Absorption first gives idempotence:
joining an element with itself, or meeting it with itself, changes
nothing. Applying absorption to an element and its complement gives
the zero and unit identities. Associativity then gives the absorbing
identities $x+1=1$ and $x\cdot0=0$.

There is a useful symmetry in every argument: exchange join with
meet and exchange zero with one. The axiom list remains valid. This
**duality principle** allows the same checked proof to yield the
corresponding statement with the operations exchanged.

A complement is determined uniquely by its two equations. If both
$y$ and $z$ join with $x$ to give one and meet with $x$ to give zero,
then distributing $y\cdot(x+z)$ gives $y=y\cdot z$, and the reverse
calculation gives $z=y\cdot z$. Consequently double complementation
returns the original element. Later order arguments will use this
uniqueness to recover all Boolean operations from the order.

<details class="proof" markdown="1">
<summary>Deriving idempotence, bounds, and unique complements</summary>

Absorption says both $x\cdot(x+x)=x$ and
$x+(x\cdot(x+x))=x$. Substituting the first equation into the second
gives $x+x=x$. Its dual gives $x\cdot x=x$.

Substitute $-x$ into absorption and use the complement equations:
this gives $x+0=x$ and $x\cdot1=x$. For the other bounds, associate
$x+(x+(-x))$, replace $x+x$ by $x$, and use the complement equation
again to get $x+1=1$; duality gives $x\cdot0=0$.

If $y$ is a complement of $x$, expand $y\cdot(x+(-x))$ by
distributivity. The term $y\cdot x$ vanishes, leaving
$y=y\cdot(-x)$. Expanding $(-x)\cdot(x+y)$ similarly gives
$-x=y\cdot(-x)$. Thus $y=-x$. Taking $y=x$ as a complement of
$-x$ proves the double-complement identity.

</details>
-/

variable {B zero one : V} {join meet : V → V → V} {neg : V → V}

/-- **Source:** Jech, Chapter 7, duality of the Boolean identities,
p.78. **Statement:** Exchanging join with meet and zero with one
preserves the complete Boolean-algebra axiom list.
**Proof:** Pair the two clauses of each displayed source law.
**Formalization:** Nontriviality reverses its inequality, while the
carrier and complement operation remain the same. -/
theorem IsBooleanAlgebraOn.dual (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    IsBooleanAlgebraOn B one zero meet join neg :=
  ⟨hB.one_mem, hB.zero_mem, Ne.symm hB.zero_ne_one,
    hB.meet_closed, hB.join_closed, hB.neg_closed,
    hB.meet_comm, hB.join_comm, hB.meet_assoc, hB.join_assoc,
    hB.join_meet_distrib, hB.meet_join_distrib,
    hB.join_meet_absorb, hB.meet_join_absorb, hB.meet_neg, hB.join_neg⟩

/-- **Source:** Jech, Chapter 7, idempotence after (7.9), p.78.
**Statement:** Joining an element with itself gives that element.
**Proof:** Substitute one absorption identity into the other.
**Formalization:** Idempotence is derived from the source axioms. -/
theorem IsBooleanAlgebraOn.join_self (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x : V} (hx : x ∈ˢ B) : join x x = x := by
  have h := hB.join_meet_absorb hx (hB.join_closed hx hx)
  rw [hB.meet_join_absorb hx hx] at h
  exact h

/-- **Source:** Jech, Chapter 7, idempotence after (7.9), p.78.
**Statement:** Meeting an element with itself gives that element.
**Proof:** Apply join idempotence to the dual algebra.
**Formalization:** No additional algebra law is assumed. -/
theorem IsBooleanAlgebraOn.meet_self (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x : V} (hx : x ∈ˢ B) : meet x x = x := hB.dual.join_self hx

/-- **Source:** Jech, Chapter 7, zero identity after (7.9), p.78.
**Statement:** Zero is a right identity for join.
**Proof:** Absorb the meet with the element's complement.
**Formalization:** Uses only the source complement and absorption laws. -/
theorem IsBooleanAlgebraOn.join_zero (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x : V} (hx : x ∈ˢ B) : join x zero = x := by
  have h := hB.join_meet_absorb hx (hB.neg_closed hx)
  rwa [hB.meet_neg hx] at h

/-- **Source:** Jech, Chapter 7, zero identity after (7.9), p.78.
**Statement:** Zero is also a left identity for join.
**Proof:** Commute the two arguments and apply the right identity.
**Formalization:** Carrier membership of zero is supplied by the algebra. -/
theorem IsBooleanAlgebraOn.zero_join (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x : V} (hx : x ∈ˢ B) : join zero x = x := by
  rw [hB.join_comm hB.zero_mem hx, hB.join_zero hx]

/-- **Source:** Jech, Chapter 7, unit identity after (7.9), p.78.
**Statement:** One is a right identity for meet.
**Proof:** Dualize the join-zero identity.
**Formalization:** The constants exchange roles under the proved duality. -/
theorem IsBooleanAlgebraOn.meet_one (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x : V} (hx : x ∈ˢ B) : meet x one = x := hB.dual.join_zero hx

/-- **Source:** Jech, Chapter 7, unit identity after (7.9), p.78.
**Statement:** One is also a left identity for meet.
**Proof:** Dualize the zero-join identity.
**Formalization:** All displayed set-operation identities now have
their carrier-qualified abstract form. -/
theorem IsBooleanAlgebraOn.one_meet (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x : V} (hx : x ∈ˢ B) : meet one x = x := hB.dual.zero_join hx

/-- **Source:** Jech, Chapter 7, absorbing unit after (7.9), p.78.
**Statement:** Joining with one gives one.
**Proof:** Associate the join with the complementary pair and apply
idempotence. **Formalization:** This is derived, not a record field. -/
theorem IsBooleanAlgebraOn.join_one (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x : V} (hx : x ∈ˢ B) : join x one = one := by
  calc
    join x one = join x (join x (neg x)) := by rw [hB.join_neg hx]
    _ = join (join x x) (neg x) := (hB.join_assoc hx hx (hB.neg_closed hx)).symm
    _ = one := by rw [hB.join_self hx, hB.join_neg hx]

/-- **Source:** Jech, Chapter 7, absorbing zero after (7.9), p.78.
**Statement:** Meeting with zero gives zero.
**Proof:** Dualize the absorbing-unit theorem.
**Formalization:** The result holds for every carrier element. -/
theorem IsBooleanAlgebraOn.meet_zero (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x : V} (hx : x ∈ˢ B) : meet x zero = zero := hB.dual.join_one hx

/-- **Source:** Jech, Chapter 7, complement of zero, pp.78–79.
**Statement:** The complement of zero is one.
**Proof:** Combine the complement equation with the zero identity.
**Formalization:** Uses the algebra's distinguished constants. -/
theorem IsBooleanAlgebraOn.neg_zero (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    neg zero = one := by
  have h := hB.join_neg hB.zero_mem
  rwa [hB.zero_join (hB.neg_closed hB.zero_mem)] at h

/-- **Source:** Jech, Chapter 7, complement of one, pp.78–79.
**Statement:** The complement of one is zero.
**Proof:** Dualize the complement-of-zero theorem.
**Formalization:** No operation outside the carrier is involved. -/
theorem IsBooleanAlgebraOn.neg_one (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    neg one = zero := hB.dual.neg_zero

/-- **Source:** Jech, Chapter 7, complement uniqueness, p.79.
**Statement:** A carrier element joining with x to give one and
meeting with x to give zero must be the specified complement of x.
**Proof:** Distribute each proposed complement through the other's
join with x, yielding equality with their common meet.
**Formalization:** Both equations and all carrier conditions are explicit. -/
theorem IsBooleanAlgebraOn.complement_unique
    (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B)
    (hjoin : join x y = one) (hmeet : meet x y = zero) : y = neg x := by
  have hn := hB.neg_closed hx
  have hymeet : y = meet y (neg x) := by
    calc
      y = meet y one := (hB.meet_one hy).symm
      _ = meet y (join x (neg x)) := by rw [hB.join_neg hx]
      _ = join (meet y x) (meet y (neg x)) := hB.meet_join_distrib hy hx hn
      _ = meet y (neg x) := by
        rw [hB.meet_comm hy hx, hmeet, hB.zero_join (hB.meet_closed hy hn)]
  have hnmeet : neg x = meet (neg x) y := by
    calc
      neg x = meet (neg x) one := (hB.meet_one hn).symm
      _ = meet (neg x) (join x y) := by rw [hjoin]
      _ = join (meet (neg x) x) (meet (neg x) y) := hB.meet_join_distrib hn hx hy
      _ = meet (neg x) y := by
        rw [hB.meet_comm hn hx, hB.meet_neg hx, hB.zero_join (hB.meet_closed hn hy)]
  exact hymeet.trans ((hB.meet_comm hy hn).trans hnmeet.symm)

/-- **Source:** Jech, Chapter 7, double complementation, pp.78–79.
**Statement:** Complementing twice returns the original element.
**Proof:** The original element is a complement of its complement;
uniqueness identifies it with the specified double complement.
**Formalization:** The two required equations follow by commutativity. -/
theorem IsBooleanAlgebraOn.neg_neg (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x : V} (hx : x ∈ˢ B) : neg (neg x) = x := by
  apply Eq.symm
  apply hB.complement_unique (hB.neg_closed hx) hx
  · rw [hB.join_comm (hB.neg_closed hx) hx, hB.join_neg hx]
  · rw [hB.meet_comm (hB.neg_closed hx) hx, hB.meet_neg hx]

/-!
### De Morgan's laws

Complementation exchanges the two operations:

$$-(x+y)=(-x)\cdot(-y),\qquad -(x\cdot y)=(-x)+(-y).$$

These identities are proved inside the abstract algebra. For the
first, distribute to check that $(-x)\cdot(-y)$ joins with $x+y$
to give one and meets it to give zero. The uniqueness theorem then
identifies that element as the complement of $x+y$. The second
identity is the dual statement. Thus the resemblance to set
complements is a consequence of the stated axioms.

<details class="proof" markdown="1">
<summary>Proof of De Morgan's laws</summary>

Distribute the join of $x+y$ with $(-x)\cdot(-y)$. Each resulting
factor contains an element together with its complement, so both
factors are one. Distribute the meet of $(-x)\cdot(-y)$ with $x+y$.
Each resulting summand contains either $x\cdot(-x)$ or
$y\cdot(-y)$, so both summands are zero. Complement uniqueness
proves the first identity. Exchanging the operations and the two
constants proves the second.

</details>
-/

/-- **Source:** Jech, Chapter 7, absorbing bound laws after (7.9),
p.78. **Statement:** One on the left absorbs join.
**Proof:** Commute the join and apply its proved right absorbing law.
**Formalization:** A carrier-qualified form used in complement calculations. -/
theorem IsBooleanAlgebraOn.one_join (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x : V} (hx : x ∈ˢ B) : join one x = one := by
  rw [hB.join_comm hB.one_mem hx, hB.join_one hx]

/-- **Source:** Jech, Chapter 7, absorbing bound laws after (7.9),
p.78. **Statement:** Zero on the left absorbs meet.
**Proof:** Apply the preceding law to the dual algebra.
**Formalization:** Retains the same internal carrier. -/
theorem IsBooleanAlgebraOn.zero_meet (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x : V} (hx : x ∈ˢ B) : meet zero x = zero := hB.dual.one_join hx

/-- **Source:** Jech, Chapter 7, first De Morgan law, p.78.
**Statement:** The complement of a join is the meet of the complements.
**Proof:** Verify both complement equations by distributivity, then
use uniqueness of complements.
**Formalization:** Derives the law directly from (7.9), before using
any representation by sets. -/
theorem IsBooleanAlgebraOn.neg_join (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) : neg (join x y) = meet (neg x) (neg y) := by
  have hnx := hB.neg_closed hx
  have hny := hB.neg_closed hy
  have hxy := hB.join_closed hx hy
  have hnxy := hB.meet_closed hnx hny
  apply Eq.symm
  apply hB.complement_unique hxy hnxy
  · rw [hB.join_meet_distrib hxy hnx hny]
    have hx1 : join (join x y) (neg x) = one := by
      rw [hB.join_assoc hx hy hnx, hB.join_comm hy hnx,
        ← hB.join_assoc hx hnx hy, hB.join_neg hx, hB.one_join hy]
    have hy1 : join (join x y) (neg y) = one := by
      rw [hB.join_assoc hx hy hny, hB.join_neg hy, hB.join_one hx]
    rw [hx1, hy1, hB.meet_self hB.one_mem]
  · rw [hB.meet_comm hxy hnxy, hB.meet_join_distrib hnxy hx hy]
    have hx0 : meet (meet (neg x) (neg y)) x = zero := by
      rw [hB.meet_assoc hnx hny hx, hB.meet_comm hny hx,
        ← hB.meet_assoc hnx hx hny, hB.meet_comm hnx hx,
        hB.meet_neg hx, hB.zero_meet hny]
    have hy0 : meet (meet (neg x) (neg y)) y = zero := by
      rw [hB.meet_assoc hnx hny hy, hB.meet_comm hny hy,
        hB.meet_neg hy, hB.meet_zero hnx]
    rw [hx0, hy0, hB.join_self hB.zero_mem]

/-- **Source:** Jech, Chapter 7, second De Morgan law, p.78.
**Statement:** The complement of a meet is the join of the complements.
**Proof:** Apply the first law to the dual algebra.
**Formalization:** Both source identities follow from the same
verified complement-uniqueness argument. -/
theorem IsBooleanAlgebraOn.neg_meet (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) : neg (meet x y) = join (neg x) (neg y) :=
  hB.dual.neg_join hx hy

/-- **Source:** Jech, Chapter 7, complemented algebra laws, pp.78–79.
**Statement:** Complementation is injective on the carrier.
**Proof:** Complement an equality again and use double complementation.
**Formalization:** Supplies a carrier-restricted injectivity theorem
without assigning significance to off-carrier totalized values. -/
theorem IsBooleanAlgebraOn.neg_injective (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) (he : neg x = neg y) : x = y := by
  have h := congrArg neg he
  rwa [hB.neg_neg hx, hB.neg_neg hy] at h

end Jech.Chapter07
