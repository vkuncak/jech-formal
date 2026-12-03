import Jech.Chapter01.Functions

/-!
# Orders and well-orders

## A relation describes a comparison

Chapter 1 explained how to make relations and functions out of sets. We now
ask a relation to describe an order. The carrier matters: a relation may
have useful order properties on one set without having them on every set.
Throughout this section, $P$ is a set and $x<y$ abbreviates the assertion
that the ordered pair $(x,y)$ belongs to the chosen relation on $P$.

**Definition 2.1.** A strict partial order on $P$ is an irreflexive,
transitive relation. Irreflexivity means that $x<x$ never holds for
$x\in P$. Transitivity means that $x<y$ and $y<z$ imply $x<z$, when all
three elements belong to $P$. A linear order additionally compares every
two elements: exactly one of $x<y$, $x=y$, and $y<x$ holds.

The non-strict comparison $x\leq y$ means $x<y$ or $x=y$. A strict
partial order can leave two distinct elements incomparable. For example,
proper inclusion orders the subsets of a set, but two different
singletons are incomparable. Linearity rules out that situation.

The formal development uses a predicate $r(x,y)$ to make order arguments
readable. Its carrier is still an actual set in the stipulated universe.
Below we also construct the set of pairs representing this predicate on
the carrier. This supplies an explicit connection to the book's set-coded
relation, rather than replacing textbook sets by an unrelated type.
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 2, Definition 2.1, p. 17.
**Definition:** A strict partial order is irreflexive and transitive on its
set carrier. **Rationale:** The hypotheses explicitly restrict all elements
to that carrier. **Formalization:** The predicate view will be connected to
a set-coded relation by bounded Separation. -/
structure IsStrictOrderOn (r : V → V → Prop) (A : V) : Prop where
  /-- No member of the carrier precedes itself. -/
  irrefl : ∀ {x : V}, x ∈ˢ A → ¬ r x x
  /-- Two comparisons in succession compose within the carrier. -/
  trans : ∀ {x y z : V}, x ∈ˢ A → y ∈ˢ A → z ∈ˢ A →
    r x y → r y z → r x z

/-- **Source:** Jech, Chapter 2, Definition 2.1, p. 17.
**Definition:** A linear order is a strict partial order in which every two
members are comparable or equal. **Rationale:** Irreflexivity and transitivity
make the three alternatives exclusive. **Formalization:** Inherits the two
strict-order laws and supplies trichotomy on the set carrier. -/
structure IsLinearOrderOn (r : V → V → Prop) (A : V) : Prop
    extends IsStrictOrderOn r A where
  /-- Every pair of carrier members has one of the three comparison forms. -/
  trichotomy : ∀ {x y : V}, x ∈ˢ A → y ∈ˢ A → r x y ∨ x = y ∨ r y x

/-- **Source:** Jech, Chapter 2, Definition 2.1, p. 17, non-strict notation.
**Definition:** The non-strict comparison allows either strict comparison or
equality. **Rationale:** This is the book's convention for `≤`.
**Formalization:** No global order instance is imposed on arbitrary sets. -/
def OrderLE (r : V → V → Prop) (x y : V) : Prop := r x y ∨ x = y

/-!
### Consequences of the order laws

**Proposition.** In a strict partial order, $x<y$ rules out $y<x$ and
also rules out $x=y$. The associated non-strict comparison is reflexive,
transitive, and antisymmetric on the carrier.

<details class="proof" markdown="1">
<summary>Proof</summary>

If both strict comparisons held, transitivity would give $x<x$, violating
irreflexivity. Equality would produce the same violation immediately.
For the non-strict laws, equality gives reflexivity. In a chain of two
non-strict comparisons, an equality can be substituted away; if neither
comparison is an equality, strict transitivity applies. Finally, two
opposite non-strict comparisons either already contain an equality or
would give the impossible pair of opposite strict comparisons.

</details>
-/

/-- **Source:** Jech, Chapter 2, consequences of Definition 2.1, p. 17.
**Statement:** Strict comparison is asymmetric on the carrier.
**Proof:** Opposite comparisons would compose to a self-comparison.
**Formalization:** Uses only the two order hypotheses, not Regularity. -/
theorem IsStrictOrderOn.asymm {r : V → V → Prop} {A x y : V}
    (h : IsStrictOrderOn r A) (hx : x ∈ˢ A) (hy : y ∈ˢ A)
    (hxy : r x y) : ¬ r y x :=
  fun hyx => h.irrefl hx (h.trans hx hy hx hxy hyx)

/-- **Source:** Jech, Chapter 2, consequences of Definition 2.1, p. 17.
**Statement:** Strictly comparable elements are different.
**Proof:** Substitute a proposed equality into irreflexivity.
**Formalization:** Membership in the carrier is retained explicitly. -/
theorem IsStrictOrderOn.ne_of_lt {r : V → V → Prop} {A x y : V}
    (h : IsStrictOrderOn r A) (hx : x ∈ˢ A) (hxy : r x y) : x ≠ y := by
  intro he
  subst y
  exact h.irrefl hx hxy

omit [SetTheory V] in
/-- **Source:** Jech, Chapter 2, non-strict notation after Definition 2.1, p. 17.
**Statement:** Every element is non-strictly below itself.
**Proof:** Use the equality alternative.
**Formalization:** This law needs no carrier hypothesis. -/
theorem orderLE_refl (r : V → V → Prop) (x : V) : OrderLE r x x := Or.inr rfl

/-- **Source:** Jech, Chapter 2, non-strict notation after Definition 2.1, p. 17.
**Statement:** Non-strict comparison is transitive on a strict-order carrier.
**Proof:** Substitute equality cases and use strict transitivity otherwise.
**Formalization:** No ambient order type class is used. -/
theorem IsStrictOrderOn.le_trans {r : V → V → Prop} {A x y z : V}
    (h : IsStrictOrderOn r A) (hx : x ∈ˢ A) (hy : y ∈ˢ A) (hz : z ∈ˢ A)
    (hxy : OrderLE r x y) (hyz : OrderLE r y z) : OrderLE r x z := by
  rcases hxy with hxy | rfl
  · rcases hyz with hyz | rfl
    · exact Or.inl (h.trans hx hy hz hxy hyz)
    · exact Or.inl hxy
  · exact hyz

/-- **Source:** Jech, Chapter 2, non-strict notation after Definition 2.1, p. 17.
**Statement:** Opposite non-strict comparisons force equality.
**Proof:** Opposite strict comparisons contradict asymmetry.
**Formalization:** Both elements are explicitly in the carrier. -/
theorem IsStrictOrderOn.le_antisymm {r : V → V → Prop} {A x y : V}
    (h : IsStrictOrderOn r A) (hx : x ∈ˢ A) (hy : y ∈ˢ A)
    (hxy : OrderLE r x y) (hyx : OrderLE r y x) : x = y := by
  rcases hxy with hxy | he
  · rcases hyx with hyx | he
    · exact (h.asymm hx hy hxy hyx).elim
    · exact he.symm
  · exact he

/-!
## Extremal elements and bounds

**Definition 2.2.** Let $X$ be a nonempty subset of an ordered set $P$.
A **minimal** member $a$ of $X$ has no strictly smaller member in $X$;
a **maximal** member has no strictly larger member in $X$. A **least**
member is below every member of $X$, and a **greatest** member is above
every member. The words “least” and “greatest” therefore assert more in
a partial order than “minimal” and “maximal”.

For example, in a family consisting of two incomparable subsets, both
members are minimal and maximal, yet there is neither a least nor a
greatest member. In a linear order, by contrast, minimal means least
and maximal means greatest: another member must be comparable to the
chosen one.

An **upper bound** of $X$ belongs to the ambient carrier $P$ and lies
above every member of $X$. It need not itself belong to $X$. A **lower
bound** is defined dually. A **supremum** is a least upper bound among
the bounds in $P$, and an **infimum** is a greatest lower bound.
For instance, an increasing sequence may approach its supremum without
ever attaining it; in that case its supremum is not a greatest member
of the sequence's range. Neither the existence of bounds nor the
existence of extrema is part of the definition of a partial order.

The predicates below make membership requirements explicit. They remain
meaningful for an empty $X$: being an extremal member then fails because
it requires membership in $X$, while every member of $P$ is both an
upper and a lower bound of the empty set.
-/

/-- **Source:** Jech, Chapter 2, Definition 2.2, p. 17.
**Definition:** A minimal member has no smaller member in the given set.
**Rationale:** Minimality does not assert comparability with other members.
**Formalization:** The membership requirement is included in the predicate. -/
def IsMinimalIn (r : V → V → Prop) (X a : V) : Prop :=
  a ∈ˢ X ∧ ∀ x, x ∈ˢ X → ¬ r x a

/-- **Source:** Jech, Chapter 2, Definition 2.2, p. 17.
**Definition:** A maximal member has no larger member in the given set.
**Rationale:** Maximality can hold at several incomparable members.
**Formalization:** All comparisons are made within the specified set. -/
def IsMaximalIn (r : V → V → Prop) (X a : V) : Prop :=
  a ∈ˢ X ∧ ∀ x, x ∈ˢ X → ¬ r a x

/-- **Source:** Jech, Chapter 2, Definition 2.2, p. 17.
**Definition:** A least member precedes every other member.
**Rationale:** This strengthens the exclusion of smaller members.
**Formalization:** The equality alternative is oriented toward the least
member, as in the well-ordering interface below. -/
def IsLeastIn (r : V → V → Prop) (X a : V) : Prop :=
  a ∈ˢ X ∧ ∀ x, x ∈ˢ X → x = a ∨ r a x

/-- **Source:** Jech, Chapter 2, Definition 2.2, p. 17.
**Definition:** A greatest member follows every other member.
**Rationale:** This strengthens the exclusion of larger members.
**Formalization:** Equality and strict comparison give non-strict comparison. -/
def IsGreatestIn (r : V → V → Prop) (X a : V) : Prop :=
  a ∈ˢ X ∧ ∀ x, x ∈ˢ X → x = a ∨ r x a

/-- **Source:** Jech, Chapter 2, Definition 2.2, p. 17.
**Definition:** An upper bound belongs to the ambient carrier and is at least
every member of the subset. **Rationale:** It need not belong to that subset.
**Formalization:** Carrier and subset are separate set parameters. -/
def IsUpperBoundOf (r : V → V → Prop) (A X a : V) : Prop :=
  a ∈ˢ A ∧ ∀ x, x ∈ˢ X → x = a ∨ r x a

/-- **Source:** Jech, Chapter 2, Definition 2.2, p. 17.
**Definition:** A lower bound belongs to the ambient carrier and is at most
every member of the subset. **Rationale:** It need not be a member of the subset.
**Formalization:** Equality is expressed symmetrically in the comparison rule. -/
def IsLowerBoundOf (r : V → V → Prop) (A X a : V) : Prop :=
  a ∈ˢ A ∧ ∀ x, x ∈ˢ X → x = a ∨ r a x

/-- **Source:** Jech, Chapter 2, Definition 2.2, p. 17.
**Definition:** A supremum is an upper bound below every upper bound in the
ambient carrier. **Rationale:** This is leastness among bounds, not membership
in the original subset. **Formalization:** No existence is assumed. -/
def IsSupremumOf (r : V → V → Prop) (A X a : V) : Prop :=
  IsUpperBoundOf r A X a ∧ ∀ b, IsUpperBoundOf r A X b → a = b ∨ r a b

/-- **Source:** Jech, Chapter 2, Definition 2.2, p. 17.
**Definition:** An infimum is a lower bound above every lower bound in the
ambient carrier. **Rationale:** This is greatestness among bounds.
**Formalization:** The predicate makes no assumption that an infimum exists. -/
def IsInfimumOf (r : V → V → Prop) (A X a : V) : Prop :=
  IsLowerBoundOf r A X a ∧ ∀ b, IsLowerBoundOf r A X b → b = a ∨ r b a

/-!
**Proposition.** Least and greatest members are unique whenever they exist.
In a linear order, minimal members are precisely least members, and maximal
members are precisely greatest members. Suprema and infima are also unique
whenever they exist.

<details class="proof" markdown="1">
<summary>Proof</summary>

Two proposed least members are each below the other, so antisymmetry
identifies them; the argument for greatest members is the reverse.
To turn a minimal member $a$ into a least member, compare it with any
$x$ in the subset. The possibility $x<a$ is excluded by minimality,
leaving equality or $a<x$. Conversely, if $a$ is least, a smaller member
would contradict either irreflexivity or asymmetry. Reverse every
comparison for the maximal/greatest assertion. Two proposed suprema are
upper bounds and hence each is below the other; antisymmetry identifies
them. The same reasoning with lower bounds proves uniqueness of infima.

</details>
-/

/-- **Source:** Jech, Chapter 2, Definition 2.2, p. 17, uniqueness of extrema.
**Statement:** A subset of a strict-order carrier has at most one least member.
**Proof:** Apply the two leastness properties and exclude opposite comparisons.
**Formalization:** No existence of such a member is presumed. -/
theorem IsStrictOrderOn.least_unique {r : V → V → Prop} {A X a b : V}
    (h : IsStrictOrderOn r A) (hX : X ⊆ˢ A)
    (ha : IsLeastIn r X a) (hb : IsLeastIn r X b) : a = b := by
  rcases ha.2 b hb.1 with he | hab
  · exact he.symm
  · rcases hb.2 a ha.1 with he | hba
    · exact he
    · exact (h.asymm (hX a ha.1) (hX b hb.1) hab hba).elim

/-- **Source:** Jech, Chapter 2, Definition 2.2, p. 17, uniqueness of extrema.
**Statement:** A subset of a strict-order carrier has at most one greatest member.
**Proof:** The two greatestness conditions cannot give opposite strict comparisons.
**Formalization:** The proof uses only asymmetry on the carrier. -/
theorem IsStrictOrderOn.greatest_unique {r : V → V → Prop} {A X a b : V}
    (h : IsStrictOrderOn r A) (hX : X ⊆ˢ A)
    (ha : IsGreatestIn r X a) (hb : IsGreatestIn r X b) : a = b := by
  rcases ha.2 b hb.1 with he | hba
  · exact he.symm
  · rcases hb.2 a ha.1 with he | hab
    · exact he
    · exact (h.asymm (hX a ha.1) (hX b hb.1) hab hba).elim

/-- **Source:** Jech, Chapter 2, paragraph after Definition 2.2, p. 17.
**Statement:** In a linear order a subset member is minimal exactly when it
is least. **Proof:** Trichotomy excludes the smaller alternative; leastness
excludes every smaller member by asymmetry. **Formalization:** The subset
condition supplies the carrier hypotheses for comparisons. -/
theorem IsLinearOrderOn.minimal_iff_least {r : V → V → Prop} {A X a : V}
    (h : IsLinearOrderOn r A) (hX : X ⊆ˢ A) :
    IsMinimalIn r X a ↔ IsLeastIn r X a := by
  constructor
  · intro ha
    refine ⟨ha.1, ?_⟩
    intro x hx
    rcases h.trichotomy (hX x hx) (hX a ha.1) with hxa | he | hax
    · exact (ha.2 x hx hxa).elim
    · exact Or.inl he
    · exact Or.inr hax
  · intro ha
    refine ⟨ha.1, ?_⟩
    intro x hx hxa
    rcases ha.2 x hx with he | hax
    · subst x
      exact h.irrefl (hX a ha.1) hxa
    · exact h.toIsStrictOrderOn.asymm (hX a ha.1) (hX x hx) hax hxa

/-- **Source:** Jech, Chapter 2, paragraph after Definition 2.2, p. 17.
**Statement:** In a linear order maximal and greatest members agree.
**Proof:** Reverse the comparisons in the minimal/least argument.
**Formalization:** The membership and carrier hypotheses remain explicit. -/
theorem IsLinearOrderOn.maximal_iff_greatest {r : V → V → Prop} {A X a : V}
    (h : IsLinearOrderOn r A) (hX : X ⊆ˢ A) :
    IsMaximalIn r X a ↔ IsGreatestIn r X a := by
  constructor
  · intro ha
    refine ⟨ha.1, ?_⟩
    intro x hx
    rcases h.trichotomy (hX x hx) (hX a ha.1) with hxa | he | hax
    · exact Or.inr hxa
    · exact Or.inl he
    · exact (ha.2 x hx hax).elim
  · intro ha
    refine ⟨ha.1, ?_⟩
    intro x hx hax
    rcases ha.2 x hx with he | hxa
    · subst x
      exact h.irrefl (hX a ha.1) hax
    · exact h.toIsStrictOrderOn.asymm (hX a ha.1) (hX x hx) hax hxa

/-- **Source:** Jech, Chapter 2, Definition 2.2, p. 17, least upper bounds.
**Statement:** A subset has at most one supremum in a strict-order carrier.
**Proof:** Each proposed supremum lies below the other because both are bounds.
**Formalization:** Upper-bound membership supplies both carrier hypotheses. -/
theorem IsStrictOrderOn.supremum_unique {r : V → V → Prop} {A X a b : V}
    (h : IsStrictOrderOn r A)
    (ha : IsSupremumOf r A X a) (hb : IsSupremumOf r A X b) : a = b := by
  rcases ha.2 b hb.1 with he | hab
  · exact he
  · rcases hb.2 a ha.1 with he | hba
    · exact he.symm
    · exact (h.asymm ha.1.1 hb.1.1 hab hba).elim

/-- **Source:** Jech, Chapter 2, Definition 2.2, p. 17, greatest lower bounds.
**Statement:** A subset has at most one infimum in a strict-order carrier.
**Proof:** Each proposed infimum lies above the other because both are bounds.
**Formalization:** Lower-bound membership supplies both carrier hypotheses. -/
theorem IsStrictOrderOn.infimum_unique {r : V → V → Prop} {A X a b : V}
    (h : IsStrictOrderOn r A)
    (ha : IsInfimumOf r A X a) (hb : IsInfimumOf r A X b) : a = b := by
  rcases ha.2 b hb.1 with he | hba
  · exact he.symm
  · rcases hb.2 a ha.1 with he | hab
    · exact he
    · exact (h.asymm ha.1.1 hb.1.1 hab hba).elim

/-!
## Every subset inherits the order

If $B\subseteq A$, the order on $A$ restricts to an order on $B$ by
using the same comparison between members of $B$. Irreflexivity,
transitivity, and linearity are inherited immediately because every
element under consideration is still in $A$.

For an element $a\in A$, its **initial segment** is the set of elements
strictly below it:

$$A_a=\{x\in A:r(x,a)\}.$$

This is a set by Separation. No endpoint is included: $a\notin A_a$.
If $b<a$, every element below $b$ lies below $a$, so $A_b\subseteq A_a$.
These initial segments will be the pieces compared by order isomorphisms
and the domains on which recursion has already been carried out.

<details class="proof" markdown="1">
<summary>Proof of the initial-segment properties</summary>

The membership condition is exactly the defining Separation condition.
The excluded endpoint follows from irreflexivity. If $x\in A_b$ and
$b<a$, then $x<b<a$, so transitivity gives $x<a$ and hence $x\in A_a$.

</details>
-/

/-- **Source:** Jech, Chapter 2, order restrictions, pp. 17–18.
**Statement:** Restricting a strict partial order to a subset preserves its laws.
**Proof:** Transfer every carrier hypothesis through the subset inclusion.
**Formalization:** The external relation predicate itself is unchanged. -/
theorem IsStrictOrderOn.mono {r : V → V → Prop} {A B : V}
    (h : IsStrictOrderOn r A) (hB : B ⊆ˢ A) : IsStrictOrderOn r B where
  irrefl hx := h.irrefl (hB _ hx)
  trans hx hy hz hxy hyz := h.trans (hB _ hx) (hB _ hy) (hB _ hz) hxy hyz

/-- **Source:** Jech, Chapter 2, order restrictions, pp. 17–18.
**Statement:** A subset of a linearly ordered set is linearly ordered.
**Proof:** The strict laws and trichotomy restrict to the subset.
**Formalization:** Comparisons remain in the same set universe. -/
theorem IsLinearOrderOn.mono {r : V → V → Prop} {A B : V}
    (h : IsLinearOrderOn r A) (hB : B ⊆ˢ A) : IsLinearOrderOn r B where
  toIsStrictOrderOn := h.toIsStrictOrderOn.mono hB
  trichotomy hx hy := h.trichotomy (hB _ hx) (hB _ hy)

/-- **Source:** Jech, Chapter 2, initial segments, p. 18.
**Definition:** The initial segment below `a` contains exactly the carrier
members preceding `a`. **Rationale:** This is bounded Separation, not an
unbounded collection of predecessors. **Formalization:** Defined for every
endpoint; order-theoretic laws state the needed carrier hypotheses. -/
noncomputable def initialSegment (r : V → V → Prop) (A a : V) : V :=
  sep A (fun x => r x a)

/-- **Source:** Jech, Chapter 2, initial segments, p. 18.
**Statement:** Membership in an initial segment means carrier membership
and strict comparison to its endpoint. **Proof:** Apply the Separation law.
**Formalization:** This is the primary unfolding rule. -/
theorem mem_initialSegment {r : V → V → Prop} {A a x : V} :
    x ∈ˢ initialSegment r A a ↔ x ∈ˢ A ∧ r x a := mem_sep

/-- **Source:** Jech, Chapter 2, initial segments, p. 18.
**Statement:** An initial segment is a subset of its carrier.
**Proof:** It is a separated subset of that carrier.
**Formalization:** This law needs no order hypothesis. -/
theorem initialSegment_subset (r : V → V → Prop) (A a : V) :
    initialSegment r A a ⊆ˢ A := sep_subset

/-- **Source:** Jech, Chapter 2, initial segments, p. 18.
**Statement:** A carrier member does not belong to its own initial segment.
**Proof:** Such membership would give a forbidden self-comparison.
**Formalization:** Uses order irreflexivity rather than global Regularity. -/
theorem IsStrictOrderOn.not_mem_initialSegment {r : V → V → Prop} {A a : V}
    (h : IsStrictOrderOn r A) (ha : a ∈ˢ A) : ¬ a ∈ˢ initialSegment r A a :=
  fun hm => h.irrefl ha (mem_initialSegment.mp hm).2

/-- **Source:** Jech, Chapter 2, initial segments, p. 18.
**Statement:** Earlier endpoints have smaller initial segments.
**Proof:** Compose the comparison below the earlier endpoint with its
comparison to the later endpoint. **Formalization:** Both endpoints must
belong to the ambient carrier. -/
theorem IsStrictOrderOn.initialSegment_mono {r : V → V → Prop} {A a b : V}
    (h : IsStrictOrderOn r A) (ha : a ∈ˢ A) (hb : b ∈ˢ A) (hab : r a b) :
    initialSegment r A a ⊆ˢ initialSegment r A b := by
  intro x hx
  obtain ⟨hxA, hxa⟩ := mem_initialSegment.mp hx
  exact mem_initialSegment.mpr ⟨hxA, h.trans hxA ha hb hxa hab⟩

/-!
## Well-ordering: least elements in every nonempty part

**Definition 2.3.** A well-order is a linear order in which every nonempty
subset has a least member. The requirement concerns all subsets of the
carrier, not just the carrier itself. It is also stronger than saying
that there are no adjacent predecessors or that one particular sequence
cannot descend. Its useful form is a method of selecting the first place
where a property holds, whenever it holds somewhere.

The empty carrier is well-ordered: there is no nonempty subset to test.
Every subset of a well-ordered set is well-ordered in the inherited order.
In particular, each initial segment is well-ordered. These observations
do not require the Axiom of Choice; the least member is determined by
the order whenever a nonempty subset has been specified.

<details class="proof" markdown="1">
<summary>Proof that subsets inherit well-ordering</summary>

Let $B\subseteq A$, where $A$ is well-ordered, and let $X$ be a
nonempty subset of $B$. Then $X\subseteq A$, so the well-order of $A$
gives a least member of $X$. The comparison on $B$ is unchanged, and
this same member is therefore least for the restricted order.

</details>
-/

/-- **Source:** Jech, Chapter 2, Definition 2.3, p. 18.
**Definition:** A well-order is a linear order with a least member in every
nonempty set subset of its carrier. **Rationale:** This preserves the book's
set quantifier. **Formalization:** Separation below connects this with
arbitrary predicate subsets permitted by the ambient interface. -/
structure IsWellOrderOn (r : V → V → Prop) (A : V) : Prop
    extends toLinearOrderOn : IsLinearOrderOn r A where
  /-- Every nonempty subset has a least member in the inherited order. -/
  least : ∀ B : V, B ⊆ˢ A → (∃ x, x ∈ˢ B) →
    ∃ m, m ∈ˢ B ∧ ∀ x, x ∈ˢ B → x = m ∨ r m x

/-- **Source:** Jech, Chapter 2, immediately after Definition 2.3, p. 18.
**Statement:** Subsets of a well-ordered set inherit its well-ordering.
**Proof:** Every nonempty subset of the smaller carrier is also one of the
larger carrier. **Formalization:** Retains the exact set-subset formulation. -/
theorem IsWellOrderOn.mono {r : V → V → Prop} {A B : V}
    (h : IsWellOrderOn r A) (hB : B ⊆ˢ A) : IsWellOrderOn r B where
  toLinearOrderOn := h.toLinearOrderOn.mono hB
  least X hX hne := h.least X (Subset.trans hX hB) hne

/-- **Source:** Jech, Chapter 2, initial segments of well-orders, p. 18.
**Statement:** Every initial segment of a well-order is well-ordered.
**Proof:** Apply inheritance to its inclusion in the original carrier.
**Formalization:** The conclusion also holds when the endpoint is outside
the carrier, because the separated set is still a subset. -/
theorem IsWellOrderOn.initialSegment {r : V → V → Prop} {A : V}
    (h : IsWellOrderOn r A) (a : V) :
    IsWellOrderOn r (initialSegment r A a) := h.mono (initialSegment_subset r A a)

/-- **Source:** Jech, Chapter 2, Definition 2.3, p. 18, empty case.
**Statement:** Every relation is a well-order on the empty carrier.
**Proof:** Each order premise and every proposed nonempty subset is impossible.
**Formalization:** The relation's values outside the carrier are irrelevant. -/
theorem empty_isWellOrder (r : V → V → Prop) : IsWellOrderOn r (empty : V) where
  irrefl hx := (not_mem_empty _ hx).elim
  trans hx := (not_mem_empty _ hx).elim
  trichotomy hx := (not_mem_empty _ hx).elim
  least B hB hne := by
    obtain ⟨x, hx⟩ := hne
    exact (not_mem_empty x (hB x hx)).elim

/-!
### The least counterexample principle

**Proposition.** Suppose a property $Q(x)$ holds for some member of a
well-ordered set $A$. There is a least member of $A$ satisfying $Q$.
Consequently, to prove a property of every member of $A$, it suffices
to prove it at $a$ whenever it holds at every member preceding $a$.

<details class="proof" markdown="1">
<summary>Proof</summary>

Separation forms the subset $\{x\in A:Q(x)\}$. It is nonempty by
hypothesis, and its least member has the required property. For the
induction principle, apply this observation to the property of being a
counterexample. If a counterexample existed, a least one would have
only successful predecessors, so the induction step would prove the
property there as well, a contradiction.

</details>

The implementation also records this order as a well-founded relation on
the type of members of $A$. This is a bridge to Lean's recursion mechanism:
the book's objects remain sets and set-coded graphs. The bridge is proved
from the least-element condition and Separation; it does not appeal to
global Regularity or use a Grothendieck universe as an extra bound.
-/

/-- **Source:** Jech, Chapter 2, least-element method for well-orders, p. 18.
**Statement:** Every inhabited predicate on a well-ordered set has a least
satisfying member. **Proof:** Separate its truth set within the carrier and
take that set's least member. **Formalization:** The semantic predicate is
arbitrary; formula-definable instances are included. -/
theorem IsWellOrderOn.least_of_predicate {r : V → V → Prop} {A : V}
    (h : IsWellOrderOn r A) (P : V → Prop)
    (hne : ∃ x, x ∈ˢ A ∧ P x) :
    ∃ m, m ∈ˢ A ∧ P m ∧ ∀ x, x ∈ˢ A → P x → x = m ∨ r m x := by
  obtain ⟨x, hxA, hxP⟩ := hne
  obtain ⟨m, hm, hleast⟩ := h.least (sep A P) sep_subset
    ⟨x, mem_sep.mpr ⟨hxA, hxP⟩⟩
  obtain ⟨hmA, hmP⟩ := mem_sep.mp hm
  exact ⟨m, hmA, hmP, fun y hyA hyP => hleast y (mem_sep.mpr ⟨hyA, hyP⟩)⟩

/-- **Source:** Jech, Chapter 2, least-counterexample proofs for well-orders,
p. 18. **Statement:** A progressive property holds at every carrier member.
**Proof:** A least counterexample would satisfy the induction hypothesis.
**Formalization:** This is induction along the specified well-order, not
general set induction from Regularity. -/
theorem IsWellOrderOn.induction {r : V → V → Prop} {A : V}
    (h : IsWellOrderOn r A) (P : V → Prop)
    (step : ∀ x, x ∈ˢ A → (∀ y, y ∈ˢ A → r y x → P y) → P x)
    {x : V} (hx : x ∈ˢ A) : P x := by
  classical
  apply Classical.byContradiction
  intro hbad
  obtain ⟨m, hmA, hmBad, hleast⟩ := h.least_of_predicate (fun y => ¬ P y)
    ⟨x, hx, hbad⟩
  apply hmBad
  apply step m hmA
  intro y hyA hym
  apply Classical.byContradiction
  intro hyBad
  rcases hleast y hyA hyBad with he | hmy
  · subst y
    exact h.irrefl hmA hym
  · exact h.toLinearOrderOn.toIsStrictOrderOn.asymm hmA hyA hmy hym

/-- **Source:** Jech, Chapter 2, well-order induction; implementation bridge
for the later recursion theorem. **Statement:** The relation on the subtype
of members of a well-ordered set is Lean-well-founded. **Proof:** Apply the
proved induction principle to accessibility. **Formalization:** This bridge
uses no stronger set-construction axiom or global Regularity. -/
theorem IsWellOrderOn.wellFounded {r : V → V → Prop} {A : V}
    (h : IsWellOrderOn r A) :
    WellFounded (fun x y : {z : V // z ∈ˢ A} => r x.val y.val) := by
  constructor
  intro x
  have ha : ∀ hx : x.val ∈ˢ A,
      Acc (fun a b : {z : V // z ∈ˢ A} => r a.val b.val) ⟨x.val, hx⟩ := by
    apply h.induction (fun y => ∀ hy : y ∈ˢ A,
      Acc (fun a b : {z : V // z ∈ˢ A} => r a.val b.val) ⟨y, hy⟩)
    · intro y hy ih hy'
      constructor
      intro z hzy
      exact ih z.val z.property hzy z.property
    · exact x.property
  exact ha x.property

/-!
## Returning to a set-coded relation

For any predicate comparison $r$ on a set $A$, Separation from
$A\times A$ gives its graph:

$$R=\{(x,y)\in A\times A:r(x,y)\}.$$

Thus the predicate and set-coded presentations agree on the carrier.
The accompanying definitions distinguish the assertion that a relation
has its pairs in $A\times A$ from the assertion that its comparison
well-orders $A$. Requiring both gives the ordinary textbook notion of
a set relation well-ordering a specified set.

<details class="proof" markdown="1">
<summary>Proof of the graph correspondence</summary>

Every pair admitted by the displayed Separation lies in the Cartesian
product, and its witnesses satisfy $r$. Conversely, if $x,y\in A$
and $r(x,y)$, the pair $(x,y)$ meets the separating condition. The
injectivity of ordered-pair coding identifies any witnesses with the
given coordinates, so the membership criterion has exactly the
advertised form.

</details>
-/

/-- **Source:** Jech, Chapter 2, set relations underlying Definition 2.1,
p. 17. **Definition:** A set relation holds at two inputs when their ordered
pair belongs to it. **Rationale:** This connects the predicate-facing order
API to Chapter 1's internal relation codes. **Formalization:** Uses the same
Kuratowski ordered pair as the rest of the project. -/
def RelationHolds (R x y : V) : Prop := kpair x y ∈ˢ R

/-- **Source:** Jech, Chapter 2, set relations underlying Definition 2.1,
p. 17. **Definition:** The bounded relation graph contains precisely the
pairs from the carrier satisfying the comparison predicate. **Rationale:**
It gives a set-coded representative of the predicate view. **Formalization:**
Separation is taken from the existing set-coded Cartesian product. -/
noncomputable def relationGraph (r : V → V → Prop) (A : V) : V :=
  sep (prod A A) (fun p => ∃ x y, p = kpair x y ∧ r x y)

/-- **Source:** Jech, Chapter 2, set relations underlying Definition 2.1,
p. 17. **Statement:** Pair membership in the relation graph is exactly
carrier membership of both coordinates and the predicate comparison.
**Proof:** Product membership and ordered-pair injectivity recover the
coordinates. **Formalization:** Gives the representation equivalence. -/
theorem relationHolds_graph {r : V → V → Prop} {A x y : V} :
    RelationHolds (relationGraph r A) x y ↔ x ∈ˢ A ∧ y ∈ˢ A ∧ r x y := by
  constructor
  · intro hp
    obtain ⟨hprod, a, b, he, hab⟩ := mem_sep.mp hp
    obtain ⟨hx, hy⟩ := kpair_mem_prod.mp hprod
    obtain ⟨rfl, rfl⟩ := kpair_inj he
    exact ⟨hx, hy, hab⟩
  · rintro ⟨hx, hy, hxy⟩
    exact mem_sep.mpr ⟨kpair_mem_prod.mpr ⟨hx, hy⟩, x, y, rfl, hxy⟩

/-- **Source:** Jech, Chapter 2, set relations underlying Definition 2.1,
p. 17. **Statement:** The bounded relation graph is a relation on its carrier.
**Proof:** Its defining Separation is a subset of the carrier's square.
**Formalization:** The result uses Chapter 1's `IsRelationOn`. -/
theorem relationGraph_isRelationOn (r : V → V → Prop) (A : V) :
    IsRelationOn (relationGraph r A) A := sep_subset

/-- **Source:** Jech, Chapter 2, Definition 2.3, p. 18.
**Definition:** A set relation well-orders a carrier when it is a relation
on that carrier and its pair-membership predicate is a well-order there.
**Rationale:** Both the carrier and relation are internal sets.
**Formalization:** This is the exact set-coded wrapper around the predicate API. -/
def IsSetWellOrderOn (R A : V) : Prop :=
  IsRelationOn R A ∧ IsWellOrderOn (RelationHolds R) A

/-- **Source:** Jech, Chapter 2, Definition 2.3, p. 18; predicate/set
representation bridge. **Statement:** Encoding a predicate well-order by its
bounded relation graph yields a set-coded well-order of the same carrier.
**Proof:** The exact graph membership law transfers all order and leastness
conditions. **Formalization:** The relation witness is an internal set. -/
theorem IsWellOrderOn.relationGraph {r : V → V → Prop} {A : V}
    (h : IsWellOrderOn r A) : IsSetWellOrderOn (relationGraph r A) A := by
  refine ⟨relationGraph_isRelationOn r A, ?_⟩
  refine { irrefl := ?_, trans := ?_, trichotomy := ?_, least := ?_ }
  · intro x hx hr
    exact h.irrefl hx (relationHolds_graph.mp hr).2.2
  · intro x y z hx hy hz hxy hyz
    exact relationHolds_graph.mpr ⟨hx, hz,
      h.trans hx hy hz (relationHolds_graph.mp hxy).2.2
        (relationHolds_graph.mp hyz).2.2⟩
  · intro x y hx hy
    rcases h.trichotomy hx hy with hxy | he | hyx
    · exact Or.inl (relationHolds_graph.mpr ⟨hx, hy, hxy⟩)
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (relationHolds_graph.mpr ⟨hy, hx, hyx⟩))
  · intro B hB hne
    obtain ⟨m, hm, hleast⟩ := h.least B hB hne
    refine ⟨m, hm, ?_⟩
    intro x hx
    rcases hleast x hx with he | hmx
    · exact Or.inl he
    · exact Or.inr (relationHolds_graph.mpr ⟨hB m hm, hB x hx, hmx⟩)

/-- **Source:** Jech, Chapter 2, Definition 2.3, p. 18; predicate/set
representation bridge. **Statement:** A predicate well-orders its carrier
exactly when its bounded set graph does. **Proof:** Encode in one direction
and remove the exact graph-membership conditions in the other.
**Formalization:** This establishes both directions of the representation. -/
theorem isSetWellOrder_graph_iff {r : V → V → Prop} {A : V} :
    IsSetWellOrderOn (relationGraph r A) A ↔ IsWellOrderOn r A := by
  constructor
  · rintro ⟨_, h⟩
    refine { irrefl := ?_, trans := ?_, trichotomy := ?_, least := ?_ }
    · intro x hx hxx
      exact h.irrefl hx (relationHolds_graph.mpr ⟨hx, hx, hxx⟩)
    · intro x y z hx hy hz hxy hyz
      exact (relationHolds_graph.mp (h.trans hx hy hz
        (relationHolds_graph.mpr ⟨hx, hy, hxy⟩)
        (relationHolds_graph.mpr ⟨hy, hz, hyz⟩))).2.2
    · intro x y hx hy
      rcases h.trichotomy hx hy with hxy | he | hyx
      · exact Or.inl (relationHolds_graph.mp hxy).2.2
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr (relationHolds_graph.mp hyx).2.2)
    · intro B hB hne
      obtain ⟨m, hm, hleast⟩ := h.least B hB hne
      refine ⟨m, hm, ?_⟩
      intro x hx
      rcases hleast x hx with he | hmx
      · exact Or.inl he
      · exact Or.inr (relationHolds_graph.mp hmx).2.2
  · exact IsWellOrderOn.relationGraph

end Jech.Chapter02
