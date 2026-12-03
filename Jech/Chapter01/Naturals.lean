import Jech.Foundations.InfinityBridge

/-!
# Natural numbers from an inductive set

The exercises on pp. 13–14 develop natural numbers directly from the Axiom
of Infinity. The starting objects are sets, not numbers already equipped
with arithmetic. We take zero to be the empty set and define the successor
of any set $x$ by

$$x^+=x\cup\{x\}.$$

Thus the successor contains all the old members and also the old set itself.
These are different roles: $x\subseteq x^+$ is always true, and so is
$x\in x^+$, but neither assertion says that $x$ belongs to itself.

A set $I$ is **inductive** when it contains the empty set and contains $x^+$
whenever it contains $x$. Infinity supplies such a set. To obtain the natural
numbers, fix one inductive set $I$ and separate from it those elements that
belong to every inductive set:

$$\omega=\{x\in I:\text{for every inductive }J,\ x\in J\}.$$

This uses a set bound; it does not presuppose a set of all inductive sets.

**Proposition.** The set $\omega$ defined above is inductive and is a
subset of every inductive set. It is the unique least inductive set and
is independent of the initial inductive bound $I$.

<details class="proof" markdown="1">
<summary>Proof</summary>

Zero belongs to every inductive set. If $x$ belongs to every inductive set,
then each of those sets also contains $x^+$. Consequently $\omega$ is
inductive. Its definition also gives $\omega\subseteq J$ for every inductive
$J$. These two facts characterize it uniquely as the least inductive set.
They show that the choice of the initial bound $I$ does not change the result.

</details>

The following arguments repeatedly exploit this leastness: exhibit an
inductive subset of $\omega$, then conclude that it contains all of $\omega$.
The auxiliary subsets are important because they explain why the natural
numbers have the advertised properties. The proofs do not simply appeal
to a global theorem about all sets when a finite inductive argument is
available.

The construction is carried out in the stipulated ConLeche universe. Its
supplied empty set and inductive-set witness have the stronger foundational
dependencies recorded in the Infinity bridge. The arguments below start
from their ordinary membership and closure laws; they do not add further
uses of Grothendieck-universe closure.
-/

namespace Jech.Chapter01

open ConLeche ConLeche.SetTheory

universe u
variable {V : Type u} [SetTheory V]

/-!
## Membership as a natural-number comparison

A set $T$ is **transitive** if every member of $T$ is a subset of $T$.
Equivalently, whenever $x\in T$ and $y\in x$, we have $y\in T$. This is a
closure condition on one set. It must not be confused with transitivity of
an arbitrary binary relation, although the two ideas are related here.

For natural numbers we write $m<n$ to mean $m\in n$. At this point that is
a definition, not an assumption that membership already has all the
properties of a numerical order. The first exercises justify the properties
we need. In particular, there are two separate claims to establish:
$\omega$ is transitive, and each member of $\omega$ is transitive.
-/

/--
**Source:** Jech, Chapter 1, exercise preamble, p. 13.
**Definition.** A set is transitive when members of its members are themselves
members. **Rationale.** This expands Jech's condition that every member is a
subset. **Formalization.** The definition uses membership on the same `V`.
-/
def TransitiveSet (T : V) : Prop :=
  ∀ x y, x ∈ˢ T → y ∈ˢ x → y ∈ˢ T

/--
**Source:** Jech, Chapter 1, exercise preamble, p. 13.
**Definition.** The strict natural-number comparison is set membership.
**Rationale.** Von Neumann naturals are their sets of predecessors.
**Formalization.** This predicate is used with arguments in `omega`; it does
not introduce a global order on all sets.
-/
def naturalLt (n m : V) : Prop := n ∈ˢ m

/-!
### The first few examples

Starting at zero and repeatedly applying successor gives

$$0=\varnothing,\qquad 1=\{0\},\qquad
2=\{0,1\},\qquad 3=\{0,1,2\}.$$

For example, $2^+=2\cup\{2\}$ contains zero and one because they were already
in $2$, and it contains $2$ because that is the newly adjoined element.
The displayed equalities are identities of sets, not merely a correspondence
between sets and familiar numerals. Their verification uses the membership
laws for empty sets, singletons, pairs, and union. The declarations below
record those first identities explicitly.
-/

/--
**Source:** Jech, Chapter 1, exercise preamble, p. 13, numeral zero.
**Statement.** The set-coded numeral zero is the empty set.
**Proof.** This is the initial clause of the numeral recursion.
**Formalization.** Reuses ConLeche's `vnat`, rather than creating a second
natural-number representation.
-/
theorem vnat_zero : (vnat 0 : V) = empty := rfl

/--
**Source:** Jech, Chapter 1, exercise preamble, p. 13, numeral one.
**Statement.** The set-coded numeral one is the singleton of the empty set.
**Proof.** Its predecessor is empty, so adjoining that predecessor leaves
only the singleton. **Formalization.** Membership extensionality verifies
the displayed numeral convention.
-/
theorem vnat_one : (vnat 1 : V) = sing empty := by
  apply ext
  intro z
  change z ∈ˢ vsucc (empty : V) ↔ z ∈ˢ sing empty
  rw [mem_vsucc, mem_sing]
  exact ⟨fun h => h.elim (fun hz => (not_mem_empty z hz).elim) id, Or.inr⟩

/--
**Source:** Jech, Chapter 1, exercise preamble, p. 13, numeral two.
**Statement.** The set-coded numeral two consists of zero and one.
**Proof.** The successor of the singleton zero adjoins that singleton.
**Formalization.** Zero and one are written in their explicit set forms.
-/
theorem vnat_two : (vnat 2 : V) = upair empty (sing empty) := by
  apply ext
  intro z
  change z ∈ˢ vsucc (vnat 1 : V) ↔ z ∈ˢ upair empty (sing empty)
  rw [mem_vsucc, vnat_one, mem_sing, mem_upair]

/--
**Source:** Jech, Chapter 1, exercise preamble, p. 13, numeral three.
**Statement.** The set-coded numeral three is the union of the pair of zero
and one with the singleton containing two.
**Proof.** Expand its successor definition and the formula for two.
**Formalization.** This is the displayed three-element set, expressed using
the existing binary union and singleton constructors.
-/
theorem vnat_three : (vnat 3 : V) =
    binUnion (upair empty (sing empty)) (sing (upair empty (sing empty))) := by
  change vsucc (vnat 2 : V) = _
  rw [vnat_two]
  rfl

/-!
## Exercise 1.3: the natural numbers form a transitive set

**Statement.** If $X$ is inductive, prove that the set

$$Y=\{x\in X:x\subseteq X\}$$

is inductive. Deduce that $\omega$ is transitive and that every
$n\in\omega$ satisfies

$$n=\{m\in\omega:m<n\}.$$

Here $m<n$ means $m\in n$.

<details class="proof" markdown="1">
<summary>Solution</summary>

Let $X$ be inductive, and consider

$$Y=\{x\in X:x\subseteq X\}.$$

The empty set lies in $Y$: it lies in $X$, and it has no members that could
violate the subset condition. Suppose $n\in Y$. Inductiveness of $X$ gives
$n^+\in X$. To check that $n^+\subseteq X$, take a member $z$ of $n^+$.
Either $z\in n$, in which case $n\subseteq X$ puts $z$ in $X$, or $z=n$,
in which case $n\in X$ does the same. Thus $n^+\in Y$, so $Y$ is inductive.

Apply this observation with $X=\omega$. Leastness gives $\omega\subseteq Y$,
while the construction already gives $Y\subseteq\omega$. Every natural
number is therefore a subset of $\omega$. This is precisely transitivity
of $\omega$.

It follows that, for each $n\in\omega$,

$$n=\{m\in\omega:m<n\}.$$

Indeed, a member $m$ of $n$ is a natural number by transitivity of $\omega$,
and it satisfies $m<n$ by definition. Conversely, the condition $m<n$
already says $m\in n$. The additional bound $m\in\omega$ loses no elements.
This is the precise sense in which a natural number is the set of its
predecessors.

</details>
-/

/--
**Source:** Jech, Chapter 1, Exercise 1.3, p. 14.
**Statement.** In an inductive set, those members that are subsets of the
original set form an inductive set. **Proof.** The empty set is a subset;
a successor adds only its predecessor, already in the original set.
**Formalization.** The auxiliary set is the upstream separation construction.
**Axiom note.** Uses Separation and the inductive-set laws.
-/
theorem subset_members_inductive {X : V} (hX : Inductive X) :
    Inductive (sep X (fun x => x ⊆ˢ X)) := by
  constructor
  · exact mem_sep.mpr ⟨hX.1, empty_subset X⟩
  · intro n hn
    obtain ⟨hnX, hnsub⟩ := mem_sep.mp hn
    refine mem_sep.mpr ⟨hX.2 n hnX, ?_⟩
    intro z hz
    rcases mem_vsucc.mp hz with hz | hz
    · exact hnsub z hz
    · exact hz ▸ hnX

/--
**Source:** Jech, Chapter 1, Exercise 1.3, p. 14.
**Statement.** The set of natural numbers is transitive. **Proof.** Its
members that are subsets of it form an inductive subset, so leastness of
`omega` forces every natural to have that property.
**Formalization.** Uses the auxiliary set required by the exercise.
**Axiom note.** Uses the least-inductive-set consequence of Infinity.
-/
theorem omega_transitive : TransitiveSet (omega : V) := by
  intro x y hx hy
  have hx' := omega_subset_inductive (subset_members_inductive omega_inductive) x hx
  exact (mem_sep.mp hx').2 y hy

/--
**Source:** Jech, Chapter 1, Exercise 1.3, p. 14.
**Statement.** A natural number is exactly the set of natural numbers smaller
than it. **Proof.** Transitivity of `omega` puts each member of the given
natural in `omega`; the converse is membership itself.
**Formalization.** `naturalLt` is membership and the right side is separated
from `omega`. **Axiom note.** Uses the preceding transitivity theorem.
-/
theorem natural_eq_predecessors {n : V} (hn : n ∈ˢ (omega : V)) :
    n = sep omega (fun m => naturalLt m n) := by
  apply ext
  intro m
  constructor
  · intro hm
    exact mem_sep.mpr ⟨omega_transitive n m hn hm, hm⟩
  · intro hm
    exact (mem_sep.mp hm).2

/-!
## Exercise 1.4: every natural number is transitive

Transitivity of $\omega$ says that its members contain only natural numbers.
We now prove the separate local statement that each natural number is itself
closed under taking members of members.

**Statement.** If $X$ is inductive, prove that

$$\{x\in X:x\text{ is transitive}\}$$

is inductive. Conclude that every $n\in\omega$ is transitive: whenever
$x\in n$ and $y\in x$, we have $y\in n$.

<details class="proof" markdown="1">
<summary>Solution</summary>

The empty set is transitive because there is no member to test. Suppose
$n$ is transitive. If $x\in n^+$ and $y\in x$, there are two possibilities.
If $x\in n$, transitivity of $n$ gives $y\in n\subseteq n^+$. If $x=n$,
the assumption $y\in x$ directly gives $y\in n\subseteq n^+$. Hence $n^+$
is transitive as well.

For any inductive $X$, its transitive members consequently form an inductive
subset: zero satisfies the property, and successor preserves it. In
particular, the transitive members of $\omega$ form an inductive set.
Leastness now forces every natural number to belong to that subset.
We shall use this fact when moving from $s\in t\in n$ to $s\in n$.

</details>
-/

/--
**Source:** Jech, Chapter 1, Exercise 1.4, p. 14, base case.
**Statement.** The empty set is transitive. **Proof.** It has no members.
**Formalization.** Uses the characteristic law of the upstream empty set.
**Axiom note.** Inherits only its documented construction boundary.
-/
theorem empty_transitive : TransitiveSet (empty : V) := by
  intro x y hx
  exact (not_mem_empty x hx).elim

/--
**Source:** Jech, Chapter 1, Exercise 1.4, p. 14, successor step.
**Statement.** The successor of a transitive set is transitive.
**Proof.** A member of the successor is either a member of the original set
or the original set itself; in both cases its members lie in the successor.
**Formalization.** Uses the von Neumann successor's membership law.
-/
theorem transitive_vsucc {n : V} (hn : TransitiveSet n) :
    TransitiveSet (vsucc n) := by
  intro x y hx hy
  rcases mem_vsucc.mp hx with hx | hx
  · exact mem_vsucc.mpr (Or.inl (hn x y hx hy))
  · subst x
    exact mem_vsucc.mpr (Or.inl hy)

/--
**Source:** Jech, Chapter 1, Exercise 1.4, p. 14.
**Statement.** The transitive members of an inductive set form an inductive
set. **Proof.** Transitivity holds at zero and is preserved by successor.
**Formalization.** Proves the specified separated-set assertion directly.
**Axiom note.** Uses Separation and inductiveness.
-/
theorem transitive_members_inductive {X : V} (hX : Inductive X) :
    Inductive (sep X TransitiveSet) := by
  constructor
  · exact mem_sep.mpr ⟨hX.1, empty_transitive⟩
  · intro n hn
    obtain ⟨hnX, hnt⟩ := mem_sep.mp hn
    exact mem_sep.mpr ⟨hX.2 n hnX, transitive_vsucc hnt⟩

/--
**Source:** Jech, Chapter 1, Exercise 1.4, p. 14.
**Statement.** Every natural number is transitive. **Proof.** Leastness of
`omega` applies to its inductive subset of transitive members.
**Formalization.** Keeps the exercise's auxiliary construction visible.
**Axiom note.** Uses the inductive-set bridge and Separation.
-/
theorem natural_transitive {n : V} (hn : n ∈ˢ (omega : V)) :
    TransitiveSet n :=
  (mem_sep.mp (omega_subset_inductive
    (transitive_members_inductive omega_inductive) n hn)).2

/-!
## Exercise 1.5: a natural number is different from its successor

**Statement.** If $X$ is inductive, prove that

$$\{x\in X:x\text{ is transitive and }x\notin x\}$$

is inductive. Deduce, for every $n\in\omega$, both $n\notin n$ and
$n\ne n^+$, where $n^+=n\cup\{n\}$.

<details class="proof" markdown="1">
<summary>Solution</summary>

To prove that no natural number belongs to itself, retain transitivity in
the induction hypothesis. Consider the members $x$ of an inductive set
that satisfy both conditions

$$x\text{ is transitive},\qquad x\notin x.$$

Zero satisfies both. For the successor step, assume that $n$ has both
properties and put $s=n^+$. We already know that $s$ is transitive. Suppose,
for a contradiction, that $s\in s$. The definition of successor says either
$s\in n$ or $s=n$. In the first case, $n\in s$ together with transitivity
of $n$ yields $n\in n$. In the second case, the same fact $n\in s$ yields
$n\in n$ simply by equality. Both contradict the induction hypothesis.

Thus the specified subset is inductive. Applying leastness inside $\omega$
proves $n\notin n$ for every natural $n$. Since $n\in n^+$ always holds,
equality $n=n^+$ would contradict this result. Each natural is therefore
properly included in its successor.

</details>

This proof uses the finite construction of the naturals. Although the
ambient theory has Regularity, invoking it here would bypass the mechanism
that this exercise asks us to establish.
-/

private theorem successor_not_self {n : V}
    (ht : TransitiveSet n) (hn : ¬ n ∈ˢ n) : ¬ vsucc n ∈ˢ vsucc n := by
  intro h
  rcases mem_vsucc.mp h with h | h
  · exact hn (ht (vsucc n) n h (self_mem_vsucc n))
  · have hs := self_mem_vsucc n
    rw [h] at hs
    exact hn hs

/--
**Source:** Jech, Chapter 1, Exercise 1.5, p. 14.
**Statement.** In an inductive set, the transitive members not belonging to
themselves form an inductive set. **Proof.** If a successor belonged to
itself, transitivity of its predecessor would force that predecessor to
belong to itself. **Formalization.** The step uses no Regularity theorem.
**Axiom note.** Uses Separation and the inductive-set laws.
-/
theorem transitive_nonself_members_inductive {X : V} (hX : Inductive X) :
    Inductive (sep X (fun x => TransitiveSet x ∧ ¬ x ∈ˢ x)) := by
  constructor
  · exact mem_sep.mpr ⟨hX.1, empty_transitive, not_mem_empty empty⟩
  · intro n hn
    obtain ⟨hnX, hnt, hnnot⟩ := mem_sep.mp hn
    exact mem_sep.mpr ⟨hX.2 n hnX, transitive_vsucc hnt,
      successor_not_self hnt hnnot⟩

/--
**Source:** Jech, Chapter 1, Exercise 1.5, p. 14.
**Statement.** No natural number belongs to itself. **Proof.** Apply
leastness to the inductive subset just constructed.
**Formalization.** Does not invoke the global `not_mem_self` lemma.
**Axiom note.** The argument after the bootstrap is inductive.
-/
theorem natural_not_mem_self {n : V} (hn : n ∈ˢ (omega : V)) : ¬ n ∈ˢ n :=
  (mem_sep.mp (omega_subset_inductive
    (transitive_nonself_members_inductive omega_inductive) n hn)).2.2

/--
**Source:** Jech, Chapter 1, Exercise 1.5, p. 14.
**Statement.** A natural number is different from its successor.
**Proof.** It belongs to its successor and cannot belong to itself.
**Formalization.** Uses the preceding natural-number result.
**Axiom note.** No new foundation principle is used.
-/
theorem natural_ne_vsucc {n : V} (hn : n ∈ˢ (omega : V)) : n ≠ vsucc n := by
  intro h
  have hs := self_mem_vsucc n
  rw [← h] at hs
  exact natural_not_mem_self hn hs

/-!
## Exercise 1.6: membership-minimal elements below a natural

A member $t$ of a set $Z$ is **membership-minimal** when no member of $Z$
belongs to $t$. In symbols,

$$t\in Z\quad\text{and}\quad
\text{there is no }s\in Z\text{ with }s\in t.$$

This says there is no smaller member in the membership sense. It does not,
by itself, say that $t$ is below every other member. We do not silently
replace “minimal” by “least.”

**Statement.** Let $X$ be inductive. Prove that

$$Y=\{x\in X:x\text{ is transitive and every nonempty }Z\subseteq x
\text{ has a membership-minimal element}\}$$

is inductive. Thus the element supplied for such a $Z$ must belong to $Z$
and have no member that belongs to $Z$. As a consequence, every nonempty
subset of every $n\in\omega$ has a membership-minimal element.

<details class="proof" markdown="1">
<summary>Solution</summary>

For a set $n$, consider the property that every nonempty subset of $n$ has
such a minimal member. The empty set has this property vacuously: it has
no nonempty subset. We show that the property passes to successor when $n$
is also transitive.

Let $Z$ be a nonempty subset of $n^+$, and examine $Z\cap n$. If this
intersection is nonempty, the property of $n$ supplies a membership-minimal
$t$ in it. We claim that $t$ is minimal in all of $Z$. If $s\in Z$ and
$s\in t$, then $t\in n$ and transitivity of $n$ give $s\in n$. Hence
$s\in Z\cap n$, contrary to the minimality of $t$ there.

If $Z\cap n$ is empty, every member of $Z\subseteq n\cup\{n\}$ must equal
$n$. Nonemptiness therefore gives $n\in Z$. The emptiness of the intersection
says exactly that no member of $Z$ belongs to $n$, so $n$ is minimal in $Z$.
These alternatives exhaust the possibilities.

It follows that the transitive members of any inductive set having this
subset-minimum property form an inductive set. Applying leastness to the
corresponding subset of $\omega$ proves that every natural number has the
property. Keeping transitivity in the auxiliary predicate is what makes
a minimum found in an intersection remain minimal in the larger subset.

</details>
-/

/--
**Source:** Jech, Chapter 1, Exercise 1.6, p. 14.
**Definition.** A member of a set is membership-minimal when none of the
set's members belongs to it. **Rationale.** This is the exercise's definition,
with membership in the original set included.
**Formalization.** This is a predicate on two elements of `V`.
-/
def MembershipMinimal (t X : V) : Prop :=
  t ∈ˢ X ∧ ∀ s, s ∈ˢ X → ¬ s ∈ˢ t

/--
**Source:** Jech, Chapter 1, Exercise 1.6, p. 14.
**Definition.** A set has the subset-minimum property when every nonempty
subset has a membership-minimal member. **Rationale.** This is the second
property used in the exercise's inductive subset.
**Formalization.** Subsets and their witnesses remain set-coded in `V`.
-/
def SubsetMinima (S : V) : Prop :=
  ∀ X : V, X ⊆ˢ S → (∃ t, t ∈ˢ X) → ∃ t, MembershipMinimal t X

private theorem empty_subsetMinima : SubsetMinima (empty : V) := by
  intro X hX hne
  obtain ⟨t, ht⟩ := hne
  exact (not_mem_empty t (hX t ht)).elim

private theorem minimum_below_member {n X : V}
    (ht : TransitiveSet n) (hm : SubsetMinima n) (hnX : n ∈ˢ X) :
    ∃ t, MembershipMinimal t X := by
  classical
  by_cases hbelow : ∃ z, z ∈ˢ X ∧ z ∈ˢ n
  · let Y := sep X (fun z => z ∈ˢ n)
    have hYn : Y ⊆ˢ n := fun z hz => (mem_sep.mp hz).2
    have hYne : ∃ z, z ∈ˢ Y := by
      obtain ⟨z, hzX, hzn⟩ := hbelow
      exact ⟨z, mem_sep.mpr ⟨hzX, hzn⟩⟩
    obtain ⟨t, htY, hmin⟩ := hm Y hYn hYne
    have htX := (mem_sep.mp htY).1
    have htn := (mem_sep.mp htY).2
    refine ⟨t, htX, ?_⟩
    intro s hsX hst
    exact hmin s (mem_sep.mpr ⟨hsX, ht t s htn hst⟩) hst
  · refine ⟨n, hnX, ?_⟩
    intro s hsX hsn
    exact hbelow ⟨s, hsX, hsn⟩

private theorem successor_subsetMinima {n : V}
    (ht : TransitiveSet n) (hm : SubsetMinima n) : SubsetMinima (vsucc n) := by
  classical
  intro X hX hne
  by_cases hbelow : ∃ z, z ∈ˢ X ∧ z ∈ˢ n
  · let Y := sep X (fun z => z ∈ˢ n)
    have hYn : Y ⊆ˢ n := fun z hz => (mem_sep.mp hz).2
    have hYne : ∃ z, z ∈ˢ Y := by
      obtain ⟨z, hzX, hzn⟩ := hbelow
      exact ⟨z, mem_sep.mpr ⟨hzX, hzn⟩⟩
    obtain ⟨t, htY, hmin⟩ := hm Y hYn hYne
    refine ⟨t, (mem_sep.mp htY).1, ?_⟩
    intro s hsX hst
    exact hmin s
      (mem_sep.mpr ⟨hsX, ht t s (mem_sep.mp htY).2 hst⟩) hst
  · obtain ⟨t, htX⟩ := hne
    have htn : t = n := by
      rcases mem_vsucc.mp (hX t htX) with htn | htn
      · exact (hbelow ⟨t, htX, htn⟩).elim
      · exact htn
    subst t
    exact minimum_below_member ht hm htX

/--
**Source:** Jech, Chapter 1, Exercise 1.6, p. 14.
**Statement.** The transitive members of an inductive set whose nonempty
subsets have membership-minima form an inductive set.
**Proof.** In a subset of a successor, take a minimum in its intersection
with the predecessor if that intersection is inhabited; otherwise the
predecessor is the only possible member.
**Formalization.** The intersection is separation. **Axiom note.** Uses the
inductive construction, not global Regularity.
-/
theorem minima_members_inductive {X : V} (hX : Inductive X) :
    Inductive (sep X (fun x => TransitiveSet x ∧ SubsetMinima x)) := by
  constructor
  · exact mem_sep.mpr ⟨hX.1, empty_transitive, empty_subsetMinima⟩
  · intro n hn
    obtain ⟨hnX, hnt, hnm⟩ := mem_sep.mp hn
    exact mem_sep.mpr ⟨hX.2 n hnX, transitive_vsucc hnt,
      successor_subsetMinima hnt hnm⟩

/--
**Source:** Jech, Chapter 1, Exercises 1.6–1.7, p. 14.
**Statement.** Every nonempty subset of a natural number has a
membership-minimum. **Proof.** Leastness of `omega` applies to the auxiliary
inductive subset of Exercise 1.6.
**Formalization.** Exposes its subset-minimum component for reuse.
**Axiom note.** No direct Regularity invocation is used.
-/
theorem natural_subsetMinima {n : V} (hn : n ∈ˢ (omega : V)) : SubsetMinima n :=
  (mem_sep.mp (omega_subset_inductive
    (minima_members_inductive omega_inductive) n hn)).2.2

/-!
## Exercise 1.7: a membership-minimal element in a nonempty subset of the naturals

**Statement.** For every nonempty set $X\subseteq\omega$, prove that
there is a $t\in X$ such that no $s\in X$ satisfies $s\in t$. In other
words, every nonempty subset of $\omega$ has a membership-minimal element.

<details class="proof" markdown="1">
<summary>Solution</summary>

Now let $X\subseteq\omega$ be nonempty. It need not be a subset of any one
natural number; $X$ could be all of $\omega$. Nevertheless choose one
$n\in X$ and inspect $X\cap n$.

If that intersection is empty, no member of $X$ belongs to $n$, so $n$
is already membership-minimal in $X$. Otherwise Exercise 1.6 supplies a
minimal $t$ in $X\cap n$. Were some $s\in X$ to belong to $t$, transitivity
of the natural number $n$ would force $s\in n$. Then $s$ would belong to
$X\cap n$, contradicting the choice of $t$.

Thus every nonempty subset of $\omega$ has a membership-minimal member.
The argument requires only one initially chosen member of $X$; it does not
choose elements simultaneously from a family. Nor does it assume that $X$
is finite. Its usefulness comes from reducing the search below one element
to a property already established for that natural number.

</details>
-/

/--
**Source:** Jech, Chapter 1, Exercise 1.7, p. 14.
**Statement.** Every nonempty subset of the natural numbers has a
membership-minimal member. **Proof.** Choose one natural in the subset and
look below it; a minimum there is also a minimum of the whole subset, or
the chosen natural already is a minimum.
**Formalization.** Follows the book's intersection hint.
**Axiom note.** Uses Exercises 1.4 and 1.6 rather than global Regularity.
-/
theorem omega_subset_has_minimal {X : V} (hX : X ⊆ˢ (omega : V))
    (hne : ∃ n, n ∈ˢ X) : ∃ n, MembershipMinimal n X := by
  obtain ⟨n, hnX⟩ := hne
  have hn := hX n hnX
  exact minimum_below_member (natural_transitive hn) (natural_subsetMinima hn) hnX

/-!
## Exercise 1.8: every nonzero natural has a predecessor

**Statement.** If $X$ is inductive, prove that

$$\{x\in X:x=\varnothing\text{ or }x=y\cup\{y\}\text{ for some set }y\}$$

is inductive. Deduce that if $n\in\omega$ and $n\ne0$, there exists
$m\in\omega$ with $n=m^+=m\cup\{m\}$. The predecessor in the auxiliary
set's definition is initially unrestricted; the conclusion must make it
a natural number.

<details class="proof" markdown="1">
<summary>Solution</summary>

For an inductive set $X$, separate those members that are either empty or
successors of some set. This subset is inductive for a direct reason:
zero satisfies the first alternative, and the successor of any member
satisfies the second. Applied inside $\omega$, leastness shows that every
natural is zero or a successor.

There is one further point to check. The separated predicate initially
allows the predecessor to be an arbitrary set. If $n=m^+$ and $n\in\omega$,
then $m\in n$ by the successor definition. Transitivity of $\omega$ therefore
gives $m\in\omega$. Consequently a nonzero natural is the successor of a
natural, not merely the successor of an unspecified set. The formal statement
retains both the successor equality and the predecessor's membership in
$\omega$.

</details>
-/

/--
**Source:** Jech, Chapter 1, Exercise 1.8, p. 14.
**Statement.** Members of an inductive set that are zero or successors form
an inductive set. **Proof.** Zero has the first property and every successor
has the second. **Formalization.** The witness in the successor alternative
is initially an arbitrary element of `V`, as in the exercise.
**Axiom note.** Uses Separation.
-/
theorem zero_or_successor_members_inductive {X : V} (hX : Inductive X) :
    Inductive (sep X (fun x => x = empty ∨ ∃ y, x = vsucc y)) := by
  constructor
  · exact mem_sep.mpr ⟨hX.1, Or.inl rfl⟩
  · intro n hn
    exact mem_sep.mpr ⟨hX.2 n (mem_sep.mp hn).1, Or.inr ⟨n, rfl⟩⟩

/--
**Source:** Jech, Chapter 1, Exercise 1.8, p. 14.
**Statement.** Every nonzero natural is the successor of a natural.
**Proof.** Leastness first gives an arbitrary predecessor; it belongs to
the given natural, so transitivity of `omega` makes it a natural too.
**Formalization.** Includes the predecessor's membership in `omega`.
**Axiom note.** Uses Exercises 1.3 and the auxiliary inductive subset.
-/
theorem natural_is_successor {n : V} (hn : n ∈ˢ (omega : V))
    (hne : n ≠ empty) : ∃ m, m ∈ˢ (omega : V) ∧ n = vsucc m := by
  have h := (mem_sep.mp (omega_subset_inductive
    (zero_or_successor_members_inductive omega_inductive) n hn)).2
  rcases h with h | ⟨m, hm⟩
  · exact (hne h).elim
  · refine ⟨m, ?_, hm⟩
    exact omega_transitive n m hn (hm.symm ▸ self_mem_vsucc m)

/-!
## Exercise 1.9: induction

**Statement.** Let $A\subseteq\omega$. Assume that $0\in A$ and that
$n^+\in A$ whenever $n\in A$. Prove that $A=\omega$.

**Predicate form.** If a property $P$ holds of zero and, for every
$n\in\omega$, $P(n)$ implies $P(n^+)$, then $P(n)$ holds for every
$n\in\omega$.

<details class="proof" markdown="1">
<summary>Solution</summary>

Suppose $A\subseteq\omega$, zero belongs to $A$, and $n^+\in A$ whenever
$n\in A$. These last two conditions say exactly that $A$ is inductive.
Leastness gives $\omega\subseteq A$, and the assumed reverse inclusion
then yields $A=\omega$.

This also explains induction for a property $P$. Separate

$$A=\{n\in\omega:P(n)\}.$$

If $P(0)$ holds and $P(n)$ implies $P(n^+)$ for natural $n$, this separated
set is inductive. The preceding argument says that every natural lies in
$A$, which means that every natural satisfies $P$.

</details>

There is no circularity in using leastness throughout the previous
exercises and only now naming the induction principle. Leastness came from
the construction of $\omega$ as the elements common to all inductive sets.
The earlier exercises supplied specific inductive subsets; this result
packages that pattern for arbitrary properties. The base case and the
successor step remain genuine obligations, and the successor step need
only be proved for natural predecessors.
-/

/--
**Source:** Jech, Chapter 1, Exercise 1.9 (Induction), p. 14.
**Statement.** An inductive subset of the natural numbers equals the set
of all natural numbers. **Proof.** Leastness gives the reverse inclusion.
**Formalization.** The hypotheses spell out the base and successor clauses.
**Axiom note.** Uses the least-inductive-set bridge.
-/
theorem inductive_subset_omega_eq {A : V} (hA : A ⊆ˢ (omega : V))
    (hzero : (empty : V) ∈ˢ A)
    (hsucc : ∀ n, n ∈ˢ A → vsucc n ∈ˢ A) : A = omega :=
  Subset.antisymm hA (omega_subset_inductive ⟨hzero, hsucc⟩)

/--
**Source:** Jech, Chapter 1, Exercise 1.9 (Induction), p. 14, predicate form.
**Statement.** A property of sets holds of every natural if it holds of zero
and passes from natural predecessors to their successors.
**Proof.** Separate the naturals satisfying the property and apply leastness.
**Formalization.** The predicate is an external Lean predicate, not syntax
for an object-language formula. **Axiom note.** Uses Separation and Infinity.
-/
theorem natural_induction (P : V → Prop) (hzero : P empty)
    (hsucc : ∀ n, n ∈ˢ (omega : V) → P n → P (vsucc n))
    {n : V} (hn : n ∈ˢ (omega : V)) : P n := by
  have hI : Inductive (sep (omega : V) P) := by
    constructor
    · exact mem_sep.mpr ⟨empty_mem_omega, hzero⟩
    · intro m hm
      obtain ⟨hmw, hmP⟩ := mem_sep.mp hm
      exact mem_sep.mpr ⟨vsucc_mem_omega hmw, hsucc m hmw hmP⟩
  exact (mem_sep.mp (omega_subset_inductive hI n hn)).2

/-!
## A definition of finiteness using only subsets

The next exercises compare natural numbers with a notion of finiteness that
does not use numbers in its definition. A set $S$ is **Tarski finite** if
every nonempty family $\mathcal F\subseteq\mathcal P(S)$ has an
inclusion-maximal member. Thus some $t\in\mathcal F$ must satisfy

$$u\in\mathcal F\text{ and }t\subseteq u\quad\Longrightarrow\quad t=u.$$

Maximality is relative to the chosen family. It does not require the member
to be $S$, and it does not require one member to contain all the others.
For instance, a family consisting of two distinct singletons has two maximal
members and no greatest member. The family is required to be nonempty,
because an empty family has no member to choose.

**Proposition.** The empty set is Tarski finite.

<details class="proof" markdown="1">
<summary>Proof</summary>

Every subset of it is empty, so any member
of a nonempty family of its subsets is automatically maximal.

</details>

To reach all
natural numbers by induction, the main task is to prove that adjoining one
element preserves this property.
-/

/--
**Source:** Jech, Chapter 1, exercise preamble before Exercise 1.10, p. 14.
**Definition.** A set is Tarski finite when each nonempty set-coded family
of its subsets has an inclusion-maximal member.
**Rationale.** This is Jech's finiteness definition that does not mention
natural numbers. **Formalization.** Maximality says that any larger member
of the family is equal to the chosen member.
-/
def TFinite (S : V) : Prop :=
  ∀ X : V, X ⊆ˢ power S → (∃ t, t ∈ˢ X) →
    ∃ t, t ∈ˢ X ∧ ∀ u, u ∈ˢ X → t ⊆ˢ u → t = u

/--
**Source:** Jech, Chapter 1, Exercise 1.10, p. 14, zero case.
**Statement.** The empty set is Tarski finite. **Proof.** Every member of a
family of subsets of the empty set is itself empty, so every member is
maximal. **Formalization.** Nonemptiness is represented by a member witness.
**Axiom note.** Uses Extensionality and the empty-set law.
-/
theorem tFinite_empty : TFinite (empty : V) := by
  intro X hX hne
  obtain ⟨t, ht⟩ := hne
  refine ⟨t, ht, ?_⟩
  intro u hu _
  have ht0 : t = empty := eq_empty (fun z hz =>
    not_mem_empty z (mem_power.mp (hX t ht) z hz))
  have hu0 : u = empty := eq_empty (fun z hz =>
    not_mem_empty z (mem_power.mp (hX u hu) z hz))
  exact ht0.trans hu0.symm

/-!
### Adjoining one element

**Proposition.** Assume $S$ is Tarski finite and fix any set $a$. We prove that
$S\cup\{a\}$ is Tarski finite; no assumption that $a$ is new is needed.

<details class="proof" markdown="1">
<summary>Proof</summary>

Let $\mathcal F$ be a nonempty family of subsets of $S\cup\{a\}$.
For each $u\in\mathcal F$, delete $a$ and write

$$D(u)=u\setminus\{a\}.$$

Every $D(u)$ is a subset of $S$. The family of these deleted sets is
nonempty and is a set: it can be separated from $\mathcal P(S)$ using
the condition of having the form $D(u)$ for some $u\in\mathcal F$.
Tarski finiteness of $S$ supplies a maximal deleted set $y$.

Choose a member $t$ of the original family with $D(t)=y$, giving preference
to a member that contains $a$ if any such member exists. This is a choice
between two existential cases for one fixed $y$, not a choice function on
all the deleted subsets.

We claim that $t$ is maximal in $\mathcal F$. Suppose $t\subseteq u$ with
$u\in\mathcal F$. Deleting $a$ preserves inclusion, so
$y=D(t)\subseteq D(u)$. Maximality of $y$ forces $D(u)=D(t)$. Thus $u$ and
$t$ can differ only in whether they contain $a$. If $u$ contains $a$, our
preference rule ensures that $t$ contains it too: either we chose such a
representative, or none existed, in which case $u$ would be impossible.
All members of $u$ therefore belong to $t$. Together with $t\subseteq u$,
this proves equality and establishes the required maximality.

</details>
-/

/--
**Source:** Jech, Chapter 1, Exercise 1.10, p. 14, adjoining-one-element lemma.
**Statement.** Adjoining one element to a Tarski finite set preserves
Tarski finiteness. **Proof.** Delete the new element from each member of a
nonempty family and choose a maximal resulting subset of the old set.
Among the corresponding original members choose one containing the new
element if one exists; that member is maximal in the original family.
**Formalization.** The family of deleted subsets is separated from the old
power set, so no new image construction or global choice function is used.
**Axiom note.** Uses Separation, Power Set, and classical case distinction.
-/
theorem tFinite_adjoin {S : V} (hS : TFinite S) (a : V) :
    TFinite (binUnion S (sing a)) := by
  classical
  intro X hX hne
  let d : V → V := fun x => sep x (fun z => z ≠ a)
  have hdsub : ∀ x, x ∈ˢ X → d x ⊆ˢ S := by
    intro x hx z hz
    obtain ⟨hzx, hza⟩ := mem_sep.mp hz
    have hzS := mem_power.mp (hX x hx) z hzx
    rcases mem_binUnion.mp hzS with hzS | hza'
    · exact hzS
    · exact (hza (mem_sing.mp hza')).elim
  let Y := sep (power S) (fun y => ∃ x, x ∈ˢ X ∧ y = d x)
  have hdY : ∀ x, x ∈ˢ X → d x ∈ˢ Y := by
    intro x hx
    exact mem_sep.mpr ⟨mem_power.mpr (hdsub x hx), x, hx, rfl⟩
  have hYsub : Y ⊆ˢ power S := sep_subset
  have hYne : ∃ y, y ∈ˢ Y := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨d x, hdY x hx⟩
  obtain ⟨y, hy, hmax⟩ := hS Y hYsub hYne
  obtain ⟨x, hx, hyx⟩ := (mem_sep.mp hy).2
  have hchoose : ∃ t, t ∈ˢ X ∧ d t = y ∧
      (∀ u, u ∈ˢ X → d u = y → a ∈ˢ u → a ∈ˢ t) := by
    by_cases ha : ∃ t, t ∈ˢ X ∧ d t = y ∧ a ∈ˢ t
    · obtain ⟨t, ht, hdt, hat⟩ := ha
      exact ⟨t, ht, hdt, fun _ _ _ _ => hat⟩
    · refine ⟨x, hx, hyx.symm, ?_⟩
      intro u hu hdu hau
      exact (ha ⟨u, hu, hdu, hau⟩).elim
  obtain ⟨t, ht, hdt, hat⟩ := hchoose
  refine ⟨t, ht, ?_⟩
  intro u hu htu
  have hyd : y ⊆ˢ d u := by
    intro z hz
    rw [← hdt] at hz
    obtain ⟨hzt, hza⟩ := mem_sep.mp hz
    exact mem_sep.mpr ⟨htu z hzt, hza⟩
  have hydu : y = d u := hmax (d u) (hdY u hu) hyd
  apply Subset.antisymm htu
  intro z hzu
  by_cases hza : z = a
  · subst z
    exact hat u hu hydu.symm hzu
  · have hzdu : z ∈ˢ d u := mem_sep.mpr ⟨hzu, hza⟩
    rw [← hydu, ← hdt] at hzdu
    exact (mem_sep.mp hzdu).1

/-!
## Exercise 1.10: every natural number is Tarski finite

**Statement.** Every natural number $n\in\omega$ is Tarski finite:
every nonempty family $\mathcal F\subseteq\mathcal P(n)$ has an
inclusion-maximal member.

<details class="proof" markdown="1">
<summary>Solution</summary>

Zero is Tarski finite, and a successor adjoins its predecessor as one new
member. The adjoining-element theorem and induction therefore show that
every $n\in\omega$ is Tarski finite. This proof concerns all families of
subsets of $n$, not merely families obtained by a particular enumeration.

</details>
-/

/--
**Source:** Jech, Chapter 1, Exercise 1.10, p. 14.
**Statement.** Every natural number is Tarski finite.
**Proof.** The empty set is Tarski finite, and a successor adjoins one
element to its predecessor; apply induction on the set of naturals.
**Formalization.** Uses the set-coded induction principle of Exercise 1.9.
**Axiom note.** No well-ordering theorem or Axiom of Choice is used.
-/
theorem tFinite_of_mem_omega {n : V} (hn : n ∈ˢ (omega : V)) : TFinite n :=
  natural_induction TFinite tFinite_empty
    (fun n _ ih => tFinite_adjoin ih n) hn

/-!
## Exercise 1.11: the natural numbers are Tarski infinite

**Statement.** Prove that $\omega$ is Tarski infinite. More explicitly,
show that $\omega\subseteq\mathcal P(\omega)$ and that this nonempty family
of subsets of $\omega$ has no inclusion-maximal member: for every
$n\in\omega$ there is an $m\in\omega$ with $n\subseteq m$ and $n\ne m$.

<details class="proof" markdown="1">
<summary>Solution</summary>

The set $\omega$ itself behaves differently. Transitivity of $\omega$ gives

$$\omega\subseteq\mathcal P(\omega),$$

so the natural numbers form a family of subsets of $\omega$. This family
is nonempty because it contains zero. It has no inclusion-maximal member:
for each $n\in\omega$, its successor also belongs to $\omega$, contains
$n$ as a subset, and is different from $n$ by Exercise 1.5.

If $\omega$ were Tarski finite, this particular family would have a maximal
member, a contradiction. Hence $\omega$ is Tarski infinite.

</details>

The next section
compares this subset-based notion with ordinary finiteness, defined by a
bijection with a natural number. That comparison will also show that
$\omega$ is infinite in the ordinary sense.
-/

/--
**Source:** Jech, Chapter 1, Exercise 1.11, p. 14.
**Statement.** Every natural number is a subset of the natural numbers,
so `omega` is a family of subsets of itself.
**Proof.** Use transitivity of `omega` and the power-set membership law.
**Formalization.** States the inclusion used by the exercise explicitly.
**Axiom note.** Uses Exercise 1.3 and Power Set.
-/
theorem omega_subset_power_omega : (omega : V) ⊆ˢ power omega := by
  intro n hn
  exact mem_power.mpr (fun m hm => omega_transitive n m hn hm)

/--
**Source:** Jech, Chapter 1, Exercise 1.11, p. 14.
**Statement.** The natural numbers, viewed as a family of subsets of
`omega`, have no inclusion-maximal member.
**Proof.** Each natural is properly included in its successor.
**Formalization.** Gives a larger member together with inclusion and
inequality. **Axiom note.** Uses Exercises 1.5 and the successor law.
-/
theorem omega_has_no_subset_maximum {n : V} (hn : n ∈ˢ (omega : V)) :
    ∃ m, m ∈ˢ (omega : V) ∧ n ⊆ˢ m ∧ n ≠ m :=
  ⟨vsucc n, vsucc_mem_omega hn, fun _ hz => mem_vsucc.mpr (Or.inl hz),
    natural_ne_vsucc hn⟩

/--
**Source:** Jech, Chapter 1, Exercise 1.11, p. 14.
**Statement.** The set of natural numbers is not Tarski finite.
**Proof.** Its nonempty family of natural-number subsets has no maximal
member, since every natural has a strictly larger successor.
**Formalization.** Uses `omega` itself as the offending family.
**Axiom note.** Uses Infinity and Exercises 1.3 and 1.5.
-/
theorem omega_not_tFinite : ¬ TFinite (omega : V) := by
  intro h
  obtain ⟨n, hn, hmax⟩ := h omega omega_subset_power_omega
    ⟨empty, empty_mem_omega⟩
  obtain ⟨m, hm, hnm, hne⟩ := omega_has_no_subset_maximum hn
  exact hne (hmax m hm hnm)

end Jech.Chapter01
