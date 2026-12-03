import Jech.Foundations.Core

/-!
## Equality is determined by membership

The first working rule is extensionality: two sets are equal exactly when
they have the same members. To prove $A=B$, we usually take an arbitrary
$z$ and prove both implications between $z\in A$ and $z\in B$. This is
often easier than manipulating the names of the sets. It also explains
why a membership specification gives at most one set.

Equality, membership, and inclusion have different meanings. The equation
$a=b$ identifies two objects. The assertion $a\in B$ makes $a$ one of the
members of $B$. The assertion $A\subseteq B$ says that every member of $A$
is a member of $B$. In particular, $A\subseteq A$ always holds; nothing
here says that $A\in A$ holds. We use $\subseteq$ consistently for
non-strict inclusion, including where the printed book uses $\subset$.

### Collecting specified objects

Pairing supplies a set whose members are exactly $a$ and $b$:

$$x\in\{a,b\}\quad\Longleftrightarrow\quad x=a\ \text{or}\ x=b.$$

Extensionality makes this set unique. Its notation records its members,
not an order: $\{a,b\}=\{b,a\}$. Repetition is immaterial as well. Setting
$b=a$ gives the singleton $\{a\}$, whose only member is $a$. The singleton
is an object in its own right; using braces is an operation, not another
way of writing its argument.

These small sets let us encode structures that are not visibly sets at
first. The first important example is an ordered pair.
-/

universe u
namespace Jech.Chapter01
open ConLeche ConLeche.SetTheory
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech p.6, Extensionality.
**Statement:** Two sets are equal exactly when their members coincide.
**Proof idea:** Use extensionality in one direction and substitution in the other.
**Formalization:** This restates the native class field without changing the universe. -/
theorem set_ext_iff {a b : V} : a = b ↔ ∀ z, z ∈ˢ a ↔ z ∈ˢ b :=
  ⟨fun h => h ▸ fun _ => Iff.rfl, SetTheory.ext⟩

/-- **Source:** Jech pp.6–7, Pairing.
**Statement:** The unordered pair is the unique set containing exactly the two given sets.
**Proof idea:** The primitive pair has the required members; extensionality gives uniqueness.
**Formalization:** Uses the exact upstream `upair`. -/
theorem pairing_unique (a b : V) :
    ∃ c : V, (∀ x, x ∈ˢ c ↔ x = a ∨ x = b) ∧
      ∀ d, (∀ x, x ∈ˢ d ↔ x = a ∨ x = b) → d = c :=
  ⟨upair a b, fun _ => mem_upair, fun _ h => SetTheory.ext fun z => (h z).trans mem_upair.symm⟩

/-- **Source:** Jech p.7, Pairing.
**Statement:** Interchanging the two entries does not change an unordered pair.
**Proof idea:** Membership is the disjunction of the two equalities.
**Formalization:** No Regularity or universe-chain law enters this proof. -/
theorem upair_comm (a b : V) : upair a b = upair b a := by
  apply SetTheory.ext
  intro z
  rw [mem_upair, mem_upair]
  exact Or.comm

/-!
## Remembering the order of two coordinates

An unordered pair cannot distinguish the first coordinate from the
second. We therefore represent the ordered pair by the Kuratowski set

$$\langle a,b\rangle=\bigl\{\{a\},\{a,b\}\bigr\}.$$

For orientation, $\langle a,a\rangle=\{\{a\}\}$ has just one member.
This case of repeated coordinates is included in the following exercise.
The asserted injectivity is the property that later arguments about
relations and functions will use.

### Exercise 1.1: recovering both coordinates

**Statement.** Prove that for any sets $a,b,c,d$,

$$\langle a,b\rangle=\langle c,d\rangle
\quad\Longleftrightarrow\quad a=c\ \text{and}\ b=d,$$

where each ordered pair is defined by the Kuratowski construction above.
The statement includes cases in which the two coordinates of a pair are
equal.

<details class="proof" markdown="1">
<summary>Solution</summary>

The reverse implication follows by substituting equal coordinates. To see
the forward implication, observe first that the objects belonging to
*every* member of the coded pair are exactly the members of $\{a\}$.
Indeed, every member contains $a$, and one of the members is the singleton
$\{a\}$. Equality of the coded pairs therefore implies $\{a\}=\{c\}$,
hence $a=c$.

The objects belonging to *at least one* member of the coded pair are
exactly the members of $\{a,b\}$. Equality of the codes thus also gives
$\{a,b\}=\{a,d\}$. This alone requires care when one coordinate equals
the other. If $b=a$, the left side is a singleton, so its member $d$ must
equal $a=b$. If $b\ne a$, membership of $b$ in $\{a,d\}$ forces $b=d$.
In both cases the second coordinates agree. This proves the forward
implication, including the case of repeated coordinates.

The argument described common members and members of members, but it did
not need to assume general intersection or union sets in order to reason
about their defining predicates. Pairing, extensionality, and elementary
logic suffice. Later we will have names for those operations.

The collapse $\langle a,a\rangle=\{\{a\}\}$ is therefore harmless:
even this case retains exactly the information needed to recover the two
equal coordinates.

</details>
-/

/-- **Source:** Jech p.7, equation (1.1), and Exercise 1.1 p.13.
**Statement:** Kuratowski pairs are equal exactly when both coordinates agree.
**Proof idea:** The singleton identifies the first coordinate; the remaining unordered pair identifies the second.
**Formalization:** Reuses upstream pair injectivity. Only pairing and extensionality are needed. -/
theorem ordered_pair_eq_iff {a b c d : V} :
    kpair a b = kpair c d ↔ a = c ∧ b = d := by
  constructor
  · exact kpair_inj
  · rintro ⟨rfl, rfl⟩
    rfl

/-!
## Selecting inside a known set

Separation turns a condition into a set when a containing set has already
been supplied. Binary intersection and difference are the basic examples:

$$A\cap B=\{x\in A:x\in B\},\qquad
A\setminus B=\{x\in A:x\notin B\}.$$

Both constructions use $A$ as a bound. Their membership laws give the
following properties of intersection:

$$A\cap B\subseteq A,\qquad A\cap B\subseteq B,\qquad
A\cap B=B\cap A.$$

<details class="proof" markdown="1">
<summary>Proof</summary>

A member of $A\cap B$ belongs to both $A$ and $B$, giving the two
inclusions. Belonging to both sets does not depend on the order of the two
conditions, so membership in $A\cap B$ is equivalent to membership in
$B\cap A$. The definitions may use different bounds, but extensionality
identifies their results.

</details>

Two sets are *disjoint* if they have no common member. Equivalently their
intersection is empty.

<details class="proof" markdown="1">
<summary>Proof</summary>

A common member would be a member of the intersection, while an
intersection with no members has exactly the membership specification of
the empty set. Thus the absence of a common member is equivalent to
$A\cap B=\varnothing$.

</details>

Difference is a relative complement. Its bound matters:
$A\setminus B$ need not equal $B\setminus A$. There is no corresponding
set of *all* objects outside $B$ obtained by dropping the bound $A$.
That expression describes a class, and its set existence would require
a separate argument.
-/

/-- **Source:** Jech p.8, Separation Schema.
**Definition:** The intersection of two sets consists of the members of both.
**Rationale:** Separate the second membership predicate from the first set.
**Formalization:** Uses native Separation, hence the documented empty-set bootstrap. -/
noncomputable def inter (a b : V) : V := sep a (fun z => z ∈ˢ b)

/-- **Source:** Jech p.8, intersection definition.
**Statement:** Membership in an intersection is membership in each factor.
**Proof idea:** Apply the characteristic law for Separation.
**Formalization:** The result is over the same ConLeche set universe. -/
theorem mem_inter {a b z : V} : z ∈ˢ inter a b ↔ z ∈ˢ a ∧ z ∈ˢ b := mem_sep

/-- **Source:** Jech p.8, Separation Schema.
**Definition:** Set difference retains exactly those members of the first set outside the second.
**Rationale:** This is a bounded comprehension.
**Formalization:** Uses the native Separation construction. -/
noncomputable def diff (a b : V) : V := sep a (fun z => ¬ z ∈ˢ b)

/-- **Source:** Jech p.8, difference definition.
**Statement:** An element belongs to the difference exactly when it belongs to the first set and not the second.
**Proof idea:** Use the Separation membership law.
**Formalization:** Negation is in the ambient Lean logic. -/
theorem mem_diff {a b z : V} : z ∈ˢ diff a b ↔ z ∈ˢ a ∧ ¬ z ∈ˢ b := mem_sep

/-- **Source:** Jech p.8, disjointness.
**Definition:** Two sets are disjoint when they have no common member.
**Rationale:** The next theorem identifies this with empty intersection.
**Formalization:** This predicate avoids assigning any new primitive operation. -/
def DisjointSets (a b : V) : Prop := ∀ z, z ∈ˢ a → z ∈ˢ b → False

/-- **Source:** Jech p.8, disjointness.
**Statement:** Disjointness is equivalent to intersection being empty.
**Proof idea:** Extensionality identifies a set without members with the empty set.
**Formalization:** Uses the upstream empty-set law, with its recorded bootstrap. -/
theorem disjoint_iff_inter_empty {a b : V} :
    DisjointSets a b ↔ inter a b = empty := by
  constructor
  · intro h
    exact eq_empty fun z hz => h z (mem_inter.mp hz).1 (mem_inter.mp hz).2
  · intro h z ha hb
    exact not_mem_empty z (h ▸ mem_inter.mpr ⟨ha, hb⟩)

/-- **Source:** Jech p.8, intersection.
**Statement:** Binary intersection is commutative.
**Proof idea:** Membership is a conjunction, whose order can be reversed.
**Formalization:** Extensionality and the characteristic membership law suffice. -/
theorem inter_comm (a b : V) : inter a b = inter b a := by
  apply SetTheory.ext
  intro z
  rw [mem_inter, mem_inter]
  exact And.comm

/-- **Source:** Jech p.8, intersection.
**Statement:** An intersection is included in its first factor.
**Proof idea:** Keep the first conjunct of its membership criterion.
**Formalization:** This is non-strict set inclusion. -/
theorem inter_subset_left (a b : V) : inter a b ⊆ˢ a :=
  fun _ h => (mem_inter.mp h).1

/-- **Source:** Jech p.8, intersection.
**Statement:** An intersection is included in its second factor.
**Proof idea:** Keep the second conjunct of its membership criterion.
**Formalization:** This is non-strict set inclusion. -/
theorem inter_subset_right (a b : V) : inter a b ⊆ˢ b :=
  fun _ h => (mem_inter.mp h).2

/-!
### The empty set and a set containing it

The *empty set*, written $\varnothing$, is a set with no members.
Provided that at least one set exists, an empty set exists and is unique.

<details class="proof" markdown="1">
<summary>Proof</summary>

Given any existing set, Separation with an always-false condition produces
a set with no members. Any two sets with no members have the same
membership condition, so extensionality identifies them.

</details>

Jech explicitly records the required existence of at least one set as
equation (1.4), $\exists x\ (x=x)$, and points out that Infinity supplies
it. Our chosen formal foundation supplies its empty set by a different
bootstrap, recorded in the foundation appendix. The ordinary first-order
convention of a nonempty domain also explains why the existence issue
does not usually arise in informal logical notation.

The empty set is a subset of every set. A set is nonempty exactly when it
differs from $\varnothing$.

<details class="proof" markdown="1">
<summary>Proof</summary>

The condition defining $\varnothing\subseteq A$ has no counterexample
because there is no element of $\varnothing$ to test. If a set had no
member, extensionality would identify it with $\varnothing$; if it has
a member, it cannot equal a memberless set. These give both directions of
the nonemptiness characterization.

</details>

Distinguish $\varnothing$ from $\{\varnothing\}$. The former has no
members; the latter has one member, namely $\varnothing$. Thus
$\varnothing\in\{\varnothing\}$ is true and
$\varnothing\in\varnothing$ is false. This elementary distinction is
the beginning of the set representation of the natural numbers.
-/

/-- **Source:** Jech p.8, empty set.
**Statement:** A set is empty exactly when it has no members.
**Proof idea:** One direction uses the empty-set law, the other extensionality.
**Formalization:** Reuses ConLeche's empty set rather than selecting another one. -/
theorem eq_empty_iff {a : V} : a = empty ↔ ∀ z, ¬ z ∈ˢ a :=
  ⟨fun h => h ▸ not_mem_empty, eq_empty⟩

/-- **Source:** Jech p.8, empty set and nonemptiness.
**Statement:** A nonempty set has a member, and any inhabited set differs from the empty set.
**Proof idea:** If there were no member, extensionality would make the set empty.
**Formalization:** Classical reasoning decides whether a member exists; it chooses no set-level family of data. -/
theorem nonempty_iff_ne_empty {a : V} : (∃ z, z ∈ˢ a) ↔ a ≠ empty := by
  classical
  constructor
  · rintro ⟨z, hz⟩
    exact ne_empty_of_mem hz
  · intro ha
    by_cases h : ∃ z, z ∈ˢ a
    · exact h
    · exact False.elim (ha (eq_empty fun z hz => h ⟨z, hz⟩))

/-!
## Collecting members of members

Suppose $A$ is a set whose members are themselves sets, as all objects
in our theory are. Its union removes one layer of braces:

$$z\in\bigcup A\quad\Longleftrightarrow\quad
\exists x\,(x\in A\ \text{and}\ z\in x).$$

The Union axiom supplies this set, and extensionality makes it unique.
Notice the two membership steps. A member $x$ of $A$ need not itself be
a member of $\bigcup A$; the union collects the members *of* $x$. For
example, $\bigcup\{\{a\},\{b\}\}=\{a,b\}$, and
$\bigcup\{\varnothing\}=\varnothing$.

Binary union is the special case $A\cup B=\bigcup\{A,B\}$. Its
membership rule is

$$z\in A\cup B\quad\Longleftrightarrow\quad z\in A\ \text{or}\ z\in B.$$

Each input set is included in the union. Binary union is commutative and
associative, so the union of an explicitly finite list of sets does not
depend on the placement of parentheses.

<details class="proof" markdown="1">
<summary>Proof</summary>

Substituting the pairing membership law into the union law gives the
binary membership rule. Either membership supplies its corresponding
disjunct, proving that each input set is included in the union.
Exchanging the two disjuncts leaves the membership condition unchanged,
so extensionality gives commutativity. Membership in $(A\cup B)\cup C$
says $(z\in A\lor z\in B)\lor z\in C$, which is equivalent to
$z\in A\lor(z\in B\lor z\in C)$. Extensionality therefore gives
associativity as well.

</details>

A union over an arbitrary index collection requires a set of sets to
which the Union axiom can be applied.
-/

/-- **Source:** Jech p.9, equation (1.5).
**Statement:** A set's union is uniquely characterized by membership in one of its members.
**Proof idea:** The union field gives existence and extensionality gives uniqueness.
**Formalization:** This is a direct bridge from the primitive union law. -/
theorem union_unique (a : V) :
    ∃ b : V, (∀ z, z ∈ˢ b ↔ ∃ x, x ∈ˢ a ∧ z ∈ˢ x) ∧
      ∀ c, (∀ z, z ∈ˢ c ↔ ∃ x, x ∈ˢ a ∧ z ∈ˢ x) → c = b :=
  ⟨sUnion a, fun _ => mem_sUnion,
    fun _ h => SetTheory.ext fun z => (h z).trans mem_sUnion.symm⟩

/-- **Source:** Jech p.9, binary union.
**Statement:** Each factor is included in their binary union.
**Proof idea:** Supply the appropriate disjunct in the membership law.
**Formalization:** Uses the native union of an unordered pair. -/
theorem subset_binUnion_left (a b : V) : a ⊆ˢ binUnion a b :=
  fun _ h => mem_binUnion.mpr (Or.inl h)

/-- **Source:** Jech p.9, binary union.
**Statement:** The second factor is included in the binary union.
**Proof idea:** Supply the right disjunct of its membership law.
**Formalization:** Uses non-strict native inclusion. -/
theorem subset_binUnion_right (a b : V) : b ⊆ˢ binUnion a b :=
  fun _ h => mem_binUnion.mpr (Or.inr h)

/-!
### Keeping exactly one of two conditions

The *symmetric difference* of $A$ and $B$ is

$$A\mathbin{\triangle}B=(A\setminus B)\cup(B\setminus A).$$

An element belongs to it precisely when it belongs to one of the two
sets and fails to belong to the other. This includes both directions of
the disagreement. If $A=\{a,b\}$ and $B=\{b,c\}$, with the three labels
distinct, then $A\cap B=\{b\}$, $A\cup B=\{a,b,c\}$, and
$A\mathbin{\triangle}B=\{a,c\}$. The common part disappears from the
symmetric difference.

These operations illustrate a useful proof method. Translate membership
in the constructed set into logical conditions, simplify those
conditions, and use extensionality if the goal is equality. This method
will continue to work when the sets contain ordered pairs or functions;
their members are more elaborate, but the logic of membership is the
same.
-/

/-- **Source:** Jech p.9, symmetric difference.
**Definition:** The symmetric difference contains the elements belonging to exactly one of the two sets.
**Rationale:** Form the union of the two directed differences.
**Formalization:** Matches Jech's displayed construction. -/
noncomputable def symmDiff (a b : V) : V := binUnion (diff a b) (diff b a)

/-- **Source:** Jech p.9, symmetric difference.
**Statement:** Membership in symmetric difference means membership in exactly one factor.
**Proof idea:** Combine the union and difference membership laws.
**Formalization:** The disjunction keeps both directions explicit. -/
theorem mem_symmDiff {a b z : V} :
    z ∈ˢ symmDiff a b ↔ (z ∈ˢ a ∧ ¬ z ∈ˢ b) ∨ (z ∈ˢ b ∧ ¬ z ∈ˢ a) := by
  rw [symmDiff, mem_binUnion, mem_diff, mem_diff]

/-!
## Subsets as objects of a new set

Inclusion permits equality. To say that $A$ is a *proper subset* of $B$
we require both $A\subseteq B$ and $A\ne B$. Equivalently in classical
logic, all members of $A$ belong to $B$ and at least one member of $B$
does not belong to $A$.

<details class="proof" markdown="1">
<summary>Proof</summary>

If no such extra member existed, every member of $B$ would belong to
$A$, and extensionality would give equality. Conversely, an extra member
of $B$ prevents equality. Together with $A\subseteq B$, this proves the
stated equivalence.

</details>

The Power Set axiom now lets us collect all subsets of a given set:

$$x\in\mathcal P(A)\quad\Longleftrightarrow\quad x\subseteq A.$$

The change of relation in this formula is deliberate. A subset of $A$
is a *member* of $\mathcal P(A)$. Both $\varnothing$ and $A$ belong to
$\mathcal P(A)$. If $A=\{a,b\}$ with $a\ne b$, its power set is
$\{\varnothing,\{a\},\{b\},\{a,b\}\}$. In particular,
$\mathcal P(\varnothing)=\{\varnothing\}$, which is nonempty.

Power sets are valuable as bounds. Once all candidates for a desired
construction can be shown to be subsets of $A$, we may select the desired
candidates from $\mathcal P(A)$. The construction of Cartesian products
will apply this idea twice.
-/

/-- **Source:** Jech p.9, proper subset.
**Definition:** A proper subset is an included set distinct from its upper bound.
**Rationale:** Jech's printed inclusion symbol is otherwise non-strict.
**Formalization:** We use native inclusion plus disequality. -/
def ProperSubset (a b : V) : Prop := a ⊆ˢ b ∧ a ≠ b

/-- **Source:** Jech p.9, Power Set.
**Statement:** The power set is the unique set whose members are the subsets of the given set.
**Proof idea:** Apply the power field and extensionality.
**Formalization:** The subsets remain elements of the ConLeche universe. -/
theorem power_unique (a : V) :
    ∃ b : V, (∀ z, z ∈ˢ b ↔ z ⊆ˢ a) ∧
      ∀ c, (∀ z, z ∈ˢ c ↔ z ⊆ˢ a) → c = b :=
  ⟨power a, fun _ => mem_power,
    fun _ h => SetTheory.ext fun z => (h z).trans mem_power.symm⟩

/-!
### Finite enumerations and their repetitions

Repeated applications of Pairing and Union give the familiar set
$\{a_0,\ldots,a_{n-1}\}$. One precise recipe starts with the empty set
and successively adjoins the singleton of each listed object.

Membership in the resulting set is exactly occurrence among the entries
of the list. Repeated entries and their order do not affect the resulting
set.

<details class="proof" markdown="1">
<summary>Proof</summary>

Induct on the length of the list. The empty list enumerates
$\varnothing$. At each successive stage, adjoining $a$ changes the
membership condition to “equals $a$ or occurred earlier.” Hence the
members after every stage are exactly the entries already listed. The
criterion depends only on which objects occur, not their order or the
number of repetitions. Extensionality identifies the results of lists
with the same occurring objects.

</details>

This construction does not yet define what an arbitrary *finite set*
is. It builds sets from externally given finite lists. Later, after
constructing natural numbers inside set theory, we will define finiteness
using internal bijections and prove its relation to a maximal-element
characterization. The distinction keeps the initial construction from
assuming the theory it is meant to help develop.
-/

/-- **Source:** Jech p.9, finite enumerated sets.
**Definition:** The set enumerated by a finite list is obtained by adjoining its entries to the empty set.
**Rationale:** This makes the displayed finite-union convention precise, including the empty enumeration.
**Formalization:** The list is external indexing data; its values and the resulting set lie in `V`. -/
noncomputable def enumSet : List V → V
  | [] => empty
  | a :: as => binUnion (sing a) (enumSet as)

/-- **Source:** Jech p.9, finite enumerated sets.
**Statement:** The members of the enumerated set are exactly the entries of its indexing list.
**Proof idea:** Induct on the list using singleton and binary union membership.
**Formalization:** Repeated entries do not change set membership. -/
theorem mem_enumSet {z : V} (as : List V) : z ∈ˢ enumSet as ↔ z ∈ as := by
  induction as with
  | nil => exact ⟨fun h => (not_mem_empty z h).elim, fun h => nomatch h⟩
  | cons a as ih =>
    change z ∈ˢ binUnion (sing a) (enumSet as) ↔ z ∈ a :: as
    rw [mem_binUnion, mem_sing, ih, List.mem_cons]

end Jech.Chapter01
