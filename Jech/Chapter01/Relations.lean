import Jech.Foundations.Core

/-!
# Products and relations

## From ordered pairs to a set of pairs

An ordered pair remembers which coordinate comes first. We use the set
$(x,y)=\{\{x\},\{x,y\}\}$, whose essential property is that
$(x,y)=(x',y')$ exactly when $x=x'$ and $y=y'$. The encoding matters here:
we want collections of ordered pairs to be ordinary sets, made using the
same axioms as every other object.

Given sets $A$ and $B$, their **Cartesian product** is

$$A\times B=\{(x,y):x\in A\text{ and }y\in B\}.$$

**Proposition.** The Cartesian product exists as a set. In the chosen
pair encoding it is a subset of $\mathcal P(\mathcal P(A\cup B))$.

<details class="proof" markdown="1">
<summary>Proof</summary>

This description tells us what the members should be. To establish that
such a set exists, we first find a set containing every possible pair.
Put $U=A\cup B$. If $x\in A$ and $y\in B$, then both $\{x\}$ and
$\{x,y\}$ are subsets of $U$, so both belong to $\mathcal P(U)$.
Their unordered pair is therefore a subset of $\mathcal P(U)$:

$$
(x,y)=\{\{x\},\{x,y\}\}\in\mathcal P(\mathcal P(U)).
$$

Now Separation can keep exactly the appropriate pairs inside this double
power set. This explains why two applications of Power Set appear. The
inner power set contains the two small sets used in the encoding; the outer
one contains their pair. It also shows that constructing a product does
not require selecting an element from either factor.

</details>

This construction illustrates a useful general pattern. First describe the
members an object should have; then exhibit a set containing all those
candidates, so Separation applies. The bounding set may contain many
unwanted objects. The double power set above is generally much larger than
the product, and no reverse inclusion is being asserted. Its purpose is
to make the desired subcollection available as a set, after which the
membership condition determines exactly what remains.

The resulting membership rule is particularly simple:

$$ (x,y)\in A\times B\quad\Longleftrightarrow\quad x\in A\ \text{and}\ y\in B. $$

<details class="proof" markdown="1">
<summary>Proof</summary>

In the forward direction, the definition initially gives some witnessing
coordinates. Injectivity of ordered pairs identifies those coordinates
with $x$ and $y$. In the reverse direction, the given coordinates already
satisfy the construction's conditions.

</details>

For example, if $a$ and $b$ are distinct sets, then
$\{a,b\}\times\{c\}=\{(a,c),(b,c)\}$. If either factor is empty, there
are no permitted coordinates and the product is empty. The entries are
pairs, even when their coordinates happen to be equal: $(a,a)$ is an
ordinary member of a product containing $a$ in both factors.
-/

namespace Jech.Chapter01

open ConLeche ConLeche.SetTheory
universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 1, p. 10, product bound.
**Statement:** A pair with coordinates in `A` and `B` belongs to the double power
set of their union. **Proof idea:** Its two members are subsets of the union.
**Formalization notes:** This uses the upstream Kuratowski encoding. -/
theorem pair_mem_doublePower {A B x y : V} (hx : x ∈ˢ A) (hy : y ∈ˢ B) :
    kpair x y ∈ˢ power (power (binUnion A B)) := by
  apply mem_power.mpr
  intro z hz
  apply mem_power.mpr
  intro w hw
  rcases mem_upair.mp hz with hz | hz
  · rw [hz] at hw
    rw [mem_sing.mp hw]
    exact mem_binUnion.mpr (Or.inl hx)
  · rw [hz] at hw
    rcases mem_upair.mp hw with hw | hw
    · rw [hw]; exact mem_binUnion.mpr (Or.inl hx)
    · rw [hw]; exact mem_binUnion.mpr (Or.inr hy)

/-- **Source:** Jech, Chapter 1, equation (1.6), p. 10.
**Definition:** The Cartesian product consists of pairs whose first coordinate
is in `A` and second in `B`. **Rationale:** Separation from the book's double
power-set bound supplies a set. **Formalization notes:** Pairing is Kuratowski's;
no Lean product type replaces this set-coded construction. -/
noncomputable def prod (A B : V) : V :=
  sep (power (power (binUnion A B)))
    (fun p => ∃ x, x ∈ˢ A ∧ ∃ y, y ∈ˢ B ∧ p = kpair x y)

/-- **Source:** Jech, Chapter 1, equation (1.6), p. 10.
**Statement:** Product membership means being a pair of appropriate coordinates.
**Proof idea:** The bounding condition follows from the coordinate conditions.
**Formalization notes:** This is the unrestricted element form of the definition. -/
theorem mem_prod {A B p : V} : p ∈ˢ prod A B ↔
    ∃ x, x ∈ˢ A ∧ ∃ y, y ∈ˢ B ∧ p = kpair x y := by
  constructor
  · exact fun h => (mem_sep.mp h).2
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact mem_sep.mpr ⟨pair_mem_doublePower hx hy, x, hx, y, hy, rfl⟩

/-- **Source:** Jech, Chapter 1, equation (1.6), p. 10.
**Statement:** A pair belongs to the product precisely when each coordinate
belongs to its factor. **Proof idea:** Recover the coordinates by pair injectivity.
**Formalization notes:** The pair equality theorem is reused from ConLeche. -/
theorem kpair_mem_prod {A B x y : V} :
    kpair x y ∈ˢ prod A B ↔ x ∈ˢ A ∧ y ∈ˢ B := by
  constructor
  · rintro h
    obtain ⟨a, ha, b, hb, he⟩ := mem_prod.mp h
    obtain ⟨rfl, rfl⟩ := kpair_inj he
    exact ⟨ha, hb⟩
  · rintro ⟨hx, hy⟩
    exact mem_prod.mpr ⟨x, hx, y, hy, rfl⟩

/-- **Source:** Jech, Chapter 1, p. 10, justification of products.
**Statement:** A Cartesian product is a subset of the double power set of its
factors' union. **Proof idea:** It was defined by Separation from that bound.
**Formalization notes:** The precise set inclusion in the book is retained. -/
theorem prod_subset_doublePower (A B : V) :
    prod A B ⊆ˢ power (power (binUnion A B)) := sep_subset

/-!
## A relation is a collection of permitted pairs

A **binary relation** is a set all of whose elements are ordered pairs.
Writing $xRy$ means exactly $(x,y)\in R$. No further condition is built
into the word “relation”: an input may be related to several outputs or
to none, and different inputs may share an output.

A relation **on** $A$ has both coordinates in $A$, which is the condition
$R\subseteq A\times A$. More generally, a subset of $A\times B$ can
relate members of $A$ to members of $B$. Every Cartesian product is itself
a relation, and every subset of a relation is again a relation: removing
entries cannot introduce anything that is not a pair.

Consider $R=\{(a,b),(a,c)\}$, with $b\ne c$. This is a relation but does
not assign a unique output to $a$. By contrast, $S=\{(a,c),(b,c)\}$
assigns the same output to two inputs. The next section will distinguish
these two patterns when defining functions and injectivity. At this
stage both are equally legitimate relations.
-/

/-- **Source:** Jech, Chapter 1, p. 10, binary relations.
**Definition:** A binary relation is a set every member of which is an ordered
pair. **Rationale:** This distinguishes genuine relations from arbitrary sets.
**Formalization notes:** The coordinates range over the same set universe. -/
def IsRelation (R : V) : Prop := ∀ p, p ∈ˢ R → ∃ x y, p = kpair x y

/-- **Source:** Jech, Chapter 1, p. 10, relations on a set.
**Definition:** A relation on `A` is included in `A × A`.
**Rationale:** Both coordinates must lie in the carrier.
**Formalization notes:** The inclusion also ensures that all members are pairs. -/
def IsRelationOn (R A : V) : Prop := R ⊆ˢ prod A A

/-- **Source:** Jech, Chapter 1, p. 10, relation definition.
**Statement:** Every Cartesian product is a relation.
**Proof idea:** Product membership explicitly supplies its two coordinates.
**Formalization notes:** No extra axiom is needed beyond product construction. -/
theorem prod_isRelation (A B : V) : IsRelation (prod A B) := by
  intro p hp
  obtain ⟨x, _, y, _, he⟩ := mem_prod.mp hp
  exact ⟨x, y, he⟩

/-- **Source:** Jech, Chapter 1, p. 10, relation definition.
**Statement:** A subset of a relation is a relation.
**Proof idea:** Every member already has its coordinates in the larger relation.
**Formalization notes:** This supports restrictions and function-space construction. -/
theorem IsRelation.mono {R S : V} (hR : IsRelation R) (h : S ⊆ˢ R) :
    IsRelation S := fun p hp => hR p (h p hp)

/-!
## Domain and range: finding the coordinates

The **domain** of a relation consists of coordinates that occur first;
its **range** consists of coordinates that occur second:

$$
\operatorname{dom}(R)=\{x:\exists y\ (x,y)\in R\},\qquad
\operatorname{ran}(R)=\{y:\exists x\ (x,y)\in R\}.
$$

These are not merely convenient class descriptions. Both collections are
sets, because their members are already contained in $\bigcup\bigcup R$.

<details class="proof" markdown="1">
<summary>Proof</summary>

To see the first-coordinate bound, suppose $(x,y)\in R$. The singleton
$\{x\}$ is a member of $(x,y)$, so it belongs to $\bigcup R$. Since
$x\in\{x\}$, we obtain $x\in\bigcup\bigcup R$. For the second
coordinate, follow the other member of the pair: $\{x,y\}\in(x,y)$
and $y\in\{x,y\}$ give the same conclusion for $y$.

The two union operations each remove one layer of the pair encoding.
Separation inside this common bound then defines the domain and the
range by the displayed conditions. Nothing requires a rule that chooses
one coordinate from every pair; the existential membership conditions
are enough.

</details>

Keep coordinate membership distinct from graph membership.
The assertion $x\in\operatorname{dom}(R)$ says that $x$ appears as a
first coordinate of some pair. The assertion $x\in R$ says that $x$
is itself one of the relation's entries, hence an ordered pair. These
are different tests, even though both coordinates and pairs are sets
in our universe. Introducing domain and range is what lets us talk
about the inputs and outputs without confusing them with the graph
entries that record their relationship.

For $R=\{(a,b),(a,c)\}$, the domain is $\{a\}$ and the range is
$\{b,c\}$. The domain says which inputs occur, not how many outputs
each has. For the empty relation both domain and range are empty, since
there is no pair to witness membership.

Whenever a pair belongs to $R$, its first coordinate therefore belongs
to $\operatorname{dom}(R)$ and its second to $\operatorname{ran}(R)$.
Conversely, knowing that a coordinate occurs somewhere does not specify
which coordinate it is related to. In general a relation is only a
subset of the product of its domain and range; it need not fill that
product.
-/

/-- **Source:** Jech, Chapter 1, p. 10, domain bound.
**Statement:** The first coordinate of a pair in `R` belongs to its double union.
**Proof idea:** Pass through the singleton member of the Kuratowski pair.
**Formalization notes:** `R` need not satisfy any additional relation hypothesis. -/
theorem first_mem_doubleUnion {R x y : V} (h : kpair x y ∈ˢ R) :
    x ∈ˢ sUnion (sUnion R) :=
  mem_sUnion.mpr ⟨sing x,
    mem_sUnion.mpr ⟨kpair x y, h, mem_upair_left _ _⟩, mem_sing.mpr rfl⟩

/-- **Source:** Jech, Chapter 1, p. 10, range bound.
**Statement:** The second coordinate of a pair in `R` belongs to its double union.
**Proof idea:** Pass through the unordered-pair member of the Kuratowski pair.
**Formalization notes:** This avoids using Replacement for domain and range. -/
theorem second_mem_doubleUnion {R x y : V} (h : kpair x y ∈ˢ R) :
    y ∈ˢ sUnion (sUnion R) :=
  mem_sUnion.mpr ⟨upair x y,
    mem_sUnion.mpr ⟨kpair x y, h, mem_upair_right _ _⟩, mem_upair_right _ _⟩

/-- **Source:** Jech, Chapter 1, p. 10, domain.
**Definition:** The domain consists of first coordinates of pairs in `R`.
**Rationale:** The double union bounds these coordinates.
**Formalization notes:** Non-pair members, if any, contribute nothing. -/
noncomputable def dom (R : V) : V :=
  sep (sUnion (sUnion R)) (fun x => ∃ y, kpair x y ∈ˢ R)

/-- **Source:** Jech, Chapter 1, p. 10, range.
**Definition:** The range consists of second coordinates of pairs in `R`.
**Rationale:** The double union bounds these coordinates.
**Formalization notes:** The construction is Separation rather than projection image. -/
noncomputable def ran (R : V) : V :=
  sep (sUnion (sUnion R)) (fun y => ∃ x, kpair x y ∈ˢ R)

/-- **Source:** Jech, Chapter 1, p. 10, domain membership.
**Statement:** Domain membership is equivalent to having a related value.
**Proof idea:** The witnessing pair supplies the double-union bound.
**Formalization notes:** This is the standard interface for all later functions. -/
theorem mem_dom {R x : V} : x ∈ˢ dom R ↔ ∃ y, kpair x y ∈ˢ R := by
  constructor
  · exact fun h => (mem_sep.mp h).2
  · rintro ⟨y, h⟩
    exact mem_sep.mpr ⟨first_mem_doubleUnion h, y, h⟩

/-- **Source:** Jech, Chapter 1, p. 10, range membership.
**Statement:** Range membership is equivalent to being a related value.
**Proof idea:** The witnessing pair supplies the double-union bound.
**Formalization notes:** This works for every set of pairs. -/
theorem mem_ran {R y : V} : y ∈ˢ ran R ↔ ∃ x, kpair x y ∈ˢ R := by
  constructor
  · exact fun h => (mem_sep.mp h).2
  · rintro ⟨x, h⟩
    exact mem_sep.mpr ⟨second_mem_doubleUnion h, x, h⟩

/-- **Source:** Jech, Chapter 1, p. 10, domain and range bounds.
**Statement:** The domain is contained in the double union of the relation.
**Proof idea:** This is the bounding set used in Separation.
**Formalization notes:** Together with `ran_subset_doubleUnion` this formalizes both displayed bounds. -/
theorem dom_subset_doubleUnion (R : V) : dom R ⊆ˢ sUnion (sUnion R) := sep_subset

/-- **Source:** Jech, Chapter 1, p. 10, domain and range bounds.
**Statement:** The range is contained in the double union of the relation.
**Proof idea:** This is the bounding set used in Separation.
**Formalization notes:** No additional instance or universe is introduced. -/
theorem ran_subset_doubleUnion (R : V) : ran R ⊆ˢ sUnion (sUnion R) := sep_subset

/-!
## The field and containment of relations

The **field** of $R$ is

$$\operatorname{field}(R)=\operatorname{dom}(R)\cup\operatorname{ran}(R).$$

It collects all sets appearing as either coordinate. Thus $R$ is always
a relation on its field. More precisely,
$R\subseteq\operatorname{dom}(R)\times\operatorname{ran}(R)$.
Inclusion of relations also preserves inclusion of domains and ranges:
if $R\subseteq S$, then $\operatorname{dom}(R)\subseteq\operatorname{dom}(S)$
and $\operatorname{ran}(R)\subseteq\operatorname{ran}(S)$.

<details class="proof" markdown="1">
<summary>Proof</summary>

Apply the domain and range membership rules to each pair of $R$ to
obtain the product bound. If $R\subseteq S$, every pair witnessing
membership in the domain of $R$ is also in $S$, so it witnesses
membership in the domain of $S$. The same argument with second
coordinates proves the range inclusion.

</details>

These facts will control what happens when a function is restricted
or extended. They apply to relations without a functionality assumption.
-/

/-- **Source:** Jech, Chapter 1, p. 10, field.
**Definition:** The field is the union of domain and range.
**Rationale:** It contains every coordinate appearing in the relation.
**Formalization notes:** This is a set-coded binary union. -/
noncomputable def field (R : V) : V := binUnion (dom R) (ran R)

/-- **Source:** Jech, Chapter 1, p. 10, coordinates of a relation.
**Statement:** A relation is contained in the product of its domain and range.
**Proof idea:** Every pair provides witnesses for both coordinate memberships.
**Formalization notes:** The relation hypothesis excludes non-pair garbage. -/
theorem relation_subset_dom_prod_ran {R : V} (hR : IsRelation R) :
    R ⊆ˢ prod (dom R) (ran R) := by
  intro p hp
  obtain ⟨x, y, rfl⟩ := hR p hp
  exact kpair_mem_prod.mpr ⟨mem_dom.mpr ⟨y, hp⟩, mem_ran.mpr ⟨x, hp⟩⟩

/-- **Source:** Jech, Chapter 1, pp. 10–11, relation restrictions.
**Statement:** Inclusion of relations implies inclusion of their domains.
**Proof idea:** Reuse the same related-value witness.
**Formalization notes:** No functionality hypothesis is required. -/
theorem dom_mono {R S : V} (h : R ⊆ˢ S) : dom R ⊆ˢ dom S := by
  intro x hx
  obtain ⟨y, hy⟩ := mem_dom.mp hx
  exact mem_dom.mpr ⟨y, h _ hy⟩

/-- **Source:** Jech, Chapter 1, pp. 10–11, relation restrictions.
**Statement:** Inclusion of relations implies inclusion of their ranges.
**Proof idea:** Reuse the same related-input witness.
**Formalization notes:** This supports codomain checks for restrictions. -/
theorem ran_mono {R S : V} (h : R ⊆ˢ S) : ran R ⊆ˢ ran S := by
  intro y hy
  obtain ⟨x, hx⟩ := mem_ran.mp hy
  exact mem_ran.mpr ⟨x, h _ hx⟩

end Jech.Chapter01
