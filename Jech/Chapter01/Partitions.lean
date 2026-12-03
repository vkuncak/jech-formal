import Jech.Chapter01.Functions

/-!
# Equivalence relations and partitions

## Two descriptions of grouping a set

There are two natural ways to describe groups within a set. We can list
the groups themselves, or say which pairs of elements should be in the
same group. A partition uses the first description. An equivalence
relation uses the second. We will construct each from the other and
prove that nothing is lost in passing between them.

Fix a set $A$. An **equivalence relation on $A$** is a relation
$R\subseteq A\times A$ with three properties:

- **Reflexivity:** $xRx$ for every $x\in A$.
- **Symmetry:** if $xRy$, then $yRx$.
- **Transitivity:** if $xRy$ and $yRz$, then $xRz$.

The variables in these conditions belong to $A$. Reflexivity ensures
that every element belongs with itself. Symmetry says that belonging
together does not depend on the order of the pair. Transitivity ensures
that overlapping descriptions of a group fit together: if the middle
element connects the other two, they belong together too.

Equality on $A$ is an equivalence relation, with each element grouped
only with itself. At the opposite extreme, the relation $A\times A$
relates every element of $A$ to every other. For an intermediate example,
let $a,b,c,d$ be distinct sets and take $A=\{a,b,c,d\}$. We may relate
two elements exactly when both belong to $\{a,b\}$ or both belong to
$\{c,d\}$. The three laws say that these two groups behave consistently.
-/

namespace Jech.Chapter01

open ConLeche ConLeche.SetTheory
universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 1, p. 12, equivalence relation.
**Definition:** A relation on `A` is an equivalence when it is reflexive,
symmetric, and transitive on `A`. **Rationale:** Explicit carrier restrictions
match the book's three laws. **Formalization notes:** The relation is a set of pairs. -/
def IsEquivalenceOn (R A : V) : Prop := IsRelationOn R A ∧
  (∀ x, x ∈ˢ A → kpair x x ∈ˢ R) ∧
  (∀ x y, x ∈ˢ A → y ∈ˢ A → kpair x y ∈ˢ R → kpair y x ∈ˢ R) ∧
  (∀ x y z, x ∈ˢ A → y ∈ˢ A → z ∈ˢ A →
    kpair x y ∈ˢ R → kpair y z ∈ˢ R → kpair x z ∈ˢ R)

/-!
## The class of an element

For $x\in A$, define its **equivalence class** by

$$[x]_R=\{y\in A:yRx\}.$$

This is a set by Separation from $A$. The carrier restriction is part
of the definition: we are collecting those members of the specified
set that belong with $x$. In particular, every equivalence class is a
subset of $A$.

Reflexivity gives $x\in[x]_R$, so the class of any carrier member is
nonempty. Symmetry lets us describe its members equally well by $xRy$,
but the displayed orientation is convenient for the proofs below.
For the example with two groups, $[a]_R=[b]_R=\{a,b\}$ and
$[c]_R=[d]_R=\{c,d\}$. A class can have several different names
because several representatives belong to the same group.

We use a representative to name a group, not to mark a preferred member
of it. There is no requirement to choose one representative for each
class. This distinction will matter when we form the set of all classes:
the same class arising from several representatives appears only once
as a set member.
-/

/-- **Source:** Jech, Chapter 1, p. 12, equivalence class.
**Definition:** The class of `x` consists of carrier members related to `x`.
**Rationale:** Separation gives the required set.
**Formalization notes:** The constructor is meaningful before equivalence is assumed. -/
noncomputable def equivClass (R A x : V) : V :=
  sep A (fun y => kpair y x ∈ˢ R)

/-- **Source:** Jech, Chapter 1, p. 12, equivalence-class membership.
**Statement:** Membership means belonging to the carrier and being related to
the class representative. **Proof idea:** This is the Separation law.
**Formalization notes:** The orientation agrees with Jech's definition. -/
theorem mem_equivClass {R A x y : V} :
    y ∈ˢ equivClass R A x ↔ y ∈ˢ A ∧ kpair y x ∈ˢ R := mem_sep

/-- **Source:** Jech, Chapter 1, p. 12, equivalence classes.
**Statement:** Every equivalence class is contained in its carrier.
**Proof idea:** It is separated from that carrier.
**Formalization notes:** This supplies the quotient's power-set bound. -/
theorem equivClass_subset (R A x : V) : equivClass R A x ⊆ˢ A := sep_subset

/-- **Source:** Jech, Chapter 1, p. 12, nonempty equivalence classes.
**Statement:** Every carrier member lies in its own equivalence class.
**Proof idea:** Use reflexivity.
**Formalization notes:** Membership in the carrier is an explicit hypothesis. -/
theorem mem_own_equivClass {R A x : V} (hR : IsEquivalenceOn R A)
    (hx : x ∈ˢ A) : x ∈ˢ equivClass R A x :=
  mem_equivClass.mpr ⟨hx, hR.2.1 x hx⟩

/-!
## Equal classes and disjoint classes

The key fact is

$$[x]_R=[y]_R\quad\Longleftrightarrow\quad xRy\qquad(x,y\in A).$$

<details class="proof" markdown="1">
<summary>Proof</summary>

First suppose $xRy$. If $z\in[x]_R$, then $zRx$, and transitivity with
$xRy$ gives $zRy$. Hence $z\in[y]_R$. For the reverse inclusion,
symmetry gives $yRx$; now $zRy$ implies $zRx$. The two classes have
the same members and are equal by Extensionality.

Conversely, suppose the classes are equal. Reflexivity puts $x$ in its
own class. It must then lie in $[y]_R$, which means $xRy$. The argument
uses the representatives' membership in $A$ when invoking reflexivity.

</details>

A closely related fact is that **two classes which share an element
are equal**.

<details class="proof" markdown="1">
<summary>Proof</summary>

If $z\in[x]_R\cap[y]_R$, then $zRx$ and $zRy$.
Symmetry turns the first relation into $xRz$, and transitivity gives
$xRy$. The equality criterion just proved then identifies the classes.

</details>

This supplies the exact alternative we need: classes may have different
representatives, but distinct classes have no common element. There is
no third possibility in which two genuinely different classes overlap.
The three equivalence laws are doing real work here; an arbitrary
relation can have overlapping sets of related elements without those
sets being equal.
-/

/-- **Source:** Jech, Chapter 1, p. 12, quotient construction.
**Statement:** Related carrier members have equal equivalence classes.
**Proof idea:** Transitivity gives one inclusion; symmetry and transitivity give
the other. **Formalization notes:** Equality is extensional equality of internal sets. -/
theorem equivClass_eq_of_related {R A x y : V} (hR : IsEquivalenceOn R A)
    (hx : x ∈ˢ A) (hy : y ∈ˢ A) (hxy : kpair x y ∈ˢ R) :
    equivClass R A x = equivClass R A y := by
  apply ext
  intro z
  constructor
  · intro hz
    obtain ⟨hza, hzx⟩ := mem_equivClass.mp hz
    exact mem_equivClass.mpr ⟨hza, hR.2.2.2 z x y hza hx hy hzx hxy⟩
  · intro hz
    obtain ⟨hza, hzy⟩ := mem_equivClass.mp hz
    exact mem_equivClass.mpr
      ⟨hza, hR.2.2.2 z y x hza hy hx hzy (hR.2.2.1 x y hx hy hxy)⟩

/-- **Source:** Jech, Chapter 1, p. 12, equivalence-class equality.
**Statement:** Two carrier members have equal classes exactly when they are
related. **Proof idea:** For the reverse implication place the first member in
its own class; the forward construction is `equivClass_eq_of_related`.
**Formalization notes:** This also supplies disjointness of distinct classes. -/
theorem equivClass_eq_iff {R A x y : V} (hR : IsEquivalenceOn R A)
    (hx : x ∈ˢ A) (hy : y ∈ˢ A) :
    equivClass R A x = equivClass R A y ↔ kpair x y ∈ˢ R := by
  constructor
  · intro h
    exact (mem_equivClass.mp (h ▸ mem_own_equivClass hR hx)).2
  · exact equivClass_eq_of_related hR hx hy

/-- **Source:** Jech, Chapter 1, p. 12, disjointness of equivalence classes.
**Statement:** Classes sharing a member are equal.
**Proof idea:** A common member relates both representatives by symmetry and
transitivity. **Formalization notes:** This is the key partition argument. -/
theorem equivClass_eq_of_common_member {R A x y z : V}
    (hR : IsEquivalenceOn R A) (hx : x ∈ˢ A) (hy : y ∈ˢ A)
    (hzx : z ∈ˢ equivClass R A x) (hzy : z ∈ˢ equivClass R A y) :
    equivClass R A x = equivClass R A y := by
  obtain ⟨hz, hzx⟩ := mem_equivClass.mp hzx
  obtain ⟨_, hzy⟩ := mem_equivClass.mp hzy
  exact equivClass_eq_of_related hR hx hy
    (hR.2.2.2 x z y hx hz hy (hR.2.2.1 z x hz hx hzx) hzy)

/-!
## The quotient is a set

The **quotient of $A$ by $R$** is the family of all its equivalence
classes:

$$A/R=\{[x]_R:x\in A\}.$$

**Proposition.** The quotient is a set. A set $C$ belongs to $A/R$
exactly when $C=[x]_R$ for some $x\in A$.

<details class="proof" markdown="1">
<summary>Proof</summary>

Every one of these classes is a subset of $A$, and therefore a member
of $\mathcal P(A)$. We can consequently construct the quotient by
Separation inside that power set, retaining exactly those subsets
which are the class of some $x\in A$.

This gives both directions of its membership rule: a member of the
quotient has a representative in $A$, and the class of every member of
$A$ belongs to the quotient. The construction does not depend on
selecting representatives. Nor does it need a separate Replacement
argument: the power set already provides the needed bound.

</details>

-/

/-- **Source:** Jech, Chapter 1, p. 12, quotient.
**Definition:** The quotient is the family of equivalence classes represented by
members of the carrier. **Rationale:** Each class is a subset of the carrier, so
its power set bounds the family. **Formalization notes:** This avoids Replacement. -/
noncomputable def quotient (R A : V) : V :=
  sep (power A) (fun C => ∃ x, x ∈ˢ A ∧ C = equivClass R A x)

/-- **Source:** Jech, Chapter 1, p. 12, quotient membership.
**Statement:** A quotient member is exactly the equivalence class of a carrier
member. **Proof idea:** Every such class satisfies the power-set bound.
**Formalization notes:** No equivalence hypothesis is needed for this construction law. -/
theorem mem_quotient {R A C : V} :
    C ∈ˢ quotient R A ↔ ∃ x, x ∈ˢ A ∧ C = equivClass R A x := by
  constructor
  · exact fun h => (mem_sep.mp h).2
  · rintro ⟨x, hx, rfl⟩
    exact mem_sep.mpr ⟨mem_power.mpr (equivClass_subset R A x), x, hx, rfl⟩

/-!
## What makes a family a partition?

A family $P$ of sets is **pairwise disjoint** when any two distinct
members of the family are disjoint. Distinctness is important. A
nonempty set meets itself, so requiring every part to be disjoint from
itself would rule out every nonempty part.

A **partition of $A$** is a family $P$ satisfying three conditions:

- Every part $C\in P$ is nonempty.
- Distinct parts have no common element.
- The union of all parts is $A$: $\bigcup P=A$.

Coverage guarantees that every element of $A$ lies in some part.
Disjointness guarantees that it lies in at most one. Thus every element
belongs to exactly one part, although a part can have many elements.
The nonemptiness condition excludes unused parts and makes the
correspondence with equivalence classes exact.

For $A=\{a,b,c,d\}$ with distinct labels, the family
$\{\{a,b\},\{c,d\}\}$ is a partition. Adding $\varnothing$ would
preserve the union and pairwise disjointness but violate nonemptiness.
For the empty carrier, the empty family is the partition. It covers
nothing and has no prohibited parts. A family containing the empty
set is not a partition under this definition.
-/

/-- **Source:** Jech, Chapter 1, p. 12, disjoint family.
**Definition:** Distinct members of a family have no common element.
**Rationale:** Pairwise disjointness concerns distinct parts; a nonempty part is
not disjoint from itself. **Formalization notes:** Distinctness is explicit. -/
def PairwiseDisjoint (P : V) : Prop :=
  ∀ C D, C ∈ˢ P → D ∈ˢ P → C ≠ D → DisjointSets C D

/-- **Source:** Jech, Chapter 1, p. 12, partition.
**Definition:** A partition is a family of nonempty, pairwise disjoint parts
whose union is the carrier. **Rationale:** These are exactly the book's three
conditions. **Formalization notes:** Empty carriers have the empty partition. -/
def IsPartition (P A : V) : Prop :=
  (∀ C, C ∈ˢ P → ∃ x, x ∈ˢ C) ∧ PairwiseDisjoint P ∧ sUnion P = A

/-!
## Equivalence classes form a partition

**Proposition.** If $R$ is an equivalence relation on $A$, its
quotient $A/R$ is a partition of $A$.

<details class="proof" markdown="1">
<summary>Proof</summary>

We can now verify the three partition conditions for $A/R$.
Each part is a class $[x]_R$ with $x\in A$, so reflexivity makes it
nonempty. If two parts shared an element, the common-member argument
would make them equal; hence distinct parts are disjoint.

For coverage, first take an element of $\bigcup(A/R)$. It belongs to
some equivalence class, and that class is a subset of $A$, so it belongs
to $A$. Conversely, every $x\in A$ belongs to its own class, and that
class belongs to $A/R$. Thus $x\in\bigcup(A/R)$. The two inclusions
give

$$\bigcup(A/R)=A.$$

</details>

This assertion includes the empty carrier. There are then no
representatives, the quotient has no parts, and its union is empty.
For a nonempty carrier with the relation $A\times A$, the quotient
has the single part $A$. For equality, its parts are precisely the
singletons of the carrier's members.
-/

/-- **Source:** Jech, Chapter 1, p. 12, quotient is a partition.
**Statement:** The equivalence classes of an equivalence relation partition its
carrier. **Proof idea:** Reflexivity makes each class nonempty and covers the
carrier; a shared element forces classes equal.
**Formalization notes:** All parts and the quotient itself remain internal sets. -/
theorem quotient_isPartition {R A : V} (hR : IsEquivalenceOn R A) :
    IsPartition (quotient R A) A := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hC
    exact ⟨x, mem_own_equivClass hR hx⟩
  · intro C D hC hD hne z hzC hzD
    obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hC
    obtain ⟨y, hy, rfl⟩ := mem_quotient.mp hD
    exact hne (equivClass_eq_of_common_member hR hx hy hzC hzD)
  · apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hx
      obtain ⟨y, _, rfl⟩ := mem_quotient.mp hC
      exact (mem_equivClass.mp hxC).1
    · intro hx
      exact mem_sUnion.mpr
        ⟨equivClass R A x, mem_quotient.mpr ⟨x, hx, rfl⟩,
          mem_own_equivClass hR hx⟩

/-- **Source:** Jech, Chapter 1, p. 12, partition parts.
**Statement:** Every part of a partition is a subset of its carrier.
**Proof idea:** A member of a part belongs to the family's union.
**Formalization notes:** This supplies the coordinate bounds for the induced relation. -/
theorem partition_part_subset {P A C : V} (hP : IsPartition P A)
    (hC : C ∈ˢ P) : C ⊆ˢ A :=
  fun _ hx => hP.2.2 ▸ mem_sUnion.mpr ⟨C, hC, hx⟩

/-- **Source:** Jech, Chapter 1, p. 12, pairwise disjoint parts.
**Statement:** Two parts of a partition sharing an element are equal.
**Proof idea:** Otherwise pairwise disjointness contradicts the shared element.
**Formalization notes:** Classical reasoning is only propositional here. -/
theorem partition_parts_eq_of_common_member {P A C D x : V}
    (hP : IsPartition P A) (hC : C ∈ˢ P) (hD : D ∈ˢ P)
    (hxC : x ∈ˢ C) (hxD : x ∈ˢ D) : C = D := by
  classical
  by_cases h : C = D
  · exact h
  · exact False.elim (hP.2.1 C D hC hD h x hxC hxD)

/-!
## A partition determines an equivalence relation

Start instead with a partition $P$ of $A$. Define a relation by saying
that two elements belong to a common part:

$$x\sim_P y\quad\Longleftrightarrow\quad
\exists C\in P\ (x\in C\ \text{and}\ y\in C).$$

**Proposition.** The displayed condition defines an equivalence
relation on $A$.

<details class="proof" markdown="1">
<summary>Proof</summary>

Every part is a subset of $A$, because its members lie in
$\bigcup P=A$. The related pairs therefore belong to $A\times A$,
and Separation gives a set relation on that carrier.

To check reflexivity, take $x\in A$. Coverage supplies a part containing
$x$, and that part witnesses $x\sim_P x$. Symmetry follows by
exchanging the two membership statements in the same part.

For transitivity, suppose $x$ and $y$ lie in a part $C$, while $y$ and
$z$ lie in a part $D$. Both $C$ and $D$ contain $y$. If they were
distinct, pairwise disjointness would forbid this common member.
Therefore $C=D$, and this one part contains both $x$ and $z$.
It witnesses $x\sim_P z$.

</details>

The disjointness requirement is essential. Without pairwise disjointness,
common-part membership need not be transitive:
the overlapping parts $\{a,b\}$ and $\{b,c\}$ relate $a$ to $b$
and $b$ to $c$, but do not relate $a$ to $c$ when the three labels are
distinct. This explains why arbitrary coverings of a set do not play
the same role as partitions.
-/

/-- **Source:** Jech, Chapter 1, p. 12, relation induced by a partition.
**Definition:** Two carrier elements are related when some part contains both.
**Rationale:** The product of the carrier bounds this binary relation.
**Formalization notes:** The partition hypothesis is supplied to its laws. -/
noncomputable def partitionRelation (P A : V) : V :=
  sep (prod A A) (fun p => ∃ x y, p = kpair x y ∧
    ∃ C, C ∈ˢ P ∧ x ∈ˢ C ∧ y ∈ˢ C)

/-- **Source:** Jech, Chapter 1, p. 12, induced-relation membership.
**Statement:** For a partition, relatedness is exactly membership in a common
part. **Proof idea:** A common part puts both coordinates in the carrier; pair
injectivity identifies the coordinates in the defining Separation predicate.
**Formalization notes:** The partition hypothesis removes redundant product bounds. -/
theorem kpair_mem_partitionRelation {P A x y : V} (hP : IsPartition P A) :
    kpair x y ∈ˢ partitionRelation P A ↔
      ∃ C, C ∈ˢ P ∧ x ∈ˢ C ∧ y ∈ˢ C := by
  constructor
  · intro h
    obtain ⟨_, a, b, he, C, hC, hx, hy⟩ := mem_sep.mp h
    obtain ⟨rfl, rfl⟩ := kpair_inj he
    exact ⟨C, hC, hx, hy⟩
  · rintro ⟨C, hC, hx, hy⟩
    exact mem_sep.mpr
      ⟨kpair_mem_prod.mpr
        ⟨partition_part_subset hP hC x hx, partition_part_subset hP hC y hy⟩,
        x, y, rfl, C, hC, hx, hy⟩

/-- **Source:** Jech, Chapter 1, p. 12, partitions induce equivalences.
**Statement:** Common-part membership defines an equivalence relation on the
partitioned set. **Proof idea:** Coverage gives reflexivity, symmetry is immediate,
and a shared middle element identifies the two parts in a transitivity proof.
**Formalization notes:** This proves the book's converse construction. -/
theorem partitionRelation_isEquivalence {P A : V} (hP : IsPartition P A) :
    IsEquivalenceOn (partitionRelation P A) A := by
  refine ⟨sep_subset, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp (hP.2.2.symm ▸ hx)
    exact (kpair_mem_partitionRelation hP).mpr ⟨C, hC, hxC, hxC⟩
  · intro x y _ _ hxy
    obtain ⟨C, hC, hxC, hyC⟩ := (kpair_mem_partitionRelation hP).mp hxy
    exact (kpair_mem_partitionRelation hP).mpr ⟨C, hC, hyC, hxC⟩
  · intro x y z _ _ _ hxy hyz
    obtain ⟨C, hC, hxC, hyC⟩ := (kpair_mem_partitionRelation hP).mp hxy
    obtain ⟨D, hD, hyD, hzD⟩ := (kpair_mem_partitionRelation hP).mp hyz
    obtain rfl := partition_parts_eq_of_common_member hP hC hD hyC hyD
    exact (kpair_mem_partitionRelation hP).mpr ⟨C, hC, hxC, hzD⟩

/-!
## The constructions recover the original objects

**Proposition.** Forming a quotient partition and forming the
common-part equivalence relation are inverse constructions. Starting
from a partition $P$ returns $P$; starting from an equivalence
relation $R$ returns $R$.

<details class="proof" markdown="1">
<summary>Proof</summary>

Suppose $C$ is a part of $P$ and $x\in C$. Its class under the induced
relation is exactly $C$. Every $y\in C$ shares the part $C$ with $x$,
so belongs to $[x]_{\sim_P}$. Conversely, if $y$ is related to $x$,
a part $D$ contains both. The parts $D$ and $C$ meet at $x$, so they
are equal and $y\in C$.

It follows that taking all classes of the induced relation returns
$P$. Every class is the part containing its representative. Every
part is a class because it is nonempty and therefore has some member
to serve as a representative. This reasoning treats one part at a
time; it does not choose a representative simultaneously for every part.

We also recover an equivalence relation from its quotient partition.
If $xRy$, then $x$ and $y$ both belong to $[y]_R$, so the quotient's
common-part relation relates them. Conversely, suppose they both lie
in a class $[z]_R$. We have $xRz$ and $yRz$; symmetry changes the
second statement to $zRy$, and transitivity gives $xRy$.

</details>

The two descriptions of grouping therefore agree completely: starting
with either a partition or an equivalence relation, passing to the
other description and back returns the original object.

Throughout this discussion the carrier $A$ has been a set. That supplied
the power-set bound for the quotient and the product bound for the
relation. Equivalence relations can also be described on proper
classes, but their equivalence classes need not be sets. The class
version requires us to retain that distinction rather than assume a
quotient set exists automatically.
-/

/-- **Source:** Jech, Chapter 1, p. 12, equivalence-partition correspondence.
**Statement:** The equivalence class of a member of a partition part is that part.
**Proof idea:** A second part meeting it must be equal by disjointness; conversely
all members of the part are related. **Formalization notes:** This verifies that
the converse construction recovers the original pieces. -/
theorem equivClass_partitionRelation {P A C x : V} (hP : IsPartition P A)
    (hC : C ∈ˢ P) (hx : x ∈ˢ C) :
    equivClass (partitionRelation P A) A x = C := by
  apply ext
  intro z
  constructor
  · intro hz
    obtain ⟨_, hzx⟩ := mem_equivClass.mp hz
    obtain ⟨D, hD, hzD, hxD⟩ := (kpair_mem_partitionRelation hP).mp hzx
    have he := partition_parts_eq_of_common_member hP hD hC hxD hx
    exact he ▸ hzD
  · intro hz
    exact mem_equivClass.mpr
      ⟨partition_part_subset hP hC z hz,
        (kpair_mem_partitionRelation hP).mpr ⟨C, hC, hz, hx⟩⟩

/-- **Source:** Jech, Chapter 1, p. 12, equivalence-partition correspondence.
**Statement:** Taking the quotient of the relation induced by a partition returns
that partition. **Proof idea:** Every class is the part containing its representative,
and each nonempty part supplies a representative.
**Formalization notes:** This strengthens the asserted converse with an explicit inverse law. -/
theorem quotient_partitionRelation {P A : V} (hP : IsPartition P A) :
    quotient (partitionRelation P A) A = P := by
  apply ext
  intro C
  constructor
  · intro hC
    obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hC
    obtain ⟨D, hD, hxD⟩ := mem_sUnion.mp (hP.2.2.symm ▸ hx)
    rw [equivClass_partitionRelation hP hD hxD]
    exact hD
  · intro hC
    obtain ⟨x, hx⟩ := hP.1 C hC
    exact mem_quotient.mpr
      ⟨x, partition_part_subset hP hC x hx,
        (equivClass_partitionRelation hP hC hx).symm⟩

/-- **Source:** Jech, Chapter 1, p. 12, equivalence-partition correspondence.
**Statement:** The partition into equivalence classes induces the original
relation. **Proof idea:** Common-class membership is equivalent to relatedness by
symmetry and transitivity. **Formalization notes:** Together with the other inverse
law this verifies both constructions at the set-coded level. -/
theorem partitionRelation_quotient {R A : V} (hR : IsEquivalenceOn R A) :
    partitionRelation (quotient R A) A = R := by
  have hP := quotient_isPartition hR
  apply ext
  intro p
  constructor
  · intro hp
    obtain ⟨x, y, rfl⟩ :=
      (prod_isRelation A A).mono (show partitionRelation (quotient R A) A ⊆ˢ
        prod A A from sep_subset) p hp
    obtain ⟨C, hC, hxC, hyC⟩ := (kpair_mem_partitionRelation hP).mp hp
    obtain ⟨z, hz, rfl⟩ := mem_quotient.mp hC
    obtain ⟨hx, hxz⟩ := mem_equivClass.mp hxC
    obtain ⟨hy, hyz⟩ := mem_equivClass.mp hyC
    exact hR.2.2.2 x z y hx hz hy hxz (hR.2.2.1 y z hy hz hyz)
  · intro hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp (hR.1 p hp)
    exact (kpair_mem_partitionRelation hP).mpr
      ⟨equivClass R A y, mem_quotient.mpr ⟨y, hy, rfl⟩,
        mem_equivClass.mpr ⟨hx, hp⟩, mem_own_equivClass hR hy⟩

end Jech.Chapter01
