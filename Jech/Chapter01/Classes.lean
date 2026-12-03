import Jech.Chapter01.Elementary
import Jech.Foundations.ReplacementBridge

/-!
## Classes are a language for conditions

A class lets us speak about the objects satisfying a condition without
first proving that they form a set. If $C$ is described by a predicate
$P$, writing $x\in C$ means that $P(x)$ holds. The class notation packages
our discussion; it does not automatically supply another object that can
serve as an element of a set.

For example, it is convenient to speak about the class of all sets, or
about the class of all objects with a certain property. We may quantify
over possible members, compare such classes, and form new class
conditions. Before treating one of these classes as a set, however, we
must exhibit a set with exactly those members.

This is why the distinction is useful rather than merely restrictive.
We can describe an object first and then search for a set bound or a
construction principle that realizes the description. Many apparently
informal set-theoretic arguments become clearer when those two steps are
kept visible.
-/

universe u
namespace Jech.Chapter01
open ConLeche ConLeche.SetTheory
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech p.5, Classes.
**Definition:** A class is represented externally by a predicate on sets.
**Rationale:** Membership in an informal class means satisfaction of its defining condition.
**Formalization:** This carrier includes nondefinable external predicates. `DefinableClass` in the language module records first-order definability separately; textbook sets themselves still inhabit `V`. -/
abbrev Class (V : Type u) := V → Prop

/-!
### Equality and inclusion of classes

Two classes are equal when they have the same members. Their formulas need
not be written alike. The conditions “$x$ belongs to both $A$ and $B$” and
“$x$ belongs to both $B$ and $A$,” for instance, describe the same class
because conjunction is symmetric.

Class inclusion is likewise pointwise: $C\subseteq D$ means that every
member of $C$ is a member of $D$. It is non-strict inclusion, so a class is
included in itself. The *universal class* contains every set and is
therefore an upper bound for all classes in this sense. We use the word
“class” deliberately; no universal *set* has been asserted.

The formal predicate representation turns equality of classes into
pointwise logical equivalence. The reader-facing content is simply that
the class is determined by which sets satisfy its condition.
-/

omit [SetTheory V] in
/-- **Source:** Jech p.5, equality of classes.
**Statement:** Two predicate classes are equal precisely when they agree on every set.
**Proof idea:** Function and proposition extensionality turn pointwise logical equivalence into equality.
**Formalization:** The use of `propext` is an ambient logical principle, not set-theoretic Choice. -/
theorem class_ext_iff {C D : Class V} : C = D ↔ ∀ x, C x ↔ D x :=
  ⟨fun h => h ▸ fun _ => Iff.rfl, fun h => funext fun x => propext (h x)⟩

/-- **Source:** Jech p.6, universal class.
**Definition:** The universal class contains every set.
**Rationale:** Its membership predicate is truth.
**Formalization:** A predicate on `V` is not an element of `V`. -/
def universalClass : Class V := fun _ => True

/-- **Source:** Jech p.6, subclass.
**Definition:** One class is included in another when membership in the first implies membership in the second.
**Rationale:** This extends non-strict set inclusion to predicates.
**Formalization:** The quantifier ranges over the ConLeche set universe. -/
def ClassSubset (C D : Class V) : Prop := ∀ x, C x → D x

/-!
### Combining conditions

The familiar Boolean operations can first be defined on classes:

$$
\begin{aligned}
C\cap D&=\{x:x\in C\land x\in D\},\\
C\cup D&=\{x:x\in C\lor x\in D\},\\
C-D&=\{x:x\in C\land x\notin D\}.
\end{aligned}
$$

These definitions always make sense as conditions. They do not need
existence axioms for new sets. When $C$ and $D$ have set representatives,
we can later ask which axioms ensure that these combined conditions also
have set representatives.

There are also operations involving the members of member sets. The class
$\bigcup C$ contains $x$ when there is a set $a$ in $C$ with $x\in a$.
The class $\bigcap C$ contains $x$ when $x$ belongs to every set in $C$.
The first description is existential and the second universal. This small
logical difference explains an important exceptional case: if $C$ has no
members, its intersection condition is satisfied by every set. An empty
class intersection is therefore the universal class, not a set whose
existence we are entitled to assume.
-/

/-- **Source:** Jech p.6, class intersection.
**Definition:** Class intersection is the conjunction of its two membership predicates.
**Rationale:** An element must satisfy both class conditions.
**Formalization:** No assertion of set-sizedness is built into this operation. -/
def classInter (C D : Class V) : Class V := fun x => C x ∧ D x

/-- **Source:** Jech p.6, class union.
**Definition:** Class union is the disjunction of the two membership predicates.
**Rationale:** Either class supplies a member.
**Formalization:** This constructs an external predicate only. -/
def classUnion (C D : Class V) : Class V := fun x => C x ∨ D x

/-- **Source:** Jech p.6, class difference.
**Definition:** Class difference keeps members of the first class outside the second.
**Rationale:** It combines membership and nonmembership.
**Formalization:** This uses logical negation on predicates. -/
def classDiff (C D : Class V) : Class V := fun x => C x ∧ ¬ D x

/-- **Source:** Jech p.6, union of a class.
**Definition:** The union of a class contains the members of its member sets.
**Rationale:** An existential set witness expresses the union operation.
**Formalization:** The result can remain a proper class. -/
def classBigUnion (C : Class V) : Class V := fun x => ∃ a, C a ∧ x ∈ˢ a

/-- **Source:** Jech p.8, intersection of a nonempty class.
**Definition:** The intersection predicate requires membership in every set of the class.
**Rationale:** For a nonempty class a chosen member supplies a set bound.
**Formalization:** The predicate is also defined for the empty class, where it is universal; a set representative is proved only under nonemptiness. -/
def classBigInter (C : Class V) : Class V := fun x => ∀ a, C a → x ∈ˢ a

/-!
## When a class is a set

Every set $A$ determines a class, namely the condition $x\in A$. This
assignment loses no information: sets determining the same class are
equal.

<details class="proof" markdown="1">
<summary>Proof</summary>

If $A$ and $B$ determine the same class, they have the same members.
Extensionality gives $A=B$.

</details>

Conversely, a class $C$ is *set-sized* when there is a set $A$ such that
$x\in C$ exactly when $x\in A$. Such an $A$ is a set representative of
$C$, and the preceding injectivity claim says that it is unique. A class
with no set representative is a *proper class*.

The word “proper” should not be read as saying that the condition is vague
or defective. Russell's class and the universal class are completely
precise conditions. Properness says that the particular condition cannot
be represented by a set. Nor does a proper class become a very large set
that we may use as an ordinary member of another set. Its role remains
that of a condition on the sets already in our universe.
-/

/-- **Source:** Jech p.6, sets as classes.
**Definition:** A set determines the class of its members.
**Rationale:** This is the canonical embedding of sets into predicate classes.
**Formalization:** It changes the level of representation, not the underlying membership relation. -/
def classOf (a : V) : Class V := fun x => x ∈ˢ a

/-- **Source:** Jech p.6, uniqueness of a set's class representative.
**Statement:** Sets with equal associated classes are equal.
**Proof idea:** Class equality gives agreement of membership and set extensionality gives equality.
**Formalization:** This proves the embedding is injective. -/
theorem classOf_injective {a b : V} (h : classOf a = classOf b) : a = b :=
  SetTheory.ext fun x => (class_ext_iff.mp h) x

/-- **Source:** Jech p.6, set classes and proper classes.
**Definition:** A class is set-sized if one set has exactly its members.
**Rationale:** This is the precise meaning of an informal class being a set.
**Formalization:** Existence of a representative is a proposition, not an automatic coercion. -/
def IsSetClass (C : Class V) : Prop := ∃ a : V, ∀ x, C x ↔ x ∈ˢ a

/-- **Source:** Jech p.6, proper class.
**Definition:** A proper class has no set representative.
**Rationale:** This is the negation of set-sizedness.
**Formalization:** It is a property of an external predicate. -/
def ProperClass (C : Class V) : Prop := ¬ IsSetClass C

/-- **Source:** Jech p.6, every set is a class.
**Statement:** The class associated to a set is set-sized.
**Proof idea:** The original set is its representative.
**Formalization:** This checks the embedding against the set-sizedness predicate. -/
theorem classOf_isSet (a : V) : IsSetClass (classOf a) := ⟨a, fun _ => Iff.rfl⟩

/-!
### A bound turns a class description into a set

**Claim.** A class contained in a set has a set representative. In
particular, the intersection of any class $C$ with a set $A$ has a set
representative, even when $C$ is proper. This is the precise content of
the phrase “a subclass of a set is a set.”

<details class="proof" markdown="1">
<summary>Proof</summary>

Suppose every member of a class $C$ lies in a set $A$. Separation applied
to the membership condition for $C$ gives

$$B=\{x\in A:x\in C\}.$$

Because $A$ already contains every member of $C$, this extra bound removes
nothing from the class. Thus $B$ represents $C$.

For the particular class $C\cap A$, every member lies in $A$, so the
same bound gives a set representative. This localizes an unbounded
description; it does not establish that the whole class $C$ is small.

</details>

**Claim.** The intersection of a nonempty class of sets has a set
representative. Nonemptiness is essential: the intersection condition for
an empty class describes the universal class.

<details class="proof" markdown="1">
<summary>Proof</summary>

Choose one member $A$ of the class. Anything lying in every member
certainly lies in $A$, which supplies the bound. Separate from $A$ those
objects lying in all the other members as well. The nonemptiness
hypothesis supplies exactly the bound that was unavailable for the empty
class.

</details>

For a class consisting of the two sets $A$ and $B$, its class
intersection is represented by the ordinary binary intersection $A\cap B$.

<details class="proof" markdown="1">
<summary>Proof</summary>

The class intersection condition says “belongs to $A$ and belongs to
$B$,” which is precisely the membership condition of $A\cap B$. This
checks that the general class language agrees with the elementary
operation.

</details>
-/

/-- **Source:** Jech p.8, a subclass of a set is a set.
**Statement:** Any class contained in the member class of a set has a set representative.
**Proof idea:** Separate the class predicate from that set; containment removes the redundant bound.
**Formalization:** This is the semantic Separation bridge for arbitrary external classes. -/
theorem subclass_isSet {C : Class V} {A : V} (h : ClassSubset C (classOf A)) :
    IsSetClass C := by
  refine ⟨sep A C, fun x => ?_⟩
  exact ⟨fun hx => mem_sep.mpr ⟨h x hx, hx⟩, fun hx => (mem_sep.mp hx).2⟩

/-- **Source:** Jech p.8, intersection of a class with a set.
**Statement:** Intersecting any class with a set produces a set-sized class.
**Proof idea:** Its members already lie in the set, so apply bounded Separation.
**Formalization:** This does not require that the original class be set-sized. -/
theorem class_inter_set_isSet (C : Class V) (A : V) :
    IsSetClass (classInter C (classOf A)) :=
  subclass_isSet fun _ h => h.2

/-- **Source:** Jech p.8, intersection of a nonempty class.
**Statement:** The intersection of a nonempty class of sets is a set-sized class.
**Proof idea:** Choose one member of the class to bound the intersection, then separate.
**Formalization:** Choosing one witness from a proved existential does not manufacture a family of choices. Nonemptiness is essential. -/
theorem nonempty_class_intersection_isSet {C : Class V} (hC : ∃ A, C A) :
    IsSetClass (classBigInter C) := by
  obtain ⟨A, hA⟩ := hC
  exact subclass_isSet (A := A) fun _ h => h A hA

/-- **Source:** Jech p.8, binary intersection as intersection of a pair.
**Statement:** The class intersection of the unordered pair of two sets is represented by their binary intersection.
**Proof idea:** Testing the universal intersection condition on each of the two members gives the two conjuncts, and conversely.
**Formalization:** No totalized empty-family intersection is used. -/
theorem pair_class_intersection (a b : V) :
    classBigInter (classOf (upair a b)) = classOf (inter a b) := by
  apply class_ext_iff.mpr
  intro x
  constructor
  · intro h
    exact mem_inter.mpr ⟨h a (mem_upair_left _ _), h b (mem_upair_right _ _)⟩
  · intro h c hc
    rcases mem_upair.mp hc with rfl | rfl
    · exact (mem_inter.mp h).1
    · exact (mem_inter.mp h).2

/-!
## Russell's obstruction and the universal class

The condition $x\notin x$ defines a class. The assertion that this class
has a set representative is false:

**Claim.** There is no set $R$ such that, for every set $x$,

$$x\in R\quad\Longleftrightarrow\quad x\notin x.$$

Consequently unrestricted comprehension is false.

<details class="proof" markdown="1">
<summary>Proof</summary>

If $R$ were such a representative, substituting $R$ into its own
membership law would give

$$R\in R\quad\Longleftrightarrow\quad R\notin R.$$

First suppose $R\in R$. The forward implication says $R\notin R$, a
contradiction, so in fact $R\notin R$. But the reverse implication now
gives $R\in R$, another contradiction. The assumed representative
cannot exist. In particular, unrestricted comprehension fails when
applied to this one condition.

</details>

**Claim.** No set contains every set. Equivalently, the universal class
is a proper class.

<details class="proof" markdown="1">
<summary>Proof</summary>

Suppose a set $U$ contained every set. Separation within $U$ could
select precisely its non-self-members. Since every set lies in $U$, that
separated set would represent the entire Russell class. The preceding
contradiction therefore also rules out $U$.

</details>

The first claim is a logical obstruction to a particular membership
specification. The second also uses Separation. These are distinct
dependency claims; neither argument asserts that every bounded class
description is contradictory.
-/

/-- **Source:** Jech p.4, item 1.11, Russell's paradox.
**Statement:** No set has as its members exactly the sets which are not members of themselves.
**Proof idea:** Test its defining membership equivalence on that same set; either answer contradicts itself.
**Formalization:** This is a logical diagonal argument and does not use Regularity, Separation, or a universe-chain field. -/
theorem russell_no_set : ¬ ∃ R : V, ∀ x, x ∈ˢ R ↔ ¬ x ∈ˢ x := by
  rintro ⟨R, hR⟩
  have hnot : ¬ R ∈ˢ R := fun h => (hR R).mp h h
  exact hnot ((hR R).mpr hnot)

/-- **Source:** Jech p.4, item 1.10.
**Statement:** Unrestricted comprehension for every predicate is false.
**Proof idea:** Instantiate it with the predicate of not being a self-member.
**Formalization:** This refutes the proposed principle rather than adding it as an axiom. -/
theorem unrestricted_comprehension_false :
    ¬ (∀ P : V → Prop, ∃ A : V, ∀ x, x ∈ˢ A ↔ P x) :=
  fun h => russell_no_set (h fun x => ¬ x ∈ˢ x)

/-- **Source:** Jech pp.4,8, nonexistence of the set of all sets.
**Statement:** No set contains every set.
**Proof idea:** If such a set existed, separate its non-self-members and apply Russell's contradiction.
**Formalization:** Follows the book's Separation argument, without replacing it by an appeal to Regularity. -/
theorem no_universal_set : ¬ ∃ U : V, ∀ x, x ∈ˢ U := by
  rintro ⟨U, hU⟩
  apply russell_no_set (V := V)
  refine ⟨sep U (fun x => ¬ x ∈ˢ x), fun x => ?_⟩
  exact ⟨fun h => (mem_sep.mp h).2, fun h => mem_sep.mpr ⟨hU x, h⟩⟩

/-- **Source:** Jech p.8, universal class is proper.
**Statement:** The universal class admits no set representative.
**Proof idea:** A representative would contain every set, contradicting the preceding result.
**Formalization:** Keeps proper classes external to the set universe. -/
theorem universalClass_proper : ProperClass (universalClass : Class V) := by
  rintro ⟨U, hU⟩
  exact no_universal_set ⟨U, fun x => (hU x).mp True.intro⟩

/-!
### Exercise 1.2: a set cannot contain all its subsets

**Statement.** Prove that there is no set $X$ for which

$$\mathcal P(X)\subseteq X.$$

The proposed inclusion says that every subset of $X$ is also an element
of $X$. It is different from the always true assertion
$X\in\mathcal P(X)$.

<details class="proof" markdown="1">
<summary>Solution</summary>

Assume the proposed inclusion and separate the set

$$D=\{x\in X:x\notin x\}.$$

By construction $D\subseteq X$, so $D\in\mathcal P(X)$. The proposed
inclusion then puts $D$ in $X$. Now the defining condition for $D$ applies
to $D$ itself and says that $D\in D$ exactly when $D\notin D$. This is
Russell's contradiction again. Explicitly, $D\in D$ would imply its own
negation, so $D\notin D$; that negation, together with $D\in X$, then
implies $D\in D$.

The argument is worth remembering as a pattern. A purportedly exhaustive
collection supplies a place for a diagonal object; the object's definition
then makes it disagree with the behavior that its assigned place demands.
Here we need only the particular power-set claim above. The later theory
of cardinality will give a broader setting for diagonal arguments.

</details>
-/

/-- **Source:** Jech p.13, Exercise 1.2.
**Statement:** No set includes its own power set.
**Proof idea:** The subset of non-self-members would be a member of the power set, hence of the original set; its self-membership then contradicts its defining predicate.
**Formalization:** This uses Separation and Power Set, with no Regularity shortcut. -/
theorem power_not_subset (X : V) : ¬ power X ⊆ˢ X := by
  intro h
  let R := sep X (fun x => ¬ x ∈ˢ x)
  have hRX : R ∈ˢ X := h R (mem_power.mpr sep_subset)
  have hn : ¬ R ∈ˢ R := fun hh => (mem_sep.mp hh).2 hh
  exact hn (mem_sep.mpr ⟨hRX, hn⟩)

/-!
### Classes with more than one coordinate

A binary condition $R(x,y)$ can be treated as a relation between sets.
After ordered pairs have been constructed, we can also describe its graph
class, consisting of the pairs $(x,y)$ satisfying that condition. These
are two presentations of the same relational information.

For a class $C$ of inputs, its image under $R$ is described by

$$R[C]=\{y:(\exists x\in C)\,R(x,y)\}.$$

This makes sense for any relation, but it need not describe a set.

**Claim.** If $C$ is represented by a set and $R$ is single-valued, its
image has a set representative. Single-valuedness cannot be dropped from
this general assertion.

<details class="proof" markdown="1">
<summary>Proof</summary>

Apply Replacement to the input set representing $C$. Its exact output
membership condition is precisely the displayed class-image condition.
Without single-valuedness, even one input could be related to every set,
so the image of the singleton containing that input would be the universal
class. The universal class has no set representative.

</details>

We will develop the corresponding operations on set-coded relations first.
The later section on class relations will then explain exactly which
constructions survive when no set bound for the whole graph is available.
-/

/-- **Source:** Jech pp.11–12, class relation.
**Definition:** A binary class relation is an external predicate in two set variables.
**Rationale:** Applying it to two coordinates expresses membership of their ordered pair in an informal graph.
**Formalization:** `classRelationGraph` supplies that graph explicitly. -/
abbrev ClassRelation (V : Type u) := V → V → Prop

/-- **Source:** Jech p.11, class relations.
**Definition:** The graph class of a binary predicate contains its related ordered pairs.
**Rationale:** This connects the two-coordinate predicate and the textbook class of pairs.
**Formalization:** The graph is a class predicate, not automatically a set. -/
def classRelationGraph (R : ClassRelation V) : Class V :=
  fun p => ∃ x y, R x y ∧ p = kpair x y

/-- **Source:** Jech pp.11–12, class-function image.
**Definition:** The image of a class under a class relation consists of outputs related to one of its members.
**Rationale:** Existential quantification captures graph image for partial as well as total relations.
**Formalization:** Set-sizedness follows separately from Replacement under single-valuedness and a set domain bound. -/
def classImage (R : ClassRelation V) (C : Class V) : Class V :=
  fun y => ∃ x, C x ∧ R x y

/-- **Source:** Jech p.13, Replacement for class images.
**Statement:** A single-valued class relation maps the member class of any set to a set-sized class.
**Proof idea:** Apply the partial Replacement bridge and use its exact membership specification.
**Formalization:** Single-valuedness is the precise textbook antecedent; totality is not assumed. -/
theorem class_function_image_isSet {R : ClassRelation V}
    (hR : Jech.Foundations.SingleValued R) (A : V) :
    IsSetClass (classImage R (classOf A)) := by
  obtain ⟨B, hB⟩ := Jech.Foundations.replacement_for_functional_relation R hR A
  exact ⟨B, fun y => (hB y).symm⟩

end Jech.Chapter01
