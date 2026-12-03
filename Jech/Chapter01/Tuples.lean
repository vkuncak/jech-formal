import Jech.Chapter01.Functions
import Jech.Chapter01.ClassRelations
import Init.Data.Fin.Lemmas

/-!
# Tuples, finite products, and several arguments

An ordered pair remembers which coordinate comes first. Once its equality
law is established, longer ordered tuples can be built from pairs without
adding any new kind of object. We follow the chapter's convention of
associating to the left:

$$(a,b,c)=((a,b),c),\qquad
(a,b,c,d)=(((a,b),c),d).$$

Every displayed tuple is therefore a set obtained by finitely many
Kuratowski-pair constructions. The parentheses specify its encoding;
they are not merely typographical grouping that can be moved freely.

This section treats every positive finite arity. A one-coordinate tuple
is identified with its sole coordinate, so the recursion reaches the
ordinary pair at arity two. In the formal declarations, the index `n`
means arity $n+1$. That convention rules out the empty tuple without
requiring a separate positivity hypothesis. When speaking mathematically
below, we call the actual positive number of coordinates $r$.

Three constructions will use the same encoding: finite Cartesian products,
relations with several coordinates, and functions with several arguments.
Finally we extend those constructions to classes and explain why one tuple
can package a finite list of parameters.
-/

namespace Jech.Chapter01

open ConLeche ConLeche.SetTheory

universe u
variable {V : Type u} [SetTheory V]

/-!
## Equality remembers every coordinate

For $r>1$, the recursive definition is

$$(a_1,\ldots,a_r)=((a_1,\ldots,a_{r-1}),a_r).$$

**Proposition.** Two tuples of the same positive arity are equal if and
only if their corresponding coordinates are equal.

<details class="proof" markdown="1">
<summary>Proof</summary>

At arity one, the assertion is equality of the sole coordinates. For the
successor step, equality of the two outer ordered pairs identifies both
the encoded prefixes and the final coordinates. The induction hypothesis
then identifies each coordinate of the prefixes. This proves one direction.
For the other, equal coordinates give equal prefixes, and pairing equal
prefixes with equal final coordinates gives equal tuples.

</details>

The qualification “of the same arity” is essential. The triple $(a,b,c)$
is, by definition, also the pair $((a,b),c)$. There is no separate tag in
the set encoding that records the number of coordinates. The equality
law is applied after fixing the intended length; it does not claim to
recover that length from an arbitrary set.

The finite coordinate indices used to state the theorem simply organize
its inputs. They do not replace the encoded tuple by a different
mathematical object: the output remains one set in the same universe as
its coordinates.
-/

/--
**Source:** Jech, Chapter 1, p. 7, finite ordered tuples.
**Definition.** Encode a nonempty finite tuple by repeatedly pairing the
encoded prefix with its final coordinate. **Rationale.** This is Jech's
left-associated construction. **Formalization.** `n` is one less than the
arity; a one-coordinate tuple is identified with its coordinate.
-/
noncomputable def tuple : (n : Nat) → (Fin (n + 1) → V) → V
  | 0, a => a 0
  | n + 1, a => kpair (tuple n (fun i => a i.castSucc)) (a (Fin.last (n + 1)))

/--
**Source:** Jech, Chapter 1, p. 7, equality of ordered tuples.
**Statement.** Two tuples of the same positive arity are equal exactly when
all corresponding coordinates are equal. **Proof.** Induct on the arity;
ordered-pair injectivity identifies the prefix and final coordinate.
**Formalization.** This makes no assertion about tuples of different lengths.
**Axiom note.** Uses Pairing and Extensionality through Kuratowski injectivity.
-/
theorem tuple_eq_iff {n : Nat} {a b : Fin (n + 1) → V} :
    tuple n a = tuple n b ↔ ∀ i, a i = b i := by
  induction n with
  | zero =>
    constructor
    · intro h i
      rw [Fin.fin_one_eq_zero i]
      exact h
    · intro h
      exact h 0
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨hprefix, hlast⟩ := kpair_inj h
      have hp := ih.mp hprefix
      intro i
      exact Fin.lastCases hlast (fun j => hp j) i
    · intro h
      have he : a = b := funext h
      rw [he]

/-!
## Products with finitely many factors

The product of several sets is built with the same left-associated
recursion as tuples:

$$A_1\times\cdots\times A_r
=(A_1\times\cdots\times A_{r-1})\times A_r.$$

For one factor the product is that factor itself. Each further step is
the binary Cartesian-product construction already justified by Power Set
and Separation, so the result is a set.

The matching recursions give the expected coordinate description:

$$(a_1,\ldots,a_r)\in A_1\times\cdots\times A_r
\quad\Longleftrightarrow\quad
 a_1\in A_1,\ldots,a_r\in A_r.$$

<details class="proof" markdown="1">
<summary>Proof of the coordinate membership law</summary>

For the induction step, membership in the outer binary product says that
the prefix tuple belongs to the prefix product and the last coordinate
belongs to the last factor. Applying the induction hypothesis to the
prefix yields all the remaining coordinate conditions. Conversely,
those conditions put the prefix in its product, and binary-product
membership then puts the full tuple in the full product.

</details>

There is also an existence assertion hidden in the familiar notation:
**every** member of the product has such a tuple representation.

<details class="proof" markdown="1">
<summary>Proof that every product member is a tuple</summary>

To see this, unpack a member of the final binary product into a prefix member
and a last coordinate. Recursively unpack the prefix member, then append
the last coordinate. This gives all the required witnesses and proves
that the product has no additional, unrepresented members.

</details>

For example, membership in $(A\times B)\times C$ describes an object
$((a,b),c)$ with $a\in A$, $b\in B$, and $c\in C$. The differently nested
product $A\times(B\times C)$ uses objects $(a,(b,c))$. The present convention
keeps these encodings distinct; a change of parentheses would require a
specified correspondence between them.
-/

/--
**Source:** Jech, Chapter 1, p. 10, finite Cartesian products.
**Definition.** A product with positive finite arity is formed by repeatedly
taking the binary product of its prefix and final factor.
**Rationale.** It matches the book's left-associated product convention.
**Formalization.** The factors are externally indexed, while the product
itself is an element of `V`.
-/
noncomputable def nfoldProd : (n : Nat) → (Fin (n + 1) → V) → V
  | 0, A => A 0
  | n + 1, A => prod (nfoldProd n (fun i => A i.castSucc)) (A (Fin.last (n + 1)))

/--
**Source:** Jech, Chapter 1, p. 10, coordinate description of products.
**Statement.** A coded tuple belongs to a finite product exactly when every
coordinate belongs to its corresponding factor.
**Proof.** Induct on the arity and use the binary product membership law.
**Formalization.** The positive arity on both sides is the same.
**Axiom note.** Uses the bounded set construction of binary products.
-/
theorem tuple_mem_nfoldProd {n : Nat} {A a : Fin (n + 1) → V} :
    tuple n a ∈ˢ nfoldProd n A ↔ ∀ i, a i ∈ˢ A i := by
  induction n with
  | zero =>
    constructor
    · intro h i
      rw [Fin.fin_one_eq_zero i]
      exact h
    · intro h
      exact h 0
  | succ n ih =>
    change kpair (tuple n (fun i => a i.castSucc)) (a (Fin.last (n + 1))) ∈ˢ
      prod (nfoldProd n (fun i => A i.castSucc)) (A (Fin.last (n + 1))) ↔ _
    rw [kpair_mem_prod, ih]
    constructor
    · rintro ⟨hp, hl⟩ i
      exact Fin.lastCases hl (fun j => hp j) i
    · intro h
      exact ⟨fun i => h i.castSucc, h (Fin.last (n + 1))⟩

private theorem coordinates_of_mem {n : Nat} {A : Fin (n + 1) → V} {p : V}
    (hp : p ∈ˢ nfoldProd n A) :
    ∃ a : Fin (n + 1) → V, (∀ i, a i ∈ˢ A i) ∧ p = tuple n a := by
  induction n generalizing p with
  | zero =>
    refine ⟨fun _ => p, ?_, rfl⟩
    intro i
    rw [Fin.fin_one_eq_zero i]
    exact hp
  | succ n ih =>
    obtain ⟨x, hx, y, hy, hp⟩ := mem_prod.mp hp
    obtain ⟨a, ha, hxa⟩ := ih hx
    let b : Fin (n + 2) → V := Fin.lastCases y a
    refine ⟨b, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [b, Fin.lastCases_last] using hy
      · simpa only [b, Fin.lastCases_castSucc] using ha j
    · have hbprefix : (fun i : Fin (n + 1) => b i.castSucc) = a := by
        funext i
        exact Fin.lastCases_castSucc i
      have hblast : b (Fin.last (n + 1)) = y := Fin.lastCases_last
      rw [hp, hxa]
      change kpair (tuple n a) y =
        kpair (tuple n (fun i => b i.castSucc)) (b (Fin.last (n + 1)))
      rw [hbprefix, hblast]

/--
**Source:** Jech, Chapter 1, p. 10, displayed finite-product formula.
**Statement.** Every member of a finite product is exactly an encoded tuple
whose coordinates lie in the factors, and every such tuple is a member.
**Proof.** Recursively unpack binary-product witnesses for the forward
implication; the coordinate membership theorem gives the reverse implication.
**Formalization.** This asserts existence of the tuple representation for an
arbitrary member, not only a test for already encoded tuples.
-/
theorem mem_nfoldProd {n : Nat} {A : Fin (n + 1) → V} {p : V} :
    p ∈ˢ nfoldProd n A ↔
      ∃ a : Fin (n + 1) → V, (∀ i, a i ∈ˢ A i) ∧ p = tuple n a := by
  constructor
  · exact coordinates_of_mem
  · rintro ⟨a, ha, rfl⟩
    exact tuple_mem_nfoldProd.mpr ha

/-!
### Cartesian powers and relations of higher arity

If all $r$ factors are the same set $A$, their product is the Cartesian
power $A^r$. Its members are exactly the $r$-tuples of elements of $A$.
Thus membership in a Cartesian power means a separate carrier condition
on every coordinate.

An **$r$-ary relation** is a set of encoded $r$-tuples. A relation **on $A$**
is a subset of $A^r$. The latter condition supplies both the tuple
representation and the requirement that every coordinate lie in $A$.
Writing $R(a_1,\ldots,a_r)$ abbreviates membership of the encoded tuple in
$R$; it does not introduce an additional primitive relation symbol into
the underlying set theory.

These definitions impose no further laws on the relation. Reflexivity,
symmetry, or other properties are separate assertions when they make
sense for the intended arity and application.
-/

/--
**Source:** Jech, Chapter 1, p. 10, Cartesian powers.
**Definition.** The positive Cartesian power of a set repeats it as every
factor of a finite product. **Rationale.** It represents tuples all of whose
coordinates lie in the same carrier. **Formalization.** `n` denotes power
`n + 1`, consistently with the tuple and product APIs.
-/
noncomputable def cartesianPower (n : Nat) (A : V) : V :=
  nfoldProd n (fun _ => A)

/--
**Source:** Jech, Chapter 1, p. 10, Cartesian powers.
**Statement.** A tuple belongs to a Cartesian power exactly when all its
coordinates belong to the carrier. **Proof.** Specialize the product law
to the constant family of factors. **Formalization.** This is the precise
meaning of membership in the internal set of positive-length tuples.
-/
theorem tuple_mem_cartesianPower {n : Nat} {A : V} {a : Fin (n + 1) → V} :
    tuple n a ∈ˢ cartesianPower n A ↔ ∀ i, a i ∈ˢ A :=
  tuple_mem_nfoldProd

/--
**Source:** Jech, Chapter 1, p. 10, n-ary relations.
**Definition.** A relation of positive arity is a set all of whose members
are tuples of that arity. **Rationale.** This generalizes a set of ordered
pairs. **Formalization.** Coordinates are witnesses; the relation remains
an element of `V`.
-/
def IsNaryRelation (n : Nat) (R : V) : Prop :=
  ∀ p, p ∈ˢ R → ∃ a : Fin (n + 1) → V, p = tuple n a

/--
**Source:** Jech, Chapter 1, p. 10, n-ary relations on a set.
**Definition.** A relation on a carrier is a subset of its corresponding
Cartesian power. **Rationale.** This bounds every coordinate by the carrier.
**Formalization.** Positive arity is indexed by one less than its value.
-/
def IsNaryRelationOn (n : Nat) (R A : V) : Prop :=
  R ⊆ˢ cartesianPower n A

/--
**Source:** Jech, Chapter 1, p. 10, relation and Cartesian power.
**Statement.** A relation on a carrier is a relation of the stated arity.
**Proof.** Every member of the Cartesian power has a tuple representation.
**Formalization.** This verifies the coherence of the two definitions.
-/
theorem naryRelationOn_isNaryRelation {n : Nat} {R A : V}
    (h : IsNaryRelationOn n R A) : IsNaryRelation n R := by
  intro p hp
  obtain ⟨a, _, he⟩ := mem_nfoldProd.mp (h p hp)
  exact ⟨a, he⟩

/-!
## Functions of several variables

A function with inputs in $A_1,\ldots,A_r$ and outputs in $B$ is an
ordinary function

$$f:A_1\times\cdots\times A_r\longrightarrow B.$$

Its input is one encoded tuple. Accordingly, its graph consists of
ordered pairs whose first coordinate is a tuple and whose second
coordinate is the output. The usual function conditions apply unchanged:
every tuple in the product domain has an output, the output is unique,
and every output lies in $B$.

To evaluate at coordinates $a_1,\ldots,a_r$, first form their tuple and
then use ordinary graph evaluation. If every coordinate belongs to
its factor, the resulting value lies in $B$.

<details class="proof" markdown="1">
<summary>Proof of the mapping law</summary>

The product membership theorem puts the tuple in the exact domain
of the function. Its value therefore belongs to the range, hence
to $B$. This uses ordinary evaluation and needs no second evaluation
mechanism for several variables.

</details>

An **$r$-ary operation on $A$** is the special case $f:A^r\to A$.
“Operation” here says only where inputs and outputs live. It does not
include algebraic laws such as associativity or commutativity; those
would be additional properties of a particular operation.
-/

/--
**Source:** Jech, Chapter 1, p. 11, functions of several variables.
**Definition.** A function of positive arity from given factors to a set is
an ordinary function whose domain is their finite product.
**Rationale.** Encoding inputs as tuples reduces several arguments to one.
**Formalization.** The output is a set-coded graph with the exact product domain.
-/
def IsNaryFunctionFrom (n : Nat) (f : V) (A : Fin (n + 1) → V) (B : V) : Prop :=
  IsFunctionFrom f (nfoldProd n A) B

/--
**Source:** Jech, Chapter 1, p. 11, n-ary operations.
**Definition.** An operation on a set is a function from a positive Cartesian
power of that set into itself. **Rationale.** All inputs and outputs use the
same carrier. **Formalization.** This retains the graph representation of
ordinary functions.
-/
def IsNaryOperation (n : Nat) (f A : V) : Prop :=
  IsFunctionFrom f (cartesianPower n A) A

/--
**Source:** Jech, Chapter 1, p. 11, evaluation at several arguments.
**Definition.** Evaluate a multiargument graph at the encoded input tuple.
**Rationale.** A function of several variables is a function of one tuple.
**Formalization.** Meaningful value assertions include membership in the
product domain, just as for unary graph evaluation.
-/
noncomputable def naryValue {n : Nat} (f : V) (a : Fin (n + 1) → V) : V :=
  value f (tuple n a)

/--
**Source:** Jech, Chapter 1, p. 11, functions of several variables.
**Statement.** A multiargument function sends any tuple of permitted inputs
into its codomain. **Proof.** The tuple belongs to the product domain, and
evaluation belongs to the function's range.
**Formalization.** Coordinates are supplied externally but the value is in `V`.
-/
theorem naryValue_mem {n : Nat} {f B : V} {A a : Fin (n + 1) → V}
    (hf : IsNaryFunctionFrom n f A B) (ha : ∀ i, a i ∈ˢ A i) :
    naryValue f a ∈ˢ B := by
  apply hf.2.2
  apply value_mem_ran hf.1
  rw [hf.2.1]
  exact tuple_mem_nfoldProd.mpr ha

/-!
## The same constructions for classes

A class product is described by a predicate rather than assumed to be
a set. For classes $C_1,\ldots,C_r$, an object belongs to their product
when it is an encoded tuple $(a_1,\ldots,a_r)$ with $a_i\in C_i$ for
each coordinate. A specified tuple satisfies this predicate exactly
when its own coordinates satisfy the factor conditions.

<details class="proof" markdown="1">
<summary>Proof</summary>

Fixed-arity tuple injectivity identifies any witnessing coordinates
with the specified ones. Thus alternative witnesses cannot change
which coordinates are being tested. Conversely, the specified
coordinates themselves witness membership when all factor
conditions hold.

</details>

When each $C_i$ is the member class of a set $A_i$, this predicate is
exactly the member class of the set product $A_1\times\cdots\times A_r$.
Constant families give the corresponding statement for class powers
and Cartesian powers of sets.

<details class="proof" markdown="1">
<summary>Proof of compatibility</summary>

Both descriptions have exactly the tuples whose coordinates belong
to the respective sets $A_i$. The coordinate membership laws therefore
identify the classes pointwise. Taking all $A_i$ equal proves the
power version.

</details>

An $r$-ary class relation is a subclass of $V^r$, where $V$ is the universal
class of sets. A relation on a class $C$ is a subclass of $C^r$. Likewise,
a class function of several variables has a class product as its domain,
and a class operation maps a power of its carrier into that carrier.
These formulations do not assert that a proper class, its product, or
its graph has a set representative. Set-sizedness must still be justified
by the appropriate boundedness or Replacement argument.
-/

/--
**Source:** Jech, Chapter 1, pp. 11–12, products of classes.
**Definition.** A finite class product contains encoded tuples whose
coordinates satisfy the corresponding class predicates.
**Rationale.** This is the same coordinate condition as for set products.
**Formalization.** It yields an external class and does not assert set-sizedness.
-/
def classProduct (n : Nat) (C : Fin (n + 1) → Class V) : Class V :=
  fun p => ∃ a : Fin (n + 1) → V, (∀ i, C i (a i)) ∧ p = tuple n a

/--
**Source:** Jech, Chapter 1, pp. 11–12, products of classes.
**Statement.** A tuple is in a finite class product exactly when all its
coordinates satisfy the factor predicates.
**Proof.** Fixed-arity injectivity identifies any witnessing coordinates.
**Formalization.** No choice or set representative for the classes is required.
-/
theorem tuple_mem_classProduct {n : Nat} {C : Fin (n + 1) → Class V}
    {a : Fin (n + 1) → V} : classProduct n C (tuple n a) ↔ ∀ i, C i (a i) := by
  constructor
  · rintro ⟨b, hb, he⟩ i
    rw [tuple_eq_iff.mp he i]
    exact hb i
  · intro ha
    exact ⟨a, ha, rfl⟩

/--
**Source:** Jech, Chapter 1, pp. 10–12, set and class products.
**Statement.** Taking the class product of classes represented by sets gives
the member class of their set product.
**Proof.** Both membership predicates have the same tuple witnesses.
**Formalization.** This is the bridge between class and set representations.
-/
theorem classProduct_classOf (n : Nat) (A : Fin (n + 1) → V) :
    classProduct n (fun i => classOf (A i)) = classOf (nfoldProd n A) := by
  apply class_ext_iff.mpr
  intro p
  exact mem_nfoldProd.symm

/--
**Source:** Jech, Chapter 1, pp. 11–12, powers of classes.
**Definition.** A positive class power repeats a class in each coordinate.
**Rationale.** This extends Cartesian powers to informal classes.
**Formalization.** The result is an external predicate on tuple encodings.
-/
def classPower (n : Nat) (C : Class V) : Class V :=
  classProduct n (fun _ => C)

/--
**Source:** Jech, Chapter 1, pp. 11–12, n-ary class relations.
**Definition.** An n-ary class relation is a subclass of the corresponding
positive power of the universal class. **Rationale.** Every member must be
a tuple of the specified length. **Formalization.** As throughout this file,
the parameter `n` denotes arity `n + 1`.
-/
def IsClassNaryRelation (n : Nat) (R : Class V) : Prop :=
  ClassSubset R (classPower n universalClass)

/--
**Source:** Jech, Chapter 1, pp. 11–12, class relations on a carrier.
**Definition.** A class relation on a class is a subclass of its positive
Cartesian power. **Rationale.** The carrier bounds every coordinate.
**Formalization.** Neither the carrier nor relation is required to be a set.
-/
def IsClassNaryRelationOn (n : Nat) (R C : Class V) : Prop :=
  ClassSubset R (classPower n C)

/--
**Source:** Jech, Chapter 1, pp. 11–12, class-relation definitions.
**Statement.** A relation on a class is a class relation of its stated arity.
**Proof.** Forget the carrier restrictions on the witnessing coordinates.
**Formalization.** The tuple encoding is unchanged.
-/
theorem classNaryRelationOn_isClassNaryRelation {n : Nat} {R C : Class V}
    (h : IsClassNaryRelationOn n R C) : IsClassNaryRelation n R := by
  intro p hp
  obtain ⟨a, _, he⟩ := h p hp
  exact ⟨a, fun _ => True.intro, he⟩

/--
**Source:** Jech, Chapter 1, pp. 11–12, functions of several class variables.
**Definition.** A class function of positive arity has a finite class product
as its domain and the specified output class as a codomain.
**Rationale.** Tuple encoding reduces the inputs to one graph coordinate.
**Formalization.** It uses the class-function predicate, with no set of all
such functions asserted.
-/
def IsClassNaryFunctionFrom (n : Nat) (R : ClassRelation V)
    (C : Fin (n + 1) → Class V) (D : Class V) : Prop :=
  IsClassFunctionFrom R (classProduct n C) D

/--
**Source:** Jech, Chapter 1, pp. 11–12, operations extended to classes.
**Definition.** A positive-arity class operation maps a power of its carrier
class into the same class. **Rationale.** It extends the set-operation
convention without imposing set-sizedness.
**Formalization.** The operation is represented by an external binary graph
predicate on encoded tuples and their outputs.
-/
def IsClassNaryOperation (n : Nat) (R : ClassRelation V) (C : Class V) : Prop :=
  IsClassFunctionFrom R (classPower n C) C

/--
**Source:** Jech, Chapter 1, pp. 10–12, powers of sets and classes.
**Statement.** The class power of a set's member class is represented by its
set-coded Cartesian power. **Proof.** Specialize the finite-product bridge
to a constant family. **Formalization.** The same positive arity is used
for both representations.
-/
theorem classPower_classOf (n : Nat) (A : V) :
    classPower n (classOf A) = classOf (cartesianPower n A) :=
  classProduct_classOf n (fun _ => A)

/-!
## Packaging finitely many parameters

Tuple injectivity also explains the chapter's passage from one parameter
to finitely many parameters in Separation. Suppose a predicate depends
on an object $x$ and a fixed list of parameters
$p_1,\ldots,p_r$. Package that list as the single set
$p=(p_1,\ldots,p_r)$.

The following condition has exactly the same truth value as the original
predicate at those parameters: there are coordinates $q_1,\ldots,q_r$
whose encoded tuple equals $p$, and the original predicate holds with
those coordinates as parameters.

<details class="proof" markdown="1">
<summary>Proof of parameter packing</summary>

Equality of the tuples forces $q_i=p_i$ for every $i$, so a witnessing
list gives the original predicate at its fixed parameters. For the
converse, choose the original coordinates themselves. Their tuple is
$p$ by definition, and the assumed predicate supplies the other
condition.

</details>

For a two-parameter example, asking for $q_1,q_2$ with
$(q_1,q_2)=(p_1,p_2)$ and $P(x,q_1,q_2)$ is equivalent to simply asking
for $P(x,p_1,p_2)$. The same argument works at every fixed positive finite
length. With no parameters, no packing is needed.

The result proved here is an equivalence of interpreted predicates after
parameter values are fixed. It does not say that every external predicate
is a first-order formula. The language development separately records
which classes are given by finite formulas and proves the corresponding
Separation and Replacement instances. Together, these distinctions keep
the useful tuple argument separate from an unwarranted claim of arbitrary
first-order definability.
-/

/--
**Source:** Jech, Chapter 1, pp. 7–8, packing several parameters.
**Statement.** Requiring a parameter tuple to equal the encoded given tuple
recovers exactly the original parameter values in any predicate.
**Proof.** Fixed-arity tuple equality gives equality of all coordinates.
**Formalization.** This is the semantic parameter-packing equivalence; the
separate language module does not claim a full syntactic substitution theorem.
-/
theorem packed_parameters_iff {n : Nat} (P : V → (Fin (n + 1) → V) → Prop)
    (x : V) (p : Fin (n + 1) → V) :
    (∃ q : Fin (n + 1) → V, tuple n q = tuple n p ∧ P x q) ↔ P x p := by
  constructor
  · rintro ⟨q, hq, hP⟩
    have he : q = p := funext (tuple_eq_iff.mp hq)
    exact he ▸ hP
  · intro h
    exact ⟨p, rfl, h⟩

end Jech.Chapter01
