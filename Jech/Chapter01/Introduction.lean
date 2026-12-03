/-!
## What this chapter is trying to build

Set theory begins with a striking proposal: the objects of mathematics can
be studied using one kind of object, a *set*, and one basic relation,
*membership*. We write $x\in A$ when $x$ is an element of $A$. The letters
$x$ and $A$ name objects of the same kind. Their different roles come from
where they occur in the membership relation, not from different types of
mathematical substance.

This point is easy to overlook when we picture a set as a bag of apples or
a list of people. Such pictures help us learn the language, but pure set
theory has no separate collection of apples, people, or indivisible atoms.
The members of a set are themselves sets. Later constructions will show
how numbers, ordered pairs, functions, and much more can be represented in
this setting. At the beginning, however, the permission to form each new
set must be earned.

That is the problem the axioms solve. They tell us when a proposed
collection has a set representative. A description can be perfectly clear
and still describe something too large to be a set. We will see that the
collection of all sets is an example. We therefore distinguish two tasks:
explaining what the members of an object should be, and proving that an
object with those members exists.

Once existence has been proved, a second question arises: could two
different sets have exactly those members? Extensionality answers no.
Together, an existence argument and extensionality justify a definition.
Much of the chapter follows this pattern. We specify membership, construct
a suitable set, and then use the membership description as its working law.

## Why unrestricted collecting fails

Suppose every condition $P(x)$ determined a set consisting of all objects
satisfying it. This proposal is called unrestricted comprehension. It
sounds like a precise version of the informal phrase “collect all the
objects with this property.” The trouble is that the proposed rule can be
applied to membership itself.

**Claim.** Unrestricted comprehension is inconsistent: no set can contain
exactly the sets that are not members of themselves.

<details class="proof" markdown="1">
<summary>Proof</summary>

Consider the condition $x\notin x$. If unrestricted comprehension were
available, it would produce a set $R$ such that

$$x\in R\quad\Longleftrightarrow\quad x\notin x.$$

Because $R$ would be a set, we could substitute it for $x$. The resulting
assertion says that $R$ belongs to itself exactly when it does not belong
to itself. If $R\in R$, the right-hand condition gives $R\notin R$. If
$R\notin R$, the defining condition puts $R$ in $R$. Neither possibility
survives.

</details>

This argument does not require a prior prohibition on self-membership.
It rules out this particular membership specification by logic alone. Nor
does it show that every useful description of a collection is suspect.
It shows that there cannot be a rule granting a set to *every* description.
The [checked Russell argument](#decl-Jech.Chapter01.russell_no_set) will
make the contradiction precise after we have introduced classes.

A successful replacement for comprehension must retain ordinary
mathematical constructions while blocking this self-application. The
central move is to separate selection from unrestricted creation. Given a
set $A$ already known to exist, we may retain those of its elements that
satisfy a condition:

$$\{x\in A:P(x)\}.$$

This is Separation. Its bound $A$ is part of the assertion. It does not
license a set of all objects satisfying $P$ when no containing set has
been supplied. Other axioms will supply the sets from which we can select.

## A map of the construction principles

The axioms work together, but they have different jobs. It helps to see
those jobs before studying their precise formulations.

| Principle | The problem it addresses |
|---|---|
| Extensionality | When do two descriptions identify the same set? |
| Pairing | Can we collect two specified objects? |
| Separation | Can we select the members of an existing set that satisfy a condition? |
| Union | Can we collect the members of a set's member sets? |
| Power Set | Can we collect all subsets of a given set? |
| Infinity | Is there a set large enough to support the endless successor construction? |
| Replacement | Can the outputs of a functional assignment on a set be collected into a set? |
| Regularity | Does every nonempty set have a member with no smaller member inside that set? |
| Choice | Can we select one member from each set in a family of nonempty sets? |

The first eight principles form the usual Zermelo–Fraenkel theory, ZF;
adding Choice gives ZFC. Separation and Replacement are called *schemas*
because their first-order formulation has one instance for each suitable
formula. The next section explains this qualification. For now, think of
a schema as a uniform recipe for many precise axioms.

We will not need the full later development of Regularity or Choice here.
In particular, the elementary theory of the natural numbers will be built
through inductive subsets, and the finite minimal-element arguments will
be proved directly. This will help us see which ideas do the work rather
than treating every early result as an immediate consequence of the
strongest available principle.

## From membership to ordinary mathematics

The first constructions are small: an empty set, a singleton, an unordered
pair, and the familiar union and intersection operations. An ordered pair
requires more thought, because a set forgets the order in which its members
are listed. Once order can be encoded, a relation can be a set of ordered
pairs, and a function can be a relation with a unique output at every input
in its domain.

This gives a useful unification. A function need not be a separate kind of
primitive object. Its graph records all of its values. Restriction becomes
selection of graph pairs; composition becomes the search for an
intermediate coordinate; inverse image becomes selection of inputs. We
will prove the familiar laws while keeping track of the conditions under
which they are true.

Equivalence relations supply a second test of the language. Grouping
objects into equivalence classes sounds routine, but we must show both
that each class is a set and that the collection of classes is a set.
For an equivalence relation on a fixed set, the required bounds are
available. When the carrier is a proper class, that argument can fail.
The distinction between a description and a set representative therefore
remains important even after the elementary operations are familiar.

Finally, Infinity permits an inductive set, and intersection identifies the
smallest one. Its members are the von Neumann natural numbers. We will
establish their elementary properties and compare two definitions of
finiteness: having a bijection with a natural number, and having a
maximal member in every nonempty family of subsets. The comparison is a
substantial application of the machinery, not merely a change of notation.

## Reading the prose and the proofs

The mathematical discussion is intended to be read continuously. Definitions,
claims, motivations, examples, and complete exercise statements appear in
the visible text. Natural-language proofs and exercise solutions are in
panels that are closed initially, so an exercise can be attempted before
its solution is revealed. Open a Proof or Solution panel whenever you
want the full mathematical argument.

Separate formal panels contain the corresponding Lean statements and
checked proofs. The structured source and implementation notes provide
another layer of detail. These layers can be opened independently; the
exercise statements never depend on opening them.

There is one foundational convention to keep in mind. The checked proofs
are relative to the ConLeche set-theory interface. Its ambient assumptions
and its treatment of externally described functions differ from a literal
first-order presentation of ZFC. The mathematical exposition will retain
Jech's construction questions, while the reference sections explain those
formalization choices precisely. In particular, the code is not being
presented as a proof that a model of its own assumptions exists.
-/
