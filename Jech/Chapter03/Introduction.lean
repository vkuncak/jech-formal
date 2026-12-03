/-!
# Cardinal Numbers

## Comparing size after comparing order

An ordinal describes the position of each member in a well-order. Cardinality
asks a different question: can two sets be put in one-to-one correspondence?
The order matters for the first question; only the existence of a bijection
matters for the second. For example, appending a point after all natural
numbers changes the order type even though the extra point can be accommodated
by shifting the enumeration.

We begin directly with functions between sets. A bijection witnesses equality
of cardinality, and an injection witnesses that one set is no larger than
another. This lets us compare sets without first assigning them numerical
representatives. Cantor's diagonal argument shows that passing from a set to
its power set always increases size. Cantor–Bernstein then establishes that
injections in both directions suffice for a bijection.

The three arithmetic operations have equally concrete meanings. Addition
counts a disjoint union, multiplication counts pairs, and exponentiation counts
functions. Their algebraic identities arise from rearranging these objects.
In particular, cardinal addition and multiplication are commutative, unlike
their ordinal counterparts. The formal development keeps the two kinds of
arithmetic separate throughout.

## When a size has an ordinal representative

For a well-orderable set, consider all ordinal order types it can have. The
least ordinal among them represents its size. Such least representatives are
the cardinal ordinals, also called initial ordinals. Before Choice is used,
this construction is stated with its well-orderability hypothesis; the
earlier injection and bijection comparisons apply to arbitrary sets.

Hartogs' construction gives a useful bound even for a set whose
well-orderability has not been established. Collect the order types of all
well-ordered subsets of that set. The collection can be formed by Replacement
because the carrier-and-relation codes fit inside a fixed set. The resulting
ordinal cannot itself inject into the original set. Applied to an ordinal,
this produces a strictly larger cardinal and hence a cardinal successor.

## Infinite cardinals and canonical enumerations

The natural ordinals are already their own cardinal representatives. Their
union, omega, is the first infinite cardinal. Repeated cardinal successors,
with suprema at nonzero limit stages, give the aleph sequence. Every infinite
cardinal occurs exactly once in this increasing continuous enumeration.

To compute with these cardinals we need more than separate bijections chosen
one at a time. The canonical ordering of ordinal pairs compares their largest
coordinate first, and then resolves ties lexicographically. Each pair has a
set of predecessors, so its ordinal position is defined. This single class
construction restricts to a bijection from the square of each infinite
cardinal onto that cardinal. The consequence is striking: the sum and the
product of two infinite well-orderable sizes are both their maximum.

Countability is a first application. Here **countable** means exactly the
size of omega, while **at most countable** also includes finite sets. Pairs,
finite sequences, and finite subsets of natural numbers remain countable.
The proofs exhibit internal functions witnessing these assertions. The same
ideas produce a coherent well-ordering of finite ordinal sequences, with
exact initial segments at each infinite cardinal.

## How many stages approach a limit?

A limit ordinal can be approached by an increasing sequence whose length is
much shorter than the ordinal itself. Its **cofinality** is the least possible
length. This length is always an infinite regular cardinal: trying to approach
it by a shorter sequence would, by composition, shorten the original approach.
An infinite cardinal is **regular** if its cofinality is itself, and **singular**
if a shorter sequence is cofinal in it.

The distinction controls unions and exponentiation. A sequence shorter than
the cofinality has bounded range. An infinite cardinal is singular precisely
when fewer than that many smaller sets cover it; the least cardinal number of
covering sets is its cofinality. A diagonal argument along a cofinal sequence
then shows that raising an infinite cardinal to its cofinality strictly
increases its size. The examples explain how these statements interact with
aleph limits, fixed points, and the necessary conditions for weak
inaccessibility. No inaccessible cardinal is assumed to exist.

## Surjections and the two notions of finiteness

The exercises sharpen the role of selection. A surjection partitions its
domain into nonempty fibres. When the domain is an ordinal, each fibre has a
least element and the quotient injects back into the domain. For arbitrary
domains, this converse is proved with its explicit Choice premise. Power-set
inverse images give a different useful comparison without selecting fibre
representatives.

A set is **Dedekind finite** when no proper subset has the same size as the
whole set. Every finite set has this property. Its negation is equivalent to
containing a countable subset: iterate an injective self-map from a point
outside its range, or shift a countable subset and fix all other points.
Careful use of finite descriptions proves the stated closure results without
choosing an enumeration from each of an arbitrary family of sets.

## What is checked in this chapter

The reader includes all eleven numbered results, equations (3.1)–(3.14),
the surrounding mathematical constructions, and all sixteen exercises with
their subparts. Each set and each function graph belongs to the same universe
as in Chapters 1 and 2. Full exercise statements are visible before their
solutions. Proof panels, formal declarations, and implementation notes can be
opened independently.

The inventory documents corrected boundary cases and any proof that differs
from the source's suggested argument. Historical attributions and statements
about independence are identified as exposition from the supplied book;
those remarks are not presented as additional formalized model constructions.
-/
