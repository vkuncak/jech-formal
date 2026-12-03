/-!
# Ordinal Numbers

## A complete checked chapter

This reader covers the chapter's definitions, numbered results, surrounding
mathematical claims, and all fifteen exercises, including their subparts.
We develop the comparison and rigidity of well-orders, their unique ordinal
types, transfinite induction and recursion, ordinal arithmetic, Cantor normal
form, and well-founded rank and height. The rank construction is connected
explicitly to the increasing stages used in the book's proof.

The exercises add fixed points, the first epsilon number, indecomposable
ordinals, and further arithmetic laws and counterexamples. Exercise 2.4 is
proved first over a restricted collection of axioms without Infinity. Its
connection to the original set universe is proved separately, so the stronger
ambient interface does not conceal the point of that exercise.

The source contains a few formulas whose boundary cases need clarification:
zero counts as a limit ordinal, but continuity clauses concern nonzero limits;
normality of multiplication and exponentiation has restrictions on the base;
and powers with base zero require their own convention. These qualifications
are stated where the mathematics needs them and recorded in the inventory.

## Measuring position rather than size

The natural numbers tell us how many successive steps have occurred in a
finite process. Ordinal numbers extend the language of position to
well-ordered processes that need not be finite. Their subject is order:
which elements occur earlier and what it means to arrive at a stage after
all members of a given collection of stages.

A familiar example is the natural numbers in their usual order. Every
nonempty collection of them has a first member, even when the collection
is infinite. Appending one new point after all the natural numbers gives
a different well-order. Its new point has no immediate predecessor, yet
every nonempty subset still has a least member. Thus well-orders extend
beyond repeated finite successor steps.

We begin with arbitrary ordered sets, because the order properties needed
for this construction should be separated from the particular coding of
ordinal numbers. Then we make each ordinal literally the set of its
predecessors. The ordinal two is the set containing zero and one; the
ordinal omega contains all finite ordinals. Membership becomes the strict
comparison, and transitivity ensures that every predecessor of a
predecessor is still present.

The next major purpose of this framework is recursion. At a limit stage,
there is no single immediately previous value. A recursive rule must be
allowed to inspect the entire earlier sequence. The later recursion
development constructs those earlier sequences as sets and proves
that all compatible initial approximations agree.

The Lean objects remain sets in the same ambient universe as Chapter 1.
Relations and functions have explicit set-coded graph presentations.
Carrier-restricted predicate notation is used to keep elementary order
arguments readable; its equivalence with the set-coded presentation is
proved in the ordering section.
-/
