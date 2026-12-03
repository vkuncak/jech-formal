import Jech.Chapter05.ChoicePrinciple

/-!
# Historical notes and the next question

The historical notes on page 61 place two themes of this chapter
alongside each other: principles for making simultaneous selections,
and the arithmetic of infinite powers. The following attributions
follow that supplied source and its bibliography.

## Choice, well-ordering, and maximal objects

Zermelo formulated the Axiom of Choice in his 1904 proof that every
set can be well-ordered. Our formal development follows the same
logical direction: one choice function guides a transfinite sequence,
and the resulting enumeration supplies a well-order. The stopping
argument is made explicit using the previously proved Hartogs bound.

Maximality principles provide another useful form of the same
strength. Jech cites Hausdorff's 1914 maximal-chain principle,
Kuratowski's related 1922 principle, and Zorn's 1935 formulation.
Their practical attraction is that an object can often be extended
locally even when a direct global construction is awkward. A chain
union preserves the conditions already imposed; a maximal object
then has the desired global property because any remaining defect
would permit another extension.

Bernays formulated Dependent Choice in 1942. Its role is different
from arbitrary simultaneous selection: it permits a countable
construction in which each next choice depends on the previous
state. The finite-history argument proving DC implies CC makes
that relationship explicit. The real-line and countable-union
arguments in this chapter preserve weaker hypotheses where their
proofs only require CC.

## The arithmetic of infinite powers

König's 1905 theorem supplies a strict comparison between an indexed
sum and a corresponding product. The diagonal reason for that
strictness remains visible in its formal proof. Its consequences
restrict the possible cofinalities of powers, so cardinal
exponentiation cannot be assigned arbitrary values.

The successor-base identity known as Hausdorff's formula dates to
Hausdorff's 1904 work. Jech attributes the reduction of cardinal
exponentiation to the gimel function to Bukovský, referring to his
1965 work. The cofinality conclusion recorded as Corollary 5.17
was found independently by Bukovský and Hechler. The recursive
computation in Theorem 5.20 follows Jech's 1973 treatment.

Sierpiński and Tarski introduced inaccessible cardinals in 1930;
Jech also points to Tarski's 1938 discussion. Their closure
properties explain the name: the familiar operations on fewer
and smaller inputs do not reach such a cardinal. The development
proves these closure implications without inferring the existence
of inaccessible cardinals from the stronger ambient semantic
interface used to host the formalization.

## The exercise attributions

The real-set construction in Exercise 5.1 is due to Felix Bernstein.
The ordinal covering theorem in Exercise 5.8 is attributed to
Milner and Rado's 1965 work. Jech credits Exercise 5.15 to L. Patai,
Exercise 5.17 to Tarski's 1925 work, and Exercises 5.28–5.29 to
his own 1973 treatment. These exercises develop distinct parts
of the chapter: protected recursive choices, the difference
between ordinal and cardinal powers, and constraints on the
continuum and gimel functions.

## From the size of sets to their membership structure

The next chapter changes the organizing relation. Cardinal
arithmetic compares how many elements sets contain; Regularity
controls how membership descends from a set to its elements.
Its first consequences exclude membership cycles and infinite
descending membership sequences. Transitive closure then turns
a local membership problem into one inside a set.

This leads to the cumulative hierarchy and the rank of a set.
Ranks organize the entire universe by stages and permit bounded
representatives for classes of equivalent objects. The same
well-founded method will also produce the transitive collapse
of a relation. These constructions prepare the later use of
models and elementary substructures.
-/
