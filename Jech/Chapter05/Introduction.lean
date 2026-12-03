/-!
# The Axiom of Choice and Cardinal Arithmetic

## From specified selections to arbitrary families

Earlier chapters kept track of which decisions were already determined
by the data. A well-ordered set has a specified least eligible member.
Natural-number codes let us choose the first successful finite
approximation. The limit of a convergent sequence in a metric space is
unique. Such constructions can collect their outputs without assuming
that an arbitrary family of nonempty sets has a choice function.

This chapter studies what changes when we allow that latter principle.
The Axiom of Choice, or AC, supplies a single function selecting one
member from each set in any given nonempty-valued family. It does not
describe a preferred selection. Its force is that the simultaneous
assignment exists as a set of ordered pairs.

## Well-orders, maximal objects, and weaker choice principles

The first major consequence is Zermelo's Well-Ordering Theorem. A
choice function on the nonempty subsets of a set repeatedly selects a
new member. Ordinal recursion organizes the selections, and Hartogs's
theorem prevents them from remaining distinct indefinitely. The
resulting ordinal enumeration gives a well-order of the original set.
Conversely, well-ordering the union of a family makes least-member
selection possible. Thus AC and the well-ordering principle imply
each other.

Zorn's Lemma packages Choice in a form especially suited to extending
partial mathematical objects. If every chain of approximations has
an upper bound, some approximation is maximal. Its proof again uses
a transfinite selection process, but the stopping condition is now
the absence of a strictly larger extension. Non-strict upper bounds
of chains are enough to finish the argument.

Many arguments about countable constructions use less than full AC.
Countable Choice concerns an already indexed sequence of nonempty
sets. Dependent Choice permits each next selection to depend on the
point just reached. It explains when the absence of an infinite
descending sequence is enough to establish well-foundedness. The
development keeps these hypotheses explicit and reuses the exact
countable-choice interface employed in the measure constructions.

## Cardinal arithmetic after well-ordering

Once every set can be well-ordered, every size has an initial-ordinal
representative. Injections compare those representatives, so arbitrary
set sizes become comparable. Infinite addition and multiplication are
then governed by the larger cardinal, as in Chapter 3.

Exponentiation records families of functions and contains more
information. Indexed sums and products make its structure visible:
disjoint unions collect alternatives, whereas products specify one
coordinate value at every index. König's diagonal theorem compares
these two constructions and forces strict inequalities that ordinary
monotonicity cannot detect.

Cofinality determines whether functions into a cardinal can remain
bounded below it. This distinction controls the later formulas. The
continuum function describes power-set sizes; the gimel function
records the critical power at a cardinal's own cofinality. GCH and
SCH are additional hypotheses that constrain these sizes. Their
conditional consequences belong to the formal mathematics; the
source's references to independence and later consistency results
do not become unproved axioms in this development.

## Current checkpoint boundary

All numbered results 5.1–5.22 and equations (5.1)–(5.23) now have
checked proofs, including every subpart and the required cardinal and
Choice hypotheses. The complete continuum, arbitrary exponentiation,
strong-limit, and SCH sections are included. Inaccessible closure laws
are conditional: the development does not infer an inaccessible cardinal
from the ambient universe interface.

Finite real sets have canonical least-member selections without Choice.
Under the stated weaker principles, the development also proves the
countable-union/subset consequences, real-line nondecomposition,
regularity of aleph-one, F_sigma union closure, and DC implies CC.

All twenty-nine exercises now have checked proofs. In particular,
the Bernstein construction protects points on both sides at every stage,
the Milner–Rado theorem constructs its actual ordinal-power-bounded cover,
and the continuum-offset argument proves that the uniform offset is finite.
The short-sum characterization of singularity and historical narrative
are also included. The named applications of Zorn to vector spaces,
algebraic closure, Hahn–Banach, and compact products remain pending.
The source inventory and progress ledger record this exact boundary.
-/
