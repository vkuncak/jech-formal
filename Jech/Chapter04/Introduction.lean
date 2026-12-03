/-!
# Real Numbers

## Building the ordered continuum from sets

Chapter 3 compared infinite sets by their size. The next chapter studies
one familiar infinite structure in much greater detail: the real line.
Its order, arithmetic, topology, and infinite sequences will become
concrete set-theoretic constructions. This gives both examples for the
cardinal theory and the foundations for later descriptive set theory.

The starting objects are natural ordinals in the same universe as before.
Signed natural codes construct the integers. Reduced numerator–denominator
pairs construct the rationals. Faithful coding and decoding theorems let us
use the compiler's checked integer and rational arithmetic to prove the
laws of the internal operations. The integer and rational types are
auxiliary descriptions; the textbook number carriers and operation graphs
are sets in the original universe.

The rational order has no endpoints and is dense: between two rationals
lies another. It is not complete, because some bounded sets of rationals
have no rational least upper bound. Dedekind cuts supply the missing
positions. A lower cut is a nonempty proper downward-closed rational
subset with no greatest member. Inclusion compares cuts, and union gives
the supremum of a nonempty bounded family of cuts. The resulting real
order is complete, dense, and without endpoints, and the principal cuts
form a countable dense copy of the rationals.

## Why these order properties determine the line

Cantor's back-and-forth construction first identifies any two countable
dense orders without endpoints. It extends finite correspondences in both
directions so that every enumerated point is eventually matched. Taking
the union of the compatible finite graphs gives the whole isomorphism.

An isomorphism between dense suborders then extends uniquely between their
complete ambient orders. Each ambient point is determined by its position
relative to the dense suborder; its image is the supremum of the images
of the dense points below it. Together these arguments characterize the
real order among nonempty complete dense orders without endpoints that
have a countable dense subset.

Two details matter in that formulation. The no-endpoint condition is
used in the source's proof even though the abbreviated statement of
Theorem 4.3(ii) omits it. And the set of cuts initially contains an
embedded copy of the original order. To obtain the literal extension in
Theorem 4.4, the development separately relabels that copy by the original
points and proves that the other points can be kept disjoint from them.

## From intervals to open sets and Borel sets

Open intervals generate the topology of the real order. Their rational
endpoints can be used as a countable basis: every open neighborhood
contains a smaller rational-endpoint interval around its point. This
connects the order-dense rational subset with topological density and
separability. It also gives the countable chain condition, since disjoint
nonempty intervals must receive distinct least rational labels.

A sigma-algebra adds a different closure requirement: complements and
countable unions of its sets must remain in the family. The Borel
sigma-algebra is the least such family containing the open sets. It is
constructed as a bounded intersection of all candidate sigma-algebras,
so its existence and universal property are proved. The initial
countable-intersection and countable-union classes, called G delta and
F sigma, are Borel. Continuity preserves Borel sets under inverse image,
as required by Exercise 4.15.

## Arithmetic, cardinality, and the topology of closed sets

The lower-cut carrier also supports the complete ordered-field laws.
Addition combines lower approximations, negation exchanges the two sides
of a cut, and multiplication is first constructed for nonnegative cuts
before handling signs. An explicit reciprocal cut supplies division.
The rational embedding preserves these operations, and the real order
has the expected Archimedean bounds.

Nested intervals now connect order completeness with cardinality and
category. The Baire construction meets countably many dense open
requirements by choosing least available rational interval codes.
Applied to the complements of an alleged enumeration, it proves Cantor's
uncountability theorem. Separately, successive left/right thirds encode
binary sequences by real cuts; together with the rational-lower-cut
encoding in the other direction, this proves the exact continuum
cardinality. The same arithmetic shows that natural and real sequences
have continuum size.

Cantor–Bendixson removes isolated points from a closed set through a
transfinite sequence. The countable basis bounds the first stabilization
stage and provides one uniform injection of all removed points into omega.
An uncountable closed set therefore has a nonempty perfect kernel and an
at most countable remainder. Baire space has a parallel description using
finite-sequence trees: closed sets correspond exactly to trees with no
maximal nodes, and repeated splitting derivatives isolate their perfect
kernels. The tree proofs include explicit branches built by least natural
successors.

## Complete metrics and recognizable sequence spaces

The order construction also determines the arithmetic uniquely. In any
complete ordered field, the natural and rational elements can be built from
zero and one. Completeness forces Archimedean bounds, and these make the
rational elements dense. The unique extension of the rational correspondence
then preserves the field operations as well as the order.

Absolute difference gives the real line its familiar metric. The formal
completeness argument constructs the limit of a Cauchy sequence from its
eventual lower bounds. For Baire space, two different sequences have distance
$2^{-(n+1)}$, where $n$ is their first differing coordinate. A Cauchy sequence
of such points eventually settles each coordinate, producing its limit.
Binary sequences form a closed subspace, called Cantor space, and the same
metric restricts to a complete metric there. A finite-subcover argument on
binary prefixes proves that Cantor space is compact.

The middle-thirds construction connects this abstract binary space to a
concrete real set. Its stage-$n$ intervals have length $3^{-n}$, and their
left endpoints are the finite ternary sums with digits zero or two. Those
sums converge to the unique point common to the nested intervals. The
resulting map is a continuous injection from compact Cantor space into the
real line, so it is a homeomorphism onto a closed image. Changing a distant
binary digit gives nearby distinct points; hence the image has no isolated
points. This proves the full assertion of Exercise 4.7.

## Counting familiar families of real objects

Coding by a countable basis bounds the number of open real sets, and
restriction to the dense rational subset bounds the number of continuous
real functions. Explicit lower bounds show that both families have exactly
continuum size. All functions from the reals to the reals form a strictly
larger family, equinumerous with the power set of the real line.

Removing an at most countable set from the real line leaves continuum many
points. This applies to the rationals and also to the algebraic numbers.
For the latter application, integer polynomials are finite coefficient
sequences, and a nonzero polynomial has only finitely many distinct roots.
Ordering those roots gives one canonical natural rank per root, which
counts the algebraic reals without making arbitrary choices of finite
root enumerations. The irrational and transcendental reals therefore both
have continuum cardinality.

An arbitrary real function need not be continuous everywhere. Nevertheless,
its continuity points form a G delta set: small-oscillation neighborhoods
supply one open requirement for each positive dyadic scale. This argument
needs no continuity assumption on the original function.

## Perfect sets, condensation, and recognizable order types

The binary construction works locally in any perfect subset of a complete
separable metric space. Its distinct branches converge to distinct points,
and the resulting continuous injection has a closed Cantor image. On the
real line this proves that every nonempty open part of a perfect set has
continuum cardinality. The Cantor–Bendixson decomposition consequently
makes every closed real set at most countable or continuum sized, without
assuming the continuum hypothesis.

A condensation point has uncountably many points of the original set in
every neighborhood. The local perfect-set theorem shows that a perfect
real set equals its condensation set. An at most countable remainder
cannot add condensation outside a closed perfect part. These two facts
identify the canonical kernel intrinsically and prove uniqueness of the
disjoint perfect/countable partition.

Countability also permits many different order structures. Insert finite
blocks of one or two points between successive integer copies. The order
recognizes each finite-block start by its lack of an immediate predecessor,
and detects its binary block length by whether that start has an immediate
successor. Distinct binary sequences therefore give distinct isomorphism
types. The formalization forms an actual bounded quotient of order codes
and constructs the continuum injection into that quotient.

Finally, countably branching nested-ball covers produce a continuous map
from Baire space onto any nonempty complete separable metric space. For
each target point, a least-code recursion follows covering children that
contain it, proving surjectivity. A homeomorphism transfers this result to
the general definition of a nonempty Polish space.

## Continued fractions and complete Polish examples

The continued-fraction map is now constructed from natural continuant
matrices and nested rational intervals. Its actual finite convergents tend
to a unique irrational point. Reciprocal brackets recover each digit and
prove uniqueness, while the exact correspondence between prefix cylinders
and rational intervals proves continuity in both directions. Coding an
integer interval by the first natural coordinate extends this map to the
whole irrational real line.

The Hilbert cube has its actual weighted complete separable metric and
the ordinary product topology. Bounded distance profiles embed every Polish
space in the cube, and completeness makes the image G delta. The empty
space is included explicitly. Closed-subspace and finite-product results
also give the literal unit circle in the real plane its complete compatible
metric. Thus all six listed Polish examples are now proved.

## Complete chapter scope

All numbered definitions and results 4.1–4.12, equations (4.1)–(4.10),
and Exercises 4.1–4.20 are checked, including all subparts. The reader
also proves complete ordered-field uniqueness, the genuine continued-fraction
homeomorphism with the whole irrational line, every listed Polish example,
and the Hilbert-cube G_delta representation. All displayed formal assertions
have proofs in the included Lean sources.

The actual Lebesgue measure is now constructed. Internal nonnegative
series and the cover-infimum outer measure lead to the Caratheodory
sigma-algebra and a complete, countably additive measure graph. The real
interval covers are calibrated using compactness and finite cover lengths.
Every Borel set is Lebesgue measurable, and every bounded interval has
measure equal to its length, including all endpoint conventions. The
near-optimal-cover selection uses the explicit CountableChoice premise.

The probability construction begins with fair binary cylinders. Their
covering weights give an outer measure, and splitting cylinders proves
that every basic cylinder is measurable with its expected mass. The
resulting complete probability contains all Borel sets. Unary coding
then identifies Baire space with the binary paths having infinitely
many ones; the exceptional complement is countable and has measure zero.
Pushing the measure through the decoder gives an actual complete Baire
probability extending the Borel product measure.

For a cylinder determined by a finite sequence, its probability is the
product of the geometric weights of its specified coordinates. Both the
factor graph and its finite product are constructed internally, proving
equation (4.10), with mass one for the empty cylinder. The one-coordinate
distribution is an actual probability measure on all subsets of the
natural numbers. These constructions use the stated CountableChoice
premise. The extension is complete; no additional uniqueness or minimal
completion assertion is needed for the chapter's claim.
-/
