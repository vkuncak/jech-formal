# Independent semantic review of Chapter 1

Reviewed 2026-12-03. This is a source-level mathematical review by a separate
implementation agent, complementing the final Lake build and compiled-term
audit. It is not a proof of consistency, a formal correctness theorem about
the auditor, or a guarantee that every possible interpretation issue has been
excluded.

## Scope and result

Reviewed the actual statements, definitions, and proof arguments in:

- `Jech/Chapter01/Functions.lean`;
- `Jech/Chapter01/Partitions.lean`;
- `Jech/Chapter01/Finiteness.lean`;
- `Jech/Foundations/ReplacementBridge.lean`;
- `Jech/Chapter01/Exercises.lean`.

Cross-checked their use of `Naturals.lean`, `Relations.lean`, `Elementary.lean`,
and the upstream `SetTheory` interface against the supplied Chapter 1 text.
No blocking semantic error or theorem weakened into an assumed conclusion was
found in the reviewed material. The findings below identify what was actually
checked and the limits of that conclusion.

## Functions and their domains

`IsFunction` requires a genuine set of Kuratowski pairs and single-valuedness.
`IsFunctionFrom` additionally fixes the domain exactly and bounds the range.
`IsBijectionFrom` adds injectivity and exact range equality. Thus cardinality
witnesses later in the chapter are actual internal graphs, with both totality
on their stated source and surjectivity onto their stated target.

Evaluation is the union of a separated value fibre. For a function at a member
of its domain, the fibre is a singleton; the proved value theorem therefore
has the correct output. The API does not silently claim textbook function
values outside the domain. Restrictions, composites, direct images, inverse
images, and inverse graphs preserve this discipline. In particular:

- the composite has the full inner domain only under range/domain compatibility;
- inverse-image evaluation includes domain membership explicitly;
- direct-image evaluation uses inputs in the intersection of the requested
  input set and the graph domain;
- reversal is proved functional under injectivity, with exact exchanged domain
  and range for a bijection.

The `graph` construction is explicitly documented as a representation bridge
from arbitrary external assignments. It is not confused with the upstream
model's tagged function representation.

## Equivalence relations and partitions

`IsEquivalenceOn` includes a carrier-product bound and the three usual laws.
Equivalence classes are separated from the carrier, and the quotient is
separated from its power set. The quotient construction thus does not rely on
Replacement before the chapter introduces that schema.

`IsPartition` correctly requires nonempty parts, pairwise disjointness of
**distinct** parts, and exact union equal to the carrier. The definition does
not mistakenly require a nonempty part to be disjoint from itself. The proofs
show both the assertion in the text and the two inverse laws: taking classes
of the relation induced by a partition recovers the partition, and inducing a
relation from an equivalence-class partition recovers the relation. Empty
carriers are handled by the same statements without an unnecessary
nonemptiness hypothesis.

## Ordinary finiteness versus Tarski finiteness

`HasSize S n` requires a set-coded bijection from `n` onto `S`. `FiniteSet S`
requires such a witness for some `n` belonging to the internal `omega`.
It is not defined by `TFinite`, by a Lean `Fintype`, or by an external cardinal.

`TFinite S` quantifies over every nonempty internal family of subsets of `S`
and asks for an inclusion-maximal member. Its conclusion says that any larger
member is equal; it does **not** incorrectly ask for a greatest member of the
family. Thus the formal definition matches the exercise.

The external equinumerosity bridge is proved in both directions: evaluating an
internal bijection yields an assignment on its members, and the Replacement
graph of an external bijection supplies an internal witness. Arbitrary values
outside the domain are immaterial and are not mistaken for graph outputs.

Exercise 1.12 transfers Tarski finiteness using preimages. The more general
`tFinite_of_cover` hypothesis only requires that each target element be hit by
a source element. This is sufficient: for subsets of the target, preimage
inclusion reflects inclusion using that coverage. Extra source values outside
the target do not invalidate the argument.

Exercise 1.13 uses exactly the suggested family of finite subsets. It is
nonempty because it contains the empty set. A finite subset of an infinite set
omits a member; adjoining that one member preserves finiteness by explicitly
extending an internal bijection. Every family member therefore has a strictly
larger family member, contradicting Tarski finiteness. This is not circular:
`finiteSet_adjoin` is proved from bijection witnesses, before the equivalence
between the two notions of finiteness is used. The final reverse implication
is a classical contrapositive, not a redefinition of ordinary finiteness.

## Replacement and Exercises 1.14–1.15

The textbook's Replacement antecedent is single-valuedness, not totality.
`SingleValued` and `PartialReplacement` retain this distinction. The bridge
sends a defined input to the singleton of its uniquely determined output and
an undefined input to the empty set, then takes the union of the image.
Inspection of the implementation and characteristic-law proof found no use
of Separation in this construction. This matters because Exercise 1.14 then
uses partial Replacement on the predicate-restricted identity relation to
obtain Separation without circularly invoking it.

The three implications in Exercise 1.15 genuinely use their explicit weak
principles and Separation hypotheses. The proof of exact Union does not call
the primitive union field; the proof of exact Power Set does not call the
power-set field; the proof of exact Replacement does not call the image field.
Each exact object is obtained by separating the intended membership predicate
from the weakly supplied bound.

These are semantic implications inside the ambient `SetTheory V` context.
They are not presented as a separately formalized first-order derivability or
conservativity theorem for weakened axiom systems. `Language.lean` does provide
finite first-order syntax, an interpretation, and actual formula instances of
Separation and Replacement. A full proof calculus and syntactic
parameter-packing translation are outside the delivered claims; the semantic
packing equivalence is proved in `Tuples.lean`.

## Foundation and source checks

A source search over the project mathematical Lean files found no `sorry`,
`admit`, new `axiom`, or opaque proof placeholder. A separate search found no
use of `ZFSet`, `Mathlib.SetTheory`, an alternative `SetTheory` instance, or a
replacement `Set α`/`Set V` foundation. Textbook sets remain in the original
`V` with the exact ConLeche class. External predicates, finite coordinate
indices, and syntax are representation infrastructure, not substitute set
universes.

Direct use of arbitrary-function image in chapter files occurs at the
explicit ordinary-graph representation bridge and the preimage-family
transport bridge for Tarski finiteness. Their comments identify this role.
No direct chapter invocation of the universe-chain fields or
`Classical.choose` was found. This does not eliminate the **inherited**
dependencies of upstream empty-set, Separation, and Infinity constructions;
the project correctly records those bootstrap dependencies.

The compiled-term audit distinguishes the kernel axiom closure from the
syntactic body-dependency graph. The latter deliberately omits declaration
signatures and lambda/let type annotations, so its field paths are evidence
with that documented scope. They must not be described as a first-order
conservativity certificate or as eliminating the stronger ambient class
assumption.

## Reproducibility and packaging

The delivery design uses an unchanged vendored snapshot of the required
ConLeche source, pinned to commit
`f619b39396be03e2a51ee96aa9ff20f9df6f3b78`, with file hashes and the matching
`leanprover/lean4:v4.36.0` toolchain. Vendoring replaces the development-time
relative checkout path so the source package can be rebuilt without fetching
an unpinned branch. This review does not itself certify the final archive's
bytes; the packaging manifest, clean rebuild, and build/audit reports supply
that separate verification.
