# Set-theoretic migration plan

Represent every mathematical object that Jech treats as a set in the ConLeche universe `V` . Use
membership to express the domains of quantification, set-coded functions and relations for maps and
operations, and sets of equivalence classes for quotients. Build the witnesses for textbook results
using these constructions. Lean remains the proof checker. The build uses the pinned Lean toolchain
and ConLeche. Keep Mathlib outside the dependency graph and consult it as a reference.
[Project instructions](../JECH_SET_THEORY_FORMALIZATION_INSTRUCTIONS_REFINED.md#7-representation-policy)

Develop the internal API alongside the existing API. For each replacement, prove that the
representations agree, including operations and equations used by existing callers. Switch the
textbook theorem and its proofs to the internal API once their prerequisites have migrated. Keep the
existing declarations available for compatibility and comparison.

## Chapter 5 pilot

The polynomial graph carrier, padded coefficients, extensionality, and multiplication by the
variable are already checked on `main` . The graphs are functions with domain a member of `ω` ,
normalized so the empty graph is zero and a nonempty graph has a nonzero last coefficient. The
comparison maps with `FieldPolynomial` are inverse and preserve multiplication by the variable. This
gives a pattern for moving `Nat` -indexed mathematics into `ω` one operation at a time.
[Polynomial graphs](../Jech/Chapter05/README.md#polynomial-graphs)

1. **Fields and embeddings.** Package the carrier, zero, one, and operation graphs as a tuple in `V`
   . Define valid codes by requiring a tuple of this shape, graphs with the exact operation domains,
   and field laws on members of the carrier. Define embeddings as injective graphs preserving
   constants and operations. Prove restriction, composition, and the comparison with `InternalField`
   and `FieldEmbedding` . Reuse the graph and tuple work in the extension poset, checking how its
   fixed base constants enter the field code. Use the field graphs directly in subsequent polynomial
   operations. [Current fields](../Jech/Chapter05/InternalFields.lean) ·
   [Extension poset](../Jech/Chapter05/FieldExtensionPoset.lean)
2. **Finite operations and polynomial arithmetic.** Reuse finite sequences and
   `set_recursion_exists_unique` , which accepts an internal rule graph and returns an internal
   solution graph. Add the shared lemmas needed for trimming a sequence and folding over a member of
   `ω` . Define normalized polynomial addition, negation, multiplication, degree, and evaluation
   using field operation graphs. Prove the ring and evaluation laws on the codes, including zero,
   constants, and cancellation of leading coefficients. Check coefficient and evaluation agreement
   with the existing Lean arithmetic. Port division with remainder and the irreducibility and Bézout
   facts needed for root adjunction. [Finite sequences](../Jech/Chapter03/Countability.lean) ·
   [Set recursion](../Jech/Chapter02/Recursion.lean) ·
   [Polynomial ring](../Jech/Chapter05/FieldPolynomialRing.lean)
3. **Single-root extensions.** Build the polynomial congruence modulo an irreducible graph
   polynomial and form the quotient inside `V` using equivalence classes. Define the induced
   operations and prove they are well defined. Show that the quotient is a field, that the base
   embedding and adjoined root have the required properties, and that evaluation at a root induces
   the unique embedding extending the given base map and sending the adjoined root to that root.
   Prove a base-preserving isomorphism with the existing construction, which realizes the quotient
   internally after constructing a Lean quotient. [Set quotients](../Jech/Chapter01/Partitions.lean)
   · [Current root adjunction](../Jech/Chapter05/InternalAdjoinRoot.lean)
4. **Algebraic closure.** Port finite spans, root bounds, the algebraic tower argument, and the size
   bound using internal finite sequences and finite ordinals. Use uniquely specified witnesses or an
   explicit set-coded choice function where choices are needed. State algebraicity and the extension
   and partial-embedding orders on the field codes. Reuse the bounded reservoir, chain unions, and
   set-level Zorn proofs with the explicit `AxiomOfChoice V` hypothesis. The pilot finishes with
   existence of an algebraic closure for a field code and a base-preserving isomorphism graph
   between any two such closures, with checked comparisons to the current results.
   [Size bound](../Jech/Chapter05/AlgebraicExtensionSize.lean) ·
   [Existence](../Jech/Chapter05/AlgebraicClosureExistence.lean) ·
   [Uniqueness](../Jech/Chapter05/AlgebraicClosureUniqueness.lean)

## Rollout across the chapters

The Chapter 5 checkpoint proves root adjunction, existence, and uniqueness on actual field and
embedding graphs. It includes the native finite-span, tower, and root-bound proofs and comparisons
with the earlier field, polynomial, and quotient APIs. The representation audit follows the
selected declarations' types and proof bodies. Some graphs of values determined by internal
data still use Chapter 1's Replacement-based `graph` constructor. The schema-level boundary
is described below. [Chapter 5 inventory](../Jech/Chapter05/README.md#polynomial-graphs) ·
[Representation audit](../Jech/Audit.lean)

Use the chapter inventories and compiled dependency reports to list the remaining host
representations and their callers. Record the current declaration, its proposed internal
counterpart, the bridge, and the dependencies that must migrate first. Start with shared
prerequisites that have several callers, such as finite indexing and recursion. Candidates include
the ordinal coding of finite sequences in Chapter 3, ordered field operations in Chapter 4, Boolean
algebra operations in Chapter 7, and tree orders in Chapter 9. Put shared constructions below their
consumers in the import order. Reuse the existing internal constructions when the dependency review
shows they already serve the purpose. [Chapter inventories](../README.md#read-the-chapters) ·
[Compiled audit](../Jech/Foundations/AxiomAudit.lean)

For each pull request, identify the migrated declarations and check that they construct their
witnesses in `V` . Review their statements and transitive construction dependencies for uses of Lean
`Nat` , `Int` , `List` , subtypes, functions, or quotients as mathematical data. Check that the
migrated proofs depend on the internal API and that the comparison lemmas still pass. Record any
remaining boundary uses of arbitrary `V → V` images, ambient predicates, and Lean classical choice
that supplies mathematical data. Preserve the documented ConLeche bootstrap boundaries and the
theorem's set-level hypotheses. Run `scripts/verify.sh` for Lean changes, and update the chapter
inventory and generated reader evidence for textbook-facing changes.
[Audit requirements](../JECH_SET_THEORY_FORMALIZATION_INSTRUCTIONS_REFINED.md#12-axiom-and-dependency-auditing)
· [Verification](../README.md#build-and-verify)

## First-order portability

Chapter 1's formulas and syntax indices describe the axiom schemas at the metatheoretic level.
Use Lean's inductive syntax and `Nat` indices for this layer. The representation audit concerns
the mathematical objects and witnesses defined inside the universe.

Track first-order certification separately from the representation migration. ConLeche's primitive
image accepts arbitrary Lean functions, and the current Separation interface accepts Lean
predicates. For a first-order port, specify the target membership theory and its assumptions. Use
the existing formula semantics to express each relevant Separation predicate and each single-valued
relation used for partial Replacement, with explicit set parameters. Check that the construction and
proof follow from those formula instances and the stated axioms. A checked derivation or translation
into the target proof system is the evidence for that stronger result.
[Formula semantics and schema instances](../Jech/Chapter01/Language.lean) ·
[Exact partial Replacement](../Jech/Foundations/ReplacementBridge.lean)
