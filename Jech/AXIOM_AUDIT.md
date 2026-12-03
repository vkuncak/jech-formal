# Foundational audit for Chapter 1

The exact machine-readable results are in `verification/audit-report.json`. The complete run passed: 304 public mathematical declarations are documented and kernel-audited; 178 retain raw universe-chain paths; none has a chain path outside the permitted bootstrap boundaries. The global kernel axiom union is `propext`, `Classical.choice`, and `Quot.sound`.

## Reading those results correctly

A theorem is conditional on its `SetTheory V` instance. The fields of that instance are not global Lean axioms, so `#print axioms` alone cannot tell which set-theoretic fields its proof uses. Conversely, merely mentioning the class in a type does not establish that every field is used in the proof. The compiled audit therefore traverses actual proof/definition bodies, including resolved `Expr.proj` fields, and reports the paths it finds.

The body graph omits declaration signatures and lambda/let type annotations, while retaining explicit proposition and motive expressions occurring in bodies. It is syntactic dependency evidence. The kernel axiom collection has its own broader closure over types and values. Neither procedure establishes a first-order conservativity theorem or classifies every use of classical choice mathematically.

The full ConLeche type-class assumption remains part of the ambient setting. A theorem whose particular proof has no raw chain path must not be advertised as a mechanically established theorem of a separately encoded weak first-order theory.

## The two mathematical bootstraps

| Mathematical boundary | Upstream implementation declarations where the boundary audit stops | Actual inherited strength |
|---|---|---|
| Empty-set existence | `ConLeche.SetTheory.empty_exists` | Regularity inside an inhabited transitive universe from the chain |
| Inductive-set / least-inductive-set existence and laws | `ConLeche.SetTheory.omega`, `ConLeche.SetTheory.mem_omega`, `ConLeche.SetTheory.univChain_one_inductive` | Universe-chain closure supplies Infinity and bounds the least inductive set |

The names are exact. The raw report traverses beyond them and keeps the actual paths. The cut report is a policy check permitting these dependencies, not a proof that they disappear.

No local chapter source refers directly to `univChain`, `univChain_mem`, or `univChain_tg`. The extra source check would reject such a reference even if a later alias obscured a graph path. The compiled checker also recognizes numeric structure projections, which a name-only source search would miss.

## Mathematical dependency interpretation

| Result family | Textbook principles / argument | Formal implementation | Interpretation |
|---|---|---|---|
| Russell's contradiction | Self-application of a membership equivalence | Pure logical argument using the membership parameter | No global kernel axioms and no body path to universe fields |
| Kuratowski pair injectivity | Pairing, Extensionality | Exact upstream pair lemmas | Kernel axiom `propext`; no chain path in the body graph |
| Separation and ordinary separated operations | Bounded comprehension | Upstream separation via arbitrary-function Replacement and empty | Inherits the declared empty bootstrap; arbitrary Lean predicates exceed first-order formulas |
| Partial Replacement | Single-valued partial class image | Singleton-or-empty images followed by Union | No Separation call; classical unique description and the empty bootstrap remain explicit |
| Set-coded Choice | Choice function for a family | Upstream selector plus Replacement graph | Significant metalevel Choice isolated in `ChoiceBridge` |
| Functions and partitions | Power/Separation bounds; unique outputs; equivalence classes | Ordinary internal graphs and the book's bounds | No proof-point tagging or universe-bound shortcuts |
| Natural-number exercises | Least inductive set and its inductive subsets | Upstream omega, then the book's elementary arguments | Inherits empty/Infinity bootstraps; no additional Regularity path |
| Finiteness exercises | Internal bijections; maximal subsets; finite-subset family | Explicit bijection/assignment bridge and finite-adjoin construction | Inherits the same bootstraps; no finiteness axiom or mathematical Choice shortcut is introduced |
| Exercise 1.14 | Partial Replacement implies Separation | Restricted diagonal identity relation | Only the explicit schema hypothesis supplies sets; proof's global kernel axioms are `[propext]` |
| Exercise 1.15 | Bounds plus Separation give exact axioms | Three explicit implication proofs | No use of the strong Union/Power/Replacement fields in their bodies |
| Regularity axiom | Membership-minimal member of an inhabited set | Direct class-field bridge | The sole local declaration with a Regularity path outside bootstrap is `regularity_jech` |

## What is prohibited and checked

The compiled checker rejects unexpected kernel axioms, missing mathematical documentation, unavailable dependency bodies, unsafe/partial dependencies in mathematical terms, class-construction paths requiring unanalyzed field use, and new universe paths outside the boundary. The source checker rejects placeholders, user-declared axioms or unsafe/partial/opaque proof substitutes, native reduction shortcuts, direct chapter universe references, incomplete documentation components, import cycles, and source declarations absent from compiled coverage.

All listed checks passed for the final source tree. The independent semantic review in `docs/SEMANTIC_REVIEW.md` addresses fidelity of statements and key mathematical arguments, which automated dependency checks alone cannot establish.
