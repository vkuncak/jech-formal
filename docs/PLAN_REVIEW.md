# Plan review and adopted refinements

The current project instructions keep Mathlib outside the dependency graph. This review records the earlier plan. [Project instructions](../JECH_SET_THEORY_FORMALIZATION_INSTRUCTIONS_REFINED.md)

The original plan has a sound central objective: keep Jech's objects as sets in the actual ConLeche universe, follow the supplied book, document mathematical meaning, and require checked proofs. The implementation preserves that objective. The main correction is that exact upstream reuse and a complete prohibition on inherited universe-chain dependence cannot both be satisfied. The revised plan therefore makes those dependencies explicit and tests a precise, narrower boundary policy.

The complete revised instructions are in `JECH_SET_THEORY_FORMALIZATION_INSTRUCTIONS_REFINED.md`. This review explains the changes and their concrete effect on Chapter 1.

## Reader-facing textbook revision

The completed formalization now also serves as the source of a continuous textbook. The user's requested reading mode assumes that all declaration metadata is skipped and Lean is opened only when wanted. Accordingly, ordinary `/-! ... -/` Markdown blocks develop the definitions, motivation, examples, and complete statements between coherent groups of declarations. English proofs and solutions are retained in native HTML disclosures within those comments, closed by default. The existing `/-- ... -/` Source, Statement/Definition, Proof/Rationale, Formalization, and Axiom note fields remain attached and available as another layer.

The narrative explains the hypotheses that make each construction work: a bound for Separation, uniqueness without totality for partial Replacement, domain compatibility for composition, distinct parts in a partition, and minimality rather than leastness in finite membership arguments. Every exercise has its own complete visible statement and an optional full mathematical solution. The reader order and expected exercise inventory are specified in `book/chapter01.json`; the order need not mirror the dependency order of Lean imports.

`scripts/render_textbook.py` generates a self-contained HTML reader from those source files. The source remains canonical: the generated page is not an independently edited version of the mathematics. Its coverage report accounts for source spans, formal declarations, mathematical expressions, and exercise statements/solutions, and the existing compiler/dependency audit continues to verify the formal layer. Mathematical text is protected before Markdown can mistake comparison signs for HTML. The authoring convention and regeneration commands are documented in `docs/TEXTBOOK_RENDERER.md`. The revised instructions make these narrative and rendering requirements part of later chapters' completion criteria.

## 1. Make the foundation reproducible

The project uses Lean `4.36.0` and ConLeche commit `f619b39396be03e2a51ee96aa9ff20f9df6f3b78`. The exact nine upstream mathematical source modules required by the chapter are included unchanged, with their upstream Apache 2.0 license and a per-file SHA-256 manifest. The upstream source files were compared byte-for-byte with the pinned official Git checkout. Locally authored Lake metadata and an import umbrella are identified as packaging changes only.

`python3 scripts/check_upstream.py` verifies the recorded hashes, byte lengths, source import closure, and license. The ordinary Lean toolchain supplies the compiler and core library; no mathlib or moving repository branch is needed for Chapter 1. A later mathlib dependency should be added only for a concrete benefit and pinned compatibly with the compiler.

Source: `vendor/con-leche/UPSTREAM.json`, `vendor/con-leche/README.md`, and the unchanged source files. Official upstream: <https://github.com/leanprover/con-leche>.

## 2. Correct the universe firewall

The actual upstream `SetTheory` class includes a universe chain but no separate Infinity or nonempty-domain field. In `Derive/Empty.lean`, `empty_exists` uses Regularity in the inhabited transitive set `univChain 1`. The subsequent Separation construction uses this empty set in the case where no input satisfies the predicate. In `Derive/Omega.lean`, `omega` is separated from `univChain 1`, whose inductivity is proved from its universe structure.

Consequently, ordinary uses of these exact upstream constructions inherit universe-chain dependencies. An alias or a narrow import does not remove those dependencies. Moreover, Infinity cannot be derived from the remaining ordinary non-Infinity fields alone: hereditarily finite sets provide the familiar counterexample, including closure under images of their finite sets under external functions. This observation is mathematical analysis of the plan, not a separately formalized model-theoretic result in this package.

The adopted policy allows the upstream empty and Infinity bootstraps, names them conspicuously, records the actual paths, and forbids new universe arguments in chapter source. The auditor retains both raw paths and paths after four exact implementation-boundary cuts: `empty_exists`, `omega`, `mem_omega`, and `univChain_one_inductive`. These four declarations implement two mathematical bootstraps. A successful boundary audit means that no other path survives; it does not mean that the formalization is universe-free.

A future theorem about weaker foundations would require an explicitly justified restricted view of this same set universe, parameterized by appropriate empty/inductive witnesses. It would not be achieved by calling this development conservative. No replacement primitive universe, `ZFSet`, or typed `Set` foundation was introduced.

Source: `Jech/Foundations/UniverseFirewall.lean`, `ZFBridge.lean`, `InfinityBridge.lean`, and the pinned upstream `Core`, `Empty`, `Sep`, and `Omega` files.

## 3. Preserve the exact partial Replacement schema

Jech's equation (1.7), printed p.13, assumes that a class relation is single-valued. It does not assume an output exists at every input. A bridge formulated only for total functional relations would miss the printed statement and would be insufficient for the intended argument of Exercise 1.14.

The implementation maps each input with an output to the singleton of that uniquely determined output, maps undefined inputs to the empty set, and takes the union of the primitive image. This constructs the exact partial relational image without calling Separation. The proof's use of classical unique description is confined to the bridge and documented.

Exercise 1.14 then uses partial Replacement on the restricted identity relation. It is proved from an explicit schema hypothesis; neither that implication nor the underlying partial-image construction secretly invokes Separation. Exercise 1.15 is likewise stated as three implications from explicit weak bounding principles and an explicit Separation principle. Its proofs obtain exact sets by filtering those bounds, without appealing to the strong primitive Union, Power, or Replacement field they are meant to recover.

These are checked semantic implications in the supplied ambient universe. They are not a formal first-order proof-calculus derivation or an independence proof. That distinction is recorded in the revised plan and audit documentation.

Source: Jech pp.13–14, `Jech/Foundations/ReplacementBridge.lean`, and `Jech/Chapter01/Exercises.lean`.

## 4. Separate external predicates, definability, and ordinary functions

`Class V := V → Prop` is a convenient external representation of an informal class. It includes predicates beyond first-order definable ones. The project therefore implements explicit finite formula syntax, de Bruijn interpretation in the exact ConLeche membership relation, sentences, finite parameters, and a separate `DefinableClass` predicate. The Separation and Replacement bridges have actual interpreted-formula instances. This is substantive syntax and semantics, but it is not a complete proof calculus, an automatic translation of every mathematical abbreviation, or a conservativity theorem.

Jech's tuple reduction for finitely many parameters is represented by a checked semantic packing theorem and direct formula instances with finitely many parameter slots. The package does not claim a complete syntactic substitution/translation theorem.

The textbook's functions are ordinary sets of Kuratowski pairs. Their evaluation is the union of a uniquely determined value fibre and is used with an explicit domain hypothesis. ConLeche's model-oriented tagged application is not substituted for it. The local graph wrapper uses the same image-of-pairs construction while keeping the textbook function layer independent of proof-point tagging. Products use Jech's double-power-set bound; domain and range use his double-union bounds; the quotient family is bounded by the power set of its carrier.

Source: Jech pp.5–12, `Language.lean`, `Classes.lean`, `ClassRelations.lean`, `Tuples.lean`, `Relations.lean`, `Functions.lean`, and `Partitions.lean`.

## 5. Complete the actual Choice bridge

At the pinned revision, `Derive/Choice.lean` supplies the global selector `schoice` and the fact that it selects a member of an inhabited set. It does not itself contain the complete Jech-style theorem asserting a set-coded choice function.

The new `ChoiceBridge.lean` collects the selector's ordered pairs by Replacement and proves that the graph consists of pairs, is single-valued, has exactly the required domain, and selects a member of each input set. `Chapter01/Axioms.lean` then restates this using the chapter's ordinary function and evaluation API. The metalevel Choice and arbitrary-function Replacement used to manufacture this set-level data are explicitly identified. This does not assert that first-order ZF proves Choice.

Source: Jech p.3 item 1.9, pinned `Derive/Choice.lean`, `Jech/Foundations/ChoiceBridge.lean`, and `Jech/Chapter01/Axioms.lean`.

## 6. Let the supplied PDF determine the scope

Chapter 1 is printed pp.3–15, one-based PDF pp.13–25. It has thirteen unnumbered headings. The introductory numbers 1.1–1.9 label axioms; 1.10 labels false Comprehension and 1.11 Russell's paradox. The displayed equations and the exercises have separate numbering. There is no numbered “Lemma 1.1”: ordered-pair injectivity is equation (1.1), verified again in Exercise 1.1.

There are fifteen exercises, all with definite statements and all implemented. The auxiliary inductive subsets requested in Exercises 1.3–1.8 are proved, not just their final natural-number consequences. Exercises 1.5–1.7 follow the finite inductive/minimal-element arguments instead of substituting a general Regularity argument. The two definitions of finiteness are retained: finite means a set-coded bijection with a member of `omega`, while Tarski-finite means every inhabited family of subsets has an inclusion-maximal member. The proofs establish their equivalence and infinitude of `omega`.

General set induction belongs to the later Regularity development and is not credited as Chapter 1 material. Historical discussion, vocabulary conventions, and explicit promises of later-chapter developments are recorded as exposition. The coverage README separates these from checked mathematical content and maps every exercise, definition cluster, numbered equation, and substantive asserted claim.

Source: supplied book, Chapter 1; `Jech/Chapter01/README.md` provides the detailed correspondence.

## 7. Strengthen acceptance and reporting

A successful build alone does not establish faithful coverage or weak-theory dependencies. The package therefore has four complementary checks:

1. Lean compilation with warnings treated as errors, including an independently built audit entry point.
2. Lean's axiom collector for every public mathematical declaration, rejecting `sorryAx`, new project axioms, and unexpected kernel axioms.
3. A transitive traversal of proof/definition bodies, including resolved structure projections, retaining raw paths and enforcing the documented universe boundary.
4. A source audit checking prohibited constructs, detailed documentation components, direct chapter references to the universe chain, acyclic imports, and inclusion of every source declaration in compiled audit coverage.

The audit body graph deliberately does not interpret every field appearing in the type of the `SetTheory` class as a used assumption. Its exact traversal limits are recorded in the report. `Classical.choice` in a dependency list is not by itself a classification of mathematical Choice; code and mathematical review supply that context. The independent semantic review checks the potentially delicate statement and proof choices directly.

The revised completion rule requires checked proofs for all mathematics and exercises claimed complete. A deferred required result makes the chapter partial. A source-only or unrun implementation must be labeled unverified. The audit module imports the chapter umbrella; the umbrella does not import the audit, preventing the cycle that an incautious reading of the original layout could create.

The exact results of the final run are in `verification/receipt.json`, `verification/build.log`, `verification/axioms.log`, and the JSON/Markdown audit reports. `docs/SEMANTIC_REVIEW.md` records the independent statement-level review. Those generated receipts, rather than this narrative, are the source of numerical verification counts.
