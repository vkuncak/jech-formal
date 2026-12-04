# Jech set theory in Lean

**Checked scope:** Thomas Jech, *Set Theory*, Third Millennium Edition, revised and expanded: complete inventoried Chapters 1–8. Chapter 5 includes actual arbitrary-field vector-space bases, algebraic closures with base-preserving isomorphisms, compact products, and the real Hahn–Banach application. Chapter 9 includes full Dushnik–Miller, Erdos–Rado, finite partition relations, weak compactness/tree property, and actual Aronszajn and rational-valued special-Aronszajn trees. Chapter 10 includes additivity, real-valued measurability, Ulam matrices, Vitali sets, the translation-invariance obstruction, measurable tree branches, normal measures and their Mahlo/Ramsey applications, and normal fine measures through Exercises 10.6–10.7. Chapter 11 includes positive countable Borel ranks and universal sets, analytic/Suslin representations, analytic separation, and the actual projective hierarchy through 11.11 and Exercises 11.1–11.3. Every remaining obligation through Chapter 11 stays explicit in the progress ledger and inventories.

The project is checked with **Lean 4.36.0**, over the exact `ConLeche.SetTheory V` interface at commit `f619b39396be03e2a51ee96aa9ff20f9df6f3b78`. All textbook sets are elements of `V`; functions, ordinals, cardinal witnesses, relations, and finite sequences are set-coded. The current declaration count and full dependency evidence are recorded in `verification/receipt.json` and `verification/overall-audit-report.json`. Chapter 1 retains its original 304 public mathematical declarations unchanged. The build uses the pinned Lean toolchain and vendored ConLeche. Mathlib and other external formalizations serve as references.

## Continuing through Chapter 11

The target scope is Chapters 1–11. Chapters 1–8 have complete inventoried
mathematical scope. Chapters 9–11 are in progress with checked readers.
Each new checkpoint integrates proved material after the cumulative compilation and audits.
Open `book/index.html` for all implemented readers and their completion status.
The precise ledger is `book/progress.json`, with detailed source inventories in
`Jech/ChapterNN/README.md`.

Render every implemented chapter after verification:

```bash
bash scripts/verify.sh
python3 scripts/render_chapters.py
```

Create a clean, verified checkpoint with:

```bash
python3 scripts/create_checkpoint.py --label your-new-checkpoint-label
```

See [checkpoint instructions](docs/CHECKPOINTS.md) for compiler selection,
progress conventions, clean staging, and the audit boundaries. A checkpoint
includes only checked mathematical material; listed pending items are not
installed as assumed theorems.

## Read the chapters

Open `book/index.html` for chapter navigation and exact completion status.
Each implemented chapter has a self-contained offline reader. Chapter 2 adds
transfinite recursion, ordinal arithmetic, Cantor normal form, rank/height,
and all exercise solutions. Chapter 3 develops cardinal arithmetic, alephs,
cofinality, projections, and Dedekind finiteness, with all sixteen exercises.
Chapter 4 includes all twenty exercises, its Polish-space examples and actual measure constructions.

Open [book/Chapter01.html](book/Chapter01.html) in a browser. The page contains the chapter's continuous mathematical narrative and complete exercise statements. English proofs and exercise solutions are in panels closed by default; formal statements, Lean proofs, and declaration notes are separately expandable. It is self-contained for offline reading. Navigation and search make the full chapter and its formal declarations accessible without leaving the page.

The **Lean files are the canonical textbook source**. Reader-facing Markdown appears in `/-! ... -/` comments between declaration clusters. Standard HTML `<details class="proof" markdown="1">` blocks within those comments contain the English proofs. The existing `/-- ... -/` Source, Statement/Definition, Proof/Rationale, Formalization, and Axiom note fields remain attached to their declarations. The visible narrative states the mathematics and the exercises even when all proofs, notes, and Lean code are closed.

The readable edition includes expanded explanations and the full proof arguments of all fifteen exercises. Each exercise has its own visible statement, so it can be attempted before opening its solution. The render report distinguishes the default-visible text from the folded arguments. See [the editorial review](docs/TEXTBOOK_REVISION.md) for the mathematical checks and preservation policy.

Regenerate the reader from the project root:

```bash
python3 scripts/render_textbook.py --manifest book/chapter01.json --output book/Chapter01.html
```

The manifest controls reading order. See [the authoring and renderer guide](docs/TEXTBOOK_RENDERER.md) for the supported convention, dependency requirements, and checks. The HTML, its render report, and all narrative source are included in the source archive.

For a release check, add `--strict` to compare the reader's declarations against the compiled audit. The renderer vendors its Python dependencies and its mathematical typesetting assets; regeneration needs Python 3.10 or later, and reading the resulting HTML needs only a browser.

## Build and verify

With the pinned Lean toolchain available through your usual Lean installation:

```bash
lake build
bash scripts/verify.sh
```

`lake build` builds the mathematical library and the independent audit target. `verify.sh` also verifies vendored-source hashes, regenerates all audit reports even when Lake has cached the compilation, checks source/documentation coverage, and writes a run receipt. It needs Python 3's standard library only. To use an explicit Lake executable, set `JECH_LAKE=/absolute/path/to/lake` when running the script.

The required upstream mathematical modules are vendored unchanged, so no dependency repository needs to be fetched. Lean itself is not bundled. The pinned toolchain file identifies the compiler version.

## What is included

| Area | Main modules |
|---|---|
| Exact foundation and axiom adaptations | `Jech/Foundations/{Core,ZFBridge,ReplacementBridge,InfinityBridge,ChoiceBridge}.lean` |
| Formula syntax, semantics, definability | `Jech/Chapter01/Language.lean` |
| Classes, Russell, elementary operations | `Classes.lean`, `Elementary.lean` |
| Relations, functions and class counterparts | `Relations.lean`, `Functions.lean`, `ClassRelations.lean` |
| Finite tuples, products, n-ary structures | `Tuples.lean` |
| Equivalence relations, quotients, partitions | `Partitions.lean` |
| Natural numbers; Exercises 1.3–1.11 | `Naturals.lean` |
| Finiteness; Exercises 1.12–1.13 | `Finiteness.lean` |
| Set-coded Choice and other axiom statements | `Axioms.lean` |
| Exercises 1.14–1.15 | `Exercises.lean` |

Exercise 1.1 is `ordered_pair_eq_iff` in `Elementary.lean`; Exercise 1.2 is `power_not_subset` in `Classes.lean`. The chapter umbrella is `Jech/Chapter01/Chapter01.lean`, and `Jech.lean` imports it.

Read [the complete chapter coverage inventory](Jech/Chapter01/README.md) for every heading, numbered item, equation, exercise, and source locator. Public declarations include a mathematical statement or definition, proof idea or rationale, and formalization notes.

## Plan refinements

The complete revised plan is [JECH_SET_THEORY_FORMALIZATION_INSTRUCTIONS_REFINED.md](JECH_SET_THEORY_FORMALIZATION_INSTRUCTIONS_REFINED.md). [The review](docs/PLAN_REVIEW.md) explains the decisions, and [the diff](docs/PLAN_CHANGES.diff) shows the edits against the supplied instructions.

The central corrections are:

- ConLeche's actual empty set and Infinity constructions depend on its universe chain. This inherited strength is explicitly retained and audited rather than described as eliminated.
- Jech's Replacement schema permits partial class functions. The bridge preserves that exact antecedent and is proved without Separation, so Exercise 1.14 is noncircular.
- External predicates and first-order definable classes are distinguished using real formula syntax and semantic instances.
- The missing set-coded Choice theorem is constructed from the upstream selector in a dedicated bridge.
- Chapter scope and numbering come from the supplied PDF; general set induction is not miscredited to Chapter 1.
- Complete scope requires checked proofs, not merely an inventory of deferred claims.

## Chapter 1 preservation evidence

The completed Chapter 1 baseline passed with warnings treated as errors and
is preserved byte-for-byte in its fifteen Lean modules and HTML reader:

| Check | Result |
|---|---:|
| Exercises solved | 15 / 15 |
| Public mathematical declarations checked | 304 |
| Source declarations matched to compiled audit | 304 / 304 |
| Local mathematical/audit-entry files checked | 22 |
| New project axioms or proof placeholders | 0 |
| Universe paths outside declared bootstraps | 0 |
| Declarations retaining raw inherited universe paths | 178 |

The union of global kernel axioms is `propext`, `Classical.choice`, and `Quot.sound`. These are ambient Lean principles; the set-theory axioms remain explicit fields of the `SetTheory V` parameter. The body audit resolves actual structure projections rather than treating every field in the class signature as used. The Chapter 1 baseline reaches Regularity outside the documented empty bootstrap only in `regularity_jech`, the axiom bridge itself. The cumulative reports separately record all later chapters.

Evidence is preserved in:

- [Run receipt](verification/receipt.json).
- [Build log](verification/build.log).
- [Readable axiom output](verification/axioms.log).
- [Audit report](verification/audit-report.md) and [full dependency paths](verification/audit-report.json).
- [Foundation audit interpretation](Jech/AXIOM_AUDIT.md).
- [Independent semantic review](docs/SEMANTIC_REVIEW.md).
- [Editorial preservation report](verification/editorial-preservation.json).
- [HTML source-coverage report](book/Chapter01.render-report.json).
- [Browser verification](verification/textbook-browser.json).
- [Upstream provenance](vendor/con-leche/UPSTREAM.json).

The audit tooling was also checked against intentional isolated failures: a placeholder proof, a new axiom, missing documentation, direct chain access, numeric projection of a chain field, and a user unsafe declaration. Each was rejected. These probes are validation of the auditor; they are not included in the completed mathematical source tree.

## Precise scope limits

This is a relative formalization over ConLeche's stated assumptions. It does not prove that such a universe exists, establish first-order conservativity over ZF/ZFC, or develop a complete first-order proof calculus. The formula interpretation and schema instances are formalized, while a general syntactic parameter-substitution translator is not claimed. Semantic finite-parameter packing is proved.

The inherited universe-chain dependencies are real: the Chapter 1 baseline has 178 declarations with raw body paths to them, and later chapters also inherit bootstrap paths. Four explicitly named upstream declarations implement the permitted empty/Infinity bootstrap boundary. The report retains the uncut paths and states the traversal limits. No new direct universe shortcut is used by ordinary chapter source.

Historical discussion, terminology, and explicit references to later material
are inventoried as exposition. Chapters 1–4 and 6 have no deferred exercises or
unproved mathematical placeholders. The scope remaining through Chapter 11 is
listed in `book/progress.json` and the available chapter source inventories.

## The proof without Infinity

Exercise 2.4 is first proved over `FiniteFragment V m`, a restricted view of
the same carrier and membership. Its fields include Extensionality, an
explicit empty witness, Pairing, Union, Power Set, semantic Separation, and
semantic Replacement. There is no Infinity, Regularity, `SetTheory` instance,
or universe-chain field. The proof constructs each finite numeral separately
and applies Replacement to the internal set of finite subsets of an infinite
set; it does not assume an image of the external type `Nat` is a set.

`verification/finite-fragment-audit.json` follows the complete constant
closure of four key results, including declaration signatures, binder types,
and proof bodies. It permits no ConLeche dependency and has no bootstrap
exception. Separate checked theorems identify the restricted numerals,
ordinals, omega class, and finite sets with the existing canonical objects.
This remains a semantic fragment theorem, not a first-order conservativity
claim. The full-interface connecting corollary retains its actual bootstrap
dependencies in the ordinary audit.
