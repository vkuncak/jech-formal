# Refined Project Instructions: Formalizing Jech, *Set Theory*, Chapters 1–11 in Lean

**Revision:** 2026-12-03. This is a complete revised plan. The main changes are an honest bootstrap policy for the exact ConLeche API, exact partial Replacement, explicit first-order formula interpretation, reproducible dependencies, a stronger completion audit, and a source-based textbook narrative with generated HTML. See `docs/PLAN_REVIEW.md` for the reasons and Chapter 1 implementation evidence.

## 0. Mission

Build a rigorous, maintainable Lean formalization of Chapters 1–11 of Thomas Jech's *Set Theory: The Third Millennium Edition, revised and expanded*, following the supplied textbook PDF chapter by chapter, section by section, and subsection by subsection.

The foundational set-theory interface must be the `SetTheory` type class used by ConLeche:

- upstream reference: `ConLeche/SetTheory/Core.lean`
- repository: <https://github.com/leanprover/con-leche>
- reference file: <https://github.com/leanprover/con-leche/blob/master/ConLeche/SetTheory/Core.lean>

Do **not** replace this foundation with `Mathlib.SetTheory.ZFC.ZFSet`, `Set α`, a bespoke first-order model, or another primitive set universe. Mathlib may and should be used extensively for general mathematics, order theory, topology, Boolean algebras, cardinals, ordinals, filters, etc., but textbook sets themselves must be represented through the ConLeche-style `SetTheory V` interface unless a bridge is explicitly being constructed.

The development should remain as faithful as reasonably possible to Jech's definitions, theorem order, proof dependencies, and mathematical presentation, while adapting proofs to Lean and to the foundational differences described below.

The Lean files are also the primary source of a readable textbook. Their English narrative must develop the mathematics sufficiently that a reader can follow the chapter without consulting the original book, opening declaration metadata, or reading Lean proofs. Definitions, result statements, motivation, examples, and complete exercise statements are visible by default. Natural-language proofs and exercise solutions are available in separately expandable panels, closed initially. Expand the dense source with original explanations and complete mathematical arguments. Generate the HTML reader from those same Lean files; do not maintain a separate copy of the mathematical exposition in HTML or Markdown.

The target chapters are:

1. Axioms of Set Theory
2. Ordinal Numbers
3. Cardinal Numbers
4. Real Numbers
5. The Axiom of Choice and Cardinal Arithmetic
6. The Axiom of Regularity
7. Filters, Ultrafilters and Boolean Algebras
8. Stationary Sets
9. Combinatorial Set Theory
10. Measurable Cardinals
11. Borel and Analytic Sets

The supplied PDF is the authoritative source for exact section/subsection boundaries, definitions, theorem numbering, notation, hypotheses, exercises, and local conventions. Do not infer numbering from memory.

---

## 1. Foundational contract

### 1.1 Use the ConLeche `SetTheory` interface

All textbook-level set theory must be parametrized by a type of sets and an instance:

```lean
universe u

namespace Jech

open ConLeche
open ConLeche.SetTheory

variable {V : Type u} [SetTheory V]

end Jech
```

Use the exact upstream API when available. Do not duplicate definitions already provided by ConLeche unless a local wrapper is genuinely needed for textbook notation or dependency control.

**Reproducible baseline for Chapter 1:**

- Lean: `leanprover/lean4:v4.36.0`.
- ConLeche: commit `f619b39396be03e2a51ee96aa9ff20f9df6f3b78`.
- Pin an immutable Git revision and lockfile, or vendor byte-identical required source modules with their commit, SHA-256 manifest, and upstream license. The Chapter 1 deliverable uses the latter so source builds need no dependency network fetch.
- Do not treat a moving `master` reference as a reproducibility pin.
- Prefer narrow `Derive.Pair`, `Derive.Omega`, and `Derive.Choice` imports to the model-facing `Basic` umbrella. The latter includes tagged application and universe-model operations not appropriate as textbook function definitions.
- At this pin, no external package dependencies are needed for Chapter 1. Add a compatible pinned mathlib when it benefits a concrete later task.

At the time these instructions were written, the core interface provides, in substance:

- membership;
- extensionality;
- unordered pairing;
- union;
- power set;
- regularity;
- Lean-level replacement/image for arbitrary functions `V → V`;
- an `ℕ`-indexed strictly increasing chain of Grothendieck universes.

ConLeche derives rather than assumes many ordinary constructions, including empty set, separation, infinity, ordered pairs, and function graphs. Its Choice module supplies a global selector and its membership law; a local bridge must still construct and verify Jech’s set-coded choice function. Prefer the derived ConLeche API where it matches the book. Preserve an ordinary untagged graph/evaluation API in the textbook layer; a narrow graph wrapper is justified to avoid model-specific tagging dependencies.

### 1.2 Treat the foundational mismatch as a first-class issue

The ConLeche interface is not literally Jech's first-order ZFC presentation. In particular:

1. **Replacement is stronger in presentation.**  
   ConLeche's primitive replacement/image accepts an arbitrary Lean function `V → V`, whereas Jech formulates Replacement as a first-order schema.

2. **Choice is not a primitive class field.**  
   ConLeche derives set-level choice using Lean's classical meta-logic plus replacement.

3. **Infinity and even the supplied empty set use the universe chain.** The class has no independent Infinity or nonempty-domain field. Its actual upstream empty-set proof uses a minimal member of an inhabited transitive universe. Its natural-number set is separated from an inductive universe. These are real inherited dependencies, not removable by renaming theorems.

4. **The class includes an ω-chain of Grothendieck universes.** This ambient strength must not enter textbook proofs through new shortcuts. The checked empty/Infinity bootstraps are explicit exceptions, and their transitive dependencies must remain visible in the audit. Do not claim a chain-free or first-order-conservative formalization merely because later proofs use named bridges.

5. **The ambient Lean logic is not the object theory.**  
   Lean-level quantification and `Classical.choice` must not be silently confused with first-order definability inside ZFC.

The goal is not to disguise these facts. The goal is to isolate them behind explicit bridging lemmas and then follow Jech as closely as possible.

---

## 2. Axiom hygiene and bridge policy

Create a dedicated foundational adaptation layer before formalizing substantial textbook material.

Recommended structure:

```text
Jech/
  Foundations/
    Core.lean
    Notation.lean
    ZFBridge.lean
    ChoiceBridge.lean
    InfinityBridge.lean
    ReplacementBridge.lean
    UniverseFirewall.lean
    MathlibBridge.lean
    AxiomAudit.lean
```

### 2.1 `Core.lean`

This file should:

- import the relevant ConLeche set-theory modules;
- establish the common namespace and universe variables;
- re-export only the minimum stable API used throughout the project;
- contain no Jech-specific mathematics beyond foundational aliases.

### 2.2 `Notation.lean`

Introduce textbook-friendly notation only when it improves readability and does not conflict badly with mathlib.

Examples may include notation for:

- membership;
- subset;
- singleton and unordered pair;
- union and intersection;
- power set;
- ordered pairs;
- set difference;
- Cartesian product;
- domain and range of set-coded relations/functions.

Do not create decorative notation that obscures elaboration or makes debugging difficult.

### 2.3 Bridge lemmas

Whenever Jech invokes an axiom or standard consequence whose formal shape differs from the ConLeche interface, first prove a named bridging theorem.

Examples of desired bridge categories:

```lean
/-- Jech-style Separation, derived from the ConLeche primitives. -/
theorem separation ...

/-- Jech-style functional Replacement for a definable/set-functional relation. -/
theorem replacement_relation ...

/-- Jech-style Infinity formulation. -/
theorem infinity_jech ...

/-- Jech-style choice-function formulation of AC. -/
theorem choice_function_exists ...

/-- Well-ordering principle, derived from the available choice bridge. -/
theorem well_ordering_principle ...
```

The exact statements must follow the PDF and the existing ConLeche API.

### 2.4 Universe firewall with explicit bootstrap boundaries

Retain the exact upstream `SetTheory` interface and derived objects. The universe chain is off limits to ordinary chapter arguments **except for the two documented foundational bootstraps**:

1. the upstream empty-set witness and its laws;
2. the upstream inductive-set / least-inductive-set witness and its laws.

At the pinned revision, `empty_exists` uses `univChain_mem`, `univChain_tg`, transitivity, and Regularity; `sep` inherits that empty branch; `omega` and its characteristic law use an inductive universe. A blanket ban on every transitive chain dependency is therefore incompatible with mandatory upstream reuse. Infinity cannot be recovered from the remaining finite-set primitives alone: hereditarily finite sets satisfy those primitives and their arbitrary-function images but have no inductive set.

Create `Foundations/UniverseFirewall.lean` documenting the policy. Name exported bootstrap statements conspicuously, for example `empty_exists_from_universe_chain` and `infinity_jech_from_universe_chain`. The implementation audit must name every upstream boundary constant it treats specially and retain the **raw uncut paths** to universe fields.

Chapter source must not directly invoke `univChain`, `univChain_mem`, or `univChain_tg`, use universe closure as a size bound, or derive new large-cardinal conclusions. A passed audit means “no universe path outside the declared bootstrap boundaries”; it never means “no universe dependence.” Import hygiene is useful but does not prove this property by itself.

Exercise 2.4 is now proved over a restricted `FiniteFragment V m` view of the same carrier and membership. This view has an explicit empty witness and the required finite set constructions, Separation, and Replacement, but no Infinity, inductive-set witness, Regularity, universe chain, or `SetTheory` instance. Separate connecting theorems identify its objects with ConLeche’s canonical constructions. The full-closure fragment audit follows signatures and bodies without bootstrap exceptions; the ordinary audit retains the stronger dependencies of the connecting corollaries. This semantic fragment result is not a first-order conservativity theorem. The primitive universe is unchanged.

### 2.5 Choice hygiene

It is acceptable to use the ConLeche-derived set-level form of Choice when Jech assumes AC.

However:

- isolate the derivation in `ChoiceBridge.lean`;
- document that it ultimately relies on Lean's classical meta-logic and replacement;
- after the bridge is established, textbook proofs should consume the set-level theorem rather than repeatedly invoking `Classical.choose` at foundationally significant points;
- distinguish uses of harmless proof-level classical reasoning from uses that manufacture set-level choice data.

### 2.6 Replacement hygiene

Jech’s equation (1.7) requires **single-valuedness only**, not totality. A partial class function may be undefined at some inputs. Expose an exact partial relational-image theorem and interpret its formula instances explicitly. A theorem requiring one output for every input is a useful special case but does not cover the printed schema.

Implement the partial-image bridge without Separation: send a defined input to the singleton of its unique output, send an undefined input to the empty set, take the primitive image, and then take its union. This preserves a noncircular proof of Exercise 1.14. The unique-description step uses Lean classical choice, and the empty branch carries the declared bootstrap.

When Jech uses Replacement for a definable functional relation, consume this Jech-shaped theorem rather than applying arbitrary Lean-function image throughout textbook arguments. Dedicated representation bridges, such as forming a graph from an external assignment, may use the primitive explicitly with an axiom note.

Do not let the stronger primitive leak into every later proof.

The preferred pattern is:

```lean
-- implementation-facing
private theorem replacement_via_image ...

-- textbook-facing
theorem replacement_for_functional_relation ...
```

Document in the theorem comment:

- Jech's formulation;
- how it maps to the ConLeche primitive;
- whether any stronger meta-level functionality is used internally.

---

## 3. PDF-driven workflow

The provided textbook PDF is the specification for scope and order.

For each chapter, perform the following sequence **before starting the next chapter**.

### Phase A — inventory

Record both printed pages and one-based PDF page numbers. Verify numbering and ambiguous symbols against rendered pages. Separate numbered axioms, equations, exercises, and actual numbered theorems; do not invent theorem names from memory.

Read the entire chapter and construct a chapter inventory containing:

- all sections and subsections;
- all displayed definitions;
- all named or numbered lemmas, propositions, theorems, corollaries, and remarks containing mathematical claims;
- all exercises;
- all notation introduced;
- all dependencies on earlier chapters;
- all uses of axioms or standard principles;
- all references to results deferred to later chapters.

Store this as:

```text
Jech/ChapterNN/README.md
```

The inventory must paraphrase rather than reproduce long textbook passages.

### Phase B — dependency design

Before coding, classify each item as one of:

- `direct`: expressible immediately in the ConLeche set universe;
- `bridge`: requires a foundational adaptation lemma;
- `mathlib`: best proved using an existing mathlib theorem after a clean bridge;
- `representation`: requires a new set-coded representation;
- `deferred`: genuinely blocked by missing earlier infrastructure;
- `expository`: no formal declaration required, but summarize in comments/README.

Never skip an item silently.

### Phase C — implementation

Formalize the chapter in textbook order.

Within a section:

1. definitions;
2. elementary lemmas needed to use the definitions;
3. textbook lemmas/theorems/corollaries in their original dependency order;
4. exercises, after the main section material unless the exercise is needed later.

### Phase D — exercise pass

Attempt every exercise whose statement is mathematically determinate from the PDF.

Classify each exercise:

- `solved`;
- `partially_solved`;
- `deferred`;
- `not_formalized`.

For anything not fully solved, record a precise reason. Acceptable reasons include:

- requires substantial infrastructure from a later chapter;
- statement is intentionally informal or open-ended;
- depends on an omitted external theorem;
- formalization cost is disproportionate and the result is unused;
- ambiguity in the scanned/printed statement.

“Too hard” is not a sufficient reason without further analysis.

### Phase E — audit

Before proceeding to Chapter `NN + 1`:

- `lake build` must succeed;
- no `sorry`, `admit`, or equivalent placeholder may remain in completed material;
- run Lean’s axiom collector on every local public mathematical declaration, rejecting `sorryAx` and unexpected logical axioms; retain readable `#print axioms` output for representative results;
- trace proof/definition-body dependencies and structure projections, record raw paths to foundation fields, and enforce the documented universe-bootstrap boundary policy;
- distinguish checking that a statement compiles from demonstrating the intended weak assumptions in axiom-comparison exercises;
- check imports for accidental circularity;
- confirm every textbook result has a documentation comment;
- read the continuous narrative with formal code, declaration notes, and natural-language proofs collapsed, checking that definitions, claims, hypotheses, complete exercise statements, and transitions remain understandable; then inspect the expanded proofs for completeness;
- regenerate the HTML reader, verify declaration/source coverage against the compiled inventory, and check mathematics, navigation, search, and small-screen layout;
- update the chapter coverage table;
- list unresolved items explicitly.

Only then start the next chapter.

---

## 4. Directory and module structure

Mirror the book hierarchy, but use semantic file names rather than creating one giant chapter file.

Recommended top-level layout:

```text
Jech/
  Foundations/
  Common/

  Chapter01/
  Chapter02/
  Chapter03/
  Chapter04/
  Chapter05/
  Chapter06/
  Chapter07/
  Chapter08/
  Chapter09/
  Chapter10/
  Chapter11/

  Jech.lean
```

Inside each chapter:

```text
Jech/ChapterNN/
  README.md
  Basic.lean
  Section01/
    Basic.lean
    Subsection01/
      Definitions.lean
      Main.lean
      Exercises.lean
    Subsection02/
      ...
  Section02/
    ...
  Exercises.lean
  Audit.lean
  ChapterNN.lean
```

Adapt the depth to the PDF. Do not manufacture subsection levels that the book does not have merely for symmetry.

`ChapterNN.lean` should import the mathematical chapter modules, and `Jech.lean` should import completed chapter umbrellas. `Audit.lean` imports the chapter umbrella and audit tooling; the umbrella must not import its own audit. Build audit modules as separate default Lake targets so the chapter import graph stays acyclic.

### 4.1 File sizing

Prefer focused files, roughly organized around a coherent cluster of definitions and results. Split files when:

- imports become excessive;
- namespace contents cease to be coherent;
- a file becomes difficult to navigate;
- a subsection develops substantial independent infrastructure.

Avoid both extremes:

- one file per theorem;
- a 5,000-line monolith.

---

## 5. Chapter namespaces and naming

Use a stable namespace hierarchy such as:

```lean
namespace Jech
namespace Chapter03
namespace Section02
```

Use **semantic Lean names** for declarations. Do not make theorem numbers the primary Lean identifier.

Good:

```lean
theorem cardinal_le_iff_injection ...
theorem cantor ...
theorem hartogs_exists ...
```

Avoid:

```lean
theorem theorem_3_7 ...
```

Preserve correspondence with the textbook using doc comments and optional attributes/comments:

```lean
/--
**Jech, Chapter 3, Theorem 7** (use the exact designation from the PDF).

Natural-language statement:
...

Proof idea:
...

Formalization notes:
...
-/
theorem cantor ...
```

If the book does not number an item, cite chapter/section/page or another stable local locator from the supplied PDF.

---

## 6. Mandatory documentation standard

Documentation has two complementary layers: a continuous reader-facing narrative and declaration-specific reference notes. The narrative must stand on its own; the reference notes support closer inspection of a particular formal statement. Every public formal result—definition, lemma, theorem, corollary, proposition, and solved exercise—must still have a detailed doc comment.

At minimum:

```lean
/--
**Source:** Jech, Chapter X, §Y, [exact theorem/lemma/exercise locator].

**Natural-language statement.**
A self-contained restatement of the formal declaration in ordinary mathematical
language. Define unusual notation in words. The reader should understand the
mathematical claim without decoding the Lean type.

**Proof idea.**
A concise summary of the mathematical proof. Mention the main construction,
induction, contradiction, cardinal/ordinal argument, compactness argument,
topological argument, etc. Explain *why* the proof works, not merely which Lean
tactics are used.

**Formalization notes.**
Explain representation choices, important coercions, bridge lemmas, mathlib
results used, and any difference from Jech's presentation.

**Axiom note.**
When relevant, state which foundational bridge is used (Replacement, Choice,
Regularity, Infinity, etc.) and flag any potential discrepancy with the
ConLeche interface.
-/
```

### 6.1 Natural-language comments must track the actual theorem

If the Lean statement changes, update the natural-language restatement.

Do not leave comments that describe an earlier version of a theorem.

### 6.2 Proof summaries are mathematical, not tactical logs

Good:

> Choose the least ordinal not injectible into `x`; Hartogs' construction
> ensures its existence. If it injected into `x`, it would contradict the
> defining bound.

Bad:

> `simp`, then `aesop`, then apply theorem X.

Tactic-level details may be added under “Formalization notes” if they explain a non-obvious implementation issue.

### 6.3 Definitions also need commentary

For a definition, replace “Proof idea” by “Definition rationale” when appropriate:

```lean
/--
**Natural-language definition.**
...

**Definition rationale.**
Explain how this matches Jech's object and why this representation is chosen.

**Formalization notes.**
...
-/
```

### 6.4 Copyright-safe use of the textbook

Do not copy long passages from the PDF into source comments or READMEs.

- Restate results in original language.
- Summarize proof ideas.
- Quote only very short fragments when exact wording is essential.
- Preserve mathematical content, theorem numbering, and attribution without reproducing substantial prose.

### 6.5 Continuous textbook narrative in Lean

Use ordinary `/-! ... -/` Markdown comments for the visible teaching narrative. Place them between coherent clusters of declarations, before the attached `/-- ... -/` notes. Never insert a narrative block between a declaration docstring and its declaration, or inside an `open ... in` / `omit ... in` command wrapper.

Assume the reader leaves all structured Source, Statement, Proof, Formalization, and Axiom note entries closed and expands Lean only on demand. The main narrative and its independently expandable English proof panels must still:

- introduce each mathematical object and explain the problem it solves;
- state the substantive definitions and results, including their hypotheses and conventions;
- explain the mathematical constructions and proof arguments, including the intermediate steps suppressed in the dense source, in natural-language Proof panels;
- use small examples, edge cases, and counterexamples when they clarify why a hypothesis matters;
- connect adjacent topics and distinguish a preview from an already established fact;
- give a complete visible statement of every exercise, including all hypotheses, auxiliary claims, and requested conclusions, followed by a closed Solution panel with its full argument;
- explain consequential differences between the textbook theory and the formal foundation when they affect interpretation.

The narrative should read as a mathematical text, not as a sequence of repeated metadata templates or summaries of tactics. Keep most implementation details in the structured notes or the foundation appendices. Use original wording; expand and paraphrase rather than transcribe the book.

Use ordinary Markdown with native HTML disclosures for natural-language proofs:

```html
<details class="proof" markdown="1">
<summary>Solution</summary>

The complete mathematical argument, using ordinary Markdown and LaTeX.

</details>
```

Use `Proof` (or a descriptive `Proof of ...` label) for arguments outside exercises. Do not add `open`. Keep the definition or claim being proved outside the panel. Every exercise gets its own numbered heading and a complete visible `**Statement.**`; split combined exercise headings. A multi-part exercise may have separately folded solutions to its parts. Introductory remarks must not inadvertently reveal an exercise's solution before the statement. These are ordinary Lean comment contents, not new Lean syntax.

Use standard Markdown headings, paragraphs, lists, and tables. Write inline mathematics as `$...$` and displayed mathematics as `$$...$$`. Link a formal declaration using its stable fully qualified anchor, for example `#decl-Jech.Chapter01.russell_no_set`. Keep the existing `/-- ... -/` Source, Statement/Definition, Proof/Rationale, Formalization, and relevant Axiom note fields immediately attached to their declarations.

### 6.6 Generated HTML and authoring workflow

Maintain a small manifest specifying the chapter's pedagogical reading order. This order may differ from the acyclic Lean import order when a definition is being previewed before its later proof. The manifest selects source files and titles; the mathematical prose stays in the Lean comments.

The chapter renderer is `scripts/render_textbook.py`. Use `python3 -I -S scripts/render_chapters.py` to regenerate the complete set of chapter readers from their manifests and the current passed audit. The readers provide visible narrative and exercise statements, rendered mathematics, navigation, search, closed English Proof/Solution panels, and collapsed formal groups. Declaration notes are separately expandable. Use clearly bold section, subsection, and exercise headings. Exact source access and source/declaration coverage reports must prevent silent omissions.

For a numbered definition, lemma, theorem, proposition, or corollary, put its exact Jech label at the start of a visible Markdown heading or in a bold statement label such as `**Lemma 3.6.**`. The renderer links prose citations to these labels, including across chapters. For references to a checked Lean result, use its fully qualified name in backticks or an ordinary Markdown link with its stable `#decl-…` fragment. Fully qualified names in displayed Lean proofs also link to their declarations. Keep the generated `ChapterNN.html` files together so their relative links resolve offline. When changing navigation, check that a cross-chapter link reaches its target in the offline reader and that a formal link opens the target's disclosures.

Protect complete mathematical expressions before Markdown or HTML parsing: comparison signs such as `<` and `>` and alignment characters such as `&` are mathematical content inside delimiters. A zero KaTeX-error count alone is insufficient, because a formula discarded before typesetting would not register an error. Count source expressions and delimiter characters, require every protected expression to be emitted once with its exact TeX text, and inspect rendered output for residual delimiters outside code. The chapter manifest lists the expected exercise numbers so strict rendering can require a visible statement and a folded solution for each.

Preserve a lightweight authoring convention: no custom Lean syntax and no mandatory migration to a larger documentation framework. Vendor the small rendering dependencies with their licenses and checksums where practical. Document any regeneration prerequisite; reading the produced HTML must not require a server or network connection.

After an editorial-only revision, compare noncomment source tokens with the preceding verified version and rebuild Lean. A changed proof requires its own review and must not be reported as a comment-only edit. Parsing, source coverage, and browser checks complement kernel verification; they do not replace it.

---

## 7. Representation policy

### 7.1 Set-coded objects first

When Jech treats an object as a set, prefer a set-coded representation in `V` for the textbook-facing layer.

This applies especially to:

- ordered pairs;
- relations;
- functions;
- ordinals;
- cardinals as initial ordinals where appropriate;
- natural numbers;
- integers/rationals/reals if Jech's construction is being followed;
- sequences;
- filters/ultrafilters when presented as sets of subsets;
- Boolean algebras when Jech codes them set-theoretically;
- Borel codes or descriptive-set-theoretic objects when the book treats them internally.

### 7.2 Mathlib bridges are encouraged

Do not reprove sophisticated general mathematics unnecessarily.

When mathlib already has an appropriate abstract theory:

1. define the Jech/set-coded object;
2. prove it determines or corresponds to a mathlib structure;
3. transport reusable theorems through a clearly documented bridge;
4. translate the conclusion back to the textbook-facing set-coded statement.

Potential bridge targets include:

- `Ordinal`;
- `Cardinal`;
- `Filter`;
- Boolean algebra type classes;
- order theory;
- topology;
- measure-theoretic abstractions where relevant;
- countability and descriptive-set-theoretic infrastructure.

### 7.3 Do not erase the textbook construction

A mathlib theorem is not a substitute for formalizing a Jech definition when that definition is itself part of the mathematical development.

For example, if Jech constructs an object and then proves its characteristic property, do not merely import an abstract object with that property. Formalize the construction when feasible, then bridge it to mathlib.

### 7.4 Maintain two levels when useful

It is acceptable to have:

- `Internal`: genuine set-coded definitions over `V`;
- `External`: mathlib structures used for proof reuse;
- `Bridge`: equivalence/comparison lemmas.

For example:

```text
Jech/Common/Ordinal/
  Internal.lean
  External.lean
  Bridge.lean
```

The public textbook theorem should normally be stated at the internal level.

---

## 8. Chapter-by-chapter objectives

The exact section structure comes from the supplied PDF. The following describes the expected mathematical scope and major infrastructure.

### Chapter 1 — Axioms of Set Theory

Goals:

- establish the Jech-facing ZF/ZFC vocabulary;
- derive ordinary elementary set operations from the ConLeche primitives;
- formalize external classes as predicates, and distinguish these from first-order-definable classes using an indexed formula syntax and interpretation over the same `V`;
- develop ordered pairs, Cartesian products, relations, functions, domain/range, restrictions, images/preimages;
- state and prove Jech-shaped Separation and Replacement bridges;
- record Regularity’s Chapter 1 axiom statement; do not count set induction as Chapter 1 content, since its development is deferred to Chapter 6;
- formalize all feasible Chapter 1 exercises.

This chapter must make later chapters pleasant to write. Invest in API design here.

**Verified Chapter 1 scope:** printed pp.3–15 / PDF pp.13–25. The headings are unnumbered. Items 1.1–1.9 are axioms, 1.10 is false Comprehension, and 1.11 is Russell’s paradox. Equations (1.1)–(1.10) and Exercises 1.1–1.15 are distinct numbering systems. There is no “Lemma 1.1”: ordered-pair injectivity is equation (1.1) and Exercise 1.1.

All fifteen exercises have definite statements and feasible proofs in this milestone. Preserve their full statements, including the auxiliary inductive subsets in 1.3–1.8. Exercises 1.5–1.7 should use the finite inductive/minimal-element arguments, rather than being marked solved by an unrelated appeal to global Regularity. For 1.14 and 1.15, prove explicit implications from the stated schema/bounding hypotheses and audit that the stronger ambient field is not doing the work.

The language module may implement formula syntax, evaluation, finite parameters, and actual Separation/Replacement formula instances. This is not a complete first-order proof calculus, a syntactic parameter-elimination theorem, a model-existence theorem, or a conservativity proof. Record those boundaries precisely rather than conflating external predicates with definability.

Required foundational review:

- map each Jech axiom to:
  - a primitive `SetTheory` field;
  - a derived ConLeche theorem;
  - or a local bridge theorem;
- record the mapping in `Chapter01/README.md`.

### Chapter 2 — Ordinal Numbers

Develop Jech's ordinal theory in set-coded form, including the definitions and recursion principles appearing in the PDF.

Likely infrastructure includes:

- transitive sets;
- well-orders and strict well-orders;
- von Neumann ordinals;
- membership ordering;
- comparison/trichotomy;
- successors and limits;
- supremum/union of ordinals;
- transfinite induction;
- transfinite recursion;
- ordinal arithmetic as introduced by Jech.

Build a systematic bridge to mathlib `Ordinal` when feasible, but keep Jech-facing theorem statements set-coded.

Prove comparison lemmas showing that the bridge preserves:

- `<`;
- `≤`;
- successor;
- suprema where available;
- arithmetic operations once defined.

Do not identify set-coded ordinals with mathlib ordinals by definitional equality.

### Chapter 3 — Cardinal Numbers

Follow Jech's development of:

- equinumerosity;
- injections/surjections/bijections;
- cardinal comparison;
- Cantor's theorem;
- Hartogs-type results;
- initial ordinals/cardinals;
- finite/countable/uncountable distinctions;
- cardinal operations introduced in this chapter.

Build bridges to mathlib `Cardinal` where they reduce duplication.

Document carefully when a cardinal is:

- a set-coded initial ordinal;
- an external mathlib cardinal;
- or a bridge between the two.

### Chapter 4 — Real Numbers

Follow the construction actually used in the supplied edition.

Do not substitute a completely unrelated real-number construction merely because mathlib already has `ℝ`.

The target pattern is:

1. formalize Jech's chosen set-theoretic construction sufficiently faithfully;
2. establish the expected algebraic/order properties required by the chapter;
3. when feasible, construct a bridge/isomorphism to standard mathlib objects such as `ℕ`, `ℤ`, `ℚ`, and `ℝ`;
4. use the bridge to avoid unnecessary redevelopment of routine algebra/analysis;
5. translate relevant results back to Jech's representation.

Clearly mark any place where full construction is deferred in favor of an abstract characterization.

### Chapter 5 — The Axiom of Choice and Cardinal Arithmetic

Formalize the variants and consequences of Choice used by Jech, including equivalences when present.

All foundational uses of Choice should pass through `Foundations/ChoiceBridge.lean`.

Develop cardinal arithmetic in the book's order, with explicit connections to the cardinal framework from Chapter 3.

If mathlib already proves an abstract cardinal-arithmetic theorem, prefer transport through the established bridge over duplicating a difficult proof, provided the textbook-facing statement and relevant construction remain visible.

### Chapter 6 — The Axiom of Regularity

Although Regularity is primitive in the `SetTheory` class, follow Jech's chapter as mathematics rather than treating every result as trivial.

Develop the consequences and hierarchy constructions appearing in the PDF.

Potential topics include:

- well-foundedness consequences;
- transitive closure;
- rank;
- cumulative hierarchy;
- set induction;
- structural consequences of Foundation/Regularity.

Distinguish:

- what is immediate from the primitive ConLeche regularity field;
- what Jech proves from his axiom formulation;
- what requires derived hierarchy machinery.

### Chapter 7 — Filters, Ultrafilters and Boolean Algebras

Formalize Jech's definitions at the set-theoretic level.

Establish bridges to mathlib's abstract filter and Boolean-algebra APIs whenever useful.

Keep careful separation between:

- a filter as a set-coded family of subsets in `V`;
- Lean/mathlib `Filter α`;
- Boolean algebras as set-coded objects in Jech;
- Lean type-class Boolean algebras.

Formalize the ultrafilter results and Boolean-algebra constructions in book order.

If an ultrafilter existence theorem uses Choice, route it through the chapter-5/choice bridge and document the dependence.

### Chapter 8 — Stationary Sets

Develop the ordinal/cardinal infrastructure necessary for:

- cofinality;
- closed unbounded sets;
- clubs;
- stationary sets;
- normal functions/diagonal intersections as required by the text;
- pressing-down/Fodor-type results if they occur in this chapter;
- related ideals and combinatorics introduced here.

Reuse the ordinal/cardinal bridges, but ensure that textbook-facing statements remain faithful to Jech's ambient sets and ordinals.

This chapter is likely to expose weaknesses in earlier ordinal/cardinal APIs. Refactor earlier common infrastructure rather than creating local hacks.

### Chapter 9 — Combinatorial Set Theory

Follow the supplied PDF exactly for the principles developed here.

For each combinatorial principle:

- formalize its precise set-theoretic statement;
- record all cardinal regularity/cofinality assumptions explicitly;
- create reusable definitions rather than theorem-local encodings;
- prove implications/equivalences in Jech's order;
- distinguish ZFC theorems from additional principles or hypotheses.

Where mathlib has relevant infinite Ramsey, partition, tree, or cardinal combinatorics, bridge cleanly instead of conflating representations.

### Chapter 10 — Measurable Cardinals

Exercise strict axiom hygiene.

The ConLeche `univChain` gives strong inaccessible-universe structure, but **must not be used to manufacture measurable cardinals** or otherwise collapse the distinction between inaccessible and measurable strength.

Formalize:

- the definition(s) of measurable cardinal used by Jech;
- measures/ultrafilters on a cardinal;
- completeness and normality properties as introduced;
- ultrapower-related elementary material if present in this chapter;
- consequences proved from the assumption that a measurable cardinal exists.

Theorems should be conditional on the relevant large-cardinal hypotheses exactly as in the book.

Do not claim existence unless it follows from an explicit hypothesis available in the theorem statement.

### Chapter 11 — Borel and Analytic Sets

Establish the topology/descriptive-set-theory bridge carefully.

Follow Jech's chosen coding of:

- the relevant spaces of reals;
- open/closed sets;
- Borel sets and the Borel hierarchy;
- analytic sets;
- continuous images/projections/codes as applicable.

Mathlib topology may be used aggressively after proving that the Jech representation corresponds to the required topological structure.

Do not silently replace Jech's set-theoretic real line with mathlib `ℝ` unless the bridge from Chapter 4 has already been established and the theorem is explicitly transported across it.

---

## 9. Exercises

Exercises are part of the project, not optional decoration.

### 9.1 File layout

Prefer:

```text
Jech/ChapterNN/SectionMM/Exercises.lean
```

or, for chapter-wide exercise sets:

```text
Jech/ChapterNN/Exercises.lean
```

### 9.2 Naming

Use semantic names plus an exercise locator in the doc comment:

```lean
/--
**Source:** Jech, Chapter 8, Exercise 3.

Natural-language statement:
...

Proof idea:
...
-/
theorem club_intersection_exercise ...
```

### 9.3 Feasibility policy

Attempt an exercise if:

- it is a definite mathematical proposition;
- its prerequisites have been formalized;
- solving it would not require reproducing a major later chapter prematurely.

For a deferred exercise, add an entry to the chapter README:

```markdown
| Exercise | Status | Blocker | Intended later dependency |
|----------|--------|---------|---------------------------|
| ...      | deferred | ...   | Chapter ...               |
```

Return to deferred exercises when the blocker is later implemented.

### 9.4 No fake solutions

Do not turn an exercise into an axiom, hypothesis, or opaque declaration merely to mark it complete.

If a proof is not available, mark it as deferred rather than weakening standards.

---

## 10. Coverage tracking

Every chapter README must contain a coverage table.

Example:

```markdown
| PDF locator | Kind | Lean declaration/file | Status | Notes |
|-------------|------|-----------------------|--------|-------|
| §2, Def. ... | definition | `...` | done | faithful |
| Thm. ... | theorem | `...` | done | uses ordinal bridge |
| Ex. ... | exercise | `...` | deferred | needs Chapter 5 |
```

Allowed statuses:

- `done`;
- `done_with_bridge`;
- `partial`;
- `deferred`;
- `not_formalized`;
- `expository_only`.

At chapter completion, there must be no unlisted mathematical result from the chapter.

---

## 11. Proof engineering rules

### 11.1 Prefer theorem reuse

Search, in this order:

1. local project API;
2. ConLeche derived set-theory API;
3. mathlib;
4. prove a new theorem.

Do not reprove a large standard result until checking existing libraries.

### 11.2 Avoid brittle proof scripts

Prefer structured terms and stable lemmas over long sequences of fragile simplifier invocations.

Use `simp` with curated lemmas.

Avoid global `[simp]` attributes on dangerous set-theoretic rewrite rules unless they demonstrably improve termination and predictability.

### 11.3 Public API before automation

For recurring patterns, first prove clean reusable lemmas, then add local automation.

Do not make later chapters depend on opaque tactic magic that has no mathematical API.

### 11.4 Extensionality

Create and consistently use extensionality lemmas for set-coded constructions.

Where possible, support idioms such as:

```lean
apply SetTheory.ext
intro z
simp [definition]
```

without making simplification loops.

### 11.5 Typeclass discipline

Keep `[SetTheory V]` explicit at namespace/module level.

Do not introduce multiple competing `SetTheory` instances for the same `V` in ordinary chapter code.

### 11.6 Classical reasoning

Use `classical` locally where needed rather than globally where practical.

Document foundationally significant choice uses separately from ordinary propositional classical reasoning.

---

## 12. Axiom and dependency auditing

Create an audit module per chapter:

```text
Jech/ChapterNN/Audit.lean
```

It should:

- import the chapter umbrella;
- `#check` major public declarations;
- use `#print axioms` on selected major theorems;
- document any unexpected dependencies.

The project should aim for the following invariant:

> A theorem corresponding to a Jech theorem should depend only on the assumptions Jech uses, plus explicitly documented bridge principles required by the ConLeche representation.

Because `SetTheory` is a parameter carrying stronger fields, printed global axioms do not reveal which of its fields a proof uses. Perform all of:

1. whole-project logical-axiom collection, rejecting placeholders and unexpected axioms;
2. direct source/import checks, detailed-doc checks, and an import-DAG check;
3. transitive traversal of declaration proof/definition bodies, including `Expr.proj`, with raw field-dependency paths;
4. an additional report that cuts only the enumerated empty/Infinity bootstrap boundary constants, failing on any surviving universe-chain path.

Do not count every field in the *type of the class* as a used field. Distinguish proof-body dependencies from dependencies in theorem statements and in the meanings of their defined objects. Keep the raw report: cutting a bootstrap path is classification, not elimination of the assumption. Standard logical axioms such as `propext`, `Classical.choice`, and `Quot.sound` are reported transparently; they do not by themselves classify mathematical uses of Choice.

Maintain a simple audit document:

```text
Jech/AXIOM_AUDIT.md
```

with a table such as:

```markdown
| Result family | Jech assumptions | Lean/ConLeche bridge | Extra strength used? |
|---------------|------------------|----------------------|----------------------|
| Cantor theorem | ZF fragment | Separation/Power Set/Extensionality | No new universe use; inherited bootstrap paths reported |
| Well-ordering | AC | ChoiceBridge | meta-choice behind bridge |
| ... | ... | ... | ... |
```

---

## 13. Handling discrepancies with Jech

When the formal foundation and the textbook differ:

1. identify the discrepancy explicitly;
2. state the Jech-style principle as a theorem;
3. prove it from the ConLeche interface if possible;
4. put the proof in a bridge module if it is foundational or broadly reused;
5. from then on, use the Jech-shaped theorem;
6. document the mismatch once in detail and reference that documentation later.

Do not repeatedly re-explain the same foundational mismatch in every proof.

### 13.1 If a Jech principle is not derivable

If a principle cannot be derived from the chosen interface:

- do not silently add it as an axiom;
- first verify whether it is actually needed or only used in a different formulation;
- look for an equivalent theorem already derivable;
- if a genuinely additional assumption is unavoidable, introduce it as an explicit local typeclass/hypothesis in a separate module, with a prominent strength note.

Example pattern:

```lean
class AdditionalPrinciple (V : Type u) [SetTheory V] : Prop where
  ...

theorem result_requiring_extra
    [AdditionalPrinciple V] :
    ...
```

Use this only as a last resort.

---

## 14. Handling inaccessible-universe strength

The ConLeche universe chain is an ambient assumption of the formalization. Its empty/Infinity bootstraps are explicitly allowed under §2.4 and must not be described as eliminated. No further universe argument may distort Jech’s theorem statements.

In particular:

- do not derive arbitrary “there exists an inaccessible cardinal” results and inject them into chapters where Jech does not assume one;
- do not use a Grothendieck universe as a shortcut for Replacement, collection, closure, rank existence, or size bounds when ordinary ZFC arguments are available;
- do not use the universe tower to settle large-cardinal existence questions;
- do not infer measurable cardinal existence from inaccessible cardinal data.

Beyond the two foundational bootstraps, any intentionally requested universe extension must have an explicit name and strength note and live outside ordinary textbook mathematics, for example:

```text
Jech/Extensions/GrothendieckUniverses/
```

---

## 15. Mathlib compatibility

Keep the project close to mathlib conventions.

### 15.1 Imports

Use narrow imports when practical. Avoid `import Mathlib` in library files unless there is a strong reason.

### 15.2 Naming/style

Follow current mathlib Lean 4 naming, formatting, and theorem-statement conventions where they do not conflict with faithful textbook notation.

### 15.3 Existing abstractions

Before defining a general non-set-theoretic abstraction, check mathlib.

Examples:

- orders;
- lattices;
- complete lattices;
- filters;
- Boolean algebras;
- topology;
- equivalences;
- cardinal/ordinal arithmetic.

### 15.4 Bridges should be reusable

Place mathlib interoperability in stable common modules rather than embedding ad hoc conversions inside individual theorem proofs.

---

## 16. Suggested shared infrastructure

As the project grows, factor reusable code into:

```text
Jech/Common/
  Logic.lean
  Sets.lean
  Relations.lean
  Functions.lean

  NaturalNumbers/
    Internal.lean
    Bridge.lean

  Ordinal/
    Internal.lean
    Recursion.lean
    Arithmetic.lean
    MathlibBridge.lean

  Cardinal/
    Internal.lean
    Arithmetic.lean
    MathlibBridge.lean

  Real/
    Internal.lean
    MathlibBridge.lean

  Filter/
    Internal.lean
    MathlibBridge.lean

  BooleanAlgebra/
    Internal.lean
    MathlibBridge.lean

  Topology/
    Bridge.lean
```

Do not create these eagerly if unused; extract them when at least two chapters genuinely share the infrastructure.

---

## 17. Chapter completion checklist

A chapter is complete only if all of the following hold. Inventory completeness, checked mathematical content, checked exercises, and recorded exposition are separate claims; a merely listed deferred mathematical item does not count as formalized. The completion report must list any exclusions and their rationale:

- [ ] The chapter PDF has been inventoried.
- [ ] Section/subsection directory structure mirrors the book reasonably.
- [ ] Every mathematical definition is represented or explicitly marked expository.
- [ ] Every lemma/theorem/corollary included in the completed scope has a checked proof; deferred material is explicitly excluded, and any unresolved required chapter content makes the milestone partial.
- [ ] Every exercise included in the completed scope has a checked proof of its full statement; attempted but unsolved required exercises make the milestone partial.
- [ ] Every public result has a natural-language restatement.
- [ ] Every public result has a proof-idea summary or definition rationale.
- [ ] A continuous original narrative explains the chapter with metadata and Lean code closed; every exercise statement is visible, while complete English proofs and solutions are independently expandable and closed initially.
- [ ] The generated HTML is derived from the Lean sources, accounts for all formal declarations, and works offline with readable mathematics and navigation.
- [ ] Mathematical expressions survive Markdown/HTML conversion exactly, and strict checks account for every expected exercise statement and solution.
- [ ] Editorial-only changes preserve mathematical code tokens; the resulting sources are rebuilt and audited.
- [ ] Foundational discrepancies are documented.
- [ ] Raw universe-chain dependency paths are recorded, and no path outside the declared empty/Infinity bootstrap boundaries survives the audit.
- [ ] No claim of first-order conservativity, model existence, or axiom independence has been inferred from compilation alone.
- [ ] Choice/Replacement uses go through documented bridges where foundationally relevant.
- [ ] Mathlib bridges are documented.
- [ ] A pinned, reproducible `lake build` succeeds with warnings treated as errors, and the independent audit target succeeds.
- [ ] No `sorry`/`admit` remains in completed files.
- [ ] Major theorem axioms/dependencies have been audited.
- [ ] `README.md` coverage table is up to date.
- [ ] Deferred exercises/results have precise blockers.
- [ ] The chapter umbrella import works independently.

Do not begin the next chapter before satisfying this checklist, except for narrowly scoped refactoring required to unblock the current chapter.

---

## 18. Recommended implementation order

Proceed strictly in this order:

```text
Foundations
Chapter 1
audit/refactor
Chapter 2
audit/refactor
Chapter 3
audit/refactor
Chapter 4
audit/refactor
Chapter 5
audit/refactor
Chapter 6
audit/refactor
Chapter 7
audit/refactor
Chapter 8
audit/refactor
Chapter 9
audit/refactor
Chapter 10
audit/refactor
Chapter 11
final cross-chapter audit
```

After each chapter, refactor shared concepts into `Common/` only when doing so improves later development without breaking the correspondence between the book and source layout.

---

## 19. Working protocol for each textbook result

For each definition/theorem/exercise in the PDF, use this micro-workflow:

1. **Locate** the exact item in the PDF.
2. **Restate** it in your own mathematical language.
3. **Identify dependencies** on earlier Jech results.
4. **Identify foundational dependencies** (Extensionality, Replacement, Choice, etc.).
5. **Choose representation** (internal set-coded vs bridge to mathlib).
6. **Search existing APIs** in ConLeche and mathlib.
7. **State the Lean declaration** faithfully.
8. **Prove it** without stronger assumptions than necessary.
9. **Write the doc comment** with:
   - source locator;
   - natural-language statement;
   - proof idea;
   - formalization notes;
   - axiom note when relevant.
10. **Compile immediately.**
11. **Add it to the coverage table.**
12. **Audit** major results before closing the section.

---

## 20. Handling hard proofs

For a difficult theorem:

1. formalize the exact theorem statement first;
2. prove prerequisite lemmas separately;
3. isolate representation/transport issues from mathematical issues;
4. search mathlib for an abstract theorem;
5. if using transport, prove the bridge independently;
6. keep the final proof short enough that its mathematical structure is visible.

If blocked:

- leave no `sorry` in a file labeled complete;
- move the theorem to a clearly marked `Pending.lean` or record it as deferred in the README;
- document the exact missing lemma or infrastructure;
- continue only when later material does not depend on the blocked theorem.

When later chapters supply the missing infrastructure, return and close the gap.

---

## 21. Formalization quality target

The finished development should serve simultaneously as:

1. a machine-checked formalization;
2. a readable companion to Jech Chapters 1–11;
3. a reusable Lean library for axiomatic set theory;
4. a demonstration that the ConLeche `SetTheory` interface supports ordinary textbook mathematics;
5. a foundation that could later be extended to Jech's chapters on models, constructibility, forcing, large cardinals, and further descriptive set theory.

Therefore prioritize:

- mathematical faithfulness;
- explicit foundational accounting;
- readable APIs;
- reusable bridges;
- detailed comments;
- theorem dependency discipline;
- compatibility with mathlib conventions.

Do not optimize merely for the shortest Lean proof.

---

## 22. Initial deliverables before Chapter 1

Before formalizing Chapter 1 proper, produce:

### `Jech/Foundations/FOUNDATION_MAP.md`

A table mapping Jech's axioms/principles to the ConLeche implementation:

```markdown
| Jech principle | ConLeche status | Bridge declaration | Notes |
|----------------|------------------|--------------------|-------|
| Extensionality | primitive | ... | direct |
| Pairing | primitive | ... | direct |
| Union | primitive | ... | direct |
| Power Set | primitive | ... | direct |
| Separation | derived | ... | explain derivation |
| Replacement | primitive in stronger Lean-function form | ... | expose Jech-shaped bridge |
| Infinity | derived | ... | ... |
| Regularity | primitive | ... | compare formulations |
| Choice | derived via meta-level classical choice + replacement | ... | isolate dependency |
```

Fill this from the actual current ConLeche source, not from this example alone.

### `Jech/Foundations/API.md`

Document the common textbook-facing API and notation.

### `Jech/AXIOM_AUDIT.md`

Initialize the dependency audit.

### `Jech/Chapter01/README.md`

Inventory Chapter 1 from the supplied PDF before implementation starts.

---

## 23. Source-of-truth priority

When sources disagree, use this priority:

1. the supplied Jech PDF for textbook content and numbering;
2. the checked-out ConLeche source for the foundational API;
3. the checked-out mathlib version for available library theorems;
4. current online documentation only as supplementary guidance.

Never write code against a remembered or web-only API without checking the version present in the project.

---

## 24. Final cross-chapter audit after Chapter 11

After Chapter 11 is complete:

- rebuild from a clean checkout/environment;
- verify all umbrella imports;
- run a repository-wide search for:
  - `sorry`;
  - `admit`;
  - `univChain`;
  - direct foundational `Classical.choose`;
  - duplicated definitions;
  - stale TODOs;
- review every `univChain` occurrence manually;
- review all explicit Choice and Replacement bridge uses;
- ensure all deferred items are collected in one project-level report;
- verify chapter coverage tables against the PDF one final time;
- generate a dependency summary showing which chapters use which foundational principles;
- identify candidates suitable for upstreaming to ConLeche or mathlib.

Create:

```text
Jech/FINAL_REPORT.md
```

with:

- chapter completion percentages;
- unsolved/deferred exercises;
- known foundational mismatches;
- bridge inventory;
- major mathlib reuse points;
- extra assumptions, if any;
- technical debt;
- suggested next work for Chapter 12 and beyond.

---

## 25. Non-negotiable constraints

1. Use the ConLeche-style `SetTheory` type class as the foundational universe.
2. Follow the supplied Jech PDF sequentially through Chapters 1–11.
3. Preserve the book's mathematical dependency order whenever practical.
4. Bridge foundational discrepancies explicitly rather than silently changing theories.
5. Do not use the Grothendieck-universe chain as a shortcut for ordinary ZFC mathematics.
6. Solve exercises when feasible and track every unsolved one.
7. Every public formal result must include:
   - a natural-language restatement;
   - a mathematical proof-idea summary;
   - formalization notes where useful.
8. Mirror chapter/section/subsection structure in directories and modules.
9. Keep internal set-theoretic representations distinct from mathlib abstractions and connect them with named bridges.
10. No hidden omissions, no fake axioms, and no `sorry` in completed material.
11. Build and audit each chapter before moving to the next.
12. Prefer faithful, maintainable mathematics over tactic cleverness.
