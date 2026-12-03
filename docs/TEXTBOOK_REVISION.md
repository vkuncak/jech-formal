# Chapter 1: the readable source edition

The canonical chapter remains the Lean source. This revision adds a continuous
English mathematical narrative and generates an offline HTML reader from the
same files. It preserves the existing formal statements and proofs.

## What a reader sees

The main text develops the subject from membership and the failure of
unrestricted comprehension through classes, elementary constructions, products,
relations, functions, partitions, natural numbers, finiteness, and the axiom
comparisons. Definitions, hypotheses, examples, and complete statements of all
fifteen exercises are visible by default. Full mathematical proof arguments and
exercise solutions are in independently expandable Proof/Solution panels, closed
initially. They appear where their prerequisites are available. Historical context and explicit pointers to
later chapters finish the main text; foundation appendices explain the formal
assumptions.

Between these passages, compact disclosures offer the nearby formal statements
and proofs. Their declaration notes are separately expandable. The original
Source, Statement/Definition, Proof/Rationale, Formalization, and relevant Axiom
note fields remain attached to the declarations. Reading those fields is
optional for following the mathematical narrative.

`book/chapter01.json` specifies the reading order and module titles. It does not
contain a second copy of the prose. `scripts/render_textbook.py` renders the
ordinary Markdown in `/-! ... -/` comments, native HTML proof disclosures, and the mathematical code into one
HTML file, with mathematical typesetting, navigation, search, source-copy and
download controls, and a prose print layout. See `TEXTBOOK_RENDERER.md` for the
authoring convention and commands.

## Statement and solution revision

The second readable edition gives every exercise an individual numbered
heading and a complete visible **Statement.** The original exercise arguments
remain available in closed **Solution** panels; other substantial mathematical
arguments use closed **Proof** panels. Section, subsection, and exercise titles
use a stronger bold weight. The Lean declarations and their metadata remain
unchanged.

This revision also fixes a conversion defect in formulas containing comparison
signs. Previously, Markdown could interpret the `<n` in
`$$n=\{m\in\omega:m<n\}.$$` as raw HTML before the math extension saw it,
discarding the remainder while registering no KaTeX error. The revised pipeline
protects complete TeX expressions before Markdown/HTML processing and checks
their exact recovery. Release checks now include source math accounting and
complete exercise-statement/solution coverage, in addition to browser rendering.

## Editorial review

The mathematical review checked the new explanations against the actual Lean
statements. It paid particular attention to these points:

- Ordered-pair injectivity includes the case of equal coordinates and uses
  predicates about common members without assuming extra set constructions.
- Composition retains the whole inner domain only under the stated range/domain
  compatibility condition; a concrete counterexample explains the condition.
- Surjectivity of a graph requires both containment of assigned values in the
  target and coverage of that target.
- Membership-minimal elements are distinguished from least elements, and
  inclusion-maximal members from greatest members.
- The witness to Tarski infinitude is the family of natural numbers, viewed as
  a subfamily of the power set of the naturals, rather than that entire power set.
- Partial Replacement uses single-valuedness without silently adding totality;
  the singleton-or-empty construction avoids Separation in the bridge needed
  for Exercise 1.14.
- Exercise 1.15 uses each explicit weak bound and Separation to obtain the exact
  set, without appealing to the stronger operation being recovered.
- External assignments in the formal foundation are distinguished from
  first-order-definable assignments in the textbook schema.
- The empty-set and Infinity bootstraps, and the foundational use of classical
  selection, remain visible in the prose and the dependency documentation.

## Verification and its limits

The compiler continues to check 304 public mathematical declarations, with
warnings treated as errors. The independent axiom/body audit and source audit
are retained. The added `Introduction.lean` contains prose only, and its import
is the one permitted noncomment change to the existing chapter umbrella.

`scripts/check_editorial_preservation.py` compares the current source with a
baseline extracted from the preceding delivered source archive. It checks the
noncomment token sequence, literal contents, and original declaration metadata.
The resulting report is `verification/editorial-preservation.json`.

The renderer checks exact source-span coverage and can compare its declaration
inventory with the compiled audit. Its unit tests exercise the lexical cases
that could otherwise confuse comments with Lean code. The render report at
`book/Chapter01.render-report.json` records source hashes, coverage, declaration
counts, prose counts, and vendored dependency versions. Browser verification is
recorded separately in `verification/textbook-browser.json`.

Kernel checking verifies the formal layer. It does not mechanically certify
the English explanations, the historical notes, or the reader's experience;
those received mathematical and visual review. The relative-foundation limits
documented in `Jech/AXIOM_AUDIT.md` remain unchanged. No new model-existence or
first-order conservativity claim is made by this editorial revision.
