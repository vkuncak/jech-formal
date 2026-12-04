# A textbook written in Lean

The `.lean` files are the primary text. They contain both the continuous English exposition and the formal development. The renderer makes a second, convenient reading format from those same files. It does not introduce a separate Markdown manuscript that must be kept in sync.

## Build the reader

From the project directory, run:

```bash
python3 scripts/render_textbook.py \
  --manifest book/chapter01.json \
  --output book/Chapter01.html \
  --strict
```

This produces `book/Chapter01.html` and `book/Chapter01.render-report.json`. Open the HTML directly in a modern browser. No server, internet connection, JavaScript package installation, or Python package installation is needed. Python 3.10 or later is required.

All Python dependencies are bundled under `scripts/textbook_assets/python`. KaTeX, its CSS, and its WOFF2 fonts are also bundled. The HTML embeds its scripts, styles, fonts, search index, and original Lean source. It makes no network requests while being read. External source links remain ordinary links that a reader may choose to follow.

The build also works in isolated Python without site packages:

```bash
python3 -I -S scripts/render_textbook.py \
  --manifest book/chapter01.json \
  --output book/Chapter01.html \
  --strict
```

To validate parsing and coverage without replacing the HTML, add `--check`. Use `--report PATH` to choose a different report destination. Paths supplied to the command are resolved against the project directory; the command does not depend on the shell's current directory.

## Write the narrative in ordinary Lean comments

Use `/-! ... -/` comments between complete Lean commands for the text that a reader should see without opening the formal layer:

````lean
/-!
## Membership determines a set

Suppose two sets have exactly the same members. Extensionality says that
there is then no remaining distinction between them. In symbols,

$$
  \bigl(\forall x\;(x\in A\leftrightarrow x\in B)\bigr)\longrightarrow A=B.
$$

The next result records this principle in the chosen set universe.
-/

/--
**Source:** Chapter and page reference.
**Statement:** A precise restatement of the formal result.
**Proof idea:** The mathematical reason it holds.
**Formalization:** Any representation detail needed by a proof reader.
-/
theorem an_example ... := by
  ...
````

This is an authoring illustration, not a new formal declaration. In actual project source, use complete checked statements and proofs.

The visible narrative supports ordinary Markdown through Python-Markdown: paragraphs, headings, lists, emphasis, links, block quotations, fenced code blocks, and tables. The manifest supplies each module's title, so `##` is a convenient level for subsections in the narrative. Heading levels are shifted one level beneath the book title when rendered.

Use `$...$` for inline mathematics and `$$...$$` for displayed mathematics. The bundled math extension also accepts `\(...\)`, `\[...\]`, and supported TeX environment delimiters. KaTeX typesets these expressions in the browser. Use `\$` for a literal dollar sign. Dollar signs inside inline or fenced code stay code.

Write TeX comparisons normally: `$m<n$` and `$$n=\{m\in\omega:m<n\}.$$` need no HTML escaping. Complete formulas are reserved **before** Markdown processes HTML, table separators, or emphasis; their exact original TeX is restored only into escaped math elements. This also preserves `>`, `&`, and multiline expressions. Unmatched delimiters and formulas that fail to reach the output are rendering errors, even if the remaining formulas happen to typeset successfully.

A table uses standard Markdown syntax:

```markdown
| Construction | Membership condition |
| --- | --- |
| Intersection | $x\in A$ and $x\in B$ |
| Difference | $x\in A$ and $x\notin B$ |
```

Keep the ordinary mathematical explanation in narrative comments. A reader should be able to follow the chapter while skipping every source locator, proof-engineering note, and Lean declaration.

## Show exercise statements and fold their solutions

Give each exercise its own ordinary Markdown heading and a visible bold `Statement.` label. Put the natural-language solution inside a standard HTML disclosure with Markdown enabled:

````lean
/-!
## Exercise 1.99: an illustrative claim

**Statement.** Prove that every member of $\omega$ is a subset of $\omega$.

<details class="proof" markdown="1">
<summary>Solution</summary>

The solution is ordinary Markdown. It can contain paragraphs, lists,
tables, and mathematics such as

$$n=\{m\in\omega:m<n\}.$$

</details>
-/
````

This is an authoring illustration, not an additional chapter exercise or a replacement for the complete statement of Exercise 1.3.

Use `<summary>Proof</summary>` or a descriptive label such as `<summary>Proof of the converse</summary>` for a proof outside an exercise. The class remains `proof`. No new Lean command or macro is involved: the entire block is still an ordinary Lean narrative comment.

These disclosures are closed by default. The renderer removes an accidental `open` attribute. A summary is required; a missing summary is an error. Use `markdown="1"` so paragraphs and mathematics inside the HTML element are parsed as Markdown. Keep the opening and closing tags within the same `/-! ... -/` comment.

The statement stays outside the disclosure. The exercise heading and statement are therefore readable without revealing its answer. Section, subsection, module, and exercise headings use boldface. For a multipart exercise, a single visible statement may describe all parts, followed by several Solution panels in later narrative blocks of the same module. Intervening subsections do not break that association.

Natural proofs and solutions have their own search entries. Their contents are excluded from ordinary visible-narrative search entries, so selecting a result inside a solution opens the correct disclosure. Complete source downloads still contain the original comments exactly.

## Keep declaration notes available without interrupting the prose

Use `/-- ... -/` comments for declaration metadata. Consecutive declarations between narrative comments are collected into one compact disclosure headed “Formal statements and proofs.” Opening it reveals the declaration names; each declaration has separate disclosures for its notes and its exact Lean code.

The renderer recognizes these bold metadata labels and presents each field as a separate paragraph:

- Source;
- Statement or Definition;
- Natural-language statement or definition;
- Proof or Proof idea;
- Rationale or Definition rationale;
- Formalization or Formalization notes;
- Axiom note.

Both colon and full-stop forms are accepted, including labels embedded inline in older comments. This formatting is a derived display operation. The original docstring is retained byte-for-byte in the complete source, and the renderer never rewrites a `.lean` file.

For a numbered lemma or theorem, give the declaration for the full result a direct source citation such as `Jech, Chapter 2, p. 18, Lemma 2.4.` Qualify citations for intermediate steps so the renderer can distinguish them. If citations alone leave the match ambiguous or the formalization spans several declarations, list their fully qualified names in statement order in `book/numbered-lemmas.json`. The link still opens the numbered result in the prose.

A constructor's docstring belongs to its enclosing inductive declaration. For example, the comments on the constructors of `Formula` remain inside the displayed `Formula` code. They are not misclassified as independent textbook declarations. Private helpers are also retained and labeled as helpers.

Imports, namespace commands, variables, attributes, trailing checks, and other code outside declarations remain accessible in “Lean context” disclosures. Every module additionally has a “Complete Lean source” disclosure, a copy button, and a download button for the exact original file.

## Reading order

`book/chapter01.json` is a small ordered manifest:

```json
{
  "title": "Axioms of Set Theory",
  "subtitle": "Chapter 1 · A mathematical text with checked Lean proofs",
  "chapter": "1",
  "modules": [
    {"path": "Jech/Chapter01/Introduction.lean", "title": "Beginning with sets"},
    {"path": "Jech/Chapter01/Language.lean", "title": "A language for set theory"},
    {"path": "Jech/Foundations/Core.lean", "title": "The ambient set universe", "kind": "appendix"}
  ]
}
```

Module paths are relative to the project root. They must identify distinct `.lean` files within the project. The manifest controls reading order; Lean imports still control compilation order. It contains presentation metadata only. All explanatory prose belongs in the Lean files.

The optional `expected_exercises` field is a list of exercise numbers, for example `["1.1", "1.2"]`. The Chapter 1 manifest lists all fifteen numbers from `1.1` through `1.15`. In strict mode, each expected exercise must have exactly one visible exercise heading, a visible `Statement.` label, and at least one collapsed Solution panel. Missing, duplicate, or unexpected exercises fail validation. This is a structural completeness check; mathematical review still determines whether a statement and solution are adequate.

## Reader controls

The book link returns to `index.html`. The chapter title and its
lemma index stay at the top of the reading pane while you scroll. The
chapter index is open initially and can be filtered by name or collapsed
to make more room for the text. The full lemma index covers every chapter
and lists the English statement and Lean signature of each result.

Hover over a linked lemma or focus it with the keyboard to preview both
statements. Press Escape to dismiss the preview, or follow the link to
jump to its original destination. Both indexes and previews work from
the local HTML pages.

The contents panel includes both module titles and narrative headings. It stays alongside the text on a wide screen and becomes a native collapsible panel on a small screen.

Search covers narrative, headings, natural proofs and solutions, declaration names, structured notes, Lean proofs, and context code. Selecting a result opens the enclosing disclosures and moves to the relevant text. Enter selects a result; the previous and next controls move through results; `/` focuses search and Escape clears it.

Public declarations have stable anchors of the exact form `decl-<fully.qualified.Lean.name>`. For example, `[checked Russell argument](#decl-Jech.Chapter01.russell_no_set)` links directly to the chapter's theorem. Private helpers include their module in a hashed anchor key to avoid collisions. A direct hash link to a declaration opens its formal group, notes, and code. Adding or changing narrative before a declaration does not change its anchor.

In narrative and declaration notes, a Lean name in backticks links to its public declaration when the name is fully qualified or has a unique match. Qualify single-character declaration names to distinguish them from mathematical variables. Fully qualified names also link from the displayed Lean declarations and proofs. A Markdown link to a public `#decl-…` anchor works across chapters. When a declaration is printed in several chapters, the renderer prefers the current chapter and otherwise uses its first appearance in the book.

Prose citations such as `Theorem 2.12` link to an identically numbered visible heading or bold statement label such as `**Theorem 2.12.**`. The same rule covers definitions, lemmas, propositions, corollaries, and roman-numbered subparts. A heading takes precedence over a repeated statement label. Ambiguous or unavailable citations stay as text. Fenced code, math, and existing links retain their contents.
Numbered previews use direct source citations to identify a checked theorem.
`book/numbered-lemmas.json` records reviewed matches where the citation
alone is ambiguous or where several Lean declarations establish different
parts of the statement. These matches preserve the reader's destination.

Run `python3 -I -S scripts/render_chapters.py` to regenerate the complete set and keep the `ChapterNN.html` files together. Each link uses a fragment on the current page or a relative link to a sibling chapter, so the links work offline. Building one of the numbered manifests in `book/` still indexes the other chapter manifests and assumes their standard filenames when linking to them.

“Open formal layer” opens formal groups and Lean proof code while leaving natural-language solutions closed. “Read prose” closes natural proofs and solutions, the formal layer, and complete-source disclosures. Individual summaries remain ordinary keyboard-accessible HTML disclosure controls.

“Print prose” prints the continuous text and mathematics, omitting navigation and formal disclosures. Closed natural proofs and solutions are omitted; any that the reader explicitly opened remain in the printout. Use “Read prose” before printing if no solutions should appear. To retain formal code as an artifact, use the Lean files themselves.

## GitHub Actions and Pages

The **Lean and textbook** workflow runs on GitHub-hosted Ubuntu runners. **Verify Lean build** uploads an audit for the checked-out Lean inputs. **Generate textbook HTML** checks the audit against the source files, tests the renderer, and builds the `github-pages` artifact.

The Lean job reuses a successful audit on an exact cache hit. Changes to Lean modules, the toolchain, Lake configuration or dependency manifests, vendored dependencies, or verification scripts require a new build and audit. Changes limited to the renderer, presentation manifests, or generated HTML reuse a matching audit when one is available. Pull requests can restore matching caches from `main` or their own prior runs. A cache produced only on a pull request is scoped to that pull request, so new Lean inputs first verified in a pull request are built again when they reach `main` and seed its cache.

Set **Settings → Pages → Build and deployment → Source** to **GitHub Actions**. After the first successful run on `main`, **Publish textbook to GitHub Pages** deploys the generated artifact and reports the site URL in the `github-pages` environment. A manual workflow run from `main` can also publish the site.

## Source coverage and strict validation

The renderer accounts for the entire source as contiguous, nonoverlapping spans. Joining those spans reconstructs the input exactly. This accounting includes prose comments, metadata, code, ordinary comments, and whitespace. UTF-8 byte counts and SHA-256 hashes are recorded per source file. Every declaration additionally receives an exact code-span hash, qualified name, line locator, visibility, and anchor.

The render report contains:

- the manifest hash and renderer version;
- total narrative word counts and separate counts for default-visible text and folded proofs, excluding mathematical spans, code, and metadata;
- the number of narrative blocks and formal disclosures;
- natural proof and solution inventories, including their exercise associations;
- expected-exercise coverage and visible statement checks;
- every interpreted math expression, its exact TeX, source delimiter, comment-relative offsets, and output identifier;
- dollar-character accounting across interpreted Markdown and the remaining literal Lean source;
- public declaration and private-helper inventories;
- exact per-file character and UTF-8 byte coverage;
- declaration anchors and code-span hashes;
- dependency versions and verified vendored-file hashes;
- comparison with the compiled audit, when available;
- the final HTML size and hash.

By default, `--strict` compares the manifest's public declarations with `verification/audit-report.json`, requires that audit to have passed, and rejects missing attached declaration metadata. The sets of names must agree exactly. Thus an omitted module, lost declaration, or newly introduced public result cannot silently disappear from this chapter's reader. Supply `--audit-report PATH` when working with another explicitly scoped audit.

When `expected_exercises` is supplied, strict mode also enforces the exercise structure described above. Math-source accounting runs in every mode, including `--check`: each complete source expression must produce exactly one output element containing the same TeX. Dollar characters in literal code, HTML attributes, and escaped dollar signs are accounted for separately. Constructor documentation retained inside a Lean declaration is literal source code, not a second interpreted Markdown manuscript.

The renderer does **not** replace Lean compilation. Run the project's usual verification workflow after changing formal code:

```bash
bash scripts/verify.sh
```

Comments-only editorial work can also be checked with the project's editorial preservation scanner. A source-coverage report proves that the renderer retained the input; it does not prove that a changed input has the same mathematical meaning.

## Supported Lean layout and limits

The converter is a lightweight literate-source scanner, not a complete Lean parser. It supports the command layout used by this project: ordinary top-level declarations, namespace and section blocks, leading attributes and modifiers, indented proof bodies, equation-style definitions, and inductive declarations with constructor docstrings.

Its lexical scanner handles nested block comments, line comments, ordinary strings, raw strings with hash delimiters, interpolated strings with nested expressions, quoted identifiers, character literals, and apostrophes inside identifiers. Comments or declaration-like text inside those constructs do not become narrative or declarations.

Place narrative comments between complete commands. The scanner does not ask Lean's parser to determine whether an arbitrarily placed narrative comment interrupts a tactic block, quotation, or unusual macro-generated command. Unrecognized command text is retained as context and in the complete source, rather than discarded. The strict comparison against compiled declaration names is an additional check for this limitation.

Source copy and download operations preserve the exact original text, including line endings. Syntax-highlighted visual presentation may normalize line-ending display. Per-declaration copies contain that declaration's original code span; imports, namespace state, and variables remain in the surrounding context and the complete file.

## Reproducibility, licenses, and offline assets

The bundled distributions are pinned:

| Component | Version | License | Role |
| --- | --- | --- | --- |
| Python-Markdown | 3.7 | BSD 3-Clause | Markdown and tables |
| python-markdown-math | 0.8 | BSD 2-Clause | Mathematics delimiters |
| Pygments | 2.21.0 | BSD 2-Clause | Lean syntax highlighting |
| KaTeX | 0.16.11 | MIT | Browser mathematics and fonts |

`scripts/textbook_assets/dependencies.json` records upstream package URLs, archive hashes, and hashes for every retained upstream file. These files are unmodified. Only the needed KaTeX JavaScript, CSS, license, README, and WOFF2 fonts are retained from its distribution. License notices are included alongside the tools and embedded in the standalone reader.

The custom renderer reserves complete source mathematics before Markdown/HTML parsing, then converts the math extension's intermediate nodes into escaped, inert spans. KaTeX processes those spans with `trust: false`. A small HTML allowlist admits normal formatting and native `details`/`summary` disclosures; executable or remote-loading HTML is rendered inert, and event handlers are discarded. The final page has a restrictive content-security policy and embeds every resource needed for reading.

The same source, manifest, assets, and renderer produce identical HTML bytes. No timestamp or random identifier is inserted. Regeneration verifies upstream-file checksums before rendering.

## Tests

Run the supplied unit suite without site packages:

```bash
python3 -I -S -m unittest discover -s scripts -p test_render_textbook.py -v
```

The suite covers adversarial lexical cases, constructor docstrings, metadata attachment, private helpers, stable anchors, exact source reconstruction, Unicode and CRLF input, trailing context code, Markdown tables, mathematics, HTML and script-data escaping, field formatting, manifest validation, deterministic output, offline fonts, and agreement with the actual chapter's compiled declaration inventory. It includes the original set-builder regression with `<`, comparisons with `>`, alignment ampersands, multiline formulas, literal dollar signs in code/HTML, every actual chapter math payload, safe proof folding, hidden-solution search indexing, and all fifteen exercise statements and solutions.

Browser verification is a separate step. The page exposes `window.textbookDiagnostics`, including the expected and actual math counts, their equality, KaTeX errors, proof and solution counts, and search inventory size. Check both zero math errors **and** matching source/output counts: zero errors alone cannot detect an expression that disappeared before reaching KaTeX. UI checks should include direct `file://` loading with networking disabled, narrow and wide layouts, search opening a hidden solution, direct proof/declaration links, source copying/downloading, keyboard disclosure controls, the two layer controls, and printing with solutions closed and explicitly opened.
# Exercise subparts in later chapters

Numbered subparts can be tracked separately with headings such as
`## Exercise 2.8(i): ...` and manifest entries such as `"2.8(i)"`.
Each subpart must have a visible **Statement** and a closed **Solution**
panel. This is useful for intermediate checkpoints: proving part (i)
must not count as completing the whole of Exercise 2.8. The strict
coverage check treats `2.8`, `2.8(i)`, and `2.8(ii)` as different entries.
Use lowercase Roman numerals in manifest identifiers.

