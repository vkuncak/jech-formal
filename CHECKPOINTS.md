# Verified checkpoints

Each checkpoint is a separate commit preserving the original repository history.
The Lean files are the primary source; the chapter readers, offline HTML rendering
utility, pinned dependencies, and verification evidence are included alongside them.

| Checkpoint | Added development | Public declarations | Clean build jobs | Evidence |
|---|---|---:|---:|---|
| 020 | Initial repository baseline | 6,374 | 906 | Existing repository commit |
| 021-r1 | Complete Chapter 8, Boolean isomorphisms, Dushnik–Miller and tree properties, saturated ideals, Polish preliminaries | 6,572 | 968 | [Receipt](verification/releases/checkpoint021-r1.json) · [Browser checks](verification/releases/checkpoint021-r1.browser.json) |
| 022 | Lindenbaum algebra and all Chapter 7 exercises, weak compactness equivalence, indexed additivity and Ulam matrices, Borel hierarchy | 7,002 | 1,062 | [Receipt](verification/releases/checkpoint022.json) · [Browser checks](verification/releases/checkpoint022.browser.json) |
| 023 | Complete Boolean inventory, full Erdos–Rado, Vitali and translation invariance, universal Borel sets | 7,243 | 1,126 | [Receipt](verification/releases/checkpoint023.json) · [Browser checks](verification/releases/checkpoint023.browser.json) |
| 024 | Hamel bases, compact products, Aronszajn trees, normal measures, analytic and Suslin sets | 7,607 | 1,204 | [Receipt](verification/releases/checkpoint024.json) · [Browser checks](verification/releases/checkpoint024.browser.json) |
| 025 | Real Hahn–Banach, special Aronszajn trees, Mahlo/Ramsey and fine measures, analytic separation and projective hierarchy | 7,869 | 1,278 | [Receipt](verification/releases/checkpoint025.json) · [Browser checks](verification/releases/checkpoint025.browser.json) |

The declaration totals cover the cumulative checked development. They do not mean
that every chapter is finished: `book/progress.json` and the chapter inventories
record the exact completed and pending mathematical scope. Checkpoint 021-r1 is
the released edition of 021, including the corrected readable heading labels.

For these releases, the clean build, compiled axiom/dependency audit, source audit,
48 renderer/checkpoint tests, all eleven chapter readers, and exact Chapter 1
preservation checks passed. The updated HTML readers also passed offline browser
checks for mathematics, initially folded proofs and code, declaration search,
anchors, bold section headings, and desktop/mobile layout. The release receipts
bind those checks to the archive SHA-256 values.

Follow `README.md` for the pinned Lean toolchain, building, audits, and rendering.
No Lean build caches, GitHub credentials, or unverified draft modules are included.
