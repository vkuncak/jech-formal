# Compiled checkpoints and chapter readers

The Lean files remain the primary textbook source. A checkpoint contains the
whole development so far, its rendered chapters, the renderer and bundled
assets, and explicit coverage records. A checkpoint may include a partially
formalized chapter. Passing a build means that the included declarations are
checked; it does not mean that every item in the textbook has been completed.

## Render the implemented chapters

From the extracted `jech/` directory:

```bash
python3 scripts/render_chapters.py
```

Open `book/index.html` to see the chapter readers and their progress. Every
implemented chapter has a separate `book/ChapterNN.html`, with its own render
report. The HTML readers work offline. Python 3.10 or later is sufficient;
the Markdown, syntax-highlighting, and math assets are bundled.

The command requires a current, passed compiled/source audit. If the Lean
sources have changed since that audit, first run:

```bash
bash scripts/verify.sh
```

Use `JECH_LAKE=/absolute/path/to/lake` when the pinned Lake executable is not
on your normal path. The pinned Lean toolchain is required for compilation;
it is not included in the ZIP. On Windows, the Python renderer can run normally;
the Bash verification/checkpoint commands can run under WSL or another suitable
Bash environment with Lean installed there.

Rendering can also run in isolated Python, without installed site packages:

```bash
python3 -I -S scripts/render_chapters.py
```

`--check` validates the chapter manifests, source hashes, declaration coverage,
exercise structure, and math accounting without replacing HTML. It still writes
reports. `--progress`, `--audit-report`, and `--output-dir` select other project
inputs or a different reader output directory.

The original single-chapter command remains available:

```bash
python3 scripts/render_textbook.py \
  --manifest book/chapter01.json \
  --output book/Chapter01.html \
  --audit-report verification/audit-report.json \
  --strict
```

For later chapters, `render_chapters.py` prepares chapter-specific audit views
under `verification/chapter-views/`. A view is a documented subset of the passed
overall compiled report, not a separate proof check. The union of all chapter
manifests must contain every public mathematical declaration in that report.
Shared foundation declarations may occur in more than one reader.

## Create a verified checkpoint

Choose a new descriptive label:

```bash
python3 scripts/create_checkpoint.py --label chapter02-orders-001
```

Or select the compiler explicitly:

```bash
python3 scripts/create_checkpoint.py \
  --label chapter02-orders-001 \
  --lake /absolute/path/to/lake
```

The script creates `checkpoints/chapter02-orders-001.zip` and a matching JSON
receipt. An existing checkpoint label is never overwritten. The archive contains
one `jech/` directory. Start with its `README.md` or `book/index.html`.

For every checkpoint, the script:

1. Copies the current source into a fresh staging directory without Lake caches.
2. Builds the complete development with warnings treated as errors.
3. Runs the Chapter 1 and overall compiled dependency audits and source audits.
4. Runs the renderer and checkpoint regression tests.
5. Generates every implemented chapter and the progress index.
6. Checks that the delivered Chapter 1 source and HTML remain unchanged.
7. Rejects the checkpoint if source, documentation, assets, or progress inputs
   changed while verification was running.
8. Packages the checked source and results, verifies ZIP integrity and archived
   source/HTML hashes, and writes a receipt.

The archive excludes compiler caches, temporary files, downloaded toolchains,
and earlier checkpoint ZIPs. The current checkpoint's evidence is in
`verification/checkpoint.json` and the `verification/checkpoint-*.log` files.
Other edition-specific reports retained in `verification/` are historical and
are not substituted for the current build evidence.

`--output-dir` chooses where to put the ZIP and receipt. `--keep-build` retains
the clean staging directory for inspection; a failed build is retained for
diagnosis. No file is uploaded or published by this script.

### Checkpoints while later modules are being drafted

The verifier deliberately checks every mathematical Lean file present in its
project tree. An unfinished, unimported module cannot quietly enter a checkpoint
archive. If parallel work has already begun on the next modules, first make an
explicit stable snapshot that excludes those precise draft `.lean` files, then
run that snapshot's `scripts/create_checkpoint.py`. Each script resolves its
project root from its own location.

Retain the chapter inventories and progress ledger in that snapshot. Record the
excluded draft paths in a top-level `excluded_work_in_progress` list in its
`book/progress.json`, and keep their textbook items in `pending_items`. The
checkpoint receipt preserves this extra ledger information. A checkpoint made
this way certifies the entire included development; it does not claim that the
separately excluded working drafts compile.

## Record completed and unfinished scope honestly

`book/progress.json` is the explicit chapter ledger. Its chapter numbers must
agree with `target_chapters`. Every chapter has one of three statuses:

| Status | Meaning |
| --- | --- |
| `completed` | The inventoried chapter scope is complete; no pending item IDs remain. |
| `in_progress` | The included formal development is checked, but the listed textbook items remain. |
| `pending` | The chapter has not been implemented and has no rendered manifest. |

Each row supplies a title, a scope summary for implemented material, and
`completed_items` / `pending_items` lists. Use stable IDs from the chapter's
inventory in `Jech/ChapterNN/README.md`; do not use a declaration count as a
substitute for a complete inventory. An item cannot occur in both lists. Every
unfinished chapter must identify pending scope.

Here is a small illustrative ledger, not the project's actual completion claim:

```json
{
  "target_chapters": [1, 2, 3],
  "chapters": [
    {
      "chapter": 1,
      "title": "Axioms of Set Theory",
      "status": "completed",
      "manifest": "book/chapter01.json",
      "summary": "The inventoried Chapter 1 scope and its fifteen exercises.",
      "completed_items": ["chapter01-inventory"],
      "pending_items": []
    },
    {
      "chapter": 2,
      "title": "Ordinal Numbers",
      "status": "in_progress",
      "manifest": "book/chapter02.json",
      "summary": "Only the explicitly listed initial results are included.",
      "completed_items": ["ordering-definitions"],
      "pending_items": ["remaining-ordinal-development"]
    },
    {
      "chapter": 3,
      "title": "Cardinal Numbers",
      "status": "pending",
      "completed_items": [],
      "pending_items": ["entire-chapter"]
    }
  ]
}
```

An `in_progress` chapter must identify its checkpoint status in the manifest's
visible subtitle, and its Lean introduction must explain precisely what is
covered and what remains. Keep the actual mathematical exposition in Lean
`/-! ... -/` comments. The index displays the ledger; it does not rewrite the
chapter's generated HTML.

An incomplete chapter's `expected_exercises` manifest field lists only exercises
implemented in that checkpoint. The complete exercise inventory and remaining
exercise IDs must remain explicit in the progress ledger and chapter inventory.
No unfinished exercise is represented by a placeholder proof, a new axiom, or a
misleading completed status.

## Audit and preservation boundaries

`Jech/Chapter01/Audit.lean` retains the original Chapter 1 scope and
`verification/audit-report.json`. `Jech/Audit.lean` imports the root development
and emits `verification/overall-audit-report.json`. The root `Jech.lean` must
import every implemented mathematical chapter. The overall source audit also
detects source declarations omitted from the compiled umbrella.

The compiled audit excludes compiler-registered structure projections from the
public source-declaration inventory and lists those projections separately.
Their bodies remain in dependency traversal whenever a mathematical declaration
uses them. The existing checks for project axioms, unsafe/partial code, unexpected
kernel axioms, and universe paths outside the declared bootstraps remain active.

The original `editorial-preservation.json` documents the earlier Chapter 1
editorial revision. Continuing the book legitimately changes the root import
umbrella and verification tooling, so that old whole-project comparison is not
the current checkpoint gate. The new immutable `chapter01-baseline.json`,
extracted from the delivered revision 2 ZIP, checks every Chapter 1 Lean file
and the chapter HTML byte for byte. Run it independently with:

```bash
python3 scripts/check_chapter01_preservation.py
```

The preservation check concerns the delivered Chapter 1 artifact. It does not
claim that all later English exposition is mechanically certified; the
mathematical prose and coverage inventory still require editorial review.
