# Checkpoint publication

The repository is https://github.com/vkuncak/jech-formal/.

Every pull request targets `main`. Before publishing a checkpoint, fetch the
latest `main` and preserve any changes already merged there. Do not target an
earlier checkpoint branch as the pull request base.

Preserve at least one distinct commit for each numbered checkpoint. If a pull
request is updated with another checkpoint, retain the existing checkpoint
commits and add the new checkpoint as a separate commit. Do not squash several
checkpoints into one commit or force-push away their history.

A checkpoint is publishable only after its locked source snapshot passes the
clean cumulative Lean build, compiled and source audits, tooling tests, exact
reader source and mathematics coverage, and Chapter 1 preservation. Updated
readers receive the offline browser checks. Match the repository files against
the verified archive before pushing and verify the resulting remote commit.

The Lean source remains the primary artifact. Include the readable HTML,
rendering utility and instructions, progress ledger, and verification receipts.
Keep unfinished drafts outside the released snapshot, and keep the remaining
mathematical scope explicit.

Authentication is supplied transiently by the authorized session. Credentials
must not appear in repository files, remote URLs, commits, or publication logs.

This publication convention records the user's instruction of 3 December 2026.
