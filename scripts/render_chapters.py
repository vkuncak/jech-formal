#!/usr/bin/env python3
"""Render every implemented chapter, with explicit whole-book progress.

The normal command requires a passed compiled/source audit. It derives a
chapter-sized audit view from the overall report, retains its provenance, and
checks that the chapter manifests jointly cover every public mathematical
declaration. The views do not compile or prove anything independently.
"""
from __future__ import annotations

import argparse
import hashlib
import html
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import render_textbook as reader

ROOT = Path(__file__).resolve().parents[1]
STATUSES = {"completed", "in_progress", "pending"}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def project_path(root: Path, value: str) -> Path:
    result = (root / value).resolve()
    if not result.is_relative_to(root.resolve()):
        raise reader.RenderError(f"Project input escapes the project: {value}")
    return result


def load_progress(path: Path, root: Path = ROOT) -> dict:
    progress = json.loads(path.read_text(encoding="utf-8"))
    rows = progress.get("chapters")
    if not isinstance(rows, list) or not rows:
        raise reader.RenderError("Progress must contain a nonempty chapters list")
    seen: set[int] = set()
    for row in rows:
        if not isinstance(row, dict):
            raise reader.RenderError("Each progress chapter must be an object")
        number = row.get("chapter")
        if isinstance(number, bool) or not isinstance(number, int) or number < 1 or number in seen:
            raise reader.RenderError("Progress chapter numbers must be distinct positive integers")
        seen.add(number)
        if not isinstance(row.get("title"), str) or not row["title"].strip():
            raise reader.RenderError(f"Chapter {number} needs a title")
        if row.get("status") not in STATUSES:
            raise reader.RenderError(f"Chapter {number} has an unrecognized progress status")
        for key in ("completed_items", "pending_items"):
            values = row.get(key)
            if (not isinstance(values, list) or
                    any(not isinstance(value, str) or not value.strip() for value in values) or
                    len(set(values)) != len(values)):
                raise reader.RenderError(f"Chapter {number}: {key} must contain distinct nonempty item IDs")
        if set(row["completed_items"]) & set(row["pending_items"]):
            raise reader.RenderError(f"Chapter {number} has an item marked both completed and pending")
        if row["status"] == "completed" and row["pending_items"]:
            raise reader.RenderError(f"Chapter {number} is marked completed but has pending items")
        if row["status"] != "completed" and not row["pending_items"]:
            raise reader.RenderError(f"Unfinished chapter {number} needs explicit pending item IDs")
        if row["status"] == "pending":
            if row.get("manifest") or row["completed_items"]:
                raise reader.RenderError(f"Pending chapter {number} cannot claim implemented items or a reader")
        else:
            if not isinstance(row.get("manifest"), str):
                raise reader.RenderError(f"Implemented chapter {number} needs a manifest")
            if not project_path(root, row["manifest"]).is_file():
                raise reader.RenderError(f"Chapter {number} manifest is missing")
            if not isinstance(row.get("summary"), str) or not row["summary"].strip():
                raise reader.RenderError(f"Implemented chapter {number} needs a precise scope summary")
    targets = progress.get("target_chapters")
    if (not isinstance(targets, list) or any(isinstance(n, bool) or not isinstance(n, int) for n in targets)
            or len(set(targets)) != len(targets) or set(targets) != seen):
        raise reader.RenderError("target_chapters must agree exactly with the progress chapter numbers")
    return progress


def validate_compiled_report(audit: dict, root: Path = ROOT) -> dict[str, dict]:
    if (audit.get("status") != "passed" or audit.get("compiled_audit_status") != "passed"
            or audit.get("source_audit", {}).get("status") != "passed"):
        raise reader.RenderError("Rendering requires a passed compiled and source audit; run scripts/verify.sh")
    hashes = audit["source_audit"].get("source_sha256", {})
    if not hashes:
        raise reader.RenderError("Compiled audit has no source hashes")
    if audit["source_audit"].get("entry_module") is not None:
        raise reader.RenderError("The all-chapter renderer requires an overall source audit, not one chapter's import closure")
    source_files = {path.relative_to(root).as_posix() for path in (root / "Jech").rglob("*.lean")
                    if path.relative_to(root).as_posix() != "Jech/Foundations/AxiomAudit.lean"}
    if (root / "Jech.lean").is_file():
        source_files.add("Jech.lean")
    if source_files != hashes.keys():
        raise reader.RenderError("Source file inventory changed since compilation: " +
                                 ", ".join(sorted(source_files ^ hashes.keys())))
    for name, expected in hashes.items():
        path = project_path(root, name)
        if not path.is_file() or digest(path) != expected:
            raise reader.RenderError(f"Source changed since compilation: {name}; run scripts/verify.sh")
    entries = audit.get("declarations", [])
    names = [entry["name"] for entry in entries]
    if len(set(names)) != len(names) or len(names) != audit.get("declaration_count"):
        raise reader.RenderError("Compiled declaration inventory is inconsistent")
    return {entry["name"]: entry for entry in entries}


def audit_view(audit: dict, by_name: dict[str, dict], names: set[str], chapter: int,
               audit_path: Path, root: Path = ROOT) -> dict:
    missing = names - by_name.keys()
    if missing:
        raise reader.RenderError("Reader declarations absent from compiled audit: " + ", ".join(sorted(missing)))
    return {"status": "passed", "compiled_audit_status": "passed", "chapter": chapter,
            "scope": "Manifest-selected view of the passed overall audit; not an independent compilation",
            "parent_audit": str(audit_path.relative_to(root)),
            "parent_audit_sha256": digest(audit_path),
            "parent_declaration_count": audit["declaration_count"],
            "declaration_count": len(names), "declarations": [by_name[name] for name in sorted(names)]}


def write_index(progress: dict, reports: dict[int, dict], output: Path) -> None:
    esc = lambda value: html.escape(str(value), quote=True)
    cards = []
    for row in sorted(progress["chapters"], key=lambda entry: entry["chapter"]):
        number, status = row["chapter"], row["status"]
        label = status.replace("_", " ")
        title = f"{number}. {row['title']}"
        if number in reports:
            title_html = f'<a href="Chapter{number:02d}.html">{esc(title)}</a>'
            proof_count = reports[number]["public_declaration_count"]
            count = f'<p class="count">{proof_count} public declarations in this reader</p>'
        else:
            title_html, count = esc(title), ""
        completed = "".join(f"<li>{esc(item)}</li>" for item in row["completed_items"])
        pending = "".join(f"<li>{esc(item)}</li>" for item in row["pending_items"])
        inventory = []
        if completed:
            inventory.append(f'<details><summary>Completed items ({len(row["completed_items"])})</summary><ul>{completed}</ul></details>')
        if pending:
            inventory.append(f'<details><summary>Pending items ({len(row["pending_items"])})</summary><ul>{pending}</ul></details>')
        cards.append(f'<section><span class="status {esc(status)}">{esc(label)}</span><h2>{title_html}</h2>'
                     f'<p>{esc(row.get("summary", "Formalization has not started."))}</p>{count}{"".join(inventory)}</section>')
    result = '''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Jech set theory: chapter readers and progress</title><style>
:root{color-scheme:light}*{box-sizing:border-box}body{max-width:960px;margin:0 auto;padding:48px 24px 80px;background:#fcfbf8;color:#26332c;font:18px/1.7 Georgia,serif}h1{font-size:2.5rem;line-height:1.2}h2{font-size:1.4rem;line-height:1.4;font-weight:700}a{color:#275f4b;text-underline-offset:.2em}.intro{color:#526056;max-width:75ch}section{border-top:1px solid #d9dfd8;padding:25px 0}.status{font:700 .72rem/1.5 system-ui,sans-serif;text-transform:uppercase;letter-spacing:.08em;color:#66746a}.completed{color:#236247}.in_progress{color:#8d5b18}.count{font-size:.9rem;color:#677367}details{margin:.6rem 0;font-size:.95rem}summary{cursor:pointer;font-weight:700}ul{padding-left:1.4rem}li{overflow-wrap:anywhere}footer{border-top:1px solid #d9dfd8;margin-top:2rem;padding-top:1rem;font-size:.9rem}@media(max-width:600px){body{padding:25px 18px}h1{font-size:2rem}}@media print{body{max-width:none;background:#fff}details{display:block}details>ul{display:block}}
</style></head><body><h1>Set theory, chapter by chapter</h1>
<p class="intro">The Lean files are the primary textbook source. Open a chapter to read its mathematical narrative, reveal English proofs, or inspect the checked Lean development.</p>
<p class="intro"><strong>A compiled checkpoint can contain unfinished chapters.</strong> Compilation and the dependency audit cover the included formal declarations. The status and item lists below describe the remaining textbook scope; they are an editorial inventory, not a theorem of completeness.</p>
''' + "\n".join(cards) + '''
<footer>See <a href="../docs/CHECKPOINTS.md">checkpoint instructions</a> and <a href="../docs/TEXTBOOK_RENDERER.md">the renderer guide</a>. Chapter coverage comes from <a href="progress.json">progress.json</a>.</footer></body></html>
'''
    output.write_text(result, encoding="utf-8")


def render_all(progress_path: Path, audit_path: Path, output_dir: Path,
               root: Path = ROOT, check: bool = False) -> dict:
    progress = load_progress(progress_path, root)
    audit = json.loads(audit_path.read_text(encoding="utf-8"))
    by_name = validate_compiled_report(audit, root)
    implemented = [row for row in progress["chapters"] if row["status"] != "pending"]
    known_manifests = {project_path(root, row["manifest"]) for row in implemented}
    discovered = {path.resolve() for path in (root / "book").glob("chapter[0-9]*.json")}
    if known_manifests != discovered:
        raise reader.RenderError("Progress ledger and chapter manifests disagree: " +
                                 ", ".join(str(path.relative_to(root)) for path in sorted(known_manifests ^ discovered)))
    chapters = []
    covered: set[str] = set()
    for row in sorted(implemented, key=lambda item: item["chapter"]):
        manifest_path = project_path(root, row["manifest"])
        manifest, modules = reader.load_manifest(manifest_path, root)
        if str(manifest.get("chapter")) != str(row["chapter"]):
            raise reader.RenderError(f"Manifest chapter does not match progress: {row['manifest']}")
        if row["status"] == "in_progress" and not re.search(r"checkpoint|in.progress|partial", manifest.get("subtitle", ""), re.I):
            raise reader.RenderError(f"Incomplete chapter {row['chapter']} must identify its checkpoint status in the visible subtitle")
        for module in modules:
            if audit["source_audit"]["source_sha256"].get(module.path) != module.sha256:
                raise reader.RenderError(f"Reader source is not covered by the current source audit: {module.path}")
        names = {decl.qualified_name for module in modules for decl in module.declarations if not decl.is_private}
        covered |= names
        chapters.append((row, manifest_path, names, (manifest, modules)))
    if covered != by_name.keys():
        missing = set(by_name) - covered
        extra = covered - by_name.keys()
        raise reader.RenderError(f"Chapter manifests do not cover the compiled development; missing={sorted(missing)}, uncompiled={sorted(extra)}")
    output_dir.mkdir(parents=True, exist_ok=True)
    views = root / "verification" / "chapter-views"
    views.mkdir(parents=True, exist_ok=True)
    references = reader.ReferenceIndex([(f"Chapter{row['chapter']:02d}.html", modules)
                                        for row, _, _, (_, modules) in chapters])
    reports = {}
    for row, manifest_path, names, loaded in chapters:
        number = row["chapter"]
        view = audit_view(audit, by_name, names, number, audit_path, root)
        view_path = views / f"chapter{number:02d}.json"
        view_path.write_text(json.dumps(view, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        output = output_dir / f"Chapter{number:02d}.html"
        report = reader.build(manifest_path, output, check=check, strict=True, audit_path=view_path,
                              project_root=root, loaded=loaded, references=references)
        report["chapter_progress_status"] = row["status"]
        report["progress_ledger_sha256"] = digest(progress_path)
        output.with_suffix(".render-report.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        reports[number] = report
        print(f"Chapter {number}: {row['status']}; {report['public_declaration_count']} public declarations; exact source/math coverage")
    if not check:
        write_index(progress, reports, output_dir / "index.html")
        # The portable index retains its ledger even with a custom output folder.
        if (output_dir / "progress.json").resolve() != progress_path.resolve():
            (output_dir / "progress.json").write_bytes(progress_path.read_bytes())
    summary = {"status": "passed", "html_generated": not check,
               "progress_ledger": str(progress_path.relative_to(root)),
               "progress_ledger_sha256": digest(progress_path),
               "compiled_audit": str(audit_path.relative_to(root)), "compiled_audit_sha256": digest(audit_path),
               "compiled_declaration_count": len(by_name), "reader_declaration_union_count": len(covered),
               "all_compiled_declarations_in_readers": True,
               "chapters": [{"chapter": number, "status": reports[number]["chapter_progress_status"],
                             "public_declarations": reports[number]["public_declaration_count"],
                             "html_sha256": reports[number].get("html_sha256"),
                             "source_bytes": reports[number]["source_bytes"]} for number in sorted(reports)]}
    (output_dir / "chapters.render-report.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--progress", default="book/progress.json")
    parser.add_argument("--audit-report", default="verification/overall-audit-report.json")
    parser.add_argument("--output-dir", default="book")
    parser.add_argument("--check", action="store_true", help="Validate without replacing HTML")
    args = parser.parse_args(argv)
    try:
        report = render_all(project_path(ROOT, args.progress), project_path(ROOT, args.audit_report),
                            (ROOT / args.output_dir).resolve(), check=args.check)
    except (reader.RenderError, OSError, ValueError, KeyError, TypeError) as exc:
        print("Chapter rendering failed: " + str(exc), file=sys.stderr)
        return 1
    print(f"All {len(report['chapters'])} implemented chapters cover {report['compiled_declaration_count']} compiled declarations.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
