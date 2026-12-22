#!/usr/bin/env python3
"""Direct OpenAI Responses API runner for Lean 4 / logic-unity research lanes.

Zero external dependencies (Python 3 stdlib only). Talks directly to
POST /v1/responses using OPENAI_API_KEY (never touches Codex CLI / OAuth).

Features:
- Locked-down, flexible tool layer: read_file, list_files, search_files,
  write_file, edit_file, check_lean (via staged Lean binary + scratch .olean
  cache, avoiding Lake lock contention), git_info (read-only), and optional
  run_python / lake_build.
- Strict path sandboxing: write access limited to the session directory,
  assigned Lean prefix (lean/LogicUnity/CrossRepo/<Prefix>*.lean), and any
  explicit --allow-write globs; secrets/credentials stripped from subprocesses.
- Stateful chaining via previous_response_id (prompt caching) OR stateless
  mode (--no-store).
- Background mode (--background) with polling so long high-reasoning turns do
  not hit HTTP read timeouts.
- Hard turn and USD budget caps with a graceful wrap-up turn to write REPORT.md.
"""
from __future__ import annotations

import argparse
import datetime as dt
import fnmatch
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any


SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent.parent  # projects/logic-unity
VAULT_ROOT = REPO_ROOT.parent.parent  # palace2
DEFAULT_LEAN_BIN = VAULT_ROOT / "projects" / "gemini-mcp" / "bin" / "lean"
DEFAULT_BASE_URL = "https://api.openai.com/v1/responses"

FORBIDDEN_PATH_PARTS = frozenset({
    ".git",
    ".claude",
    ".aws",
    "notes2",
    "gtd",
    "profile",
    "signing",
})

INTEGRITY_RE = re.compile(
    r"(?:\b(?:sorry|native_decide|unsafe|implemented_by)\b|^\s*(?:axiom|admit)\b)"
)


def utc_now() -> str:
    return dt.datetime.now(dt.timezone.utc).isoformat()


def clean_subprocess_env(extra: dict[str, str] | None = None) -> dict[str, str]:
    """Return a clean env for child processes with API keys stripped."""
    env = {
        k: v
        for k, v in os.environ.items()
        if not any(tok in k.upper() for tok in ("API_KEY", "TOKEN", "SECRET", "AUTH", "PASSWORD"))
    }
    if extra:
        env.update(extra)
    return env


def strip_lean_comments(text: str) -> str:
    """Remove Lean line comments (--) and nested block comments (/- ... -/)."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth == 0 and not in_str:
            if ch == '"':
                in_str = True
                out.append(ch)
                i += 1
            elif ch == "-" and nxt == "-":
                while i < n and text[i] != "\n":
                    i += 1
            elif ch == "/" and nxt == "-":
                depth = 1
                i += 2
            else:
                out.append(ch)
                i += 1
        elif in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
    return "".join(out)


def scan_lean_integrity(file_path: Path) -> list[str]:
    """Scan a Lean file (ignoring comments) for forbidden constructs."""
    raw = file_path.read_text(encoding="utf-8", errors="replace")
    cleaned = strip_lean_comments(raw)
    hits: list[str] = []
    for lineno, line in enumerate(cleaned.splitlines(), 1):
        if INTEGRITY_RE.search(line):
            hits.append(f"{file_path.name}:{lineno}: {line.strip()}")
    return hits


class WorkspaceTools:
    """Sandboxed tool execution layer for a single Responses API lane."""

    def __init__(
        self,
        *,
        repo_root: Path,
        session_dir: Path,
        read_roots: list[Path],
        lean_prefixes: list[str],
        allow_write_globs: list[str],
        lean_bin: Path,
        allow_python: bool = False,
        allow_lake_build: bool = False,
        lean_jobs: int = 2,
        seed_olean_dirs: list[Path] | None = None,
    ) -> None:
        self.repo_root = repo_root.resolve()
        self.session_dir = session_dir.resolve()
        self.read_roots = [p.resolve() for p in read_roots]
        if self.session_dir not in self.read_roots:
            self.read_roots.append(self.session_dir)
        self.lean_prefixes = [p for p in lean_prefixes if p]
        self.allow_write_globs = allow_write_globs
        self.lean_bin = lean_bin.resolve() if lean_bin.exists() else lean_bin
        self.allow_python = allow_python
        self.allow_lake_build = allow_lake_build
        self.lean_jobs = max(1, int(lean_jobs))
        self.seed_olean_dirs = [p.resolve() for p in (seed_olean_dirs or [])]
        self.olean_dir = self.session_dir / "olean_cache"
        self._olean_seeded = False
        self.scratch_dir = self.session_dir / "scratch"
        self.modified_files: set[str] = set()
        self.lean_checks: list[dict[str, Any]] = []

    def _resolve_path(self, raw_path: str) -> Path:
        p = Path(raw_path)
        if not p.is_absolute():
            p = self.repo_root / p
        return p.resolve()

    def _has_forbidden_part(self, resolved: Path) -> bool:
        for part in resolved.parts:
            if part in FORBIDDEN_PATH_PARTS:
                return True
        return False

    def _assert_readable(self, raw_path: str) -> Path:
        resolved = self._resolve_path(raw_path)
        if self._has_forbidden_part(resolved):
            raise PermissionError(f"Access denied (forbidden path component): {raw_path}")
        for root in self.read_roots:
            if resolved == root or resolved.is_relative_to(root):
                return resolved
        raise PermissionError(
            f"Path outside allowed read roots: {raw_path} (resolved: {resolved})"
        )

    def _assert_writable(self, raw_path: str) -> Path:
        resolved = self._resolve_path(raw_path)
        if self._has_forbidden_part(resolved):
            raise PermissionError(f"Write denied (forbidden path component): {raw_path}")
        # 1. Always writable inside session_dir
        if resolved.is_relative_to(self.session_dir):
            return resolved
        # 2. Assigned Lean prefixes under lean/LogicUnity/CrossRepo/
        cross_repo = (self.repo_root / "lean" / "LogicUnity" / "CrossRepo").resolve()
        if resolved.parent == cross_repo and resolved.suffix == ".lean":
            stem = resolved.stem
            for pref in self.lean_prefixes:
                if stem.startswith(pref):
                    return resolved
        # 3. Explicit --allow-write globs (relative to repo_root or vault_root)
        for pattern in self.allow_write_globs:
            for base in (self.repo_root, VAULT_ROOT):
                if resolved.is_relative_to(base):
                    rel = resolved.relative_to(base).as_posix()
                    if fnmatch.fnmatch(rel, pattern):
                        return resolved
        raise PermissionError(
            f"Write denied outside allowed scope: {raw_path}. "
            f"Allowed: session dir ({self.session_dir.name}/), "
            f"lean/LogicUnity/CrossRepo/<{','.join(self.lean_prefixes) or 'NONE'}>*.lean"
            + (f", globs={self.allow_write_globs}" if self.allow_write_globs else "")
        )

    def tool_schemas(self) -> list[dict[str, Any]]:
        tools: list[dict[str, Any]] = [
            {
                "type": "function",
                "name": "read_file",
                "description": (
                    "Read a slice of a text file inside the allowed research directories "
                    "(logic-unity, logic-lineages, gemini inbox). Paths may be repo-relative "
                    "or absolute."
                ),
                "parameters": {
                    "type": "object",
                    "properties": {
                        "path": {"type": "string", "description": "File path"},
                        "start_line": {
                            "type": "integer",
                            "description": "1-based start line (default 1)",
                        },
                        "end_line": {
                            "type": "integer",
                            "description": "1-based inclusive end line (default start_line + 249, max 500 lines)",
                        },
                    },
                    "required": ["path"],
                },
            },
            {
                "type": "function",
                "name": "list_files",
                "description": "List files under an allowed directory, optionally filtered by glob.",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "path": {"type": "string", "description": "Directory path (default '.')"},
                        "glob": {"type": "string", "description": "Optional filename/relative glob, e.g. '*Rn*.lean'"},
                        "max_results": {"type": "integer", "description": "Max entries (default 150, max 400)"},
                    },
                },
            },
            {
                "type": "function",
                "name": "search_files",
                "description": "Regex grep across files inside an allowed directory.",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "pattern": {"type": "string", "description": "Regex pattern to search for"},
                        "path": {"type": "string", "description": "Directory or file path (default '.')"},
                        "glob": {"type": "string", "description": "Optional file glob filter, e.g. '*.lean'"},
                        "max_matches": {"type": "integer", "description": "Max matching lines (default 80, max 200)"},
                    },
                    "required": ["pattern"],
                },
            },
            {
                "type": "function",
                "name": "write_file",
                "description": (
                    "Create or overwrite a file strictly within your allowed write scope "
                    "(session dir, assigned CrossRepo Lean prefix, or explicit --allow-write globs)."
                ),
                "parameters": {
                    "type": "object",
                    "properties": {
                        "path": {"type": "string", "description": "Target file path"},
                        "content": {"type": "string", "description": "Full file contents"},
                    },
                    "required": ["path", "content"],
                },
            },
            {
                "type": "function",
                "name": "edit_file",
                "description": (
                    "Replace an exact target string in a writable file. Fails if old_text is not found "
                    "or matches multiple times (unless replace_all is true)."
                ),
                "parameters": {
                    "type": "object",
                    "properties": {
                        "path": {"type": "string", "description": "Target file path"},
                        "old_text": {"type": "string", "description": "Exact text to replace"},
                        "new_text": {"type": "string", "description": "Replacement text"},
                        "replace_all": {"type": "boolean", "description": "Replace all occurrences (default false)"},
                    },
                    "required": ["path", "old_text", "new_text"],
                },
            },
            {
                "type": "function",
                "name": "check_lean",
                "description": (
                    "Compile one or more Lean 4 files directly using the staged Lean binary "
                    "(fast, avoids Lake build-lock contention), plus scan for sorry/admit/native_decide/axiom "
                    "and collect #print axioms lines. Set build_olean=true when compiling helper modules "
                    "imported by later files in the same session."
                ),
                "parameters": {
                    "type": "object",
                    "properties": {
                        "files": {
                            "type": "array",
                            "items": {"type": "string"},
                            "description": "Ordered list of Lean file paths to compile",
                        },
                        "build_olean": {
                            "type": "boolean",
                            "description": "Write .olean outputs into the session's scratch LEAN_PATH cache (default true for multiple files)",
                        },
                        "timeout_sec": {
                            "type": "integer",
                            "description": "Per-file timeout in seconds (default 240, max 600)",
                        },
                    },
                    "required": ["files"],
                },
            },
            {
                "type": "function",
                "name": "git_info",
                "description": "Run strictly read-only git inspection commands (log, status, show, diff, branch) in logic-unity.",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "subcommand": {
                            "type": "string",
                            "enum": ["log", "status", "show", "diff", "branch"],
                        },
                        "args": {
                            "type": "array",
                            "items": {"type": "string"},
                            "description": "Optional arguments, e.g. ['--oneline', '-20']",
                        },
                    },
                    "required": ["subcommand"],
                },
            },
        ]
        if self.allow_lake_build:
            tools.append(
                {
                    "type": "function",
                    "name": "lake_build",
                    "description": (
                        "Run `lake build <Module>` for a specific module name (never bare `lake build`). "
                        "Use only after `check_lean` succeeds."
                    ),
                    "parameters": {
                        "type": "object",
                        "properties": {
                            "module": {
                                "type": "string",
                                "description": "Full module name, e.g. LogicUnity.CrossRepo.MyModule",
                            },
                            "timeout_sec": {"type": "integer", "description": "Timeout in seconds (default 300, max 900)"},
                        },
                        "required": ["module"],
                    },
                }
            )
        if self.allow_python:
            tools.append(
                {
                    "type": "function",
                    "name": "run_python",
                    "description": (
                        "Run a short, bounded Python 3 sanity-check script in the session's scratch "
                        "directory (max 60s, clean env without API keys). Not for open-ended enumeration."
                    ),
                    "parameters": {
                        "type": "object",
                        "properties": {
                            "code": {"type": "string", "description": "Python 3 source code"},
                            "timeout_sec": {"type": "integer", "description": "Timeout in seconds (default 20, max 60)"},
                        },
                        "required": ["code"],
                    },
                }
            )
        return tools

    def dispatch(self, name: str, args: dict[str, Any]) -> str:
        try:
            if name == "read_file":
                return self.read_file(**args)
            if name == "list_files":
                return self.list_files(**args)
            if name == "search_files":
                return self.search_files(**args)
            if name == "write_file":
                return self.write_file(**args)
            if name == "edit_file":
                return self.edit_file(**args)
            if name == "check_lean":
                return self.check_lean(**args)
            if name == "git_info":
                return self.git_info(**args)
            if name == "lake_build" and self.allow_lake_build:
                return self.lake_build(**args)
            if name == "run_python" and self.allow_python:
                return self.run_python(**args)
            return json.dumps({"error": f"Unknown or disabled tool: {name}"})
        except Exception as exc:  # noqa: BLE001
            return json.dumps({"error": f"{type(exc).__name__}: {exc}"})

    def read_file(self, path: str, start_line: int = 1, end_line: int | None = None) -> str:
        resolved = self._assert_readable(path)
        if not resolved.is_file():
            return json.dumps({"error": f"Not a file: {path}"})
        start = max(1, int(start_line))
        if end_line is None:
            end = start + 249
        else:
            end = min(start + 499, max(start, int(end_line)))
        lines = resolved.read_text(encoding="utf-8", errors="replace").splitlines()
        total = len(lines)
        slice_lines = lines[start - 1 : end]
        numbered = "\n".join(f"{i}: {line}" for i, line in enumerate(slice_lines, start))
        if len(numbered) > 36_000:
            numbered = numbered[:36_000] + "\n... [truncated at 36KB]"
        return f"# {resolved} (lines {start}-{min(end, total)} of {total})\n{numbered}"

    def list_files(self, path: str = ".", glob: str | None = None, max_results: int = 150) -> str:
        resolved = self._assert_readable(path)
        if not resolved.is_dir():
            return json.dumps({"error": f"Not a directory: {path}"})
        limit = max(1, min(400, int(max_results)))
        results: list[str] = []
        for dirpath, dirnames, filenames in os.walk(resolved):
            dirnames[:] = sorted(
                d for d in dirnames if d not in FORBIDDEN_PATH_PARTS and d != ".lake" and d != "__pycache__"
            )
            for fname in sorted(filenames):
                full = Path(dirpath) / fname
                rel = full.relative_to(resolved).as_posix()
                if glob and not (fnmatch.fnmatch(fname, glob) or fnmatch.fnmatch(rel, glob)):
                    continue
                results.append(rel)
                if len(results) >= limit:
                    results.append(f"... [truncated at {limit} entries]")
                    return "\n".join(results)
        return "\n".join(results) if results else "(no matching files)"

    def search_files(
        self, pattern: str, path: str = ".", glob: str | None = None, max_matches: int = 80
    ) -> str:
        resolved = self._assert_readable(path)
        limit = max(1, min(200, int(max_matches)))
        rg = shutil.which("rg")
        if rg:
            cmd = [
                rg,
                "-n",
                "--no-heading",
                "--max-count",
                str(limit),
                "--glob",
                "!.git/*",
                "--glob",
                "!.lake/*",
                "--glob",
                "!notes2/*",
            ]
            if glob:
                cmd.extend(["--glob", glob])
            cmd.extend([pattern, str(resolved)])
            proc = subprocess.run(
                cmd,
                capture_output=True,
                text=True,
                timeout=30,
                env=clean_subprocess_env(),
            )
            lines = proc.stdout.splitlines()
            if not lines:
                return "(no matches)"
            out = "\n".join(lines[:limit])
            if len(lines) > limit:
                out += f"\n... [truncated at {limit} matches]"
            return out[:30_000]
        # Pure-Python fallback
        rx = re.compile(pattern)
        matches: list[str] = []
        targets = [resolved] if resolved.is_file() else []
        if resolved.is_dir():
            for dp, dns, fns in os.walk(resolved):
                dns[:] = sorted(d for d in dns if d not in FORBIDDEN_PATH_PARTS and d != ".lake")
                for fn in sorted(fns):
                    fp = Path(dp) / fn
                    if glob and not fnmatch.fnmatch(fn, glob):
                        continue
                    targets.append(fp)
        for fp in targets:
            try:
                for idx, line in enumerate(fp.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
                    if rx.search(line):
                        matches.append(f"{fp}:{idx}:{line[:240]}")
                        if len(matches) >= limit:
                            matches.append(f"... [truncated at {limit} matches]")
                            return "\n".join(matches)
            except OSError:
                continue
        return "\n".join(matches) if matches else "(no matches)"

    def write_file(self, path: str, content: str) -> str:
        resolved = self._assert_writable(path)
        resolved.parent.mkdir(parents=True, exist_ok=True)
        resolved.write_text(content, encoding="utf-8")
        self.modified_files.add(str(resolved))
        return json.dumps({"ok": True, "path": str(resolved), "bytes": len(content.encode("utf-8"))})

    def edit_file(
        self, path: str, old_text: str, new_text: str, replace_all: bool = False
    ) -> str:
        resolved = self._assert_writable(path)
        if not resolved.is_file():
            return json.dumps({"error": f"File does not exist: {path}"})
        text = resolved.read_text(encoding="utf-8")
        count = text.count(old_text)
        if count == 0:
            return json.dumps({"error": "old_text not found in file"})
        if count > 1 and not replace_all:
            return json.dumps(
                {"error": f"old_text matched {count} times; provide more context or set replace_all=true"}
            )
        updated = text.replace(old_text, new_text) if replace_all else text.replace(old_text, new_text, 1)
        resolved.write_text(updated, encoding="utf-8")
        self.modified_files.add(str(resolved))
        return json.dumps({"ok": True, "path": str(resolved), "replacements": count if replace_all else 1})

    def _lean_root_for(self, lean_file: Path) -> Path:
        """Choose the Lean root directory containing lean_file."""
        lean_root = (self.repo_root / "lean").resolve()
        if lean_file.is_relative_to(lean_root):
            return lean_root
        if lean_file.is_relative_to(self.session_dir):
            return self.session_dir
        return lean_file.parent

    def _seed_olean_overlay(self) -> None:
        """Populate olean_cache/LogicUnity with symlinks to host + prior-round .olean files.

        Lean 4 binds a root package name (LogicUnity) to the first LEAN_PATH entry
        containing a directory of that name. Mirroring host .oleans as symlinks into
        olean_cache prevents a session's newly built CrossRepo .oleans from masking
        existing LogicUnity modules, while never modifying .lake/build.
        """
        if self._olean_seeded:
            return
        self._olean_seeded = True
        self.olean_dir.mkdir(parents=True, exist_ok=True)
        sources = [self.repo_root / "lean" / ".lake" / "build" / "lib" / "lean", *self.seed_olean_dirs]
        for src_root in sources:
            lu_src = src_root / "LogicUnity"
            if not lu_src.is_dir():
                continue
            for dp, _, fns in os.walk(lu_src):
                dp_path = Path(dp)
                rel_dir = dp_path.relative_to(src_root)
                dst_dir = self.olean_dir / rel_dir
                dst_dir.mkdir(parents=True, exist_ok=True)
                for fn in fns:
                    if not (fn.endswith(".olean") or fn.endswith(".ilean")):
                        continue
                    src_file = (dp_path / fn).resolve()
                    dst_file = dst_dir / fn
                    if dst_file.is_symlink() or dst_file.exists():
                        if src_root in self.seed_olean_dirs and dst_file.is_symlink():
                            dst_file.unlink()
                        else:
                            continue
                    os.symlink(src_file, dst_file)

    def _olean_out_path(self, lean_file: Path, lean_root: Path) -> Path:
        """Map <lean_root>/A/B.lean -> olean_cache/A/B.olean."""
        rel = lean_file.relative_to(lean_root).with_suffix(".olean")
        out = self.olean_dir / rel
        out.parent.mkdir(parents=True, exist_ok=True)
        if out.is_symlink():
            out.unlink()
        return out

    def check_lean(
        self,
        files: list[str],
        build_olean: bool | None = None,
        timeout_sec: int = 240,
    ) -> str:
        if not files:
            return json.dumps({"error": "files list is empty"})
        if not self.lean_bin.exists():
            return json.dumps({"error": f"Lean binary not found: {self.lean_bin}"})
        timeout = max(10, min(600, int(timeout_sec)))
        emit_olean = bool(build_olean) if build_olean is not None else (len(files) > 1)
        self._seed_olean_overlay()

        reports: list[dict[str, Any]] = []
        all_ok = True
        for raw in files:
            resolved = self._assert_readable(raw)
            if not resolved.is_file():
                all_ok = False
                reports.append({"file": raw, "ok": False, "error": "file not found"})
                continue
            integrity_hits = scan_lean_integrity(resolved)
            lean_root = self._lean_root_for(resolved)
            cmd = [str(self.lean_bin), f"-j{self.lean_jobs}"]
            olean_path: Path | None = None
            if emit_olean:
                olean_path = self._olean_out_path(resolved, lean_root)
                cmd.extend(["-R", str(lean_root), "-o", str(olean_path)])
            cmd.append(str(resolved))
            env = clean_subprocess_env({"LEAN_PATH": str(self.olean_dir)})
            t0 = time.monotonic()
            try:
                proc = subprocess.run(
                    cmd,
                    cwd=str(lean_root),
                    capture_output=True,
                    text=True,
                    timeout=timeout,
                    env=env,
                )
                elapsed = round(time.monotonic() - t0, 2)
                combined = (proc.stdout + ("\n" + proc.stderr if proc.stderr else "")).strip()
                axiom_lines = [
                    ln for ln in combined.splitlines() if "depends on axioms:" in ln or "does not depend on any axioms" in ln
                ]
                ok = proc.returncode == 0 and not integrity_hits
                if not ok:
                    all_ok = False
                entry: dict[str, Any] = {
                    "file": str(resolved),
                    "ok": ok,
                    "exit_code": proc.returncode,
                    "elapsed_sec": elapsed,
                    "integrity_hits": integrity_hits,
                    "axioms": axiom_lines,
                    "output": combined[-12_000:],
                }
                if olean_path is not None and proc.returncode == 0:
                    entry["olean"] = str(olean_path)
            except subprocess.TimeoutExpired:
                all_ok = False
                entry = {
                    "file": str(resolved),
                    "ok": False,
                    "exit_code": -1,
                    "elapsed_sec": timeout,
                    "integrity_hits": integrity_hits,
                    "error": f"Timed out after {timeout}s",
                }
            reports.append(entry)
            self.lean_checks.append(entry)
            if not entry.get("ok"):
                break
        return json.dumps({"all_ok": all_ok, "results": reports}, indent=2)

    def lake_build(self, module: str, timeout_sec: int = 300) -> str:
        if not re.fullmatch(r"[A-Za-z0-9_.]+", module):
            return json.dumps({"error": f"Invalid module name: {module}"})
        if self.lean_prefixes:
            leaf = module.rsplit(".", 1)[-1]
            if not any(leaf.startswith(p) for p in self.lean_prefixes):
                return json.dumps({"error": f"Module {module} does not match assigned prefixes {self.lean_prefixes}"})
        timeout = max(30, min(900, int(timeout_sec)))
        lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")
        if not Path(lake).exists():
            return json.dumps({"error": f"lake not found ({lake})"})
        t0 = time.monotonic()
        try:
            proc = subprocess.run(
                [lake, "build", module],
                cwd=str(self.repo_root / "lean"),
                capture_output=True,
                text=True,
                timeout=timeout,
                env=clean_subprocess_env(),
            )
            combined = (proc.stdout + ("\n" + proc.stderr if proc.stderr else "")).strip()
            return json.dumps(
                {
                    "ok": proc.returncode == 0,
                    "exit_code": proc.returncode,
                    "elapsed_sec": round(time.monotonic() - t0, 2),
                    "output": combined[-12_000:],
                },
                indent=2,
            )
        except subprocess.TimeoutExpired:
            return json.dumps({"ok": False, "error": f"lake build timed out after {timeout}s"})

    def run_python(self, code: str, timeout_sec: int = 20) -> str:
        timeout = max(1, min(60, int(timeout_sec)))
        self.scratch_dir.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".py", dir=str(self.scratch_dir), delete=False, encoding="utf-8"
        ) as tf:
            tf.write(code)
            script_path = Path(tf.name)
        t0 = time.monotonic()
        try:
            proc = subprocess.run(
                [sys.executable, str(script_path)],
                cwd=str(self.scratch_dir),
                capture_output=True,
                text=True,
                timeout=timeout,
                env=clean_subprocess_env(),
            )
            combined = (proc.stdout + ("\n" + proc.stderr if proc.stderr else "")).strip()
            return json.dumps(
                {
                    "ok": proc.returncode == 0,
                    "exit_code": proc.returncode,
                    "elapsed_sec": round(time.monotonic() - t0, 2),
                    "output": combined[-12_000:],
                },
                indent=2,
            )
        except subprocess.TimeoutExpired:
            return json.dumps({"ok": False, "error": f"Python timed out after {timeout}s"})

    def git_info(self, subcommand: str, args: list[str] | None = None) -> str:
        allowed = {"log", "status", "show", "diff", "branch"}
        if subcommand not in allowed:
            return json.dumps({"error": f"Disallowed git subcommand: {subcommand}"})
        safe_args = [str(a) for a in (args or [])]
        for a in safe_args:
            if a.startswith("--output=") or a in ("-D", "-d", "-m", "-M", "--delete", "--force"):
                return json.dumps({"error": f"Disallowed git flag: {a}"})
        proc = subprocess.run(
            ["git", "-C", str(self.repo_root), subcommand, *safe_args],
            capture_output=True,
            text=True,
            timeout=20,
            env=clean_subprocess_env(),
        )
        combined = (proc.stdout + ("\n" + proc.stderr if proc.stderr else "")).strip()
        return combined[:24_000] if combined else "(empty)"


class ResponsesClient:
    """Minimal stdlib client for OpenAI POST /v1/responses (+ background polling)."""

    def __init__(
        self,
        *,
        api_key: str,
        base_url: str = DEFAULT_BASE_URL,
        http_timeout: int = 300,
        poll_interval: float = 4.0,
        max_retries: int = 5,
    ) -> None:
        self.api_key = api_key
        self.base_url = base_url.rstrip("/")
        self.http_timeout = http_timeout
        self.poll_interval = poll_interval
        self.max_retries = max_retries

    def _request(self, method: str, url: str, payload: dict[str, Any] | None = None) -> dict[str, Any]:
        body = json.dumps(payload).encode("utf-8") if payload is not None else None
        headers = {
            "Authorization": f"Bearer {self.api_key}",
            "Content-Type": "application/json",
        }
        backoff = 2.0
        for attempt in range(1, self.max_retries + 1):
            req = urllib.request.Request(url, data=body, headers=headers, method=method)
            try:
                with urllib.request.urlopen(req, timeout=self.http_timeout) as resp:
                    return json.loads(resp.read().decode("utf-8"))
            except urllib.error.HTTPError as exc:
                err_body = exc.read().decode("utf-8", errors="replace")
                if exc.code in (429, 500, 502, 503, 504) and attempt < self.max_retries:
                    time.sleep(backoff)
                    backoff = min(backoff * 2.0, 30.0)
                    continue
                raise RuntimeError(f"HTTP {exc.code} from {url}: {err_body[:1000]}") from exc
            except (urllib.error.URLError, TimeoutError) as exc:
                if attempt < self.max_retries:
                    time.sleep(backoff)
                    backoff = min(backoff * 2.0, 30.0)
                    continue
                raise RuntimeError(f"Network error contacting {url}: {exc}") from exc
        raise RuntimeError("Unreachable retry loop exit")

    def create(self, payload: dict[str, Any], *, background: bool = False, max_poll_sec: float = 360.0) -> dict[str, Any]:
        req_payload = dict(payload)
        if background:
            req_payload["background"] = True
        resp = self._request("POST", self.base_url, req_payload)
        if not background:
            return resp
        resp_id = resp.get("id")
        deadline = time.monotonic() + max_poll_sec
        while resp.get("status") in ("queued", "in_progress"):
            if time.monotonic() > deadline:
                return {"id": resp_id, "status": "failed", "error": f"Background poll exceeded {int(max_poll_sec)}s"}
            time.sleep(self.poll_interval)
            resp = self._request("GET", f"{self.base_url}/{resp_id}")
        return resp


def extract_text_and_calls(resp: dict[str, Any]) -> tuple[str, list[dict[str, Any]]]:
    """Extract assistant text and function_call items from a Responses API object."""
    texts: list[str] = []
    calls: list[dict[str, Any]] = []
    for item in resp.get("output", []):
        itype = item.get("type")
        if itype == "message":
            for part in item.get("content", []):
                if part.get("type") in ("output_text", "text") and isinstance(part.get("text"), str):
                    texts.append(part["text"])
        elif itype == "function_call":
            calls.append(item)
    return "\n".join(texts).strip(), calls


def update_usage_and_cost(
    totals: dict[str, float],
    usage: dict[str, Any] | None,
    *,
    price_in: float,
    price_cached: float,
    price_out: float,
) -> None:
    if not usage:
        return
    in_tok = int(usage.get("input_tokens", 0))
    out_tok = int(usage.get("output_tokens", 0))
    cached_tok = int((usage.get("input_tokens_details") or {}).get("cached_tokens", 0))
    reason_tok = int((usage.get("output_tokens_details") or {}).get("reasoning_tokens", 0))
    uncached_in = max(0, in_tok - cached_tok)
    totals["input_tokens"] += in_tok
    totals["cached_tokens"] += cached_tok
    totals["output_tokens"] += out_tok
    totals["reasoning_tokens"] += reason_tok
    totals["cost_usd"] += (
        (uncached_in * price_in + cached_tok * price_cached + out_tok * price_out) / 1_000_000.0
    )


def run_agent_loop(
    *,
    client: ResponsesClient,
    tools: WorkspaceTools,
    session_dir: Path,
    model: str,
    instructions: str,
    initial_prompt: str,
    reasoning_effort: str | None,
    max_output_tokens: int | None,
    max_turns: int,
    max_cost_usd: float,
    price_in: float,
    price_cached: float,
    price_out: float,
    background: bool,
    store: bool,
) -> dict[str, Any]:
    stream_path = session_dir / "stream.jsonl"
    started_utc = utc_now()
    (session_dir / "started.txt").write_text(started_utc + "\n", encoding="utf-8")

    def log_event(ev: dict[str, Any]) -> None:
        with stream_path.open("a", encoding="utf-8") as f:
            f.write(json.dumps({"ts": utc_now(), **ev}) + "\n")

    totals: dict[str, float] = {
        "input_tokens": 0,
        "cached_tokens": 0,
        "output_tokens": 0,
        "reasoning_tokens": 0,
        "cost_usd": 0.0,
    }
    tool_schemas = tools.tool_schemas()
    prev_id: str | None = None
    history: list[dict[str, Any]] = [{"role": "user", "content": initial_prompt}]
    next_input: Any = initial_prompt
    last_text = ""
    exit_reason = "completed"
    turns = 0
    wrapup_sent = False

    while turns < max_turns:
        turns += 1
        payload: dict[str, Any] = {
            "model": model,
            "instructions": instructions,
            "tools": tool_schemas,
            "store": store,
        }
        if reasoning_effort and reasoning_effort.lower() != "none":
            payload["reasoning"] = {"effort": reasoning_effort}
        if max_output_tokens:
            payload["max_output_tokens"] = max_output_tokens
        if store and prev_id:
            payload["previous_response_id"] = prev_id
            payload["input"] = next_input
        else:
            payload["input"] = history

        log_event({"type": "request", "turn": turns, "model": model, "previous_response_id": prev_id})
        resp = client.create(payload, background=background)
        status = resp.get("status", "completed")
        prev_id = resp.get("id")
        update_usage_and_cost(
            totals,
            resp.get("usage"),
            price_in=price_in,
            price_cached=price_cached,
            price_out=price_out,
        )
        text, calls = extract_text_and_calls(resp)
        if text:
            last_text = text
        log_event(
            {
                "type": "response",
                "turn": turns,
                "response_id": prev_id,
                "status": status,
                "usage": resp.get("usage"),
                "cost_usd_so_far": round(totals["cost_usd"], 4),
                "num_calls": len(calls),
                "text_preview": text[:400],
            }
        )
        if not store:
            history.extend(resp.get("output", []))

        if status in ("failed", "cancelled"):
            exit_reason = f"api_{status}: {resp.get('error')}"
            break

        if not calls:
            exit_reason = "completed" if status == "completed" else f"stopped_{status}"
            break

        outputs: list[dict[str, Any]] = []
        for call in calls:
            cname = call.get("name", "")
            call_id = call.get("call_id", "")
            raw_args = call.get("arguments", "{}")
            try:
                parsed_args = json.loads(raw_args) if isinstance(raw_args, str) else dict(raw_args)
            except json.JSONDecodeError as exc:
                parsed_args = {}
                result_str = json.dumps({"error": f"Invalid JSON arguments: {exc}"})
            else:
                result_str = tools.dispatch(cname, parsed_args)
            log_event(
                {
                    "type": "tool",
                    "turn": turns,
                    "name": cname,
                    "call_id": call_id,
                    "args_preview": str(raw_args)[:400],
                    "result_preview": result_str[:600],
                }
            )
            outputs.append({"type": "function_call_output", "call_id": call_id, "output": result_str})

        # Check budget/turn limit before next turn; allow one graceful wrap-up turn.
        over_budget = max_cost_usd > 0 and totals["cost_usd"] >= max_cost_usd
        near_turn_cap = turns >= max_turns - 1
        if (over_budget or near_turn_cap) and not wrapup_sent:
            wrapup_sent = True
            reason = "cost budget reached" if over_budget else "turn limit reached"
            outputs.append(
                {
                    "type": "message",
                    "role": "user",
                    "content": (
                        f"[SYSTEM WRAP-UP: {reason}. Do not start new proofs. "
                        f"Immediately write/update REPORT.md in your session directory summarizing "
                        f"what compiled, exact theorem statements, #print axioms, and the next step, "
                        f"then return your concise summary.]"
                    ),
                }
            )
        elif over_budget:
            exit_reason = "cost_cap_exceeded"
            break

        next_input = outputs
        if not store:
            history.extend(outputs)
    else:
        exit_reason = "max_turns_reached"

    (session_dir / "answer.md").write_text(last_text + "\n", encoding="utf-8")
    receipt = {
        "started_utc": started_utc,
        "ended_utc": utc_now(),
        "model": model,
        "reasoning_effort": reasoning_effort,
        "background": background,
        "store": store,
        "turns": turns,
        "exit_reason": exit_reason,
        "last_response_id": prev_id,
        "usage": {
            "input_tokens": int(totals["input_tokens"]),
            "cached_tokens": int(totals["cached_tokens"]),
            "output_tokens": int(totals["output_tokens"]),
            "reasoning_tokens": int(totals["reasoning_tokens"]),
            "estimated_cost_usd": round(totals["cost_usd"], 4),
        },
        "modified_files": sorted(tools.modified_files),
        "lean_checks": len(tools.lean_checks),
        "last_lean_ok": tools.lean_checks[-1]["ok"] if tools.lean_checks else None,
    }
    (session_dir / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    return receipt


def resolve_api_key(api_key_file: str | None) -> str:
    if api_key_file:
        key = Path(api_key_file).read_text(encoding="utf-8").strip()
        if key:
            return key
    key = os.environ.get("OPENAI_API_KEY", "").strip()
    if key:
        return key
    raise SystemExit("Missing OPENAI_API_KEY (set env var or pass --api-key-file).")


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("session", help="Session name under lanes/openai/<session>/ (must contain PROMPT.md)")
    ap.add_argument("--model", default="gpt-5.4", help="OpenAI Responses API model ID (default: gpt-5.4)")
    ap.add_argument(
        "--reasoning-effort",
        default="high",
        help="Reasoning effort: low|medium|high|xhigh|none (default: high)",
    )
    ap.add_argument(
        "--lean-prefix",
        action="append",
        default=[],
        help="Allowed Lean module filename prefix under lean/LogicUnity/CrossRepo/ (repeatable)",
    )
    ap.add_argument(
        "--allow-write",
        action="append",
        default=[],
        help="Additional writable path glob relative to repo or vault root (repeatable)",
    )
    ap.add_argument(
        "--extra-read-dir",
        action="append",
        default=[],
        help="Additional read-only root directory (repeatable)",
    )
    ap.add_argument("--lean-bin", default=str(DEFAULT_LEAN_BIN), help=f"Lean binary (default: {DEFAULT_LEAN_BIN})")
    ap.add_argument("--lean-jobs", type=int, default=2, help="Lean -j threads (default: 2)")
    ap.add_argument(
        "--seed-olean-dir",
        action="append",
        default=[],
        help="Prior session olean_cache directory to overlay into this session's LEAN_PATH (repeatable)",
    )
    ap.add_argument("--allow-python", action="store_true", help="Enable bounded run_python scratch tool")
    ap.add_argument("--allow-lake-build", action="store_true", help="Enable single-module lake_build tool")
    ap.add_argument("--max-turns", type=int, default=60, help="Max API turns (default: 60)")
    ap.add_argument("--max-cost-usd", type=float, default=5.0, help="Estimated USD budget cap (default: 5.0; 0=off)")
    ap.add_argument("--price-in", type=float, default=2.50, help="USD per 1M uncached input tokens (default: 2.50)")
    ap.add_argument("--price-cached", type=float, default=0.25, help="USD per 1M cached input tokens (default: 0.25)")
    ap.add_argument("--price-out", type=float, default=15.00, help="USD per 1M output tokens (default: 15.00)")
    ap.add_argument("--max-output-tokens", type=int, default=None, help="Optional max_output_tokens per turn")
    ap.add_argument("--background", action=argparse.BooleanOptionalAction, default=True, help="Use Responses API background polling (default: true)")
    ap.add_argument("--store", action=argparse.BooleanOptionalAction, default=True, help="Store responses for previous_response_id chaining (default: true)")
    ap.add_argument("--base-url", default=DEFAULT_BASE_URL, help=f"Responses API URL (default: {DEFAULT_BASE_URL})")
    ap.add_argument("--api-key-file", default=None, help="Path to file containing OPENAI_API_KEY")
    ap.add_argument("--dry-run", action="store_true", help="Validate config, prompt, and tools without calling the API")
    return ap.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    session_dir = (SCRIPT_DIR / args.session).resolve()
    prompt_path = session_dir / "PROMPT.md"
    if not prompt_path.is_file():
        raise SystemExit(f"Missing prompt file: {prompt_path}")

    rules_text = (SCRIPT_DIR / "RULES.md").read_text(encoding="utf-8") if (SCRIPT_DIR / "RULES.md").is_file() else ""
    instructions = (
        rules_text
        + f"\n\nSession directory (writable): {session_dir}\n"
        + f"Assigned Lean CrossRepo prefixes (writable): {args.lean_prefix or ['(none — session dir only)']}\n"
        + (f"Extra writable globs: {args.allow_write}\n" if args.allow_write else "")
    )
    initial_prompt = prompt_path.read_text(encoding="utf-8")

    read_roots = [
        REPO_ROOT,
        VAULT_ROOT / "projects" / "inverse" / "logic-lineages",
        VAULT_ROOT / "_Inbox" / "gemini" / "logic-unity",
        *[Path(p) for p in args.extra_read_dir],
    ]
    tools = WorkspaceTools(
        repo_root=REPO_ROOT,
        session_dir=session_dir,
        read_roots=read_roots,
        lean_prefixes=args.lean_prefix,
        allow_write_globs=args.allow_write,
        lean_bin=Path(args.lean_bin),
        allow_python=args.allow_python,
        allow_lake_build=args.allow_lake_build,
        lean_jobs=args.lean_jobs,
        seed_olean_dirs=[Path(p) for p in args.seed_olean_dir],
    )

    if args.dry_run:
        summary = {
            "dry_run": True,
            "session_dir": str(session_dir),
            "model": args.model,
            "reasoning_effort": args.reasoning_effort,
            "background": args.background,
            "store": args.store,
            "lean_bin": str(tools.lean_bin),
            "lean_bin_exists": tools.lean_bin.exists(),
            "lean_prefixes": args.lean_prefix,
            "allow_write": args.allow_write,
            "tools": [t["name"] for t in tools.tool_schemas()],
            "prompt_chars": len(initial_prompt),
        }
        print(json.dumps(summary, indent=2))
        return 0

    api_key = resolve_api_key(args.api_key_file)
    client = ResponsesClient(api_key=api_key, base_url=args.base_url)
    receipt = run_agent_loop(
        client=client,
        tools=tools,
        session_dir=session_dir,
        model=args.model,
        instructions=instructions,
        initial_prompt=initial_prompt,
        reasoning_effort=args.reasoning_effort,
        max_output_tokens=args.max_output_tokens,
        max_turns=args.max_turns,
        max_cost_usd=args.max_cost_usd,
        price_in=args.price_in,
        price_cached=args.price_cached,
        price_out=args.price_out,
        background=args.background,
        store=args.store,
    )
    print(json.dumps(receipt, indent=2))
    return 0 if receipt["exit_reason"] == "completed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
