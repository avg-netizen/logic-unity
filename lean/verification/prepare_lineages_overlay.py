#!/usr/bin/env python3
"""Populate or verify the pinned, optional Lineages Lean import overlay.

This reads a specific Git revision, not a sibling checkout's working tree.
It does not commit, fetch, or overwrite mismatched files.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import subprocess

HERE = Path(__file__).resolve().parent
MANIFEST = HERE / "upstream" / "lineages-overlay.json"


def verify(data: bytes, entry: dict) -> None:
    prefix = f"blob {len(data)}\0".encode()
    if (
        len(data) != entry["bytes"]
        or hashlib.sha1(prefix + data).hexdigest() != entry["blob"]
        or hashlib.sha256(data).hexdigest() != entry["sha256"]
    ):
        raise ValueError(f"Pinned source mismatch: {entry['path']}")


def prepare(overlay: Path, checkout: Path | None) -> tuple[str, int, int]:
    manifest = json.loads(MANIFEST.read_text())
    commit = manifest["commit"]
    files = manifest["files"]
    subsequent: list[tuple[Path, bytes]] = []
    seen: set[PurePosixPath] = set()
    for entry in files:
        p = PurePosixPath(entry["path"])
        if (
            p in seen or len(p.parts) < 3 or p.parts[0] != "lean"
            or p.parts[1] not in {"OriginalProblems", "Proofs"}
            or ".." in p.parts or p.suffix != ".lean"
        ):
            raise ValueError(f"Invalid or duplicate import path: {p}")
        seen.add(p)
        target = overlay.joinpath(*p.parts[1:])
        if target.is_symlink() or any(
            parent.is_symlink() for parent in target.parents if parent.is_relative_to(overlay)
        ):
            raise ValueError(f"Refusing to follow a symlink for {target}")
        if target.is_file():
            verify(target.read_bytes(), entry)
            continue
        if target.exists():
            raise ValueError(f"Expected a regular source file: {target}")
        if checkout is None:
            raise ValueError(f"Missing {target}. Supply --checkout with the pinned revision.")
        try:
            data = subprocess.run(
                ["git", "-C", str(checkout), "show", f"{commit}:{p}"],
                check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            ).stdout
        except subprocess.CalledProcessError as exc:
            reason = exc.stderr.decode(errors="replace").strip()
            raise ValueError(f"Cannot read {p} at {commit} from {checkout}: {reason}") from exc
        verify(data, entry)
        subsequent.append((target, data))
    # No file is changed if any import is missing from the checkout or differs.
    for target, data in subsequent:
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as f:
            f.write(data)
    return str(commit), len(files), len(subsequent)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path, help="local Logic Lineages Git checkout")
    parser.add_argument("--overlay", type=Path, default=HERE / "upstream",
                        help="destination to verify/populate (default: verification/upstream)")
    args = parser.parse_args()
    try:
        commit, verified, copied = prepare(args.overlay.absolute(), args.checkout)
    except (ValueError, OSError) as exc:
        parser.exit(1, f"{exc}\n")
    print(f"{commit}: verified {verified} imports, copied {copied}")


if __name__ == "__main__":
    main()
