"""Behavior tests for the optional pinned overlay loader."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import prepare_lineages_overlay as overlay


class OverlayTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.repo = self.root / "lineages"
        self.repo.mkdir()
        self._git("init", "-q")
        self.dest = self.root / "unity"
        self.fixtures = {
            "lean/OriginalProblems/Example.lean": b"def sample := 10\n",
            "lean/Proofs/N27/Example.lean": b"def sampleProof := True\n",
        }
        entries = []
        for name, value in self.fixtures.items():
            path = self.repo / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(value)
            entries.append({
                "path": name,
                "bytes": len(value),
                "blob": hashlib.sha1(f"blob {len(value)}\0".encode() + value).hexdigest(),
                "sha256": hashlib.sha256(value).hexdigest(),
            })
        self._git("add", ".")
        self._git("-c", "user.name=Overlay Test", "-c", "user.email=test@example.test",
                  "commit", "-qm", "Pinned fixture")
        self.manifest = self.root / "test-manifest.json"
        self.commit = self._git("rev-parse", "HEAD").strip()
        self.manifest.write_text(json.dumps({"commit": self.commit, "files": entries}))

    def _git(self, *args: str) -> str:
        return subprocess.check_output(["git", "-C", str(self.repo), *args], text=True)

    def test_install_reads_pin_not_checkout_edits(self) -> None:
        example = self.repo / "lean/OriginalProblems/Example.lean"
        example.write_bytes(b"modified working tree")
        with patch.object(overlay, "MANIFEST", self.manifest):
            self.assertEqual(overlay.prepare(self.dest, self.repo), (self.commit, 2, 2))
            self.assertEqual(overlay.prepare(self.dest, None), (self.commit, 2, 0))
        for name, value in self.fixtures.items():
            self.assertEqual((self.dest / name.removeprefix("lean/")).read_bytes(), value)
        self.assertEqual(example.read_bytes(), b"modified working tree")

    def test_bad_existing_file_blocks_all_writes(self) -> None:
        bad = self.dest / "Proofs/N27/Example.lean"
        bad.parent.mkdir(parents=True)
        bad.write_bytes(b"wrong body")
        with patch.object(overlay, "MANIFEST", self.manifest):
            with self.assertRaisesRegex(ValueError, "Pinned source mismatch"):
                overlay.prepare(self.dest, self.repo)
        self.assertEqual(bad.read_bytes(), b"wrong body")
        self.assertFalse((self.dest / "OriginalProblems/Example.lean").exists())

    def test_symlink_is_not_followed(self) -> None:
        self.dest.mkdir()
        (self.dest / "OriginalProblems").symlink_to(self.repo / "lean/OriginalProblems")
        with patch.object(overlay, "MANIFEST", self.manifest):
            with self.assertRaisesRegex(ValueError, "symlink"):
                overlay.prepare(self.dest, self.repo)


if __name__ == "__main__":
    unittest.main()
