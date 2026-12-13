"""Positive and negative controls for compiled-module I1 axiom ownership."""
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

from check_i1_lanes import HERE, audit_source


class AxiomOwnership(unittest.TestCase):
    def elaborate(self, source: str) -> subprocess.CompletedProcess[str]:
        parent = HERE / ".lake" / "audit-controls"
        parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=parent) as directory:
            root = Path(directory)
            module = "LogicUnity.Lanes.AstraA7.AuditControl"
            lean = root.joinpath(*module.split(".")).with_suffix(".lean")
            lean.parent.mkdir(parents=True)
            lean.write_text(source)
            subprocess.run(["lean", "-o", str(lean.with_suffix(".olean")), str(lean)],
                           cwd=root, check=True, capture_output=True, text=True)
            audit = root / "Audit.lean"
            audit.write_text(audit_source([module]))
            import os
            env = dict(os.environ)
            env["LEAN_PATH"] = str(root)
            return subprocess.run(["lean", str(audit)], cwd=root, env=env,
                                  capture_output=True, text=True)

    def test_private_helper_and_proof_definition_are_owned(self):
        result = self.elaborate("""import Lean
namespace OutsideTheLaneNamespace
private theorem hidden : True := True.intro
def proofBearing : True := hidden
end OutsideTheLaneNamespace
""")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        match = re.search(r"I1_LANE_AUDIT 1 (\d+) (\d+) (\d+)", result.stdout)
        self.assertIsNotNone(match, result.stdout)
        self.assertGreaterEqual(int(match[1]), 2)
        self.assertGreaterEqual(int(match[2]), 1)
        self.assertGreaterEqual(int(match[3]), 1)
        self.assertIn("OutsideTheLaneNamespace.proofBearing", result.stdout)

    def test_private_nonstandard_axiom_is_rejected(self):
        # This intentionally invalid certificate lives only in a temporary
        # control package; the research proof tree is never modified.
        result = self.elaborate("""import Lean
namespace OutsideTheLaneNamespace
private axiom forbidden : False
private theorem hidden : False := forbidden
def proofBearing : True := False.elim hidden
end OutsideTheLaneNamespace
""")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Disallowed axiom", result.stdout)
        self.assertIn("forbidden", result.stdout)


if __name__ == "__main__":
    unittest.main()
