"""Run integrity controls against a real successful, current-tree I1 receipt.

Set I1_RECEIPT to the receipt path. The default is the recovery baseline.
These controls supplement the Lean run; they never fabricate proof evidence.
"""
import copy
import json
import os
from pathlib import Path
import tempfile
import unittest

from check_i1_lanes import HERE
from verify_i1_receipt import verify


class ReceiptIntegrity(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.path = Path(os.environ.get("I1_RECEIPT", "results/i1-lanes-recovery-baseline.json"))
        if not cls.path.is_file():
            raise unittest.SkipTest("A successful I1_RECEIPT is required")
        cls.original = json.loads(cls.path.read_text())

    def rejects(self, mutate):
        receipt = copy.deepcopy(self.original)
        mutate(receipt)
        parent = HERE / ".lake" / "receipt-controls"
        parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=parent) as directory:
            path = Path(directory) / "tampered.json"
            path.write_text(json.dumps(receipt))
            with self.assertRaises(ValueError):
                verify(path)

    def test_real_receipt_passes(self):
        checked = verify(self.path)
        self.assertGreater(checked["source_hashes_checked"], 0)
        self.assertGreater(checked["command_logs_checked"], 0)

    def test_empty_source_inventory_is_rejected(self):
        self.rejects(lambda r: r.update(source_sha256={}))

    def test_missing_source_is_rejected(self):
        self.rejects(lambda r: r["source_sha256"].pop(next(iter(r["source_sha256"]))))

    def test_false_closure_size_is_rejected(self):
        self.rejects(lambda r: r.update(local_modules_checked=r["local_modules_checked"] + 1))

    def test_missing_lane_is_rejected(self):
        self.rejects(lambda r: r["lane_modules"].pop())

    def test_false_audit_count_is_rejected(self):
        self.rejects(lambda r: r.update(declarations_audited=r["declarations_audited"] + 1))

    def test_changed_source_hash_is_rejected(self):
        self.rejects(lambda r: r["source_sha256"].update({next(iter(r["source_sha256"])): "0" * 64}))

    def test_changed_command_hash_is_rejected(self):
        self.rejects(lambda r: r["commands"][0].update(sha256="0" * 64))

    def test_missing_audit_command_is_rejected(self):
        self.rejects(lambda r: r.update(commands=[c for c in r["commands"]
                     if c["command"] != ["lake", "env", "lean", "i1/LaneAxiomAudit.lean"]]))

    def test_missing_build_target_is_rejected(self):
        def remove_target(receipt):
            for record in receipt["commands"]:
                command = record["command"]
                if (command[:3] == ["lake", "--quiet", "build"] or
                        command[:4] == ["lake", "--quiet", "--no-build", "build"]):
                    command.pop()
                    return
            self.fail("The real receipt must contain a build command")
        self.rejects(remove_target)

    def test_failed_command_is_rejected(self):
        self.rejects(lambda r: r["commands"][0].update(exit_code=1))


if __name__ == "__main__":
    unittest.main()
