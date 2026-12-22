"""Offline tests for lanes/openai/run_responses.py (zero API calls)."""
from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import run_responses as rr  # noqa: E402


class FakeResponsesClient:
    """Scripted stand-in for ResponsesClient exercising the full tool loop."""

    def __init__(self, responses: list[dict]) -> None:
        self._responses = list(responses)
        self.requests: list[dict] = []

    def create(self, payload: dict, *, background: bool = False) -> dict:
        self.requests.append({"payload": payload, "background": background})
        return self._responses.pop(0)


class TestIntegrityAndSandbox(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.session_dir = Path(self.tmp.name) / "Otest"
        self.session_dir.mkdir()
        self.tools = rr.WorkspaceTools(
            repo_root=rr.REPO_ROOT,
            session_dir=self.session_dir,
            read_roots=[rr.REPO_ROOT, rr.VAULT_ROOT / "_Inbox" / "gemini" / "logic-unity"],
            lean_prefixes=["OApiTest"],
            allow_write_globs=["tracks/A-reflection-algebra/notes/drafts/OApiTest-*.md"],
            lean_bin=rr.DEFAULT_LEAN_BIN,
            allow_python=True,
        )

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def test_comment_stripping_and_integrity_scan(self) -> None:
        clean = self.session_dir / "Clean.lean"
        clean.write_text(
            "-- sorry native_decide axiom\n"
            "/- nested /- sorry -/ admit -/\n"
            "theorem ok (n : Nat) : n + 0 = n := Nat.add_zero n\n",
            encoding="utf-8",
        )
        self.assertEqual(rr.scan_lean_integrity(clean), [])

        dirty = self.session_dir / "Dirty.lean"
        dirty.write_text("theorem bad : False := by sorry\n", encoding="utf-8")
        hits = rr.scan_lean_integrity(dirty)
        self.assertEqual(len(hits), 1)
        self.assertIn("sorry", hits[0])

    def test_write_sandbox_blocks_outside_prefix_and_forbidden_paths(self) -> None:
        # Allowed inside session_dir
        res = json.loads(self.tools.dispatch("write_file", {
            "path": str(self.session_dir / "REPORT.md"),
            "content": "ok\n",
        }))
        self.assertTrue(res["ok"])

        # Blocked: CrossRepo file without assigned prefix
        res = json.loads(self.tools.dispatch("write_file", {
            "path": "lean/LogicUnity/CrossRepo/UnrelatedModule.lean",
            "content": "-- nope\n",
        }))
        self.assertIn("error", res)

        # Blocked: lakefile.lean
        res = json.loads(self.tools.dispatch("write_file", {
            "path": "lean/lakefile.lean",
            "content": "-- nope\n",
        }))
        self.assertIn("error", res)

        # Blocked: read personal notes / .git
        res = json.loads(self.tools.dispatch("read_file", {"path": "../notes2/secret.md"}))
        self.assertIn("error", res)
        res = json.loads(self.tools.dispatch("read_file", {"path": ".git/config"}))
        self.assertIn("error", res)

    def test_real_lean_compile_and_multifile_olean_cache(self) -> None:
        if not rr.DEFAULT_LEAN_BIN.exists():
            self.skipTest("staged Lean binary missing")
        # Write two files in session_dir (which is inside read_roots via session_dir? Add session_dir to read_roots!)
        self.tools.read_roots.append(self.session_dir.resolve())
        helper = self.session_dir / "HelperCheck.lean"
        main_f = self.session_dir / "MainCheck.lean"
        helper.write_text(
            "theorem add_zero_ok (n : Nat) : n + 0 = n := Nat.add_zero n\n",
            encoding="utf-8",
        )
        main_f.write_text(
            "import HelperCheck\n"
            "import Mathlib.Data.Nat.Basic\n"
            "theorem twice_ok (n : Nat) : (n + 0) + 0 = n := by rw [add_zero_ok]\n"
            "#print axioms twice_ok\n",
            encoding="utf-8",
        )
        out = json.loads(self.tools.dispatch("check_lean", {
            "files": [str(helper), str(main_f)],
            "build_olean": True,
            "timeout_sec": 60,
        }))
        self.assertTrue(out["all_ok"], msg=json.dumps(out, indent=2))
        self.assertEqual(len(out["results"]), 2)
        self.assertTrue(any("does not depend on any axioms" in a for a in out["results"][1]["axioms"]))

    def test_python_tool_strips_api_key(self) -> None:
        out = json.loads(self.tools.dispatch("run_python", {
            "code": "import os; print('KEY_LEAK' if 'OPENAI_API_KEY' in os.environ else 'CLEAN')"
        }))
        self.assertTrue(out["ok"])
        self.assertEqual(out["output"], "CLEAN")

    def test_agent_loop_with_mock_responses_api(self) -> None:
        self.tools.read_roots.append(self.session_dir.resolve())
        fake = FakeResponsesClient([
            {
                "id": "resp_1",
                "status": "completed",
                "usage": {
                    "input_tokens": 1000,
                    "output_tokens": 100,
                    "input_tokens_details": {"cached_tokens": 0},
                    "output_tokens_details": {"reasoning_tokens": 50},
                },
                "output": [
                    {
                        "type": "function_call",
                        "call_id": "call_1",
                        "name": "write_file",
                        "arguments": json.dumps({
                            "path": str(self.session_dir / "REPORT.md"),
                            "content": "# Report\nProved demo theorem.\n",
                        }),
                    }
                ],
            },
            {
                "id": "resp_2",
                "status": "completed",
                "usage": {
                    "input_tokens": 1200,
                    "output_tokens": 80,
                    "input_tokens_details": {"cached_tokens": 900},
                    "output_tokens_details": {"reasoning_tokens": 20},
                },
                "output": [
                    {
                        "type": "message",
                        "content": [{"type": "output_text", "text": "Done; see REPORT.md."}],
                    }
                ],
            },
        ])
        receipt = rr.run_agent_loop(
            client=fake,  # type: ignore[arg-type]
            tools=self.tools,
            session_dir=self.session_dir,
            model="gpt-5.4",
            instructions="Test instructions",
            initial_prompt="Write REPORT.md",
            reasoning_effort="high",
            max_output_tokens=None,
            max_turns=5,
            max_cost_usd=1.0,
            price_in=2.50,
            price_cached=0.25,
            price_out=15.00,
            background=True,
            store=True,
        )
        self.assertEqual(receipt["exit_reason"], "completed")
        self.assertEqual(receipt["turns"], 2)
        self.assertEqual(fake.requests[1]["payload"]["previous_response_id"], "resp_1")
        self.assertTrue((self.session_dir / "REPORT.md").is_file())
        self.assertTrue((self.session_dir / "receipt.json").is_file())
        self.assertTrue((self.session_dir / "stream.jsonl").is_file())
        self.assertEqual((self.session_dir / "answer.md").read_text().strip(), "Done; see REPORT.md.")


if __name__ == "__main__":
    unittest.main()
