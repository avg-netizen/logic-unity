#!/usr/bin/env python3
"""Fresh headless Opus 5.5 (high) session directly via `claude -p` (subscription, no claudep wrapper).

Usage:
    python3 projects/logic-unity/lanes/wilken2021/run_opus.py NAME CWD [extra --add-dir paths...]
"""

import datetime
import json
import os
import pathlib
import subprocess
import sys


def main() -> int:
    if len(sys.argv) < 3:
        sys.stderr.write("Usage: run_opus.py NAME CWD [extra --add-dir paths...]\n")
        return 2

    here = pathlib.Path(__file__).resolve().parent
    name = sys.argv[1]
    cwd = sys.argv[2]
    extra_dirs = sys.argv[3:]
    lane_dir = here / name

    cmd = [
        "/home/other/.local/bin/claude",
        "-p",
        "--model", "opus",
        "--effort", "high",
        "--output-format", "stream-json",
        "--verbose",
        "--permission-mode", "dontAsk",
        "--strict-mcp-config",
        "--mcp-config", '{"mcpServers":{}}',
        "--tools", "Read,Glob,Grep,Edit,Write,Bash",
        "--allowedTools",
        "Read", "Glob", "Grep", "Edit", "Write",
        "Bash(lake build:*)", "Bash(lake env:*)", "Bash(lean:*)", "Bash(python3:*)",
        "Bash(/home/other/storage/projects/palace2/projects/gemini-mcp/bin/lean:*)",
        "Bash(/home/other/storage/projects/palace2/projects/gemini-mcp/.lean/leanprover-lean4-v4.32.0-rc1/bin/lake:*)",
        "Bash(git status:*)", "Bash(git log:*)", "Bash(git diff:*)", "Bash(git show:*)", "Bash(git branch:*)",
        "Bash(ls:*)", "Bash(wc:*)", "Bash(grep:*)", "Bash(cat:*)", "Bash(head:*)",
        "Bash(tail:*)", "Bash(mkdir:*)", "Bash(date:*)", "Bash(sed -n:*)", "Bash(find:*)",
        "Bash(sort:*)", "Bash(uniq:*)", "Bash(cut:*)", "Bash(diff:*)", "Bash(timeout:*)", "Bash(cd:*)",
    ]
    for d in extra_dirs:
        cmd.extend(["--add-dir", d])

    env = os.environ.copy()
    env.pop("ANTHROPIC_API_KEY", None)

    now_utc = datetime.datetime.now(datetime.timezone.utc)
    (lane_dir / "started.txt").write_text(now_utc.strftime("%Y-%m-%dT%H:%M:%SZ") + "\n")

    with (
        (lane_dir / "PROMPT.md").open("rb") as fin,
        (lane_dir / "stream.jsonl").open("wb") as fout,
        (lane_dir / "stderr.txt").open("wb") as ferr,
    ):
        proc = subprocess.run(cmd, cwd=cwd, env=env, stdin=fin, stdout=fout, stderr=ferr)
        rc = proc.returncode

    events = []
    for line in (lane_dir / "stream.jsonl").read_text(errors="replace").splitlines():
        try:
            events.append(json.loads(line))
        except ValueError:
            pass

    init = [e for e in events if e.get("type") == "system" and e.get("subtype") == "init"]
    res = [e for e in events if e.get("type") == "result"]
    receipt = {
        "exit_code": rc,
        "ended_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    }
    if init:
        receipt.update(
            session_id=init[-1].get("session_id"),
            init_model=init[-1].get("model"),
            api_key_source=init[-1].get("apiKeySource"),
        )
    if res:
        x = res[-1]
        receipt.update(
            result_type=x.get("subtype"),
            is_error=x.get("is_error"),
            num_turns=x.get("num_turns"),
            cost_usd=x.get("total_cost_usd"),
        )
        if isinstance(x.get("result"), str):
            (lane_dir / "answer.md").write_text(x["result"] + "\n")

    (lane_dir / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt))
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
