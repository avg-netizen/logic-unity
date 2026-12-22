#!/usr/bin/env bash
# Fresh headless Opus 5.5 (high) session directly via `claude -p` (subscription, no claudep wrapper).
# Usage: run_opus.sh NAME CWD [extra --add-dir paths...]
set -u
here="$(cd "$(dirname "$0")" && pwd)"; name="${1:?name}"; cwd="${2:?cwd}"; shift 2
dir="$here/$name"
args=(--model opus --effort high --output-format stream-json --verbose
  --permission-mode dontAsk --strict-mcp-config --mcp-config '{"mcpServers":{}}'
  --tools "Read,Glob,Grep,Edit,Write,Bash"
  --allowedTools "Read" "Glob" "Grep" "Edit" "Write"
    "Bash(lake build:*)" "Bash(lake env:*)" "Bash(lean:*)" "Bash(python3:*)"
    "Bash(/home/other/storage/projects/palace2/projects/gemini-mcp/bin/lean:*)"
    "Bash(/home/other/storage/projects/palace2/projects/gemini-mcp/.lean/leanprover-lean4-v4.32.0-rc1/bin/lake:*)"
    "Bash(git status:*)" "Bash(git log:*)" "Bash(git diff:*)" "Bash(git show:*)" "Bash(git branch:*)"
    "Bash(ls:*)" "Bash(wc:*)" "Bash(grep:*)" "Bash(cat:*)" "Bash(head:*)"
    "Bash(tail:*)" "Bash(mkdir:*)" "Bash(date:*)" "Bash(sed -n:*)" "Bash(find:*)"
    "Bash(sort:*)" "Bash(uniq:*)" "Bash(cut:*)" "Bash(diff:*)" "Bash(timeout:*)" "Bash(cd:*)")
for d in "$@"; do args+=(--add-dir "$d"); done
cd "$cwd" || exit 2
date -u +%FT%TZ > "$dir/started.txt"
env -u ANTHROPIC_API_KEY /home/other/.local/bin/claude -p "${args[@]}" \
  < "$dir/PROMPT.md" > "$dir/stream.jsonl" 2> "$dir/stderr.txt"
rc=$?
python3 - "$dir" "$rc" <<'PY'
import json,sys,pathlib,datetime
d=pathlib.Path(sys.argv[1]); rc=int(sys.argv[2]); ev=[]
for l in (d/"stream.jsonl").read_text(errors="replace").splitlines():
    try: ev.append(json.loads(l))
    except ValueError: pass
init=[e for e in ev if e.get("type")=="system" and e.get("subtype")=="init"]
res=[e for e in ev if e.get("type")=="result"]
r={"exit_code":rc,"ended_utc":datetime.datetime.now(datetime.timezone.utc).isoformat()}
if init: r.update(session_id=init[-1].get("session_id"),init_model=init[-1].get("model"),api_key_source=init[-1].get("apiKeySource"))
if res:
    x=res[-1]; r.update(result_type=x.get("subtype"),is_error=x.get("is_error"),num_turns=x.get("num_turns"),cost_usd=x.get("total_cost_usd"))
    if isinstance(x.get("result"),str): (d/"answer.md").write_text(x["result"]+"\n")
(d/"receipt.json").write_text(json.dumps(r,indent=2)+"\n")
print(json.dumps(r))
PY
exit $rc
