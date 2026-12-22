# OpenAI Responses API Lean Lanes (`lanes/openai/`)

Direct, zero-dependency Python harness talking to `POST https://api.openai.com/v1/responses` using a standard `OPENAI_API_KEY` (completely separate from Codex CLI / OAuth / subscription sessions).

## Quick start

1. Create a session directory and brief:
   ```sh
   mkdir -p lanes/openai/O1-example
   cat > lanes/openai/O1-example/PROMPT.md <<'EOF'
   Read I1-FRONTIER.md and I1-PROGRAMME.md, then prove <target> in
   lean/LogicUnity/CrossRepo/O1Example.lean. End with #print axioms and write
   REPORT.md in your session directory.
   EOF
   ```
2. Dry-run (validates paths, Lean binary, and tool schemas without spending credits):
   ```sh
   python3 lanes/openai/run_responses.py O1-example \
     --lean-prefix O1Example \
     --dry-run
   ```
3. Run a round:
   ```sh
   export OPENAI_API_KEY="sk-..."
   python3 lanes/openai/run_responses.py O1-example \
     --model gpt-5.4 \
     --reasoning-effort high \
     --lean-prefix O1Example \
     --max-turns 50 \
     --max-cost-usd 5.00
   ```
   (Or pass `--api-key-file ~/.config/openai/key` instead of exporting `OPENAI_API_KEY`.)

## Flexibility options

- **Any Responses API model & reasoning effort:** `--model <id>`, `--reasoning-effort low|medium|high|xhigh|none`, `--max-output-tokens <n>`.
- **Long reasoning turns:** `--background` is on by default (submits `background: true` and polls `GET /v1/responses/{id}` so multi-minute reasoning turns never drop on an HTTP timeout). Pass `--no-background` for synchronous mode.
- **Stateful caching vs. stateless:** `--store` (default on) chains via `previous_response_id` for prompt caching; pass `--no-store` to keep conversation history purely client-side.
- **Flexible write boundaries:**
  - Always writable: `lanes/openai/<session>/` (for `REPORT.md`, scratch files, `olean_cache/`).
  - Lean modules: one or more `--lean-prefix <Prefix>` flags unlock `lean/LogicUnity/CrossRepo/<Prefix>*.lean`.
  - Extra targets (e.g., claim files or a specific draft note): `--allow-write "_Inbox/gemini/logic-unity/claims/2026-12-15-*.md"` or `--allow-write "tracks/A-reflection-algebra/notes/drafts/O1-*.md"`.
- **Fast lock-free Lean checking:** `check_lean` uses `projects/gemini-mcp/bin/lean -j2` directly (bypassing Lake build-lock contention with concurrent Claude/Astra builds), writes multi-file `.olean`s into `<session>/olean_cache/`, automatically flags `sorry`/`admit`/`native_decide`/`axiom`/`unsafe`, and extracts `#print axioms`.
- **Optional extra tools:** Pass `--allow-python` for bounded (`≤60s`) scratch Python checks, or `--allow-lake-build` for single-module `lake build <Module>` registration checks.
- **Custom pricing rates for accurate `$` stops:** `--price-in`, `--price-cached`, `--price-out` (USD per 1M tokens). When `--max-cost-usd` or `--max-turns` is reached, the runner injects one graceful wrap-up turn so the model writes `REPORT.md` cleanly.

## Outputs per session (`lanes/openai/<session>/`)

- `started.txt` — UTC start timestamp
- `stream.jsonl` — full structured log of requests, usage, tool calls, and outputs
- `answer.md` — final assistant summary
- `receipt.json` — turns, token breakdown (input/cached/output/reasoning), estimated cost, exit reason, modified files, and Lean status
- `REPORT.md` — agent's own closeout report

## Offline self-test

```sh
python3 -m unittest -v lanes/openai/test_runner.py
```
