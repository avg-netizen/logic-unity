#!/bin/bash
# chain.sh NAME...: check.sh for several files one after the other in one slot of the shared Lean queue; stops at the first error
cd "$(dirname "$0")"
exec /home/other/storage/projects/palace2/projects/gemini-mcp/bin/lean-slot bash -c 'for f in "$@"; do bash check.sh $f; tail -1 $f.log | grep -q "EXIT 0" || exit 1; done' chain "$@"
