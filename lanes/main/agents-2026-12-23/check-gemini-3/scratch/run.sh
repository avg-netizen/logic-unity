#!/bin/bash
# run.sh: compile Check.lean against the compiled library
cd "$(dirname "$0")"; . ../../recheck/scratch/path.sh; export LEAN_PATH=${LEAN_PATH#*:}
/home/other/storage/projects/palace2/projects/gemini-mcp/bin/lean-slot lean +leanprover/lean4:v4.32.0-rc1 "${1:-Check.lean}"; echo "EXIT $?"
