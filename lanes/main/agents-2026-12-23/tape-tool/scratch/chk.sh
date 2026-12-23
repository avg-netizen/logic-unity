#!/bin/bash
# chk.sh Name [timeout s] [chars]: check scratch/Name.lean against the compiled library (read only); output to this agent's mirror folder
S=$(cd "$(dirname "$0")" && pwd); O=/home/other/.cache/logic-unity-olean-mirror/agents/tape-tool; mkdir -p $O
P=$(cd $S/../../../../../lean && lake env printenv LEAN_PATH 2>/dev/null)
cd $S; s=$(date +%s)
LEAN_PATH=$O:$P timeout ${2:-115} lean +leanprover/lean4:v4.32.0-rc1 -j2 -o $O/$1.olean $1.lean 2>&1 | grep -v 'linter\|^$\|^Hint' | head -c ${3:-6000}
echo "$1 EXIT ${PIPESTATUS[0]} in $(( $(date +%s)-s )) s"
