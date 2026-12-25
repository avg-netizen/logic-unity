#!/bin/bash
# chk.sh <Name> [timeout s] [chars]: single-file check against the official build (copy of the script of earlier lanes, own output folder)
S=$(cd "$(dirname "$0")" && pwd); M=/home/other/.cache/logic-unity-olean-mirror; B=/home/other/storage/projects/palace2/projects/logic-unity/lean/.lake/build/lib/lean
O=$M/agents/exact-strength-flat; mkdir -p $O
K=$(ls -d /home/other/storage/projects/palace2/projects/logic-unity/lean/.lake/packages/*/.lake/build/lib/lean | tr "\n" ":")
R=/home/other/storage/projects/palace2/projects/inverse/logic-lineages/lean/.lake/build/lib/lean
export LEAN_PATH=$O:$B:$R:$K$M
start=$(date +%s); cd /home/other/storage/projects/palace2/projects/logic-unity/lean
/home/other/storage/projects/palace2/projects/gemini-mcp/bin/lean-slot timeout ${2:-3000} /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 -R /tmp/claude-1002/s/862958720427/scratchpad -o $O/$1.olean /tmp/claude-1002/s/862958720427/scratchpad/$1.lean > $S/$1.log 2>&1; c=$?
sed "s#$S/##" $S/$1.log | grep -v '^$\|linter\|\[apply\]\|^Hint: Omit\|\[apply\]\|̵' | head -c ${3:-7000}; echo "$1 EXIT $c in $(( $(date +%s)-start )) s"; exit $c
