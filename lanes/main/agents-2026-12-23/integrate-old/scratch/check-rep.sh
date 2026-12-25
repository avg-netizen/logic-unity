#!/bin/bash
# check-lib.sh Name...: like tools/check.sh (same guard, same shared queue), but against the official library build, because the mirror
# lacks some imports of these old files. Checks ../not-filed/<Name>.lean; writes only <Name>.log here, no compiled output.
B=/home/other/storage/projects/palace2/projects/logic-unity; S=$(cd "$(dirname "$0")" && pwd)
P=$B/lean/.lake/build/lib/lean:$B/../inverse/logic-lineages/lean/.lake/build/lib/lean:$B/../inverse/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean; for d in $B/lean/.lake/packages/*/; do P=$P:${d}.lake/build/lib/lean; done; export LEAN_PATH=$P
for n in "$@"; do start=$(date +%s)
$S/../../tools/guard.sh $B/../gemini-mcp/bin/lean-slot timeout 1200 /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 ${OUT:+-o $OUT/$n.olean} ${DIR:-$S/../not-filed}/$n.lean > $S/${LOG:-}$n.log 2>&1
echo "$n EXIT $? in $(( $(date +%s)-start )) s, errors $(grep -c 'error' $S/${LOG:-}$n.log)"; done
