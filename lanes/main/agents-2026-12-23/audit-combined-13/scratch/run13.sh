#!/bin/bash
# checklib.sh <Name> [timeout s]: like ../../tools/check.sh, but `LogicUnity` is read from the official build and nothing is written except <Name>.log here
S=$(pwd); M=/home/other/.cache/logic-unity-olean-mirror; L=/home/other/storage/projects/palace2/projects/logic-unity/lean/.lake/build/lib/lean
for p in mathlib batteries aesop Qq proofwidgets plausible importGraph LeanSearchClient Cli; do Q=$Q/home/other/storage/projects/palace2/projects/logic-unity/lean/.lake/packages/$p/.lake/build/lib/lean:; done
P=/home/other/storage/projects/palace2/projects/inverse
O=$M/agents/audit-combined-13; mkdir -p $O
export LEAN_PATH=$O:$L:$P/logic-lineages/lean/.lake/build/lib/lean:$P/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean:$Q
# waits in the queue shared by all agents (slots and memory); the time limit counts from the start of Lean
SLOT=/home/other/storage/projects/palace2/projects/gemini-mcp/bin/lean-slot
start=$(date +%s)
$SLOT timeout ${2:-110} /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -DmaxErrors=100000 -j2 --run $S/$1.lean ../../rows-cover-2/scratch/tapes.txt ../../rows-cover-2/scratch/skel.txt > $S/$1.log 2>&1; c=$?
head -c 3000 $S/$1.log; echo "$1 EXIT $c in $(( $(date +%s)-start )) s"
