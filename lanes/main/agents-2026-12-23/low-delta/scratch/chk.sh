#!/bin/bash
# chk.sh <Name> [timeout s] [chars]: checks <Name>.lean here against the official build; the olean goes to the SSD, so that later scratch files can import it
S=$(pwd); O=$HOME/.cache/logic-unity-scratch/low-delta; L=/home/other/storage/projects/palace2/projects/logic-unity/lean/.lake/build/lib/lean
for p in mathlib batteries aesop Qq proofwidgets plausible importGraph LeanSearchClient Cli; do Q=$Q/home/other/storage/projects/palace2/projects/logic-unity/lean/.lake/packages/$p/.lake/build/lib/lean:; done
P=/home/other/storage/projects/palace2/projects/inverse
export LEAN_PATH=$O:$L:$P/logic-lineages/lean/.lake/build/lib/lean:$P/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean:$Q
start=$(date +%s)
/home/other/storage/projects/palace2/projects/gemini-mcp/bin/lean-slot timeout ${2:-600} /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -DmaxErrors=100000 -j2 -o $O/$1.olean $S/$1.lean > $S/$1.log 2>&1; c=$?
grep -v '^lean-slot' $1.log | head -c ${3:-9000}; echo; echo "$1 EXIT $c in $(( $(date +%s)-start )) s"
