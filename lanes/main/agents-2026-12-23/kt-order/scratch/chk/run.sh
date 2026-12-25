#!/bin/bash
# run.sh <Name> [-o]: check <Name>.lean here against the official build of the library, through the shared queue; own oleans in the cache
S=/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/kt-order/scratch/chk; R=/home/other/storage/projects/palace2/projects/logic-unity/lean; I=/home/other/storage/projects/palace2/projects/inverse
O=/home/other/.cache/logic-unity-scratch/kt-order; mkdir -p $O
export LEAN_PATH=$I/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean:$I/logic-lineages/lean/.lake/build/lib/lean:$O:$R/.lake/build/lib/lean:$(ls -d $R/.lake/packages/*/.lake/build/lib/lean 2>/dev/null | tr '\n' ':')
export LEAN_SLOT_MIN_GB=8; s=$(date +%s)
/home/other/storage/projects/palace2/projects/gemini-mcp/bin/lean-slot /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 -o $O/$1.olean $S/$1.lean > $S/$1.log 2>&1; c=$?
grep -v '^$' $S/$1.log | head -c 6000; echo "$1 EXIT $c in $(( $(date +%s)-s )) s"
