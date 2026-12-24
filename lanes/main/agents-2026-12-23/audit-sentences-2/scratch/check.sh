#!/bin/bash
# check.sh NAME: NAME.lean against the official build (only read), in the shared Lean queue; own .olean files go to $O
cd "$(dirname "$0")"; R=/home/other/storage/projects/palace2/projects/logic-unity/lean; P=/home/other/storage/projects/palace2/projects/inverse
for p in mathlib batteries aesop Qq proofwidgets plausible importGraph LeanSearchClient Cli; do Q=$Q$R/.lake/packages/$p/.lake/build/lib/lean:; done
O=/home/other/.cache/logic-unity-scratch/audit-sentences-2; mkdir -p $O
export LEAN_PATH=$O:$R/.lake/build/lib/lean:$P/logic-lineages/lean/.lake/build/lib/lean:$P/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean:$Q TMPDIR=/home/other/.cache/logic-unity-scratch
mkdir -p $TMPDIR; /home/other/storage/projects/palace2/projects/gemini-mcp/bin/lean-slot timeout 900 /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 -o $O/$1.olean $1.lean > $1.log 2>&1; echo "$1 EXIT $?" | tee -a $1.log
