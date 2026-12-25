#!/bin/bash
# chk.sh NAME [s]: checks NAME.lean of this folder against the built project (as ../../tools/check.sh, which reads the older mirror)
R=/home/other/storage/projects/palace2/projects/logic-unity; I=/home/other/storage/projects/palace2/projects/inverse; S=$(cd "$(dirname "$0")" && pwd)
LP=$R/lean/.lake/build/lib/lean:$I/logic-lineages/lean/.lake/build/lib/lean:$I/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean
for p in mathlib batteries aesop Qq proofwidgets importGraph LeanSearchClient plausible Cli; do LP=$LP:$I/alexander-thesis-3-1-1-lean/.lake/packages/$p/.lake/build/lib/lean; done
export LEAN_PATH=~/.cache/logic-unity-scratch/C/gen:~/.cache/logic-unity-scratch/chains-two-lean:$LP TMPDIR=~/.cache/logic-unity-scratch; mkdir -p $S/log
bash $S/../../tools/guard.sh /home/other/storage/projects/palace2/projects/gemini-mcp/bin/lean-slot timeout ${2:-150} /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 -o ~/.cache/logic-unity-scratch/C/gen/$1.olean $S/$1.lean > $S/log/$1.log 2>&1; c=$?
grep -v 'linter\|^$\|^Hint: Omit' $S/log/$1.log | sed "s#$S/##" | head -c 7000; echo "$1 EXIT $c"
