#!/bin/bash
# ck.sh NAME [seconds]: check scratch/NAME.lean, keep the olean in the cache; one run at a time through the guard
S=$(cd "$(dirname "$0")" && pwd); T=$S/../../tools; O=/home/other/.cache/logic-unity-scratch/additive-lean; mkdir -p $O
cd $S/../../../../../lean || exit 1
P=$(lake env printenv LEAN_PATH 2>/dev/null); start=$(date +%s)
LEAN_PATH=$O:$P $T/guard.sh /home/other/storage/projects/palace2/projects/gemini-mcp/bin/lean-slot timeout ${2:-160} /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 --root=$S -o $O/$1.olean $S/$1.lean 2>&1 | sed "s#$S/##" | grep -v 'linter\|^$\|̵' | head -c ${3:-6000}
echo "$1 done in $(( $(date +%s)-start )) s"
