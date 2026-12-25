#!/bin/bash
# chk.sh [timeout s]: checks lean/LogicUnity/CrossRepo/RoadRulesGap.lean against the official build folder (read only), through the guard. Output outside the repository.
S=$(cd "$(dirname "$0")" && pwd); O=/home/other/.cache/logic-unity-scratch/rules-gap; N=RoadRulesGap
cd $S/../../../../../lean; export LEAN_PATH=$O:$(lake env printenv LEAN_PATH 2>/dev/null); cp LogicUnity/CrossRepo/$N.lean $O/; cd $O
start=$(date +%s)
$S/../../tools/guard.sh timeout ${1:-900} /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 -o $O/$N.olean $N.lean > $O/$N.log 2>&1; c=$?
grep -v '^$\|linter\|Note: This linter' $O/$N.log | head -c ${2:-7000}; echo "$N EXIT $c in $(( $(date +%s)-start )) s"
