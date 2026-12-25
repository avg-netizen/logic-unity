#!/bin/bash
# chk.sh <Name> [timeout s]: checks scratch/<Name>.lean against the official build folder (read only), through the guard. Output outside the repository.
S=$(cd "$(dirname "$0")" && pwd); O=/home/other/.cache/logic-unity-scratch/walls3-cover-row
cd $S/../../../../../lean; export LEAN_PATH=$O:$(lake env printenv LEAN_PATH 2>/dev/null); cd $S
start=$(date +%s)
$S/../../tools/guard.sh timeout ${2:-900} /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 -o $O/$1.olean $1.lean > $O/$1.log 2>&1; c=$?
sed "s#$S/##" $O/$1.log | grep -v '^$\|linter\|^  *▔\|Note: This linter' | head -c ${3:-7000}; echo "$1 EXIT $c in $(( $(date +%s)-start )) s"
