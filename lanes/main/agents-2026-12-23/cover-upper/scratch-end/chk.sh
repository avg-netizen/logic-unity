#!/bin/bash
# chk.sh <Name> [timeout s] [chars]: like tools/check.sh (Lean queue, own olean folder), but the library is read from the official build
S=$(cd "$(dirname "$0")" && pwd); M=/home/other/.cache/logic-unity-olean-mirror; B=/home/other/storage/projects/palace2/projects/logic-unity/lean/.lake/build/lib/lean
O=$M/agents/cover-upper-end; mkdir -p $O
K=$(ls -d /home/other/storage/projects/palace2/projects/logic-unity/lean/.lake/packages/*/.lake/build/lib/lean | tr "\n" ":")
R=/home/other/storage/projects/palace2/projects/inverse/logic-lineages/lean/.lake/build/lib/lean
Q=/home/other/storage/projects/palace2/projects/gemini-mcp/bin/lean-slot
export LEAN_PATH=$O:$B:$R:$K$M
until [ $(awk '/^MemAvailable/{print int($2/1048576)}' /proc/meminfo) -ge ${OUR_MIN_GB:-10} ]; do sleep 3; done
start=$(date +%s); cd $S
$Q timeout ${2:-3000} /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 -o $O/$1.olean $S/$1.lean > $S/$1.log 2>&1; c=$?
sed "s#$S/##" $S/$1.log | grep -v '^$\|linter\|^Hint: Omit\|̵' | head -c ${3:-7000}; echo "$1 EXIT $c in $(( $(date +%s)-start )) s"
