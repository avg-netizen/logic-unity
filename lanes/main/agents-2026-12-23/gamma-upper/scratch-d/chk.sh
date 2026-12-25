#!/bin/bash
# chk.sh NAME [timeout s] [chars]: checks NAME.lean of this folder (in library form) with the library from the official build.
# Imports of modules that are not built yet are read from this lane's own olean folder. One run at a time, through tools/guard.sh.
S=$(cd "$(dirname "$0")" && pwd); M=/home/other/.cache/logic-unity-olean-mirror; P=/home/other/storage/projects/palace2/projects/logic-unity; B=$P/lean/.lake/build/lib/lean
O=$M/agents/gamma-upper-d; mkdir -p $O/src
K=$(ls -d $P/lean/.lake/packages/*/.lake/build/lib/lean | tr "\n" ":")
R=/home/other/storage/projects/palace2/projects/inverse/logic-lineages/lean/.lake/build/lib/lean
Q=/home/other/storage/projects/palace2/projects/gemini-mcp/bin/lean-slot
export LEAN_PATH=$O:$B:$R:$K$M
cp $S/$1.lean $O/src/$1.lean
for m in $(sed -nE 's/^import LogicUnity\.CrossRepo\.(RoadWeakBase\w+)$/\1/p' $S/$1.lean); do [ -e $B/LogicUnity/CrossRepo/$m.olean ] || sed -i "s/^import LogicUnity\.CrossRepo\.$m\$/import $m/" $O/src/$1.lean; done
start=$(date +%s); cd $O/src
$S/../../tools/guard.sh $Q timeout ${2:-3000} /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 -o $O/$1.olean $O/src/$1.lean > $S/$1.log 2>&1; c=$?
sed "s#$O/src/##" $S/$1.log | grep -v '^$\|linter\|^Hint: Omit\|̵\|^lean-slot' | head -c ${3:-7000}; echo "$1 EXIT $c in $(( $(date +%s)-start )) s"
