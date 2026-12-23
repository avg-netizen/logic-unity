#!/bin/bash
# auto.sh Name...: compiles the library module RoadCrossRoot<Name> with autoImplicit off; prints the errors only (first two)
S=$(cd "$(dirname "$0")" && pwd); L=/home/other/storage/projects/palace2/projects/logic-unity/lean; M=/home/other/.cache/logic-unity-olean-mirror
P=/home/other/storage/projects/palace2/projects/inverse; K=$(ls -d $L/.lake/packages/*/.lake/build/lib/lean | tr "\n" ":")
export LEAN_PATH=$L/.lake/build/lib/lean:$P/logic-lineages/lean/.lake/build/lib/lean:$P/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean:$K
ulimit -v ${V:-14000000}
for m in "$@"; do
 s=$(date +%s); timeout 3000 /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 -DautoImplicit=false $L/LogicUnity/CrossRepo/RoadCrossRoot$m.lean > $S/auto/$m.log 2>&1; c=$?
 echo "$m EXIT $c, errors $(grep -c 'error' $S/auto/$m.log), $(( $(date +%s)-s )) s"; grep 'error' $S/auto/$m.log | head -4 | sed "s#$L/LogicUnity/CrossRepo/##" | cut -c1-220
done
