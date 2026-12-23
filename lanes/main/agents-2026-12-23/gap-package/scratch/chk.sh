#!/bin/bash
# chk.sh Name: checks Name.lean here; the library is read from the official build, the output goes to a private folder
S=$(cd "$(dirname "$0")" && pwd); L=/home/other/storage/projects/palace2/projects/logic-unity/lean; O=/home/other/.cache/logic-unity-olean-mirror/agents/gap-package
mkdir -p $O; K=$(ls -d $L/.lake/packages/*/.lake/build/lib/lean | tr "\n" ":")
export LEAN_PATH=$O:$L/.lake/build/lib/lean:$K/home/other/.cache/logic-unity-olean-mirror
timeout ${T:-3000} /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 -M 5000 -o $O/$1.olean $S/$1.lean > $S/$1.log 2>&1; c=$?
head -c ${N:-6000} $S/$1.log; echo "$1 EXIT $c"
