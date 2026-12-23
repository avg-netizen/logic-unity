#!/bin/bash
# mod.sh Name...: compiles lean/LogicUnity/CrossRepo/Name.lean into a private copy of the build outputs (the official build is not touched)
O=/tmp/claude-1002/s/862958720427/scratchpad/ol2; L=/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo
export LEAN_PATH=$O:$(cat $HOME/.cache/logic-unity-tape-path)
cd /home/other/storage/projects/palace2/projects/logic-unity/lean; for n in "$@"; do s=$(date +%s)
/home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 -o $O/LogicUnity/CrossRepo/$n.olean -i $O/LogicUnity/CrossRepo/$n.ilean $L/$n.lean > $O/$n.log 2>&1; c=$?
command grep -v "libleanshared\|^backtrace" $O/$n.log | cut -c1-${W:-700} | head -${N:-60}; echo "$n EXIT $c in $(( $(date +%s)-s )) s"; [ $c = 0 ] || break; done
