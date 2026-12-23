#!/bin/bash
# cen.sh OUT args...: Census.lean with these arguments, interpreter; output to OUT
S=$(cd "$(dirname "$0")" && pwd); cd "$S"; export LEAN_PATH=$(cat ${XDG_CACHE_HOME:-$HOME/.cache}/logic-unity-tape-path)
o=$1; shift; s=$(date +%s); /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean --run Census.lean "$@" > $o 2>&1; c=$?
echo "# args $* EXIT $c in $(( $(date +%s)-s )) s" >> $o
