#!/bin/bash
# run.sh Name: elaborates Name.lean here against the official build (read only); output in Name.log
S=$(cd "$(dirname "$0")" && pwd); cd "$S"
export LEAN_PATH=$(cat ${XDG_CACHE_HOME:-$HOME/.cache}/logic-unity-tape-path)
s=$(date +%s); /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 $1.lean > $1.log 2>&1; c=$?
echo "$1 EXIT $c in $(( $(date +%s)-s )) s" >> $1.log
