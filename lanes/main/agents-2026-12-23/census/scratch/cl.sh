#!/bin/bash
# cl.sh IN OUT cap depth [part parts]: Classify.lean on the lines of IN
S=$(cd "$(dirname "$0")" && pwd); cd "$S"; export LEAN_PATH=$(cat ${XDG_CACHE_HOME:-$HOME/.cache}/logic-unity-tape-path)
i=$1; o=$2; shift 2; s=$(date +%s); /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean --run Classify.lean "$@" < $i > $o 2> $o.err; c=$?
echo "# $i $* EXIT $c in $(( $(date +%s)-s )) s" >> $o.err
