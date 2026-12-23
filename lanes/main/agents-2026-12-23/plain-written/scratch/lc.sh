#!/bin/bash
# lc.sh Name: check Name.lean against the compiled library (read only); own modules go to ./o
D=$(cd "$(dirname "$0")" && pwd); mkdir -p $D/o
LEAN_PATH=$D/o:$(cat ~/.cache/logic-unity-tape-path) /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 -o $D/o/$1.olean $D/$1.lean > $D/$1.log 2>&1; c=$?
grep -v "linter\|^$" $D/$1.log | head -c ${2:-7000}; echo "$1 EXIT $c"
