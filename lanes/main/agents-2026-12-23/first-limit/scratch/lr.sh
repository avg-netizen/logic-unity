#!/bin/bash
# lr.sh File.lean seconds args < input
export LEAN_PATH=$(cat ~/.cache/logic-unity-tape-path)
f=$1; t=$2; shift 2
ulimit -v 34000000; timeout $t /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean --run $f "$@"
