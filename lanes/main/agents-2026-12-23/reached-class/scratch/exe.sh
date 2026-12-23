#!/bin/bash
# exe.sh File args...: runs main of File.lean over the private copy of the build outputs
export LEAN_PATH=/tmp/claude-1002/s/862958720427/scratchpad/ol2:$(cat $HOME/.cache/logic-unity-tape-path)
f=$1; shift; exec /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 --run $f.lean "$@" < /dev/null
