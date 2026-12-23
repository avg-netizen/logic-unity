#!/bin/bash
# run.sh File: evaluates File.lean over the private copy of the build outputs
export LEAN_PATH=/tmp/claude-1002/s/862958720427/scratchpad/ol2:$(cat $HOME/.cache/logic-unity-tape-path)
s=$(date +%s); /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 $1.lean > $1.log 2>&1; c=$?
command grep -v "libleanshared\|^backtrace" $1.log | cut -c1-${W:-900} | head -${N:-80}; echo "EXIT $c in $(( $(date +%s)-s )) s"
