#!/bin/bash
# auto.sh Name: runs a harness file with the private build outputs; output to Name.log, proved statements to live.txt
export LEAN_PATH=/tmp/claude-1002/s/862958720427/scratchpad/ol2:$(cat $HOME/.cache/logic-unity-tape-path)
cd "$(dirname "$0")"; : > live.txt; : > prog.txt; s=$(date +%s); /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 $1.lean > $1.log 2>&1; echo "$1 EXIT $? in $(( $(date +%s)-s )) s; OK $(grep -c '^OK' $1.log) FAIL $(grep -c '^FAIL' $1.log) SKIP $(grep -c '^SKIP' $1.log)"
