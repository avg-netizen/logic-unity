#!/bin/bash
# checklib.sh <Name> [timeout s]: like ../../tools/check.sh, but `LogicUnity` is read from the official build and nothing is written except <Name>.log here
S=$(pwd); M=/home/other/.cache/logic-unity-olean-mirror; L=/home/other/storage/projects/palace2/projects/logic-unity/lean/.lake/build/lib/lean
export LEAN_PATH=$L:$M
[ "$(awk '/MemAvailable/{print int($2/1048576)}' /proc/meminfo)" -ge 4 ] || { echo "low memory"; exit 1; }
start=$(date +%s)
timeout ${2:-110} /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 $S/$1.lean > $S/$1.log 2>&1; c=$?
head -c 3000 $S/$1.log; echo "$1 EXIT $c in $(( $(date +%s)-start )) s"
