#!/bin/bash
# check.sh <Name> [timeout s] [chars]. Run from your own scratch folder. Checks <Name>.lean there.
# Compiled output goes to this agent's own mirror folder; the shared mirror is only read.
S=$(pwd); M=/home/other/.cache/logic-unity-olean-mirror; A=$(basename "$(dirname "$S")")
O=$M/agents/$A; mkdir -p $O
export LEAN_PATH=$O:$M/agents/base-blocks:$M/agents/composite-bases:$M/scratch:$M
for i in $(seq 60); do [ "$(awk '/MemAvailable/{print int($2/1048576)}' /proc/meminfo)" -ge 4 ] && break; sleep 5; done
start=$(date +%s)
timeout ${2:-110} /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 -o $O/$1.olean $S/$1.lean > $S/$1.log 2>&1; c=$?
sed "s#$S/##" $S/$1.log | grep -v '^/home\|^No directory\|^$\|linter\|^Hint: Omit\|̵' | head -c ${3:-7000}; echo "$1 EXIT $c in $(( $(date +%s)-start )) s"
