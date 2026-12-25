#!/bin/bash
# check.sh <Name> [timeout s] [chars]. Run from your own scratch folder. Checks <Name>.lean there.
# Compiled output goes to this agent's own mirror folder; the shared mirror is only read.
S=$(pwd); M=/home/other/.cache/logic-unity-olean-mirror; A=$(basename "$(dirname "$S")")
O=$M/agents/$A; mkdir -p $O
# Waits in the queue that all agents share (slots and memory); the time limit counts from the start of Lean.
# Wait for 10 GB outside the shared queue, so that a waiting run of ours holds up nobody else.
until [ $(awk '/^MemAvailable/{print int($2/1048576)}' /proc/meminfo) -ge ${OUR_MIN_GB:-10} ]; do sleep 3; done
Q=/home/other/storage/projects/palace2/projects/gemini-mcp/bin/lean-slot
export LEAN_PATH=$O:$M/scratch:$M
start=$(date +%s)
$Q timeout ${2:-110} /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 -o $O/$1.olean $S/$1.lean > $S/$1.log 2>&1; c=$?
sed "s#$S/##" $S/$1.log | grep -v '^/home\|^No directory\|^$\|linter\|^Hint: Omit\|̵' | head -c ${3:-7000}; echo "$1 EXIT $c in $(( $(date +%s)-start )) s"
