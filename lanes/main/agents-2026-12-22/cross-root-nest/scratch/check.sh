#!/bin/bash
# check.sh <Name> [timeout s] [chars]: check <Name>.lean here against an SSD mirror of the
# compiled imports (the repository disk is rotational); the .olean goes to the mirror.
S=$(cd "$(dirname "$0")" && pwd); M=/home/other/.cache/logic-unity-olean-mirror
cd "$S" || exit 1
export LEAN_PATH=$M/scratch:$M; mkdir -p $M/scratch
start=$(date +%s)
timeout ${2:-110} /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 -o $M/scratch/$1.olean $S/$1.lean > $S/$1.log 2>&1; c=$?
sed "s#$S/##" $S/$1.log | grep -v '^/home\|^No directory\|^$\|linter\|^Hint: Omit\|̵' | head -c ${3:-7000}; echo "$1 EXIT $c in $(( $(date +%s)-start )) s"
