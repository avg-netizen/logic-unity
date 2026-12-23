#!/bin/bash
# check.sh <Name> [timeout s] : check <Name>.lean, write <Name>.olean here on success
R=/home/other/storage/projects/palace2/projects/logic-unity
S=$R/lanes/main/agents-2026-12-22/cross-root-composite/scratch
cd $S || exit 1
export LEAN_PATH=$S:$(cat $R/lanes/main/agents-2026-12-21/leanpath.txt)
start=$(date +%s)
timeout ${2:-110} /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 -o $S/$1.olean $S/$1.lean > $S/$1.log 2>&1; c=$?
sed "s#$S/##" $S/$1.log | grep -v '^/home\|^No directory\|^$\|linter\|^Hint: Omit\|̵' | head -c ${3:-7000}; echo "$1 EXIT $c in $(( $(date +%s)-start )) s"
