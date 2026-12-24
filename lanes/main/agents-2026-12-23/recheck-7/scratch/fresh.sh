#!/bin/bash
# fresh.sh MODULE: leanchecker --fresh (the module and everything under it, Mathlib and the toolchain included), through tools/bigrun.sh with its usual limit; result in fresh.log
cd "$(dirname "$0")"; . <(grep '^R=\|^for\|^export\|^K=' run.sh)
s=$(date +%s); o=$(../../tools/bigrun.sh $K -v --fresh LogicUnity.CrossRepo.$1 2>&1); c=$?
echo "$1 --fresh: exit $c, $(($(date +%s)-s)) s, $(date +%H:%M): $(echo $o | cut -c1-600)" >> fresh.log
