#!/bin/bash
# build.sh <log> [targets]: lake build of the project through the guard; packages are a link to those of the library (not in git).
H=$(cd "$(dirname "$0")" && pwd); log=$(realpath -m "$1"); shift; cd $H/project || exit 1
export LEAN_NUM_THREADS=${T:-3}; unset LEAN_PATH; s=$(date +%s)
$H/../tools/guard.sh nice -n 5 lake build --no-ansi "$@" > "$log" 2>&1; e=$?
echo "EXIT $e SECONDS $(( $(date +%s)-s ))" | tee -a "$log"
