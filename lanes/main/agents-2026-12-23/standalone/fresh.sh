#!/bin/bash
# fresh.sh <directory with a copy of the project> <log, absolute> <threads>: build from nothing there, with the time
H=$(cd "$(dirname "$0")" && pwd); cd "$1" || exit 1; export LEAN_NUM_THREADS=${3:-3}; unset LEAN_PATH; s=$(date +%s)
"$H/../tools/guard.sh" nice -n 5 lake build --no-ansi > "$2" 2>&1; e=$?
echo "EXIT $e SECONDS $(( $(date +%s)-s ))" | tee -a "$2"
exit $e
