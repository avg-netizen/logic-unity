#!/bin/bash
# build the execution modules, the entry point and the digits run; keep the exit status
cd "$(dirname "$0")/.."; M=LogicUnity.CrossRepo.RoadCrossRoot
timeout 580 scratch/runlake.sh "${M}ComposeRRun ${M}ComposeRCompare ${M}ComposeREntry ${M}DigitsRun" 3000000 > build-full.log 2>&1
grep -n '^error\|error: \|WATCHDOG\|^EXIT\|Build completed' build-full.log | cut -c1-300 | head
grep -E '(ComposeR|RootDigits)[A-Za-z]* \([0-9.]+m?s\)' build-full.log
grep -q '^EXIT 0' build-full.log
