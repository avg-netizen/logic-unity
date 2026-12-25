#!/bin/bash
# one kernel replay for each module; all lines go to replay-each.log
cd "$(dirname "$0")"; : > replay-each.log
for m in Ord Drv Sum Tre Fal Red; do echo "RoadWeakBaseSep$m"; bash replay.sh LogicUnity.CrossRepo.RoadWeakBaseSep$m 2>&1; echo "exit $?"; done >> replay-each.log
