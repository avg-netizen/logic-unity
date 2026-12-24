#!/bin/bash
# inst.sh <Name>...: copy scratch modules Drv* of this folder into the library as RoadWeakBaseDrv*; only files of this task
cd "$(dirname "$0")"; L=/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo
for m in "$@"; do sed -E 's/^import (Drv[A-Za-z]*)$/import LogicUnity.CrossRepo.RoadWeakBase\1/' $m.lean > $L/RoadWeakBase$m.lean; echo "installed RoadWeakBase$m"; done
