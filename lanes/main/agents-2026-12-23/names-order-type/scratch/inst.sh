#!/bin/bash
# inst.sh <Name>...: copy own modules to the library with the library form of the imports
L=/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo
for m in "$@"; do sed 's/^import RoadCrossRootMainMeasOt/import LogicUnity.CrossRepo.RoadCrossRootMainMeasOt/' $m.lean > $L/$m.lean; done
