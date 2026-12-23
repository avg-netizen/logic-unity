#!/bin/bash
# inst.sh <Name>...: copy own modules to the library with the library form of the imports
L=/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo
for m in "$@"; do sed 's/^import RoadCrossRootMainBenchForget/import LogicUnity.CrossRepo.RoadCrossRootMainBenchForget/' $m.lean > $L/$m.lean; done
