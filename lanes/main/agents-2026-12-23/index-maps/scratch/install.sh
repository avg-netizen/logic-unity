#!/bin/bash
# install.sh: copy the checked scratch files to the library
S=$(cd "$(dirname "$0")" && pwd); L=/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo
for n in "" Map Limit Level Proof; do sed 's/^import RoadCross/import LogicUnity.CrossRepo.RoadCross/' $S/RoadCrossRootMainPlainIdx$n.lean > $L/RoadCrossRootMainPlainIdx$n.lean; done
