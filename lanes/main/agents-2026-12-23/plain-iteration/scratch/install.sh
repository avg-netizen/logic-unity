#!/bin/bash
# install.sh: copy the checked scratch files to the library
S=$(cd "$(dirname "$0")" && pwd); L=/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo
for n in "" Unique Level Proof; do sed 's/^import RoadCross/import LogicUnity.CrossRepo.RoadCross/' $S/RoadCrossRootMainPlainIter$n.lean > $L/RoadCrossRootMainPlainIter$n.lean; done
