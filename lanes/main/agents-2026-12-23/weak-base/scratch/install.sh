#!/bin/bash
# install.sh <Name>...: copy checked scratch files WB<Name>.lean to the library as RoadWeakBase<Name>.lean
S=$(cd "$(dirname "$0")" && pwd); L=/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo
for n in "$@"; do sed 's/^import WB/import LogicUnity.CrossRepo.RoadWeakBase/' $S/WB$n.lean > $L/RoadWeakBase$n.lean; done
