#!/bin/bash
# install.sh <Name>...: copy checked scratch files PlainMore<Name>.lean to the library as RoadCrossRootMainPlainMore<Name>.lean
S=$(cd "$(dirname "$0")" && pwd); L=/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo
for n in "$@"; do grep -v '^#print axioms' $S/PlainMore$n.lean | sed 's/^import PlainMore/import LogicUnity.CrossRepo.RoadCrossRootMainPlainMore/' > $L/RoadCrossRootMainPlainMore$n.lean; done
