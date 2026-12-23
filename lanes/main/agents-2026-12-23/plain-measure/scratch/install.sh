#!/bin/bash
# install.sh <Name>...: copy checked scratch files PlainMeas<Name>.lean to the library as RoadCrossRootMainPlainMeas<Name>.lean
S=$(cd "$(dirname "$0")" && pwd); L=/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo
for n in "$@"; do grep -v '^#print axioms' $S/PlainMeas$n.lean | sed 's/^import PlainMeas/import LogicUnity.CrossRepo.RoadCrossRootMainPlainMeas/' > $L/RoadCrossRootMainPlainMeas$n.lean; done
