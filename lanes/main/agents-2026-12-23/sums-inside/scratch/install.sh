#!/bin/bash
# install.sh <Name>...: copy checked scratch files MeasIn<Name>.lean to the library as RoadCrossRootMainMeasIn<Name>.lean
S=$(cd "$(dirname "$0")" && pwd); L=/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo
for n in "$@"; do grep -v '^#print axioms' $S/MeasIn$n.lean | sed 's/^import MeasIn/import LogicUnity.CrossRepo.RoadCrossRootMainMeasIn/' > $L/RoadCrossRootMainMeasIn$n.lean; done
