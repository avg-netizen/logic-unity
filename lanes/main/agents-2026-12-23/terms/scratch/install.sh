#!/bin/bash
# install.sh <Name>...: copy checked scratch files MeasTerm<Name>.lean to the library as RoadCrossRootMainMeasTerm<Name>.lean
S=$(cd "$(dirname "$0")" && pwd); L=/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo
for n in "$@"; do grep -v '^#print axioms' $S/MeasTerm$n.lean | sed 's/^import MeasTerm/import LogicUnity.CrossRepo.RoadCrossRootMainMeasTerm/' > $L/RoadCrossRootMainMeasTerm$n.lean; done
