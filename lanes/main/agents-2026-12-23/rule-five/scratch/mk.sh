#!/bin/bash
# mk.sh Name body...: header, bodies, end
n=$1; shift
(echo "import LogicUnity.CrossRepo.RoadCrossRootOpsCountClosed"; echo "import LogicUnity.CrossRepo.RoadCrossRootPlainBlocks"; cat hdr.txt; cat "$@"; echo "end Count"; echo "end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen") > $n.lean
bash run.sh $n
