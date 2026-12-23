#!/bin/bash
# drive.sh: Auto1.lean = harness + block w0 + roots
cd "$(dirname "$0")"
(sed 's/^import .*/import LogicUnity.CrossRepo.RoadCrossRootMainCompWidePlain/' auto.lean; echo "open LogicUnity.CrossRepo.RoadCrossRoot.Comp LogicUnity.TrackA.Raw LogicUnity.CrossRepo
#eval Auto.say \"BLOCK w0\""; cat w0.lean w1.lean; P=LogicUnity.CrossRepo.RoadCrossRoot; G=$P.Calc.Gen
echo "#auto $*") > Auto1.lean
