#!/bin/bash
# drive4.sh roots...: the searches on top of the module of the names
cd "$(dirname "$0")"
(sed 's/^import .*/import LogicUnity.CrossRepo.RoadCrossRootMainCompName/' auto.lean; echo "open LogicUnity.CrossRepo.RoadCrossRoot.Comp LogicUnity.TrackA.Raw LogicUnity.CrossRepo
#eval Auto.say \"BLOCK b8\""; cat b8.lean; echo "#auto $*") > Auto4.lean
