#!/bin/bash
# mk.sh < text: harness on top of Pre, to Try.lean
cd "$(dirname "$0")"
(sed 's/^import .*/import Pre/' auto.lean; echo 'open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Comp LogicUnity.TrackA.Raw LogicUnity.CrossRepo'; cat) > Try.lean
