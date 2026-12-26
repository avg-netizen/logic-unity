#!/bin/bash
# checks a scratch file of this folder on the T14 as library module RoadFoothills<Name> (its imports must be built there)
X=$(cd "$(dirname "$0")" && pwd); T=/tmp/claude-1002/s/862958720427/scratchpad/laneF/RoadFoothills$1.lean
sed -E 's/^import (Minimal|Slots)$/import LogicUnity.CrossRepo.RoadFoothills\1/' $X/$1.lean > $T
timeout 60 bash $X/../../../tools/t14.sh push $T && timeout ${2:-110} bash $X/../../../tools/t14.sh check RoadFoothills$1 ${2:-100}
