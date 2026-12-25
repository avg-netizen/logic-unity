#!/bin/bash
# t.sh <Part>...: push the library form of these parts to the T14 and build them there
G=/tmp/claude-1002/s/862958720427/scratchpad/stage
cd "$(dirname "$0")"; f=; n=
for m in "$@"; do sed 's/^import RoadWeakBase/import LogicUnity.CrossRepo.RoadWeakBase/' RoadWeakBasePat$m.lean > $G/RoadWeakBasePat$m.lean; f="$f $G/RoadWeakBasePat$m.lean"; n="$n RoadWeakBasePat$m"; done
../../tools/t14.sh push $f && ../../tools/t14.sh build $n
