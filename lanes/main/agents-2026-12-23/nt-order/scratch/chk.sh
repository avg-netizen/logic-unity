#!/bin/bash
# chk.sh <name>...: check the modules one after the other, imports of modules not yet built taken from this folder's own oleans
S=$(cd "$(dirname "$0")" && pwd); sed "s#^S=[^;]*;#S=$S/chk;#" $S/run.sh > $S/chk/run.sh; chmod +x $S/chk/run.sh
for n in "$@"; do sed 's#^import LogicUnity.CrossRepo.RoadWeakBaseSepK#import RoadWeakBaseSepK#' $S/RoadWeakBaseSep$n.lean > $S/chk/RoadWeakBaseSep$n.lean; $S/chk/run.sh RoadWeakBaseSep$n | tee $S/chk/out; grep -q "EXIT 0" $S/chk/out || exit 1; done
