#!/bin/bash
# inst.sh <Name>...: scratch module -> library (only the import lines change)
S=$(cd "$(dirname "$0")" && pwd); L=$S/../../../../../lean/LogicUnity/CrossRepo
for n in "$@"; do sed 's/^import RoadWeakBase/import LogicUnity.CrossRepo.RoadWeakBase/' $S/$n.lean > $L/$n.lean; done
