#!/bin/bash
# chkr.sh <module>: checks a copy of the repository module with flat imports of the new modules
S=$(cd "$(dirname "$0")" && pwd); L=/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo
sed 's/^import LogicUnity.CrossRepo.RoadCrossRootLeastFour/import RoadCrossRootLeastFour/' $L/$1.lean > $S/$1.lean
exec $S/chk.sh "$@"
