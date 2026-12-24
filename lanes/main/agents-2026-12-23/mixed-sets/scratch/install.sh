#!/bin/bash
# install.sh <Module>...: copy scratch modules into the library, with library names in the imports
D=/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo
for m in "$@"; do sed 's/^import RoadMixedSet/import LogicUnity.CrossRepo.RoadMixedSet/' $m.lean > $D/$m.lean; done
