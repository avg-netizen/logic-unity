#!/bin/bash
# put.sh Name...: like ../../tools/install.sh, for names that begin with Tail; refuses files with other content unless they are new
S=$(cd "$(dirname "$0")" && pwd); L=/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo
for m in "$@"; do f=$L/RoadCrossRoot$m.lean; t=$(sed -E 's/^import Tail/import LogicUnity.CrossRepo.RoadCrossRootTail/' $S/$m.lean)
  if [ -e $f ] && [ "$t" != "$(cat $f)" ] && [ "$OWN" != 1 ]; then echo "exists $m"; continue; fi
  printf '%s\n' "$t" > $f; echo "installed $m"; done
