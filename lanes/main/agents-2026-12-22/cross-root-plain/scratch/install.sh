#!/bin/bash
# install.sh <Name>...: copy scratch modules into the library with full import names, report which changed
S=$(cd "$(dirname "$0")" && pwd); L=/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo
for m in "$@"; do
  t=$(sed -E 's/^import (Gen|Mix|Tree|Ptr|Deep|Write|Over|Nest|High|Any|Rep|Same|Many)(.*)$/import LogicUnity.CrossRepo.RoadCrossRoot\1\2/' $S/$m.lean)
  if [ "$t" != "$(cat $L/RoadCrossRoot$m.lean 2>/dev/null)" ]; then printf '%s\n' "$t" > $L/RoadCrossRoot$m.lean; echo "changed $m"; fi
done
