#!/bin/bash
# install.sh <Name>...: copy your scratch modules into the library as RoadCrossRoot<Name>.
# Refuses to change a module that git already tracks with other content.
S=$(pwd); L=/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo
for m in "$@"; do
  f=$L/RoadCrossRoot$m.lean
  t=$(sed -E 's/^import (Gen|Mix|Tree|Ptr|Deep|Write|Over|Nest|High|Any|Rep|Same|Pure|Leaf|Cuts|Uniq|Wqo|Bases|Fast|Ops|Plain)(.*)$/import LogicUnity.CrossRepo.RoadCrossRoot\1\2/' $S/$m.lean)
  [ "$t" = "$(cat $f 2>/dev/null)" ] && { echo "unchanged $m"; continue; }
  if git -C $L ls-files --error-unmatch RoadCrossRoot$m.lean >/dev/null 2>&1 && [ "$FORCE_OWN" != 1 ]; then echo "REFUSED $m: tracked already (FORCE_OWN=1 only for your own module)"; continue; fi
  printf '%s\n' "$t" > $f; echo "changed $m"
done
