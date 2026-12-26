#!/bin/bash
# copies the checked files of this folder to the library (without the axiom prints)
X=$(cd "$(dirname "$0")" && pwd); L=/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo
for f in Calculus Simplicial Lists:Numbers Entries Complete Generators; do n=${f%%:*}; s=${f##*:}
grep -v '^#print axioms' $X/$s.lean | sed -E 's/^import (Calculus|Simplicial|Entries|Complete)$/import LogicUnity.CrossRepo.RoadFoothills\1/; s/^import Numbers$/import LogicUnity.CrossRepo.RoadFoothillsLists/' > $L/RoadFoothills$n.lean; done
