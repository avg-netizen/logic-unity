#!/bin/bash
# copies the checked files of this folder to the library (without the axiom prints)
X=$(cd "$(dirname "$0")" && pwd); L=/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo
grep -v '^#print axioms' $X/Minimal.lean > $L/RoadFoothillsMinimal.lean
grep -v '^#print axioms' $X/WithPowers.lean | sed 's/^import Minimal$/import LogicUnity.CrossRepo.RoadFoothillsMinimal/' > $L/RoadFoothillsPowers.lean
for n in Slots Sharp Height Heads Sums Few Steady Rule Types Tower RuleMod TowerMod PlaceMod Double Chains Ties Persist Certificate Family Monadic MonadicMod Steps Words Run TowerSums; do grep -v '^#print axioms' $X/$n.lean > $L/RoadFoothills$n.lean; done
