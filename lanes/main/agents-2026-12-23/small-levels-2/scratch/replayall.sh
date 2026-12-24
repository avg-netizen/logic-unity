#!/bin/bash
P=LogicUnity.CrossRepo.RoadCrossRootMainCoitTru
for g in "Pg Set" "Map Gen" "Same Example"; do
  a=(); for m in $g; do a+=($P$m); done
  bash replay.sh "${a[@]}" > replay-${g// /-}.txt 2>&1; echo "$g EXIT $?" 
done
echo ALLDONE
