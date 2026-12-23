#!/bin/bash
P=LogicUnity.CrossRepo.RoadCrossRootMainCoitCtb
for g in "Elem Col" "Norm Iter" "Full Def" "Uniq Unif" "Example"; do
  a=(); for m in $g; do a+=($P$m); done
  bash replay.sh "${a[@]}" > replay-${g// /-}.txt 2>&1; echo "$g EXIT $?" 
done
echo ALLDONE
