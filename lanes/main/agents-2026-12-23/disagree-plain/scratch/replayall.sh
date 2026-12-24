#!/bin/bash
P=LogicUnity.CrossRepo.RoadCrossRootMain
for g in "CoitDisRank CoitDisPart" "CoitDisForm CoitDisSet" "CoitDisLev CoitDisAe" "CoitDisMain CoitDisCtb" "CoitDisFirst PlainDis" "PlainDisProof"; do
  a=(); for m in $g; do a+=($P$m); done
  bash replay.sh "${a[@]}" > replay-${g// /-}.txt 2>&1; echo "$g EXIT $?" 
done
echo ALLDONE
