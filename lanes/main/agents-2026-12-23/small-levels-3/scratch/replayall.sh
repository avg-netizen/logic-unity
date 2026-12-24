#!/bin/bash
P=LogicUnity.CrossRepo.RoadCrossRootMainCoitSam
for g in "Hull Diag" "Two Unif"; do
  a=(); for m in $g; do a+=($P$m); done
  bash replay.sh "${a[@]}" > replay-${g// /-}.txt 2>&1; echo "$g EXIT $?" 
done
echo ALLDONE
