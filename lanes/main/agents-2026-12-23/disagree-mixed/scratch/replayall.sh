#!/bin/bash
P=LogicUnity.CrossRepo.RoadCrossRootMain
for g in "CoitMixLim CoitMixUp" "CoitMixLev CoitMixRel" "CoitMixTwo CoitMixKap" "PlainMix PlainMixProof"; do
  a=(); for m in $g; do a+=($P$m); done
  bash replay.sh "${a[@]}" > replay-${g// /-}.txt 2>&1; echo "$g EXIT $?" 
done
echo ALLDONE
