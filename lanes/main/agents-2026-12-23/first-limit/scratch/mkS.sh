#!/bin/bash
# mkS.sh Name bodies: module in the namespace Shape
n=$1; shift
(cat hS.txt "$@"; echo "end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape") > $n.lean
bash run.sh $n
