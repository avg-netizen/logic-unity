#!/bin/bash
# kernel replay, one module at a time, only when 14 GB of memory are available; result in ../replay1.log
cd "$(dirname "$0")"; : > ../replay1.log
for m in Ras{Sum,Tab,Trm,Fml,Drv,Tre,Red,Cla,Snt,Uni,Dv,HilFm,HilDrv,HilSen,Emb} UnpTc{Pi,Code,Thy,Ord,Main,Each,Cod}; do
  until [ "$(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo)" -gt 14000 ]; do sleep 10; done
  bash replay.sh LogicUnity.CrossRepo.RoadWeakBase$m > rep1.out 2>&1; c=$?; echo "$m EXIT $c $(grep -o 'peak.*' rep1.out | tail -1)" >> ../replay1.log
done; echo ALL DONE >> ../replay1.log
