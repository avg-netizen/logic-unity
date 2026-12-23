#!/bin/bash
# leanchecker --fresh: the three proof files of the plain statements, replayed with everything under them, Mathlib and the toolchain included; oleans of the recheck snapshot (commit 3abdefe)
cd "$(dirname "$0")"; . ../../recheck/scratch/path-five.sh; K=/home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/leanchecker
for m in PlainMainProof PlainMoreProof PlainArithProof; do
  until [ $(awk "/MemAvailable/{print int(\$2/1024)}" /proc/meminfo) -gt 23000 ]; do sleep 20; done
  s=$(date +%s); o=$(../../tools/bigrun.sh $K -v --fresh LogicUnity.CrossRepo.RoadCrossRoot$m 2>&1); echo "$m $(date +%H:%M) $(($(date +%s)-s)) s: $(echo $o | cut -c1-600)" >> fresh.log
done
echo "END" >> fresh.log
