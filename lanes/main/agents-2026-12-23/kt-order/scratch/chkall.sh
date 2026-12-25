#!/bin/bash
# chkall.sh <name>...: check the modules RoadWeakBaseKtOrd<name> one after the other, own oleans for imports of the same family; starts only with 8 GB free, none after 21:12
S=$(cd "$(dirname "$0")" && pwd); export LEAN_SLOT_MIN_GB=8
for n in "$@"; do
  while (( $(awk '/MemAvailable/{print int($2/1048576)}' /proc/meminfo) < 8 )); do sleep 3; done
  [ "$(date +%H%M)" -ge 2112 ] && { echo "stop before $n: $(date +%T)"; exit 2; }
  sed 's#^import LogicUnity.CrossRepo.RoadWeakBaseKtOrd#import RoadWeakBaseKtOrd#' $S/RoadWeakBaseKtOrd$n.lean > $S/chk/RoadWeakBaseKtOrd$n.lean
  $S/chk/run.sh RoadWeakBaseKtOrd$n > $S/chk/out-$n; cut -c1-1200 $S/chk/out-$n | head -60; date +%T
  grep -q "EXIT 0" $S/chk/out-$n || exit 1
done
